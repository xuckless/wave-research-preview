# Does a task whose messages are always ready keep the others waiting?

Three chat servers that a model wrote in Wave let their hub sleep for a millisecond after every 32 or 64 messages, because without that a member that
reads was thrown out as too slow. It looked as if the hub kept the turn. It does not:

- **After 64 turns the others go on.** With `n` tasks that never wait, another one waits for at most 64 turns of each. `worst.wave` counts that.
- **Timers and sockets are looked at then too.** `tests/net/ready.wave` holds that, and two mistakes planted in `tests/net.py` show that it would notice.
- **What fills up is the queue.** The hub passes 64 lines in its turns. The writer needs a call of the system for each, and hears how it went only at the
  next look, so it writes one line in that time. The 1,000 lines that the job allows for are full after about 1,040. Go's channels fill up as well.

```sh
wave build flood.wave -o flood && python3 flood.py ./flood        # also gather.wave
go build -o flood-go go/flood.go && python3 flood.py ./flood-go   # GOMAXPROCS=1 for one thread
wave build worst.wave -o worst && ./worst xxxx                    # as many busy tasks as the word has letters
go build -o worst-go go/worst.go && GOMAXPROCS=1 ./worst-go 4
```

| How long another task waits, one thread | Wave, on average | Go, on average |
|---|---|---|
| 1 busy task | 0.8 us | 27 ms |
| 4 | 1.3 us | 108 ms |
| 16 | 6 us | not finished in a minute |
| 64 | 22 to 37 us | not tried |

Wave's program measures two rounds at once, so its numbers are halves. Go lets a goroutine go on for 10 ms and hands what is left of that to whoever it wakes.

| Lines passed on before 1,000 wait, of | 1,200 of 100 bytes | 10,000 of 100 | 10,000 of 1,000 | 50,000 of 20 |
|---|---|---|---|---|
| Wave, a line at a time | 1,037 | 1,050 | 1,324 | 1,034 |
| Go, one thread | 1,001 | 1,001 | 1,475 to 1,785 | 1,001 |
| Go, all cores | 1,001 to 1,041 | 1,001 to 1,040 | 1,288 to 1,697 | 1,001 to 1,182 |
| Wave, the writer gathers what waits | all | 2,162 | all | all |
| Go, the same, one thread | 1,001 | 1,001 | 1,164 | 1,001 |
| Go, the same, all cores | 1,068 to 1,161 | 1,098 to 1,184 | 1,157 to 1,184 | 1,156 to 1,195 |

Three runs of each on a computer that did other work. The five chats that the model wrote in Go throw the member out just as those in Wave do without
their sleep; only one of them got 1,200 lines through, and none got 10,000.

The sleep works because it holds up whoever sends, and that is a sound way to do it. What Wave lacks is a way to take a message only if one is there, as
`offer` puts one only if there is room. `gather.wave` had to make do with a nursery `within ms(0)` when this was measured. It uses `poll` since.
