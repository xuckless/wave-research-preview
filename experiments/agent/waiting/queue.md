A queue of jobs with several workers. `./queue WORKERS FILE`: each line of FILE is a job, `ID MS KIND`, such as `resize 200 ok`.

- A job takes MS milliseconds, in which its worker waits. Then it has worked or not: `ok` always works, `bad` never does, and `flaky` does not work the
  first time and works the second time.
- As many jobs as there are WORKERS are under way at once, while enough are left. They begin in the order of the queue.
- A job that did not work goes to the end of the queue again. After its third try it has failed.
- As soon as it happens, a line is printed: `ID done TRY`, where TRY is 1 for the first try, or `ID failed`.
- The last line of FILE may be `stop MS`. When that many milliseconds have passed since the start, no further job begins. Those under way are still
  finished, and a line is printed for each that is done or has failed. One that would have been tried again is left.
- At the end it prints `done D, failed F, left L`, with the number of jobs of each kind. Then it ends at once. L are those that are neither done nor failed.
