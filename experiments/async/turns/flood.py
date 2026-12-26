import socket, subprocess, sys, threading, time
def once(cmd, count, size):
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
    port = int(p.stdout.readline())
    a = socket.create_connection(('127.0.0.1', port)); b = socket.create_connection(('127.0.0.1', port))
    got = [0]
    def read():
        while d := a.recv(1 << 16): got[0] += d.count(b'\n')
    t = threading.Thread(target=read); t.start()
    start = time.time()
    try: b.sendall((b'x' * (size - 1) + b'\n') * count); b.close()
    except OSError: pass
    said = p.stdout.readline().strip(); t.join(20); took = time.time() - start; p.kill(); p.wait()
    return f'{said}, {got[0]} came, {took:.2f} s'
if __name__ == '__main__':
    for size, count in (100, 1200), (100, 10000), (1000, 10000), (20, 50000):
        print(size, count, '|', ' | '.join(once(sys.argv[1:], count, size) for _ in range(3)), flush=True)
