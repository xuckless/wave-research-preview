// The `WebSocket` that node and bun have built in, against `main.wave`. `sockets.py` asks it, and it says one line for each thing.
//
//     node client.mjs URL [ROOTS]
const [url, roots] = process.argv.slice(2);
const options = roots && typeof Bun !== "undefined" ? { tls: { ca: await Bun.file(roots).text() } } : undefined;
const WAIT = 20000;

function open(path = "/chat") {
    return new Promise((done, failed) => {
        const socket = new WebSocket(url + path, options);
        socket.binaryType = "arraybuffer";
        const got = [], waiting = [];
        const give = x => waiting.length ? waiting.shift()(x) : got.push(x);
        const next = () => got.length ? Promise.resolve(got.shift()) : new Promise(r => waiting.push(r));
        const patience = setTimeout(() => failed(new Error("no answer from " + path)), WAIT);
        socket.onopen = () => { clearTimeout(patience); done({ socket, next }); };
        socket.onmessage = e => give(typeof e.data === "string" ? e.data : new Uint8Array(e.data));
        socket.onclose = e => { give({ closed: e.code }); clearTimeout(patience); failed(new Error("closed " + e.code)); };
        socket.onerror = () => {};
    });
}

const same = (a, b) => typeof a === "string" ? a === b : b instanceof Uint8Array && a.length === b.length && a.every((x, i) => x === b[i]);
const bytes = n => Uint8Array.from({ length: n }, (_, i) => i * 31 % 251);
// Lengths on both sides of where a frame says them in one, three and nine bytes.
const sizes = [0, 1, 125, 126, 65535, 65536, 200000];

const does = {
    async echo() {
        const { socket, next } = await open();
        const all = ["", "héllo ☺ 😀", ...sizes.map(bytes), "x".repeat(70000)];
        for (const one of all) {
            socket.send(one);
            if (!same(one, await next())) return "differs at " + one.length;
        }
        socket.close(1000);
        return "same " + all.length + " " + (await next()).closed;
    },
    async many() {
        const { socket, next } = await open();
        for (let i = 0; i < 200; i++) socket.send("message " + i);
        for (let i = 0; i < 200; i++) if (await next() !== "message " + i) return "out of order at " + i;
        socket.close(3000, "enough");
        return "in order " + (await next()).closed;
    },
    async ends(word) {
        const { socket, next } = await open();
        socket.send(word);
        const heard = [];
        for (let x = await next(); ; x = await next()) {
            if (x.closed !== undefined) return [...heard, x.closed].join(" ");
            heard.push(x);
        }
    },
    bye: () => does.ends("bye"),
    trap: () => does.ends("trap"),
    large: () => does.ends("x".repeat(3 << 19)),
    async other() {
        try { await open("/other"); return "came in"; } catch { return "refused"; }
    },
};

for (const name of ["echo", "many", "bye", "trap", "large", "other"]) {
    console.log(name + ": " + await does[name]().catch(e => e.message));
}
process.exit(0);
