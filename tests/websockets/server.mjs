// The WebSocket server that bun has built in, for the client of `main.wave`. With a certificate and a key it speaks TLS.
//
//     bun server.mjs [CHAIN KEY]
const [chain, key] = process.argv.slice(2);
const server = Bun.serve({
    hostname: "127.0.0.1",
    port: 0,
    ...(chain ? { tls: { cert: Bun.file(chain), key: Bun.file(key) } } : {}),
    fetch: (request, server) => server.upgrade(request) ? undefined : new Response("no", { status: 404 }),
    websocket: {
        perMessageDeflate: false,
        message(socket, m) {
            if (m === "bye") return socket.close(1000, "bye");
            if (m === "ping") socket.ping("there?");
            if (m === "big") return socket.send("y".repeat(200000));
            if (m === "data") return socket.send(new Uint8Array(70000));
            socket.send(m);
        },
    },
});
console.log("port " + server.port);
