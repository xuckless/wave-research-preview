const [what, path, n] = process.argv.slice(2), rounds = +n, data = require("fs").readFileSync(path); let sum = 0; const size = v => Array.isArray(v) ? v.length : Object.keys(v).length;
if (what === "values") for (let i = 0; i < rounds; i++) sum += size(JSON.parse(data.toString("utf8")));
else if (what === "write") { const v = JSON.parse(data.toString("utf8")); for (let i = 0; i < rounds; i++) sum += Buffer.byteLength(JSON.stringify(v)); }
console.log(sum);
