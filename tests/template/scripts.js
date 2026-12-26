// Runs scripts that were filled twice, with values that do no harm and with ones made to deceive. Each line is a list of two texts.
// Says for each pair whether both can be read or neither, and whether a value was run.
const vm = require('vm')
const lines = require('fs').readFileSync(process.argv[2], 'utf8').split('\n').filter(l => l)
const read = code => { try { return new vm.Script(code) } catch { return null } }
for (const line of lines) {
  const [plain, deceiving] = JSON.parse(line).map(read)
  let ran = false
  const world = vm.createContext({ pwned: () => { ran = true }, f: () => 0, a: 1 })
  try { deceiving?.runInContext(world, { timeout: 100 }) } catch { }
  console.log(!plain === !deceiving && !ran)
}
