// Local Ganache 7.9.2 only. Record the requested RPC fields, with no log renumbering.
import assert from 'node:assert/strict'
import {mkdir, writeFile} from 'node:fs/promises'
import {join} from 'node:path'
import {text} from 'node:stream/consumers'
import ganache from 'ganache'

const dir = process.argv[2]
const sweep = process.argv[3] === '--queries'
assert(dir && process.argv.length === (sweep ? 4 : 3),
  'usage: node scripts/capture-receipts.mjs NEW-DIRECTORY [--queries]')
await mkdir(dir)
const provider = ganache.provider({
  chain: {chainId: 31337, time: new Date('2025-01-01T00:00:00Z')},
  miner: {timestampIncrement: 1},
  wallet: {deterministic: true},
  logging: {quiet: true}
})
const rpc = (method, ...params) => provider.request({method, params})
const qty = i => '0x' + i.toString(16)
const word = i => '0x' + i.toString(16).padStart(64, '0')
const receipt = hash => rpc('eth_getTransactionReceipt', hash)
const [from] = await rpc('eth_accounts')
const send = tx => rpc('eth_sendTransaction', {from, gasPrice: '0x77359400', gas: '0x40000', ...tx})
const deploy = async code => {
  const n = (code.length / 2).toString(16).padStart(2, '0')
  const data = '0x60' + n + '600c60003960' + n + '6000f3' + code
  const result = await receipt(await send({data}))
  assert.equal(result.status, '0x1')
  return result.contractAddress
}

const readBlock = async i => {
  const {number, hash, parentHash, transactions} = await rpc('eth_getBlockByNumber', qty(i), false)
  assert.equal(number, qty(i))
  const receipts = []
  for (const tx of transactions) {
    const {blockNumber, blockHash, transactionHash, transactionIndex, status, logs} = await receipt(tx)
    assert.equal(transactionHash, tx)
    assert.equal(blockHash, hash)
    assert.equal(blockNumber, number)
    assert.equal(transactionIndex, qty(receipts.length))
    receipts.push({blockNumber, blockHash, transactionHash, transactionIndex, status, logs})
  }
  return {number, hash, parentHash, transactions, receipts}
}
const chainId = await rpc('eth_chainId')
const scan = query => rpc('eth_getLogs', query)
const read = async query => {
  const blocks = []
  for (let i = Number(query.fromBlock); i <= Number(query.toBlock); ++i) {
    blocks.push(await readBlock(i))
  }
  return {chainId, query, blocks, observed: await scan(query)}
}
const record = (name, data) => writeFile(join(dir, 'receipt-' + name + '.json'),
  JSON.stringify(data, null, 2) + '\n', {flag: 'wx'})

try {
  // Copy one calldata word. LOG3 topics are (11,55,ee), (11,55,ff), (22,66,ee) in hex.
  const emitter = '60206000600037' + '60ee6055601160206000a3' +
    '60ff6055601160206000a3' + '60ee6066602260206000a3' + '00'
  const a = await deploy(emitter)
  const b = await deploy(emitter)
  const fail = await deploy('60006000fd')
  const query = {fromBlock: '0x4', toBlock: '0x7', address: [a],
    topics: [[word(0x11), word(0x22)], null, word(0xee)]}
  const tx = {to: a, data: word(1)}
  const fork = await rpc('evm_snapshot')
  const old = await send(tx)
  await send({to: a, data: word(2)})
  await rpc('evm_mine')
  await rpc('evm_mine')
  const orphaned = await scan(query)
  assert.equal(orphaned.length, 4)
  assert(await rpc('evm_revert', fork))

  // The replacement branch has an empty block, a re-inclusion, a reverted
  // transaction without logs, an out-of-filter contract and another match.
  await rpc('evm_mine')
  await rpc('miner_stop')
  const sameHeight = await rpc('evm_snapshot')
  assert.equal(await send(tx), old)
  const failed = await send({to: fail})
  await rpc('evm_mine')
  assert.equal((await receipt(failed)).status, '0x0')
  await send({to: b, data: word(5)})
  await rpc('evm_mine')
  await send({to: a, data: word(3)})
  await rpc('evm_mine')
  const current = await read(query)
  assert.equal(current.observed[0].transactionHash, orphaned[0].transactionHash)
  assert.notEqual(current.observed[0].blockHash, orphaned[0].blockHash)
  assert.deepEqual(current.observed.map(e => [e.blockNumber, e.logIndex]),
    [['0x5', '0x0'], ['0x5', '0x2'], ['0x7', '0x0'], ['0x7', '0x2']])
  const narrow = await read({fromBlock: '0x6', toBlock: '0x7', address: b,
    topics: [null, word(0x55), word(0xff)]})
  assert.equal(narrow.observed.length, 1)
  // Optional differential suite. Run the Python test's filters against
  // this branch before rewinding it. Only query the in-process provider.
  if (sweep) {
    const requests = JSON.parse(await text(process.stdin))
    const responses = []
    for (const request of requests) responses.push(await scan(request))
    await record('queries', responses)
  }
  await record('window', current)
  await record('narrow', narrow)
  // Both responses came from the EVM. Only their pairing is deliberately wrong.
  await record('stale', {...current, observed: orphaned})
  const short = await scan({...query, toBlock: '0x6'})
  assert.equal(short.length, 2)
  await record('omission', {...current, observed: short})

  // Two successful LOG3 producers in *one* block. These unmodified responses
  // disagree in Ganache 7.9.2 at the first log of the second transaction.
  assert(await rpc('evm_revert', sameHeight))
  await send(tx)
  await send({to: b, data: word(5)})
  await rpc('evm_mine')
  const collision = await read({fromBlock: '0x5', toBlock: '0x5'})
  const [first, second] = collision.blocks[0].receipts
  assert.deepEqual(first.logs, collision.observed.slice(0, 3))
  assert.deepEqual(second.logs.map(e => e.logIndex), ['0x0', '0x1', '0x2'])
  assert.deepEqual(collision.observed.slice(3).map(e => e.logIndex), ['0x3', '0x4', '0x5'])
  for (const [i, e] of second.logs.entries()) {
    assert.deepEqual({...e, logIndex: qty(i + 3)}, collision.observed[i + 3])
  }
  await record('collision', collision)
  console.log(JSON.stringify({blocks: current.blocks.length, matches: current.observed.length,
    narrow: narrow.observed.length, stale: orphaned.length, short: short.length,
    receiptIndices: second.logs.map(e => e.logIndex),
    rangeIndices: collision.observed.slice(3).map(e => e.logIndex)}))
} finally {
  await provider.disconnect()
}
