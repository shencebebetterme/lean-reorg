// Node 22+, offline after installing the pinned dev client.
import ganache from 'ganache'
import assert from 'node:assert/strict'

const client = ganache.provider({
  chain: { chainId: 8453, time: new Date('2025-01-01T00:00:00Z') },
  miner: { timestampIncrement: 1 },
  wallet: { deterministic: true },
  logging: { quiet: true }
})
const rpc = (method, ...params) => client.request({method, params})
const qty = n => '0x' + n.toString(16)
const [from] = await rpc('eth_accounts')
const send = async tx => {
  const hash = await rpc('eth_sendTransaction', {from, gasPrice:'0x77359400', gas:'0x40000', ...tx})
  const receipt = await rpc('eth_getTransactionReceipt', hash)
  assert.equal(receipt.status, '0x1')
  return receipt
}
// Constructor returns a 13-byte runtime: copy 32 calldata bytes and LOG0.
const to = (await send({data:'0x600d600c600039600d6000f36020600060003760206000a000'})).contractAddress
const emit = async n => (await send({to, data:'0x'+n.toString(16).padStart(64,'0')})).logs[0]
const range = async (a,b) => rpc('eth_getLogs', {fromBlock:qty(a), toBlock:qty(b)})
// Independently enumerate receipts under the header and check the RPC
// range scan while each branch is still the active one.
const readBlock = async i => {
  const header = await rpc('eth_getBlockByNumber', qty(i), false)
  assert.equal(header.number, qty(i))
  const logs = await range(i,i)
  const receipts = []
  for (const [slot, hash] of header.transactions.entries()) {
    const receipt = await rpc('eth_getTransactionReceipt', hash)
    assert.equal(receipt.blockHash, header.hash)
    assert.equal(receipt.blockNumber, header.number)
    assert.equal(receipt.transactionIndex, qty(slot))
    assert.equal(receipt.transactionHash, hash)
    receipts.push(...receipt.logs)
  }
  assert.deepEqual(logs, receipts)
  return {...header, logs}
}
const segment = async last => {
  const blocks = []
  for (let i=2; i<=last; i++) {
    const b = await readBlock(i)
    if (blocks.length) assert.equal(b.parentHash, blocks.at(-1).hash)
    blocks.push(b)
  }
  assert.deepEqual(await range(2,last), blocks.flatMap(b => b.logs))
  return blocks
}
const chainId = await rpc('eth_chainId')
const base = await emit(1)
const fork = await rpc('evm_snapshot')
const old = await emit(2)
const orphan = await emit(3)
const previous = await segment(4)
assert.deepEqual(previous.flatMap(b => b.logs), [base,old,orphan])
assert(await rpc('evm_revert', fork))
await rpc('evm_mine')
const mined = await emit(2)
assert.equal(mined.transactionHash, old.transactionHash)
assert.notEqual(mined.blockHash, old.blockHash)
const final = await emit(4)
const blocks = await segment(5)
assert.deepEqual(previous[0], blocks[0])
assert.notEqual(previous[1].hash, blocks[1].hash)
assert.notEqual(previous[2].hash, blocks[2].hash)
assert.deepEqual(blocks.flatMap(b => b.logs), [base,mined,final])
const log = result => ({log:result})
// Delivery order, removed flags and outage are injected. All payloads are actual RPC results.
const saved = [log(base), log(base), log(old), log(orphan)]
const during = [...saved, log({...old,removed:true}), {rollback:'0x3'}]
const events = [...during, {scan:await range(3,5)}, log({...old,removed:true}), {scan:await range(4,5)}]
const recordings = new Map([
  ['fork-replay', {chainId,blocks,events}],
  ['before-revert', {chainId,blocks:previous,events:saved}],
  ['missing-backfill', {chainId,blocks,events:[...during, {scan:await range(3,4)}]}]
])
const name = process.argv[2] ?? 'fork-replay'
assert(recordings.has(name), 'expected fork-replay, before-revert or missing-backfill')
console.log(JSON.stringify(recordings.get(name),null,2))
await client.disconnect()
