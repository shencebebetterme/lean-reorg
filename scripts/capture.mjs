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
const base = await emit(1)
const fork = await rpc('evm_snapshot')
const old = await emit(2)
const orphan = await emit(3)
assert(await rpc('evm_revert', fork))
await rpc('evm_mine')
const mined = await emit(2)
assert.equal(mined.transactionHash, old.transactionHash)
assert.notEqual(mined.blockHash, old.blockHash)
await emit(4)
const blocks = []
for (let i=2; i<=5; i++) {
  const {number,hash,parentHash} = await rpc('eth_getBlockByNumber', qty(i), false)
  blocks.push({number, hash, parentHash, logs:await range(i,i)})
}
const log = result => ({log:result})
// Delivery order, removed flags and outage are injected. All payloads are actual RPC results.
const events = [log(base), log(base), log(old), log(orphan), log({...old,removed:true}),
  {rollback:'0x3'}, {scan:await range(3,5)}, log({...old,removed:true}), {scan:await range(4,5)}]
console.log(JSON.stringify({chainId:await rpc('eth_chainId'),blocks,events},null,2))
await client.disconnect()
