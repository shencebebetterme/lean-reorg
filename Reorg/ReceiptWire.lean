import Reorg.Wire
import Reorg.Receipts

namespace Reorg.ReceiptWire

open Lean Reorg.Wire Reorg.Receipts

private def alternatives (decode : Json → Read String) (j : Json) : Read Choice := do
  let xs ← match j with
    | .arr _ => arrayOf decode j
    | _ => pure [← decode j]
  if xs.isEmpty || xs.length > 8 then throw "expected 1 to 8 alternatives"
  return some xs

private def topic (j : Json) : Read Choice := do
  if j == .null then return none
  alternatives hash32 j

def query (j : Json) : Read Query := do
  keys j ["fromBlock", "toBlock", "address", "topics"]
  let obj ← j.getObj?
  let address ← match obj.get? "address" with
    | some x => alternatives addr x
    | none => pure none
  let topics ← arrayOf topic ((obj.get? "topics").getD (.arr #[]))
  if topics.length > 4 then throw "expected at most four topic positions"
  return ⟨← quantity (← j.getObjVal? "fromBlock"), ← quantity (← j.getObjVal? "toBlock"),
    address, topics⟩

private def logEntry (j : Json) : Read Entry := do
  keys j ["blockNumber", "blockHash", "transactionHash", "transactionIndex", "logIndex",
    "address", "topics", "data", "removed"]
  let e ← live j
  if e.data.length > 514 then throw "log data exceeds 256 bytes"
  return e

private def receipt (j : Json) : Read Receipt := do
  keys j ["blockNumber", "blockHash", "transactionHash", "transactionIndex", "status", "logs"]
  let status ← quantity (← j.getObjVal? "status")
  if status > 1 then throw "expected status 0x0 or 0x1"
  return ⟨← quantity (← j.getObjVal? "blockNumber"), ← hash32 (← j.getObjVal? "blockHash"),
    ← hash32 (← j.getObjVal? "transactionHash"), ← quantity (← j.getObjVal? "transactionIndex"),
    status == 1, ← arrayOf logEntry (← j.getObjVal? "logs")⟩

private def frame (j : Json) : Read Frame := do
  keys j ["number", "hash", "parentHash", "transactions", "receipts"]
  return ⟨← quantity (← j.getObjVal? "number"), ← hash32 (← j.getObjVal? "hash"),
    ← hash32 (← j.getObjVal? "parentHash"), ← arrayOf hash32 (← j.getObjVal? "transactions"),
    ← arrayOf receipt (← j.getObjVal? "receipts")⟩

def window (j : Json) : Read Window := do
  keys j ["chainId", "query", "blocks", "observed"]
  let w : Window := ⟨← quantity (← j.getObjVal? "chainId"), ← query (← j.getObjVal? "query"),
    ← arrayOf frame (← j.getObjVal? "blocks"), ← arrayOf logEntry (← j.getObjVal? "observed")⟩
  if w.blocks.length > 16 || (w.blocks.flatMap Frame.transactions).length > 32 ||
      (w.blocks.flatMap Frame.receipts).length > 32 ||
      w.raw.length > 32 || w.observed.length > 32 then
    throw "expected at most 16 blocks, 32 transactions, 32 receipts and 32 logs per source"
  return w

-- Independently reconstructed from the original bytes by scripts/receipts.py.
private def choiceLiteral : Choice → String
  | none => "none"
  | some xs => "(some " ++ literalList reprStr xs ++ ")"

private def receiptLiteral (r : Receipt) : String :=
  s!"(Receipt.mk {r.height} {reprStr r.blockHash} {reprStr r.txHash} {r.txIndex} " ++
    s!"{r.success} {literalList literalEntry r.logs})"

private def frameLiteral (b : Frame) : String :=
  s!"(Frame.mk {b.height} {reprStr b.hash} {reprStr b.parent} " ++
    s!"{literalList reprStr b.transactions} {literalList receiptLiteral b.receipts})"

def literal (w : Window) : String :=
  let q := w.query
  s!"(Window.mk {w.chainId} (Query.mk {q.first} {q.last} {choiceLiteral q.addresses} " ++
    s!"{literalList choiceLiteral q.topics}) {literalList frameLiteral w.blocks} " ++
    s!"{literalList literalEntry w.observed})"

private def indexFault (w : Window) : Json := Id.run do
  for b in w.blocks do
    for (e, i) in b.logs.zipIdx do
      if e.index != i then
        return Json.mkObj [("block", toJson b.height), ("transaction", toJson e.txIndex),
          ("receiptLogIndex", toJson e.index), ("expectedLogIndex", toJson i)]
  return .null

/-- Diffs are diagnostic only. The proof uses the named structural checks. -/
def report (w : Window) (withLiteral : Bool) : Json := Id.run do
  let receipts := w.blocks.flatMap Frame.receipts
  let fault := (checks w).find? (fun p => !p.2)
  let valid := fault.isNone
  let reason := (fault.map Prod.fst).getD "ok"
  let mut fields :=
    [("valid", toJson valid), ("reason", toJson reason), ("chainId", toJson w.chainId),
     ("fromBlock", toJson w.query.first), ("toBlock", toJson w.query.last),
     ("blocks", toJson w.blocks.length), ("transactions", toJson (w.blocks.flatMap Frame.transactions).length),
     ("receipts", toJson receipts.length), ("reverted", toJson (receipts.countP fun r => !r.success)),
     ("receiptLogs", toJson w.raw.length), ("matched", toJson w.expectedCount),
     ("observed", toJson w.observed.length)]
  if withLiteral then fields := ("literal", toJson (literal w)) :: fields
  if reason == "receipt_log_index" then fields := ("detail", indexFault w) :: fields
  if !valid then
    if let some i := difference w.index w.observed then
      fields := [("firstDifference", toJson i), ("receipt", toJson (w.index[i]?.map location)),
        ("actual", toJson (w.observed[i]?.map location))] ++ fields
  return Json.mkObj fields

end Reorg.ReceiptWire
