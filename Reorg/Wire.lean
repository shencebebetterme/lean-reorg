import Reorg.Model
import Reorg.Json

namespace Reorg.Wire
open Lean

-- Hex and field helpers adapted from lean-wallet-calls (Apache-2.0).
abbrev Read := Except String

def keys (j : Json) (allowed : List String) : Read Unit := do
  for (key, _) in (← j.getObj?).toList do
    unless allowed.contains key do throw s!"unexpected property {key}"

def arrayOf (read : Json → Read α) (j : Json) : Read (List α) := do
  (← j.getArr?).toList.mapM read

def hexBody (j : Json) : Read String := do
  let some tail := (← j.getStr?).dropPrefix? "0x" | throw "expected 0x prefix"
  let digits := tail.toString
  unless digits.toList.all Char.isHexDigit do throw "invalid hex digit"
  return digits

def bytes (size : Option Nat) (j : Json) : Read String := do
  let digits ← hexBody j
  if digits.length % 2 != 0 then throw "expected whole bytes"
  if let some n := size then
    unless digits.length == n * 2 do throw s!"expected {n} bytes"
  return "0x" ++ digits.toLower

def quantity (j : Json) : Read Nat := do
  let digits ← hexBody j
  if digits.isEmpty || digits.length > 64 || (digits.length > 1 && digits.startsWith "0") then
    throw "expected a minimal hex quantity of at most 256 bits"
  return digits.foldl (fun n c =>
    n * 16 + if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) 0

def addr := bytes (some 20)
def hash32 := bytes (some 32)
def hexData := bytes none

def entry (j : Json) : Read Entry := do
  let ts ← arrayOf hash32 (← j.getObjVal? "topics")
  if ts.length > 4 then throw "at most four topics"
  return ⟨← quantity (← j.getObjVal? "blockNumber"), ← hash32 (← j.getObjVal? "blockHash"),
    ← hash32 (← j.getObjVal? "transactionHash"), ← quantity (← j.getObjVal? "transactionIndex"),
    ← quantity (← j.getObjVal? "logIndex"), ← addr (← j.getObjVal? "address"),
    ts, ← hexData (← j.getObjVal? "data")⟩

def live (j : Json) : Read Entry := do
  if ← j.getObjValAs? Bool "removed" then throw "removed log in canonical data or scan"
  entry j

def block (j : Json) : Read Block := do
  return ⟨← quantity (← j.getObjVal? "number"), ← hash32 (← j.getObjVal? "hash"),
    ← hash32 (← j.getObjVal? "parentHash"), ← arrayOf live (← j.getObjVal? "logs")⟩

def action (j : Json) : Read Action := do
  match (← j.getObj?).toList with
  | [("log", x)] =>
    let e ← entry x
    return if ← x.getObjValAs? Bool "removed" then .removed e else .added e
  | [("rollback", h)] => return .rollback (← quantity h)
  | [("scan", xs)] => return .scan (← arrayOf live xs)
  | _ => throw "expected exactly one of log, rollback, scan"

structure Trace where
  chainId : Nat
  blocks : List Block
  events : List Action

def trace (j : Json) : Read Trace := do
  keys j ["chainId", "blocks", "events"]
  let id ← quantity (← j.getObjVal? "chainId")
  if id == 0 then throw "expected nonzero chainId"
  return ⟨id, ← arrayOf block (← j.getObjVal? "blocks"), ← arrayOf action (← j.getObjVal? "events")⟩

def difference (xs ys : Index) : Option Nat :=
  match (xs.zip ys).findIdx? (fun (x,y) => x != y) with
  | some i => some i
  | none => if xs.length == ys.length then none else some (min xs.length ys.length)

def location (e : Entry) : Json :=
  Json.mkObj [("blockNumber", toJson e.height), ("blockHash", toJson e.blockHash),
    ("transactionHash", toJson e.txHash), ("logIndex", toJson e.index),
    ("transactionIndex", toJson e.txIndex), ("address", toJson e.address),
    ("topics", toJson e.topics), ("data", toJson e.data)]

def report (t : Trace) : Json := Id.run do
  let expected := rebuild t.blocks
  let actual := replay t.events
  let diff := difference expected actual
  let reason := if !wellFormed t.blocks then "canonical_chain"
                else if diff.isSome then "log_mismatch" else "ok"
  return Json.mkObj [("valid", toJson (check t.blocks t.events)), ("reason", toJson reason),
    ("chainId", toJson t.chainId), ("canonical", toJson expected.length), ("indexed", toJson actual.length),
    ("firstDifference", toJson diff), ("expected", toJson (diff.bind fun i => expected[i]?.map location)),
    ("actual", toJson (diff.bind fun i => actual[i]?.map location))]

/-- Every user-provided string in these literals is restricted to hex by the decoder. -/
def certificate (t : Trace) : String :=
  "import Reorg.Model\nopen Reorg\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n" ++
  "def blocks : List Block :=\n  " ++ (reprStr t.blocks).replace "\n" "\n  " ++ "\n" ++
  "def events : List Action :=\n  " ++ (reprStr t.events).replace "\n" "\n  " ++ "\n" ++
  "theorem accepted : check blocks events = true := by decide +kernel\n" ++
  "theorem consistent : replay events = rebuild blocks := (sound accepted).2\n" ++
  "#print axioms consistent\n"

end Reorg.Wire
