import Reorg.ReceiptWire

open Lean Reorg Reorg.Receipts Reorg.ReceiptWire

private def malformed (reason : String) : IO UInt32 := do
  IO.println (Json.mkObj [("valid", toJson false), ("reason", toJson "malformed"),
    ("detail", toJson reason)]).compress
  return 2

private def run (text : String) (withLiteral : Bool) : IO UInt32 := do
  if text.utf8ByteSize > 131072 then return ← malformed "input exceeds 128 KiB"
  match Wire.parse text >>= window with
  | .error why => malformed why
  | .ok w =>
    IO.println (report w withLiteral).compress
    return if audit w then 0 else 1

def main (args : List String) : IO UInt32 := do
  try
    let input ← IO.getStdin
    match args with
    | [] => run (← input.readToEnd) true
    | ["--stream"] =>
      let mut status := 0
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        status := max status (← run line false)
      return status
    | _ => malformed "usage: receipt-check [--stream] < input"
  catch e => malformed e.toString
