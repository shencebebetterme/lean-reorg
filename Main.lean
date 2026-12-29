import Reorg

open Lean Reorg Reorg.Wire

def malformed (why : String) : IO UInt32 := do
  IO.println (Json.mkObj [("valid", toJson false), ("reason", toJson "malformed"),
    ("detail", toJson why)]).compress
  return 2

def emit (raw : ByteArray) (mode : Option Method) (cert : Option String) : IO UInt32 := do
  let some s := String.fromUTF8? raw | return ← malformed "expected UTF-8"
  match parse s >>= trace with
  | .error why => malformed why
  | .ok t =>
    let m := choose t mode
    let ok := check t m
    if ok then
      if let some file := cert then
        IO.FS.withFile file .writeNew fun h => h.putStr (certificate raw t m)
    IO.println (report t m ok).compress
    return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  try
    let (mode, rest) := match args with
      | "--require-recovery" :: tail => (some Method.recovery, tail)
      | "--compare" :: tail => (some Method.comparison, tail)
      | _ => (none, args)
    match rest with
    | ["--certificate", dest, file] =>
      if ← System.FilePath.pathExists dest then return ← malformed "certificate path already exists"
      emit (← IO.FS.readBinFile file) mode (some dest)
    | [file] => emit (← IO.FS.readBinFile file) mode none
    | [] =>
      let input ← IO.getStdin
      let mut status := 0
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        status := max status (← emit line.toUTF8 mode none)
      return status
    | _ => malformed "usage: reorg [--require-recovery|--compare] [[--certificate NEW.lean] TRACE.json]"
  catch e => malformed e.toString
