import Reorg

open Lean Reorg Reorg.Wire

def malformed (why : String) : IO UInt32 := do
  IO.println (Json.mkObj [("valid", toJson false), ("reason", toJson "malformed"),
    ("detail", toJson why)]).compress
  return 2

def emit (s : String) (cert : Option String) : IO UInt32 := do
  match parse s >>= trace with
  | .error why => malformed why
  | .ok t =>
    let ok := check t.blocks t.events
    if ok then
      if let some file := cert then IO.FS.writeFile file (certificate t)
    IO.println (report t).compress
    return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--certificate", dest, file] =>
      if ← System.FilePath.pathExists dest then return ← malformed "certificate path already exists"
      emit (← IO.FS.readFile file) (some dest)
    | [file] => emit (← IO.FS.readFile file) none
    | [] =>
      let input ← IO.getStdin
      let mut status := 0
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        status := max status (← emit line none)
      return status
    | _ => malformed "usage: reorg [--certificate NEW.lean] TRACE.json or reorg < traces.jsonl"
  catch e => malformed e.toString
