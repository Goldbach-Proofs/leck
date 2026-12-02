import Lake
import Lake.Load.Workspace

namespace Leck
open Lean Lake System

/-- Use Lake's configured roots and globs, including Lean executables and custom source dirs. -/
def workspace (target : Option String) : IO Json := do
  let (elan, some lean, some lake) ← Lake.findInstall?
    | throw <| IO.userError "could not find the project's Lean and Lake installation"
  let env ← IO.ofExcept (← (Lake.Env.compute lake lean elan).toBaseIO)
  let dir ← IO.currentDir
  let some ws ← (Lake.loadWorkspace {lakeEnv := env, wsDir := dir}).toBaseIO
    | throw <| IO.userError "could not load the Lake workspace"
  let mut names : Array String := #[]
  if let some target := target then
    if target.startsWith "+" then
      let n := (target.drop 1).toString.toName
      unless (ws.findTargetModule? n).isSome do throw <| IO.userError s!"unknown module {n}"
      names := #[n.toString]
    else
      let path ← IO.FS.realPath target
      let some m := ws.findModuleBySrc? path <|>
          ws.root.leanExes.findSome? (fun e => if e.root.leanFile.normalize == path.normalize then some e.root else none)
        | throw <| IO.userError s!"file is not a Lake module: {target}"
      names := #[m.name.toString]
  else
    for lib in ws.root.leanLibs do
      for m in ← lib.getModuleArray do names := names.push m.name.toString
    for exe in ws.root.leanExes do names := names.push exe.root.name.toString
  return Json.mkObj [("targets", toJson names), ("searchPath", toJson ws.leanPath),
    ("sysroot", toJson lean.sysroot), ("githash", toJson Lean.githash)]

end Leck
