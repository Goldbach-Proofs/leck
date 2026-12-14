import Lake
open Lake DSL System

package leck_native

input_file natBytesSrc where
  path := "nat_bytes.c"
  text := true

-- Use the pinned Lean compiler and its own runtime. Only a build explicitly
-- supplied with matching headers may call the runtime's GMP interface.
target natBytes pkg : FilePath := do
  let src ← natBytesSrc.fetch
  let mut flags := #["-O2"]
  if !Platform.isWindows then flags := flags.push "-fPIC"
  if let some dir ← IO.getEnv "LECK_GMP_INCLUDE" then
    unless dir.isEmpty do
      flags := flags ++ #["-DLECK_GMP_EXPORT", "-idirafter", dir]
  buildO (pkg.buildDir / "nat_bytes.o") src #[] flags (← getLeanc) getLeanTrace
