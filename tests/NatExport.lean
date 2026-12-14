/- Check the C interface separately from the wire decoder. This catches a
   missing optional object, a silent fallback, and a reversed/padded limb. -/
@[extern "leck_nat_limbs"]
opaque exportWords (n : @& Nat) : ByteArray

private def check (enabled : Bool) (n : Nat) : IO Unit := do
  let bytes := exportWords n
  if !enabled || n < 2^(System.Platform.numBits - 1) then
    unless bytes.isEmpty do throw <| IO.userError "expected portable encoding"
    return
  let count := (n.log2 / 64 + 1) * 8
  unless bytes.size == count do throw <| IO.userError "incorrect bulk length"
  let mut rest := n
  for byte in bytes.data do
    unless byte == rest.toUInt8 do throw <| IO.userError "incorrect little-endian byte"
    rest := rest >>> 8
  unless rest == 0 do throw <| IO.userError "truncated high bytes"

def main : IO Unit := do
  let enabled := !((← IO.getEnv "LECK_GMP_INCLUDE").getD "").isEmpty
  for n in [0, 1, 2^31, 2^63 - 1, 2^63] do check enabled n
  for k in [64, 65, 127, 128, 129, 255, 512, 4031, 4032, 4033, 4095, 4096, 4097, 8193] do
    let x := 1 <<< k
    for n in [x - 1, x, x + 1, x + (1 <<< (k / 2)) + 0x89abcdef01234567] do
      check enabled n
  let mut n := 1
  for _ in [:80] do
    n := n * 0x9e3779b97f4a7c15 + 37
    check enabled n
  IO.println s!"natural export tested (bulk enabled = {enabled})"
