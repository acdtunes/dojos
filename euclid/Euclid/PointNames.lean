import Lean

/-!
# Writing segments as `AB`

Lean reads `AB` as a single name. These helpers let notation split it into
the points `A` and `B`, and join them back when Lean displays a goal.
A new point starts at every letter; primes, digits and subscripts continue
it, so `A'B₁` is the two points `A'` and `B₁`.
-/

namespace PointNames

open Lean

/-- Split a name like `A'B₁C` into the point names `A'`, `B₁`, `C`. -/
def split (n : Name) : Option (List Name) :=
  match n with
  | .str .anonymous s =>
    let isCont (c : Char) := c == '\'' || c.isDigit || ('₀' ≤ c && c ≤ '₉')
    let rec go : List Char → List String → Option (List String)
      | [], acc => some acc.reverse
      | c :: cs, acc =>
        if isCont c then
          match acc with
          | [] => none
          | p :: ps => go cs (p.push c :: ps)
        else if c.isAlpha then go cs (c.toString :: acc)
        else none
    (go s.toList []).map (·.map Name.mkSimple)
  | _ => none

/-- Split identifier `s` into exactly `k` point identifiers. Each one gets the
source range of its own letters, so hovering and the unused-variable linter
see the individual points. -/
def expand (s : TSyntax `ident) (k : Nat) : MacroM (Array (TSyntax `ident)) := do
  let some ns := split s.getId
    | Macro.throwErrorAt s "expected point names, like AB"
  unless ns.length == k do
    Macro.throwErrorAt s s!"expected {k} points here, like {"ABCD".take k}"
  let some start := s.raw.getPos? | return (ns.map (mkIdentFrom s ·)).toArray
  let mut pos := start
  let mut out := #[]
  for n in ns do
    let stop := pos + ⟨n.toString.utf8ByteSize⟩
    let info := SourceInfo.original "".toSubstring pos "".toSubstring stop
    out := out.push ⟨Syntax.ident info n.toString.toSubstring n []⟩
    pos := stop
  return out

/-- Join point identifiers back into one (`A`, `B` ↦ `AB`) for display.
Fails unless every argument is a plain one-point name. -/
def join (xs : Array Syntax) : Option (TSyntax `ident) := do
  let mut s := ""
  for x in xs do
    let .ident _ _ (.str .anonymous p) _ := x | none
    let some [_] := split (.mkSimple p) | none
    s := s ++ p
  return mkIdent (.mkSimple s)

end PointNames
