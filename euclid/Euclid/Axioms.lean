/-!
# Tarski's axioms for plane Euclidean geometry

Points are the only objects. There are two undefined relations between them:

* `a ─ b ─ c`  —  *b lies between a and c* (on the segment, endpoints allowed)
* `a b ≅ c d`  —  *segment ab has the same length as segment cd*

Nothing else is assumed: no lines, no angles, no numbers. All meaning
comes from the axioms below. (Tarski's continuity axiom is omitted.)
-/

universe u

class TarskiPlane (P : Type u) where
  /-- `Bet a b c`: point `b` lies between `a` and `c`. Written `a ─ b ─ c`. -/
  Bet  : P → P → P → Prop
  /-- `Cong a b c d`: segment `ab` is as long as segment `cd`. Written `a b ≅ c d`. -/
  Cong : P → P → P → P → Prop

  /-- A1. A segment is as long as itself read backwards: `ab ≅ ba`. -/
  cong_pseudo_refl : ∀ a b, Cong a b b a

  /-- A2. Two segments that are both as long as `ab` are as long as each other. -/
  cong_inner_trans : ∀ a b p q r s, Cong a b p q → Cong a b r s → Cong p q r s

  /-- A3. A segment as long as a single point is a single point. -/
  cong_identity : ∀ a b c, Cong a b c c → a = b

  /-- A4. Any segment `qa` can be extended past `a` by any length `bc`. -/
  segment_construction : ∀ a b c q, ∃ x, Bet q a x ∧ Cong a x b c

  /-- A5. Five-segment axiom (plays the role of side-angle-side):
  two matching configurations `a─b─c, d` and `a'─b'─c', d'` have `cd ≅ c'd'`. -/
  five_segment : ∀ a b c d a' b' c' d', a ≠ b →
    Bet a b c → Bet a' b' c' →
    Cong a b a' b' → Cong b c b' c' → Cong a d a' d' → Cong b d b' d' →
    Cong c d c' d'

  /-- A6. The only point between `a` and `a` is `a`. -/
  bet_identity : ∀ a b, Bet a b a → a = b

  /-- A7. Pasch: in a triangle `abc`, the segments from `a` to a point `q`
  on side `bc`, and from `b` to a point `p` on side `ac`, cross. -/
  inner_pasch : ∀ a b c p q, Bet a p c → Bet b q c → ∃ x, Bet p x b ∧ Bet q x a

  /-- A8. There are three points not on a common line (at least 2 dimensions). -/
  lower_dim : ∃ a b c, ¬Bet a b c ∧ ¬Bet b c a ∧ ¬Bet c a b

  /-- A9. Three points equidistant from two distinct points are on a line
  (at most 2 dimensions). -/
  upper_dim : ∀ a b c p q, p ≠ q → Cong a p a q → Cong b p b q → Cong c p c q →
    Bet a b c ∨ Bet b c a ∨ Bet c a b

  /-- A10. Euclid's parallel axiom (Tarski's form): through a point `t` inside
  angle `bac`, some line meets both arms of the angle. -/
  euclid : ∀ a b c d t, Bet a d t → Bet b d c → a ≠ d →
    ∃ x y, Bet a b x ∧ Bet a c y ∧ Bet x t y

namespace TarskiPlane

/-- `a ─ b ─ c` : `b` lies between `a` and `c`. -/
notation:50 a:51 " ─ " b:51 " ─ " c:51 => TarskiPlane.Bet a b c

/-- `a b ≅ c d` : segment `ab` is as long as segment `cd`. -/
syntax:50 term:max ppSpace colGt term:max " ≅ " term:max ppSpace colGt term:max : term
macro_rules | `($a $b ≅ $c $d) => `(TarskiPlane.Cong $a $b $c $d)

/-- Display `Cong a b c d` as `a b ≅ c d` in goals. -/
@[app_unexpander TarskiPlane.Cong]
def unexpandCong : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b $c $d) => `($a $b ≅ $c $d)
  | _ => throw ()

end TarskiPlane
