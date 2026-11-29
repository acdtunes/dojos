/-!
# Tarski's axioms for plane Euclidean geometry

Points are the only objects. There are two undefined relations between them:

* `a ─ b ─ c`  —  *b lies between a and c* (on the segment, endpoints allowed)
* `a b ≅ c d`  —  *segment ab has the same length as segment cd*

Nothing else is assumed: no lines, no angles, no numbers. All meaning
comes from the axioms below. (Tarski's continuity axiom is omitted.)
-/

universe u

/-! ## The two primitive relations -/

/-- A type of points equipped with betweenness and congruence. -/
class Geometry (P : Type u) where
  /-- `b` lies between `a` and `c`. Written `a ─ b ─ c`. -/
  Bet  : P → P → P → Prop
  /-- Segment `ab` is as long as segment `cd`. Written `a b ≅ c d`. -/
  Cong : P → P → P → P → Prop

/-- `a ─ b ─ c` : `b` lies between `a` and `c`. -/
notation:50 a:51 " ─ " b:51 " ─ " c:51 => Geometry.Bet a b c

/-- `a b ≅ c d` : segment `ab` is as long as segment `cd`.
(`colGt` stops the notation from swallowing the next line of a proof.) -/
syntax:50 term:max ppSpace colGt term:max " ≅ " term:max ppSpace colGt term:max : term
macro_rules | `($a $b ≅ $c $d) => `(Geometry.Cong $a $b $c $d)

/-- Display `Geometry.Cong a b c d` as `a b ≅ c d` in goals. -/
@[app_unexpander Geometry.Cong]
def unexpandCong : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b $c $d) => `($a $b ≅ $c $d)
  | _ => throw ()

/-! ## The axioms -/

/-- The relations `─ ─` and `≅` obey Tarski's axioms. -/
class TarskiPlane (P : Type u) [Geometry P] : Prop where

  /-- A1. A segment is as long as itself read backwards. -/
  cong_pseudo_refl : ∀ a b : P,
    a b ≅ b a

  /-- A2. Two segments both as long as `ab` are as long as each other. -/
  cong_inner_trans : ∀ a b p q r s : P,
    a b ≅ p q → a b ≅ r s → p q ≅ r s

  /-- A3. A segment as long as a single point is a single point. -/
  cong_identity : ∀ a b c : P,
    a b ≅ c c → a = b

  /-- A4. Any segment `qa` can be extended past `a` by any length `bc`. -/
  segment_construction : ∀ a b c q : P,
    ∃ x, q ─ a ─ x ∧ a x ≅ b c

  /-- A5. Five-segment axiom (plays the role of side-angle-side):
  two matching configurations `a─b─c, d` and `a'─b'─c', d'` have `cd ≅ c'd'`. -/
  five_segment : ∀ a b c d a' b' c' d' : P, a ≠ b →
    a ─ b ─ c → a' ─ b' ─ c' →
    a b ≅ a' b' → b c ≅ b' c' → a d ≅ a' d' → b d ≅ b' d' →
    c d ≅ c' d'

  /-- A6. The only point between `a` and `a` is `a`. -/
  bet_identity : ∀ a b : P,
    a ─ b ─ a → a = b

  /-- A7. Pasch: in a triangle `abc`, the segments from `a` to a point `q`
  on side `bc`, and from `b` to a point `p` on side `ac`, cross. -/
  inner_pasch : ∀ a b c p q : P,
    a ─ p ─ c → b ─ q ─ c → ∃ x, p ─ x ─ b ∧ q ─ x ─ a

  /-- A8. There are three points not on a common line (at least 2 dimensions). -/
  lower_dim : ∃ a b c : P,
    ¬(a ─ b ─ c) ∧ ¬(b ─ c ─ a) ∧ ¬(c ─ a ─ b)

  /-- A9. Three points equidistant from two distinct points are on a line
  (at most 2 dimensions). -/
  upper_dim : ∀ a b c p q : P, p ≠ q →
    a p ≅ a q → b p ≅ b q → c p ≅ c q →
    a ─ b ─ c ∨ b ─ c ─ a ∨ c ─ a ─ b

  /-- A10. Euclid's parallel axiom (Tarski's form): through a point `t` inside
  angle `bac`, some line meets both arms of the angle. -/
  euclid : ∀ a b c d t : P, a ─ d ─ t → b ─ d ─ c → a ≠ d →
    ∃ x y, a ─ b ─ x ∧ a ─ c ─ y ∧ x ─ t ─ y
