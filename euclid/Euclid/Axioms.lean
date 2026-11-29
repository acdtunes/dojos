import Euclid.PointNames

/-!
# Tarski's axioms for plane Euclidean geometry

Points are the only objects. There are two undefined relations between them:

* `A ─ B ─ C`  —  *B lies between A and C* (on the segment, endpoints allowed)
* `AB ≅ CD`    —  *segment AB has the same length as segment CD*

Nothing else is assumed: no lines, no angles, no numbers. All meaning
comes from the axioms below. (Tarski's continuity axiom is omitted.)
-/

universe u

/-! ## The two primitive relations -/

/-- A type of points equipped with betweenness and congruence. -/
class Geometry (Point : Type u) where
  /-- `B` lies between `A` and `C`. Written `A ─ B ─ C`. -/
  Bet  : Point → Point → Point → Prop
  /-- Segment `AB` is as long as segment `CD`. Written `AB ≅ CD`. -/
  Cong : Point → Point → Point → Point → Prop

/-- `A ─ B ─ C` : `B` lies between `A` and `C`. -/
notation:50 A:51 " ─ " B:51 " ─ " C:51 => Geometry.Bet A B C

/-- `AB ≅ CD` : segment `AB` is as long as segment `CD`. -/
syntax:50 ident " ≅ " ident : term
macro_rules
  | `($s:ident ≅ $t:ident) => do
    let p ← PointNames.expand s 2
    let q ← PointNames.expand t 2
    `(Geometry.Cong $(p[0]!) $(p[1]!) $(q[0]!) $(q[1]!))

/-- Fallback for points that aren't plain names: `(f X) Y ≅ C D`.
(`colGt` stops it from swallowing the next line of a proof.) -/
syntax:50 term:max ppSpace colGt term:max " ≅ " term:max ppSpace colGt term:max : term
macro_rules | `($a $b ≅ $c $d) => `(Geometry.Cong $a $b $c $d)

/-- Display `Geometry.Cong A B C D` as `AB ≅ CD` in goals. -/
@[app_unexpander Geometry.Cong]
def unexpandCong : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b $c $d) =>
    match PointNames.join #[a, b], PointNames.join #[c, d] with
    | some s, some t => `($s:ident ≅ $t:ident)
    | _, _ => `($a $b ≅ $c $d)
  | _ => throw ()

/-! ## The axioms -/

/-- The relations `─ ─` and `≅` obey Tarski's axioms. -/
class TarskiPlane (Point : Type u) [Geometry Point] : Prop where

  /-- A1. A segment is as long as itself read backwards. -/
  cong_pseudo_refl : ∀ A B : Point,
    AB ≅ BA

  /-- A2. Two segments both as long as `AB` are as long as each other. -/
  cong_inner_trans : ∀ A B C D E F : Point,
    AB ≅ CD → AB ≅ EF → CD ≅ EF

  /-- A3. A segment as long as a single point is a single point. -/
  cong_identity : ∀ A B C : Point,
    AB ≅ CC → A = B

  /-- A4. Any segment `QA` can be extended past `A` by any length `BC`. -/
  segment_construction : ∀ A B C Q : Point,
    ∃ X, Q ─ A ─ X ∧ AX ≅ BC

  /-- A5. Five-segment axiom (plays the role of side-angle-side): two matching
  configurations `A─B─C` with `D`, and `A'─B'─C'` with `D'`, have `CD ≅ C'D'`. -/
  five_segment : ∀ A B C D A' B' C' D' : Point, A ≠ B →
    A ─ B ─ C → A' ─ B' ─ C' →
    AB ≅ A'B' → BC ≅ B'C' → AD ≅ A'D' → BD ≅ B'D' →
    CD ≅ C'D'

  /-- A6. The only point between `A` and `A` is `A`. -/
  bet_identity : ∀ A B : Point,
    A ─ B ─ A → A = B

  /-- A7. Pasch: in triangle `ABC`, the segments from `A` to a point `Q`
  on side `BC`, and from `B` to a point `P` on side `AC`, cross. -/
  inner_pasch : ∀ A B C P Q : Point,
    A ─ P ─ C → B ─ Q ─ C → ∃ X, P ─ X ─ B ∧ Q ─ X ─ A

  /-- A8. There are three points not on a common line (at least 2 dimensions). -/
  lower_dim : ∃ A B C : Point,
    ¬(A ─ B ─ C) ∧ ¬(B ─ C ─ A) ∧ ¬(C ─ A ─ B)

  /-- A9. Three points equidistant from two distinct points are on a line
  (at most 2 dimensions). -/
  upper_dim : ∀ A B C P Q : Point, P ≠ Q →
    AP ≅ AQ → BP ≅ BQ → CP ≅ CQ →
    A ─ B ─ C ∨ B ─ C ─ A ∨ C ─ A ─ B

  /-- A10. Euclid's parallel axiom (Tarski's form): through a point `T` inside
  angle `BAC`, some line meets both arms of the angle. -/
  euclid : ∀ A B C D T : Point, A ─ D ─ T → B ─ D ─ C → A ≠ D →
    ∃ X Y, A ─ B ─ X ∧ A ─ C ─ Y ∧ X ─ T ─ Y
