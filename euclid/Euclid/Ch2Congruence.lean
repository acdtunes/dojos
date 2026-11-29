import Euclid.Axioms

/-!
# Chapter 2 — Congruence of segments

`≅` behaves exactly like "has the same length", even though lengths are
never defined. Numbering follows Schwabhäuser–Szmielew–Tarski (SST).
-/

namespace TarskiPlane

variable {Point : Type u} [Geometry Point] [TarskiPlane Point]
variable {A B C D E F Q X Y A' B' C' : Point}

/-- **Satz 2.1** Every segment is as long as itself. -/
theorem cong_refl (A B : Point) : AB ≅ AB :=
  -- BA ≅ AB and BA ≅ AB, so (A2) AB ≅ AB.
  cong_inner_trans B A A B A B (cong_pseudo_refl B A) (cong_pseudo_refl B A)

/-- **Satz 2.2** If AB is as long as CD, then CD is as long as AB. -/
theorem cong_symm (h : AB ≅ CD) : CD ≅ AB :=
  cong_inner_trans A B C D A B h (cong_refl A B)

/-- **Satz 2.3** Equal lengths chain together. -/
theorem cong_trans (h₁ : AB ≅ CD) (h₂ : CD ≅ EF) : AB ≅ EF :=
  cong_inner_trans C D A B E F (cong_symm h₁) h₂

/-- **Satz 2.4** Flipping the first segment doesn't change its length. -/
theorem cong_left_comm (h : AB ≅ CD) : BA ≅ CD :=
  cong_trans (cong_pseudo_refl B A) h

/-- **Satz 2.5** Flipping the second segment doesn't change its length. -/
theorem cong_right_comm (h : AB ≅ CD) : AB ≅ DC :=
  cong_trans h (cong_pseudo_refl C D)

/-- **Satz 2.14** Flipping both segments. -/
theorem cong_comm (h : AB ≅ CD) : BA ≅ DC :=
  cong_right_comm (cong_left_comm h)

/-- **Satz 2.8** All zero-length segments are equally long. -/
theorem cong_trivial (A B : Point) : AA ≅ BB := by
  -- Extend some segment past `A` by length `BB`, landing at `X`.
  obtain ⟨X, -, hx⟩ := segment_construction A B B B
  -- `AX ≅ BB` has zero length, so `X` is `A` itself.
  obtain rfl : A = X := cong_identity A X B hx
  exact hx

/-- **Satz 2.13** A segment as long as a single point is a single point. -/
theorem cong_reverse_identity (h : AA ≅ CD) : C = D :=
  cong_identity C D A (cong_symm h)

/-- **Satz 2.11** Segment addition: if `AB ≅ A'B'` and `BC ≅ B'C'`, with `B` between
`A, C` and `B'` between `A', C'`, then the whole segments match: `AC ≅ A'C'`. -/
theorem segment_addition (hb : A ─ B ─ C) (hb' : A' ─ B' ─ C')
    (hab : AB ≅ A'B') (hbc : BC ≅ B'C') : AC ≅ A'C' := by
  by_cases h : A = B
  · -- If `A = B` then `A'B'` has zero length, so `A' = B'`, and `BC ≅ B'C'` is the claim.
    subst h
    obtain rfl := cong_reverse_identity hab
    exact hbc
  · -- Otherwise apply the five-segment axiom to (A─B─C, A) and (A'─B'─C', A').
    have : CA ≅ C'A' :=
      five_segment A B C A A' B' C' A' h hb hb' hab hbc (cong_trivial A A') (cong_comm hab)
    exact cong_comm this

/-- **Satz 2.12** Extending a segment `QA` past `A` by a given length
lands at exactly one point. -/
theorem construction_unique (hqa : Q ≠ A)
    (hx : Q ─ A ─ X) (hx_len : AX ≅ BC)
    (hy : Q ─ A ─ Y) (hy_len : AY ≅ BC) : X = Y := by
  -- Both extensions have the same length.
  have hxy : AX ≅ AY := cong_trans hx_len (cong_symm hy_len)
  -- Five-segment axiom on the configurations (Q─A─X, Y) and (Q─A─Y, Y):
  -- every distance matches, so XY ≅ YY.
  have : XY ≅ YY := five_segment Q A X Y Q A Y Y hqa hx hy
    (cong_refl Q A) hxy (cong_refl Q Y) (cong_refl A Y)
  -- `XY` has zero length, so X = Y.
  exact cong_identity X Y Y this

end TarskiPlane
