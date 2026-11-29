import Euclid.Axioms

/-!
# Chapter 2 — Congruence of segments

`≅` behaves exactly like "has the same length", even though lengths are
never defined. Numbering follows Schwabhäuser–Szmielew–Tarski (SST).
-/

namespace TarskiPlane

variable {P : Type u} [Geometry P] [TarskiPlane P]
variable {a b c d e f q x y a' b' c' : P}

/-- **Satz 2.1** Every segment is as long as itself. -/
theorem cong_refl (a b : P) : a b ≅ a b :=
  -- ba ≅ ab and ba ≅ ab, so (A2) ab ≅ ab.
  cong_inner_trans b a a b a b (cong_pseudo_refl b a) (cong_pseudo_refl b a)

/-- **Satz 2.2** If ab is as long as cd, then cd is as long as ab. -/
theorem cong_symm (h : a b ≅ c d) : c d ≅ a b :=
  cong_inner_trans a b c d a b h (cong_refl a b)

/-- **Satz 2.3** Equal lengths chain together. -/
theorem cong_trans (h₁ : a b ≅ c d) (h₂ : c d ≅ e f) : a b ≅ e f :=
  cong_inner_trans c d a b e f (cong_symm h₁) h₂

/-- **Satz 2.4** Flipping the first segment doesn't change its length. -/
theorem cong_left_comm (h : a b ≅ c d) : b a ≅ c d :=
  cong_trans (cong_pseudo_refl b a) h

/-- **Satz 2.5** Flipping the second segment doesn't change its length. -/
theorem cong_right_comm (h : a b ≅ c d) : a b ≅ d c :=
  cong_trans h (cong_pseudo_refl c d)

/-- **Satz 2.14** Flipping both segments. -/
theorem cong_comm (h : a b ≅ c d) : b a ≅ d c :=
  cong_right_comm (cong_left_comm h)

/-- **Satz 2.8** All zero-length segments are equally long. -/
theorem cong_trivial (a b : P) : a a ≅ b b := by
  -- Extend some segment past `a` by length `bb`, landing at `x`.
  obtain ⟨x, -, hx⟩ := segment_construction a b b b
  -- `ax ≅ bb` has zero length, so `x` is `a` itself.
  obtain rfl : a = x := cong_identity a x b hx
  exact hx

/-- **Satz 2.13** A segment as long as a single point is a single point. -/
theorem cong_reverse_identity (h : a a ≅ c d) : c = d :=
  cong_identity c d a (cong_symm h)

/-- **Satz 2.11** Segment addition: if `ab ≅ a'b'` and `bc ≅ b'c'`, with `b` between
`a, c` and `b'` between `a', c'`, then the whole segments match: `ac ≅ a'c'`. -/
theorem segment_addition (hb : a ─ b ─ c) (hb' : a' ─ b' ─ c')
    (hab : a b ≅ a' b') (hbc : b c ≅ b' c') : a c ≅ a' c' := by
  by_cases h : a = b
  · -- If `a = b` then `a'b'` has zero length, so `a' = b'`, and `bc ≅ b'c'` is the claim.
    subst h
    obtain rfl := cong_reverse_identity hab
    exact hbc
  · -- Otherwise apply the five-segment axiom to (a─b─c, a) and (a'─b'─c', a').
    have : c a ≅ c' a' :=
      five_segment a b c a a' b' c' a' h hb hb' hab hbc (cong_trivial a a') (cong_comm hab)
    exact cong_comm this

/-- **Satz 2.12** Extending a segment `qa` past `a` by a given length
lands at exactly one point. -/
theorem construction_unique (hqa : q ≠ a)
    (hx : q ─ a ─ x) (hx_len : a x ≅ b c)
    (hy : q ─ a ─ y) (hy_len : a y ≅ b c) : x = y := by
  -- Both extensions have the same length.
  have hxy : a x ≅ a y := cong_trans hx_len (cong_symm hy_len)
  -- Five-segment axiom on the configurations (q─a─x, y) and (q─a─y, y):
  -- every distance matches, so xy ≅ yy.
  have : x y ≅ y y := five_segment q a x y q a y y hqa hx hy
    (cong_refl q a) hxy (cong_refl q y) (cong_refl a y)
  -- `xy` has zero length, so x = y.
  exact cong_identity x y y this

end TarskiPlane
