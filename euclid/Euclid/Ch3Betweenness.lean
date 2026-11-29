import Euclid.Ch2Congruence

/-!
# Chapter 3 — Betweenness

How `─ ─` behaves: symmetry, and the "exchange" and "transitivity" rules that
let you combine facts about four points on a line.
-/

namespace TarskiPlane

variable {P : Type u} [Geometry P] [TarskiPlane P]
variable {a b c d x : P}

/-- **Satz 3.1** An endpoint lies between: `a ─ b ─ b`. -/
theorem bet_trivial (a b : P) : a ─ b ─ b := by
  -- Extend `ab` past `b` by zero length, landing at `x`.
  obtain ⟨x, hbet, hlen⟩ := segment_construction b b b a
  -- Zero extension means `x` is `b`.
  obtain rfl : b = x := cong_identity b x b hlen
  exact hbet

/-- **Satz 3.2** Betweenness doesn't care about direction. -/
theorem bet_symm (h : a ─ b ─ c) : c ─ b ─ a := by
  -- Pasch, using `a ─ b ─ c` and the trivial `b ─ c ─ c`, gives a point `x`
  -- with `b ─ x ─ b` and `c ─ x ─ a`.
  obtain ⟨x, hbxb, hcxa⟩ := inner_pasch a b c b c h (bet_trivial b c)
  -- Only `b` is between `b` and `b`.
  obtain rfl : b = x := bet_identity b x hbxb
  exact hcxa

/-- **Satz 3.3** The other endpoint lies between too: `a ─ a ─ b`. -/
theorem bet_trivial_left (a b : P) : a ─ a ─ b :=
  bet_symm (bet_trivial b a)

/-- **Satz 3.4** If `b` is between `a` and `c`, and `a` is between `b` and `c`,
then `a` and `b` are the same point. -/
theorem bet_antisymm (h₁ : a ─ b ─ c) (h₂ : b ─ a ─ c) : a = b := by
  -- Pasch gives `x` with `b ─ x ─ b` and `a ─ x ─ a`, so `x = b` and `x = a`.
  obtain ⟨x, hbxb, haxa⟩ := inner_pasch a b c b a h₁ h₂
  obtain rfl : b = x := bet_identity b x hbxb
  exact bet_identity a b haxa

/-! ## Four points on a line

Picture each lemma as points on a line, read left to right:

    a ── b ── c ── d
-/

/-- **Satz 3.5** Inner transitivity: from `a─b─d` and `b─c─d`, get `a─b─c`. -/
theorem bet_inner_trans (h₁ : a ─ b ─ d) (h₂ : b ─ c ─ d) : a ─ b ─ c := by
  -- Pasch gives `x` with `b ─ x ─ b` (so `x = b`) and `c ─ x ─ a`.
  obtain ⟨x, hbxb, hcxa⟩ := inner_pasch a b d b c h₁ h₂
  obtain rfl : b = x := bet_identity b x hbxb
  exact bet_symm hcxa

/-- **Satz 3.6** Exchange: from `a─b─c` and `a─c─d`, get `b─c─d`. -/
theorem bet_exchange_right (h₁ : a ─ b ─ c) (h₂ : a ─ c ─ d) : b ─ c ─ d :=
  -- Read both facts backwards and use inner transitivity: d─c─a, c─b─a ⟹ d─c─b.
  bet_symm (bet_inner_trans (bet_symm h₂) (bet_symm h₁))

/-- **Satz 3.7** Outer transitivity: from `a─b─c`, `b─c─d` and `b ≠ c`, get `a─c─d`. -/
theorem bet_outer_trans_right (h₁ : a ─ b ─ c) (h₂ : b ─ c ─ d) (hbc : b ≠ c) :
    a ─ c ─ d := by
  -- Extend `ac` past `c` by the length `cd`, landing at `x`.
  obtain ⟨x, hacx, hcx⟩ := segment_construction c c d a
  -- Then `b ─ c ─ x` as well.
  have hbcx : b ─ c ─ x := bet_exchange_right h₁ hacx
  -- Both `x` and `d` extend `bc` past `c` by length `cd`, so they're the same point.
  obtain rfl : x = d := construction_unique hbc hbcx hcx h₂ (cong_refl c d)
  exact hacx

/-- Exchange: from `a─b─d` and `b─c─d`, get `a─c─d`. -/
theorem bet_exchange_left (h₁ : a ─ b ─ d) (h₂ : b ─ c ─ d) : a ─ c ─ d := by
  by_cases hbc : b = c
  · -- If `b = c`, the claim is `h₁`.
    subst hbc; exact h₁
  · -- Otherwise `a─b─c` by inner transitivity, then outer transitivity.
    exact bet_outer_trans_right (bet_inner_trans h₁ h₂) h₂ hbc

/-- Exchange: from `a─b─c` and `a─c─d`, get `a─b─d`. -/
theorem bet_exchange_outer (h₁ : a ─ b ─ c) (h₂ : a ─ c ─ d) : a ─ b ─ d :=
  -- Read backwards: d─c─a and c─b─a give d─b─a.
  bet_symm (bet_exchange_left (bet_symm h₂) (bet_symm h₁))

/-- Outer transitivity: from `a─b─c`, `b─c─d` and `b ≠ c`, get `a─b─d`. -/
theorem bet_outer_trans_left (h₁ : a ─ b ─ c) (h₂ : b ─ c ─ d) (hbc : b ≠ c) :
    a ─ b ─ d :=
  bet_exchange_outer h₁ (bet_outer_trans_right h₁ h₂ hbc)

/-! ## There is enough room -/

/-- **Satz 3.13** The plane contains two different points. -/
theorem exists_ne : ∃ a b : P, a ≠ b := by
  -- Take three non-collinear points `a, b, c`.
  obtain ⟨a, b, c, not_abc, -, -⟩ := (lower_dim : ∃ a b c : P, _)
  refine ⟨a, b, fun hab => ?_⟩
  -- If `a = b`, then `a ─ a ─ c` would contradict non-collinearity.
  subst hab
  exact not_abc (bet_trivial_left a c)

/-- Every point has some other point. -/
theorem exists_ne_of (p : P) : ∃ q, p ≠ q := by
  obtain ⟨a, b, hab⟩ := (exists_ne : ∃ a b : P, a ≠ b)
  -- `p` differs from `a`, or else it's `a` and differs from `b`.
  by_cases hpa : p = a
  · subst hpa; exact ⟨b, hab⟩
  · exact ⟨a, hpa⟩

/-- **Satz 3.14** Every segment `ab` can be extended past `b` to a new point. -/
theorem exists_extension (a b : P) : ∃ x, a ─ b ─ x ∧ b ≠ x := by
  -- Pick some `c ≠ b` and extend `ab` past `b` by the nonzero length `bc`.
  obtain ⟨c, hbc⟩ := exists_ne_of b
  obtain ⟨x, hbet, hlen⟩ := segment_construction b b c a
  refine ⟨x, hbet, fun hbx => hbc ?_⟩
  -- If `x = b`, the extension `bb` would have length `bc`, forcing `b = c`.
  subst hbx
  exact cong_reverse_identity hlen

end TarskiPlane
