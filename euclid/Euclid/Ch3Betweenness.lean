import Euclid.Ch2Congruence

/-!
# Chapter 3 — Betweenness

How `─ ─` behaves: symmetry, and the "exchange" and "transitivity" rules that
let you combine facts about four points on a line.
-/

namespace TarskiPlane

variable {Point : Type u} [Geometry Point] [TarskiPlane Point]
variable {A B C D X : Point}

/-- **Satz 3.1** An endpoint lies between: `A ─ B ─ B`. -/
theorem bet_trivial (A B : Point) : A ─ B ─ B := by
  -- Extend `AB` past `B` by zero length, landing at `X`.
  obtain ⟨X, hbet, hlen⟩ := segment_construction B B B A
  -- Zero extension means `X` is `B`.
  obtain rfl : B = X := cong_identity B X B hlen
  exact hbet

/-- **Satz 3.2** Betweenness doesn't care about direction. -/
theorem bet_symm (h : A ─ B ─ C) : C ─ B ─ A := by
  -- Pasch, using `A ─ B ─ C` and the trivial `B ─ C ─ C`, gives a point `X`
  -- with `B ─ X ─ B` and `C ─ X ─ A`.
  obtain ⟨X, hbxb, hcxa⟩ := inner_pasch A B C B C h (bet_trivial B C)
  -- Only `B` is between `B` and `B`.
  obtain rfl : B = X := bet_identity B X hbxb
  exact hcxa

/-- **Satz 3.3** The other endpoint lies between too: `A ─ A ─ B`. -/
theorem bet_trivial_left (A B : Point) : A ─ A ─ B :=
  bet_symm (bet_trivial B A)

/-- **Satz 3.4** If `B` is between `A` and `C`, and `A` is between `B` and `C`,
then `A` and `B` are the same point. -/
theorem bet_antisymm (h₁ : A ─ B ─ C) (h₂ : B ─ A ─ C) : A = B := by
  -- Pasch gives `X` with `B ─ X ─ B` and `A ─ X ─ A`, so `X = B` and `X = A`.
  obtain ⟨X, hbxb, haxa⟩ := inner_pasch A B C B A h₁ h₂
  obtain rfl : B = X := bet_identity B X hbxb
  exact bet_identity A B haxa

/-! ## Four points on a line

Picture each lemma as points on a line, read left to right:

    A ── B ── C ── D
-/

/-- **Satz 3.5** Inner transitivity: from `A─B─D` and `B─C─D`, get `A─B─C`. -/
theorem bet_inner_trans (h₁ : A ─ B ─ D) (h₂ : B ─ C ─ D) : A ─ B ─ C := by
  -- Pasch gives `X` with `B ─ X ─ B` (so `X = B`) and `C ─ X ─ A`.
  obtain ⟨X, hbxb, hcxa⟩ := inner_pasch A B D B C h₁ h₂
  obtain rfl : B = X := bet_identity B X hbxb
  exact bet_symm hcxa

/-- **Satz 3.6** Exchange: from `A─B─C` and `A─C─D`, get `B─C─D`. -/
theorem bet_exchange_right (h₁ : A ─ B ─ C) (h₂ : A ─ C ─ D) : B ─ C ─ D :=
  -- Read both facts backwards and use inner transitivity: D─C─A, C─B─A ⟹ D─C─B.
  bet_symm (bet_inner_trans (bet_symm h₂) (bet_symm h₁))

/-- **Satz 3.7** Outer transitivity: from `A─B─C`, `B─C─D` and `B ≠ C`, get `A─C─D`. -/
theorem bet_outer_trans_right (h₁ : A ─ B ─ C) (h₂ : B ─ C ─ D) (hbc : B ≠ C) :
    A ─ C ─ D := by
  -- Extend `AC` past `C` by the length `CD`, landing at `X`.
  obtain ⟨X, hacx, hcx⟩ := segment_construction C C D A
  -- Then `B ─ C ─ X` as well.
  have hbcx : B ─ C ─ X := bet_exchange_right h₁ hacx
  -- Both `X` and `D` extend `BC` past `C` by length `CD`, so they're the same point.
  obtain rfl : X = D := construction_unique hbc hbcx hcx h₂ (cong_refl C D)
  exact hacx

/-- Exchange: from `A─B─D` and `B─C─D`, get `A─C─D`. -/
theorem bet_exchange_left (h₁ : A ─ B ─ D) (h₂ : B ─ C ─ D) : A ─ C ─ D := by
  by_cases hbc : B = C
  · -- If `B = C`, the claim is `h₁`.
    subst hbc; exact h₁
  · -- Otherwise `A─B─C` by inner transitivity, then outer transitivity.
    exact bet_outer_trans_right (bet_inner_trans h₁ h₂) h₂ hbc

/-- Exchange: from `A─B─C` and `A─C─D`, get `A─B─D`. -/
theorem bet_exchange_outer (h₁ : A ─ B ─ C) (h₂ : A ─ C ─ D) : A ─ B ─ D :=
  -- Read backwards: D─C─A and C─B─A give D─B─A.
  bet_symm (bet_exchange_left (bet_symm h₂) (bet_symm h₁))

/-- Outer transitivity: from `A─B─C`, `B─C─D` and `B ≠ C`, get `A─B─D`. -/
theorem bet_outer_trans_left (h₁ : A ─ B ─ C) (h₂ : B ─ C ─ D) (hbc : B ≠ C) :
    A ─ B ─ D :=
  bet_exchange_outer h₁ (bet_outer_trans_right h₁ h₂ hbc)

/-! ## There is enough room -/

/-- **Satz 3.13** The plane contains two different points. -/
theorem exists_ne : ∃ A B : Point, A ≠ B := by
  -- Take three non-collinear points `A, B, C`.
  obtain ⟨A, B, C, not_abc, -, -⟩ := (lower_dim : ∃ A B C : Point, _)
  refine ⟨A, B, fun hab => ?_⟩
  -- If `A = B`, then `A ─ A ─ C` would contradict non-collinearity.
  subst hab
  exact not_abc (bet_trivial_left A C)

/-- Every point has some other point. -/
theorem exists_ne_of (P : Point) : ∃ Q, P ≠ Q := by
  obtain ⟨A, B, hab⟩ := (exists_ne : ∃ A B : Point, A ≠ B)
  -- `P` differs from `A`, or else it's `A` and differs from `B`.
  by_cases hpa : P = A
  · subst hpa; exact ⟨B, hab⟩
  · exact ⟨A, hpa⟩

/-- **Satz 3.14** Every segment `AB` can be extended past `B` to a new point. -/
theorem exists_extension (A B : Point) : ∃ X, A ─ B ─ X ∧ B ≠ X := by
  -- Pick some `C ≠ B` and extend `AB` past `B` by the nonzero length `BC`.
  obtain ⟨C, hbc⟩ := exists_ne_of B
  obtain ⟨X, hbet, hlen⟩ := segment_construction B B C A
  refine ⟨X, hbet, fun hbx => hbc ?_⟩
  -- If `X = B`, the extension `BB` would have length `BC`, forcing `B = C`.
  subst hbx
  exact cong_reverse_identity hlen

end TarskiPlane
