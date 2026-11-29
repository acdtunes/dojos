import Euclid.Axioms

/-! # First theorems of Tarskian geometry (Schwabhäuser–Szmielew–Tarski, ch. 2–3) -/

namespace TarskiPlane

variable {P : Type u} [TarskiPlane P] {a b c d e f q x y : P}

/-! ## Congruence of segments -/

/-- Satz 2.1: every segment is congruent to itself. -/
theorem cong_refl (a b : P) : Cong a b a b :=
  cong_inner_trans b a a b a b (cong_pseudo_refl b a) (cong_pseudo_refl b a)

/-- Satz 2.2 -/
theorem cong_symm (h : Cong a b c d) : Cong c d a b :=
  cong_inner_trans a b c d a b h (cong_refl a b)

/-- Satz 2.3 -/
theorem cong_trans (h₁ : Cong a b c d) (h₂ : Cong c d e f) : Cong a b e f :=
  cong_inner_trans c d a b e f (cong_symm h₁) h₂

/-- Satz 2.4: a segment's endpoints can be swapped. -/
theorem cong_left_comm (h : Cong a b c d) : Cong b a c d :=
  cong_trans (cong_pseudo_refl b a) h

/-- Satz 2.5 -/
theorem cong_right_comm (h : Cong a b c d) : Cong a b d c :=
  cong_trans h (cong_pseudo_refl c d)

/-- Satz 2.8: all null segments are congruent. -/
theorem cong_trivial (a b : P) : Cong a a b b := by
  have ⟨x, _, hx⟩ := segment_construction a b b b
  have hax : a = x := cong_identity a x b hx
  subst hax
  exact hx

/-- A segment congruent to a null segment is null. -/
theorem cong_reverse_identity (h : Cong a a c d) : c = d :=
  cong_identity c d a (cong_symm h)

/-- Satz 2.12: extending a segment by a given length gives a unique point. -/
theorem construction_unique (hqa : q ≠ a)
    (hx : Bet q a x) (hx' : Cong a x b c)
    (hy : Bet q a y) (hy' : Cong a y b c) : x = y := by
  have hxy : Cong a x a y := cong_trans hx' (cong_symm hy')
  have h := five_segment q a x y q a y y hqa hx hy
    (cong_refl q a) hxy (cong_refl q y) (cong_refl a y)
  exact cong_identity x y y h

/-! ## Betweenness -/

/-- Satz 3.1 -/
theorem bet_trivial (a b : P) : Bet a b b := by
  have ⟨x, hb, hx⟩ := segment_construction b b b a
  have hbx : b = x := cong_identity b x b hx
  subst hbx
  exact hb

/-- Satz 3.2: betweenness is symmetric in its endpoints. -/
theorem bet_symm (h : Bet a b c) : Bet c b a := by
  have ⟨x, hbx, hcx⟩ := inner_pasch a b c b c h (bet_trivial b c)
  have e : b = x := bet_identity b x hbx
  subst e
  exact hcx

/-- Satz 3.3 -/
theorem bet_trivial_left (a b : P) : Bet a a b :=
  bet_symm (bet_trivial b a)

/-- Satz 3.4: if `b` is between `a` and `c`, and `a` between `b` and `c`, then `a = b`. -/
theorem bet_antisymm (h₁ : Bet a b c) (h₂ : Bet b a c) : a = b := by
  have ⟨x, hbx, hax⟩ := inner_pasch a b c b a h₁ h₂
  have e₁ : b = x := bet_identity b x hbx
  have e₂ : a = x := bet_identity a x hax
  exact e₂.trans e₁.symm

/-! ## Dimension -/

/-- The plane has at least two distinct points. -/
theorem exists_ne : ∃ a b : P, a ≠ b := by
  have ⟨a, b, c, h, _, _⟩ := (lower_dim : ∃ a b c : P, _)
  refine ⟨a, b, fun hab => ?_⟩
  subst hab
  exact h (bet_trivial_left a c)

/-- Every point has a point distinct from it. -/
theorem exists_ne_of (p : P) : ∃ q, p ≠ q := by
  have ⟨a, b, hab⟩ := (exists_ne : ∃ a b : P, a ≠ b)
  by_cases hpa : p = a
  · subst hpa; exact ⟨b, hab⟩
  · exact ⟨a, hpa⟩

/-- Segments can be extended strictly: past any `b` there is a point `x ≠ b`. -/
theorem exists_extension (a b : P) : ∃ x, Bet a b x ∧ b ≠ x := by
  have ⟨c, hbc⟩ := exists_ne_of b
  have ⟨x, hx, hcong⟩ := segment_construction b b c a
  refine ⟨x, hx, fun hbx => hbc ?_⟩
  subst hbx
  exact cong_reverse_identity hcong

end TarskiPlane
