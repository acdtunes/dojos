import Euclid.Axioms

/-!
# First theorems of Tarskian geometry

Following Schwabhäuser–Szmielew–Tarski, *Metamathematische Methoden in der
Geometrie*, chapters 2–3. None of these use the parallel axiom, so they hold
in non-Euclidean geometry too.
-/

namespace TarskiPlane

variable {P : Type u} [Geometry P] [TarskiPlane P] {a b c d e f q x y : P}

/-! ## Segment congruence behaves like equality of lengths -/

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

/-- **Satz 2.8** All zero-length segments are equally long. -/
theorem cong_trivial (a b : P) : a a ≅ b b := by
  -- Extend some segment past `a` by length `bb`, landing at `x`.
  obtain ⟨x, -, hx⟩ := segment_construction a b b b
  -- `ax ≅ bb` has zero length, so `x` is `a` itself.
  obtain rfl : a = x := cong_identity a x b hx
  exact hx

/-- A segment as long as a single point is a single point. -/
theorem cong_reverse_identity (h : a a ≅ c d) : c = d :=
  cong_identity c d a (cong_symm h)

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

/-! ## Betweenness -/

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

/-! ## There is enough room -/

/-- The plane contains two different points. -/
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

/-- Every segment `ab` can be extended past `b` to a genuinely new point. -/
theorem exists_extension (a b : P) : ∃ x, a ─ b ─ x ∧ b ≠ x := by
  -- Pick some `c ≠ b` and extend `ab` past `b` by the nonzero length `bc`.
  obtain ⟨c, hbc⟩ := exists_ne_of b
  obtain ⟨x, hbet, hlen⟩ := segment_construction b b c a
  refine ⟨x, hbet, fun hbx => hbc ?_⟩
  -- If `x = b`, the extension `bb` would have length `bc`, forcing `b = c`.
  subst hbx
  exact cong_reverse_identity hlen

end TarskiPlane
