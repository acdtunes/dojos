import Euclid.Ch3Betweenness

/-!
# Chapter 4 — Congruent triangles and collinearity

Two new notions, both *defined* from the primitives:

* `△ a b c ≅ △ a' b' c'` — the triangles have matching sides (SSS)
* `Col a b c` — the three points lie on one line
-/

namespace TarskiPlane

variable {P : Type u} [Geometry P] [TarskiPlane P]
variable {a b c d p q a' b' c' d' : P}

/-! ## Inner five-segment theorem -/

/-- **Satz 4.2** Inner five-segment: like axiom A5, but with the middle point `b`
known only through its distance to `c`.

    a ──── b ──── c          a' ──── b' ──── c'
     ╲            │            ╲              │
      ╲           │             ╲             │
        ──────── d                ───────── d'
-/
theorem inner_five_segment (hb : a ─ b ─ c) (hb' : a' ─ b' ─ c')
    (hac : a c ≅ a' c') (hbc : b c ≅ b' c')
    (had : a d ≅ a' d') (hcd : c d ≅ c' d') : b d ≅ b' d' := by
  by_cases hac0 : a = c
  · -- Degenerate case: `a = c`, so everything collapses onto `a` and `a'`.
    subst hac0
    obtain rfl := bet_identity a b hb
    obtain rfl := cong_reverse_identity hac
    obtain rfl := bet_identity a' b' hb'
    exact had
  · -- Extend `ac` past `c` to `e`, and `a'c'` past `c'` to `e'`, both by length `ac`.
    obtain ⟨e, hace, hce⟩ := segment_construction c a c a
    obtain ⟨e', hace', hce'⟩ := segment_construction c' a c a'
    have hce_ce' : c e ≅ c' e' := cong_trans hce (cong_symm hce')
    -- Five-segment on (a─c─e, d) and (a'─c'─e', d') gives `ed ≅ e'd'`.
    have hed : e d ≅ e' d' :=
      five_segment a c e d a' c' e' d' hac0 hace hace' hac hce_ce' had hcd
    -- `e ≠ c`, since `ce` is as long as `ac`, which is nonzero.
    have hec : e ≠ c := fun h => hac0 (by subst h; exact cong_reverse_identity hce)
    -- Now look from `e`: we have `e ─ c ─ b` on both sides.
    have hecb : e ─ c ─ b := bet_symm (bet_exchange_right hb hace)
    have hecb' : e' ─ c' ─ b' := bet_symm (bet_exchange_right hb' hace')
    -- Five-segment on (e─c─b, d) and (e'─c'─b', d') gives `bd ≅ b'd'`.
    exact five_segment e c b d e' c' b' d' hec hecb hecb'
      (cong_comm hce_ce') (cong_comm hbc) hed hcd

/-- **Satz 4.3** If `b` is between `a, c` and `b'` between `a', c'`, matching whole
segments and matching right parts give matching left parts. -/
theorem segment_subtraction (hb : a ─ b ─ c) (hb' : a' ─ b' ─ c')
    (hac : a c ≅ a' c') (hbc : b c ≅ b' c') : a b ≅ a' b' :=
  -- Inner five-segment with `d := a`.
  cong_comm (inner_five_segment hb hb' hac hbc (cong_trivial a a') (cong_comm hac))

/-! ## Congruent triangles -/

/-- Triangles `abc` and `a'b'c'` have pairwise congruent sides. -/
def Cong3 (a b c a' b' c' : P) : Prop :=
  a b ≅ a' b' ∧ a c ≅ a' c' ∧ b c ≅ b' c'

/-- `△ a b c ≅ △ a' b' c'` : the triangles have matching sides. -/
syntax:50 "△" term:max term:max term:max " ≅ " "△" term:max term:max colGt term:max : term
macro_rules
  | `(△ $a $b $c ≅ △ $a' $b' $c') => `(TarskiPlane.Cong3 $a $b $c $a' $b' $c')

@[app_unexpander TarskiPlane.Cong3]
def unexpandCong3 : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b $c $a' $b' $c') => `(△ $a $b $c ≅ △ $a' $b' $c')
  | _ => throw ()

theorem cong3_refl (a b c : P) : △ a b c ≅ △ a b c :=
  ⟨cong_refl a b, cong_refl a c, cong_refl b c⟩

theorem cong3_symm (h : △ a b c ≅ △ a' b' c') : △ a' b' c' ≅ △ a b c :=
  ⟨cong_symm h.1, cong_symm h.2.1, cong_symm h.2.2⟩

/-- Relabel both triangles the same way: rotate the corners. -/
theorem cong3_rotate (h : △ a b c ≅ △ a' b' c') : △ b c a ≅ △ b' c' a' :=
  ⟨h.2.2, cong_comm h.1, cong_comm h.2.1⟩

/-- Relabel both triangles the same way: swap the first two corners. -/
theorem cong3_swap12 (h : △ a b c ≅ △ a' b' c') : △ b a c ≅ △ b' a' c' :=
  ⟨cong_comm h.1, h.2.2, h.2.1⟩

/-- Relabel both triangles the same way: swap the last two corners. -/
theorem cong3_swap23 (h : △ a b c ≅ △ a' b' c') : △ a c b ≅ △ a' c' b' :=
  ⟨h.2.1, h.1, cong_comm h.2.2⟩

/-- **Satz 4.5** A segment `a'c'` as long as `ac` contains a copy of any point `b`
between `a` and `c`. -/
theorem exists_cong3_of_bet (hb : a ─ b ─ c) (hac : a c ≅ a' c') :
    ∃ b', a' ─ b' ─ c' ∧ △ a b c ≅ △ a' b' c' := by
  -- Pick `x` beyond `a'`, on the far side from `c'`.
  obtain ⟨x, hc'a'x, ha'x⟩ := exists_extension c' a'
  -- Measure off `a'b' ≅ ab` from `a'` (away from `x`), then `b'c'' ≅ bc` from `b'`.
  obtain ⟨b', hxa'b', ha'b'⟩ := segment_construction a' a b x
  obtain ⟨c'', hxb'c'', hb'c''⟩ := segment_construction b' b c x
  have ha'b'c'' : a' ─ b' ─ c'' := bet_exchange_right hxa'b' hxb'c''
  have hxa'c'' : x ─ a' ─ c'' := bet_exchange_outer hxa'b' hxb'c''
  -- By segment addition, `a'c''` is as long as `ac` …
  have ha'c'' : a' c'' ≅ a c :=
    segment_addition ha'b'c'' hb ha'b' hb'c''
  -- … and so is `a'c'`, both measured from `a'` away from `x`. So `c'' = c'`.
  obtain rfl : c'' = c' :=
    construction_unique (Ne.symm ha'x) hxa'c'' ha'c'' (bet_symm hc'a'x) (cong_symm hac)
  exact ⟨b', ha'b'c'', cong_symm ha'b', hac, cong_symm hb'c''⟩

/-- **Satz 4.6** Congruent triangles preserve betweenness. -/
theorem bet_of_cong3 (hb : a ─ b ─ c) (h : △ a b c ≅ △ a' b' c') : a' ─ b' ─ c' := by
  -- Copy `b` onto `a'c'` as `b''`.
  obtain ⟨b'', hb'', h''⟩ := exists_cong3_of_bet hb h.2.1
  -- `b''` and `b'` have the same distances to `a'` and `c'`.
  have ha : a' b'' ≅ a' b' := cong_trans (cong_symm h''.1) h.1
  have hc : b'' c' ≅ b' c' := cong_trans (cong_symm h''.2.2) h.2.2
  -- Inner five-segment, with `d` the two candidate points, shows `b''b' ` has length 0.
  have : b'' b'' ≅ b'' b' :=
    inner_five_segment hb'' hb'' (cong_refl a' c') (cong_refl b'' c') ha (cong_comm hc)
  obtain rfl := cong_reverse_identity this
  exact hb''

/-! ## Collinearity -/

/-- `a`, `b`, `c` lie on one line: one of them is between the other two. -/
def Col (a b c : P) : Prop :=
  a ─ b ─ c ∨ b ─ c ─ a ∨ c ─ a ─ b

/-- **Satz 4.11** Collinearity doesn't depend on the order of the points. -/
theorem col_rotate (h : Col a b c) : Col b c a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem col_swap23 (h : Col a b c) : Col a c b := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl (bet_symm h))
  · exact Or.inl (bet_symm h)
  · exact Or.inr (Or.inr (bet_symm h))

theorem col_swap12 (h : Col a b c) : Col b a c :=
  col_swap23 (col_rotate h)

theorem col_swap13 (h : Col a b c) : Col c b a :=
  col_swap23 (col_rotate (col_rotate h))

/-- **Satz 4.12** Two equal points are always collinear with a third. -/
theorem col_trivial (a b : P) : Col a a b :=
  Or.inl (bet_trivial_left a b)

theorem col_of_bet (h : a ─ b ─ c) : Col a b c := Or.inl h

/-- **Satz 4.13** Congruent triangles preserve collinearity. -/
theorem col_of_cong3 (hc : Col a b c) (h : △ a b c ≅ △ a' b' c') : Col a' b' c' := by
  rcases hc with h₁ | h₁ | h₁
  · exact Or.inl (bet_of_cong3 h₁ h)
  · exact Or.inr (Or.inl (bet_of_cong3 h₁ (cong3_rotate h)))
  · exact Or.inr (Or.inr (bet_of_cong3 h₁ (cong3_rotate (cong3_rotate h))))

/-- **Satz 4.16** Five-segment theorem for collinear points in any order. -/
theorem five_segment_col (hc : Col a b c) (h : △ a b c ≅ △ a' b' c')
    (had : a d ≅ a' d') (hbd : b d ≅ b' d') (hab : a ≠ b) : c d ≅ c' d' := by
  rcases hc with h₁ | h₁ | h₁
  · -- `a ─ b ─ c`: axiom A5 directly.
    exact five_segment a b c d a' b' c' d' hab h₁ (bet_of_cong3 h₁ h) h.1 h.2.2 had hbd
  · -- `b ─ c ─ a`: `c` is inside segment `ab`; use the inner five-segment theorem.
    have h' : △ a c b ≅ △ a' c' b' := cong3_swap23 h
    have hacb : a ─ c ─ b := bet_symm h₁
    exact inner_five_segment hacb (bet_of_cong3 hacb h') h.1 (cong_comm h.2.2) had hbd
  · -- `c ─ a ─ b`: read it as `b ─ a ─ c`, then A5 from `b`.
    have h' : △ b a c ≅ △ b' a' c' := cong3_swap12 h
    have hbac : b ─ a ─ c := bet_symm h₁
    exact five_segment b a c d b' a' c' d' (Ne.symm hab) hbac (bet_of_cong3 hbac h')
      (cong_comm h.1) h.2.1 hbd had

/-- **Satz 4.17** A point on line `ab` is determined by its distances to `a` and `b`:
if `p` and `q` are equally far from `a`, and from `b`, then also from any `c` on `ab`. -/
theorem cong_of_col (hab : a ≠ b) (hc : Col a b c)
    (hp : a p ≅ a q) (hq : b p ≅ b q) : c p ≅ c q :=
  five_segment_col hc (cong3_refl a b c) hp hq hab

/-- **Satz 4.18** A point on line `ab` is pinned down by its distances to `a` and `b`. -/
theorem eq_of_col_cong (hab : a ≠ b) (hc : Col a b c)
    (ha : a c ≅ a c') (hb : b c ≅ b c') : c = c' :=
  cong_reverse_identity (cong_of_col hab hc ha hb)

/-- **Satz 4.19** A point between `a` and `b` is pinned down by its distances to them. -/
theorem eq_of_bet_cong (hc : a ─ c ─ b) (ha : a c ≅ a c') (hb : b c ≅ b c') : c = c' := by
  by_cases hab : a = b
  · -- `c` is between `a` and `a`, so `c = a`; then `aa ≅ ac'` forces `c' = a` too.
    subst hab
    obtain rfl := bet_identity a c hc
    exact cong_reverse_identity ha
  · exact eq_of_col_cong hab (Or.inr (Or.inl (bet_symm hc))) ha hb

end TarskiPlane
