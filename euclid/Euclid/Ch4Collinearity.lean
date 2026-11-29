import Euclid.Ch3Betweenness

/-!
# Chapter 4 — Congruent triangles and collinearity

Two new notions, both *defined* from the primitives:

* `△ABC ≅ △A'B'C'` — the triangles have matching sides (SSS)
* `Col A B C` — the three points lie on one line
-/

namespace TarskiPlane

variable {Point : Type u} [Geometry Point] [TarskiPlane Point]
variable {A B C D P Q A' B' C' D' : Point}

/-! ## Inner five-segment theorem -/

/-- **Satz 4.2** Inner five-segment: like axiom A5, but with the middle point `B`
known only through its distance to `C`.

    A ──── B ──── C          A' ──── B' ──── C'
     ╲            │            ╲              │
      ╲           │             ╲             │
        ──────── D                ───────── D'
-/
theorem inner_five_segment (hb : A ─ B ─ C) (hb' : A' ─ B' ─ C')
    (hac : AC ≅ A'C') (hbc : BC ≅ B'C')
    (had : AD ≅ A'D') (hcd : CD ≅ C'D') : BD ≅ B'D' := by
  by_cases hac0 : A = C
  · -- Degenerate case: `A = C`, so everything collapses onto `A` and `A'`.
    subst hac0
    obtain rfl := bet_identity A B hb
    obtain rfl := cong_reverse_identity hac
    obtain rfl := bet_identity A' B' hb'
    exact had
  · -- Extend `AC` past `C` to `E`, and `A'C'` past `C'` to `E'`, both by length `AC`.
    obtain ⟨E, hace, hce⟩ := segment_construction C A C A
    obtain ⟨E', hace', hce'⟩ := segment_construction C' A C A'
    have hce_ce' : CE ≅ C'E' := cong_trans hce (cong_symm hce')
    -- Five-segment on (A─C─E, D) and (A'─C'─E', D') gives `ED ≅ E'D'`.
    have hed : ED ≅ E'D' :=
      five_segment A C E D A' C' E' D' hac0 hace hace' hac hce_ce' had hcd
    -- `E ≠ C`, since `CE` is as long as `AC`, which is nonzero.
    have hec : E ≠ C := fun h => hac0 (by subst h; exact cong_reverse_identity hce)
    -- Now look from `E`: we have `E ─ C ─ B` on both sides.
    have hecb : E ─ C ─ B := bet_symm (bet_exchange_right hb hace)
    have hecb' : E' ─ C' ─ B' := bet_symm (bet_exchange_right hb' hace')
    -- Five-segment on (E─C─B, D) and (E'─C'─B', D') gives `BD ≅ B'D'`.
    exact five_segment E C B D E' C' B' D' hec hecb hecb'
      (cong_comm hce_ce') (cong_comm hbc) hed hcd

/-- **Satz 4.3** If `B` is between `A, C` and `B'` between `A', C'`, matching whole
segments and matching right parts give matching left parts. -/
theorem segment_subtraction (hb : A ─ B ─ C) (hb' : A' ─ B' ─ C')
    (hac : AC ≅ A'C') (hbc : BC ≅ B'C') : AB ≅ A'B' :=
  -- Inner five-segment with `D := A`.
  cong_comm (inner_five_segment hb hb' hac hbc (cong_trivial A A') (cong_comm hac))

/-! ## Congruent triangles -/

/-- Triangles `ABC` and `A'B'C'` have pairwise congruent sides. -/
def Cong3 (A B C A' B' C' : Point) : Prop :=
  AB ≅ A'B' ∧ AC ≅ A'C' ∧ BC ≅ B'C'

/-- `△ABC ≅ △A'B'C'` : the triangles have matching sides. -/
syntax:50 "△" ident " ≅ " "△" ident : term
macro_rules
  | `(△ $s:ident ≅ △ $t:ident) => do
    let p ← PointNames.expand s 3
    let q ← PointNames.expand t 3
    `(TarskiPlane.Cong3 $(p[0]!) $(p[1]!) $(p[2]!) $(q[0]!) $(q[1]!) $(q[2]!))

/-- Display `Cong3 A B C A' B' C'` as `△ABC ≅ △A'B'C'` in goals. -/
@[app_unexpander TarskiPlane.Cong3]
def unexpandCong3 : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b $c $a' $b' $c') =>
    match PointNames.join #[a, b, c], PointNames.join #[a', b', c'] with
    | some s, some t => `(△ $s:ident ≅ △ $t:ident)
    | _, _ => throw ()
  | _ => throw ()

theorem cong3_refl (A B C : Point) : △ABC ≅ △ABC :=
  ⟨cong_refl A B, cong_refl A C, cong_refl B C⟩

theorem cong3_symm (h : △ABC ≅ △A'B'C') : △A'B'C' ≅ △ABC :=
  ⟨cong_symm h.1, cong_symm h.2.1, cong_symm h.2.2⟩

/-- Relabel both triangles the same way: rotate the corners. -/
theorem cong3_rotate (h : △ABC ≅ △A'B'C') : △BCA ≅ △B'C'A' :=
  ⟨h.2.2, cong_comm h.1, cong_comm h.2.1⟩

/-- Relabel both triangles the same way: swap the first two corners. -/
theorem cong3_swap12 (h : △ABC ≅ △A'B'C') : △BAC ≅ △B'A'C' :=
  ⟨cong_comm h.1, h.2.2, h.2.1⟩

/-- Relabel both triangles the same way: swap the last two corners. -/
theorem cong3_swap23 (h : △ABC ≅ △A'B'C') : △ACB ≅ △A'C'B' :=
  ⟨h.2.1, h.1, cong_comm h.2.2⟩

/-- **Satz 4.5** A segment `A'C'` as long as `AC` contains a copy of any point `B`
between `A` and `C`. -/
theorem exists_cong3_of_bet (hb : A ─ B ─ C) (hac : AC ≅ A'C') :
    ∃ B', A' ─ B' ─ C' ∧ △ABC ≅ △A'B'C' := by
  -- Pick `X` beyond `A'`, on the far side from `C'`.
  obtain ⟨X, hc'a'x, ha'x⟩ := exists_extension C' A'
  -- Measure off `A'B' ≅ AB` from `A'` (away from `X`), then `B'C'' ≅ BC` from `B'`.
  obtain ⟨B', hxa'b', ha'b'⟩ := segment_construction A' A B X
  obtain ⟨C'', hxb'c'', hb'c''⟩ := segment_construction B' B C X
  have ha'b'c'' : A' ─ B' ─ C'' := bet_exchange_right hxa'b' hxb'c''
  have hxa'c'' : X ─ A' ─ C'' := bet_exchange_outer hxa'b' hxb'c''
  -- By segment addition, `A'C''` is as long as `AC` …
  have ha'c'' : A'C'' ≅ AC :=
    segment_addition ha'b'c'' hb ha'b' hb'c''
  -- … and so is `A'C'`, both measured from `A'` away from `X`. So `C'' = C'`.
  obtain rfl : C'' = C' :=
    construction_unique (Ne.symm ha'x) hxa'c'' ha'c'' (bet_symm hc'a'x) (cong_symm hac)
  exact ⟨B', ha'b'c'', cong_symm ha'b', hac, cong_symm hb'c''⟩

/-- **Satz 4.6** Congruent triangles preserve betweenness. -/
theorem bet_of_cong3 (hb : A ─ B ─ C) (h : △ABC ≅ △A'B'C') : A' ─ B' ─ C' := by
  -- Copy `B` onto `A'C'` as `B''`.
  obtain ⟨B'', hb'', h''⟩ := exists_cong3_of_bet hb h.2.1
  -- `B''` and `B'` have the same distances to `A'` and `C'`.
  have ha : A'B'' ≅ A'B' := cong_trans (cong_symm h''.1) h.1
  have hc : B''C' ≅ B'C' := cong_trans (cong_symm h''.2.2) h.2.2
  -- Inner five-segment, with `D` the two candidate points, shows `B''B'` has length 0.
  have : B''B'' ≅ B''B' :=
    inner_five_segment hb'' hb'' (cong_refl A' C') (cong_refl B'' C') ha (cong_comm hc)
  obtain rfl := cong_reverse_identity this
  exact hb''

/-! ## Collinearity -/

/-- `A`, `B`, `C` lie on one line: one of them is between the other two. -/
def Col (A B C : Point) : Prop :=
  A ─ B ─ C ∨ B ─ C ─ A ∨ C ─ A ─ B

omit [TarskiPlane Point] in
/-- **Satz 4.11** Collinearity doesn't depend on the order of the points. -/
theorem col_rotate (h : Col A B C) : Col B C A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem col_swap23 (h : Col A B C) : Col A C B := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl (bet_symm h))
  · exact Or.inl (bet_symm h)
  · exact Or.inr (Or.inr (bet_symm h))

theorem col_swap12 (h : Col A B C) : Col B A C :=
  col_swap23 (col_rotate h)

theorem col_swap13 (h : Col A B C) : Col C B A :=
  col_swap23 (col_rotate (col_rotate h))

/-- **Satz 4.12** Two equal points are always collinear with a third. -/
theorem col_trivial (A B : Point) : Col A A B :=
  Or.inl (bet_trivial_left A B)

omit [TarskiPlane Point] in
theorem col_of_bet (h : A ─ B ─ C) : Col A B C := Or.inl h

/-- **Satz 4.13** Congruent triangles preserve collinearity. -/
theorem col_of_cong3 (hc : Col A B C) (h : △ABC ≅ △A'B'C') : Col A' B' C' := by
  rcases hc with h₁ | h₁ | h₁
  · exact Or.inl (bet_of_cong3 h₁ h)
  · exact Or.inr (Or.inl (bet_of_cong3 h₁ (cong3_rotate h)))
  · exact Or.inr (Or.inr (bet_of_cong3 h₁ (cong3_rotate (cong3_rotate h))))

/-- **Satz 4.16** Five-segment theorem for collinear points in any order. -/
theorem five_segment_col (hc : Col A B C) (h : △ABC ≅ △A'B'C')
    (had : AD ≅ A'D') (hbd : BD ≅ B'D') (hab : A ≠ B) : CD ≅ C'D' := by
  rcases hc with h₁ | h₁ | h₁
  · -- `A ─ B ─ C`: axiom A5 directly.
    exact five_segment A B C D A' B' C' D' hab h₁ (bet_of_cong3 h₁ h) h.1 h.2.2 had hbd
  · -- `B ─ C ─ A`: `C` is inside segment `AB`; use the inner five-segment theorem.
    have h' : △ACB ≅ △A'C'B' := cong3_swap23 h
    have hacb : A ─ C ─ B := bet_symm h₁
    exact inner_five_segment hacb (bet_of_cong3 hacb h') h.1 (cong_comm h.2.2) had hbd
  · -- `C ─ A ─ B`: read it as `B ─ A ─ C`, then A5 from `B`.
    have h' : △BAC ≅ △B'A'C' := cong3_swap12 h
    have hbac : B ─ A ─ C := bet_symm h₁
    exact five_segment B A C D B' A' C' D' (Ne.symm hab) hbac (bet_of_cong3 hbac h')
      (cong_comm h.1) h.2.1 hbd had

/-- **Satz 4.17** A point on line `AB` is determined by its distances to `A` and `B`:
if `P` and `Q` are equally far from `A`, and from `B`, then also from any `C` on `AB`. -/
theorem cong_of_col (hab : A ≠ B) (hc : Col A B C)
    (hp : AP ≅ AQ) (hq : BP ≅ BQ) : CP ≅ CQ :=
  five_segment_col hc (cong3_refl A B C) hp hq hab

/-- **Satz 4.18** A point on line `AB` is pinned down by its distances to `A` and `B`. -/
theorem eq_of_col_cong (hab : A ≠ B) (hc : Col A B C)
    (ha : AC ≅ AC') (hb : BC ≅ BC') : C = C' :=
  cong_reverse_identity (cong_of_col hab hc ha hb)

/-- **Satz 4.19** A point between `A` and `B` is pinned down by its distances to them. -/
theorem eq_of_bet_cong (hc : A ─ C ─ B) (ha : AC ≅ AC') (hb : BC ≅ BC') : C = C' := by
  by_cases hab : A = B
  · -- `C` is between `A` and `A`, so `C = A`; then `AA ≅ AC'` forces `C' = A` too.
    subst hab
    obtain rfl := bet_identity A C hc
    exact cong_reverse_identity ha
  · exact eq_of_col_cong hab (Or.inr (Or.inl (bet_symm hc))) ha hb

end TarskiPlane
