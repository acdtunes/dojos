/-!
# Tarski's axioms for plane Euclidean geometry

The only primitives are points and two relations:
* `Bet a b c` — `b` lies between `a` and `c` (endpoints allowed),
* `Cong a b c d` — segment `ab` is congruent to segment `cd`.

The continuity schema is omitted (it's first-order and not needed here).
-/

universe u

class TarskiPlane (P : Type u) where
  Bet  : P → P → P → Prop
  Cong : P → P → P → P → Prop
  /-- A1 -/ cong_pseudo_refl : ∀ a b, Cong a b b a
  /-- A2 -/ cong_inner_trans : ∀ a b p q r s, Cong a b p q → Cong a b r s → Cong p q r s
  /-- A3 -/ cong_identity : ∀ a b c, Cong a b c c → a = b
  /-- A4: a segment can be extended by any given length. -/
  segment_construction : ∀ a b c q, ∃ x, Bet q a x ∧ Cong a x b c
  /-- A5 -/ five_segment : ∀ a b c d a' b' c' d', a ≠ b →
    Bet a b c → Bet a' b' c' → Cong a b a' b' → Cong b c b' c' →
    Cong a d a' d' → Cong b d b' d' → Cong c d c' d'
  /-- A6 -/ bet_identity : ∀ a b, Bet a b a → a = b
  /-- A7: inner form of Pasch's axiom. -/
  inner_pasch : ∀ a b c p q, Bet a p c → Bet b q c → ∃ x, Bet p x b ∧ Bet q x a
  /-- A8: there are three non-collinear points. -/
  lower_dim : ∃ a b c, ¬Bet a b c ∧ ¬Bet b c a ∧ ¬Bet c a b
  /-- A9: the space is (at most) a plane. -/
  upper_dim : ∀ a b c p q, p ≠ q → Cong a p a q → Cong b p b q → Cong c p c q →
    Bet a b c ∨ Bet b c a ∨ Bet c a b
  /-- A10: Euclid's (parallel) axiom, Tarski's form. -/
  euclid : ∀ a b c d t, Bet a d t → Bet b d c → a ≠ d →
    ∃ x y, Bet a b x ∧ Bet a c y ∧ Bet x t y
