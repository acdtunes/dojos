# The long road to Pythagoras

Goal: prove the Pythagorean theorem from Tarski's axioms alone, with no
Mathlib, no real numbers and no coordinates. Everything, including numbers,
has to be built from points, `a ─ b ─ c` and `a b ≅ c d`.

The route follows Schwabhäuser–Szmielew–Tarski, *Metamathematische Methoden
in der Geometrie* (SST). The Coq library GeoCoq formalized the same path and
is a useful map.

Build: `lake build`.

## Milestones

| # | Chapter | Content | Status |
|---|---------|---------|--------|
| 0 | Axioms | `Geometry`, `TarskiPlane`, notation | ✅ `Euclid/Axioms.lean` |
| 1 | SST 2 | Congruence is an equivalence; segment addition (2.11); unique extension (2.12) | ✅ `Euclid/Ch2Congruence.lean` |
| 2 | SST 3 | Betweenness: symmetry, inner/outer transitivity, exchange rules | ✅ `Euclid/Ch3Betweenness.lean` |
| 3 | SST 4 | Inner five-segment, congruent triangles (`△ a b c ≅ △ a' b' c'`), `Col`, 4.16–4.19 | ✅ `Euclid/Ch4Collinearity.lean` |
| 4 | SST 5 | **Connectivity** (Satz 5.1: two points beyond `b` on a ray are ordered); comparing segments, `a b ≤ c d` | ⬜ |
| 5 | SST 6 | Rays (`Out`), lines as point sets, two lines meet at most once | ⬜ |
| 6 | SST 7 | Midpoints and point reflection; every segment has a midpoint (via Gupta's theorem) | ⬜ |
| 7 | SST 8 | Right angles (`Per`), perpendicular lines, dropping and raising perpendiculars | ⬜ |
| 8 | SST 9 | Sides of a line, plane separation | ⬜ |
| 9 | SST 10 | Line reflections; constructing congruent angles | ⬜ |
| 10 | SST 11 | Angles, angle congruence, comparing angles | ⬜ |
| 11 | SST 12 | Parallels; first use of the **Euclid axiom** (A10) | ⬜ |
| 12 | SST 13 | Similar triangles, Pappus, Desargues | ⬜ |
| 13 | SST 14 | **Arithmetization**: choose a unit segment, define `+` and `·` on the points of a line, prove they form an ordered field | ⬜ |
| 14 | SST 15 | Lengths as field elements; **Pythagoras**: for a right angle at `b`, `|ac|² = |ab|² + |bc|²` | ⬜ |

## Notes

* Milestone 4 (Satz 5.1) is notoriously the first hard proof: about a page of
  auxiliary constructions in SST.
* Milestone 6 needs Gupta's proof that midpoints exist. Earlier presentations
  assumed it as an axiom.
* Nothing before milestone 11 uses the parallel axiom, so all of it also
  holds in hyperbolic geometry.
