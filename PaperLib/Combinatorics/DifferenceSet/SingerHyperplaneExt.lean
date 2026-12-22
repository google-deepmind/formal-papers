module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.DifferenceSet.SingerHyperplane

/-!
# Singer Hyperplane Difference Sets ($d \ge 2$ Indexing)

This module provides the `d ≥ 2` dimension-indexed API for Singer's hyperplane difference sets in
`ZMod ((q ^ d - 1) / (q - 1))` for every prime power `q` and integer `d ≥ 2`, with parameters
`v = (q ^ d - 1) / (q - 1)`, `k = (q ^ (d - 1) - 1) / (q - 1)`, and
`l = (q ^ (d - 2) - 1) / (q - 1)`. All results are proved using standard Lean axioms by factoring
through `PaperLib.Combinatorics.DifferenceSet.SingerHyperplane` at projective dimension
`n = d - 1 ≥ 1`.

## Main declarations

- `Finset.neZero_singerHyperplaneOrder_of_one_lt`, `Finset.neZero_singerHyperplaneOrder`:
  positivity of the projective point count `(q ^ d - 1) / (q - 1)` for `1 < q` (or
  `IsPrimePow q`) and `2 ≤ d`.
- `Finset.exists_isDifferenceSet_singerHyperplane_prime_pow`: explicit prime-power existence of
  a Singer hyperplane difference set in `ZMod ((q ^ d - 1) / (q - 1))`.
- `Finset.exists_isDifferenceSet_singerHyperplane`: existence of a Singer hyperplane difference
  set for any `IsPrimePow q` and `2 ≤ d`.
- `Finset.singerHyperplaneDiffSet`, `Finset.singerHyperplaneDiffSet_def`: chosen Singer
  hyperplane difference set and its definitional unfolding.
- `Finset.isDifferenceSet_singerHyperplaneDiffSet`, `Finset.card_singerHyperplaneDiffSet`:
  difference-set property and cardinality of `Finset.singerHyperplaneDiffSet`.

## References

- J. Singer (1938), *A theorem in finite projective geometry and some applications to number
  theory*, Trans. Amer. Math. Soc. 43, 377–385.
- T. Beth, D. Jungnickel, and H. Lenz (1999), *Design Theory*, 2nd ed., Cambridge University
  Press, Ch. VI.
* Marco Buratti, Dieter Jungnickel, *Partitioned difference families: the storm has not yet
  passed*, arXiv:2103.00646 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section SingerHyperplaneConstruction

/-- The projective point count `(q ^ d - 1) / (q - 1)` is nonzero whenever `1 < q` and
`2 ≤ d`. -/
theorem neZero_singerHyperplaneOrder_of_one_lt {q d : ℕ} (hq : 1 < q) (hd : 2 ≤ d) :
    NeZero ((q ^ d - 1) / (q - 1)) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hdvd : q - 1 ∣ q ^ d - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (x := q) (y := 1) (n := d)
  have hmul : (q - 1) * ((q ^ d - 1) / (q - 1)) = q ^ d - 1 := Nat.mul_div_cancel' hdvd
  have hqd_gt : 1 < q ^ d := one_lt_pow₀ hq (by omega)
  rw [h0, mul_zero] at hmul
  omega

/-- The projective point count `(q ^ d - 1) / (q - 1)` is nonzero whenever `q` is a prime power
and `2 ≤ d`. -/
theorem neZero_singerHyperplaneOrder {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    NeZero ((q ^ d - 1) / (q - 1)) :=
  neZero_singerHyperplaneOrder_of_one_lt hq.one_lt hd

/-- **Singer's hyperplane difference-set theorem (prime-power form)**: for every prime `p`,
positive exponent `r`, and dimension `d ≥ 2`, setting `q = p ^ r`, `v = (q ^ d - 1) / (q - 1)`,
`k = (q ^ (d - 1) - 1) / (q - 1)`, and `l = (q ^ (d - 2) - 1) / (q - 1)`, there exists a
`(v, k, l)`-difference set in `ZMod v`. -/
theorem exists_isDifferenceSet_singerHyperplane_prime_pow (p r d : ℕ) (hp : p.Prime)
    (hr : 0 < r) (hd : 2 ≤ d) :
    let q := p ^ r
    let v := (q ^ d - 1) / (q - 1)
    let k := (q ^ (d - 1) - 1) / (q - 1)
    let l := (q ^ (d - 2) - 1) / (q - 1)
    have : NeZero v := neZero_singerHyperplaneOrder_of_one_lt (one_lt_pow₀ hp.one_lt hr.ne') hd
    ∃ D : Finset (ZMod v), D.IsDifferenceSet v k l := by
  intro q v k l _
  suffices ∀ (n : ℕ), n + 1 = d → n - 1 = d - 2 → 0 < n →
      ∃ D : Finset (ZMod v), D.IsDifferenceSet v k l from
    this (d - 1) (Nat.sub_add_cancel (by omega)) (by omega) (by omega)
  rintro n rfl hn2 hn
  rcases exists_isDifferenceSet_singer_dim_prime_pow p r n hp hr hn with
    ⟨_, _, _, _, _, _, _, _, _, _, D, _, _, _, hD, _⟩
  rw [hn2] at hD
  exact ⟨D, hD⟩

/-- **Singer's hyperplane difference-set theorem**: for every prime power `q` and integer
`d ≥ 2`, there exists a difference set in `ZMod ((q ^ d - 1) / (q - 1))` with parameters
`((q ^ d - 1) / (q - 1), (q ^ (d - 1) - 1) / (q - 1), (q ^ (d - 2) - 1) / (q - 1))`. -/
theorem exists_isDifferenceSet_singerHyperplane {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    have : NeZero ((q ^ d - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq hd
    ∃ D : Finset (ZMod ((q ^ d - 1) / (q - 1))),
      D.IsDifferenceSet ((q ^ d - 1) / (q - 1)) ((q ^ (d - 1) - 1) / (q - 1))
        ((q ^ (d - 2) - 1) / (q - 1)) := by
  rcases hq with ⟨p, r, hp, hr, rfl⟩
  exact exists_isDifferenceSet_singerHyperplane_prime_pow p r d hp.nat_prime hr hd

/-- A chosen Singer hyperplane difference set in `ZMod ((q ^ d - 1) / (q - 1))` when `q` is a
prime power and `2 ≤ d`, and `∅` otherwise. -/
noncomputable def singerHyperplaneDiffSet (q d : ℕ) :
    Finset (ZMod ((q ^ d - 1) / (q - 1))) :=
  by classical exact
    if h : IsPrimePow q ∧ 2 ≤ d then
      (exists_isDifferenceSet_singerHyperplane h.1 h.2).choose
    else ∅

/-- Definitional unfolding of `Finset.singerHyperplaneDiffSet`. -/
lemma singerHyperplaneDiffSet_def (q d : ℕ) :
    singerHyperplaneDiffSet q d =
      by classical exact
        if h : IsPrimePow q ∧ 2 ≤ d then
          (exists_isDifferenceSet_singerHyperplane h.1 h.2).choose
        else ∅ := by
  rfl

/-- When `q` is a prime power and `2 ≤ d`, `Finset.singerHyperplaneDiffSet q d` is a
`((q ^ d - 1) / (q - 1), (q ^ (d - 1) - 1) / (q - 1), (q ^ (d - 2) - 1) / (q - 1))`-difference
set in `ZMod ((q ^ d - 1) / (q - 1))`. -/
theorem isDifferenceSet_singerHyperplaneDiffSet {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    have : NeZero ((q ^ d - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq hd
    (singerHyperplaneDiffSet q d).IsDifferenceSet ((q ^ d - 1) / (q - 1))
      ((q ^ (d - 1) - 1) / (q - 1)) ((q ^ (d - 2) - 1) / (q - 1)) := by
  classical
  simpa only [singerHyperplaneDiffSet_def, hq, hd, and_self, ↓reduceDIte] using
    (exists_isDifferenceSet_singerHyperplane hq hd).choose_spec

/-- When `q` is a prime power and `2 ≤ d`, `Finset.singerHyperplaneDiffSet q d` has cardinality
`(q ^ (d - 1) - 1) / (q - 1)`. -/
@[simp, grind =]
theorem card_singerHyperplaneDiffSet {q d : ℕ} (hq : IsPrimePow q) (hd : 2 ≤ d) :
    #(singerHyperplaneDiffSet q d) = (q ^ (d - 1) - 1) / (q - 1) := by
  have : NeZero ((q ^ d - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq hd
  exact (isDifferenceSet_singerHyperplaneDiffSet hq hd).card

end SingerHyperplaneConstruction

end Finset

end

namespace Finset

-- Concrete check (`q = 2`, `d = 3`): `(7, 3, 1)`-difference set in `ZMod 7`.
example : IsDifferenceSet (G := ZMod 7) 7 3 1 (singerHyperplaneDiffSet 2 3) := by
  have hq : IsPrimePow 2 := Nat.prime_two.isPrimePow
  exact isDifferenceSet_singerHyperplaneDiffSet hq (d := 3) (by decide)

-- Concrete check (`q = 4`, `d = 4`): `(85, 21, 5)`-difference set in `ZMod 85`.
example : IsDifferenceSet (G := ZMod 85) 85 21 5 (singerHyperplaneDiffSet 4 4) := by
  have hq : IsPrimePow 4 := by
    simpa using (Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0))
  exact isDifferenceSet_singerHyperplaneDiffSet hq (d := 4) (by decide)

-- Concrete check (`q = 3`, `d = 2`): `(4, 1, 0)`-difference set in `ZMod 4`.
example : IsDifferenceSet (G := ZMod 4) 4 1 0 (singerHyperplaneDiffSet 3 2) := by
  have hq : IsPrimePow 3 := Nat.prime_three.isPrimePow
  exact isDifferenceSet_singerHyperplaneDiffSet hq (d := 2) (by decide)

end Finset
