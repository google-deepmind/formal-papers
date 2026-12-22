/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Group.Integral
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Statistics.HighDimensional.SparsePacking
import TauCeti.Topology.MetricSpace.Holder

/-!
# Binary Varshamov–Gilbert Packings, Separated Hypercube Grids, and Hölder Bump Combinations

Reusable finite-sample minimax lower-bound infrastructure on `EuclideanSpace ℝ (Fin d)`, proved
unconditionally under standard Lean axioms:

1. **Binary Varshamov–Gilbert lemma** on `Fin M → Bool`: exact Hamming ball cardinalities,
   lower-tail binomial Chernoff bounds on $\sum_{k \le M/8} \binom{M}{k} / 2^M$, and greedy
   packing existence of at least $2^{M/8}$ binary words at pairwise Hamming distance strictly
   above $M / 8$ (with a clean logarithmic corollary for $M \ge 8$).
2. **Disjoint $2h$-separated hypercube grid** in `EuclideanSpace ℝ (Fin d)`: center points
   `cubeGridCenter`, uniform $2h$ separation, pairwise disjoint open $h$-balls, enclosure of
   closed $h$-balls in $[a, b]^d$, floor grid cardinality lower bounds, and `Fin (m ^ d)`
   reindexing via `cubeGridEquiv`.
3. **Compactly supported $\beta$-Hölder bump kernel and separated bump linear combinations**:
   `unitBallBump`, `scaledBallBump`, and `binaryBumpCombo` with Lipschitz/Hölder continuity,
   $L^\infty$ bounds, $L^2(\mathrm{volume})$ scaling identities, $L^2$ polarization over separated
   centers, and a concrete $M = 8$, $h = 1/4$ witness on `EuclideanSpace ℝ (Fin 1)`.

## Main definitions

* `ProbabilityTheory.boolHammingBall`: binary Hamming ball of radius `r` in `Fin M → Bool`.
* `ProbabilityTheory.cubeGridCenter`, `ProbabilityTheory.cubeGridEquiv`,
  `ProbabilityTheory.cubeGridPoint`: $2h$-separated hypercube grid centers in
  `EuclideanSpace ℝ (Fin d)` and their `Fin (m ^ d)` reindexing.
* `ProbabilityTheory.unitBallBump`, `ProbabilityTheory.scaledBallBump`,
  `ProbabilityTheory.binaryBumpCombo`: unit tent bump, rescaled $\beta$-Hölder bump kernel, and
  binary linear combination of separated bumps.

## Main results

* `ProbabilityTheory.card_boolHammingBall_eq`, `ProbabilityTheory.card_boolHammingBall_le`,
  `ProbabilityTheory.sum_choose_div_two_pow_le_exp`,
  `ProbabilityTheory.sum_choose_mul_two_rpow_le_two_pow`,
  `ProbabilityTheory.exists_binary_varshamov_gilbert`,
  `ProbabilityTheory.exists_binary_varshamov_gilbert_ge_eight`: binary Hamming ball volume,
  lower-tail binomial Chernoff bound, and Varshamov–Gilbert packing theorems.
* `ProbabilityTheory.dist_cubeGridCenter_ge`,
  `ProbabilityTheory.pairwiseDisjoint_ball_cubeGridCenter`,
  `ProbabilityTheory.closedBall_cubeGridCenter_subset`, `ProbabilityTheory.card_cubeGrid_ge`,
  `ProbabilityTheory.dist_cubeGridPoint_ge`,
  `ProbabilityTheory.pairwiseDisjoint_ball_cubeGridPoint`,
  `ProbabilityTheory.closedBall_cubeGridPoint_subset`: separated hypercube grid separation,
  disjointness, box containment, and cardinality lower bound.
* `ProbabilityTheory.lipschitzWith_unitBallBump`, `ProbabilityTheory.holderWith_unitBallBump`,
  `ProbabilityTheory.integrable_unitBallBump_sq`,
  `ProbabilityTheory.integral_unitBallBump_sq_pos`, `ProbabilityTheory.scaledBallBump_holder`,
  `ProbabilityTheory.integral_scaledBallBump_sq`: regularity and $L^2$ scaling of the tent bump
  kernel.
* `ProbabilityTheory.binaryBumpCombo_abs_le`,
  `ProbabilityTheory.binaryBumpCombo_holder_diff_le`,
  `ProbabilityTheory.holderWith_binaryBumpCombo`, `ProbabilityTheory.binaryBumpCombo_sub_sq_eq`,
  `ProbabilityTheory.integral_binaryBumpCombo_sub_sq`,
  `ProbabilityTheory.exists_witness_hypercubePacking_euclidean_one`: uniform $L^\infty$ and
  $\beta$-Hölder bounds, exact $L^2$ Hamming separation identity, and one-dimensional witness.

## References

* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][tsybakov_2009] (2008), Springer
  New York, doi:10.1007/b13794.
* [M. J. Wainwright, *High-Dimensional Statistics*][wainwright_2019] (2019), Cambridge University
  Press, doi:10.1017/9781108627771.
* [F. J. MacWilliams and N. J. A. Sloane,
  *The Theory of Error-Correcting Codes*][macwilliams_sloane_1977] (1977), North-Holland
  Mathematical Library, vol. 16, ISBN 0-444-85193-3, Zbl 0369.94008.
* [C. J. Stone, *Optimal Global Rates of Convergence for Nonparametric Regression*][stone_1982]
  (1982), The Annals of Statistics, doi:10.1214/aos/1176345969.
* Petr Zamolodtchikov, *A Minimax Theory of Nonparametric Regression Under Covariate Shift*,
  arXiv:2603.05897 (2026) (source licensed under CC BY 4.0).

## Tags

Varshamov–Gilbert, Hamming packing, hypercube grid, Hölder bump, minimax lower bound
-/

public section

open MeasureTheory Set
open scoped NNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Binary Varshamov–Gilbert lemma -/

section BinaryVarshamovGilbert

/-- The binary Hamming ball of radius `r` centered at `u : Fin M → Bool`, consisting of all
binary words `v` with `hammingDist u v ≤ r`. -/
@[expose] def boolHammingBall (M : ℕ) (u : Fin M → Bool) (r : ℕ) : Finset (Fin M → Bool) :=
  Finset.univ.filter fun v ↦ hammingDist u v ≤ r

/-- Definitional expansion of `ProbabilityTheory.boolHammingBall`. -/
theorem boolHammingBall_def (M : ℕ) (u : Fin M → Bool) (r : ℕ) :
    boolHammingBall M u r = Finset.univ.filter fun v ↦ hammingDist u v ≤ r := rfl

/-- Membership characterization of `ProbabilityTheory.boolHammingBall`. -/
@[simp, grind =]
theorem mem_boolHammingBall {M r : ℕ} {u v : Fin M → Bool} :
    v ∈ boolHammingBall M u r ↔ hammingDist u v ≤ r := by
  simp [boolHammingBall_def]

/-- Every binary word belongs to its own Hamming ball of any radius `r`. -/
theorem self_mem_boolHammingBall (M : ℕ) (u : Fin M → Bool) (r : ℕ) :
    u ∈ boolHammingBall M u r := by
  simp

/-- Exact cardinality of a binary Hamming ball of radius `r` around `u : Fin M → Bool`:
`(boolHammingBall M u r).card = ∑ k ∈ Finset.range (r + 1), M.choose k`. -/
theorem card_boolHammingBall_eq (M : ℕ) (u : Fin M → Bool) (r : ℕ) :
    (boolHammingBall M u r).card = ∑ k ∈ Finset.range (r + 1), M.choose k := by
  let diffSet : (Fin M → Bool) → Finset (Fin M) :=
    fun v ↦ Finset.univ.filter fun i ↦ u i ≠ v i
  let flipAt : Finset (Fin M) → (Fin M → Bool) :=
    fun S i ↦ if i ∈ S then !(u i) else u i
  have hdiff_card : ∀ v, (diffSet v).card = hammingDist u v := fun _ ↦ rfl
  have hbij : (boolHammingBall M u r).card =
      (Finset.univ.filter fun S : Finset (Fin M) ↦ S.card ≤ r).card := by
    refine Finset.card_bij (fun v _ ↦ diffSet v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hdiff_card v).symm ▸ mem_boolHammingBall.mp hv⟩
    · intro v₁ _ v₂ _ heq
      funext i
      have hiff : u i ≠ v₁ i ↔ u i ≠ v₂ i := by
        simpa [diffSet] using Finset.ext_iff.mp heq i
      cases h0 : u i <;> cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all
    · intro S hS
      refine ⟨flipAt S, mem_boolHammingBall.mpr ?_, ?_⟩
      · have hds : diffSet (flipAt S) = S := by
          ext i
          by_cases hi : i ∈ S <;> simp [diffSet, flipAt, hi]
        rw [← hdiff_card, hds]
        exact (Finset.mem_filter.mp hS).2
      · ext i
        by_cases hi : i ∈ S <;> simp [diffSet, flipAt, hi]
  have hunion : (Finset.univ.filter fun S : Finset (Fin M) ↦ S.card ≤ r) =
      (Finset.range (r + 1)).biUnion fun k ↦
        Finset.powersetCard k (Finset.univ : Finset (Fin M)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hdisj : ((Finset.range (r + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin M)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)
  rw [hbij, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Volume upper bound on a binary Hamming ball:
`(boolHammingBall M u r).card ≤ ∑ k ∈ Finset.range (r + 1), M.choose k`. -/
theorem card_boolHammingBall_le (M : ℕ) (u : Fin M → Bool) (r : ℕ) :
    (boolHammingBall M u r).card ≤ ∑ k ∈ Finset.range (r + 1), M.choose k :=
  (card_boolHammingBall_eq M u r).le

/-- Lower-tail binomial Chernoff bound for the symmetric binary Hamming ball sum at radius
`M / 8`: `(∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) / (2 : ℝ) ^ M ≤
  Real.exp (-(9 : ℝ) * M / 64)`. -/
theorem sum_choose_div_two_pow_le_exp (M : ℕ) :
    (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) / (2 : ℝ) ^ M ≤
      Real.exp (-(9 : ℝ) * M / 64) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hsum : Bin(M, p).real (Set.Iic (M / 8)) =
      (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) / (2 : ℝ) ^ M := by
    rw [binomial_real_Iic_eq_sum, hp_val, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := by
      have hk' : k ≤ M / 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    have hpow : (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (M - k) = ((2 : ℝ) ^ M)⁻¹ := by
      rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← pow_add,
        Nat.add_sub_of_le hkM, one_div, inv_pow]
    rw [mul_assoc, hpow, div_eq_mul_inv]
  have hsub : Set.Iic (M / 8) ⊆ {k : ℕ | (k : ℝ) ≤ (1 - (3 / 4 : ℝ)) * ((p : ℝ) * M)} := by
    intro k hk
    simp only [Set.mem_Iic] at hk
    simp only [Set.mem_ofPred_eq, hp_val]
    have hk_real : (k : ℝ) ≤ ((M / 8 : ℕ) : ℝ) := by exact_mod_cast hk
    have hdiv_real : ((M / 8 : ℕ) : ℝ) ≤ (M : ℝ) / 8 := by
      have hnat : 8 * (M / 8) ≤ M := by omega
      have hcast : (8 : ℝ) * ((M / 8 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hmono := measureReal_mono (μ := Bin(M, p)) hsub
  have hcher := binomial_real_le_one_sub_mul_le_exp M p (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have halg : -((p : ℝ) * (M : ℝ)) * (3 / 4 : ℝ) ^ 2 / 2 = -(9 : ℝ) * M / 64 := by
    rw [hp_val]; ring
  rw [halg] at hcher
  exact hsum ▸ hmono.trans hcher

/-- Multiplicative lower-tail volume bound for binary Hamming balls of radius `M / 8`:
`(∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / 8) ≤ (2 : ℝ) ^ M`. -/
theorem sum_choose_mul_two_rpow_le_two_pow (M : ℕ) :
    (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / 8) ≤
      (2 : ℝ) ^ M := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h1 : (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) ≤
      (2 : ℝ) ^ M * Real.exp (-(9 : ℝ) * M / 64) := by
    linarith [(div_le_iff₀ hpow_pos).mp (sum_choose_div_two_pow_le_exp M)]
  have hrpow : (2 : ℝ) ^ ((M : ℝ) / 8) = Real.exp (((M : ℝ) / 8) * Real.log 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp_le : Real.exp (-(9 : ℝ) * M / 64) * (2 : ℝ) ^ ((M : ℝ) / 8) ≤ 1 := by
    rw [hrpow, ← Real.exp_add, Real.exp_le_one_iff]
    have hmul : ((M : ℝ) / 8) * Real.log 2 ≤ (M : ℝ) / 8 := by
      have hm : (0 : ℝ) ≤ (M : ℝ) / 8 := by positivity
      calc ((M : ℝ) / 8) * Real.log 2 ≤ ((M : ℝ) / 8) * 1 := mul_le_mul_of_nonneg_left hlog2 hm
        _ = (M : ℝ) / 8 := mul_one _
    linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  calc (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / 8)
      ≤ ((2 : ℝ) ^ M * Real.exp (-(9 : ℝ) * M / 64)) * (2 : ℝ) ^ ((M : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ M * (Real.exp (-(9 : ℝ) * M / 64) * (2 : ℝ) ^ ((M : ℝ) / 8)) := by ring
    _ ≤ (2 : ℝ) ^ M * 1 := mul_le_mul_of_nonneg_left hexp_le hpow_pos.le
    _ = (2 : ℝ) ^ M := mul_one _

/-- **Binary Varshamov–Gilbert lemma**: for every `M : ℕ`, there exists a subset
`B ⊆ Fin M → Bool` with `(2 : ℝ) ^ ((M : ℝ) / 8) ≤ B.card` such that any two distinct words in
`B` have Hamming distance strictly greater than `M / 8`. -/
theorem exists_binary_varshamov_gilbert (M : ℕ) :
    ∃ B : Finset (Fin M → Bool),
      (2 : ℝ) ^ ((M : ℝ) / 8) ≤ (B.card : ℝ) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → M / 8 < hammingDist b b' := by
  let vol := ∑ k ∈ Finset.range (M / 8 + 1), M.choose k
  obtain ⟨B, _, hsep, hcard⟩ := exists_maximal_separated_subset_card_ge
    (Finset.univ : Finset (Fin M → Bool)) hammingDist
    (fun u _ ↦ hammingDist_self u) (fun u _ v _ ↦ hammingDist_comm u v) (M / 8) vol
    (fun u _ ↦ by simpa only [← boolHammingBall_def] using card_boolHammingBall_le M u (M / 8))
  have huniv : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by
    simp
  rw [huniv] at hcard
  have hcard_r : (2 : ℝ) ^ M ≤ (B.card : ℝ) * (vol : ℝ) := by exact_mod_cast hcard
  have hvol_cast : (vol : ℝ) = ∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ) := by
    simp [vol]
  have hvol_pos : (0 : ℝ) < (vol : ℝ) := by
    have h0 : 0 ∈ Finset.range (M / 8 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hge : 1 ≤ vol := by
      simpa [vol] using Finset.single_le_sum (f := fun k ↦ M.choose k) (fun _ _ ↦ Nat.zero_le _) h0
    exact_mod_cast hge
  have hmul : (2 : ℝ) ^ ((M : ℝ) / 8) * (vol : ℝ) ≤ (B.card : ℝ) * (vol : ℝ) := by
    have hbound := sum_choose_mul_two_rpow_le_two_pow M
    rw [← hvol_cast, mul_comm] at hbound
    exact hbound.trans hcard_r
  exact ⟨B, le_of_mul_le_mul_right hmul hvol_pos, hsep⟩

/-- **Logarithmic binary Varshamov–Gilbert lemma** for `8 ≤ M`: there exists a packing
`B : Finset (Fin M → Bool)` with `2 ≤ B.card`, `(M : ℝ) / 8 * Real.log 2 ≤ Real.log B.card`, and
Hamming separation `(M : ℝ) / 8 ≤ (hammingDist b b' : ℝ)` between distinct elements. -/
theorem exists_binary_varshamov_gilbert_ge_eight {M : ℕ} (hM : 8 ≤ M) :
    ∃ B : Finset (Fin M → Bool),
      2 ≤ B.card ∧
      (M : ℝ) / 8 * Real.log 2 ≤ Real.log (B.card : ℝ) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (M : ℝ) / 8 ≤ (hammingDist b b' : ℝ) := by
  obtain ⟨B, hcard, hsep⟩ := exists_binary_varshamov_gilbert M
  have htwo_le : (2 : ℝ) ≤ (B.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) / 8 := by
      have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hmono : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_one] at hmono
    linarith
  have hcard_nat : 2 ≤ B.card := by exact_mod_cast htwo_le
  have hlog : (M : ℝ) / 8 * Real.log 2 ≤ Real.log (B.card : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) / 8) := by positivity
    have hle := Real.log_le_log hpos hcard
    rwa [Real.log_rpow zero_lt_two] at hle
  refine ⟨B, hcard_nat, hlog, fun b hb b' hb' hne ↦ ?_⟩
  have hlt : M / 8 < hammingDist b b' := hsep b hb b' hb' hne
  have hsucc : M < 8 * hammingDist b b' := by omega
  have hreal : (M : ℝ) < 8 * (hammingDist b b' : ℝ) := by exact_mod_cast hsucc
  linarith

end BinaryVarshamovGilbert

/-! ### 2. Disjoint $2h$-separated hypercube grid in `EuclideanSpace ℝ (Fin d)` -/

section CubeGrid

/-- Center point in `EuclideanSpace ℝ (Fin d)` of the grid cell indexed by `α : Fin d → Fin m`
with lower-left anchor `a` and half-width `h`: coordinate `i` equals
`a + (2 * (α i : ℝ) + 1) * h`. -/
@[expose] noncomputable def cubeGridCenter {d m : ℕ} (a h : ℝ) (α : Fin d → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ a + (2 * (α i : ℝ) + 1) * h

/-- Definitional expansion of `ProbabilityTheory.cubeGridCenter`. -/
theorem cubeGridCenter_def {d m : ℕ} (a h : ℝ) (α : Fin d → Fin m) :
    cubeGridCenter a h α = WithLp.toLp 2 fun i ↦ a + (2 * (α i : ℝ) + 1) * h := rfl

/-- Coordinate evaluation of `ProbabilityTheory.cubeGridCenter`. -/
@[simp, grind =]
theorem cubeGridCenter_apply {d m : ℕ} (a h : ℝ) (α : Fin d → Fin m) (i : Fin d) :
    cubeGridCenter a h α i = a + (2 * (α i : ℝ) + 1) * h := rfl

/-- Distinct grid indices yield centers separated by Euclidean distance at least `2 * h`
whenever `0 ≤ h`. -/
theorem dist_cubeGridCenter_ge {d m : ℕ} {a h : ℝ} (hh : 0 ≤ h)
    {α β : Fin d → Fin m} (hαβ : α ≠ β) :
    2 * h ≤ dist (cubeGridCenter a h α) (cubeGridCenter a h β) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hαβ
  have hcoord_diff : 1 ≤ |(α i : ℝ) - (β i : ℝ)| := by
    have hnat : (α i : ℕ) ≠ (β i : ℕ) := Fin.val_ne_of_ne hi
    rcases lt_or_gt_of_ne hnat with hlt | hgt
    · have hle : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hdist_i : 2 * h ≤ dist (cubeGridCenter a h α i) (cubeGridCenter a h β i) := by
    rw [Real.dist_eq, cubeGridCenter_apply, cubeGridCenter_apply,
      show a + (2 * (α i : ℝ) + 1) * h - (a + (2 * (β i : ℝ) + 1) * h) =
        2 * h * ((α i : ℝ) - (β i : ℝ)) by ring,
      abs_mul, abs_of_nonneg (by linarith)]
    calc 2 * h = 2 * h * 1 := (mul_one _).symm
      _ ≤ 2 * h * |(α i : ℝ) - (β i : ℝ)| :=
        mul_le_mul_of_nonneg_left hcoord_diff (by linarith)
  exact hdist_i.trans (PiLp.dist_apply_le _ _ i)

/-- Open Euclidean balls of radius `h` around distinct `cubeGridCenter` points are pairwise
disjoint. -/
theorem pairwiseDisjoint_ball_cubeGridCenter {d m : ℕ} (a h : ℝ) :
    Pairwise fun α β : Fin d → Fin m ↦
      Disjoint (Metric.ball (cubeGridCenter a h α) h) (Metric.ball (cubeGridCenter a h β) h) := by
  intro α β hne
  rcases le_or_gt h 0 with hh | hh
  · simp [Metric.ball_eq_empty.mpr hh]
  · exact Metric.ball_disjoint_ball (by linarith [@dist_cubeGridCenter_ge d m a h hh.le α β hne])

/-- Under `0 ≤ h` and `(m : ℝ) * (2 * h) ≤ b - a`, every closed Euclidean `h`-ball centered at a
`cubeGridCenter` lies inside the closed hypercube `{x | ∀ i, x i ∈ Set.Icc a b}`. -/
theorem closedBall_cubeGridCenter_subset {d m : ℕ} {a b h : ℝ} (hh : 0 ≤ h)
    (hm : (m : ℝ) * (2 * h) ≤ b - a) (α : Fin d → Fin m) :
    Metric.closedBall (cubeGridCenter a h α) h ⊆ {x | ∀ i, x i ∈ Set.Icc a b} := by
  intro x hx i
  have hdist_i : |x i - cubeGridCenter a h α i| ≤ h := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le x (cubeGridCenter a h α) i).trans (Metric.mem_closedBall.mp hx)
  have hbounds := abs_le.mp hdist_i
  rw [cubeGridCenter_apply] at hbounds
  have hi_succ : (α i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (α i).isLt
  refine ⟨?_, ?_⟩
  · have hmul : 0 ≤ 2 * (α i : ℝ) * h := by positivity
    linarith
  · have hmul : (2 * (α i : ℝ) + 2) * h ≤ (m : ℝ) * (2 * h) := by nlinarith
    linarith

/-- Under `0 ≤ h` and `(m : ℝ) * (2 * h) ≤ b - a`, every open Euclidean `h`-ball centered at a
`cubeGridCenter` lies inside `{x | ∀ i, x i ∈ Set.Icc a b}`. -/
theorem ball_cubeGridCenter_subset {d m : ℕ} {a b h : ℝ} (hh : 0 ≤ h)
    (hm : (m : ℝ) * (2 * h) ≤ b - a) (α : Fin d → Fin m) :
    Metric.ball (cubeGridCenter a h α) h ⊆ {x | ∀ i, x i ∈ Set.Icc a b} :=
  Metric.ball_subset_closedBall.trans (closedBall_cubeGridCenter_subset hh hm α)

/-- The floor grid count `Nat.floor ((b - a) / (2 * h))` satisfies the box-fit condition
`(m : ℝ) * (2 * h) ≤ b - a` whenever `0 < h` and `0 ≤ b - a`. -/
theorem natFloor_cubeGrid_mul_le {a b h : ℝ} (hh : 0 < h) (hba : 0 ≤ b - a) :
    (Nat.floor ((b - a) / (2 * h)) : ℝ) * (2 * h) ≤ b - a := by
  have hle : (Nat.floor ((b - a) / (2 * h)) : ℝ) ≤ (b - a) / (2 * h) :=
    Nat.floor_le (div_nonneg hba (by linarith))
  exact (le_div_iff₀ (by linarith)).mp hle

/-- Cardinality lower bound for the hypercube grid of side step `2 * h` inside `[a, b]^d`:
whenever `0 < h` and `4 * h ≤ b - a`,
`((b - a) / (4 * h)) ^ d ≤ ((Nat.floor ((b - a) / (2 * h)) ^ d : ℕ) : ℝ)`. -/
theorem card_cubeGrid_ge (d : ℕ) {a b h : ℝ} (hh : 0 < h) (hba : 4 * h ≤ b - a) :
    ((b - a) / (4 * h)) ^ d ≤ ((Nat.floor ((b - a) / (2 * h)) ^ d : ℕ) : ℝ) := by
  have hu_ge : 2 ≤ (b - a) / (2 * h) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hlt := Nat.lt_floor_add_one ((b - a) / (2 * h))
  have hbase : (b - a) / (4 * h) ≤ (Nat.floor ((b - a) / (2 * h)) : ℝ) := by
    have hhalf : (b - a) / (4 * h) = ((b - a) / (2 * h)) / 2 := by ring
    rw [hhalf]
    linarith
  have hpow : ((b - a) / (4 * h)) ^ d ≤ (Nat.floor ((b - a) / (2 * h)) : ℝ) ^ d :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hbase d
  simpa only [Nat.cast_pow] using hpow

/-- Canonical equivalence reindexing grid tuples `Fin d → Fin m` by `Fin (m ^ d)`. -/
@[expose] noncomputable def cubeGridEquiv (d m : ℕ) : Fin (m ^ d) ≃ (Fin d → Fin m) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- `Fin (m ^ d)`-indexed hypercube grid center in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def cubeGridPoint {d m : ℕ} (a h : ℝ) (j : Fin (m ^ d)) :
    EuclideanSpace ℝ (Fin d) :=
  cubeGridCenter a h (cubeGridEquiv d m j)

/-- Definitional expansion of `ProbabilityTheory.cubeGridPoint`. -/
theorem cubeGridPoint_def {d m : ℕ} (a h : ℝ) (j : Fin (m ^ d)) :
    cubeGridPoint a h j = cubeGridCenter a h (cubeGridEquiv d m j) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.cubeGridPoint`. -/
@[simp, grind =]
theorem cubeGridPoint_apply {d m : ℕ} (a h : ℝ) (j : Fin (m ^ d)) (i : Fin d) :
    cubeGridPoint a h j i = a + (2 * (cubeGridEquiv d m j i : ℝ) + 1) * h := rfl

/-- Distinct `Fin (m ^ d)`-indexed grid points lie at Euclidean distance at least `2 * h`
when `0 ≤ h`. -/
theorem dist_cubeGridPoint_ge {d m : ℕ} {a h : ℝ} (hh : 0 ≤ h)
    {j k : Fin (m ^ d)} (hjk : j ≠ k) :
    2 * h ≤ dist (cubeGridPoint a h j) (cubeGridPoint a h k) :=
  dist_cubeGridCenter_ge hh ((cubeGridEquiv d m).injective.ne hjk)

/-- Open Euclidean balls of radius `h` around `cubeGridPoint` are pairwise disjoint. -/
theorem pairwiseDisjoint_ball_cubeGridPoint {d m : ℕ} (a h : ℝ) :
    Pairwise fun j k : Fin (m ^ d) ↦
      Disjoint (Metric.ball (cubeGridPoint a h j) h) (Metric.ball (cubeGridPoint a h k) h) :=
  fun _ _ hjk ↦ pairwiseDisjoint_ball_cubeGridCenter a h ((cubeGridEquiv d m).injective.ne hjk)

/-- Closed Euclidean `h`-balls around `cubeGridPoint` lie inside `[a, b]^d` whenever `0 ≤ h` and
`(m : ℝ) * (2 * h) ≤ b - a`. -/
theorem closedBall_cubeGridPoint_subset {d m : ℕ} {a b h : ℝ} (hh : 0 ≤ h)
    (hm : (m : ℝ) * (2 * h) ≤ b - a) (j : Fin (m ^ d)) :
    Metric.closedBall (cubeGridPoint a h j) h ⊆ {x | ∀ i, x i ∈ Set.Icc a b} :=
  closedBall_cubeGridCenter_subset hh hm (cubeGridEquiv d m j)

end CubeGrid

/-! ### 3. Compactly supported $\beta$-Hölder bump kernel & separated bump linear combinations -/

section BumpKernel

/-- Compactly supported tent bump on the unit Euclidean ball of `EuclideanSpace ℝ (Fin d)`:
`unitBallBump d u = max (1 - ‖u‖) 0`. -/
@[expose] noncomputable def unitBallBump (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (1 - ‖u‖) 0

/-- Definitional expansion of `ProbabilityTheory.unitBallBump`. -/
theorem unitBallBump_def (d : ℕ) :
    unitBallBump d = fun u ↦ max (1 - ‖u‖) 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.unitBallBump`. -/
@[grind =]
theorem unitBallBump_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    unitBallBump d u = max (1 - ‖u‖) 0 := rfl

/-- `ProbabilityTheory.unitBallBump` is pointwise nonnegative. -/
theorem unitBallBump_nonneg (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ unitBallBump d u :=
  le_max_right _ _

/-- `ProbabilityTheory.unitBallBump` is pointwise bounded above by `1`. -/
theorem unitBallBump_le_one (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : unitBallBump d u ≤ 1 := by
  rw [unitBallBump_apply]
  exact max_le (sub_le_self 1 (norm_nonneg u)) zero_le_one

/-- `ProbabilityTheory.unitBallBump` vanishes whenever `1 ≤ ‖u‖`. -/
theorem unitBallBump_eq_zero_of_one_le_norm {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : 1 ≤ ‖u‖) : unitBallBump d u = 0 := by
  rw [unitBallBump_apply, max_eq_right (sub_nonpos.mpr hu)]

/-- `ProbabilityTheory.unitBallBump` vanishes outside the open unit ball `Metric.ball 0 1`. -/
theorem unitBallBump_eq_zero_of_notMem_ball {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∉ Metric.ball 0 1) : unitBallBump d u = 0 := by
  apply unitBallBump_eq_zero_of_one_le_norm
  simpa [Metric.mem_ball, dist_zero_right, not_lt] using hu

/-- `ProbabilityTheory.unitBallBump` has compact support contained in `Metric.closedBall 0 1`. -/
theorem hasCompactSupport_unitBallBump (d : ℕ) : HasCompactSupport (unitBallBump d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun u hu ↦ ?_
  rw [Function.mem_support] at hu
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hu (unitBallBump_eq_zero_of_one_le_norm (le_of_not_ge hlt))

/-- `ProbabilityTheory.unitBallBump` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_unitBallBump (d : ℕ) : LipschitzWith 1 (unitBallBump d) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, unitBallBump_apply, unitBallBump_apply]
  refine (abs_max_sub_max_le_abs (1 - ‖u‖) (1 - ‖v‖) 0).trans ?_
  rw [show (1 - ‖u‖) - (1 - ‖v‖) = -(‖u‖ - ‖v‖) by ring, abs_neg, dist_eq_norm]
  exact abs_norm_sub_norm_le u v

/-- `ProbabilityTheory.unitBallBump` is `β`-Hölder with constant `1` for every `β ∈ (0, 1]`. -/
theorem holderWith_unitBallBump {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HolderWith 1 (NNReal.mk β hβ0.le) (unitBallBump d) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun u _ v _ ↦ ?_
  rw [NNReal.coe_one, one_mul, NNReal.coe_mk]
  have hdiff_le_one : dist (unitBallBump d u) (unitBallBump d v) ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    have hu0 := unitBallBump_nonneg d u
    have hu1 := unitBallBump_le_one d u
    have hv0 := unitBallBump_nonneg d v
    have hv1 := unitBallBump_le_one d v
    constructor <;> linarith
  have hdiff_le_dist : dist (unitBallBump d u) (unitBallBump d v) ≤ dist u v := by
    simpa using (lipschitzWith_unitBallBump d).dist_le_mul u v
  rcases le_total (dist u v) 1 with hle | hge
  · refine hdiff_le_dist.trans ?_
    calc dist u v = dist u v ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ dist u v ^ β :=
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hle hβ0.le hβ1
  · exact hdiff_le_one.trans (Real.one_le_rpow hge hβ0.le)

/-- `ProbabilityTheory.unitBallBump` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_unitBallBump (d : ℕ) : Continuous (unitBallBump d) :=
  (lipschitzWith_unitBallBump d).continuous

/-- `ProbabilityTheory.unitBallBump` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_unitBallBump (d : ℕ) : Measurable (unitBallBump d) :=
  (continuous_unitBallBump d).measurable

/-- The squared unit ball bump `u ↦ (unitBallBump d u) ^ 2` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_unitBallBump_sq (d : ℕ) :
    Integrable (fun u ↦ (unitBallBump d u) ^ 2) volume :=
  ((continuous_pow 2).comp (continuous_unitBallBump d)).integrable_of_hasCompactSupport
    ((hasCompactSupport_unitBallBump d).comp_left (by norm_num))

/-- The $L^2(\mathrm{volume})$ norm squared of `ProbabilityTheory.unitBallBump` is strictly
positive for every dimension `d : ℕ`. -/
theorem integral_unitBallBump_sq_pos (d : ℕ) :
    0 < ∫ u, (unitBallBump d u) ^ 2 ∂volume := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (1 / 2)
  have hs_meas : MeasurableSet s := measurableSet_closedBall
  have hs_pos : 0 < volume s :=
    Metric.measure_closedBall_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hs_lt_top : volume s < ⊤ := measure_closedBall_lt_top
  have hs_real_pos : 0 < volume.real s := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
  have hint_ind : Integrable (s.indicator fun _ ↦ (1 / 4 : ℝ)) volume :=
    (integrable_indicator_iff hs_meas).mpr (integrableOn_const hs_lt_top.ne)
  have hle : (s.indicator fun _ ↦ (1 / 4 : ℝ)) ≤ fun u ↦ (unitBallBump d u) ^ 2 := by
    intro u
    by_cases hu : u ∈ s
    · rw [Set.indicator_of_mem hu]
      have hnorm : ‖u‖ ≤ 1 / 2 := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hu
      have hge : 1 / 2 ≤ unitBallBump d u := by
        rw [unitBallBump_apply]
        exact (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖u‖).trans (le_max_left _ _)
      nlinarith
    · rw [Set.indicator_of_notMem hu]
      exact sq_nonneg _
  have hmono : ∫ u, s.indicator (fun _ ↦ (1 / 4 : ℝ)) u ∂volume ≤
      ∫ u, (unitBallBump d u) ^ 2 ∂volume :=
    integral_mono hint_ind (integrable_unitBallBump_sq d) hle
  have hval : ∫ u, s.indicator (fun _ ↦ (1 / 4 : ℝ)) u ∂volume = (1 / 4 : ℝ) * volume.real s := by
    rw [integral_indicator hs_meas, setIntegral_const, smul_eq_mul, mul_comm]
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hs_real_pos]

/-- Rescaled $\beta$-Hölder bump centered at `z` with radius `h` and amplitude `(L / 2) * h ^ β`:
`scaledBallBump d L β h z x = (L / 2) * h ^ β * unitBallBump d (h⁻¹ • (x - z))`. -/
@[expose] noncomputable def scaledBallBump (d : ℕ) (L β h : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (L / 2) * h ^ β * unitBallBump d (h⁻¹ • (x - z))

/-- Definitional expansion of `ProbabilityTheory.scaledBallBump`. -/
theorem scaledBallBump_def (d : ℕ) (L β h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    scaledBallBump d L β h z =
      fun x ↦ (L / 2) * h ^ β * unitBallBump d (h⁻¹ • (x - z)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.scaledBallBump`. -/
@[grind =]
theorem scaledBallBump_apply (d : ℕ) (L β h : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    scaledBallBump d L β h z x = (L / 2) * h ^ β * unitBallBump d (h⁻¹ • (x - z)) := rfl

/-- `ProbabilityTheory.scaledBallBump` is nonnegative whenever `0 ≤ L` and `0 ≤ h`. -/
theorem scaledBallBump_nonneg {d : ℕ} {L β h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (z x : EuclideanSpace ℝ (Fin d)) : 0 ≤ scaledBallBump d L β h z x := by
  rw [scaledBallBump_apply]
  exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hh β)) (unitBallBump_nonneg d _)

/-- Upper bound `scaledBallBump d L β h z x ≤ L / 2` for `0 ≤ L`, `0 < h ≤ 1`, and `0 < β`. -/
theorem scaledBallBump_le {d : ℕ} {L β h : ℝ} (hL : 0 ≤ L) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hβ : 0 < β) (z x : EuclideanSpace ℝ (Fin d)) : scaledBallBump d L β h z x ≤ L / 2 := by
  rw [scaledBallBump_apply]
  have hrpow : h ^ β ≤ 1 := Real.rpow_le_one hh0.le hh1 hβ.le
  calc (L / 2) * h ^ β * unitBallBump d (h⁻¹ • (x - z))
      ≤ (L / 2) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by linarith))
          (unitBallBump_le_one d _) (unitBallBump_nonneg d _) (by linarith)
    _ = L / 2 := by ring

/-- `ProbabilityTheory.scaledBallBump` vanishes outside the open ball `Metric.ball z h` whenever
`0 < h`. -/
theorem scaledBallBump_eq_zero_of_notMem_ball {d : ℕ} {L β h : ℝ}
    {z x : EuclideanSpace ℝ (Fin d)} (hh : 0 < h) (hx : x ∉ Metric.ball z h) :
    scaledBallBump d L β h z x = 0 := by
  rw [scaledBallBump_apply]
  have hdist : h ≤ dist x z := by simpa [Metric.mem_ball, not_lt] using hx
  have hnorm : 1 ≤ ‖h⁻¹ • (x - z)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), ← dist_eq_norm]
    calc 1 = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * dist x z := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh.le)
  rw [unitBallBump_eq_zero_of_one_le_norm hnorm, mul_zero]

/-- Pointwise $\beta$-Hölder bound for `ProbabilityTheory.scaledBallBump`: for `0 ≤ L`,
`β ∈ (0, 1]`, and `0 < h`,
`|scaledBallBump d L β h z x - scaledBallBump d L β h z y| ≤ (L / 2) * dist x y ^ β`. -/
theorem scaledBallBump_holder {d : ℕ} {L β h : ℝ} (hL : 0 ≤ L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (z x y : EuclideanSpace ℝ (Fin d)) :
    |scaledBallBump d L β h z x - scaledBallBump d L β h z y| ≤ (L / 2) * dist x y ^ β := by
  rw [scaledBallBump_apply, scaledBallBump_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hh.le β))]
  have hhold := (holderWith_unitBallBump (d := d) hβ0 hβ1).dist_le
    (h⁻¹ • (x - z)) (h⁻¹ • (y - z))
  rw [Real.dist_eq, NNReal.coe_one, one_mul, NNReal.coe_mk] at hhold
  have hdist_scaled : dist (h⁻¹ • (x - z)) (h⁻¹ • (y - z)) = h⁻¹ * dist x y := by
    rw [dist_eq_norm, show h⁻¹ • (x - z) - h⁻¹ • (y - z) = h⁻¹ • (x - y) by
      rw [← smul_sub]; congr 1; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), dist_eq_norm]
  rw [hdist_scaled, Real.mul_rpow (inv_nonneg.mpr hh.le) dist_nonneg] at hhold
  calc (L / 2) * h ^ β * |unitBallBump d (h⁻¹ • (x - z)) - unitBallBump d (h⁻¹ • (y - z))|
      ≤ (L / 2) * h ^ β * ((h⁻¹) ^ β * dist x y ^ β) :=
        mul_le_mul_of_nonneg_left hhold (mul_nonneg (by linarith) (Real.rpow_nonneg hh.le β))
    _ = (L / 2) * ((h * h⁻¹) ^ β * dist x y ^ β) := by
        rw [mul_assoc, ← mul_assoc (h ^ β), ← Real.mul_rpow hh.le (inv_nonneg.mpr hh.le)]
    _ = (L / 2) * dist x y ^ β := by
        rw [mul_inv_cancel₀ hh.ne', Real.one_rpow, one_mul]

/-- `ProbabilityTheory.scaledBallBump` is continuous in `x`. -/
@[fun_prop]
theorem continuous_scaledBallBump (d : ℕ) (L β h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Continuous (scaledBallBump d L β h z) := by
  unfold scaledBallBump
  fun_prop

/-- `ProbabilityTheory.scaledBallBump` is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_scaledBallBump (d : ℕ) (L β h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable (scaledBallBump d L β h z) :=
  (continuous_scaledBallBump d L β h z).measurable

/-- `ProbabilityTheory.scaledBallBump` has compact support whenever `0 < h`. -/
theorem hasCompactSupport_scaledBallBump {d : ℕ} (L β : ℝ) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (scaledBallBump d L β h z) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z h) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  exact hx (scaledBallBump_eq_zero_of_notMem_ball hh
    (fun hb ↦ hnot (Metric.ball_subset_closedBall hb)))

/-- The squared rescaled bump `x ↦ (scaledBallBump d L β h z x) ^ 2` is Lebesgue integrable
whenever `0 < h`. -/
theorem integrable_scaledBallBump_sq {d : ℕ} (L β : ℝ) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ (scaledBallBump d L β h z x) ^ 2) volume :=
  ((continuous_pow 2).comp (continuous_scaledBallBump d L β h z)).integrable_of_hasCompactSupport
    ((hasCompactSupport_scaledBallBump L β hh z).comp_left (by norm_num))

/-- Exact $L^2(\mathrm{volume})$ scaling identity for `ProbabilityTheory.scaledBallBump`: for
`0 < h`, `∫ x, (scaledBallBump d L β h z x) ^ 2 ∂volume =
  (L / 2) ^ 2 * h ^ (2 * β + d) * ∫ u, (unitBallBump d u) ^ 2 ∂volume`. -/
theorem integral_scaledBallBump_sq {d : ℕ} (L β : ℝ) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (scaledBallBump d L β h z x) ^ 2 ∂volume =
      (L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * ∫ u, (unitBallBump d u) ^ 2 ∂volume := by
  have hrew : (fun x ↦ (scaledBallBump d L β h z x) ^ 2) =
      fun x ↦ ((L / 2) ^ 2 * (h ^ β) ^ 2) * (unitBallBump d (h⁻¹ • (x - z))) ^ 2 := by
    ext x
    rw [scaledBallBump_apply]
    ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun y ↦ (unitBallBump d (h⁻¹ • y)) ^ 2) z,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun u ↦ (unitBallBump d u) ^ 2) hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_assoc ((L / 2) ^ 2)]
  congr 2
  rw [← Real.rpow_natCast (h ^ β) 2, ← Real.rpow_mul hh.le,
    ← Real.rpow_natCast h d, ← Real.rpow_add hh]
  congr 1
  norm_num
  ring

/-- Binary linear combination of rescaled bump functions centered at `z : Fin M → ℝ^d` with
coefficients `b : Fin M → Bool`. -/
@[expose] noncomputable def binaryBumpCombo {d M : ℕ} (L β h : ℝ)
    (z : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → Bool)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin M, (if b j then (1 : ℝ) else 0) * scaledBallBump d L β h (z j) x

/-- Definitional expansion of `ProbabilityTheory.binaryBumpCombo`. -/
theorem binaryBumpCombo_def {d M : ℕ} (L β h : ℝ)
    (z : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → Bool) :
    binaryBumpCombo L β h z b =
      fun x ↦ ∑ j : Fin M, (if b j then (1 : ℝ) else 0) * scaledBallBump d L β h (z j) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.binaryBumpCombo`. -/
@[grind =]
theorem binaryBumpCombo_apply {d M : ℕ} (L β h : ℝ)
    (z : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    binaryBumpCombo L β h z b x =
      ∑ j : Fin M, (if b j then (1 : ℝ) else 0) * scaledBallBump d L β h (z j) x := rfl

/-- `ProbabilityTheory.binaryBumpCombo` is nonnegative whenever `0 ≤ L` and `0 ≤ h`. -/
theorem binaryBumpCombo_nonneg {d M : ℕ} {L β h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (z : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ binaryBumpCombo L β h z b x := by
  rw [binaryBumpCombo_apply]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (scaledBallBump_nonneg hL hh _ _)
  split_ifs <;> norm_num

private lemma notMem_ball_of_mem_ball_of_sep {d M : ℕ} {h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)}
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    {x : EuclideanSpace ℝ (Fin d)} {j k : Fin M} (hjk : j ≠ k) (hx : x ∈ Metric.ball (z j) h) :
    x ∉ Metric.ball (z k) h := by
  intro hxk
  have h1 : dist (z j) x < h := by simpa [Metric.mem_ball, dist_comm] using hx
  have h2 : dist x (z k) < h := by simpa [Metric.mem_ball] using hxk
  have htri : dist (z j) (z k) ≤ dist (z j) x + dist x (z k) := dist_triangle _ _ _
  linarith [hsep j k hjk]

/-- When `x ∈ Metric.ball (z j) h` and the centers are `2 * h`-separated, `binaryBumpCombo`
collapses to the single `j`-th term. -/
theorem binaryBumpCombo_eq_single {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) {x : EuclideanSpace ℝ (Fin d)} {j : Fin M} (hx : x ∈ Metric.ball (z j) h) :
    binaryBumpCombo L β h z b x =
      (if b j then (1 : ℝ) else 0) * scaledBallBump d L β h (z j) x := by
  rw [binaryBumpCombo_apply]
  refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
  have hxk : x ∉ Metric.ball (z k) h := notMem_ball_of_mem_ball_of_sep hsep hkj.symm hx
  rw [scaledBallBump_eq_zero_of_notMem_ball hh hxk, mul_zero]

/-- When `x` lies outside every open ball `Metric.ball (z j) h` and `0 < h`, `binaryBumpCombo`
vanishes. -/
theorem binaryBumpCombo_eq_zero_of_forall_notMem_ball {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hh : 0 < h) (b : Fin M → Bool)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin M, x ∉ Metric.ball (z j) h) :
    binaryBumpCombo L β h z b x = 0 := by
  rw [binaryBumpCombo_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [scaledBallBump_eq_zero_of_notMem_ball hh (hx j), mul_zero]

/-- Pointwise upper bound `binaryBumpCombo L β h z b x ≤ L / 2` over `2 * h`-separated centers
for `0 ≤ L`, `0 < h ≤ 1`, and `0 < β`. -/
theorem binaryBumpCombo_le {d M : ℕ} {L β h : ℝ} {z : Fin M → EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hh0 : 0 < h) (hh1 : h ≤ 1) (hβ : 0 < β)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    binaryBumpCombo L β h z b x ≤ L / 2 := by
  by_cases hex : ∃ j : Fin M, x ∈ Metric.ball (z j) h
  · obtain ⟨j, hj⟩ := hex
    rw [binaryBumpCombo_eq_single hh0 hsep b hj]
    have hsb := scaledBallBump_le hL hh0 hh1 hβ (z j) x
    split_ifs <;> linarith
  · push Not at hex
    rw [binaryBumpCombo_eq_zero_of_forall_notMem_ball hh0 b hex]
    linarith

/-- Uniform $L^\infty$ bound `|binaryBumpCombo L β h z b x| ≤ L / 2` over `2 * h`-separated
centers for `0 ≤ L`, `0 < h ≤ 1`, and `0 < β`. -/
theorem binaryBumpCombo_abs_le {d M : ℕ} {L β h : ℝ} {z : Fin M → EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hh0 : 0 < h) (hh1 : h ≤ 1) (hβ : 0 < β)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    |binaryBumpCombo L β h z b x| ≤ L / 2 := by
  rw [abs_of_nonneg (binaryBumpCombo_nonneg hL hh0.le z b x)]
  exact binaryBumpCombo_le hL hh0 hh1 hβ hsep b x

private lemma binaryBumpCombo_le_holder_of_notMem {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hL : 0 ≤ L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) {u v : EuclideanSpace ℝ (Fin d)} {j : Fin M}
    (hu : u ∈ Metric.ball (z j) h) (hv : v ∉ Metric.ball (z j) h) :
    binaryBumpCombo L β h z b u ≤ (L / 2) * dist u v ^ β := by
  rw [binaryBumpCombo_eq_single hh hsep b hu]
  have hv0 : scaledBallBump d L β h (z j) v = 0 := scaledBallBump_eq_zero_of_notMem_ball hh hv
  have hhold := scaledBallBump_holder hL hβ0 hβ1 hh (z j) u v
  rw [hv0, sub_zero, abs_of_nonneg (scaledBallBump_nonneg hL hh.le (z j) u)] at hhold
  have hsb0 := scaledBallBump_nonneg (β := β) hL hh.le (z j) u
  split_ifs
  · simpa using hhold
  · rw [zero_mul]
    exact hsb0.trans hhold

private lemma binaryBumpCombo_le_holder_of_not_same_ball {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hL : 0 ≤ L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) {u v : EuclideanSpace ℝ (Fin d)}
    (hnot : ∀ j : Fin M, u ∈ Metric.ball (z j) h → v ∉ Metric.ball (z j) h) :
    binaryBumpCombo L β h z b u ≤ (L / 2) * dist u v ^ β := by
  by_cases hu : ∃ j : Fin M, u ∈ Metric.ball (z j) h
  · obtain ⟨j, huj⟩ := hu
    exact binaryBumpCombo_le_holder_of_notMem hL hβ0 hβ1 hh hsep b huj (hnot j huj)
  · push Not at hu
    rw [binaryBumpCombo_eq_zero_of_forall_notMem_ball hh b hu]
    positivity

/-- Global $\beta$-Hölder difference bound for `ProbabilityTheory.binaryBumpCombo` over
`2 * h`-separated centers:
`|binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b y| ≤ (L / 2) * dist x y ^ β`. -/
theorem binaryBumpCombo_holder_diff_le {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hL : 0 ≤ L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) (x y : EuclideanSpace ℝ (Fin d)) :
    |binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b y| ≤ (L / 2) * dist x y ^ β := by
  by_cases hsame : ∃ j : Fin M, x ∈ Metric.ball (z j) h ∧ y ∈ Metric.ball (z j) h
  · -- Case 1: `x` and `y` lie in the same bump ball; collapse to a single `scaledBallBump`.
    obtain ⟨j, hxj, hyj⟩ := hsame
    rw [binaryBumpCombo_eq_single hh hsep b hxj, binaryBumpCombo_eq_single hh hsep b hyj,
      ← mul_sub, abs_mul]
    have hhold := scaledBallBump_holder hL hβ0 hβ1 hh (z j) x y
    split_ifs
    · simpa using hhold
    · simp only [abs_zero, zero_mul]
      positivity
  · -- Case 2: no bump ball contains both `x` and `y`; bound each nonnegative value directly.
    push Not at hsame
    have hfx : binaryBumpCombo L β h z b x ≤ (L / 2) * dist x y ^ β :=
      binaryBumpCombo_le_holder_of_not_same_ball hL hβ0 hβ1 hh hsep b hsame
    have hfy : binaryBumpCombo L β h z b y ≤ (L / 2) * dist x y ^ β := by
      rw [dist_comm]
      exact binaryBumpCombo_le_holder_of_not_same_ball hL hβ0 hβ1 hh hsep b
        fun j hyj hxj ↦ hsame j hxj hyj
    have hfx0 := binaryBumpCombo_nonneg (β := β) hL hh.le z b x
    have hfy0 := binaryBumpCombo_nonneg (β := β) hL hh.le z b y
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `HolderWith` formulation of `ProbabilityTheory.binaryBumpCombo_holder_diff_le`. -/
theorem holderWith_binaryBumpCombo {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hL : 0 ≤ L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b : Fin M → Bool) :
    HolderWith (L / 2).toNNReal (NNReal.mk β hβ0.le) (binaryBumpCombo L β h z b) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.dist_eq, NNReal.coe_mk, Real.coe_toNNReal _ (by linarith)]
  exact binaryBumpCombo_holder_diff_le hL hβ0 hβ1 hh hsep b x y

/-- `ProbabilityTheory.binaryBumpCombo` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem binaryBumpCombo_continuous {d M : ℕ} (L β h : ℝ)
    (z : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → Bool) :
    Continuous (binaryBumpCombo L β h z b) := by
  unfold binaryBumpCombo
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_scaledBallBump d L β h (z j))

/-- `ProbabilityTheory.binaryBumpCombo` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem binaryBumpCombo_measurable {d M : ℕ} (L β h : ℝ)
    (z : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → Bool) :
    Measurable (binaryBumpCombo L β h z b) :=
  (binaryBumpCombo_continuous L β h z b).measurable

/-- Pointwise squared-difference decomposition for `ProbabilityTheory.binaryBumpCombo` over
`2 * h`-separated centers when `0 < h`:
`(binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2 =
  ∑ j : Fin M, (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledBallBump d L β h (z j) x) ^ 2`. -/
theorem binaryBumpCombo_sub_sq_eq {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b b' : Fin M → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    (binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2 =
      ∑ j : Fin M, (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledBallBump d L β h (z j) x) ^ 2 := by
  by_cases hex : ∃ j : Fin M, x ∈ Metric.ball (z j) h
  · obtain ⟨j, hj⟩ := hex
    rw [binaryBumpCombo_eq_single hh hsep b hj, binaryBumpCombo_eq_single hh hsep b' hj]
    have hcoeff : ((if b j then (1 : ℝ) else 0) - (if b' j then (1 : ℝ) else 0)) ^ 2 =
        if b j ≠ b' j then (1 : ℝ) else 0 := by
      cases b j <;> cases b' j <;> simp
    have hsum : ∑ k : Fin M, (if b k ≠ b' k then (1 : ℝ) else 0) *
          (scaledBallBump d L β h (z k) x) ^ 2 =
        (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledBallBump d L β h (z j) x) ^ 2 := by
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
      have hxk : x ∉ Metric.ball (z k) h := notMem_ball_of_mem_ball_of_sep hsep hkj.symm hj
      rw [scaledBallBump_eq_zero_of_notMem_ball hh hxk, sq, zero_mul, mul_zero]
    rw [hsum, ← sub_mul, mul_pow, hcoeff]
  · push Not at hex
    rw [binaryBumpCombo_eq_zero_of_forall_notMem_ball hh b hex,
      binaryBumpCombo_eq_zero_of_forall_notMem_ball hh b' hex, sub_self, sq, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [scaledBallBump_eq_zero_of_notMem_ball hh (hex j), sq, zero_mul, mul_zero]

/-- The squared difference of two `ProbabilityTheory.binaryBumpCombo` functions over
`2 * h`-separated centers is Lebesgue integrable whenever `0 < h`. -/
theorem integrable_binaryBumpCombo_sub_sq {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b b' : Fin M → Bool) :
    Integrable (fun x ↦ (binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2)
      volume := by
  have hfun : (fun x ↦ (binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2) =
      fun x ↦ ∑ j : Fin M,
        (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledBallBump d L β h (z j) x) ^ 2 :=
    funext (binaryBumpCombo_sub_sq_eq hh hsep b b')
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_scaledBallBump_sq L β hh (z j)).const_mul _

/-- Exact $L^2(\mathrm{volume})$ separation identity between two `ProbabilityTheory.binaryBumpCombo`
functions over `2 * h`-separated centers when `0 < h`:
`∫ x, (binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2 ∂volume =
  (hammingDist b b' : ℝ) *
    ((L / 2) ^ 2 * h ^ (2 * β + d) * ∫ u, (unitBallBump d u) ^ 2 ∂volume)`. -/
theorem integral_binaryBumpCombo_sub_sq {d M : ℕ} {L β h : ℝ}
    {z : Fin M → EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (b b' : Fin M → Bool) :
    ∫ x, (binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2 ∂volume =
      (hammingDist b b' : ℝ) *
        ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * ∫ u, (unitBallBump d u) ^ 2 ∂volume) := by
  have hfun : (fun x ↦ (binaryBumpCombo L β h z b x - binaryBumpCombo L β h z b' x) ^ 2) =
      fun x ↦ ∑ j : Fin M,
        (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledBallBump d L β h (z j) x) ^ 2 :=
    funext (binaryBumpCombo_sub_sq_eq hh hsep b b')
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_scaledBallBump_sq L β hh (z j)).const_mul _]
  have hterm : ∀ j : Fin M,
      ∫ x, (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledBallBump d L β h (z j) x) ^ 2 ∂volume =
        (if b j ≠ b' j then (1 : ℝ) else 0) *
          ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * ∫ u, (unitBallBump d u) ^ 2 ∂volume) := by
    intro j
    rw [integral_const_mul, integral_scaledBallBump_sq L β hh (z j)]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  classical
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- **Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`** (`M = 8`, `h = 1 / 4`,
`L = 2`, `β = 1 / 2`): produces a binary Varshamov–Gilbert packing `B : Finset (Fin 8 → Bool)` with
`2 ≤ B.card`, separated grid centers `z : Fin 8 → EuclideanSpace ℝ (Fin 1)` whose closed
`(1 / 4)`-balls lie in `[0, 4]`, global `(1 / 2)`-Hölder regularity with constant `≤ 1` and
uniform bound `≤ 1` on the associated bump combinations, and pairwise `L^2(volume)` squared
separation bounded below by `(1 : ℝ) * (1 / 4 : ℝ) ^ 2 * ∫ u, (unitBallBump 1 u) ^ 2 ∂volume > 0`.
-/
theorem exists_witness_hypercubePacking_euclidean_one :
    ∃ B : Finset (Fin 8 → Bool),
      2 ≤ B.card ∧
      let z : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
        fun j ↦ cubeGridPoint (d := 1) (m := 8) 0 (1 / 4) (Fin.cast (by norm_num) j)
      (∀ j : Fin 8, Metric.closedBall (z j) (1 / 4) ⊆ {x | ∀ i, x i ∈ Set.Icc 0 4}) ∧
      (∀ j k : Fin 8, j ≠ k → 2 * (1 / 4 : ℝ) ≤ dist (z j) (z k)) ∧
      (∀ b ∈ B, ∀ x : EuclideanSpace ℝ (Fin 1),
        |binaryBumpCombo 2 (1 / 2) (1 / 4) z b x| ≤ 1) ∧
      (∀ b ∈ B, ∀ x y : EuclideanSpace ℝ (Fin 1),
        |binaryBumpCombo 2 (1 / 2) (1 / 4) z b x -
            binaryBumpCombo 2 (1 / 2) (1 / 4) z b y| ≤
          dist x y ^ (1 / 2 : ℝ)) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
        (1 : ℝ) * (1 / 4 : ℝ) ^ 2 * ∫ u, (unitBallBump 1 u) ^ 2 ∂volume ≤
          ∫ x, (binaryBumpCombo 2 (1 / 2) (1 / 4) z b x -
            binaryBumpCombo 2 (1 / 2) (1 / 4) z b' x) ^ 2 ∂volume ∧
        0 < ∫ x, (binaryBumpCombo 2 (1 / 2) (1 / 4) z b x -
          binaryBumpCombo 2 (1 / 2) (1 / 4) z b' x) ^ 2 ∂volume) := by
  obtain ⟨B, hcard, -, hsep_ham⟩ := exists_binary_varshamov_gilbert_ge_eight (M := 8) le_rfl
  let cast8 : Fin 8 ≃ Fin (8 ^ 1) := finCongr (by norm_num)
  let z : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ cubeGridPoint (d := 1) (m := 8) 0 (1 / 4) (cast8 j)
  have hsep_z : ∀ j k : Fin 8, j ≠ k → 2 * (1 / 4 : ℝ) ≤ dist (z j) (z k) := by
    intro j k hjk
    exact dist_cubeGridPoint_ge (by norm_num) (cast8.injective.ne hjk)
  have hsub_z : ∀ j : Fin 8,
      Metric.closedBall (z j) (1 / 4) ⊆ {x | ∀ i, x i ∈ Set.Icc 0 4} := fun j ↦
    closedBall_cubeGridPoint_subset (by norm_num) (by norm_num) (cast8 j)
  have habs_z : ∀ b ∈ B, ∀ x : EuclideanSpace ℝ (Fin 1),
      |binaryBumpCombo 2 (1 / 2) (1 / 4) z b x| ≤ 1 := fun b _ x ↦ by
    have h := binaryBumpCombo_abs_le (z := z) (L := 2) (β := 1 / 2) (h := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsep_z b x
    norm_num at h
    exact h
  have hhold_z : ∀ b ∈ B, ∀ x y : EuclideanSpace ℝ (Fin 1),
      |binaryBumpCombo 2 (1 / 2) (1 / 4) z b x -
          binaryBumpCombo 2 (1 / 2) (1 / 4) z b y| ≤
        dist x y ^ (1 / 2 : ℝ) := fun b _ x y ↦ by
    have h := binaryBumpCombo_holder_diff_le (z := z) (L := 2) (β := 1 / 2) (h := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsep_z b x y
    simpa using h
  have hpair : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      (1 : ℝ) * (1 / 4 : ℝ) ^ 2 * ∫ u, (unitBallBump 1 u) ^ 2 ∂volume ≤
        ∫ x, (binaryBumpCombo 2 (1 / 2) (1 / 4) z b x -
          binaryBumpCombo 2 (1 / 2) (1 / 4) z b' x) ^ 2 ∂volume ∧
      0 < ∫ x, (binaryBumpCombo 2 (1 / 2) (1 / 4) z b x -
        binaryBumpCombo 2 (1 / 2) (1 / 4) z b' x) ^ 2 ∂volume := by
    intro b hb b' hb' hne
    rw [integral_binaryBumpCombo_sub_sq (by norm_num) hsep_z b b']
    have hhd : (1 : ℝ) ≤ (hammingDist b b' : ℝ) := by
      have h1 : (8 : ℝ) / 8 ≤ (hammingDist b b' : ℝ) := hsep_ham b hb b' hb' hne
      linarith
    have hcoeff :
        (2 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (2 * (1 / 2 : ℝ) + ((1 : ℕ) : ℝ)) =
          (1 : ℝ) * (1 / 4 : ℝ) ^ 2 := by
      rw [show 2 * (1 / 2 : ℝ) + ((1 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hbump := integral_unitBallBump_sq_pos 1
    have hbase_pos : 0 < (1 : ℝ) * (1 / 4 : ℝ) ^ 2 * ∫ u, (unitBallBump 1 u) ^ 2 ∂volume :=
      mul_pos (by positivity) hbump
    have hle :
        (1 : ℝ) * (1 / 4 : ℝ) ^ 2 * ∫ u, (unitBallBump 1 u) ^ 2 ∂volume ≤
          (hammingDist b b' : ℝ) *
            ((1 : ℝ) * (1 / 4 : ℝ) ^ 2 * ∫ u, (unitBallBump 1 u) ^ 2 ∂volume) :=
      le_mul_of_one_le_left hbase_pos.le hhd
    rw [hcoeff]
    exact ⟨hle, hbase_pos.trans_le hle⟩
  exact ⟨B, hcard, hsub_z, hsep_z, habs_z, hhold_z, hpair⟩

end BumpKernel

end ProbabilityTheory
