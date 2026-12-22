module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import TauCeti.Topology.Instances.Real.DyadicGrid

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Order.Lattice
import TauCeti.Topology.MetricSpace.Holder

/-!
# Dyadic Grids, Deterministic Chaining, Borel–Cantelli, and Quantitative 2D Dyadic Tails

This module defines the dyadic grid skeleton (`dyadicGridPt`, `dyadicGridLevelSet`,
`dyadicGridSet`) on compact real intervals `Set.Icc a b`, establishes its countability and density,
proves deterministic dyadic chaining bounds upgrading adjacent dyadic increment control to
`MemHolderOn` on `dyadicGridSet a b`, derives Borel–Cantelli dyadic tail summability and
almost-sure eventual dyadic increment bounds for `IsAEKolmogorovProcess`, and develops the unified
2D unit-square dyadic grid, floor-projection chaining, dyadic-limit modification (`dyadModUnit`),
quantitative `L^p` dyadic tail bounds, and the anisotropic 2D dyadic chaining tail inequality
(`exists_dyadic_chaining_tail_rect`).

## Main declarations

* `dyadicGridPt`, `dyadicGridPt_def`, `dyadicGridPt_zero_right`, `dyadicGridPt_two_pow`,
  `dyadicGridPt_succ_two_mul`, `dyadicGridPt_add_mul_pow`, `dyadicGridPt_sub_dyadicGridPt`,
  `dyadicGridPt_mem_Icc`: level-`n` dyadic grid coordinates on `[a, b]` and their algebraic API.
* `dyadicGridLevelSet`, `dyadicGridLevelSet_def`, `mem_dyadicGridLevelSet_iff`,
  `dyadicGridLevelSet_mono`, `dyadicGridSet`, `dyadicGridSet_def`, `mem_dyadicGridSet_iff`,
  `countable_dyadicGridSet`, `dense_dyadicGridSet`: nested dyadic levels and countable dense
  dyadic skeleton inside `Set.Icc a b`.
* `dist_le_of_dyadicPoint_bound_short`, `memHolderOn_dyadicGridSet_of_adjacent_bound`:
  deterministic short-range and global Hölder chaining along `TauCeti.dyadicPoint`.
* `ProbabilityTheory.IsAEKolmogorovProcess.tsum_measure_dyadicPoint_ge_lt_top`,
  `ProbabilityTheory.IsAEKolmogorovProcess.ae_eventually_dyadicPoint_lt`: probabilistic dyadic
  tail summability and Borel–Cantelli almost-sure eventual dyadic increment control.
* `ProbabilityTheory.unitDyadic`, `ProbabilityTheory.dyadicHorizMax`,
  `ProbabilityTheory.dyadicVertMax`, `ProbabilityTheory.dyadicEdgeMax`,
  `ProbabilityTheory.unitFloorIdx`, `ProbabilityTheory.unitFloorSq`,
  `ProbabilityTheory.dyadicTailUnit`, `ProbabilityTheory.dyadModUnit`,
  `ProbabilityTheory.kolmogorovUnitSquareConst`: canonical `[0, 1]^2` dyadic grid, floor
  projection, edge maxima, dyadic-limit modification, and chaining constant.
* `ProbabilityTheory.lintegral_dyadicEdgeMax_rpow_le`,
  `ProbabilityTheory.lintegral_tsum_rpow_le_of_geom_bound`,
  `ProbabilityTheory.lintegral_dyadicTailUnit_rpow_le`,
  `ProbabilityTheory.measure_four_mul_dyadicTailUnit_ge_le`,
  `ProbabilityTheory.exists_dyadic_chaining_tail_rect`: quantitative `L^p` bounds on dyadic
  maxima/tails and anisotropic 2D dyadic chaining tail inequality on `[0, τ] × [a, b]`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Dyadic grid increments and deterministic chaining -/

section DyadicChaining

/-- The `k`-th level-`n` dyadic grid coordinate `a + k * 2⁻¹ ^ n * (b - a)` on `ℝ`. -/
@[expose] noncomputable def dyadicGridPt (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * (2⁻¹ : ℝ) ^ n * (b - a)

/-- Unfolded formula for `dyadicGridPt`. -/
theorem dyadicGridPt_def (a b : ℝ) (n k : ℕ) :
    dyadicGridPt a b n k = a + (k : ℝ) * (2⁻¹ : ℝ) ^ n * (b - a) := rfl

/-- At index `k = 0`, `dyadicGridPt a b n 0` equals the left endpoint `a`. -/
@[simp] theorem dyadicGridPt_zero_right (a b : ℝ) (n : ℕ) : dyadicGridPt a b n 0 = a := by
  simp [dyadicGridPt_def]

/-- At index `k = 2 ^ n`, `dyadicGridPt a b n (2 ^ n)` equals the right endpoint `b`. -/
@[simp] theorem dyadicGridPt_two_pow (a b : ℝ) (n : ℕ) : dyadicGridPt a b n (2 ^ n) = b := by
  rw [dyadicGridPt_def, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, add_sub_cancel]

/-- Doubling the index and incrementing the dyadic level preserves `dyadicGridPt`. -/
theorem dyadicGridPt_succ_two_mul (a b : ℝ) (n k : ℕ) :
    dyadicGridPt a b (n + 1) (2 * k) = dyadicGridPt a b n k := by
  simp only [dyadicGridPt_def, pow_succ', Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Scaling the index by `2 ^ d` at level `m + d` preserves `dyadicGridPt`. -/
theorem dyadicGridPt_add_mul_pow (a b : ℝ) (m d k : ℕ) :
    dyadicGridPt a b (m + d) (k * 2 ^ d) = dyadicGridPt a b m k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, show k * 2 ^ (d + 1) = 2 * (k * 2 ^ d) by ring, dyadicGridPt_succ_two_mul, ih]

/-- Difference between two level-`n` dyadic coordinates. -/
theorem dyadicGridPt_sub_dyadicGridPt (a b : ℝ) (n j k : ℕ) :
    dyadicGridPt a b n j - dyadicGridPt a b n k =
      ((j : ℝ) - (k : ℝ)) * (2⁻¹ : ℝ) ^ n * (b - a) := by simp only [dyadicGridPt_def]; ring

private lemma dyadicGridPt_eq_dyadicNode (a b : ℝ) (n k : ℕ) :
    dyadicGridPt a b n k = TauCeti.dyadicNode a b n k := by
  rw [dyadicGridPt_def, TauCeti.dyadicNode_def, inv_pow]; ring

/-- Every level-`n` dyadic coordinate with `k ≤ 2 ^ n` lies in `Set.Icc a b` when `a ≤ b`. -/
theorem dyadicGridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicGridPt a b n k ∈ Icc a b :=
  dyadicGridPt_eq_dyadicNode a b n k ▸ TauCeti.dyadicNode_mem_Icc hab hk

private noncomputable def dyadicIccPt {a b : ℝ} (hab : a ≤ b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    Icc a b :=
  ⟨dyadicGridPt a b n k, dyadicGridPt_mem_Icc hab n hk⟩

private lemma coe_dyadicIccPt {a b : ℝ} (hab : a ≤ b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (dyadicIccPt hab n k hk : ℝ) = dyadicGridPt a b n k := rfl

private lemma dyadicIccPt_eq_dyadicPoint {a b : ℝ} (hab : a ≤ b) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicIccPt hab n k hk = TauCeti.dyadicPoint hab n ⟨k, Nat.lt_succ_of_le hk⟩ :=
  Subtype.ext (by rw [coe_dyadicIccPt, TauCeti.coe_dyadicPoint, dyadicGridPt_eq_dyadicNode])

/-- The level-`n` dyadic grid subset `D_n([a, b])` inside `Set.Icc a b`. -/
@[expose] def dyadicGridLevelSet (a b : ℝ) (n : ℕ) : Set (Icc a b) :=
  {t : Icc a b | ∃ k ≤ 2 ^ n, (t : ℝ) = dyadicGridPt a b n k}

/-- Unfolded definition of `dyadicGridLevelSet`. -/
theorem dyadicGridLevelSet_def (a b : ℝ) (n : ℕ) :
    dyadicGridLevelSet a b n = {t : Icc a b | ∃ k ≤ 2 ^ n, (t : ℝ) = dyadicGridPt a b n k} := rfl

/-- Membership characterization of `dyadicGridLevelSet`. -/
@[simp, grind =] theorem mem_dyadicGridLevelSet_iff {a b : ℝ} {n : ℕ} {t : Icc a b} :
    t ∈ dyadicGridLevelSet a b n ↔ ∃ k ≤ 2 ^ n, (t : ℝ) = dyadicGridPt a b n k := Iff.rfl

/-- The full dyadic skeleton `D([a, b]) = ⋃ n, D_n([a, b])` inside `Set.Icc a b`. -/
@[expose] def dyadicGridSet (a b : ℝ) : Set (Icc a b) := ⋃ n : ℕ, dyadicGridLevelSet a b n

/-- Unfolded definition of `dyadicGridSet`. -/
theorem dyadicGridSet_def (a b : ℝ) : dyadicGridSet a b = ⋃ n : ℕ, dyadicGridLevelSet a b n := rfl

/-- Membership characterization of `dyadicGridSet`. -/
@[simp, grind =] theorem mem_dyadicGridSet_iff {a b : ℝ} {t : Icc a b} :
    t ∈ dyadicGridSet a b ↔ ∃ n : ℕ, ∃ k ≤ 2 ^ n, (t : ℝ) = dyadicGridPt a b n k := by
  simp [dyadicGridSet_def]

/-- Nesting of dyadic grid levels: `D_m([a, b]) ⊆ D_n([a, b])` whenever `m ≤ n`. -/
theorem dyadicGridLevelSet_mono {a b : ℝ} {m n : ℕ} (hmn : m ≤ n) :
    dyadicGridLevelSet a b m ⊆ dyadicGridLevelSet a b n := by
  rintro t ⟨k, hk, ht⟩; refine ⟨k * 2 ^ (n - m), ?_, ?_⟩
  · calc k * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ hk
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  · rw [ht, ← dyadicGridPt_add_mul_pow a b m (n - m) k, Nat.add_sub_cancel' hmn]

private lemma dyadicGridSet_eq_iUnion_range {a b : ℝ} (hab : a ≤ b) :
    dyadicGridSet a b = ⋃ n, range (TauCeti.dyadicPoint hab n) := by
  have hpt (n : ℕ) (k : Fin (2 ^ n + 1)) :
      (TauCeti.dyadicPoint hab n k : ℝ) = dyadicGridPt a b n k.val :=
    (TauCeti.coe_dyadicPoint hab n k).trans (dyadicGridPt_eq_dyadicNode a b n k.val).symm
  ext t; simp only [mem_dyadicGridSet_iff, mem_iUnion, mem_range]
  exact ⟨fun ⟨n, k, hk, ht⟩ ↦ ⟨n, ⟨k, Nat.lt_succ_of_le hk⟩,
    Subtype.ext ((hpt n ⟨k, Nat.lt_succ_of_le hk⟩).trans ht.symm)⟩,
    fun ⟨n, k, ht⟩ ↦ ⟨n, k.val, Nat.le_of_lt_succ k.isLt, ht ▸ hpt n k⟩⟩

/-- The dyadic skeleton `dyadicGridSet a b` is countable. -/
theorem countable_dyadicGridSet {a b : ℝ} (hab : a ≤ b) : (dyadicGridSet a b).Countable := by
  rw [dyadicGridSet_eq_iUnion_range hab]; exact countable_iUnion fun _ ↦ countable_range _

/-- The dyadic skeleton `dyadicGridSet a b` is dense in `Set.Icc a b` for `a ≤ b`. -/
theorem dense_dyadicGridSet {a b : ℝ} (hab : a ≤ b) : Dense (dyadicGridSet a b) := by
  rw [dyadicGridSet_eq_iUnion_range hab]; exact TauCeti.dense_iUnion_range_dyadicPoint hab

private lemma exists_nat_two_inv_pow_bounds {δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ) (hhi : δ ≤ (2⁻¹ : ℝ) ^ n₀) :
    ∃ m : ℕ, n₀ ≤ m ∧ (2⁻¹ : ℝ) ^ (m + 1) < δ ∧ δ ≤ (2⁻¹ : ℝ) ^ m := by
  classical
  have hlt : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
  let N := Nat.find hlt; have hN_lt : (2⁻¹ : ℝ) ^ N < δ := Nat.find_spec hlt
  have hN_pos : 0 < N := by
    by_contra h0; rw [show N = 0 by omega, pow_zero] at hN_lt
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := n₀)]
  refine ⟨N - 1, ?_, Nat.sub_add_cancel hN_pos ▸ hN_lt,
    le_of_not_gt (Nat.find_min hlt (Nat.sub_lt hN_pos zero_lt_one))⟩
  by_contra hlt_n0
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : N ≤ n₀)]

private lemma sum_Ioc_dyadic_rpow_le {C₀ : ℝ} {γ : ℝ≥0} (hC₀ : 0 ≤ C₀) (hγ : 0 < γ) (m d : ℕ) :
    C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
      ∑ i ∈ Finset.Ioc m (m + d), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) ≤
      C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
  set q : ℝ := (2 : ℝ) ^ (-(γ : ℝ)); have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by exact hγ))
  have hterm (k : ℕ) :
      (2⁻¹ : ℝ) ^ (((m + k : ℕ) : ℝ) * (γ : ℝ)) = (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) * q ^ k := by
    have hq_eq : q ^ k = (2⁻¹ : ℝ) ^ ((k : ℝ) * (γ : ℝ)) := by
      rw [← Real.rpow_natCast q k, ← Real.rpow_mul zero_le_two,
        show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; congr 1; ring
    rw [hq_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]; congr 1; push_cast; ring
  have hsum_eq : C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) +
      ∑ i ∈ Finset.Ioc m (m + d), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) =
      C₀ * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) * ∑ k ∈ Finset.range (d + 1), q ^ k := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ioc_succ_top (by omega), ← add_assoc,
        ih, show (m + d) + 1 = m + (d + 1) by omega, hterm (d + 1),
        Finset.sum_range_succ (f := fun k ↦ q ^ k) (d + 1)]; ring
  rw [hsum_eq]
  have hgeom := sum_le_hasSum (Finset.range (d + 1)) (fun _ _ ↦ pow_nonneg hq0 _)
    (hasSum_geometric_of_lt_one hq0 hq1)
  exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

private lemma dist_dyadicIccPt_chaining {E : Type*} [PseudoMetricSpace E]
    {a b C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hab : a ≤ b) (hC₀ : 0 ≤ C₀) {f : Icc a b → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
      dist (f (dyadicIccPt hab n (k + 1) (Nat.succ_le_of_lt hk)))
        (f (dyadicIccPt hab n k (Nat.le_of_lt hk))) ≤ C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ))) :
    ∀ (d m : ℕ), n₀ ≤ m → ∀ (j k : ℕ) (hj : j ≤ 2 ^ (m + d)) (hk : k ≤ 2 ^ m),
      j < (k + 1) * 2 ^ d → k * 2 ^ d < j + 2 ^ d →
      dist (f (dyadicIccPt hab (m + d) j hj)) (f (dyadicIccPt hab m k hk)) ≤
        ∑ i ∈ Finset.Ioc m (m + d), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) := by
  intro d; induction d with
  | zero =>
    intro m _ j k hj hk hhi hlo
    rw [show dyadicIccPt hab (m + 0) j hj = dyadicIccPt hab m k hk from
      Subtype.ext (by simp [show j = k by omega]), dist_self]; simp
  | succ d ih =>
    intro m hm j k hj hk hhi hlo
    have hhi' : j < (k * 2 ^ d + 2 ^ d) * 2 := by
      rw [add_one_mul, pow_succ, ← mul_assoc] at hhi; linarith
    have hlo' : (k * 2 ^ d) * 2 < j + (2 ^ d) * 2 := by simpa [pow_succ, mul_assoc] using hlo
    have hm_pow : 2 ^ (m + (d + 1)) = 2 ^ (m + d) * 2 := by rw [← add_assoc, pow_succ]
    have hk_pow : k * 2 ^ d ≤ 2 ^ (m + d) := pow_add 2 m d ▸ Nat.mul_le_mul_right (2 ^ d) hk
    set q := if (k * 2 ^ d) * 2 ≤ j then j / 2 else (j + 1) / 2
    have hq_le : q ≤ 2 ^ (m + d) := by dsimp only [q]; split_ifs <;> omega
    have hq_hi : q < (k + 1) * 2 ^ d := by rw [add_one_mul]; dsimp only [q]; split_ifs <;> omega
    have hq_lo : k * 2 ^ d < q + 2 ^ d := by dsimp only [q]; split_ifs <;> omega
    have ih_q := ih m hm q k hq_le hk hq_hi hq_lo
    have hstep_2q : dist (f (dyadicIccPt hab (m + (d + 1)) j hj))
        (f (dyadicIccPt hab (m + d) q hq_le)) ≤
        C₀ * (2⁻¹ : ℝ) ^ (((m + d + 1 : ℕ) : ℝ) * (γ : ℝ)) := by
      have heq_base : dyadicGridPt a b (m + d) q = dyadicGridPt a b (m + d + 1) (2 * q) := by
        rw [← dyadicGridPt_succ_two_mul]
      rcases (show j = 2 * q ∨ j = 2 * q + 1 ∨ j + 1 = 2 * q by
        dsimp only [q]; split_ifs <;> omega) with hj_eq | hj_odd | hj_prev
      · rw [show dyadicIccPt hab (m + (d + 1)) j hj = dyadicIccPt hab (m + d) q hq_le from
          Subtype.ext (by rw [coe_dyadicIccPt, coe_dyadicIccPt, hj_eq, ← add_assoc, heq_base]),
          dist_self]; positivity
      · have hlt : 2 * q < 2 ^ (m + d + 1) := by rw [add_assoc]; omega
        have he1 : dyadicIccPt hab (m + (d + 1)) j hj =
            dyadicIccPt hab (m + d + 1) (2 * q + 1) (Nat.succ_le_of_lt hlt) :=
          Subtype.ext (by rw [coe_dyadicIccPt, coe_dyadicIccPt, hj_odd, add_assoc])
        have he2 : dyadicIccPt hab (m + d) q hq_le =
            dyadicIccPt hab (m + d + 1) (2 * q) (Nat.le_of_lt hlt) := Subtype.ext heq_base
        rw [he1, he2]; exact hadj (m + d + 1) (by omega) (2 * q) hlt
      · have hlt : j < 2 ^ (m + d + 1) := by rw [add_assoc]; omega
        have he1 : dyadicIccPt hab (m + d) q hq_le =
            dyadicIccPt hab (m + d + 1) (j + 1) (Nat.succ_le_of_lt hlt) :=
          Subtype.ext (by rw [coe_dyadicIccPt, coe_dyadicIccPt, heq_base, hj_prev])
        have he2 : dyadicIccPt hab (m + (d + 1)) j hj =
            dyadicIccPt hab (m + d + 1) j (Nat.le_of_lt hlt) :=
          Subtype.ext (by rw [coe_dyadicIccPt, coe_dyadicIccPt, add_assoc])
        rw [dist_comm, he1, he2]; exact hadj (m + d + 1) (by omega) j hlt
    have hsum_step : ∑ i ∈ Finset.Ioc m (m + (d + 1)), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) =
        ∑ i ∈ Finset.Ioc m (m + d), C₀ * (2⁻¹ : ℝ) ^ ((i : ℝ) * (γ : ℝ)) +
          C₀ * (2⁻¹ : ℝ) ^ (((m + d + 1 : ℕ) : ℝ) * (γ : ℝ)) := by
      rw [← add_assoc m d 1, Finset.sum_Ioc_succ_top (by omega)]
    rw [hsum_step]
    linarith [dist_triangle (f (dyadicIccPt hab (m + (d + 1)) j hj))
      (f (dyadicIccPt hab (m + d) q hq_le)) (f (dyadicIccPt hab m k hk))]

/-- **Deterministic dyadic chaining (short-range explicit bound)**: if `f : Set.Icc a b → E`
(`a < b`) satisfies the adjacent dyadic increment bound `≤ C₀ * 2⁻¹ ^ (n * γ)` along
`TauCeti.dyadicPoint` for all `n ≥ n₀`, then for all `s, t ∈ dyadicGridSet a b` with
`dist s t ≤ 2⁻¹ ^ n₀ * (b - a)`,
`dist (f s) (f t) ≤ 2 * 2 ^ γ / (1 - 2 ^ (-γ)) * C₀ * (b - a) ^ (-γ) * dist s t ^ γ`. -/
theorem dist_le_of_dyadicPoint_bound_short {E : Type*} [PseudoMetricSpace E]
    {a b C₀ : ℝ} {γ : ℝ≥0} {n₀ : ℕ} (hab : a < b) (hC₀ : 0 ≤ C₀) (hγ : 0 < γ) {f : Icc a b → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
      dist (f (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩))
        (f (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)))
    {s t : Icc a b} (hs : s ∈ dyadicGridSet a b) (ht : t ∈ dyadicGridSet a b)
    (hst : dist s t ≤ (2⁻¹ : ℝ) ^ n₀ * (b - a)) :
    dist (f s) (f t) ≤
      2 * (2 : ℝ) ^ (γ : ℝ) / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * C₀ * (b - a) ^ (-(γ : ℝ)) *
        dist s t ^ (γ : ℝ) := by
  have hadj : ∀ n, n₀ ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
      dist (f (dyadicIccPt hab.le n (k + 1) (Nat.succ_le_of_lt hk)))
        (f (dyadicIccPt hab.le n k (Nat.le_of_lt hk))) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)) := fun n hn k hk ↦ by
    simpa only [dyadicIccPt_eq_dyadicPoint] using hadj n hn k hk
  have hγ_pos : (0 : ℝ) < γ := hγ; have hL : 0 < b - a := sub_pos.mpr hab
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(γ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ_pos))
  rcases eq_or_ne s t with rfl | hne
  · simp only [dist_self, Real.zero_rpow hγ_pos.ne', mul_zero, le_refl]
  wlog hlt : (s : ℝ) < (t : ℝ) generalizing s t
  · rw [dist_comm (f s) (f t), dist_comm s t]
    exact this ht hs (by rwa [dist_comm]) hne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (Subtype.ext h.symm))
  have hdist_eq : dist s t = (t : ℝ) - (s : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  set δ := ((t : ℝ) - (s : ℝ)) / (b - a)
  obtain ⟨m, hm_ge, hm_lo, hm_hi⟩ := exists_nat_two_inv_pow_bounds
    (div_pos (sub_pos.mpr hlt) hL) ((div_le_iff₀ hL).mpr (hdist_eq ▸ hst))
  obtain ⟨ns, ks_raw, hks_raw, hxs_raw⟩ := mem_dyadicGridSet_iff.mp hs
  obtain ⟨nt, kt_raw, hkt_raw, hxt_raw⟩ := mem_dyadicGridSet_iff.mp ht
  let d := max ns nt; let r := m + 1 + d
  obtain ⟨js, hjs, hxs⟩ := mem_dyadicGridLevelSet_iff.mp
    (dyadicGridLevelSet_mono (a := a) (b := b) (by omega : ns ≤ r) ⟨ks_raw, hks_raw, hxs_raw⟩)
  obtain ⟨jt, hjt, hxt⟩ := mem_dyadicGridLevelSet_iff.mp
    (dyadicGridLevelSet_mono (a := a) (b := b) (by omega : nt ≤ r) ⟨kt_raw, hkt_raw, hxt_raw⟩)
  have hs_pt : s = dyadicIccPt hab.le r js hjs := Subtype.ext hxs
  have ht_pt : t = dyadicIccPt hab.le r jt hjt := Subtype.ext hxt
  have hdiff_δ : δ = ((jt : ℝ) - (js : ℝ)) * (2⁻¹ : ℝ) ^ r := by
    dsimp only [δ]; rw [hxt, hxs, dyadicGridPt_sub_dyadicGridPt, mul_div_cancel_right₀ _ hL.ne']
  have hlo_δ : (2⁻¹ : ℝ) ^ (m + 1) < δ := hm_lo
  have hhi_δ : δ ≤ (2⁻¹ : ℝ) ^ m := hm_hi
  have hnat_gt : js + 2 ^ d < jt := by
    have h1 : (2⁻¹ : ℝ) ^ (m + 1) * 1 <
        (2⁻¹ : ℝ) ^ (m + 1) * (((jt : ℝ) - (js : ℝ)) * ((2 : ℝ) ^ d)⁻¹) := by
      rw [hdiff_δ, show (2⁻¹ : ℝ) ^ r = (2⁻¹ : ℝ) ^ (m + 1) * ((2 : ℝ) ^ d)⁻¹ by
        rw [pow_add (2⁻¹ : ℝ) (m + 1) d, inv_pow, inv_pow]] at hlo_δ
      linarith
    have h2 := (lt_mul_inv_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp
      (lt_of_mul_lt_mul_left h1 (by positivity))
    exact_mod_cast (by linarith : (js : ℝ) + (2 : ℝ) ^ d < (jt : ℝ))
  have hnat_le : jt ≤ js + 2 * 2 ^ d := by
    have hr : (2⁻¹ : ℝ) ^ r = (2⁻¹ : ℝ) ^ m * (2 * (2 : ℝ) ^ d)⁻¹ := by
      change (2⁻¹ : ℝ) ^ (m + 1 + d) = _
      rw [pow_add, pow_succ, inv_pow, inv_pow, mul_inv]; ring
    have h1 : (2⁻¹ : ℝ) ^ m * (((jt : ℝ) - (js : ℝ)) * (2 * (2 : ℝ) ^ d)⁻¹) ≤
        (2⁻¹ : ℝ) ^ m * 1 := by rw [hdiff_δ, hr] at hhi_δ; linarith
    have h2 := (mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ d)).mp
      (le_of_mul_le_mul_left h1 (by positivity))
    exact_mod_cast (by linarith : (jt : ℝ) ≤ (js : ℝ) + 2 * (2 : ℝ) ^ d)
  let ks := js / 2 ^ d; let kt := jt / 2 ^ d; have hd_pos : 0 < 2 ^ d := by positivity
  have hjs_lo : ks * 2 ^ d ≤ js := Nat.div_mul_le_self js (2 ^ d)
  have hjs_hi : js < (ks + 1) * 2 ^ d := by rw [add_one_mul]; exact Nat.lt_div_mul_add hd_pos
  have hjt_lo : kt * 2 ^ d ≤ jt := Nat.div_mul_le_self jt (2 ^ d)
  have hjt_hi : jt < (kt + 1) * 2 ^ d := by rw [add_one_mul]; exact Nat.lt_div_mul_add hd_pos
  have hks_lt_kt : ks + 1 ≤ kt := by
    by_contra hcon; have := Nat.mul_le_mul_right (2 ^ d) (by omega : kt ≤ ks)
    rw [add_one_mul] at hjt_hi; omega
  have hkt_le_ks2 : kt ≤ (ks + 1) + 1 := by
    by_contra hcon; have := Nat.mul_le_mul_right (2 ^ d) (by omega : ks + 3 ≤ kt)
    have : (ks + 1) * 2 ^ d + 2 * 2 ^ d = (ks + 3) * 2 ^ d := by ring
    omega
  have hkt_le_pow : kt ≤ 2 ^ (m + 1) :=
    Nat.le_of_mul_le_mul_right (pow_add 2 (m + 1) d ▸ hjt_lo.trans hjt) hd_pos
  have hks1_le_pow : ks + 1 ≤ 2 ^ (m + 1) := hks_lt_kt.trans hkt_le_pow
  have hsum_bound := sum_Ioc_dyadic_rpow_le hC₀ hγ (m + 1) d
  have hleft : dist (f s) (f (dyadicIccPt hab.le (m + 1) (ks + 1) hks1_le_pow)) ≤
      C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γ : ℝ)) := by
    refine le_trans ?_ hsum_bound; rw [hs_pt]
    by_cases hjs_lo_eq : js = ks * 2 ^ d
    · rw [show dyadicIccPt hab.le r js hjs =
          dyadicIccPt hab.le (m + 1) ks (Nat.le_of_succ_le hks1_le_pow) from
        Subtype.ext (by rw [coe_dyadicIccPt, coe_dyadicIccPt, hjs_lo_eq, dyadicGridPt_add_mul_pow]),
        dist_comm]
      exact (hadj (m + 1) (by omega) ks (Nat.lt_of_succ_le hks1_le_pow)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
    · exact (dist_dyadicIccPt_chaining hab.le hC₀ hadj d (m + 1) (by omega) js (ks + 1)
        hjs hks1_le_pow (by rw [add_one_mul]; omega)
        (by rw [add_one_mul]; have := lt_of_le_of_ne hjs_lo (Ne.symm hjs_lo_eq); omega)).trans
        (le_add_of_nonneg_left (by positivity))
  have hright := (add_le_add_right (ht_pt ▸ dist_dyadicIccPt_chaining hab.le hC₀ hadj d (m + 1)
    (by omega) jt kt hjt hkt_le_pow hjt_hi (by omega)) _).trans hsum_bound
  have hmid : dist (f (dyadicIccPt hab.le (m + 1) (ks + 1) hks1_le_pow))
      (f (dyadicIccPt hab.le (m + 1) kt hkt_le_pow)) ≤
      C₀ * (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γ : ℝ)) := by
    rcases hks_lt_kt.eq_or_lt with heq_k | hlt_k
    · rw [show dyadicIccPt hab.le (m + 1) (ks + 1) hks1_le_pow =
          dyadicIccPt hab.le (m + 1) kt hkt_le_pow from
        Subtype.ext (by simp [heq_k]), dist_self]; positivity
    · have hkt_eq : kt = ks + 1 + 1 := by omega
      rw [show dyadicIccPt hab.le (m + 1) kt hkt_le_pow =
          dyadicIccPt hab.le (m + 1) (ks + 1 + 1) (hkt_eq ▸ hkt_le_pow) from
        Subtype.ext (by simp [hkt_eq]), dist_comm]
      exact hadj (m + 1) (by omega) (ks + 1) (by omega)
  have htot : dist (f s) (f t) ≤
      2 * (C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γ : ℝ))) := by
    have htri1 := dist_triangle (f s) (f (dyadicIccPt hab.le (m + 1) (ks + 1) hks1_le_pow)) (f t)
    have htri2 := dist_triangle (f (dyadicIccPt hab.le (m + 1) (ks + 1) hks1_le_pow))
      (f (dyadicIccPt hab.le (m + 1) kt hkt_le_pow)) (f t)
    rw [dist_comm (f (dyadicIccPt hab.le (m + 1) kt hkt_le_pow)) (f t)] at htri2; linarith
  have hm_pow_le : (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γ : ℝ)) ≤
      (2 : ℝ) ^ (γ : ℝ) * (b - a) ^ (-(γ : ℝ)) * dist s t ^ (γ : ℝ) := by
    have hle_δ : (2⁻¹ : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (γ : ℝ)) ≤ δ ^ (γ : ℝ) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hm_lo.le hγ_pos.le
    have hδ_eq : δ ^ (γ : ℝ) = (b - a) ^ (-(γ : ℝ)) * dist s t ^ (γ : ℝ) := by
      rw [show δ = (b - a)⁻¹ * dist s t by rw [hdist_eq]; ring,
        Real.mul_rpow (by positivity) dist_nonneg, Real.inv_rpow hL.le, Real.rpow_neg hL.le]
    exact (hle_δ.trans_eq (hδ_eq.trans (one_mul _).symm)).trans
      ((mul_le_mul_of_nonneg_right (Real.one_le_rpow one_le_two hγ_pos.le)
        (by positivity)).trans_eq (by ring))
  exact htot.trans <| (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm_pow_le (by positivity)) zero_le_two).trans_eq (by ring)

/-- **Deterministic dyadic chaining (global Hölder bound on `dyadicGridSet a b`)**: if
`f : Set.Icc a b → E` (`a < b`) satisfies the adjacent `TauCeti.dyadicPoint` increment bound for
all `n ≥ n₀`, then `f` is `γ`-Hölder continuous across `dyadicGridSet a b`. -/
theorem memHolderOn_dyadicGridSet_of_adjacent_bound {E : Type*} [PseudoMetricSpace E]
    {a b C₀ : ℝ} {γ : ℝ≥0} (n₀ : ℕ) (hab : a < b) (hC₀ : 0 ≤ C₀) (hγ : 0 < γ) {f : Icc a b → E}
    (hadj : ∀ n, n₀ ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
      dist (f (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩))
        (f (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ))) :
    MemHolderOn γ f (dyadicGridSet a b) := by
  have hγ_pos : (0 : ℝ) < γ := hγ; have hL : 0 < b - a := sub_pos.mpr hab
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(γ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ_pos))
  have hadj' : ∀ n, n₀ ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
      dist (f (dyadicIccPt hab.le n (k + 1) (Nat.succ_le_of_lt hk)))
        (f (dyadicIccPt hab.le n k (Nat.le_of_lt hk))) ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ : ℝ)) := fun n hn k hk ↦ by
    simpa only [dyadicIccPt_eq_dyadicPoint] using hadj n hn k hk
  set Kshort : ℝ :=
    2 * (2 : ℝ) ^ (γ : ℝ) / (1 - (2 : ℝ) ^ (-(γ : ℝ))) * C₀ * (b - a) ^ (-(γ : ℝ))
  let a₀ : Icc a b := dyadicIccPt hab.le n₀ 0 (Nat.zero_le _)
  let g₀ : ℕ → ℝ := fun k ↦
    dist (f (dyadicIccPt hab.le n₀ (min k (2 ^ n₀)) (min_le_right ..))) (f a₀)
  set M_coarse : ℝ := ∑ k ∈ Finset.range (2 ^ n₀ + 1), g₀ k
  have hdist_a₀ (s : Icc a b) (hs : s ∈ dyadicGridSet a b) :
      dist (f s) (f a₀) ≤ M_coarse + C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) := by
    obtain ⟨ns, ks, hks, hxs⟩ := mem_dyadicGridSet_iff.mp hs
    let d := max ns n₀ - n₀
    obtain ⟨j, hj, hxj⟩ := mem_dyadicGridLevelSet_iff.mp
      (dyadicGridLevelSet_mono (a := a) (b := b) (by omega : ns ≤ n₀ + d) ⟨ks, hks, hxs⟩)
    let k₀ := j / 2 ^ d; have hd_pos : 0 < 2 ^ d := by positivity
    have hk₀_le : k₀ ≤ 2 ^ n₀ :=
      Nat.le_of_mul_le_mul_right (pow_add 2 n₀ d ▸ (Nat.div_mul_le_self j (2 ^ d)).trans hj) hd_pos
    have hs_eq : s = dyadicIccPt hab.le (n₀ + d) j hj := Subtype.ext hxj
    have hlo_k₀ : k₀ * 2 ^ d ≤ j := Nat.div_mul_le_self j (2 ^ d)
    have hfine : dist (f s) (f (dyadicIccPt hab.le n₀ k₀ hk₀_le)) ≤
        C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))) :=
      ((hs_eq ▸ dist_dyadicIccPt_chaining hab.le hC₀ hadj' d n₀ le_rfl j k₀ hj hk₀_le
        (add_one_mul k₀ (2 ^ d) ▸ Nat.lt_div_mul_add hd_pos) (by omega)).trans
        (le_add_of_nonneg_left (by positivity))).trans
        ((sum_Ioc_dyadic_rpow_le hC₀ hγ n₀ d).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
            (by positivity)).trans_eq (mul_one _)))
    have hcoarse_k₀ : dist (f (dyadicIccPt hab.le n₀ k₀ hk₀_le)) (f a₀) ≤ M_coarse := by
      rw [show dist (f (dyadicIccPt hab.le n₀ k₀ hk₀_le)) (f a₀) = g₀ k₀ by
        congr 2; exact Subtype.ext (by simp [min_eq_left hk₀_le])]
      exact Finset.single_le_sum (f := g₀) (fun _ _ ↦ dist_nonneg) (Finset.mem_range.mpr (by omega))
    linarith [dist_triangle (f s) (f (dyadicIccPt hab.le n₀ k₀ hk₀_le)) (f a₀)]
  set D : ℝ≥0 := (2 * (M_coarse + C₀ / (1 - (2 : ℝ) ^ (-(γ : ℝ))))).toNNReal
  set δ : ℝ≥0 := ((2⁻¹ : ℝ) ^ n₀ * (b - a)).toNNReal
  refine ⟨Kshort.toNNReal + D * δ ^ (-(γ : ℝ)),
    HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.mpr (by positivity))
      (fun s hs t ht hst ↦ ?_) fun s hs t ht ↦ ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity)]; rw [Real.coe_toNNReal _ (by positivity)] at hst
    exact dist_le_of_dyadicPoint_bound_short hab hC₀ hγ hadj hs ht hst.le
  · have hM : 0 ≤ M_coarse := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith [dist_triangle_right (f s) (f t) (f a₀), hdist_a₀ s hs, hdist_a₀ t ht]

end DyadicChaining

/-! ### Probabilistic dyadic tail summability and Borel–Cantelli bounds -/

namespace ProbabilityTheory

section DyadicProbabilistic

/-- **Probabilistic dyadic tail summability**: for `IsAEKolmogorovProcess X P p q M` on
`Set.Icc a b` (`a < b`) with `1 < q` and `γ < (q - 1) / p`, the probabilities of violating the
level-`n` dyadic increment threshold `2⁻¹ ^ (n * γ)` along `TauCeti.dyadicPoint` are summable over
`n : ℕ`. -/
theorem IsAEKolmogorovProcess.tsum_measure_dyadicPoint_ge_lt_top
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoMetricSpace E]
    {a b p q : ℝ} {M : ℝ≥0} {X : Icc a b → Ω → E}
    (hab : a < b) (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q)
    {γ : ℝ} (hγ : γ < (q - 1) / p) :
    (∑' n : ℕ, P {ω | ∃ (k : ℕ) (hk : k < 2 ^ n),
      (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) ω)
          (X (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩) ω)}) < ∞ := by
  have heq_set (n : ℕ) : {ω | ∃ (k : ℕ) (hk : k < 2 ^ n),
      (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) ω)
          (X (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩) ω)} =
      {ω | ∃ (k : ℕ) (hk : k < 2 ^ n),
        (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
          dist (X (dyadicIccPt hab.le n (k + 1) (Nat.succ_le_of_lt hk)) ω)
            (X (dyadicIccPt hab.le n k (Nat.le_of_lt hk)) ω)} := by
    ext ω; refine exists_congr fun k ↦ exists_congr fun hk ↦ ?_
    rw [dyadicIccPt_eq_dyadicPoint, dyadicIccPt_eq_dyadicPoint]
  simp_rw [heq_set]
  have hp : 0 < p := hX.p_pos; have hL : 0 < b - a := sub_pos.mpr hab
  have hexp_pos : 0 < q - 1 - p * γ := by linarith [(lt_div_iff₀ hp).mp hγ]
  set r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - 1 - p * γ))
  have hr_lt_one : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos)
  set A : ℝ≥0∞ := (M : ℝ≥0∞) * ENNReal.ofReal (b - a) ^ q
  have hA_ne_top : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hlevel (n : ℕ) :
      P {ω | ∃ (k : ℕ) (hk : k < 2 ^ n),
        (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
          dist (X (dyadicIccPt hab.le n (k + 1) (Nat.succ_le_of_lt hk)) ω)
            (X (dyadicIccPt hab.le n k (Nat.le_of_lt hk)) ω)} ≤ A * r ^ n := by
    let E_nk : Fin (2 ^ n) → Set Ω := fun k ↦
      {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (dyadicIccPt hab.le n (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ω)
          (X (dyadicIccPt hab.le n k.val (Nat.le_of_lt k.isLt)) ω)}
    have hterm (k : Fin (2 ^ n)) :
        P (E_nk k) ≤ A * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
      set s₁ := dyadicIccPt hab.le n (k.val + 1) (Nat.succ_le_of_lt k.isLt)
      set s₀ := dyadicIccPt hab.le n k.val (Nat.le_of_lt k.isLt)
      have hε_pos : 0 < (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by positivity
      set ε : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * γ))
      have hεp_ne_zero : ε ^ p ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top).ne'
      have hεp_ne_top : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
      have hset_edist : E_nk k ⊆ {ω | ε ^ p ≤ edist (X s₁ ω) (X s₀ ω) ^ p} := fun ω hω ↦
        ENNReal.rpow_le_rpow (edist_dist (X s₁ ω) (X s₀ ω) ▸ ENNReal.ofReal_le_ofReal hω) hp.le
      have hed_st : edist s₁ s₀ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ n * (b - a)) := by
        rw [edist_dist, Subtype.dist_eq, coe_dyadicIccPt, coe_dyadicIccPt, Real.dist_eq,
          dyadicGridPt_sub_dyadicGridPt]
        push_cast; rw [add_sub_cancel_left, one_mul, abs_of_pos (by positivity)]
      have hεp_eq : (ε ^ p)⁻¹ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) := by
        rw [ENNReal.ofReal_rpow_of_pos hε_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          show -((n : ℝ) * γ * p) = -(n : ℝ) * p * γ by ring]
      have h2nq : ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) ^ q =
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num)]
      have hmul_pow : ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) *
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) =
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
          show (n : ℝ) * q + -(n : ℝ) * p * γ = (n : ℝ) * (q - p * γ) by ring]
      refine ((measure_mono hset_edist).trans
        (meas_ge_le_lintegral_div (hX.aemeasurable_edist.pow_const p) hεp_ne_zero hεp_ne_top)).trans
        ((ENNReal.div_le_div_right (hX.kolmogorovCondition s₁ s₀) (ε ^ p)).trans_eq ?_)
      rw [hed_st, ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith), div_eq_mul_inv, hεp_eq, h2nq,
        show (M : ℝ≥0∞) * (ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) *
            ENNReal.ofReal (b - a) ^ q) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) =
          A * (ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) *
            ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ))) by
          simp only [A, mul_assoc, mul_left_comm (ENNReal.ofReal (b - a) ^ q)], hmul_pow]
    have hsub : {ω | ∃ (k : ℕ) (hk : k < 2 ^ n),
        (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
          dist (X (dyadicIccPt hab.le n (k + 1) (Nat.succ_le_of_lt hk)) ω)
            (X (dyadicIccPt hab.le n k (Nat.le_of_lt hk)) ω)} ⊆ ⋃ k : Fin (2 ^ n), E_nk k :=
      fun _ ⟨k, hk, hω⟩ ↦ mem_iUnion.mpr ⟨⟨k, hk⟩, hω⟩
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le P E_nk)).trans
      ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2n : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    have hrn : r ^ n = ENNReal.ofReal ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
      rw [← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (q - 1 - p * γ)) n, ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [show (2 : ℝ) ^ n = (2⁻¹ : ℝ) ^ (-(n : ℝ)) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow, inv_inv],
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [h2n, hrn, ENNReal.ofReal_mul (by positivity)]; ring
  exact (ENNReal.tsum_mul_left ▸ tsum_le_tsum hlevel).trans_lt
    (ENNReal.mul_lt_top hA_ne_top.lt_top (tsum_geometric_lt_top.mpr hr_lt_one))

/-- **Almost-sure dyadic increment bound**: by the first Borel–Cantelli lemma, under
`IsAEKolmogorovProcess X P p q M` on `Set.Icc a b` (`a < b`) with `1 < q` and `γ < (q - 1) / p`,
almost every sample path eventually satisfies all level-`n` adjacent dyadic bounds
`< 2⁻¹ ^ (n * γ)` along `TauCeti.dyadicPoint`. -/
theorem IsAEKolmogorovProcess.ae_eventually_dyadicPoint_lt
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PseudoMetricSpace E]
    {a b p q : ℝ} {M : ℝ≥0} {X : Icc a b → Ω → E}
    (hab : a < b) (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q)
    {γ : ℝ} (hγ : γ < (q - 1) / p) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (hk : k < 2 ^ n),
      dist (X (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) ω)
        (X (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩) ω) <
        (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by
  filter_upwards [ae_eventually_notMem
    (hX.tsum_measure_dyadicPoint_ge_lt_top hab hq hγ).ne] with ω hω
  filter_upwards [hω] with n hn k hk
  exact lt_of_not_ge fun hge ↦ hn ⟨k, hk, hge⟩
end DyadicProbabilistic

/-! ### Canonical unit-square dyadic grid and edge-increment maxima -/

section UnitSquareDyadicGrid

/-- Level-`n` dyadic coordinate `k / 2^n ∈ [0, 1]` for `k ≤ 2^n`. -/
@[expose] noncomputable def unitDyadic (n k : ℕ) (hk : k ≤ 2 ^ n) : Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩

/-- Definitional formula `(unitDyadic n k hk : ℝ) = k / 2^n`. -/
theorem unitDyadic_def (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadic n k hk : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := rfl

theorem coe_unitDyadic (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadic n k hk : ℝ) = (k : ℝ) * (2⁻¹ : ℝ) ^ n := by
  simp [unitDyadic, div_eq_mul_inv]

theorem unitDyadic_eq_dyadicGridPt (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (unitDyadic n k hk : ℝ) = dyadicGridPt 0 1 n k := by
  simp [unitDyadic, dyadicGridPt_def, div_eq_mul_inv]

theorem unitDyadic_double (n k : ℕ) (hk : k ≤ 2 ^ n) :
    unitDyadic (n + 1) (2 * k) (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk) =
      unitDyadic n k hk :=
  Subtype.ext (by simp only [unitDyadic_eq_dyadicGridPt, dyadicGridPt_succ_two_mul])

theorem unitDyadic_eq_of_eq {n k₁ k₂ : ℕ} (hk₁ : k₁ ≤ 2 ^ n) (hk₂ : k₂ ≤ 2 ^ n)
    (h : k₁ = k₂) : unitDyadic n k₁ hk₁ = unitDyadic n k₂ hk₂ := by subst h; rfl

/-- Maximum level-`n` horizontal adjacent dyadic increment of a function on `[0, 1]^2`. -/
@[expose] noncomputable def dyadicHorizMax
    (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
    |f (unitDyadic n (p.1.val + 1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
      f (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt))|

/-- Maximum level-`n` vertical adjacent dyadic increment of a function on `[0, 1]^2`. -/
@[expose] noncomputable def dyadicVertMax
    (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (2 ^ n + 1) × Fin (2 ^ n) ↦
    |f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val + 1) p.2.isLt) -
      f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n p.2.val p.2.isLt.le)|

/-- Maximum level-`n` adjacent dyadic edge increment of a function on `[0, 1]^2`. -/
@[expose] noncomputable def dyadicEdgeMax
    (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) : ℝ :=
  max (dyadicHorizMax f n) (dyadicVertMax f n)

theorem dyadicHorizMax_nonneg (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) :
    0 ≤ dyadicHorizMax f n :=
  (abs_nonneg _).trans (Finset.le_sup' (s := Finset.univ)
    (f := fun p : Fin (2 ^ n) × Fin (2 ^ n + 1) ↦
      |f (unitDyadic n (p.1.val + 1) p.1.isLt, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
        f (unitDyadic n p.1.val p.1.isLt.le, unitDyadic n p.2.val (Nat.le_of_lt_succ p.2.isLt))|)
    (Finset.mem_univ (⟨0, Nat.two_pow_pos n⟩, ⟨0, Nat.succ_pos _⟩)))

theorem dyadicVertMax_nonneg (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) :
    0 ≤ dyadicVertMax f n :=
  (abs_nonneg _).trans (Finset.le_sup' (s := Finset.univ)
    (f := fun p : Fin (2 ^ n + 1) × Fin (2 ^ n) ↦
      |f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n (p.2.val + 1) p.2.isLt) -
        f (unitDyadic n p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic n p.2.val p.2.isLt.le)|)
    (Finset.mem_univ (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.two_pow_pos n⟩)))

theorem dyadicEdgeMax_nonneg (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (n : ℕ) :
    0 ≤ dyadicEdgeMax f n :=
  le_max_of_le_left (dyadicHorizMax_nonneg f n)

end UnitSquareDyadicGrid

/-! ### Unit-square floor-projection chaining -/

section UnitFloorChaining

/-- Dyadic floor index `⌊x * 2^m⌋ ∈ {0, ..., 2^m}` for `x ∈ [0, 1]`. -/
@[expose] noncomputable def unitFloorIdx (m : ℕ) (x : Icc (0 : ℝ) 1) : Fin (2 ^ m + 1) :=
  ⟨Nat.floor (x.val * (2 : ℝ) ^ m), by
    have hle : x.val * (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast; nlinarith [x.property.2, pow_pos (by norm_num : (0 : ℝ) < 2) m]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hle)⟩

/-- Dyadic floor projection `[0, 1]^2 → D_m([0, 1]^2)`. -/
@[expose] noncomputable def unitFloorSq (m : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (unitDyadic m (unitFloorIdx m p.1).val (Nat.le_of_lt_succ (unitFloorIdx m p.1).isLt),
    unitDyadic m (unitFloorIdx m p.2).val (Nat.le_of_lt_succ (unitFloorIdx m p.2).isLt))

theorem unitFloorSq_fst_zero (m : ℕ) (v : Icc (0 : ℝ) 1) :
    (unitFloorSq m (⟨0, left_mem_Icc.mpr zero_le_one⟩, v)).1 =
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  ext; simp [unitFloorSq, unitFloorIdx, unitDyadic]

theorem unitFloorSq_snd_zero (m : ℕ) (u : Icc (0 : ℝ) 1) :
    (unitFloorSq m (u, ⟨0, left_mem_Icc.mpr zero_le_one⟩)).2 =
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  ext; simp [unitFloorSq, unitFloorIdx, unitDyadic]

theorem unitFloorSq_snd_one (m : ℕ) (u : Icc (0 : ℝ) 1) :
    (unitFloorSq m (u, ⟨1, right_mem_Icc.mpr zero_le_one⟩)).2 =
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  have hfl : (unitFloorIdx m ⟨1, right_mem_Icc.mpr zero_le_one⟩).val = 2 ^ m := by
    simp only [unitFloorIdx, one_mul]; exact_mod_cast Nat.floor_natCast (2 ^ m)
  apply Subtype.ext
  rw [unitFloorSq, unitDyadic_def, hfl]
  simp

theorem abs_unitDyadic_unitFloorIdx_sub_le (m : ℕ) (x : Icc (0 : ℝ) 1) :
    |(unitDyadic m (unitFloorIdx m x).val (Nat.le_of_lt_succ (unitFloorIdx m x).isLt) : ℝ) -
        x.val| ≤
      (2⁻¹ : ℝ) ^ m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hle : ((unitFloorIdx m x).val : ℝ) / (2 : ℝ) ^ m ≤ x.val :=
    (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg x.property.1 h2pos.le))
  rw [unitDyadic_def, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hsub : x.val - ((unitFloorIdx m x).val : ℝ) / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ m := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]
    exact (Nat.lt_floor_add_one (x.val * (2 : ℝ) ^ m)).le.trans_eq (add_comm _ 1)
  simpa only [one_div, inv_pow] using hsub

theorem dist_unitFloorSq_le (m : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    dist (unitFloorSq m p) p ≤ (2⁻¹ : ℝ) ^ m := by
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨abs_unitDyadic_unitFloorIdx_sub_le m p.1, abs_unitDyadic_unitFloorIdx_sub_le m p.2⟩

theorem tendsto_unitFloorSq (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Tendsto (fun m ↦ unitFloorSq m p) atTop (𝓝 p) :=
  tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun m ↦ dist_unitFloorSq_le m p) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))

private lemma unitFloorIdx_succ_cases (m : ℕ) (x : Icc (0 : ℝ) 1) :
    (unitFloorIdx (m + 1) x).val = 2 * (unitFloorIdx m x).val ∨
      (unitFloorIdx (m + 1) x).val = 2 * (unitFloorIdx m x).val + 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlo : 2 * Nat.floor (x.val * (2 : ℝ) ^ m) ≤ Nat.floor (x.val * (2 : ℝ) ^ (m + 1)) := by
    refine Nat.le_floor ?_; push_cast; rw [pow_succ]
    linarith [Nat.floor_le (mul_nonneg x.property.1 h2pos.le)]
  have hhi : Nat.floor (x.val * (2 : ℝ) ^ (m + 1)) < 2 * Nat.floor (x.val * (2 : ℝ) ^ m) + 2 := by
    refine (Nat.floor_lt (mul_nonneg x.property.1 (by positivity))).mpr ?_; push_cast; rw [pow_succ]
    linarith [Nat.lt_floor_add_one (x.val * (2 : ℝ) ^ m)]
  dsimp only [unitFloorIdx]; omega

private lemma unitFloorIdx_diff_le_one (m : ℕ) {x y : Icc (0 : ℝ) 1}
    (hxy : |x.val - y.val| ≤ (2⁻¹ : ℝ) ^ m) :
    (unitFloorIdx m x).val ≤ (unitFloorIdx m y).val + 1 ∧
      (unitFloorIdx m y).val ≤ (unitFloorIdx m x).val + 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul : |x.val * (2 : ℝ) ^ m - y.val * (2 : ℝ) ^ m| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2pos]
    calc |x.val - y.val| * (2 : ℝ) ^ m ≤ (2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hxy h2pos.le
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ h2pos.ne']
  have hstep {a b : Icc (0 : ℝ) 1} (hab : a.val * (2 : ℝ) ^ m ≤ b.val * (2 : ℝ) ^ m + 1) :
      (unitFloorIdx m a).val ≤ (unitFloorIdx m b).val + 1 := by
    have hlt : Nat.floor (a.val * (2 : ℝ) ^ m) < Nat.floor (b.val * (2 : ℝ) ^ m) + 2 :=
      (Nat.floor_lt (mul_nonneg a.property.1 h2pos.le)).mpr
        (by push_cast; linarith [Nat.lt_floor_add_one (b.val * (2 : ℝ) ^ m)])
    dsimp only [unitFloorIdx]; omega
  rw [abs_le] at hmul; exact ⟨hstep (by linarith), hstep (by linarith)⟩

private lemma abs_sub_unitGrid_horiz_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (m : ℕ)
    {i₁ i₂ j : Fin (2 ^ m + 1)} (hi : i₁.val ≤ i₂.val + 1 ∧ i₂.val ≤ i₁.val + 1) :
    |f (unitDyadic m i₁.val (Nat.le_of_lt_succ i₁.isLt),
          unitDyadic m j.val (Nat.le_of_lt_succ j.isLt)) -
        f (unitDyadic m i₂.val (Nat.le_of_lt_succ i₂.isLt),
          unitDyadic m j.val (Nat.le_of_lt_succ j.isLt))| ≤ dyadicHorizMax f m := by
  let H : Fin (2 ^ m) × Fin (2 ^ m + 1) → ℝ := fun p ↦
    |f (unitDyadic m (p.1.val + 1) p.1.isLt, unitDyadic m p.2.val (Nat.le_of_lt_succ p.2.isLt)) -
      f (unitDyadic m p.1.val p.1.isLt.le, unitDyadic m p.2.val (Nat.le_of_lt_succ p.2.isLt))|
  rcases (show i₁.val = i₂.val ∨ i₂.val = i₁.val + 1 ∨ i₁.val = i₂.val + 1 by omega) with h | h | h
  · rw [unitDyadic_eq_of_eq _ (Nat.le_of_lt_succ i₂.isLt) h, sub_self, abs_zero]
    exact dyadicHorizMax_nonneg f m
  · have hlt : i₁.val < 2 ^ m := by omega
    rw [unitDyadic_eq_of_eq _ hlt h, abs_sub_comm]
    exact Finset.le_sup' (f := H) (Finset.mem_univ (⟨i₁.val, hlt⟩, j))
  · have hlt : i₂.val < 2 ^ m := by omega
    rw [unitDyadic_eq_of_eq _ hlt h]
    exact Finset.le_sup' (f := H) (Finset.mem_univ (⟨i₂.val, hlt⟩, j))

private lemma abs_sub_unitGrid_vert_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (m : ℕ)
    {i j₁ j₂ : Fin (2 ^ m + 1)} (hj : j₁.val ≤ j₂.val + 1 ∧ j₂.val ≤ j₁.val + 1) :
    |f (unitDyadic m i.val (Nat.le_of_lt_succ i.isLt),
          unitDyadic m j₁.val (Nat.le_of_lt_succ j₁.isLt)) -
        f (unitDyadic m i.val (Nat.le_of_lt_succ i.isLt),
          unitDyadic m j₂.val (Nat.le_of_lt_succ j₂.isLt))| ≤ dyadicVertMax f m := by
  let V : Fin (2 ^ m + 1) × Fin (2 ^ m) → ℝ := fun p ↦
    |f (unitDyadic m p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic m (p.2.val + 1) p.2.isLt) -
      f (unitDyadic m p.1.val (Nat.le_of_lt_succ p.1.isLt), unitDyadic m p.2.val p.2.isLt.le)|
  rcases (show j₁.val = j₂.val ∨ j₂.val = j₁.val + 1 ∨ j₁.val = j₂.val + 1 by omega) with h | h | h
  · rw [unitDyadic_eq_of_eq _ (Nat.le_of_lt_succ j₂.isLt) h, sub_self, abs_zero]
    exact dyadicVertMax_nonneg f m
  · have hlt : j₁.val < 2 ^ m := by omega
    rw [unitDyadic_eq_of_eq _ hlt h, abs_sub_comm]
    exact Finset.le_sup' (f := V) (Finset.mem_univ (i, ⟨j₁.val, hlt⟩))
  · have hlt : j₂.val < 2 ^ m := by omega
    rw [unitDyadic_eq_of_eq _ hlt h]
    exact Finset.le_sup' (f := V) (Finset.mem_univ (i, ⟨j₂.val, hlt⟩))

private lemma abs_sub_unitGrid_adj_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (m : ℕ)
    {i₁ i₂ j₁ j₂ : Fin (2 ^ m + 1)}
    (hi : i₁.val ≤ i₂.val + 1 ∧ i₂.val ≤ i₁.val + 1) (hj : j₁.val ≤ j₂.val + 1 ∧
        j₂.val ≤ j₁.val + 1) :
    |f (unitDyadic m i₁.val (Nat.le_of_lt_succ i₁.isLt),
          unitDyadic m j₁.val (Nat.le_of_lt_succ j₁.isLt)) -
        f (unitDyadic m i₂.val (Nat.le_of_lt_succ i₂.isLt),
          unitDyadic m j₂.val (Nat.le_of_lt_succ j₂.isLt))| ≤
      dyadicHorizMax f m + dyadicVertMax f m :=
  (abs_sub_le _ (f (unitDyadic m i₂.val (Nat.le_of_lt_succ i₂.isLt),
    unitDyadic m j₁.val (Nat.le_of_lt_succ j₁.isLt))) _).trans
    (add_le_add (abs_sub_unitGrid_horiz_le f m hi) (abs_sub_unitGrid_vert_le f m hj))

private lemma abs_sub_unitFloorSq_succ_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (m : ℕ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    |f (unitFloorSq (m + 1) p) - f (unitFloorSq m p)| ≤
      dyadicHorizMax f (m + 1) + dyadicVertMax f (m + 1) := by
  have hk1 : (unitFloorIdx m p.1).val ≤ 2 ^ m := Nat.le_of_lt_succ (unitFloorIdx m p.1).isLt
  have hk2 : (unitFloorIdx m p.2).val ≤ 2 ^ m := Nat.le_of_lt_succ (unitFloorIdx m p.2).isLt
  have hi1 : 2 * (unitFloorIdx m p.1).val ≤ 2 ^ (m + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk1
  have hi2 : 2 * (unitFloorIdx m p.2).val ≤ 2 ^ (m + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk2
  have hsame : unitFloorSq m p = (unitDyadic (m + 1) (2 * (unitFloorIdx m p.1).val) hi1,
      unitDyadic (m + 1) (2 * (unitFloorIdx m p.2).val) hi2) :=
    Prod.ext (unitDyadic_double m _ hk1).symm (unitDyadic_double m _ hk2).symm
  rw [hsame]
  have h1 := unitFloorIdx_succ_cases m p.1; have h2 := unitFloorIdx_succ_cases m p.2
  exact abs_sub_unitGrid_adj_le f (m + 1)
    (i₁ := unitFloorIdx (m + 1) p.1) (i₂ := ⟨2 * (unitFloorIdx m p.1).val, by omega⟩)
    (j₁ := unitFloorIdx (m + 1) p.2) (j₂ := ⟨2 * (unitFloorIdx m p.2).val, by omega⟩)
    (by dsimp only; omega) (by dsimp only; omega)

private lemma abs_sub_unitFloorSq_add_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (k N : ℕ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    |f (unitFloorSq (k + N) p) - f (unitFloorSq k p)| ≤
      ∑ m ∈ Finset.range N, (dyadicHorizMax f (k + m + 1) + dyadicVertMax f (k + m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have htri := abs_sub_le (f (unitFloorSq (k + (N + 1)) p)) (f (unitFloorSq (k + N) p))
      (f (unitFloorSq k p))
    have hstep := abs_sub_unitFloorSq_succ_le f (k + N) p
    rw [show k + (N + 1) = k + N + 1 by omega] at htri ⊢; linarith

theorem abs_sub_unitFloorSq_zero_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (N : ℕ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    |f (unitFloorSq N p) - f (⟨0, left_mem_Icc.mpr zero_le_one⟩,
      ⟨0, left_mem_Icc.mpr zero_le_one⟩)| ≤
      ∑ m ∈ Finset.range (N + 1), (dyadicHorizMax f m + dyadicVertMax f m) := by
  have h0_eq : (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
      unitFloorSq 0 (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) :=
    Prod.ext (unitFloorSq_fst_zero 0 _).symm (unitFloorSq_snd_zero 0 _).symm
  have hp1 : |p.1.val - (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1).val| ≤
      (2⁻¹ : ℝ) ^ 0 := by
    simpa [pow_zero, abs_of_nonneg p.1.property.1] using p.1.property.2
  have hp2 : |p.2.val - (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1).val| ≤
      (2⁻¹ : ℝ) ^ 0 := by
    simpa [pow_zero, abs_of_nonneg p.2.property.1] using p.2.property.2
  have hbase : |f (unitFloorSq 0 p) - f (⟨0, left_mem_Icc.mpr zero_le_one⟩,
      ⟨0, left_mem_Icc.mpr zero_le_one⟩)| ≤ dyadicHorizMax f 0 + dyadicVertMax f 0 := by
    rw [h0_eq]
    exact abs_sub_unitGrid_adj_le f 0 (i₁ := unitFloorIdx 0 p.1) (i₂ := unitFloorIdx 0 _)
      (j₁ := unitFloorIdx 0 p.2) (j₂ := unitFloorIdx 0 _)
      (unitFloorIdx_diff_le_one 0 hp1) (unitFloorIdx_diff_le_one 0 hp2)
  have hchain := abs_sub_unitFloorSq_add_le f 0 N p
  rw [Finset.sum_range_succ']; simp only [zero_add] at hchain ⊢
  linarith [abs_sub_le (f (unitFloorSq N p)) (f (unitFloorSq 0 p))
    (f (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩))]

theorem abs_sub_unitFloorSq_pair_le (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (k N : ℕ)
    {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hpq : max |p.1.val - q.1.val| |p.2.val - q.2.val| ≤ (2⁻¹ : ℝ) ^ k) :
    |f (unitFloorSq (k + N) p) - f (unitFloorSq (k + N) q)| ≤
      4 * ∑ m ∈ Finset.range (N + 1), dyadicEdgeMax f (k + m) := by
  have hedge (m : ℕ) : dyadicHorizMax f m + dyadicVertMax f m ≤ 2 * dyadicEdgeMax f m := by
    linarith [le_max_left (dyadicHorizMax f m) (dyadicVertMax f m),
      le_max_right (dyadicHorizMax f m) (dyadicVertMax f m),
      show dyadicEdgeMax f m = max (dyadicHorizMax f m) (dyadicVertMax f m) from rfl]
  have hbase : |f (unitFloorSq k p) - f (unitFloorSq k q)| ≤ 2 * dyadicEdgeMax f k :=
    (abs_sub_unitGrid_adj_le f k (i₁ := unitFloorIdx k p.1) (i₂ := unitFloorIdx k q.1)
      (j₁ := unitFloorIdx k p.2) (j₂ := unitFloorIdx k q.2)
      (unitFloorIdx_diff_le_one k ((le_max_left _ _).trans hpq))
      (unitFloorIdx_diff_le_one k ((le_max_right _ _).trans hpq))).trans (hedge k)
  have hp := (abs_sub_unitFloorSq_add_le f k N p).trans
    (Finset.sum_le_sum fun m _ ↦ hedge (k + m + 1))
  have hq := (abs_sub_unitFloorSq_add_le f k N q).trans
    (Finset.sum_le_sum fun m _ ↦ hedge (k + m + 1))
  rw [← Finset.mul_sum] at hp hq
  have hsum : ∑ m ∈ Finset.range (N + 1), dyadicEdgeMax f (k + m) =
      dyadicEdgeMax f k + ∑ m ∈ Finset.range N, dyadicEdgeMax f (k + m + 1) := by
    rw [Finset.sum_range_succ', add_zero, add_comm]; simp only [add_assoc]
  have htri1 := abs_sub_le (f (unitFloorSq (k + N) p)) (f (unitFloorSq k p))
    (f (unitFloorSq (k + N) q))
  have htri2 := abs_sub_le (f (unitFloorSq k p)) (f (unitFloorSq k q)) (f (unitFloorSq (k + N) q))
  rw [abs_sub_comm (f (unitFloorSq k q)) (f (unitFloorSq (k + N) q))] at htri2
  rw [hsum]; linarith [dyadicEdgeMax_nonneg f k]

end UnitFloorChaining

/-! ### Unit-square dyadic tail sums and dyadic-limit modification -/

section UnitSquareDyadicTail

/-- Dyadic increment tail sum `∑_{m=0}^∞ dyadicEdgeMax f (k + m)` in `ℝ≥0∞`. -/
@[expose] noncomputable def dyadicTailUnit
    (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal (dyadicEdgeMax f (k + m))

theorem ofReal_abs_sub_le_four_mul_dyadicTailUnit_of_continuous
    {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ} (hf : Continuous f) (k : ℕ)
    {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hpq : max |p.1.val - q.1.val| |p.2.val - q.2.val| ≤ (2⁻¹ : ℝ) ^ k) :
    ENNReal.ofReal |f p - f q| ≤ 4 * dyadicTailUnit f k := by
  have hshift : Tendsto (fun N : ℕ ↦ k + N) atTop atTop :=
    (tendsto_add_atTop_nat k).congr fun N ↦ add_comm N k
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal
      |f (unitFloorSq (k + N) p) - f (unitFloorSq (k + N) q)|) atTop
      (𝓝 (ENNReal.ofReal |f p - f q|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hf.tendsto p).comp ((tendsto_unitFloorSq p).comp hshift)).sub
        ((hf.tendsto q).comp ((tendsto_unitFloorSq q).comp hshift))).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  calc ENNReal.ofReal |f (unitFloorSq (k + N) p) - f (unitFloorSq (k + N) q)|
      ≤ ENNReal.ofReal (4 * ∑ m ∈ Finset.range (N + 1), dyadicEdgeMax f (k + m)) :=
        ENNReal.ofReal_le_ofReal (abs_sub_unitFloorSq_pair_le f k N hpq)
    _ = 4 * ∑ m ∈ Finset.range (N + 1), ENNReal.ofReal (dyadicEdgeMax f (k + m)) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ dyadicEdgeMax_nonneg f (k + m))]; norm_num
    _ ≤ 4 * dyadicTailUnit f k := by gcongr; exact sum_le_tsum _

theorem summable_dyadicEdgeMax_of_dyadicTailUnit_lt_top
    {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ} (hfin : dyadicTailUnit f 0 < ⊤) :
    Summable fun m : ℕ ↦ dyadicEdgeMax f m := by
  refine summable_of_sum_range_le (c := (dyadicTailUnit f 0).toReal)
    (dyadicEdgeMax_nonneg f) fun N ↦ (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ dyadicEdgeMax_nonneg f m]
  simpa only [dyadicTailUnit, zero_add] using sum_le_tsum (Finset.range N)

theorem tendsto_unitFloorSq_apply_of_dyadicTailUnit_lt_top
    {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ} (hfin : dyadicTailUnit f 0 < ⊤)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ∃ L : ℝ, Tendsto (fun m : ℕ ↦ f (unitFloorSq m p)) atTop (𝓝 L) := by
  have hsum_edge : Summable fun m : ℕ ↦ 2 * dyadicEdgeMax f (m + 1) :=
    ((summable_dyadicEdgeMax_of_dyadicTailUnit_lt_top hfin).comp_injective
      (add_left_injective 1)).mul_left 2
  have hsum_diff : Summable fun m : ℕ ↦ f (unitFloorSq (m + 1) p) - f (unitFloorSq m p) :=
    Summable.of_norm_bounded hsum_edge fun m ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_sub_unitFloorSq_succ_le f m p).trans ?_
      linarith [le_max_left (dyadicHorizMax f (m + 1)) (dyadicVertMax f (m + 1)),
        le_max_right (dyadicHorizMax f (m + 1)) (dyadicVertMax f (m + 1)),
        show dyadicEdgeMax f (m + 1) = max (dyadicHorizMax f (m + 1)) (dyadicVertMax f (m + 1))
          from rfl]
  refine ⟨f (unitFloorSq 0 p) + ∑' m : ℕ, (f (unitFloorSq (m + 1) p) - f (unitFloorSq m p)), ?_⟩
  exact (hsum_diff.hasSum.tendsto_sum_nat.const_add (f (unitFloorSq 0 p))).congr fun N ↦ by
    rw [Finset.sum_range_sub (fun m ↦ f (unitFloorSq m p)) N]; ring

/-- Dyadic-limit modification of a function on `[0, 1]^2`. -/
@[expose] noncomputable def dyadModUnit (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : ℝ :=
  limUnder atTop fun m : ℕ ↦ f (unitFloorSq m p)

theorem dyadModUnit_def (f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    dyadModUnit f p = limUnder atTop fun m : ℕ ↦ f (unitFloorSq m p) := rfl

theorem tendsto_dyadModUnit {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ}
    (hfin : dyadicTailUnit f 0 < ⊤) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ f (unitFloorSq m p)) atTop (𝓝 (dyadModUnit f p)) :=
  tendsto_nhds_limUnder (tendsto_unitFloorSq_apply_of_dyadicTailUnit_lt_top hfin p)

theorem abs_dyadModUnit_sub_zero_le {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ}
    (hfin : dyadicTailUnit f 0 < ⊤) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    |dyadModUnit f p - f (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)| ≤
      2 * (dyadicTailUnit f 0).toReal := by
  have hsum := summable_dyadicEdgeMax_of_dyadicTailUnit_lt_top hfin
  have htsum : ∑' m : ℕ, dyadicEdgeMax f m = (dyadicTailUnit f 0).toReal := by
    rw [dyadicTailUnit, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun m ↦ by simp [ENNReal.toReal_ofReal (dyadicEdgeMax_nonneg f m)]
  refine le_of_tendsto ((tendsto_dyadModUnit hfin p).sub tendsto_const_nhds).abs
    (Eventually.of_forall fun N ↦ ?_)
  have hbd : ∑ m ∈ Finset.range (N + 1), (dyadicHorizMax f m + dyadicVertMax f m) ≤
      2 * (dyadicTailUnit f 0).toReal := by
    have hsum1 : ∑ m ∈ Finset.range (N + 1), (dyadicHorizMax f m + dyadicVertMax f m) ≤
        ∑ m ∈ Finset.range (N + 1), 2 * dyadicEdgeMax f m :=
      Finset.sum_le_sum fun m _ ↦ by
        linarith [le_max_left (dyadicHorizMax f m) (dyadicVertMax f m),
          le_max_right (dyadicHorizMax f m) (dyadicVertMax f m),
          show dyadicEdgeMax f m = max (dyadicHorizMax f m) (dyadicVertMax f m) from rfl]
    refine hsum1.trans ?_
    rw [← htsum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ ↦ dyadicEdgeMax_nonneg f _)
      zero_le_two
  exact (abs_sub_unitFloorSq_zero_le f N p).trans hbd

theorem continuous_dyadModUnit {f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ}
    (hfin : dyadicTailUnit f 0 < ⊤) : Continuous (dyadModUnit f) := by
  have hsum := summable_dyadicEdgeMax_of_dyadicTailUnit_lt_top hfin
  have hmod : ∀ (k : ℕ) {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1},
      max |p.1.val - q.1.val| |p.2.val - q.2.val| ≤ (2⁻¹ : ℝ) ^ k →
      |dyadModUnit f p - dyadModUnit f q| ≤ 4 * ∑' m : ℕ, dyadicEdgeMax f (k + m) := by
    intro k p q hpq
    have hshift : Tendsto (fun N : ℕ ↦ k + N) atTop atTop :=
      (tendsto_add_atTop_nat k).congr fun N ↦ add_comm N k
    refine le_of_tendsto (((tendsto_dyadModUnit hfin p).comp hshift).sub
      ((tendsto_dyadModUnit hfin q).comp hshift)).abs (Eventually.of_forall fun N ↦ ?_)
    exact (abs_sub_unitFloorSq_pair_le f k N hpq).trans <| mul_le_mul_of_nonneg_left
      ((hsum.comp_injective (add_right_injective k)).sum_le_tsum (Finset.range (N + 1))
        fun m _ ↦ dyadicEdgeMax_nonneg f (k + m)) (by norm_num)
  have htail_zero : Tendsto (fun k : ℕ ↦ 4 * ∑' m : ℕ, dyadicEdgeMax f (k + m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ∑' m : ℕ, dyadicEdgeMax f (k + m)) atTop (𝓝 0) := by
      simpa only [sub_self] using ((tendsto_const_nhds (x := ∑' m, dyadicEdgeMax f m)).sub
        hsum.hasSum.tendsto_sum_nat).congr fun k ↦ by
          have := hsum.sum_add_tsum_nat_add k
          have hcomm : ∑' m : ℕ, dyadicEdgeMax f (m + k) = ∑' m : ℕ, dyadicEdgeMax f (k + m) :=
            tsum_congr fun m ↦ by rw [add_comm]
          linarith
    simpa using h0.const_mul 4
  refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (htail_zero.eventually (gt_mem_nhds hε)).exists
  refine ⟨(2⁻¹ : ℝ) ^ k, by positivity, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hmod k ?_).trans_lt hk
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hq
  exact hq.le

end UnitSquareDyadicTail

/-! ### Quantitative `L^p` bounds for dyadic maxima, tails, and anisotropic rectangles -/

section QuantitativeDyadicLpTails

private lemma aemeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    AEMeasurable (fun ω ↦ s.sup' hs fun i ↦ g i ω) μ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have heq : (fun ω ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) fun i ↦ g i ω) =
        fun ω ↦ max (g a ω) (s.sup' hs fun i ↦ g i ω) :=
      funext fun ω ↦ Finset.sup'_cons hs (f := fun i ↦ g i ω)
    rw [heq]; exact (hg a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

theorem aemeasurable_dyadicHorizMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ) (m : ℕ) :
    AEMeasurable (fun ω ↦ dyadicHorizMax (f ω) m) μ :=
  aemeasurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun _ _ ↦
    ((hmeas _).sub (hmeas _)).norm.aemeasurable

theorem aemeasurable_dyadicVertMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ) (m : ℕ) :
    AEMeasurable (fun ω ↦ dyadicVertMax (f ω) m) μ :=
  aemeasurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun _ _ ↦
    ((hmeas _).sub (hmeas _)).norm.aemeasurable

theorem aemeasurable_dyadicEdgeMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ) (m : ℕ) :
    AEMeasurable (fun ω ↦ dyadicEdgeMax (f ω) m) μ :=
  (aemeasurable_dyadicHorizMax f hmeas m).sup (aemeasurable_dyadicVertMax f hmeas m)

theorem measurable_dyadicEdgeMax {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ)
    (hmeas : ∀ q, Measurable (fun ω ↦ f ω q)) (m : ℕ) :
    Measurable (fun ω ↦ dyadicEdgeMax (f ω) m) :=
  (Finset.measurable_sup'' Finset.univ_nonempty fun _ _ ↦ ((hmeas _).sub (hmeas _)).norm).sup
    (Finset.measurable_sup'' Finset.univ_nonempty fun _ _ ↦ ((hmeas _).sub (hmeas _)).norm)

private lemma ofReal_sup'_rpow_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ) {p : ℝ} :
    ENNReal.ofReal (s.sup' hs g) ^ p ≤ ∑ i ∈ s, ENNReal.ofReal (g i) ^ p := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs g
  rw [hmax]
  exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (g i) ^ p) (fun _ _ ↦ zero_le) hi₀

private lemma two_pow_two_mul_rpow_neg {m : ℕ} {α : ℝ} :
    (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m)⁻¹ ^ α = ((2 : ℝ) ^ (-(α - 2))) ^ m := by
  rw [← Real.rpow_natCast (2 : ℝ) (2 * m), ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(α - 2))) m, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_add two_pos]; congr 1; push_cast; ring

theorem lintegral_dyadicHorizMax_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) {p : ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ) (m : ℕ)
    (hH : ∀ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
      ∫⁻ ω, ‖f ω (unitDyadic m (e.1.val +
          1) e.1.isLt, unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt)) -
        f ω (unitDyadic m e.1.val e.1.isLt.le,
          unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt))‖ₑ ^ p ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (dyadicHorizMax (f ω) m) ^ p ∂μ ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * m) * B) := by
  have hae (e : Fin (2 ^ m) × Fin (2 ^ m + 1)) : AEMeasurable (fun ω ↦
      ‖f ω (unitDyadic m (e.1.val +
          1) e.1.isLt, unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt)) -
        f ω (unitDyadic m e.1.val e.1.isLt.le,
          unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt))‖ₑ ^ p) μ :=
    ((hmeas _).sub (hmeas _)).eNorm.pow_const p
  have hmono : ∫⁻ ω, ENNReal.ofReal (dyadicHorizMax (f ω) m) ^ p ∂μ ≤
      ∑ e : Fin (2 ^ m) × Fin (2 ^ m + 1), ∫⁻ ω, ‖f ω (unitDyadic m (e.1.val + 1) e.1.isLt,
          unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt)) -
              f ω (unitDyadic m e.1.val e.1.isLt.le,
          unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt))‖ₑ ^ p ∂μ := by
    rw [← lintegral_finsetSum' _ fun e _ ↦ hae e]
    refine lintegral_mono fun ω ↦ by
      simpa only [dyadicHorizMax, Real.eNorm_eq_ofReal_abs] using
        ofReal_sup'_rpow_le_sum (Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ m + 1)))
          Finset.univ_nonempty _ (p := p)
  refine (hmono.trans (Finset.sum_le_sum fun e _ ↦ hH e)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hB)
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact_mod_cast (show 2 ^ m * (2 ^ m + 1) ≤ 2 * 2 ^ (2 * m) by
    calc 2 ^ m * (2 ^ m + 1) ≤ 2 ^ m * (2 ^ m + 2 ^ m) := by gcongr
      _ = 2 ^ m * (2 * 2 ^ m) := by rw [two_mul]
      _ = 2 * 2 ^ (2 * m) := by rw [mul_left_comm, ← pow_add, ← two_mul m])

theorem lintegral_dyadicVertMax_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) {p : ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ) (m : ℕ)
    (hV : ∀ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
      ∫⁻ ω, ‖f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt), unitDyadic m (e.2.val +
          1) e.2.isLt) -
        f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt),
          unitDyadic m e.2.val e.2.isLt.le)‖ₑ ^ p ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (dyadicVertMax (f ω) m) ^ p ∂μ ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * m) * B) := by
  have hae (e : Fin (2 ^ m + 1) × Fin (2 ^ m)) : AEMeasurable (fun ω ↦
      ‖f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt), unitDyadic m (e.2.val +
          1) e.2.isLt) -
        f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt),
          unitDyadic m e.2.val e.2.isLt.le)‖ₑ ^ p) μ :=
    ((hmeas _).sub (hmeas _)).eNorm.pow_const p
  have hmono : ∫⁻ ω, ENNReal.ofReal (dyadicVertMax (f ω) m) ^ p ∂μ ≤
      ∑ e : Fin (2 ^ m +
          1) × Fin (2 ^ m), ∫⁻ ω, ‖f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt),
          unitDyadic m (e.2.val +
              1) e.2.isLt) - f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt),
          unitDyadic m e.2.val e.2.isLt.le)‖ₑ ^ p ∂μ := by
    rw [← lintegral_finsetSum' _ fun e _ ↦ hae e]
    refine lintegral_mono fun ω ↦ by
      simpa only [dyadicVertMax, Real.eNorm_eq_ofReal_abs] using
        ofReal_sup'_rpow_le_sum (Finset.univ : Finset (Fin (2 ^ m + 1) × Fin (2 ^ m)))
          Finset.univ_nonempty _ (p := p)
  refine (hmono.trans (Finset.sum_le_sum fun e _ ↦ hV e)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hB)
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact_mod_cast (show (2 ^ m + 1) * 2 ^ m ≤ 2 * 2 ^ (2 * m) by
    calc (2 ^ m + 1) * 2 ^ m ≤ (2 ^ m + 2 ^ m) * 2 ^ m := by gcongr
      _ = 2 * (2 ^ m * 2 ^ m) := by rw [← two_mul, mul_assoc]
      _ = 2 * 2 ^ (2 * m) := by rw [← pow_add, ← two_mul m])

theorem lintegral_dyadicEdgeMax_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) {p : ℝ} (_hp : 0 ≤ p) {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ) (m : ℕ)
    (hH : ∀ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
      ∫⁻ ω, ‖f ω (unitDyadic m (e.1.val +
          1) e.1.isLt, unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt)) -
        f ω (unitDyadic m e.1.val e.1.isLt.le,
          unitDyadic m e.2.val (Nat.le_of_lt_succ e.2.isLt))‖ₑ ^ p ∂μ ≤ ENNReal.ofReal B)
    (hV : ∀ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
      ∫⁻ ω, ‖f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt), unitDyadic m (e.2.val +
          1) e.2.isLt) -
        f ω (unitDyadic m e.1.val (Nat.le_of_lt_succ e.1.isLt),
          unitDyadic m e.2.val e.2.isLt.le)‖ₑ ^ p ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (dyadicEdgeMax (f ω) m) ^ p ∂μ ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ (2 * m) * B) := by
  have haeH := (aemeasurable_dyadicHorizMax f hmeas m).ennreal_ofReal.pow_const p
  have hmono : ∀ ω, ENNReal.ofReal (dyadicEdgeMax (f ω) m) ^ p ≤
      ENNReal.ofReal (dyadicHorizMax (f ω) m) ^ p +
        ENNReal.ofReal (dyadicVertMax (f ω) m) ^ p := fun ω ↦ by
    rcases le_total (dyadicHorizMax (f ω) m) (dyadicVertMax (f ω) m) with h | h
    · rw [dyadicEdgeMax, max_eq_right h]; exact le_add_self
    · rw [dyadicEdgeMax, max_eq_left h]; exact le_self_add
  calc ∫⁻ ω, ENNReal.ofReal (dyadicEdgeMax (f ω) m) ^ p ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (dyadicHorizMax (f ω) m) ^ p +
          ENNReal.ofReal (dyadicVertMax (f ω) m) ^ p ∂μ := lintegral_mono hmono
    _ = ∫⁻ ω, ENNReal.ofReal (dyadicHorizMax (f ω) m) ^ p ∂μ +
          ∫⁻ ω, ENNReal.ofReal (dyadicVertMax (f ω) m) ^ p ∂μ := lintegral_add_left' haeH _
    _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * m) * B) +
          ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * m) * B) :=
        add_le_add (lintegral_dyadicHorizMax_rpow_le f hB hmeas m hH)
          (lintegral_dyadicVertMax_rpow_le f hB hmeas m hV)
    _ = ENNReal.ofReal (4 * (2 : ℝ) ^ (2 * m) * B) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem lintegral_tsum_rpow_le_of_geom_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ℕ → Ω → ℝ} {p C ρ : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hnn : ∀ m ω, 0 ≤ g m ω) (hmeas : ∀ m, AEMeasurable (g m) μ)
    (hbd : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (g m ω) ^ p ∂μ ≤ ENNReal.ofReal (C * ρ ^ m)) (k : ℕ) :
    ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (g (k + m) ω)) ^ p ∂μ ≤
      ENNReal.ofReal (C / (1 - ρ ^ p⁻¹) ^ p * ρ ^ k) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  set r : ℝ := ρ ^ p⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hρ0 _
  have hr_lt : r < 1 := Real.rpow_lt_one hρ0.le hρ1 (by positivity)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have h_eLp (m : ℕ) : eLpNorm (g m) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C ^ p⁻¹ * r ^ m) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top (hmeas m).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have hnorm : (fun ω ↦ ‖g m ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (g m ω) ^ p :=
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal (hnn m ω)]
    rw [hnorm]
    calc (∫⁻ ω, ENNReal.ofReal (g m ω) ^ p ∂μ) ^ (1 / p)
        ≤ ENNReal.ofReal (C * ρ ^ m) ^ (1 / p) := ENNReal.rpow_le_rpow (hbd m) (by positivity)
      _ = ENNReal.ofReal ((C * ρ ^ m) ^ p⁻¹) := by
          rw [one_div, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ = ENNReal.ofReal (C ^ p⁻¹ * r ^ m) := by
          rw [Real.mul_rpow hC (pow_nonneg hρ0.le m), ← Real.rpow_natCast ρ m,
            ← Real.rpow_mul hρ0.le, mul_comm (m : ℝ) p⁻¹, Real.rpow_mul hρ0.le,
            Real.rpow_natCast]
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ m ∈ Finset.range N, g (k + m) ω
  have hS_nn (N : ℕ) (ω : Ω) : 0 ≤ S N ω := Finset.sum_nonneg fun m _ ↦ hnn (k + m) ω
  have hS_aem (N : ℕ) : AEMeasurable (S N) μ := Finset.aemeasurable_fun_sum _ fun m _ ↦ hmeas _
  have hS_bd (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (S N ω) ^ p ∂μ ≤
      ENNReal.ofReal (C / (1 - r) ^ p * ρ ^ k) := by
    have heLp : eLpNorm (S N) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C ^ p⁻¹ * (r ^ k / (1 - r))) := by
      have htri := eLpNorm_sum_le (μ := μ) (s := Finset.range N)
        (f := fun m ω ↦ g (k + m) ω) hp_ge1
      have hS_eq : (∑ m ∈ Finset.range N, fun ω ↦ g (k + m) ω) = S N :=
        funext fun ω ↦ Finset.sum_apply ω _ _
      rw [hS_eq] at htri
      calc eLpNorm (S N) (ENNReal.ofReal p) μ
          ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal (C ^ p⁻¹ * r ^ (k + m)) :=
            htri.trans (Finset.sum_le_sum fun m _ ↦ h_eLp (k + m))
        _ = ENNReal.ofReal (∑ m ∈ Finset.range N, C ^ p⁻¹ * r ^ (k + m)) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal (C ^ p⁻¹ * (r ^ k / (1 - r))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp_rw [pow_add, ← Finset.mul_sum]
            rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1r,
              inv_mul_cancel₀ h1r.ne']
            linarith [pow_nonneg hr_pos.le N]
    have heLp_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := S N) hp_ne0 hp_top
      (hS_aem N).aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp_pos.le] at heLp_eq
    have hnorm : (fun ω ↦ ‖S N ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (S N ω) ^ p :=
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal (hS_nn N ω)]
    rw [hnorm] at heLp_eq
    have hrpow := ENNReal.rpow_le_rpow (heLp_eq ▸ heLp) hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
    refine hrpow.trans_eq ?_
    have hrkp : (r ^ k) ^ p = ρ ^ k := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr_pos.le, show r = ρ ^ p⁻¹ from rfl,
        ← Real.rpow_mul hρ0.le, show p⁻¹ * ((k : ℝ) * p) = (k : ℝ) by field_simp, Real.rpow_natCast]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.div_rpow (pow_nonneg hr_pos.le k) h1r.le,
      hrkp]
    congr 1; ring
  have hlim_pt (ω : Ω) : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (S N ω) ^ p) atTop
      (𝓝 ((∑' m : ℕ, ENNReal.ofReal (g (k + m) ω)) ^ p)) := by
    have hsum_eq : (fun N : ℕ ↦ ENNReal.ofReal (S N ω)) =
        fun N ↦ ∑ m ∈ Finset.range N, ENNReal.ofReal (g (k + m) ω) :=
      funext fun N ↦ ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hnn (k + m) ω
    exact (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
      (hsum_eq ▸ ENNReal.tendsto_nat_tsum _)
  rw [lintegral_congr fun ω ↦ (hlim_pt ω).liminf_eq.symm]
  exact (lintegral_liminf_le' fun N ↦ (hS_aem N).ennreal_ofReal.pow_const _).trans
    (liminf_le_of_le (by isBoundedDefault) fun _ hb ↦ by
      obtain ⟨N, hN⟩ := hb.exists; exact hN.trans (hS_bd N))

theorem lintegral_dyadicTailUnit_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) {p β C : ℝ}
    (hp : 1 ≤ p) (hβ : 2 < β) (hC : 0 ≤ C)
    (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ ω, ‖f ω a - f ω b‖ₑ ^ p ∂μ ≤
          ENNReal.ofReal (C * (|a.1.val - b.1.val| + |a.2.val - b.2.val|) ^ β))
    (k : ℕ) :
    ∫⁻ ω, dyadicTailUnit (f ω) k ^ p ∂μ ≤
      ENNReal.ofReal (4 * C / (1 - (2 : ℝ) ^ (-((β - 2) / p))) ^ p *
        (2 : ℝ) ^ (-(k : ℝ) * (β - 2))) := by
  have hp_nn : 0 ≤ p := le_trans zero_le_one hp
  have hrho1 : (2 : ℝ) ^ (-(β - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hβ))
  have hm_bd (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (dyadicEdgeMax (f ω) m) ^ p ∂μ ≤
      ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (-(β - 2))) ^ m) := by
    refine (lintegral_dyadicEdgeMax_rpow_le f hp_nn (B := C * ((2 : ℝ) ^ m)⁻¹ ^ β)
      (by positivity) hmeas m (fun e ↦ (hinc _ _).trans_eq ?_)
      (fun e ↦ (hinc _ _).trans_eq ?_)).trans_eq ?_
    · have hdx : |(unitDyadic m (e.1.val +
        1) e.1.isLt : ℝ) - (unitDyadic m e.1.val e.1.isLt.le : ℝ)| =
          ((2 : ℝ) ^ m)⁻¹ := by
        simp only [unitDyadic_def, Nat.cast_add, Nat.cast_one]
        rw [show ((e.1.val : ℝ) + 1) / (2 : ℝ) ^ m - (e.1.val : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹
          by ring, abs_of_pos (by positivity)]
      rw [hdx, sub_self, abs_zero, add_zero]
    · have hdy : |(unitDyadic m (e.2.val +
        1) e.2.isLt : ℝ) - (unitDyadic m e.2.val e.2.isLt.le : ℝ)| =
          ((2 : ℝ) ^ m)⁻¹ := by
        simp only [unitDyadic_def, Nat.cast_add, Nat.cast_one]
        rw [show ((e.2.val : ℝ) + 1) / (2 : ℝ) ^ m - (e.2.val : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹
          by ring, abs_of_pos (by positivity)]
      rw [sub_self, abs_zero, zero_add, hdy]
    · congr 1
      calc 4 * (2 : ℝ) ^ (2 * m) * (C * ((2 : ℝ) ^ m)⁻¹ ^ β)
          = 4 * C * ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m)⁻¹ ^ β) := by ring
        _ = 4 * C * ((2 : ℝ) ^ (-(β - 2))) ^ m := by rw [two_pow_two_mul_rpow_neg]
  refine (lintegral_tsum_rpow_le_of_geom_bound hp (by positivity)
    (Real.rpow_pos_of_pos two_pos _) hrho1 (fun m ω ↦ dyadicEdgeMax_nonneg (f ω) m)
    (fun m ↦ aemeasurable_dyadicEdgeMax f hmeas m) hm_bd k).trans_eq ?_
  congr 1
  rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(β - 2))) k,
    ← Real.rpow_mul zero_le_two, show -(β - 2) * p⁻¹ = -((β - 2) / p) by ring,
    show -(β - 2) * (k : ℝ) = -(k : ℝ) * (β - 2) by ring]

/-- Explicit Kolmogorov chaining constant `4 ^ p * (4 * A) / (1 - 2 ^ (-(β - 2) / p)) ^ p`. -/
@[expose] noncomputable def kolmogorovUnitSquareConst (p β A : ℝ) : ℝ :=
  (4 : ℝ) ^ p * (4 * A) / (1 - (2 : ℝ) ^ (-(β - 2) / p)) ^ p

theorem kolmogorovUnitSquareConst_nonneg {p β A : ℝ} (hp : 0 < p) (hβ : 2 < β) (hA : 0 ≤ A) :
    0 ≤ kolmogorovUnitSquareConst p β A := by
  have h1r : 0 < 1 - (2 : ℝ) ^ (-(β - 2) / p) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos (by linarith) hp))
  unfold kolmogorovUnitSquareConst; positivity

theorem kolmogorovUnitSquareConst_mul (p β c A : ℝ) :
    kolmogorovUnitSquareConst p β (c * A) = c * kolmogorovUnitSquareConst p β A := by
  unfold kolmogorovUnitSquareConst; ring

theorem measure_four_mul_dyadicTailUnit_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ) {p β C : ℝ} (hp : 1 ≤ p) (hβ : 2 < β)
    (hC : 0 ≤ C) (hmeas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ ω, ‖f ω a - f ω b‖ₑ ^ p ∂μ ≤
          ENNReal.ofReal (C * (|a.1.val - b.1.val| + |a.2.val - b.2.val|) ^ β))
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω : Ω | ENNReal.ofReal δ ≤ 4 * dyadicTailUnit (f ω) k} ≤
      ENNReal.ofReal
        (kolmogorovUnitSquareConst p β C / δ ^ p * (2 : ℝ) ^ (-(k : ℝ) * (β - 2))) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hδ4_pos : 0 < δ / 4 := by positivity
  have hsub : {ω : Ω | ENNReal.ofReal δ ≤ 4 * dyadicTailUnit (f ω) k} ⊆
      {ω : Ω | ENNReal.ofReal ((δ / 4) ^ p) ≤ dyadicTailUnit (f ω) k ^ p} := fun ω hω ↦ by
    have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hmul : ENNReal.ofReal 4 * ENNReal.ofReal (δ / 4) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hle1 : ENNReal.ofReal (δ / 4) ≤ dyadicTailUnit (f ω) k :=
      (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 4)).ne'
        ENNReal.ofReal_ne_top).mp (by rw [hmul, ← h4eq]; exact hω)
    simpa only [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_nonneg hδ4_pos.le hp_pos.le] using
      ENNReal.rpow_le_rpow hle1 hp_pos.le
  have haem_tail : AEMeasurable (fun ω ↦ dyadicTailUnit (f ω) k ^ p) μ :=
    (aemeasurable_of_tendsto_metrizable_ae' (fun N ↦ (Finset.aemeasurable_fun_sum (Finset.range N)
      fun m _ ↦ (aemeasurable_dyadicEdgeMax f hmeas (k + m)).ennreal_ofReal))
      (.of_forall fun _ ↦ ENNReal.tendsto_nat_tsum _)).pow_const p
  have hmarkov := mul_meas_ge_le_lintegral₀ haem_tail (ENNReal.ofReal ((δ / 4) ^ p))
  have hc_pos : 0 < (δ / 4) ^ p := Real.rpow_pos_of_pos hδ4_pos p
  refine (measure_mono hsub).trans <|
    ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hmarkov)).trans <|
    (ENNReal.div_le_div_right (lintegral_dyadicTailUnit_rpow_le f hp hβ hC hmeas hinc k) _).trans_eq
      ?_
  rw [← ENNReal.ofReal_div_of_pos hc_pos]; congr 1; unfold kolmogorovUnitSquareConst
  rw [Real.div_rpow hδ.le (by norm_num), show -(β - 2) / p = -((β - 2) / p) by ring]; field_simp

/-- **Abstract 2D anisotropic dyadic chaining tail bound on `[0, τ] × [a, b]`**:
for `p ≥ 1` and `q₁, q₂ > 2`, any continuous `X : Ω → C(Icc 0 τ × Icc a b, ℝ)` vanishing at
`(0, a)` with `E[|X(u₁,v₁) - X(u₂,v₂)|^p] ≤ K (|u₁ - u₂|^{q₁} + |v₁ - v₂|^{q₂})` obeys
`μ {sup |X| ≥ η} ≤ C₂ K (τ^{q₁} + (b - a)^{q₂}) / η^p`. -/
theorem exists_dyadic_chaining_tail_rect.{u} {p : ℝ} (hp : 1 ≤ p)
    {q₁ q₂ : ℝ} (hq₁ : 2 < q₁) (hq₂ : 2 < q₂) :
    ∃ C₂ > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      {τ a b : ℝ} (hτ : 0 < τ) (hab : a < b) (X : Ω → C(Icc (0 : ℝ) τ × Icc a b, ℝ)),
      (∀ ω, X ω (⟨0, left_mem_Icc.mpr hτ.le⟩, ⟨a, left_mem_Icc.mpr hab.le⟩) = 0) →
      (∀ z, AEStronglyMeasurable (fun ω ↦ X ω z) μ) →
      ∀ {K η : ℝ}, 0 ≤ K → 0 < η →
      (∀ u₁ u₂ : Icc (0 : ℝ) τ, ∀ v₁ v₂ : Icc a b,
        ∫⁻ ω, ‖X ω (u₁, v₁) - X ω (u₂, v₂)‖ₑ ^ p ∂μ ≤
          ENNReal.ofReal (K * (|u₁.val - u₂.val| ^ q₁ + |v₁.val - v₂.val| ^ q₂))) →
      μ {ω | ∃ (t : Icc (0 : ℝ) τ) (v : Icc a b), η ≤ |X ω (t, v)|} ≤
        ENNReal.ofReal (C₂ * K * (τ ^ q₁ + (b - a) ^ q₂) / η ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set r₁ : ℝ := (2 : ℝ) ^ (-(q₁ - 2)); set r₂ : ℝ := (2 : ℝ) ^ (-(q₂ - 2))
  have hr₁0 : 0 < r₁ := Real.rpow_pos_of_pos two_pos _
  have hr₂0 : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set c₁ : ℝ := 2 ^ p * (2 / (1 - r₁ ^ p⁻¹) ^ p); set c₂ : ℝ := 2 ^ p * (2 / (1 - r₂ ^ p⁻¹) ^ p)
  have h1r₁ : 0 < 1 - r₁ ^ p⁻¹ := sub_pos.mpr (Real.rpow_lt_one hr₁0.le hr₁1 (by positivity))
  have h1r₂ : 0 < 1 - r₂ ^ p⁻¹ := sub_pos.mpr (Real.rpow_lt_one hr₂0.le hr₂1 (by positivity))
  refine ⟨max c₁ c₂, lt_max_of_lt_left (by positivity),
    fun {Ω} _ {μ} {τ a b} hτ hab X hzero hmeas {K η} hK hη hmom ↦ ?_⟩
  let φ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) τ × Icc a b := fun u ↦
    (⟨u.1.val * τ, ⟨mul_nonneg u.1.property.1 hτ.le, by nlinarith [u.1.property.2]⟩⟩,
     ⟨a + u.2.val * (b -
         a), ⟨le_add_of_nonneg_right (mul_nonneg u.2.property.1 (sub_nonneg.mpr hab.le)),
       by nlinarith [u.2.property.2, sub_nonneg.mpr hab.le]⟩⟩)
  have hφ_cont : Continuous φ := Continuous.prodMk
    (Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).mul continuous_const) _)
    (Continuous.subtype_mk (continuous_const.add
      ((continuous_subtypeVal.comp continuous_snd).mul continuous_const)) _)
  let f : Ω → (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → ℝ := fun ω q ↦ X ω (φ q)
  have hf_meas : ∀ q, AEStronglyMeasurable (fun ω ↦ f ω q) μ := fun q ↦ hmeas (φ q)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hH_bd (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (dyadicHorizMax (f ω) m) ^ p ∂μ ≤
      ENNReal.ofReal (2 * K * τ ^ q₁ * r₁ ^ m) := by
    refine (lintegral_dyadicHorizMax_rpow_le f (B := K * (τ / (2 : ℝ) ^ m) ^ q₁) (by positivity)
      hf_meas m fun e ↦ (hmom _ _ _ _).trans_eq ?_).trans_eq ?_
    · have hdu : |(unitDyadic m (e.1.val + 1) e.1.isLt : ℝ) * τ -
          (unitDyadic m e.1.val e.1.isLt.le : ℝ) * τ| = τ / (2 : ℝ) ^ m := by
        simp only [unitDyadic_def, Nat.cast_add, Nat.cast_one]
        rw [show ((e.1.val : ℝ) + 1) / (2 : ℝ) ^ m * τ - (e.1.val : ℝ) / (2 : ℝ) ^ m * τ =
          τ / (2 : ℝ) ^ m by ring, abs_of_pos (div_pos hτ (by positivity))]
      simp only [hdu, sub_self, abs_zero, Real.zero_rpow (by linarith : q₂ ≠ 0), add_zero]
    · congr 1; rw [div_eq_mul_inv, Real.mul_rpow hτ.le (by positivity), ← two_pow_two_mul_rpow_neg]
      ring
  have hV_bd (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (dyadicVertMax (f ω) m) ^ p ∂μ ≤
      ENNReal.ofReal (2 * K * (b - a) ^ q₂ * r₂ ^ m) := by
    refine (lintegral_dyadicVertMax_rpow_le f (B := K * ((b - a) / (2 : ℝ) ^ m) ^ q₂)
      (by positivity) hf_meas m fun e ↦ (hmom _ _ _ _).trans_eq ?_).trans_eq ?_
    · have hdv : |(a + (unitDyadic m (e.2.val + 1) e.2.isLt : ℝ) * (b - a)) -
          (a + (unitDyadic m e.2.val e.2.isLt.le : ℝ) * (b - a))| = (b - a) / (2 : ℝ) ^ m := by
        simp only [unitDyadic_def, Nat.cast_add, Nat.cast_one]
        rw [show (a + ((e.2.val : ℝ) + 1) / (2 : ℝ) ^ m * (b - a)) -
            (a + (e.2.val : ℝ) / (2 : ℝ) ^ m * (b - a)) = (b - a) / (2 : ℝ) ^ m by ring,
          abs_of_pos (div_pos hba (by positivity))]
      simp only [hdv, sub_self, abs_zero, Real.zero_rpow (by linarith : q₁ ≠ 0), zero_add]
    · congr 1; rw [div_eq_mul_inv, Real.mul_rpow hba.le (by positivity), ← two_pow_two_mul_rpow_neg]
      ring
  let SH : Ω → ℝ≥0∞ := fun ω ↦ ∑' m : ℕ, ENNReal.ofReal (dyadicHorizMax (f ω) m)
  let SV : Ω → ℝ≥0∞ := fun ω ↦ ∑' m : ℕ, ENNReal.ofReal (dyadicVertMax (f ω) m)
  have hsub : {ω | ∃ (t : Icc (0 : ℝ) τ) (v : Icc a b), η ≤ |X ω (t, v)|} ⊆
      {ω | ENNReal.ofReal (η / 2) ≤ SH ω} ∪ {ω | ENNReal.ofReal (η / 2) ≤ SV ω} := by
    intro ω ⟨t, v, htv⟩; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    let q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
      (⟨t.val / τ, div_nonneg t.property.1 hτ.le, (div_le_one hτ).mpr t.property.2⟩,
       ⟨(v.val - a) / (b - a), div_nonneg (sub_nonneg.mpr v.property.1) hba.le,
         (div_le_one hba).mpr (sub_le_sub_right v.property.2 a)⟩)
    have hφq : φ q = (t, v) := Prod.ext (Subtype.ext (by simp [φ, q, div_mul_cancel₀ _ hτ.ne']))
      (Subtype.ext (by simp [φ, q, div_mul_cancel₀ _ hba.ne']))
    have hf0 : f ω (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0 := by
      simpa only [f, φ, zero_mul, add_zero] using hzero ω
    have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |f ω (unitFloorSq N q)|) atTop
        (𝓝 (ENNReal.ofReal |X ω (t, v)|)) := by
      rw [← hφq]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((X ω).continuous.comp hφ_cont).tendsto q).comp (tendsto_unitFloorSq q)).abs
    have hbd_N (N : ℕ) : ENNReal.ofReal |f ω (unitFloorSq N q)| ≤ SH ω + SV ω := by
      have h0 := abs_sub_unitFloorSq_zero_le (f ω) N q; rw [hf0, sub_zero] at h0
      refine (ENNReal.ofReal_le_ofReal h0).trans ?_
      rw [Finset.sum_add_distrib, ENNReal.ofReal_add
        (Finset.sum_nonneg fun m _ ↦ dyadicHorizMax_nonneg _ m)
        (Finset.sum_nonneg fun m _ ↦ dyadicVertMax_nonneg _ m),
        ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ dyadicHorizMax_nonneg _ m),
        ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ dyadicVertMax_nonneg _ m)]
      exact add_le_add (sum_le_tsum _) (sum_le_tsum _)
    have hη_eq : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact absurd (((ENNReal.ofReal_le_ofReal htv).trans
      (le_of_tendsto hlim (Eventually.of_forall hbd_N))).trans_lt
      (hη_eq ▸ ENNReal.add_lt_add hnot.1 hnot.2)) (lt_irrefl _)
  have hmarkov_tail {g : ℕ → Ω → ℝ} (haem : ∀ m, AEMeasurable (g m) μ) {C₀_val : ℝ}
      (hS_bd : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (g (0 + m) ω)) ^ p ∂μ ≤ ENNReal.ofReal C₀_val) :
      μ {ω | ENNReal.ofReal (η / 2) ≤ ∑' m : ℕ, ENNReal.ofReal (g m ω)} ≤
        ENNReal.ofReal (2 ^ p * C₀_val / η ^ p) := by
    have hη2p : 0 < (η / 2) ^ p := Real.rpow_pos_of_pos (half_pos hη) p
    have hsub' : {ω | ENNReal.ofReal (η / 2) ≤ ∑' m : ℕ, ENNReal.ofReal (g m ω)} ⊆
        {ω | ENNReal.ofReal ((η / 2) ^ p) ≤ (∑' m : ℕ, ENNReal.ofReal (g (0 + m) ω)) ^ p} := by
      intro ω hω; rw [mem_ofPred_eq] at hω ⊢
      rw [← ENNReal.ofReal_rpow_of_nonneg (half_pos hη).le hp_pos.le]
      exact ENNReal.rpow_le_rpow (by simpa only [zero_add] using hω) hp_pos.le
    have haemS : AEMeasurable (fun ω ↦ (∑' m : ℕ, ENNReal.ofReal (g (0 + m) ω)) ^ p) μ :=
      (aemeasurable_of_tendsto_metrizable_ae'
        (f := fun N ω ↦ ∑ m ∈ Finset.range N, ENNReal.ofReal (g (0 + m) ω))
        (g := fun ω ↦ ∑' m : ℕ, ENNReal.ofReal (g (0 + m) ω))
        (fun N ↦ Finset.aemeasurable_fun_sum _ fun m _ ↦ (haem _).ennreal_ofReal)
        (.of_forall fun _ ↦ ENNReal.tendsto_nat_tsum _)).pow_const p
    refine (measure_mono hsub').trans <|
      ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hη2p).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr
        ((mul_meas_ge_le_lintegral₀ haemS (ENNReal.ofReal ((η / 2) ^ p))).trans_eq'
          (mul_comm _ _))).trans <| (ENNReal.div_le_div_right hS_bd _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hη2p, Real.div_rpow hη.le zero_le_two]; congr 1; field_simp
  have hSH := hmarkov_tail (fun m ↦ aemeasurable_dyadicHorizMax f hf_meas m)
    (lintegral_tsum_rpow_le_of_geom_bound hp (by positivity) hr₁0 hr₁1
      (fun m ω ↦ dyadicHorizMax_nonneg (f ω) m)
      (fun m ↦ aemeasurable_dyadicHorizMax f hf_meas m) hH_bd 0)
  have hSV := hmarkov_tail (fun m ↦ aemeasurable_dyadicVertMax f hf_meas m)
    (lintegral_tsum_rpow_le_of_geom_bound hp (by positivity) hr₂0 hr₂1
      (fun m ω ↦ dyadicVertMax_nonneg (f ω) m)
      (fun m ↦ aemeasurable_dyadicVertMax f hf_meas m) hV_bd 0)
  refine (measure_mono hsub).trans <| (measure_union_le _ _).trans <| (add_le_add hSH hSV).trans <|
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 2 ^ p * (2 * K * τ ^ q₁ / (1 - r₁ ^ p⁻¹) ^ p * r₁ ^ 0) / η ^ p =
      c₁ * K * τ ^ q₁ / η ^ p := by dsimp only [c₁]; rw [pow_zero, mul_one]; ring
  have h2 : 2 ^ p * (2 * K * (b - a) ^ q₂ / (1 - r₂ ^ p⁻¹) ^ p * r₂ ^ 0) / η ^ p =
      c₂ * K * (b - a) ^ q₂ / η ^ p := by dsimp only [c₂]; rw [pow_zero, mul_one]; ring
  rw [h1, h2, show max c₁ c₂ * K * (τ ^ q₁ + (b - a) ^ q₂) / η ^ p =
      (max c₁ c₂ * (K * τ ^ q₁) + max c₁ c₂ * (K * (b - a) ^ q₂)) / η ^ p by ring, ← add_div]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (by positivity)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (by positivity)

end QuantitativeDyadicLpTails

end ProbabilityTheory
