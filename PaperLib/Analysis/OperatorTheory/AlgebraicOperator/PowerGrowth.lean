module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.OperatorTheory.AlgebraicOperator.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Power Growth, Nilpotent-Shift Asymptotics, and Unitary Criteria for Algebraic Operators

Power boundedness of continuous linear operators, characterizations for normaloid operators,
nilpotent-shift binomial asymptotics, global operator-norm power growth estimates and local
spectral-radius convergence for algebraic operators, circle rotation density, and the unitary
characterization of algebraic operators on complex Hilbert spaces.

All results are proved under standard Lean axioms.

## Main declarations

- Power boundedness & normaloid equivalences:
  `PaperLib.ContinuousLinearMap.IsPowerBounded`,
  `PaperLib.ContinuousLinearMap.isPowerBounded_def`,
  `PaperLib.ContinuousLinearMap.isPowerBounded_iff`,
  `PaperLib.ContinuousLinearMap.isPowerBounded_iff_exists_le`,
  `PaperLib.ContinuousLinearMap.IsPowerBounded.of_norm_le_one`,
  `PaperLib.ContinuousLinearMap.IsPowerBounded.of_bddAbove_pow_apply`,
  `PaperLib.ContinuousLinearMap.IsPowerBounded.restrict`,
  `PaperLib.ContinuousLinearMap.IsNormaloid.isPowerBounded_iff_norm_le_one`,
  `PaperLib.ContinuousLinearMap.IsNormaloid.tendsto_norm_pow_apply_tfae`.
- Nilpotent-shift power asymptotics:
  `PaperLib.ContinuousLinearMap.exists_nilpotent_order_of_sub_smul_pow_apply_eq_zero`,
  `PaperLib.ContinuousLinearMap.pow_apply_eq_sum_choose_of_sub_smul_pow_apply_eq_zero`,
  `PaperLib.ContinuousLinearMap.tendsto_norm_pow_div_rpow_mul_norm_pow`,
  `PaperLib.ContinuousLinearMap.apply_eq_smul_of_sub_smul_pow_apply_eq_zero_of_bddAbove`,
  `PaperLib.ContinuousLinearMap.apply_eq_smul_of_sub_smul_pow_eq_zero_of_bddAbove`,
  `PaperLib.ContinuousLinearMap.tendsto_norm_pow_apply_rpow_of_sub_smul_pow`.
- Algebraic operator growth & local spectral radius:
  `PaperLib.ContinuousLinearMap.IsAlgebraic.exists_norm_pow_le_mul_pow_spectralRadius`,
  `PaperLib.ContinuousLinearMap.IsAlgebraic.pow_natDegree_eq_zero_of_spectralRadius_eq_zero`,
  `PaperLib.ContinuousLinearMap.IsAlgebraic.exists_tendsto_norm_pow_apply_rpow`.
- Circle rotation & unitary criteria:
  `PaperLib.Complex.closure_range_exp_nat_pow_of_irrational`,
  `PaperLib.Complex.eq_zero_of_tendsto_re_pow_mul`,
  `PaperLib.ContinuousLinearMap.closure_range_pow_smul_of_irrational`,
  `PaperLib.ContinuousLinearMap.isPowerBounded_and_isAlgebraic_iff_exists_directSum`,
  `PaperLib.ContinuousLinearMap.isUnitary_of_isAlgebraic_tfae`.
- Concrete witnesses on `WithLp 2 (ℂ × ℂ)`:
  `PaperLib.ContinuousLinearMap.isPowerBounded_reflection2Op`,
  `PaperLib.ContinuousLinearMap.not_isPowerBounded_one_add_shift2Op`,
  `PaperLib.ContinuousLinearMap.shearReflection2Op`,
  `PaperLib.ContinuousLinearMap.shearReflection2Op_apply`,
  `PaperLib.ContinuousLinearMap.isPowerBounded_shearReflection2Op`,
  `PaperLib.ContinuousLinearMap.shearReflection2Op_notMem_unitary`.

## References

- D. Cichoń, I. B. Jung, and J. Stochel, *Normality via local spectral radii*,
  J. Operator Theory **61** (2009), no. 2, 253–277, Sublemma 6.3.
- J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer-Verlag, New York, 1990.
* Zenon Jan Jablonski, Il Bong Jung, Jan Stochel, *Criteria for algebraic operators to be
  unitary*, arXiv:2404.08386 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Polynomial
open scoped InnerProductSpace ENNReal NNReal

/-! ### Section 1: Power Boundedness and Normaloid Operators -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section PowerBounded

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `T : X →L[𝕜] X` is *power bounded* if `{‖T ^ n‖ | n : ℕ}` is bounded above. -/
@[expose] def IsPowerBounded (T : X →L[𝕜] X) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ ‖T ^ n‖)

theorem isPowerBounded_def (T : X →L[𝕜] X) :
    IsPowerBounded T ↔ BddAbove (Set.range fun n : ℕ ↦ ‖T ^ n‖) :=
  Iff.rfl

theorem isPowerBounded_iff (T : X →L[𝕜] X) :
    IsPowerBounded T ↔ BddAbove (Set.range fun n : ℕ ↦ ‖T ^ n‖) :=
  Iff.rfl

theorem isPowerBounded_iff_exists_le (T : X →L[𝕜] X) :
    IsPowerBounded T ↔ ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C := by
  simp [isPowerBounded_iff, bddAbove_def]

/-- Every contraction (`‖T‖ ≤ 1`) is power bounded. -/
theorem IsPowerBounded.of_norm_le_one {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) : IsPowerBounded T := by
  rw [isPowerBounded_iff_exists_le]
  refine ⟨1, fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [pow_zero]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  · exact (norm_pow_le' T (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg T) hT)

/-- On a Banach space, uniform boundedness implies that a pointwise power-bounded operator is
power bounded. -/
theorem IsPowerBounded.of_bddAbove_pow_apply [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : ∀ x : X, BddAbove (Set.range fun n : ℕ ↦ ‖(T ^ n) x‖)) : IsPowerBounded T := by
  rw [isPowerBounded_iff_exists_le]
  refine banach_steinhaus (g := fun n : ℕ ↦ T ^ n) fun x ↦ ?_
  obtain ⟨C, hC⟩ := hT x
  exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩

/-- Power boundedness passes to invariant submodules. -/
theorem IsPowerBounded.restrict {T : X →L[𝕜] X} (hT : IsPowerBounded T) {M : Submodule 𝕜 X}
    (hM : ∀ x ∈ M, T x ∈ M) : IsPowerBounded (T.restrict hM) := by
  rw [isPowerBounded_iff_exists_le] at hT ⊢
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, fun n ↦ ?_⟩
  have hle : ‖(T.restrict hM) ^ n‖ ≤ ‖T ^ n‖ := by
    rw [← restrict_pow hM n]
    exact opNorm_le_bound _ (norm_nonneg _) fun x ↦ (T ^ n).le_opNorm (x : X)
  exact hle.trans (hC n)

/-- A normaloid operator is power bounded if and only if it is a contraction (`‖T‖ ≤ 1`). -/
theorem IsNormaloid.isPowerBounded_iff_norm_le_one {T : X →L[𝕜] X} (hT : T.IsNormaloid) :
    IsPowerBounded T ↔ ‖T‖ ≤ 1 := by
  refine ⟨fun hPB ↦ ?_, IsPowerBounded.of_norm_le_one⟩
  rw [isPowerBounded_iff_exists_le] at hPB
  obtain ⟨C, hC⟩ := hPB
  by_contra hgt
  push Not at hgt
  have hpow : Tendsto (fun n : ℕ ↦ ‖T‖ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt
  obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_atTop.mp hpow (C + 1))
  have h1 := hC (max m 1)
  rw [hT (max m 1) (le_max_right _ _)] at h1
  have h2 : C + 1 ≤ ‖T‖ ^ max m 1 := hm (max m 1) (le_max_left _ _)
  linarith

/-- For a normaloid operator on a Banach space, strong orbit norm convergence, power boundedness,
and `‖T‖ ≤ 1` are equivalent. -/
theorem IsNormaloid.tendsto_norm_pow_apply_tfae [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : T.IsNormaloid) :
    [∀ x : X, ∃ l : ℝ, Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖) atTop (nhds l),
     IsPowerBounded T, ‖T‖ ≤ 1].TFAE := by
  tfae_have 1 → 2 := fun hconv ↦ IsPowerBounded.of_bddAbove_pow_apply fun x ↦ by
    obtain ⟨l, hl⟩ := hconv x
    exact hl.bddAbove_range
  tfae_have 2 ↔ 3 := IsNormaloid.isPowerBounded_iff_norm_le_one hT
  tfae_have 3 → 1 := fun hnorm x ↦ by
    have hant : Antitone (fun n : ℕ ↦ ‖(T ^ n) x‖) := antitone_nat_of_succ_le fun n ↦ by
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖T ((T ^ n) x)‖ ≤ ‖T‖ * ‖(T ^ n) x‖ := T.le_opNorm _
        _ ≤ 1 * ‖(T ^ n) x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖(T ^ n) x‖ := one_mul _
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖(T ^ n) x‖) :=
      ⟨0, Set.forall_mem_range.mpr fun n ↦ norm_nonneg _⟩
    exact ⟨_, tendsto_atTop_ciInf hant hbdd⟩
  tfae_finish

end PowerBounded

/-! ### Section 2: Nilpotent-Shift Power Asymptotics -/

section NilpotentOrder

variable {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace X] [AddCommGroup X]
  [IsTopologicalAddGroup X] [Module 𝕜 X] [ContinuousConstSMul 𝕜 X]

private lemma sub_smul_pow_apply_eq_zero_of_le {T : X →L[𝕜] X} {z : 𝕜} {h : X} {m n : ℕ}
    (hm : ((T - z • (1 : X →L[𝕜] X)) ^ m) h = 0) (hmn : m ≤ n) :
    ((T - z • (1 : X →L[𝕜] X)) ^ n) h = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_apply_eq_comp, hm, map_zero]

/-- If `((T - z • 1) ^ i) h = 0` and `h ≠ 0`, there is a unique `d < i` with
`((T - z • 1) ^ d) h ≠ 0` and `((T - z • 1) ^ (d + 1)) h = 0`. -/
theorem exists_nilpotent_order_of_sub_smul_pow_apply_eq_zero {T : X →L[𝕜] X} {z : 𝕜} {h : X}
    {i : ℕ} (hpow : ((T - z • (1 : X →L[𝕜] X)) ^ i) h = 0) (hh : h ≠ 0) :
    ∃! d : ℕ, d < i ∧ ((T - z • (1 : X →L[𝕜] X)) ^ d) h ≠ 0 ∧
      ((T - z • (1 : X →L[𝕜] X)) ^ (d + 1)) h = 0 := by
  classical
  have hex : ∃ k : ℕ, ((T - z • (1 : X →L[𝕜] X)) ^ k) h = 0 := ⟨i, hpow⟩
  let k₀ := Nat.find hex
  have hk₀_spec : ((T - z • (1 : X →L[𝕜] X)) ^ k₀) h = 0 := Nat.find_spec hex
  have hk₀_le : k₀ ≤ i := Nat.find_min' hex hpow
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hh (by simpa [h0] using hk₀_spec)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
  have hdi : d < i := by omega
  have hd0 : ((T - z • (1 : X →L[𝕜] X)) ^ d) h ≠ 0 :=
    Nat.find_min hex (by omega : d < k₀)
  have hd1 : ((T - z • (1 : X →L[𝕜] X)) ^ (d + 1)) h = 0 := by
    rw [← Nat.succ_eq_add_one, ← hd]
    exact hk₀_spec
  refine ⟨d, ⟨hdi, hd0, hd1⟩, fun d' ⟨_, hd'0, hd'1⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hd0 (sub_smul_pow_apply_eq_zero_of_le hd'1 hlt)
  · exact hd'0 (sub_smul_pow_apply_eq_zero_of_le hd1 hgt)

/-- Binomial expansion of `(T ^ n) h` when `((T - z • 1) ^ (d + 1)) h = 0` and `d ≤ n`. -/
theorem pow_apply_eq_sum_choose_of_sub_smul_pow_apply_eq_zero {T : X →L[𝕜] X} {z : 𝕜} {h : X}
    {d n : ℕ} (hpow : ((T - z • (1 : X →L[𝕜] X)) ^ (d + 1)) h = 0) (hdn : d ≤ n) :
    (T ^ n) h = ∑ j ∈ Finset.range (d + 1),
      (Nat.choose n j : 𝕜) • z ^ (n - j) • (((T - z • (1 : X →L[𝕜] X)) ^ j) h) := by
  let N : X →L[𝕜] X := T - z • (1 : X →L[𝕜] X)
  have hT : T = N + z • (1 : X →L[𝕜] X) := by simp [N]
  have hcomm : Commute N (z • (1 : X →L[𝕜] X)) := (Commute.one_right N).smul_right z
  conv_lhs => rw [hT, hcomm.add_pow n, sum_apply]
  have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hdn)
  refine (Finset.sum_subset hsub (fun j hj hjn ↦ ?_)).symm.trans ?_
  · rw [Finset.mem_range] at hj hjn
    have h0 : (N ^ j) h = 0 := sub_smul_pow_apply_eq_zero_of_le hpow (by omega)
    have hzpow : (z • (1 : X →L[𝕜] X)) ^ (n - j) = z ^ (n - j) • (1 : X →L[𝕜] X) := by
      rw [smul_pow, one_pow]
    change ((N ^ j * (z • (1 : X →L[𝕜] X)) ^ (n - j) * (n.choose j : X →L[𝕜] X)) h) = 0
    rw [hzpow, mul_assoc]
    simp [mul_apply_eq_comp, h0]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzpow : (z • (1 : X →L[𝕜] X)) ^ (n - j) = z ^ (n - j) • (1 : X →L[𝕜] X) := by
      rw [smul_pow, one_pow]
    change ((N ^ j * (z • (1 : X →L[𝕜] X)) ^ (n - j) * (n.choose j : X →L[𝕜] X)) h) =
      (n.choose j : 𝕜) • z ^ (n - j) • ((N ^ j) h)
    rw [hzpow, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
      natCast_apply_eq_smul, map_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜 (n.choose j),
      smul_comm (z ^ (n - j)) (n.choose j : 𝕜)]

end NilpotentOrder

section NilpotentAsymptotics

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_choose_div_pow (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (Nat.choose n j : ℝ) / (n : ℝ) ^ j) atTop
      (nhds (1 / (j.factorial : ℝ))) := by
  have heq := isEquivalent_choose j
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ j / (j.factorial : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero (pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).div_const (j.factorial : ℝ)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj : (n : ℝ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega))
  change (Nat.choose n j : ℝ) / ((n : ℝ) ^ j / (j.factorial : ℝ)) / (j.factorial : ℝ) =
    (Nat.choose n j : ℝ) / (n : ℝ) ^ j
  field_simp

private lemma tendsto_const_mul_rpow_one_div {C L : ℝ} (hC : 0 < C) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ C ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ d * L)
      atTop (nhds L) := by
  have hC_rpow : Tendsto (fun n : ℕ ↦ C ^ (1 / (n : ℝ))) atTop (nhds 1) := by
    simpa [Real.rpow_zero] using
      (tendsto_const_nhds (x := C)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hC.ne')
  have hn_rpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (n : ℝ))) ^ d) atTop (nhds 1) := by
    simpa using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow d
  simpa using (hC_rpow.mul hn_rpow).mul_const L

/-- Asymptotic growth rate of `‖(T ^ n) h‖` along a nilpotent shift:
if `((T - z • 1) ^ (d + 1)) h = 0` and `z ≠ 0`, then
`‖(T ^ n) h‖ / ((n : ℝ) ^ d * ‖z‖ ^ n) → ‖((T - z • 1) ^ d) h‖ / (d! * ‖z‖ ^ d)`. -/
theorem tendsto_norm_pow_div_rpow_mul_norm_pow {T : X →L[𝕜] X} {z : 𝕜} {h : X} {d : ℕ}
    (hd1 : ((T - z • (1 : X →L[𝕜] X)) ^ (d + 1)) h = 0) (hz : z ≠ 0) :
    Tendsto (fun n : ℕ ↦ ‖(T ^ n) h‖ / ((n : ℝ) ^ d * ‖z‖ ^ n)) atTop
      (nhds (‖((T - z • (1 : X →L[𝕜] X)) ^ d) h‖ / ((d.factorial : ℝ) * ‖z‖ ^ d))) := by
  let v : ℕ → X := fun j ↦ (((T - z • (1 : X →L[𝕜] X)) ^ j) h)
  have hz_norm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hpow_div : ∀ j n, j ≤ n → ‖z‖ ^ (n - j) / ‖z‖ ^ n = 1 / ‖z‖ ^ j := fun j n hjn ↦ by
    rw [div_eq_div_iff (pow_ne_zero _ hz_norm) (pow_ne_zero _ hz_norm), one_mul,
      ← pow_add, Nat.sub_add_cancel hjn]
  have hlead : Tendsto (fun n : ℕ ↦
      ‖(Nat.choose n d : 𝕜) • z ^ (n - d) • v d‖ / ((n : ℝ) ^ d * ‖z‖ ^ n)) atTop
      (nhds (‖v d‖ / ((d.factorial : ℝ) * ‖z‖ ^ d))) := by
    have hlim := ((tendsto_choose_div_pow d).mul_const (‖v d‖ / ‖z‖ ^ d))
    rw [show (1 / (d.factorial : ℝ)) * (‖v d‖ / ‖z‖ ^ d) =
      ‖v d‖ / ((d.factorial : ℝ) * ‖z‖ ^ d) by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max d 1)] with n hn
    have hdn : d ≤ n := le_trans (le_max_left _ _) hn
    have hcast : ‖(Nat.choose n d : 𝕜)‖ = (Nat.choose n d : ℝ) := by simp
    rw [norm_smul, norm_smul, hcast, norm_pow,
      show ‖v d‖ / ‖z‖ ^ d = ‖v d‖ * (‖z‖ ^ (n - d) / ‖z‖ ^ n) by
        rw [hpow_div d n hdn]; ring]
    ring
  have hrem_j : ∀ j ∈ Finset.range d, Tendsto (fun n : ℕ ↦
      ((Nat.choose n j : ℝ) * ‖z‖ ^ (n - j) * ‖v j‖) / ((n : ℝ) ^ d * ‖z‖ ^ n)) atTop
      (nhds 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiv_pow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (d - j))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
    have h0 := ((tendsto_choose_div_pow j).mul hdiv_pow).mul_const (‖v j‖ / ‖z‖ ^ j)
    rw [mul_zero, zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (max d 1)] with n hn
    have hjn : j ≤ n := hj.le.trans (le_trans (le_max_left _ _) hn)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have _hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ‖v j‖ / ‖z‖ ^ j = ‖v j‖ * (‖z‖ ^ (n - j) / ‖z‖ ^ n) by
        rw [hpow_div j n hjn]; ring]
    rw [show (n : ℝ) ^ d = (n : ℝ) ^ j * (n : ℝ) ^ (d - j) by
        rw [← pow_add, Nat.add_sub_of_le hj.le]]
    field_simp
  have hrem_sum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range d,
      ((Nat.choose n j : ℝ) * ‖z‖ ^ (n - j) * ‖v j‖) / ((n : ℝ) ^ d * ‖z‖ ^ n)) atTop
      (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range d) hrem_j
  have hdiff : Tendsto (fun n : ℕ ↦ ‖(T ^ n) h‖ / ((n : ℝ) ^ d * ‖z‖ ^ n) -
      ‖(Nat.choose n d : 𝕜) • z ^ (n - d) • v d‖ / ((n : ℝ) ^ d * ‖z‖ ^ n)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hrem_sum
    filter_upwards [eventually_ge_atTop (max d 1)] with n hn
    have hdn : d ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hden_pos : 0 < (n : ℝ) ^ d * ‖z‖ ^ n :=
      mul_pos (pow_pos (by exact_mod_cast hn1) d) (pow_pos (norm_pos_iff.mpr hz) n)
    have hsum_eq : (T ^ n) h - (Nat.choose n d : 𝕜) • z ^ (n - d) • v d =
        ∑ j ∈ Finset.range d, (Nat.choose n j : 𝕜) • z ^ (n - j) • v j := by
      rw [pow_apply_eq_sum_choose_of_sub_smul_pow_apply_eq_zero hd1 hdn, Finset.sum_range_succ]
      abel
    have hnorm_diff : |‖(T ^ n) h‖ - ‖(Nat.choose n d : 𝕜) • z ^ (n - d) • v d‖| ≤
        ∑ j ∈ Finset.range d, (Nat.choose n j : ℝ) * ‖z‖ ^ (n - j) * ‖v j‖ := by
      calc |‖(T ^ n) h‖ - ‖(Nat.choose n d : 𝕜) • z ^ (n - d) • v d‖|
          ≤ ‖(T ^ n) h - (Nat.choose n d : 𝕜) • z ^ (n - d) • v d‖ := abs_norm_sub_norm_le _ _
        _ ≤ ∑ j ∈ Finset.range d, ‖(Nat.choose n j : 𝕜) • z ^ (n - j) • v j‖ := by
            rw [hsum_eq]; exact norm_sum_le _ _
        _ = ∑ j ∈ Finset.range d, (Nat.choose n j : ℝ) * ‖z‖ ^ (n - j) * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcast : ‖(Nat.choose n j : 𝕜)‖ = (Nat.choose n j : ℝ) := by simp
            rw [norm_smul, norm_smul, hcast, norm_pow, mul_assoc]
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hden_pos, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hnorm_diff hden_pos.le
  simpa using hdiff.add hlead

/-- If `((T - z • 1) ^ i) h = 0`, `‖z‖ = 1`, and the orbit `{‖(T ^ n) h‖}` is bounded,
then `T h = z • h`. -/
theorem apply_eq_smul_of_sub_smul_pow_apply_eq_zero_of_bddAbove {T : X →L[𝕜] X} {z : 𝕜} {h : X}
    {i : ℕ} (hpow : ((T - z • (1 : X →L[𝕜] X)) ^ i) h = 0) (hz : ‖z‖ = 1)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖(T ^ n) h‖)) : T h = z • h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  obtain ⟨d, ⟨_, hd0, hd1⟩, _⟩ :=
    exists_nilpotent_order_of_sub_smul_pow_apply_eq_zero hpow hh
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hlim := tendsto_norm_pow_div_rpow_mul_norm_pow hd1 hz0
  simp only [hz, one_pow, mul_one] at hlim
  have hd_zero : d = 0 := by
    by_contra hd_ne
    obtain ⟨C, hC⟩ := hbdd
    have hzero_lim : Tendsto (fun n : ℕ ↦ ‖(T ^ n) h‖ / (n : ℝ) ^ d) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (norm_nonneg _)
        (pow_nonneg (Nat.cast_nonneg n) d)) ?_
        (tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop hd_ne).comp tendsto_natCast_atTop_atTop) :
          Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ d) atTop (nhds 0))
      filter_upwards [eventually_ge_atTop 1] with n _
      exact div_le_div_of_nonneg_right (hC ⟨n, rfl⟩) (pow_nonneg (Nat.cast_nonneg n) d)
    have heq : ‖((T - z • (1 : X →L[𝕜] X)) ^ d) h‖ / (d.factorial : ℝ) = 0 :=
      tendsto_nhds_unique hlim hzero_lim
    have hpos : 0 < ‖((T - z • (1 : X →L[𝕜] X)) ^ d) h‖ / (d.factorial : ℝ) :=
      div_pos (norm_pos_iff.mpr hd0) (Nat.cast_pos.mpr (Nat.factorial_pos d))
    linarith
  rw [hd_zero, zero_add, pow_one, sub_apply, smul_apply, one_apply_eq_self] at hd1
  exact sub_eq_zero.mp hd1

/-- If `(T - z • 1) ^ i = 0`, `‖z‖ = 1`, and the orbit `{‖(T ^ n) h‖}` is bounded,
then `T h = z • h`. -/
theorem apply_eq_smul_of_sub_smul_pow_eq_zero_of_bddAbove {T : X →L[𝕜] X} {z : 𝕜} {h : X}
    {i : ℕ} (hpow : (T - z • (1 : X →L[𝕜] X)) ^ i = 0) (hz : ‖z‖ = 1)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖(T ^ n) h‖)) : T h = z • h :=
  apply_eq_smul_of_sub_smul_pow_apply_eq_zero_of_bddAbove (i := i)
    (by rw [hpow, zero_apply]) hz hbdd

/-- If `((T - z • 1) ^ d) h ≠ 0`, `((T - z • 1) ^ (d + 1)) h = 0`, and `z ≠ 0`, then
`‖(T ^ n) h‖ ^ (1 / (n : ℝ)) → ‖z‖`. -/
theorem tendsto_norm_pow_apply_rpow_of_sub_smul_pow {T : X →L[𝕜] X} {z : 𝕜} {h : X} {d : ℕ}
    (hd0 : ((T - z • (1 : X →L[𝕜] X)) ^ d) h ≠ 0)
    (hd1 : ((T - z • (1 : X →L[𝕜] X)) ^ (d + 1)) h = 0) (hz : z ≠ 0) :
    Tendsto (fun n : ℕ ↦ ‖(T ^ n) h‖ ^ (1 / (n : ℝ))) atTop (nhds ‖z‖) := by
  let L : ℝ := ‖((T - z • (1 : X →L[𝕜] X)) ^ d) h‖ / ((d.factorial : ℝ) * ‖z‖ ^ d)
  have hL : 0 < L := div_pos (norm_pos_iff.mpr hd0)
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (pow_pos (norm_pos_iff.mpr hz) d))
  let c : ℕ → ℝ := fun n ↦ ‖(T ^ n) h‖ / ((n : ℝ) ^ d * ‖z‖ ^ n)
  have hc_lim : Tendsto c atTop (nhds L) := tendsto_norm_pow_div_rpow_mul_norm_pow hd1 hz
  have hprod : Tendsto (fun n : ℕ ↦
      (c n) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ d * ‖z‖) atTop (nhds ‖z‖) := by
    have hc_rpow : Tendsto (fun n : ℕ ↦ (c n) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
      simpa [Real.rpow_zero] using hc_lim.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hL.ne')
    have hn_rpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (n : ℝ))) ^ d) atTop (nhds 1) := by
      simpa using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow d
    simpa using (hc_rpow.mul hn_rpow).mul_const ‖z‖
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcn_nonneg : 0 ≤ c n := div_nonneg (norm_nonneg _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) d) (pow_nonneg (norm_nonneg z) n))
  have hnorm_eq : ‖(T ^ n) h‖ = c n * (n : ℝ) ^ d * ‖z‖ ^ n := by
    dsimp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero d hn_pos.ne')
      (pow_ne_zero n (norm_ne_zero_iff.mpr hz)))]
  rw [hnorm_eq, Real.mul_rpow (mul_nonneg hcn_nonneg (pow_nonneg hn_pos.le d))
    (pow_nonneg (norm_nonneg z) n), Real.mul_rpow hcn_nonneg (pow_nonneg hn_pos.le d)]
  congr 1
  · congr 1
    rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_pos.le, mul_comm (d : ℝ),
      Real.rpow_mul hn_pos.le, Real.rpow_natCast]
  · rw [← Real.rpow_natCast ‖z‖ n, ← Real.rpow_mul (norm_nonneg z),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]

end NilpotentAsymptotics

/-! ### Section 3: Global and Local Growth of Algebraic Operators -/

section AlgebraicGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma directSum_pow_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_sub : ι → Submodule ℂ E} (hInt : DirectSum.IsInternal H_sub) (T : E →L[ℂ] E)
    (hinv : ∀ z : ι, ∀ x ∈ H_sub z, T x ∈ H_sub z) (x : E) :
    ∃ hx : ∀ z : ι, H_sub z,
      x = ∑ z : ι, (hx z : E) ∧
      ∀ n : ℕ, (T ^ n) x = ∑ z : ι, (((T.restrict (hinv z)) ^ n) (hx z) : E) := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap H_sub) hInt
  let hx : ∀ z : ι, H_sub z := fun z ↦ (e.symm x) z
  have hx_sum : x = ∑ z : ι, (hx z : E) := by
    have he : DirectSum.coeLinearMap H_sub (e.symm x) = x := e.apply_symm_apply x
    conv_lhs => rw [← he, ← DirectSum.sum_univ_of (e.symm x), map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    exact DirectSum.coeLinearMap_of H_sub z (hx z)
  refine ⟨hx, hx_sum, fun n ↦ ?_⟩
  conv_lhs => rw [hx_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpow := _root_.ContinuousLinearMap.restrict_pow (hinv z) n
  exact congrArg (fun f : H_sub z →L[ℂ] H_sub z ↦ (f (hx z) : E)) hpow

private lemma nilpotent_block_pow_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Tz : V →L[ℂ] V) (z : ℂ) (d deg : ℕ) (r : ℝ) (hr_pos : 0 < r) (hz_le : ‖z‖ ≤ r)
    (hd_le : d ≤ deg) (hnilp : (Tz - z • (1 : V →L[ℂ] V)) ^ d = 0) :
    ∃ αz : ℝ, 0 < αz ∧ ∀ n : ℕ, 1 ≤ n → ‖Tz ^ n‖ ≤ αz * (n : ℝ) ^ (deg - 1) * r ^ n := by
  by_cases hz0 : z = 0
  · have hTz_pow : Tz ^ d = 0 := by simpa [hz0] using hnilp
    let fin_set := Finset.Ico 1 d
    let α₀ : ℝ := 1 + ∑ n ∈ fin_set, ‖Tz ^ n‖ / ((n : ℝ) ^ (deg - 1) * r ^ n)
    refine ⟨α₀, by positivity, fun n hn ↦ ?_⟩
    by_cases hnd : d ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnd
      rw [add_comm, pow_add, hTz_pow, mul_zero, norm_zero]
      positivity
    · push Not at hnd
      have hden_pos : 0 < (n : ℝ) ^ (deg - 1) * r ^ n :=
        mul_pos (pow_pos (by exact_mod_cast hn) _) (pow_pos hr_pos _)
      have hle_sum : ‖Tz ^ n‖ / ((n : ℝ) ^ (deg - 1) * r ^ n) ≤ α₀ := by
        have h1 : ‖Tz ^ n‖ / ((n : ℝ) ^ (deg - 1) * r ^ n) ≤
            ∑ m ∈ fin_set, ‖Tz ^ m‖ / ((m : ℝ) ^ (deg - 1) * r ^ m) :=
          Finset.single_le_sum
            (f := fun m : ℕ ↦ ‖Tz ^ m‖ / ((m : ℝ) ^ (deg - 1) * r ^ m))
            (fun m _ ↦ div_nonneg (norm_nonneg _) (mul_nonneg
              (pow_nonneg (Nat.cast_nonneg m) _) (pow_nonneg hr_pos.le _)))
            (Finset.mem_Ico.mpr ⟨hn, hnd⟩)
        linarith
      simpa only [mul_assoc] using (div_le_iff₀ hden_pos).mp hle_sum
  · let Nz : V →L[ℂ] V := Tz - z • 1
    have hcomm : Commute Nz (z • (1 : V →L[ℂ] V)) := (Commute.one_right Nz).smul_right z
    have hTz_eq : Tz = Nz + z • (1 : V →L[ℂ] V) := by simp [Nz]
    let α_tail : ℝ := ∑ j ∈ Finset.range d, ‖Nz ^ j‖ * (‖z‖⁻¹ ^ j)
    let fin_set := Finset.Ico 1 (d - 1)
    let α₀ : ℝ := 1 + α_tail + ∑ n ∈ fin_set, ‖Tz ^ n‖ / ((n : ℝ) ^ (deg - 1) * r ^ n)
    have htail_nn : 0 ≤ α_tail :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
    have hsum_nn : 0 ≤ ∑ m ∈ fin_set, ‖Tz ^ m‖ / ((m : ℝ) ^ (deg - 1) * r ^ m) :=
      Finset.sum_nonneg fun m _ ↦ div_nonneg (norm_nonneg _) (mul_nonneg
        (pow_nonneg (Nat.cast_nonneg m) _) (pow_nonneg hr_pos.le _))
    refine ⟨α₀, by linarith, fun n hn ↦ ?_⟩
    by_cases hnd : d - 1 ≤ n
    · have hbinom : Tz ^ n = ∑ j ∈ Finset.range d,
          (Nat.choose n j : ℂ) • z ^ (n - j) • Nz ^ j := by
        rw [hTz_eq, hcomm.add_pow n]
        refine (Finset.sum_subset (Finset.range_mono (show d ≤ n + 1 by omega))
          (fun j hj hjn ↦ ?_)).symm.trans ?_
        · rw [Finset.mem_range] at hj hjn
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ j)
          rw [add_comm, pow_add, hnilp, mul_zero, zero_mul, zero_mul]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hzpow : (z • (1 : V →L[ℂ] V)) ^ (n - j) = z ^ (n - j) • (1 : V →L[ℂ] V) := by
            rw [smul_pow, one_pow]
          rw [hzpow, mul_assoc]
          ext x
          rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
            natCast_apply_eq_smul, map_smul, map_nsmul, smul_apply, smul_apply,
            ← Nat.cast_smul_eq_nsmul ℂ (n.choose j), smul_comm (z ^ (n - j)) (n.choose j : ℂ)]
      have hnorm_sum : ‖Tz ^ n‖ ≤ α_tail * (n : ℝ) ^ (deg - 1) * r ^ n := by
        rw [hbinom]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hjn : j ≤ n := by omega
        have hj_deg : j ≤ deg - 1 :=
          Nat.le_trans (Nat.le_pred_of_lt hj) (Nat.sub_le_sub_right hd_le 1)
        have hchoose : ‖(Nat.choose n j : ℂ)‖ ≤ (n : ℝ) ^ (deg - 1) := by
          have hc1 : ‖(Nat.choose n j : ℂ)‖ = (Nat.choose n j : ℝ) := by simp
          rw [hc1]
          have hchoose_le : (Nat.choose n j : ℝ) ≤ (n : ℝ) ^ j := by
            exact_mod_cast Nat.choose_le_pow n j
          exact hchoose_le.trans (pow_le_pow_right₀ (by exact_mod_cast hn) hj_deg)
        have hpow_z : ‖z ^ (n - j)‖ ≤ ‖z‖⁻¹ ^ j * r ^ n := by
          rw [norm_pow]
          have hzn : ‖z‖ ^ (n - j) = ‖z‖⁻¹ ^ j * ‖z‖ ^ n := by
            rw [inv_pow, inv_mul_eq_div, eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hz0)),
              ← pow_add, Nat.sub_add_cancel hjn]
          rw [hzn]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le n) (by positivity)
        calc ‖(Nat.choose n j : ℂ) • z ^ (n - j) • Nz ^ j‖
            ≤ ‖(Nat.choose n j : ℂ)‖ * ‖z ^ (n - j)‖ * ‖Nz ^ j‖ := by
              rw [norm_smul, norm_smul, mul_assoc]
          _ ≤ (n : ℝ) ^ (deg - 1) * (‖z‖⁻¹ ^ j * r ^ n) * ‖Nz ^ j‖ := by gcongr
          _ = ‖Nz ^ j‖ * ‖z‖⁻¹ ^ j * (n : ℝ) ^ (deg - 1) * r ^ n := by ring
      exact hnorm_sum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith) (pow_nonneg (Nat.cast_nonneg n) _)) (pow_nonneg hr_pos.le n))
    · push Not at hnd
      have hden_pos : 0 < (n : ℝ) ^ (deg - 1) * r ^ n :=
        mul_pos (pow_pos (by exact_mod_cast hn) _) (pow_pos hr_pos _)
      have hle_sum : ‖Tz ^ n‖ / ((n : ℝ) ^ (deg - 1) * r ^ n) ≤ α₀ := by
        have h1 : ‖Tz ^ n‖ / ((n : ℝ) ^ (deg - 1) * r ^ n) ≤
            ∑ m ∈ fin_set, ‖Tz ^ m‖ / ((m : ℝ) ^ (deg - 1) * r ^ m) :=
          Finset.single_le_sum
            (f := fun m : ℕ ↦ ‖Tz ^ m‖ / ((m : ℝ) ^ (deg - 1) * r ^ m))
            (fun m _ ↦ div_nonneg (norm_nonneg _) (mul_nonneg
              (pow_nonneg (Nat.cast_nonneg m) _) (pow_nonneg hr_pos.le _)))
            (Finset.mem_Ico.mpr ⟨hn, hnd⟩)
        linarith
      simpa only [mul_assoc] using (div_le_iff₀ hden_pos).mp hle_sum

variable [CompleteSpace E]

/-- For an algebraic operator `T : E →L[ℂ] E` on a complex Banach space with positive spectral
radius `r := (spectralRadius ℂ T).toReal > 0`, there exists `α > 0` such that
`‖T ^ n‖ ≤ α * n ^ ((minpoly ℂ T).natDegree - 1) * r ^ n` for all `n ≥ 1`. -/
theorem IsAlgebraic.exists_norm_pow_le_mul_pow_spectralRadius {T : E →L[ℂ] E}
    (hT : IsAlgebraic ℂ T) (hr_pos : 0 < (spectralRadius ℂ T).toReal) :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      ‖T ^ n‖ ≤ α * (n : ℝ) ^ ((minpoly ℂ T).natDegree - 1) *
        (spectralRadius ℂ T).toReal ^ n := by
  have : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    rw [show T = 0 from Subsingleton.elim _ _, spectralRadius_zero, ENNReal.toReal_zero]
      at hr_pos
    exact lt_irrefl 0 hr_pos
  obtain ⟨_, hSne, hsum, _, hcl_ne, hInt, hinv, hnilp, hspec, _, c, hcpos, hbd⟩ :=
    IsAlgebraic.minpoly_decomposition hT
  set S := (minpoly ℂ T).roots.toFinset
  set mult := (minpoly ℂ T).rootMultiplicity
  set H_sub : S → Submodule ℂ E :=
    fun z ↦ LinearMap.ker (((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val))
  set r : ℝ := (spectralRadius ℂ T).toReal
  set deg : ℕ := (minpoly ℂ T).natDegree
  have hr_fin : spectralRadius ℂ T ≠ ⊤ :=
    ne_top_of_le_ne_top eNorm_ne_top (spectralRadius_le_eNorm ℂ T)
  have hblock : ∀ z : S, ∃ αz : ℝ, 0 < αz ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(T.restrict (hinv z)) ^ n‖ ≤ αz * (n : ℝ) ^ (deg - 1) * r ^ n := fun z ↦ by
    have : CompleteSpace (H_sub z) := (hcl_ne z).1.completeSpace_coe
    have hz_le : ‖z.val‖ ≤ r := by
      have hle : (‖z.val‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) z.val
          (hspec ▸ z.property)
      simpa [r] using ENNReal.toReal_mono hr_fin hle
    have hd_le : mult z.val ≤ deg := by
      rw [← hsum]
      exact Finset.single_le_sum (fun w _ ↦ Nat.zero_le (mult w)) z.property
    exact nilpotent_block_pow_bound (T.restrict (hinv z)) z.val (mult z.val) deg r hr_pos hz_le
      hd_le (hnilp z)
  choose αz hαz_pos hαz_le using hblock
  let α : ℝ := ∑ z : S, αz z * c
  have hα_pos : 0 < α := by
    obtain ⟨z₀, hz₀⟩ := hSne
    have hterm : 0 < αz ⟨z₀, hz₀⟩ * c := mul_pos (hαz_pos ⟨z₀, hz₀⟩) hcpos
    have hle := Finset.single_le_sum (f := fun z : S ↦ αz z * c)
      (fun z _ ↦ mul_nonneg (hαz_pos z).le hcpos.le) (Finset.mem_univ ⟨z₀, hz₀⟩)
    linarith
  refine ⟨α, hα_pos, fun n hn ↦ opNorm_le_bound _ (mul_nonneg (mul_nonneg hα_pos.le
    (pow_nonneg (Nat.cast_nonneg n) _)) (pow_nonneg hr_pos.le n)) fun x ↦ ?_⟩
  obtain ⟨hx, hx_sum, hTnx⟩ := directSum_pow_decomp hInt T hinv x
  rw [hTnx n]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z : S, ‖(((T.restrict (hinv z)) ^ n) (hx z) : E)‖
      ≤ ∑ z : S, αz z * (n : ℝ) ^ (deg - 1) * r ^ n * ‖(hx z : E)‖ := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        exact ((T.restrict (hinv z) ^ n).le_opNorm (hx z)).trans
          (mul_le_mul_of_nonneg_right (hαz_le z n hn) (norm_nonneg _))
    _ ≤ ∑ z : S, αz z * (n : ℝ) ^ (deg - 1) * r ^ n * (c * ‖x‖) := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [← hx_sum] using hbd hx z) (mul_nonneg (mul_nonneg (hαz_pos z).le
            (pow_nonneg (Nat.cast_nonneg n) _)) (pow_nonneg hr_pos.le n))
    _ = α * (n : ℝ) ^ (deg - 1) * r ^ n * ‖x‖ := by
        simp only [α, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- An algebraic operator with spectral radius `0` on a nontrivial complex Banach space is
nilpotent of order at most `(minpoly ℂ T).natDegree`. -/
theorem IsAlgebraic.pow_natDegree_eq_zero_of_spectralRadius_eq_zero [Nontrivial E]
    {T : E →L[ℂ] E} (hT : IsAlgebraic ℂ T) (hsr : spectralRadius ℂ T = 0) :
    T ^ (minpoly ℂ T).natDegree = 0 := by
  obtain ⟨_, hSne, _, _, _, _, _, _, hspec, _, _⟩ := IsAlgebraic.minpoly_decomposition hT
  set S := (minpoly ℂ T).roots.toFinset
  have hS_sub : S ⊆ {0} := fun z hz ↦ by
    have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) z (hspec ▸ hz)
    rw [hsr, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero] at hle
    exact Finset.mem_singleton.mpr hle
  have hS_eq : S = {0} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hSne, fun z hz ↦
      Finset.mem_singleton.mp (hS_sub hz)⟩
  have hint := isAlgebraic_iff_isIntegral.mp hT
  have hp_splits : (minpoly ℂ T).Splits := IsAlgClosed.splits (minpoly ℂ T)
  have hroots : (minpoly ℂ T).roots = Multiset.replicate (minpoly ℂ T).natDegree 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨hp_splits.natDegree_eq_card_roots.symm, fun z hz ↦ ?_⟩
    rw [← Finset.mem_singleton, ← hS_eq]
    exact Multiset.mem_toFinset.mpr hz
  have hp_eq : minpoly ℂ T = X ^ (minpoly ℂ T).natDegree := by
    have heq := hp_splits.eq_prod_roots_of_monic (minpoly.monic hint)
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate, C_0, sub_zero] at heq
    exact heq
  have haev := minpoly.aeval ℂ T
  rw [hp_eq, map_pow, aeval_X] at haev
  exact haev

/-- Local spectral radius existence: for any algebraic operator `T : E →L[ℂ] E` on a complex
Banach space and any `h : E`, the sequence `‖(T ^ n) h‖ ^ (1 / n)` converges to a nonnegative
limit `L`. -/
theorem IsAlgebraic.exists_tendsto_norm_pow_apply_rpow {T : E →L[ℂ] E} (hT : IsAlgebraic ℂ T)
    (h : E) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n : ℕ ↦ ‖(T ^ n) h‖ ^ (1 / (n : ℝ))) atTop (nhds L) := by
  by_cases hsub : Subsingleton E
  · have hh : h = 0 := Subsingleton.elim h 0
    refine ⟨0, le_rfl, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hh, map_zero, norm_zero, one_div,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨_, _, _, _, _, hInt, hinv, hnilp, _, _, c, hcpos, hbd⟩ :=
      IsAlgebraic.minpoly_decomposition hT
    set S := (minpoly ℂ T).roots.toFinset
    set mult := (minpoly ℂ T).rootMultiplicity
    set H_sub : S → Submodule ℂ E :=
      fun z ↦ LinearMap.ker (((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val))
    obtain ⟨hx, _, hTnh⟩ := directSum_pow_decomp hInt T hinv h
    classical
    let S₀ : Finset S := Finset.univ.filter fun z : S ↦ z.val ≠ 0 ∧ hx z ≠ 0
    by_cases hS₀ : S₀.Nonempty
    · let L : ℝ := S₀.sup' hS₀ fun z ↦ ‖z.val‖
      obtain ⟨zmax, hzmax_mem, hzmax_eq⟩ := Finset.exists_mem_eq_sup' hS₀ fun z ↦ ‖z.val‖
      have hzmax_ne : zmax.val ≠ 0 := (Finset.mem_filter.mp hzmax_mem).2.1
      have hxmax_ne : hx zmax ≠ 0 := (Finset.mem_filter.mp hzmax_mem).2.2
      have hL_pos : 0 < L := by
        dsimp only [L]
        rw [hzmax_eq]
        exact norm_pos_iff.mpr hzmax_ne
      have hpow_zmax : ((T.restrict (hinv zmax) - zmax.val • 1) ^ (mult zmax.val)) (hx zmax) =
          0 := by
        rw [hnilp zmax, zero_apply]
      obtain ⟨dmax, ⟨_, hdmax0, hdmax1⟩, _⟩ :=
        exists_nilpotent_order_of_sub_smul_pow_apply_eq_zero hpow_zmax hxmax_ne
      have hzmax_lim : Tendsto (fun n : ℕ ↦
          ‖((T.restrict (hinv zmax)) ^ n) (hx zmax)‖ ^ (1 / (n : ℝ))) atTop (nhds L) := by
        rw [show L = ‖zmax.val‖ from hzmax_eq]
        exact tendsto_norm_pow_apply_rpow_of_sub_smul_pow hdmax0 hdmax1 hzmax_ne
      have hlow_lim : Tendsto (fun n : ℕ ↦
          (c⁻¹) ^ (1 / (n : ℝ)) *
            ‖((T.restrict (hinv zmax)) ^ n) (hx zmax)‖ ^ (1 / (n : ℝ))) atTop (nhds L) := by
        have hc_inv : Tendsto (fun n : ℕ ↦ (c⁻¹) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
          simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c⁻¹)).rpow
            tendsto_one_div_atTop_nhds_zero_nat (Or.inl (inv_ne_zero hcpos.ne'))
        simpa using hc_inv.mul hzmax_lim
      have hterm_ub : ∀ z : S, ∃ Cz : ℝ, 0 < Cz ∧ ∃ Nz : ℕ, ∀ n ≥ Nz,
          ‖((T.restrict (hinv z)) ^ n) (hx z)‖ ≤ Cz * (n : ℝ) ^ (mult z.val) * L ^ n := by
        intro z
        by_cases hzS₀ : z ∈ S₀
        · have hz_ne : z.val ≠ 0 := (Finset.mem_filter.mp hzS₀).2.1
          have hxz_ne : hx z ≠ 0 := (Finset.mem_filter.mp hzS₀).2.2
          have hpow_z : ((T.restrict (hinv z) - z.val • 1) ^ (mult z.val)) (hx z) = 0 := by
            rw [hnilp z, zero_apply]
          obtain ⟨dz, ⟨hdz_lt, _, hdz1⟩, _⟩ :=
            exists_nilpotent_order_of_sub_smul_pow_apply_eq_zero hpow_z hxz_ne
          have hlim := tendsto_norm_pow_div_rpow_mul_norm_pow hdz1 hz_ne
          set Lz := ‖((T.restrict (hinv z) - z.val • 1) ^ dz) (hx z)‖ /
            ((dz.factorial : ℝ) * ‖z.val‖ ^ dz)
          obtain ⟨Nz, hNz⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (lt_add_one Lz)))
          refine ⟨Lz + 1, by positivity, max Nz 1, fun n hn ↦ ?_⟩
          have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
          have hden_pos : 0 < (n : ℝ) ^ dz * ‖z.val‖ ^ n :=
            mul_pos (pow_pos (by exact_mod_cast hn1) _) (pow_pos (norm_pos_iff.mpr hz_ne) _)
          have h1 : ‖((T.restrict (hinv z)) ^ n) (hx z)‖ ≤ (Lz + 1) * (n : ℝ) ^ dz * ‖z.val‖ ^ n :=
            by linarith [(div_lt_iff₀ hden_pos).mp (hNz n (le_trans (le_max_left _ _) hn))]
          have hz_le_L : ‖z.val‖ ≤ L := Finset.le_sup' (fun w : S ↦ ‖w.val‖) hzS₀
          exact h1.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn1) hdz_lt.le)
              (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hz_le_L n)
            (by positivity) (by positivity))
        · rw [Finset.mem_filter] at hzS₀
          push Not at hzS₀
          have hor : z.val = 0 ∨ hx z = 0 := by
            by_cases hz0 : z.val = 0
            · exact Or.inl hz0
            · exact Or.inr (hzS₀ (Finset.mem_univ z) hz0)
          refine ⟨1, one_pos, mult z.val, fun n hn ↦ ?_⟩
          have hzero : ((T.restrict (hinv z)) ^ n) (hx z) = 0 := by
            rcases hor with hz0 | hxz0
            · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
              have hTz : (T.restrict (hinv z)) ^ (mult z.val) = 0 := by
                have h : (T.restrict (hinv z) - z.val • 1) ^ (mult z.val) = 0 := hnilp z
                have hzsmul : z.val • (1 : H_sub z →L[ℂ] H_sub z) = 0 := by
                  rw [hz0]; ext y; simp
                rwa [hzsmul, sub_zero] at h
              rw [add_comm, pow_add, hTz, mul_zero, zero_apply]
            · rw [hxz0, map_zero]
          rw [hzero, norm_zero]
          positivity
      choose Cz hCz_pos Nz hNz using hterm_ub
      let deg_max : ℕ := Finset.univ.sup fun z : S ↦ mult z.val
      let Ctot : ℝ := ∑ z : S, Cz z
      have hCtot_pos : 0 < Ctot := by
        have hle := Finset.single_le_sum (f := Cz) (fun z _ ↦ (hCz_pos z).le)
          (Finset.mem_univ zmax)
        linarith [hCz_pos zmax]
      refine ⟨L, hL_pos.le, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim
        (tendsto_const_mul_rpow_one_div hCtot_pos deg_max) ?_ ?_⟩
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hproj : ‖((T.restrict (hinv zmax)) ^ n) (hx zmax)‖ ≤ c * ‖(T ^ n) h‖ := by
          rw [hTnh n]
          exact hbd (fun z ↦ ((T.restrict (hinv z)) ^ n) (hx z)) zmax
        have hle1 : c⁻¹ * ‖((T.restrict (hinv zmax)) ^ n) (hx zmax)‖ ≤ ‖(T ^ n) h‖ := by
          rw [inv_mul_le_iff₀ hcpos]; exact hproj
        have hrpow := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hcpos.le) (norm_nonneg _))
          hle1 (one_div_nonneg.mpr hn_pos.le)
        rwa [Real.mul_rpow (inv_nonneg.mpr hcpos.le) (norm_nonneg _)] at hrpow
      · filter_upwards [eventually_ge_atTop (max 1 (Finset.univ.sup Nz))] with n hn
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hsum_le : ‖(T ^ n) h‖ ≤ Ctot * (n : ℝ) ^ deg_max * L ^ n := by
          rw [hTnh n]
          refine (norm_sum_le _ _).trans ?_
          simp only [Ctot, Finset.sum_mul]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have h1 := hNz z n ((Finset.le_sup (Finset.mem_univ z)).trans
            (le_trans (le_max_right _ _) hn))
          have hdegz : mult z.val ≤ deg_max :=
            Finset.le_sup (f := fun w : S ↦ mult w.val) (Finset.mem_univ z)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn1) hdegz)
              (hCz_pos z).le) (pow_nonneg hL_pos.le n))
        refine (Real.rpow_le_rpow (norm_nonneg _) hsum_le
          (one_div_nonneg.mpr hn_pos.le)).trans_eq ?_
        rw [Real.mul_rpow (mul_nonneg hCtot_pos.le (pow_nonneg hn_pos.le deg_max))
          (pow_nonneg hL_pos.le n), Real.mul_rpow hCtot_pos.le (pow_nonneg hn_pos.le deg_max),
          ← Real.rpow_natCast (n : ℝ) deg_max, ← Real.rpow_mul hn_pos.le, mul_comm (deg_max : ℝ),
          Real.rpow_mul hn_pos.le, Real.rpow_natCast, ← Real.rpow_natCast L n,
          ← Real.rpow_mul hL_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS₀
      have hor : ∀ z : S, z.val = 0 ∨ hx z = 0 := fun z ↦ by
        have hz_not : z ∉ S₀ := hS₀ ▸ Finset.notMem_empty z
        rw [Finset.mem_filter] at hz_not; push Not at hz_not
        by_cases hz0 : z.val = 0
        · exact Or.inl hz0
        · exact Or.inr (hz_not (Finset.mem_univ z) hz0)
      refine ⟨0, le_rfl, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (Finset.univ.sup fun z : S ↦ mult z.val))]
        with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hTn0 : (T ^ n) h = 0 := by
        rw [hTnh n]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have hnz : mult z.val ≤ n := (Finset.le_sup (f := fun w : S ↦ mult w.val)
          (Finset.mem_univ z)).trans (le_trans (le_max_right _ _) hn)
        rcases hor z with hz0 | hxz0
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnz
          have hTz : (T.restrict (hinv z)) ^ (mult z.val) = 0 := by
            have h : (T.restrict (hinv z) - z.val • 1) ^ (mult z.val) = 0 := hnilp z
            have hzsmul : z.val • (1 : H_sub z →L[ℂ] H_sub z) = 0 := by
              rw [hz0]; ext y; simp
            rwa [hzsmul, sub_zero] at h
          rw [add_comm, pow_add, hTz, mul_zero, zero_apply, ZeroMemClass.coe_zero]
        · rw [hxz0, map_zero, ZeroMemClass.coe_zero]
      rw [hTn0, norm_zero, one_div,
        Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

end AlgebraicGrowth

end PaperLib.ContinuousLinearMap

/-! ### Section 4: Circle Rotation Density and Unitary Criteria -/

namespace PaperLib.Complex

/-- For an irrational angle `θ : ℝ`, the nonnegative integer powers of `exp (2π i θ)` are dense
in the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem closure_range_exp_nat_pow_of_irrational {θ : ℝ} (hθ : Irrational θ) :
    closure (Set.range fun n : ℕ ↦ (_root_.Complex.exp (2 * Real.pi * _root_.Complex.I * θ)) ^ n) =
      Metric.sphere (0 : ℂ) 1 := by
  let g : Circle := AddCircle.toCircle (θ : UnitAddCircle)
  have hg_coe : (g : ℂ) = _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * θ) := by
    simp only [g, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    congr 1; push_cast; ring
  let K : Set Circle := closure (Set.range fun n : ℕ ↦ g ^ n)
  have hdense_z : DenseRange (fun k : ℤ ↦ g ^ k) := by
    have h1 : DenseRange (fun k : ℤ ↦ k • (θ : UnitAddCircle)) :=
      AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hθ)
    have h2 := ((AddCircle.homeomorphCircle one_ne_zero).surjective.denseRange).comp h1
      (AddCircle.homeomorphCircle one_ne_zero).continuous
    have heq : ((AddCircle.homeomorphCircle one_ne_zero) ∘ fun k : ℤ ↦ k • (θ : UnitAddCircle)) =
        fun k : ℤ ↦ g ^ k := by
      ext k
      simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, g]
    exact heq ▸ h2
  have hg_inv_mem : g⁻¹ ∈ K := by
    obtain ⟨y, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq (fun n : ℕ ↦ g ^ n)
    have hdiff_lim : Tendsto (fun k : ℕ ↦ g ^ (φ (k + 1) - φ k) * g⁻¹) atTop (nhds g⁻¹) := by
      have h1 := (((hφ_lim.comp (tendsto_add_atTop_nat 1)).mul hφ_lim.inv).mul_const g⁻¹)
      rw [mul_inv_cancel, one_mul] at h1
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      have hle : φ k ≤ φ (k + 1) := (hφ_mono (Nat.lt_add_one k)).le
      congr 1
      exact mul_inv_eq_iff_eq_mul.mpr (by rw [← pow_add, Nat.sub_add_cancel hle])
    refine isClosed_closure.mem_of_tendsto hdiff_lim (Eventually.of_forall fun k ↦ ?_)
    have hpos : 1 ≤ φ (k + 1) - φ k := by have := hφ_mono (Nat.lt_add_one k); omega
    refine subset_closure ⟨φ (k + 1) - φ k - 1, ?_⟩
    exact eq_mul_inv_iff_mul_eq.mpr (by rw [← pow_succ, Nat.sub_add_cancel hpos])
  have hmul_mem : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K := fun x hx y hy ↦ by
    have h_nat : ∀ n : ℕ, ∀ w ∈ K, g ^ n * w ∈ K := fun n w hw ↦ by
      have hsub : (fun w : Circle ↦ g ^ n * w) '' Set.range (fun m : ℕ ↦ g ^ m) ⊆ K := by
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        exact subset_closure ⟨n + m, pow_add g n m⟩
      exact closure_minimal hsub isClosed_closure
        (image_closure_subset_closure_image (continuous_const.mul continuous_id) ⟨w, hw, rfl⟩)
    have hsub : (fun x : Circle ↦ x * y) '' Set.range (fun n : ℕ ↦ g ^ n) ⊆ K := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact h_nat n y hy
    exact closure_minimal hsub isClosed_closure
      (image_closure_subset_closure_image (continuous_id.mul continuous_const) ⟨x, hx, rfl⟩)
  have hK_univ : K = Set.univ := by
    have hz_mem : ∀ k : ℤ, g ^ k ∈ K := fun k ↦ by
      cases k with
      | ofNat n => exact subset_closure ⟨n, by simp⟩
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow]
        induction n with
        | zero => simpa using hg_inv_mem
        | succ m ih => rw [pow_succ]; exact hmul_mem _ ih _ hg_inv_mem
    rw [← Set.univ_subset_iff, ← hdense_z.closure_eq]
    exact closure_minimal (Set.range_subset_iff.mpr hz_mem) isClosed_closure
  have himg_eq : ((↑) : Circle → ℂ) '' Set.range (fun n : ℕ ↦ g ^ n) =
      Set.range fun n : ℕ ↦ (_root_.Complex.exp (2 * Real.pi * _root_.Complex.I * θ)) ^ n := by
    ext w
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, by rw [← hn, Circle.coe_pow, hg_coe]⟩,
      fun ⟨n, hn⟩ ↦ ⟨g ^ n, ⟨n, rfl⟩, by rw [Circle.coe_pow, hg_coe, hn]⟩⟩
  rw [← himg_eq]
  refine le_antisymm (closure_minimal
      (fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property) Metric.isClosed_sphere) ?_
  intro w hw
  have hcK : ((⟨w, hw⟩ : Submonoid.unitSphere ℂ) : Circle) ∈ K := hK_univ ▸ Set.mem_univ _
  have himg : w ∈ ((↑) : Circle → ℂ) '' K := ⟨⟨w, hw⟩, hcK, rfl⟩
  exact image_closure_subset_closure_image continuous_subtypeVal himg

/-- If `w : ℂ` satisfies `‖w‖ = 1`, `w ≠ 1`, `w ≠ -1`, and `(w ^ n * b).re` converges as
`n → ∞`, then `b = 0`. -/
theorem eq_zero_of_tendsto_re_pow_mul {w b : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hwneg : w ≠ -1)
    (hconv : ∃ l : ℝ, Tendsto (fun n : ℕ ↦ (w ^ n * b).re) atTop (nhds l)) : b = 0 := by
  by_contra hb
  obtain ⟨l, hl⟩ := hconv
  by_cases hfin : ∃ m : ℕ, 1 ≤ m ∧ w ^ m = 1
  · obtain ⟨m, hm1, hm⟩ := hfin
    have hconst : ∀ j : ℕ, (w ^ j * b).re = l := fun j ↦ by
      have hsub : Tendsto (fun n : ℕ ↦ (w ^ (m * n + j) * b).re) atTop (nhds l) :=
        hl.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by
          have := Nat.le_mul_of_pos_left n hm1; omega⟩)
      have hconst_seq : (fun n : ℕ ↦ (w ^ (m * n + j) * b).re) = fun _ ↦ (w ^ j * b).re := by
        ext n; rw [pow_add, pow_mul, hm, one_pow, one_mul]
      rw [hconst_seq] at hsub
      exact tendsto_const_nhds_iff.mp hsub
    have him_sq : ∀ u : ℂ, u.re = b.re → ‖u‖ = ‖b‖ → u = b ∨ u = starRingEnd ℂ b := by
      intro u hur hun
      have hsq : u.im ^ 2 = b.im ^ 2 := by
        have h1 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
          rw [← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply]; ring
        have h2 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
          rw [← _root_.Complex.normSq_eq_norm_sq, _root_.Complex.normSq_apply]; ring
        linarith [congrArg (· ^ 2) hur, congrArg (· ^ 2) hun]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with him | him
      · exact Or.inl (_root_.Complex.ext hur him)
      · exact Or.inr (_root_.Complex.ext hur (by simpa using him))
    have hre1 : (w * b).re = b.re := by simpa using (hconst 1).trans (hconst 0).symm
    have hre2 : (w ^ 2 * b).re = b.re := by simpa using (hconst 2).trans (hconst 0).symm
    rcases him_sq (w * b) hre1 (by rw [norm_mul, hw, one_mul]) with hw_eq | hw_conj
    · exact hw1 (mul_right_cancel₀ hb (by simpa using hw_eq))
    · rcases him_sq (w ^ 2 * b) hre2 (by rw [norm_mul, norm_pow, hw, one_pow, one_mul])
        with hw2_eq | hw2_conj
      · have hw2 : w ^ 2 = 1 := mul_right_cancel₀ hb (by simpa using hw2_eq)
        have hfac : (w - 1) * (w + 1) = 0 := by linear_combination hw2
        rcases mul_eq_zero.mp hfac with h_sub | h_add
        · exact hw1 (sub_eq_zero.mp h_sub)
        · exact hwneg (eq_neg_of_add_eq_zero_left h_add)
      · have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
        exact hw1 (mul_right_cancel₀ hw0 (mul_right_cancel₀ hb
          (by simpa [sq, mul_assoc] using hw2_conj.trans hw_conj.symm)))
  · push Not at hfin
    let θ : ℝ := _root_.Complex.arg w / (2 * Real.pi)
    have hexp_w : _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * θ) = w := by
      have harg : (2 * Real.pi * θ : ℝ) = _root_.Complex.arg w :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      rw [show (2 * Real.pi * _root_.Complex.I * θ : ℂ) =
          ((_root_.Complex.arg w : ℝ) : ℂ) * _root_.Complex.I by
        rw [← harg]; push_cast; ring]
      exact congrArg Subtype.val (Circle.exp_arg ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩)
    have hθ_irr : Irrational θ := by
      rintro ⟨q, hq⟩
      have hpow_one : w ^ q.den = 1 := by
        rw [← hexp_w, ← Complex.exp_natCast_mul]
        have hq_real : (q.den : ℝ) * θ = (q.num : ℤ) := by
          rw [← hq, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]
        have hq_c : (q.den : ℂ) * (θ : ℂ) = (q.num : ℤ) := by exact_mod_cast hq_real
        rw [show (q.den : ℂ) * (2 * Real.pi * _root_.Complex.I * θ) =
            (q.num : ℤ) * (2 * Real.pi * _root_.Complex.I) by
          calc (q.den : ℂ) * (2 * Real.pi * _root_.Complex.I * θ)
              = ((q.den : ℂ) * θ) * (2 * Real.pi * _root_.Complex.I) := by ring
            _ = _ := by rw [hq_c], _root_.Complex.exp_int_mul_two_pi_mul_I]
      exact hfin q.den q.pos hpow_one
    have hcl0 : closure (Set.range fun n : ℕ ↦ w ^ n) = Metric.sphere (0 : ℂ) 1 := by
      simpa [hexp_w] using closure_range_exp_nat_pow_of_irrational hθ_irr
    have hcl_shift : ∀ N : ℕ,
        closure (Set.range fun m : ℕ ↦ w ^ (m + N)) = Metric.sphere (0 : ℂ) 1 := fun N ↦ by
      let mulN : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (w ^ N)
        (pow_ne_zero N (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)))
      have himg_range : mulN '' Set.range (fun n : ℕ ↦ w ^ n) =
          Set.range (fun m : ℕ ↦ w ^ (m + N)) := by
        ext z; simp only [mulN, Homeomorph.coe_mulLeft₀, Set.mem_image, Set.mem_range]
        exact ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, by rw [pow_add, mul_comm (w ^ n), hz]⟩,
          fun ⟨m, hm⟩ ↦ ⟨w ^ m, ⟨m, rfl⟩, by rw [← hm, pow_add, mul_comm (w ^ N)]⟩⟩
      have himg_sphere : mulN '' Metric.sphere (0 : ℂ) 1 = Metric.sphere (0 : ℂ) 1 := by
        ext z; simp only [mulN, Homeomorph.coe_mulLeft₀, Set.mem_image, Metric.mem_sphere,
          dist_zero_right]
        refine ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ by rw [norm_mul, norm_pow, hw, one_pow, one_mul, hu],
          fun hz ↦ ⟨(w ^ N)⁻¹ * z, by rw [norm_mul, norm_inv, norm_pow, hw, one_pow, inv_one,
            one_mul, hz], by simp [pow_ne_zero N (norm_ne_zero_iff.mp (hw ▸ one_ne_zero))]⟩⟩
      rw [← himg_range, ← mulN.image_closure, hcl0, himg_sphere]
    have hconst_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) 1, (u * b).re = l := fun u hu ↦ by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have hcont : Continuous (fun z : ℂ ↦ (z * b).re) :=
        _root_.Complex.continuous_re.comp (continuous_id.mul continuous_const)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp (hcont.continuousAt (x := u)) (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (ε / 2) (half_pos hε)
      obtain ⟨_, ⟨m, rfl⟩, hm_dist⟩ :=
        Metric.mem_closure_iff.mp ((hcl_shift N).symm ▸ hu) δ hδ_pos
      have h1 : dist (u * b).re ((w ^ (m + N) * b).re) < ε / 2 := by
        simpa [dist_comm] using hδ (dist_comm u (w ^ (m + N)) ▸ hm_dist)
      have h2 : dist ((w ^ (m + N) * b).re) l < ε / 2 := hN (m + N) (Nat.le_add_left N m)
      have htri := (dist_triangle (u * b).re ((w ^ (m + N) * b).re) l).trans_lt
        (add_lt_add h1 h2)
      rw [add_halves] at htri
      exact htri.le
    let u₁ : ℂ := starRingEnd ℂ b / (‖b‖ : ℂ)
    have hu₁ : u₁ ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_div, RCLike.norm_conj, _root_.Complex.norm_real,
        Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hb)]
    have hre_u₁ : (u₁ * b).re = ‖b‖ := by
      have hmul : u₁ * b = (‖b‖ : ℂ) := by
        dsimp only [u₁]
        rw [div_mul_eq_mul_div, _root_.Complex.conj_mul', ← _root_.Complex.ofReal_pow, sq,
          _root_.Complex.ofReal_mul,
          mul_div_cancel_left₀ _ (_root_.Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))]
      rw [hmul, _root_.Complex.ofReal_re]
    have hre_u₂ : (-u₁ * b).re = -‖b‖ := by rw [neg_mul, _root_.Complex.neg_re, hre_u₁]
    have hnorm_b : ‖b‖ = 0 := by
      linarith [hconst_sphere u₁ hu₁, hconst_sphere (-u₁) (by simpa using hu₁)]
    exact hb (norm_eq_zero.mp hnorm_b)

end PaperLib.Complex

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section CircleAndUnitary

/-- For an irrational angle `θ : ℝ` and scalar operator `T = exp (2π i θ) • 1`, the closure of
every forward orbit `{ (T ^ n) h | n : ℕ }` equals the circle `{ w • h | ‖w‖ = 1 }`. -/
theorem closure_range_pow_smul_of_irrational {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {θ : ℝ} (hθ : Irrational θ) (h : E) :
    closure (Set.range fun n : ℕ ↦
        ((_root_.Complex.exp (2 * Real.pi * _root_.Complex.I * θ) • (1 : E →L[ℂ] E)) ^ n) h) =
      (fun w : ℂ ↦ w • h) '' Metric.sphere (0 : ℂ) 1 := by
  let z : ℂ := _root_.Complex.exp (2 * Real.pi * _root_.Complex.I * θ)
  let f : ℂ → E := fun w ↦ w • h
  have hf_cont : Continuous f := continuous_id.smul continuous_const
  have himg : Set.range (fun n : ℕ ↦ ((z • (1 : E →L[ℂ] E)) ^ n) h) =
      f '' Set.range (fun n : ℕ ↦ z ^ n) := by
    ext x
    simp only [Set.mem_range, Set.mem_image, f]
    exact ⟨fun ⟨n, hn⟩ ↦
        ⟨z ^ n, ⟨n, rfl⟩, hn ▸ by rw [smul_pow, one_pow, smul_apply, one_apply_eq_self]⟩,
      fun ⟨w, ⟨n, hn⟩, hwx⟩ ↦
        ⟨n, by rw [smul_pow, one_pow, smul_apply, one_apply_eq_self, hn, hwx]⟩⟩
  rw [himg]
  have hcl_eq : closure (f '' Set.range (fun n : ℕ ↦ z ^ n)) =
      f '' closure (Set.range (fun n : ℕ ↦ z ^ n)) := by
    refine le_antisymm ?_ (image_closure_subset_closure_image hf_cont)
    refine closure_minimal (Set.image_mono subset_closure) ?_
    rw [PaperLib.Complex.closure_range_exp_nat_pow_of_irrational hθ]
    exact ((isCompact_sphere (0 : ℂ) 1).image hf_cont).isClosed
  rw [hcl_eq, PaperLib.Complex.closure_range_exp_nat_pow_of_irrational hθ]

/-- A bounded operator `T` on a nontrivial complex Banach space is power bounded, algebraic, and
has spectrum inside the unit circle if and only if the space splits as a finite closed internal
direct sum of nonzero subspaces on each of which `T` acts as scalar multiplication by a distinct
unimodular complex number. -/
theorem isPowerBounded_and_isAlgebraic_iff_exists_directSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) :
    (IsPowerBounded T ∧ IsAlgebraic ℂ T ∧ spectrum ℂ T ⊆ Metric.sphere (0 : ℂ) 1) ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (H_sub : Fin m → Submodule ℂ E) (z : Fin m → ℂ),
        Function.Injective z ∧
        (∀ k, IsClosed (H_sub k : Set E)) ∧
        (∀ k, H_sub k ≠ ⊥) ∧
        DirectSum.IsInternal H_sub ∧
        (∀ k, ∀ h ∈ H_sub k, T h = z k • h) ∧
        Set.range z ⊆ Metric.sphere (0 : ℂ) 1 := by
  constructor
  · rintro ⟨hPB, hAlg, hSpec⟩
    obtain ⟨m, hm, i, _, z, hz_inj, H_sub, hcl, hne, hInt, hinv, hnilp, hspec_eq, _, _⟩ :=
      (isAlgebraic_iff_exists_directSum T).mp hAlg
    have hrange : Set.range z ⊆ Metric.sphere (0 : ℂ) 1 := hspec_eq ▸ hSpec
    refine ⟨m, hm, H_sub, z, hz_inj, hcl, hne, hInt, fun k h hh ↦ ?_, hrange⟩
    have hz_norm : ‖z k‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hrange (Set.mem_range_self k))
    have hbdd_k : BddAbove (Set.range fun n : ℕ ↦ ‖((T.restrict (hinv k)) ^ n) ⟨h, hh⟩‖) := by
      obtain ⟨C, hC⟩ := (isPowerBounded_iff_exists_le T).mp hPB
      refine ⟨C * ‖h‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
      have hcoe : (((T.restrict (hinv k) ^ n) ⟨h, hh⟩ : H_sub k) : E) = (T ^ n) h :=
        congrArg (fun f : H_sub k →L[ℂ] H_sub k ↦ (f ⟨h, hh⟩ : E))
          (_root_.ContinuousLinearMap.restrict_pow (hinv k) n).symm
      rw [← Submodule.norm_coe, hcoe]
      exact ((T ^ n).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg h))
    exact congrArg Subtype.val
      (apply_eq_smul_of_sub_smul_pow_eq_zero_of_bddAbove (hnilp k) hz_norm hbdd_k)
  · rintro ⟨m, hm, H_sub, z, hz_inj, hcl, hne, hInt, hact, hrange⟩
    have hinv : ∀ k, ∀ x ∈ H_sub k, T x ∈ H_sub k := fun k x hx ↦ by
      rw [hact k x hx]; exact (H_sub k).smul_mem (z k) hx
    have hnilp : ∀ k, T.restrict (hinv k) - z k • 1 = 0 := fun k ↦ by
      ext ⟨x, hx⟩; simp [hact k x hx]
    have hspec_k : ∀ k, spectrum ℂ (T.restrict (hinv k)) = {z k} := fun k ↦ by
      have : CompleteSpace (H_sub k) := (hcl k).completeSpace_coe
      have : Nontrivial (H_sub k) := Submodule.nontrivial_iff_ne_bot.mpr (hne k)
      exact spectrum_eq_singleton_of_sub_algebraMap_pow_eq_zero (a := T.restrict (hinv k))
        (z := z k) (i := 1) le_rfl (by
          rw [pow_one, Algebra.algebraMap_eq_smul_one]
          exact hnilp k)
    have hspec : spectrum ℂ T = Set.range z := by
      rw [spectrum_eq_iUnion_spectrum_restrict_of_isInternal hcl hInt T hinv]
      ext w; simp [hspec_k]
    obtain ⟨c, hcpos, hbd⟩ := bounded_projections_of_isInternal_closed H_sub hcl hInt
    have hAlg : IsAlgebraic ℂ T := by
      rw [isAlgebraic_iff_exists_directSum]
      exact ⟨m, hm, fun _ ↦ 1, fun _ ↦ le_rfl, z, hz_inj, H_sub, hcl, hne, hInt, hinv,
        fun k ↦ by simpa using hnilp k, hspec, hspec_k, c, hcpos, hbd⟩
    have hPB : IsPowerBounded T := by
      rw [isPowerBounded_iff_exists_le]
      refine ⟨(m : ℝ) * c, fun n ↦ opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg m) hcpos.le)
        fun x ↦ ?_⟩
      obtain ⟨hx, hx_sum, _⟩ := directSum_pow_decomp hInt T hinv x
      have hpow_k : ∀ k : Fin m, (T ^ n) (hx k : E) = (z k) ^ n • (hx k : E) := fun k ↦ by
        induction n with
        | zero => simp
        | succ d ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
            hact k _ (hx k).property, smul_smul, ← pow_succ]
      have hTn : (T ^ n) x = ∑ k : Fin m, (z k) ^ n • (hx k : E) := by
        conv_lhs => rw [hx_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hpow_k k
      rw [hTn]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : Fin m, ‖(z k) ^ n • (hx k : E)‖ ≤ c * ‖x‖ := fun k ↦ by
        have hzk : ‖z k‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (hrange (Set.mem_range_self k))
        rw [norm_smul, norm_pow, hzk, one_pow, one_mul]
        simpa [← hx_sum] using hbd hx k
      calc ∑ k : Fin m, ‖(z k) ^ n • (hx k : E)‖ ≤ ∑ _k : Fin m, c * ‖x‖ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (m : ℝ) * c * ‖x‖ := by simp [mul_assoc]
    exact ⟨hPB, hAlg, hspec.symm ▸ hrange⟩

private lemma norm_sum_sq_of_pairwise_inner_eq_zero {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (f : ι → H)
    (hperp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        hperp a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hadd : ‖f a + ∑ i ∈ s, f i‖ ^ 2 = ‖f a‖ ^ 2 + ‖∑ i ∈ s, f i‖ ^ 2 := by
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ s, f i) horth
    rw [hadd, ih fun i hi j hj hij ↦
      hperp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- **Unitary criterion for algebraic Hilbert-space operators**: if `T : H →L[ℂ] H` is algebraic
with `spectrum ℂ T ⊆ Metric.sphere 0 1` on a nontrivial complex Hilbert space, then `T` is
unitary iff `T` is normaloid iff `‖T‖ ≤ 1` iff `‖T‖ = 1` iff `‖(T ^ n) h‖` converges for every
`h : H`. -/
theorem isUnitary_of_isAlgebraic_tfae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H)
    (hAlg : IsAlgebraic ℂ T) (hSpec : spectrum ℂ T ⊆ Metric.sphere (0 : ℂ) 1) :
    [T ∈ unitary (H →L[ℂ] H), T.IsNormaloid, ‖T‖ ≤ 1, ‖T‖ = 1,
      ∀ h : H, ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun n : ℕ ↦ ‖(T ^ n) h‖) atTop (nhds l)].TFAE := by
  tfae_have 1 → 2 := fun hu ↦ by
    have hNorm : IsStarNormal T := by
      have hum := Unitary.mem_iff.mp hu
      exact ⟨hum.1.trans hum.2.symm⟩
    exact (hNorm.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid
  tfae_have 2 → 4 := fun hN ↦ by
    have hsr : (spectralRadius ℂ T).toReal = ‖T‖ :=
      (isNormaloid_iff_spectralRadius_toReal_eq_norm T).mp hN
    obtain ⟨μ, hμ_spec, hμ_sr⟩ := spectrum.exists_eNorm_eq_spectralRadius T
    have hμ_norm : ‖μ‖ = 1 := mem_sphere_zero_iff_norm.mp (hSpec hμ_spec)
    have hsr_one : spectralRadius ℂ T = 1 := by
      rw [← hμ_sr, eNorm_eq_nnNorm]
      have hnn : ‖μ‖₊ = 1 := NNReal.coe_injective (by simpa using hμ_norm)
      rw [hnn, ENNReal.coe_one]
    rw [← hsr, hsr_one, ENNReal.toReal_one]
  tfae_have 4 → 3 := le_of_eq
  tfae_have 3 → 5 := fun hnorm h ↦ by
    have hant : Antitone (fun n : ℕ ↦ ‖(T ^ n) h‖) := antitone_nat_of_succ_le fun n ↦ by
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖T ((T ^ n) h)‖ ≤ ‖T‖ * ‖(T ^ n) h‖ := T.le_opNorm _
        _ ≤ 1 * ‖(T ^ n) h‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖(T ^ n) h‖ := one_mul _
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖(T ^ n) h‖) :=
      ⟨0, Set.forall_mem_range.mpr fun n ↦ norm_nonneg _⟩
    exact ⟨⨅ n : ℕ, ‖(T ^ n) h‖, le_ciInf fun n ↦ norm_nonneg _, tendsto_atTop_ciInf hant hbdd⟩
  tfae_have 5 → 1 := fun hconv ↦ by
    have hPB : IsPowerBounded T := IsPowerBounded.of_bddAbove_pow_apply fun x ↦ by
      obtain ⟨l, _, hl⟩ := hconv x
      exact hl.bddAbove_range
    obtain ⟨m, _, H_sub, z, hz_inj, _, _, hInt, hact, hrange⟩ :=
      (isPowerBounded_and_isAlgebraic_iff_exists_directSum T).mp ⟨hPB, hAlg, hSpec⟩
    have horth : ∀ k l : Fin m, k ≠ l → ∀ x ∈ H_sub k, ∀ y ∈ H_sub l, ⟪x, y⟫_ℂ = 0 := by
      intro k l hkl x hx y hy
      have hzk_norm : ‖z k‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hrange (Set.mem_range_self k))
      have hzl_norm : ‖z l‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hrange (Set.mem_range_self l))
      let w : ℂ := starRingEnd ℂ (z k) * z l
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_mul, RCLike.norm_conj, hzk_norm, hzl_norm, mul_one]
      have hw1 : w ≠ 1 := by
        intro hw
        have h1 : z k * w = z k := by rw [hw, mul_one]
        have h2 : z k * w = z l := by
          dsimp only [w]
          rw [← mul_assoc, mul_comm (z k), _root_.Complex.conj_mul',
            ← _root_.Complex.ofReal_pow, hzk_norm, one_pow, _root_.Complex.ofReal_one, one_mul]
        exact hkl (hz_inj (h1.symm.trans h2))
      have hpow_act : ∀ (j : Fin m) (u : H) (_ : u ∈ H_sub j) (n : ℕ),
          (T ^ n) u = (z j) ^ n • u := fun j u hu n ↦ by
        induction n with
        | zero => simp
        | succ d ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
            hact j u hu, smul_smul, ← pow_succ]
      have hre_conv : ∀ u ∈ H_sub k,
          ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (w ^ n * ⟪u, y⟫_ℂ).re) atTop (nhds L) := fun u hu ↦ by
        obtain ⟨L, _, hL⟩ := hconv (u + y)
        have hid : ∀ n : ℕ, ‖(T ^ n) (u + y)‖ ^ 2 =
            ‖u‖ ^ 2 + 2 * (w ^ n * ⟪u, y⟫_ℂ).re + ‖y‖ ^ 2 := fun n ↦ by
          rw [map_add, hpow_act k u hu n, hpow_act l y hy n]
          have hnorm_sum := norm_add_sq (𝕜 := ℂ) ((z k) ^ n • u) ((z l) ^ n • y)
          have hnu : ‖(z k) ^ n • u‖ = ‖u‖ := by
            rw [norm_smul, norm_pow, hzk_norm, one_pow, one_mul]
          have hny : ‖(z l) ^ n • y‖ = ‖y‖ := by
            rw [norm_smul, norm_pow, hzl_norm, one_pow, one_mul]
          have hinn : ⟪(z k) ^ n • u, (z l) ^ n • y⟫_ℂ = w ^ n * ⟪u, y⟫_ℂ := by
            rw [inner_smul_left, inner_smul_right]
            change starRingEnd ℂ ((z k) ^ n) * ((z l) ^ n * ⟪u, y⟫_ℂ) = _
            rw [map_pow, ← mul_assoc, ← mul_pow]
          rw [hnu, hny, hinn] at hnorm_sum
          simpa only [RCLike.re_to_complex] using hnorm_sum
        refine ⟨(L ^ 2 - ‖u‖ ^ 2 - ‖y‖ ^ 2) / 2, ?_⟩
        refine (((hL.pow 2).sub_const _).sub_const _).div_const 2 |>.congr fun n ↦ ?_
        rw [hid n]; ring
      by_cases hwneg : w = -1
      · have hre0 : ∀ u ∈ H_sub k, (⟪u, y⟫_ℂ).re = 0 := fun u hu ↦ by
          obtain ⟨L, hL⟩ := hre_conv u hu
          have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
            tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
          have h2n1 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
            tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
          have hev := hL.comp h2n
          have hodd := hL.comp h2n1
          have hev_eq : (fun n : ℕ ↦ (w ^ (2 * n) * ⟪u, y⟫_ℂ).re) = fun _ ↦ (⟪u, y⟫_ℂ).re := by
            ext n; rw [hwneg, pow_mul, neg_one_sq, one_pow, one_mul]
          have hodd_eq : (fun n : ℕ ↦ (w ^ (2 * n + 1) * ⟪u, y⟫_ℂ).re) =
              fun _ ↦ -(⟪u, y⟫_ℂ).re := by
            ext n; rw [hwneg, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul,
              _root_.Complex.neg_re]
          dsimp only [Function.comp_def] at hev hodd
          rw [hev_eq] at hev; rw [hodd_eq] at hodd
          linarith [tendsto_const_nhds_iff.mp hev, tendsto_const_nhds_iff.mp hodd]
        have him0 : (⟪x, y⟫_ℂ).im = 0 := by
          have hI := hre0 (_root_.Complex.I • x) ((H_sub k).smul_mem _root_.Complex.I hx)
          rw [inner_smul_left] at hI
          simpa using hI
        exact _root_.Complex.ext (hre0 x hx) him0
      · exact PaperLib.Complex.eq_zero_of_tendsto_re_pow_mul hw_norm hw1 hwneg (hre_conv x hx)
    have hisom : ∀ x : H, ‖T x‖ = ‖x‖ := fun x ↦ by
      have hinv : ∀ k, ∀ u ∈ H_sub k, T u ∈ H_sub k := fun k u hu ↦ by
        rw [hact k u hu]; exact (H_sub k).smul_mem (z k) hu
      obtain ⟨hx, hx_sum, _⟩ := directSum_pow_decomp hInt T hinv x
      have hTx_sum : T x = ∑ k : Fin m, z k • (hx k : H) := by
        conv_lhs => rw [hx_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hact k _ (hx k).property
      have hx_sq : ‖x‖ ^ 2 = ∑ k : Fin m, ‖(hx k : H)‖ ^ 2 := by
        conv_lhs => rw [hx_sum]
        exact norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ (fun k ↦ (hx k : H))
          fun i _ j _ hij ↦ horth i j hij _ (hx i).property _ (hx j).property
      have hTx_sq : ‖T x‖ ^ 2 = ∑ k : Fin m, ‖(hx k : H)‖ ^ 2 := by
        conv_lhs => rw [hTx_sum]
        have hperp' : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j →
            ⟪z i • (hx i : H), z j • (hx j : H)⟫_ℂ = 0 := fun i _ j _ hij ↦ by
          rw [inner_smul_left, inner_smul_right, horth i j hij _ (hx i).property _ (hx j).property,
            mul_zero, mul_zero]
        rw [norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ (fun k ↦ z k • (hx k : H)) hperp']
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hzk : ‖z k‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (hrange (Set.mem_range_self k))
        rw [norm_smul, hzk, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hTx_sq.trans hx_sq.symm)
    have hunit : IsUnit T := by
      have h0 : (0 : ℂ) ∉ spectrum ℂ T := fun h0_mem ↦ by
        have hnorm0 : ‖(0 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (hSpec h0_mem)
        simp at hnorm0
      rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, not_not] at h0
      exact h0
    let f : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap, hisom⟩
    refine IsUnit.mem_unitary_of_star_mul_self hunit ?_
    rw [star_eq_adjoint]
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    change ⟪T.adjoint (T x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [adjoint_inner_left]
    exact f.inner_map_map x y
  tfae_finish

end CircleAndUnitary

section Witnesses

/-- `reflection2Op` is power bounded on `WithLp 2 (ℂ × ℂ)`. -/
theorem isPowerBounded_reflection2Op : IsPowerBounded reflection2Op := by
  have hnorm : ‖reflection2Op‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [reflection2Op_apply]
  exact IsPowerBounded.of_norm_le_one hnorm

/-- `1 + shift2Op` is algebraic with spectrum `{1} ⊆ Metric.sphere 0 1`, yet it is not power
bounded. -/
theorem not_isPowerBounded_one_add_shift2Op : ¬ IsPowerBounded (1 + shift2Op) := by
  intro hPB
  let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
  have hpow : ((1 + shift2Op - (1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) ^ 2) =
      0 := by
    simpa [one_smul] using shift2Op_sq
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖((1 + shift2Op) ^ n) e2‖) := by
    obtain ⟨C, hC⟩ := (isPowerBounded_iff_exists_le _).mp hPB
    exact ⟨C * ‖e2‖, Set.forall_mem_range.mpr fun n ↦
      (((1 + shift2Op) ^ n).le_opNorm e2).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))⟩
  have hfix := apply_eq_smul_of_sub_smul_pow_eq_zero_of_bddAbove hpow norm_one hbdd
  have hzero : shift2Op e2 = 0 := by
    have h1 : (1 + shift2Op) e2 = e2 + shift2Op e2 := rfl
    rw [one_smul, h1] at hfix
    exact add_eq_left.mp hfix
  have hfst := congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) hzero
  simp [e2] at hfst

/-- The 2D shear reflection `(z₁, z₂) ↦ (z₁ + z₂, -z₂)` on `WithLp 2 (ℂ × ℂ)`, a non-unitary
power-bounded algebraic involution with spectrum `{1, -1}`. -/
@[expose] noncomputable def shearReflection2Op :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).1 + (WithLp.ofLp x).2, -(WithLp.ofLp x).2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp; ring) (by simp; ring))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp; ring) (by simp)) }

@[simp]
theorem shearReflection2Op_apply (x : WithLp 2 (ℂ × ℂ)) :
    shearReflection2Op x =
      WithLp.toLp 2 ((WithLp.ofLp x).1 + (WithLp.ofLp x).2, -(WithLp.ofLp x).2) :=
  rfl

private lemma shearReflection2Op_sq : shearReflection2Op ^ 2 = 1 := by
  ext x
  exact WithLp.ofLp_injective 2 (Prod.ext
    (by change ((WithLp.ofLp (shearReflection2Op (shearReflection2Op x))).1) = _; simp)
    (by change ((WithLp.ofLp (shearReflection2Op (shearReflection2Op x))).2) = _; simp))

/-- `shearReflection2Op` is power bounded despite having non-orthogonal eigenspaces. -/
theorem isPowerBounded_shearReflection2Op : IsPowerBounded shearReflection2Op := by
  rw [isPowerBounded_iff_exists_le]
  refine ⟨max ‖(1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))‖ ‖shearReflection2Op‖, fun n ↦ ?_⟩
  have hpow : shearReflection2Op ^ n = 1 ∨ shearReflection2Op ^ n = shearReflection2Op := by
    induction n with
    | zero => exact Or.inl (pow_zero _)
    | succ k ih =>
      rcases ih with hk | hk
      · exact Or.inr (by rw [pow_succ', hk, mul_one])
      · exact Or.inl (by rw [pow_succ', hk, ← sq, shearReflection2Op_sq])
  rcases hpow with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- `shearReflection2Op` is algebraic with spectrum contained in `Metric.sphere 0 1`, yet is
not unitary. -/
theorem shearReflection2Op_notMem_unitary :
    IsAlgebraic ℂ shearReflection2Op ∧
      spectrum ℂ shearReflection2Op ⊆ Metric.sphere (0 : ℂ) 1 ∧
      shearReflection2Op ∉ unitary (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) := by
  have haev : Polynomial.aeval shearReflection2Op ((X : ℂ[X]) ^ 2 - 1) = 0 := by
    simp [shearReflection2Op_sq]
  have hAlg : IsAlgebraic ℂ shearReflection2Op := ⟨X ^ 2 - 1, by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0, haev⟩
  have hSpec : spectrum ℂ shearReflection2Op ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    have hmem : eval μ ((X : ℂ[X]) ^ 2 - 1) ∈
        spectrum ℂ (Polynomial.aeval shearReflection2Op ((X : ℂ[X]) ^ 2 - 1)) :=
      spectrum.subset_polynomial_aeval shearReflection2Op _ ⟨μ, hμ, rfl⟩
    rw [haev, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_zero] at hmem
    have hev : eval μ ((X : ℂ[X]) ^ 2 - 1) = 0 := by
      by_contra hne
      exact hmem ((Units.map (Algebra.ofId ℂ _).toRingHom.toMonoidHom (Units.mk0 _ hne)).isUnit)
    have hsq : μ ^ 2 = 1 := sub_eq_zero.mp (by simpa using hev)
    rw [Metric.mem_sphere, dist_zero_right]
    have hnorm_sq : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg μ]
  refine ⟨hAlg, hSpec, fun hu ↦ ?_⟩
  let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
  have hnorm_e2 : ‖e2‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [e2]
  have hnorm_Te2 : ‖shearReflection2Op e2‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [e2]
    norm_num
  have hsq_eq : ‖shearReflection2Op e2‖ ^ 2 = ‖e2‖ ^ 2 := by
    have hstar : star shearReflection2Op * shearReflection2Op = 1 := (Unitary.mem_iff.mp hu).1
    have hinner : ⟪shearReflection2Op e2, shearReflection2Op e2⟫_ℂ = ⟪e2, e2⟫_ℂ := by
      rw [← adjoint_inner_left, ← star_eq_adjoint]
      exact congrArg (fun f : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦ ⟪f e2, e2⟫_ℂ) hstar
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  linarith

end Witnesses

end PaperLib.ContinuousLinearMap
