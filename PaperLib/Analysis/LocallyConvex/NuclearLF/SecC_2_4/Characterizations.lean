/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.InjectiveTensor
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Weak

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Factorization

/-!
# Nuclear Operator Characterizations, Grothendieck's `π = ε` Converse, and Nuclearity TFAE

This module establishes the core operator-ideal and locally convex characterizations of nuclear
operators and nuclear locally convex spaces:

## Main declarations

1. **Banach-space nuclear operator characterizations**:
   - `ContinuousLinearMap.mem_nuclearOperators_iff_exists_tendsto_zero_hasSum`: nuclear operators
     are precisely series `x ↦ ∑ n, a n • f n x • y n` with `∑ ‖a n‖ < ∞` and null sequences
     `f n → 0`, `y n → 0`.
   - `ContinuousLinearMap.mem_nuclearOperators_of_finiteDimensional_range`: every continuous
     finite-rank operator is nuclear.
   - `ContinuousLinearMap.precomp_mem_nuclearOperators`: the continuous dual transpose `T*` of a
     nuclear operator is nuclear.
2. **2-summing to Hilbert–Schmidt and 3-step nuclear factorization**:
   - `ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_of_mem_absolutelySummingOperators_two` and
     `ContinuousLinearMap.isHilbertSchmidt_of_mem_absolutelySummingOperators_two`: every
     2-summing operator between complete inner product spaces is Hilbert–Schmidt.
   - `ContinuousLinearMap.comp_comp_mem_nuclearOperators_of_mem_absolutelySummingOperators_two`:
     the product of three 2-summing operators between Banach spaces is nuclear (via Pietsch
     factorization through Hilbert subspaces of `L²(ν)` and Hilbert–Schmidt composition into
     trace-class operators).
   - `IsNuclearSpace.of_forall_exists_absolutelySumming_two`: local 2-summing linking maps imply
     nuclearity.
3. **$\ell^1$ tensor evaluation and Grothendieck's $\pi = \varepsilon$ converse**:
   - `Seminorm.projectiveTensor_lpOne_sum_single`: exact projective norm evaluation
     `(p ⊗_π ‖·‖_{ℓ¹}) (∑ k, x k ⊗ₜ e_k) = ∑ k, p (x k)`.
   - `Seminorm.injectiveTensor_lpOne_sum_single_le`: injective norm domination by the weak `ℓ¹`
     norm `(q ⊗_ε ‖·‖_{ℓ¹}) (∑ k, x k ⊗ₜ e_k) ≤ ‖(π_q(x k))‖_{ℓ¹_w}`.
   - `IsNuclearSpace.forall_exists_absolutelySumming_one_of_isHomeomorph_toInjectiveTensor_lpOne`,
     `IsNuclearSpace.of_isHomeomorph_toInjectiveTensor_lpOne`: if `E ⊗_π ℓ¹ → E ⊗_ε ℓ¹` is a
     homeomorphism, then `E` is nuclear.
4. **Full TFAE characterizations of nuclearity**:
   - `LocallyConvex.isNuclearSpace_tfae`: equivalence of nuclearity, `π = ε` (uncompleted and
     completed) for all Hausdorff polynormable spaces `F`, `π = ε` for `F = ℓ¹`, local 1-summing
     linking, local 2-summing linking, and the convex balanced 0-neighborhood Minkowski-gauge
     characterization.
   - `LocallyConvex.isNuclearSpace_iff_exists_hilbertSchmidt`: Hilbert–Schmidt local linking
     characterization of nuclearity.
   - `LocallyConvex.not_isHomeomorph_toInjectiveTensor_lp_two_lp_one`: negative separation witness
     showing that `ℓ² ⊗_π ℓ¹ → ℓ² ⊗_ε ℓ¹` is not a homeomorphism.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal TensorProduct

/-! ### 1. Banach-space nuclear operator characterizations -/

namespace ContinuousLinearMap

section BanachNuclearChar

private theorem exists_norm_le_of_tendsto_zero {G : Type*} [NormedAddCommGroup G] {g : ℕ → G}
    (hg : Tendsto g atTop (𝓝 0)) : ∃ M : ℝ, ∀ n, ‖g n‖ ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hg).eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun k ↦ ‖g k‖)), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans
      (Finset.le_sup' (fun k ↦ ‖g k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
      (le_max_right _ _)
  · exact ((hN n (Nat.le_of_not_le hn)).le).trans (le_max_left _ _)

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A continuous linear operator `T : E →L[𝕜] F` into a Banach space `F` is nuclear if and only if
there exist an `ℓ¹` scalar sequence `a : ℕ → 𝕜` and null sequences `f : ℕ → StrongDual 𝕜 E`
(`f n → 0`) and `y : ℕ → F` (`y n → 0`) such that `T x = ∑ n, a n • f n x • y n` for every
`x : E`. -/
theorem mem_nuclearOperators_iff_exists_tendsto_zero_hasSum {T : E →L[𝕜] F} :
    T ∈ TauCeti.nuclearOperators 𝕜 E F ↔
      ∃ (a : ℕ → 𝕜) (f : ℕ → StrongDual 𝕜 E) (y : ℕ → F),
        Summable (fun n ↦ ‖a n‖) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
          ∀ x, HasSum (fun n ↦ a n • f n x • y n) (T x) := by
  constructor
  · intro hT
    rw [TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum] at hT
    obtain ⟨c, u, v, hc_sum, hu_le, hv_le, hsum⟩ := hT
    -- Set `w n := ‖c n‖ + 2⁻ⁿ > 0`, `s n := ∑' k, w (k + n) → 0`, and `d n := (s n)^(1/4) → 0`.
    -- Then `‖c n‖ / (d n)^2 ≤ w n / √(s n) ≤ 2 (√(s n) - √(s (n + 1)))` telescopes.
    let w : ℕ → ℝ := fun n ↦ ‖c n‖ + (1 / 2 : ℝ) ^ n
    have hw_pos : ∀ n, 0 < w n := fun n ↦ by positivity
    have hw_sum : Summable w := hc_sum.add summable_geometric_two
    let s : ℕ → ℝ := fun n ↦ ∑' k, w (k + n)
    have hs_pos : ∀ n, 0 < s n := fun n ↦ by
      have hshift : Summable (fun k ↦ w (k + n)) := (summable_nat_add_iff n).2 hw_sum
      exact (hw_pos n).trans_le (by
        simpa using hshift.le_tsum 0 fun k _ ↦ (hw_pos _).le)
    have hs_tendsto : Tendsto s atTop (𝓝 0) := tendsto_sum_nat_add w
    have hs_step : ∀ n, s n = w n + s (n + 1) := fun n ↦ by
      have hshift : Summable (fun k ↦ w (k + n)) := (summable_nat_add_iff n).2 hw_sum
      simpa [s, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshift.tsum_eq_zero_add
    let d : ℕ → ℝ := fun n ↦ (s n) ^ (1 / 4 : ℝ)
    have hd_pos : ∀ n, 0 < d n := fun n ↦ Real.rpow_pos_of_pos (hs_pos n) _
    have hd_sq : ∀ n, d n * d n = √(s n) := fun n ↦ by
      dsimp only [d]
      rw [← Real.rpow_add (hs_pos n), Real.sqrt_eq_rpow]
      norm_num
    have hd_tendsto : Tendsto d atTop (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ ↦ r ^ (1 / 4 : ℝ)) :=
        Real.continuous_rpow_const (by norm_num)
      have hcomp : Tendsto ((fun r : ℝ ↦ r ^ (1 / 4 : ℝ)) ∘ s) atTop
          (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
        (hcont.tendsto 0).comp hs_tendsto
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hcomp
    have htele_sum : Summable (fun n ↦ 2 * (√(s n) - √(s (n + 1)))) := by
      refine summable_of_sum_range_le (c := 2 * √(s 0)) (fun n ↦ ?_) (fun N ↦ ?_)
      · have hle : s (n + 1) ≤ s n := by linarith [hs_step n, hw_pos n]
        have := Real.sqrt_le_sqrt hle
        linarith
      · rw [← Finset.mul_sum]
        have htel : ∑ n ∈ Finset.range N, (√(s n) - √(s (n + 1))) = √(s 0) - √(s N) := by
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; ring
        rw [htel]
        have h0 : 0 ≤ √(s N) := Real.sqrt_nonneg _
        linarith
    let a : ℕ → 𝕜 := fun n ↦ ((d n)⁻¹ * (d n)⁻¹ : ℝ) • c n
    let f : ℕ → StrongDual 𝕜 E := fun n ↦ (d n : 𝕜) • u n
    let y : ℕ → F := fun n ↦ (d n : 𝕜) • v n
    refine ⟨a, f, y, ?_, ?_, ?_, ?_⟩
    · refine htele_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hdn_pos : 0 < d n := hd_pos n
      have hsq_pos : 0 < √(s n) := Real.sqrt_pos.2 (hs_pos n)
      have ha_norm : ‖a n‖ = ‖c n‖ / √(s n) := by
        dsimp only [a]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_inv, hd_sq n,
          inv_mul_eq_div]
      rw [ha_norm]
      have h1 : ‖c n‖ / √(s n) ≤ w n / √(s n) := by
        gcongr
        dsimp only [w]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
      have hdiff_sq : √(s n) ^ 2 - √(s (n + 1)) ^ 2 = w n := by
        rw [Real.sq_sqrt (hs_pos n).le, Real.sq_sqrt (hs_pos (n + 1)).le, hs_step n]
        ring
      have hsum_le : √(s n) + √(s (n + 1)) ≤ 2 * √(s n) := by
        have hle : s (n + 1) ≤ s n := by linarith [hs_step n, hw_pos n]
        linarith [Real.sqrt_le_sqrt hle]
      have h2 : w n / √(s n) ≤ 2 * (√(s n) - √(s (n + 1))) := by
        rw [div_le_iff₀ hsq_pos]
        have hsub_nonneg : 0 ≤ √(s n) - √(s (n + 1)) := by
          have hle : s (n + 1) ≤ s n := by linarith [hs_step n, hw_pos n]
          linarith [Real.sqrt_le_sqrt hle]
        calc w n = (√(s n) - √(s (n + 1))) * (√(s n) + √(s (n + 1))) := by linarith [hdiff_sq]
          _ ≤ (√(s n) - √(s (n + 1))) * (2 * √(s n)) :=
                mul_le_mul_of_nonneg_left hsum_le hsub_nonneg
          _ = 2 * (√(s n) - √(s (n + 1))) * √(s n) := by ring
      exact h1.trans h2
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hd_tendsto
      dsimp only [f]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hd_pos n)]
      exact mul_le_of_le_one_right (hd_pos n).le (hu_le n)
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hd_tendsto
      dsimp only [y]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hd_pos n)]
      exact mul_le_of_le_one_right (hd_pos n).le (hv_le n)
    · intro x
      refine (hsum x).congr_fun fun n ↦ ?_
      have hd_ne : (d n : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (hd_pos n).ne'
      dsimp only [a, f, y]
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_apply, smul_eq_mul, smul_eq_mul,
        smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp [hd_ne]
  · rintro ⟨a, f, y, ha_sum, hf_zero, hy_zero, hsum⟩
    rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    obtain ⟨Mf, hMf⟩ := exists_norm_le_of_tendsto_zero hf_zero
    obtain ⟨My, hMy⟩ := exists_norm_le_of_tendsto_zero hy_zero
    have hMf0 : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hMf 0)
    refine ⟨fun n ↦ a n • f n, y, ?_, ?_⟩
    · refine (ha_sum.mul_right (Mf * My)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMf n) (hMy n) (norm_nonneg _) hMf0) (norm_nonneg _)
    · intro x
      refine (hsum x).congr_fun fun n ↦ ?_
      simp [smul_smul]

/-- Every continuous linear map `T : E →L[𝕜] F` with finite-dimensional range into a Banach space
`F` is nuclear. -/
theorem mem_nuclearOperators_of_finiteDimensional_range {T : E →L[𝕜] F}
    [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] :
    T ∈ TauCeti.nuclearOperators 𝕜 E F := by
  let R : Submodule 𝕜 F := LinearMap.range T.toLinearMap
  have hR_closed : IsClosed (R : Set F) := Submodule.isClosed_of_finiteDimensional R
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let T₀ : E →L[𝕜] R := T.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hfac : T = R.subtypeL.comp ((_root_.ContinuousLinearMap.id 𝕜 R).comp T₀) := by
    ext x
    rfl
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators R.subtypeL
    (TauCeti.comp_right_mem_nuclearOperators
      (TauCeti.id_mem_nuclearOperators_of_finiteDimensional (𝕜 := 𝕜) (F := R)) T₀)

/-- The continuous dual transpose `ContinuousLinearMap.precomp 𝕜 T` of a nuclear operator
`T : E →L[𝕜] F` is nuclear. -/
theorem precomp_mem_nuclearOperators {T : E →L[𝕜] F} (hT : T ∈ TauCeti.nuclearOperators 𝕜 E F) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ∈
      TauCeti.nuclearOperators 𝕜 (StrongDual 𝕜 F) (StrongDual 𝕜 E) := by
  rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum] at hT ⊢
  obtain ⟨f, y, hfy_sum, hT_sum⟩ := hT
  let φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 F) := fun n ↦ NormedSpace.inclusionInDoubleDual 𝕜 F (y n)
  refine ⟨φ, f, ?_, fun g ↦ ?_⟩
  · refine hfy_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hnorm : ‖φ n‖ = ‖y n‖ := (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (y n)
    rw [hnorm, mul_comm]
  · let term : ℕ → StrongDual 𝕜 E := fun n ↦ φ n g • f n
    have hterm_sum : Summable (fun n ↦ ‖term n‖) :=
      (hfy_sum.mul_left ‖g‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        dsimp only [term, φ]
        rw [norm_smul, NormedSpace.dual_def]
        calc ‖g (y n)‖ * ‖f n‖ ≤ (‖g‖ * ‖y n‖) * ‖f n‖ :=
              mul_le_mul_of_nonneg_right (g.le_opNorm (y n)) (norm_nonneg _)
          _ = ‖g‖ * (‖f n‖ * ‖y n‖) := by ring
    have hhas : HasSum term (∑' n, term n) := hterm_sum.of_norm.hasSum
    suffices h_eq : ∑' n, term n = precomp 𝕜 T g from h_eq ▸ hhas
    ext x
    let ev : StrongDual 𝕜 E →L[𝕜] 𝕜 := NormedSpace.inclusionInDoubleDual 𝕜 E x
    have hlhs : HasSum (fun n ↦ term n x) ((∑' n, term n) x) := by
      simpa only [ev, NormedSpace.dual_def] using ev.hasSum hhas
    have hrhs : HasSum (fun n ↦ g (f n x • y n)) (g (T x)) := g.hasSum (hT_sum x)
    refine hlhs.unique (hrhs.congr_fun fun n ↦ ?_)
    simp [term, φ, NormedSpace.dual_def, mul_comm]

end BanachNuclearChar

end ContinuousLinearMap

/-! ### 2. 2-summing to Hilbert–Schmidt and 3-step nuclear factorization -/

namespace ContinuousLinearMap

section TwoSummingHilbertSchmidt

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
/-- Every absolutely 2-summing operator from a complete Hilbert space into an inner product space
has finite Hilbert–Schmidt energy in any Hilbert basis of its source. -/
theorem hilbertSchmidtEnergy_ne_top_of_mem_absolutelySummingOperators_two
    {ι : Type*} {T : H₁ →L[𝕜] H₂}
    (hT : T ∈ TauCeti.absolutelySummingOperators 𝕜 2 H₁ H₂) (b : HilbertBasis ι 𝕜 H₁) :
    T.hilbertSchmidtEnergy b ≠ ∞ := by
  rw [T.hilbertSchmidtEnergy_ne_top_iff_summable b]
  set C : ℝ := (T.summingENorm 2).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  refine summable_of_sum_le (c := C ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  have hweak : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 (fun i : s ↦ b i) ≤ 1 := by
    rw [TauCeti.weakLpNorm_le_iff 2 _ zero_le_one]
    intro f
    rw [one_mul]
    let v : H₁ := (InnerProductSpace.toDual 𝕜 H₁).symm f
    have hv_norm : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual 𝕜 H₁).symm.norm_map f
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [PiLp.norm_eq_sum h2pos, ENNReal.toReal_ofNat, one_div]
    simp only [Real.rpow_two]
    have hsq : ∑ i : s, ‖f (b i)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hbessel : ∑ i ∈ s, ‖⟪b i, v⟫_𝕜‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        b.orthonormal.sum_inner_products_le v
      have heq : ∑ i : s, ‖f (b i)‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, v⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_coe_sort s fun i ↦ ‖f (b i)‖ ^ 2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfv : f (b i) = ⟪v, b i⟫_𝕜 := (InnerProductSpace.toDual_symm_apply).symm
        rw [hfv, norm_inner_symm]
      rw [heq, ← hv_norm]
      exact hbessel
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    have hnorm_eq : (‖f‖ ^ 2) ^ (2 : ℝ)⁻¹ = ‖f‖ := by
      rw [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f)]
      norm_num
    exact hpow.trans_eq hnorm_eq
  have hpi : ‖WithLp.toLp 2 (fun i : s ↦ T (b i))‖ ≤ C * 1 := by
    have h1 := T.norm_toLp_le_toReal_summingENorm_mul
      (TauCeti.mem_absolutelySummingOperators.1 hT).ne (fun i : s ↦ b i)
    exact h1.trans (mul_le_mul_of_nonneg_left hweak hC_nonneg)
  rw [mul_one] at hpi
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.norm_eq_sum h2pos, ENNReal.toReal_ofNat, one_div] at hpi
  simp only [Real.rpow_two] at hpi
  have hsq_le := Real.rpow_le_rpow (by positivity) hpi (by norm_num : (0 : ℝ) ≤ 2)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.rpow_two,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one] at hsq_le
  rwa [Finset.sum_coe_sort s fun i ↦ ‖T (b i)‖ ^ 2] at hsq_le

omit [CompleteSpace H₂] in
/-- Every absolutely 2-summing operator between complete Hilbert spaces is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_mem_absolutelySummingOperators_two {T : H₁ →L[𝕜] H₂}
    (hT : T ∈ TauCeti.absolutelySummingOperators 𝕜 2 H₁ H₂) :
    T.IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis 𝕜 H₁).choose_spec.choose
  rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₀]
  exact hilbertSchmidtEnergy_ne_top_of_mem_absolutelySummingOperators_two hT b₀

end TwoSummingHilbertSchmidt

end ContinuousLinearMap

namespace ContinuousLinearMap

section ThreeStepFactorization

variable {𝕜 W X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]

/-- **Pietsch 3-step nuclear factorization**: the composition of three absolutely 2-summing
operators `T₃ : W →L[𝕜] X`, `T₂ : X →L[𝕜] Y`, `T₁ : Y →L[𝕜] Z` into Banach spaces is nuclear.

Proof sketch: factor each `Tᵢ` through a closed Hilbert subspace `Hᵢ ⊆ L²(νᵢ)` via Pietsch's
factorization theorem (`summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure`).
The two induced operators `H₃ → H₂` and `H₂ → H₁` are 2-summing between complete Hilbert spaces,
hence Hilbert–Schmidt, so their composite `H₃ → H₁` is trace-class (hence nuclear). -/
theorem comp_comp_mem_nuclearOperators_of_mem_absolutelySummingOperators_two
    {T₃ : W →L[𝕜] X} {T₂ : X →L[𝕜] Y} {T₁ : Y →L[𝕜] Z}
    (hT₃ : T₃ ∈ TauCeti.absolutelySummingOperators 𝕜 2 W X)
    (hT₂ : T₂ ∈ TauCeti.absolutelySummingOperators 𝕜 2 X Y)
    (hT₁ : T₁ ∈ TauCeti.absolutelySummingOperators 𝕜 2 Y Z) :
    T₁.comp (T₂.comp T₃) ∈ TauCeti.nuclearOperators 𝕜 W Z := by
  let : MeasurableSpace (WeakDual 𝕜 W) := borel (WeakDual 𝕜 W)
  have : BorelSpace (WeakDual 𝕜 W) := ⟨rfl⟩
  let : MeasurableSpace (WeakDual 𝕜 X) := borel (WeakDual 𝕜 X)
  have : BorelSpace (WeakDual 𝕜 X) := ⟨rfl⟩
  let : MeasurableSpace (WeakDual 𝕜 Y) := borel (WeakDual 𝕜 Y)
  have : BorelSpace (WeakDual 𝕜 Y) := ⟨rfl⟩
  have hle3 : T₃.summingENorm 2 ≤ ENNReal.ofReal (T₃.summingENorm 2).toReal := by
    rw [ENNReal.ofReal_toReal (TauCeti.mem_absolutelySummingOperators.1 hT₃).ne]
  have hle2 : T₂.summingENorm 2 ≤ ENNReal.ofReal (T₂.summingENorm 2).toReal := by
    rw [ENNReal.ofReal_toReal (TauCeti.mem_absolutelySummingOperators.1 hT₂).ne]
  have hle1 : T₁.summingENorm 2 ≤ ENNReal.ofReal (T₁.summingENorm 2).toReal := by
    rw [ENNReal.ofReal_toReal (TauCeti.mem_absolutelySummingOperators.1 hT₁).ne]
  obtain ⟨ν₃, hprob₃, -, S₃, -, hfac₃⟩ :=
    (summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ENNReal.toReal_nonneg).1 hle3
  obtain ⟨ν₂, hprob₂, hreg₂, S₂, -, hfac₂⟩ :=
    (summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ENNReal.toReal_nonneg).1 hle2
  obtain ⟨ν₁, hprob₁, hreg₁, S₁, -, hfac₁⟩ :=
    (summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top ENNReal.toReal_nonneg).1 hle1
  let R₃ := LinearMap.range (WeakDual.evalLp 2 ν₃ : W →ₗ[𝕜] MeasureTheory.Lp 𝕜 2 ν₃)
  let R₂ := LinearMap.range (WeakDual.evalLp 2 ν₂ : X →ₗ[𝕜] MeasureTheory.Lp 𝕜 2 ν₂)
  let R₁ := LinearMap.range (WeakDual.evalLp 2 ν₁ : Y →ₗ[𝕜] MeasureTheory.Lp 𝕜 2 ν₁)
  let H₃ := R₃.topologicalClosure
  let H₂ := R₂.topologicalClosure
  let H₁ := R₁.topologicalClosure
  have : CompleteSpace H₃ := R₃.isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace H₂ := R₂.isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace H₁ := R₁.isClosed_topologicalClosure.completeSpace_coe
  let j₃ : W →L[𝕜] H₃ := (WeakDual.evalLp 2 ν₃).codRestrict H₃ fun w ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)
  let j₂ : X →L[𝕜] H₂ := (WeakDual.evalLp 2 ν₂).codRestrict H₂ fun x ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)
  let j₁ : Y →L[𝕜] H₁ := (WeakDual.evalLp 2 ν₁).codRestrict H₁ fun y ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ y)
  have hj₂_sum : j₂ ∈ TauCeti.absolutelySummingOperators 𝕜 2 X H₂ := by
    refine TauCeti.mem_absolutelySummingOperators.2 ?_
    have hle : j₂.summingENorm 2 ≤ ENNReal.ofReal 1 :=
      (summingENorm_le_ofReal_iff_exists_norm_le_mul_norm_evalLp
        (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top zero_le_one).2
        ⟨ν₂, hprob₂, hreg₂, fun x ↦ by simp [j₂]⟩
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hj₁_sum : j₁ ∈ TauCeti.absolutelySummingOperators 𝕜 2 Y H₁ := by
    refine TauCeti.mem_absolutelySummingOperators.2 ?_
    have hle : j₁.summingENorm 2 ≤ ENNReal.ofReal 1 :=
      (summingENorm_le_ofReal_iff_exists_norm_le_mul_norm_evalLp
        (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top zero_le_one).2
        ⟨ν₁, hprob₁, hreg₁, fun y ↦ by simp [j₁]⟩
    exact hle.trans_lt ENNReal.ofReal_lt_top
  let A : H₃ →L[𝕜] H₂ := j₂.comp S₃
  let B : H₂ →L[𝕜] H₁ := j₁.comp S₂
  have hA_hs : A.IsHilbertSchmidt :=
    isHilbertSchmidt_of_mem_absolutelySummingOperators_two
      (TauCeti.comp_right_mem_absolutelySummingOperators hj₂_sum S₃)
  have hB_hs : B.IsHilbertSchmidt :=
    isHilbertSchmidt_of_mem_absolutelySummingOperators_two
      (TauCeti.comp_right_mem_absolutelySummingOperators hj₁_sum S₂)
  have hBA_nuc : (B.comp A) ∈ TauCeti.nuclearOperators 𝕜 H₃ H₁ :=
    TauCeti.mem_nuclearOperators_iff_mem_traceClass.2 (hB_hs.comp_mem_traceClass hA_hs)
  have hcomp_eq : T₁.comp (T₂.comp T₃) = S₁.comp ((B.comp A).comp j₃) := by
    rw [hfac₁, hfac₂, hfac₃]
    ext w
    rfl
  rw [hcomp_eq]
  exact TauCeti.comp_left_mem_nuclearOperators S₁
    (TauCeti.comp_right_mem_nuclearOperators hBA_nuc j₃)

end ThreeStepFactorization

end ContinuousLinearMap

/-- If every continuous seminorm `p` on `E` is dominated by a continuous seminorm `q ≥ p` whose
local linking map is absolutely 2-summing, then `E` is a nuclear space. -/
theorem IsNuclearSpace.of_forall_exists_absolutelySumming_two
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (h2 : ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
        Seminorm.localLinkingOfLe hpq ∈
          TauCeti.absolutelySummingOperators 𝕜 2 q.LocalCompletion p.LocalCompletion) :
    IsNuclearSpace 𝕜 E := by
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨q₁, hq₁, hp₁, hlink₁⟩ := h2 p hp
  obtain ⟨q₂, hq₂, hp₂, hlink₂⟩ := h2 q₁ hq₁
  obtain ⟨q₃, hq₃, hp₃, hlink₃⟩ := h2 q₂ hq₂
  have hpq₃ : p ≤ q₃ := hp₁.trans (hp₂.trans hp₃)
  refine ⟨q₃, hq₃, hpq₃, ?_⟩
  have hcomp : Seminorm.localLinkingOfLe hpq₃ =
      (Seminorm.localLinkingOfLe hp₁).comp
        ((Seminorm.localLinkingOfLe hp₂).comp (Seminorm.localLinkingOfLe hp₃)) := by
    rw [Seminorm.localLinkingOfLe_comp hp₂ hp₃, Seminorm.localLinkingOfLe_comp hp₁ (hp₂.trans hp₃)]
  rw [hcomp]
  exact ContinuousLinearMap.comp_comp_mem_nuclearOperators_of_mem_absolutelySummingOperators_two
    hlink₃ hlink₂ hlink₁

/-! ### 3. `ℓ¹` tensor evaluation and Grothendieck's `π = ε` converse -/

section LpOneTensorEvaluation

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Exact evaluation of the projective cross-seminorm `p ⊗_π ‖·‖_{ℓ¹}` on a finite sum
`∑ k : Fin n, x k ⊗ₜ e_k` with canonical basis vectors `e_k = lp.single 1 k.1 1` in `ℓ¹(ℕ, 𝕜)`. -/
theorem Seminorm.projectiveTensor_lpOne_sum_single (p : Seminorm 𝕜 E) (n : ℕ) (x : Fin n → E) :
    (p.projectiveTensor (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)))
        (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) =
      ∑ k : Fin n, p (x k) := by
  refine le_antisymm ?_ ?_
  · calc (p.projectiveTensor (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)))
            (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜))
        ≤ ∑ k : Fin n, p (x k) *
            normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) (lp.single (E :=
                fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) :=
          p.projectiveTensor_le_sum (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) Finset.univ x
            (fun k : Fin n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) rfl
      _ = ∑ k : Fin n, p (x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [coe_normSeminorm, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one]
  · have hex : ∀ k : Fin n, ∃ φ : StrongDual 𝕜 p.Pre,
        ‖φ‖ ≤ 1 ∧ φ (p.toPre (x k)) = (p (x k) : 𝕜) := fun k ↦ by
      obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' 𝕜 (p.toPre (x k))
      exact ⟨φ, hφ_norm, by simpa only [Seminorm.norm_toPre] using hφ_val⟩
    choose φ hφ_norm hφ_val using hex
    let B : E →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] 𝕜 :=
      { toFun := fun u ↦
          { toFun := fun y ↦ ∑ k : Fin n, φ k (p.toPre u) * y k.val
            map_add' := fun y₁ y₂ ↦ by
              simp only [FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c y ↦ by
              simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring }
        map_add' := fun u₁ u₂ ↦ by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
            Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring }
    have hB_bound : ∀ u (y : lp (fun _ : ℕ ↦ 𝕜) 1),
        normSeminorm 𝕜 𝕜 (B u y) ≤ 1 * p u * normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) y := by
      intro u y
      rw [one_mul, coe_normSeminorm, coe_normSeminorm]
      change ‖∑ k : Fin n, φ k (p.toPre u) * y k.val‖ ≤ p u * ‖y‖
      calc ‖∑ k : Fin n, φ k (p.toPre u) * y k.val‖
          ≤ ∑ k : Fin n, ‖φ k (p.toPre u) * y k.val‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin n, p u * ‖y k.val‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc ‖φ k (p.toPre u)‖ ≤ ‖φ k‖ * ‖p.toPre u‖ := (φ k).le_opNorm _
              _ ≤ 1 * p u := by
                  rw [Seminorm.norm_toPre]
                  exact mul_le_mul_of_nonneg_right (hφ_norm k) (apply_nonneg p u)
              _ = p u := one_mul _
        _ = p u * ∑ k : Fin n, ‖y k.val‖ := (Finset.mul_sum _ _ _).symm
        _ = p u * ∑ m ∈ Finset.range n, ‖y m‖ := by
            rw [Fin.sum_univ_eq_sum_range (fun m ↦ ‖y m‖) n]
        _ ≤ p u * ‖y‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg p u)
            exact ((lp.hasSum_norm_one y).summable.sum_le_tsum (Finset.range n)
              fun _ _ ↦ norm_nonneg _).trans_eq (lp.hasSum_norm_one y).tsum_eq
    have hlift_val :
        TensorProduct.lift B
            (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) =
          ((∑ k : Fin n, p (x k) : ℝ) : 𝕜) := by
      rw [map_sum]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TensorProduct.lift.tmul]
      change ∑ j : Fin n, φ j (p.toPre (x k)) *
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) j.val = (p (x k) : 𝕜)
      rw [Finset.sum_eq_single k]
      · rw [lp.single_apply_self, mul_one, hφ_val k]
      · intro j _ hjk
        have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        rw [lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜) hne, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hbound := p.apply_lift_le_mul_projectiveTensor (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
      (normSeminorm 𝕜 𝕜) B hB_bound
      (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜))
    rw [one_mul, hlift_val, coe_normSeminorm, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _)] at hbound
    exact hbound

/-- Upper bound for the injective cross-seminorm `q ⊗_ε ‖·‖_{ℓ¹}` on
`∑ k : Fin n, x k ⊗ₜ e_k` by the weak `ℓ¹` norm of `(π_q (x k))_k` in `q.LocalCompletion`. -/
theorem Seminorm.injectiveTensor_lpOne_sum_single_le (q : Seminorm 𝕜 E) (n : ℕ) (x : Fin n → E) :
    (q.injectiveTensor (normSeminorm 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)))
        (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) ≤
      TauCeti.weakLpNorm (𝕜 := 𝕜) 1 (fun k : Fin n ↦ q.toLocalCompletion (x k)) := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  let r : Seminorm 𝕜 L := normSeminorm 𝕜 L
  let u : q.Pre ⊗[𝕜] r.Pre :=
    TensorProduct.congr q.toPre r.toPre
      (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜))
  rw [Seminorm.injectiveTensor_def]
  change TensorProduct.injectiveSeminorm 𝕜 q.Pre r.Pre u ≤ _
  rw [TensorProduct.injectiveSeminorm_le_iff_forall_norm_contractStrongDual_le (apply_nonneg _ _)]
  intro f hf
  let F : StrongDual 𝕜 q.LocalCompletion :=
    q.localCompletionLift (f.toLinearMap.comp q.toPre.toLinearMap) ‖f‖ fun a ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
        Seminorm.norm_toPre] using f.le_opNorm (q.toPre a)
  have hF_norm : ‖F‖ ≤ 1 :=
    (q.norm_localCompletionLift_le _ ‖f‖ (norm_nonneg f) _).trans hf
  have hF_apply : ∀ a : E, F (q.toLocalCompletion a) = f (q.toPre a) := fun a ↦
    q.localCompletionLift_apply_toLocalCompletion _ ‖f‖ _ a
  have hcontract : TensorProduct.contractStrongDual 𝕜 q.Pre r.Pre u f =
      r.toPre (∑ k : Fin n, F (q.toLocalCompletion (x k)) •
        lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) := by
    simp only [u, map_sum, TensorProduct.congr_tmul, FunLike.coe_sum, Finset.sum_apply,
      TensorProduct.contractStrongDual_tmul, LinearEquiv.map_smul, hF_apply]
  rw [hcontract, Seminorm.norm_toPre, coe_normSeminorm]
  calc ‖∑ k : Fin n, F (q.toLocalCompletion (x k)) •
          lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)‖
      ≤ ∑ k : Fin n, ‖F (q.toLocalCompletion (x k)) •
          lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, ‖F (q.toLocalCompletion (x k))‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one]
    _ = ‖WithLp.toLp 1 (fun k : Fin n ↦ F (q.toLocalCompletion (x k)))‖ := by
        rw [PiLp.norm_eq_of_L1]
    _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1 (fun k : Fin n ↦ q.toLocalCompletion (x k)) * ‖F‖ :=
        TauCeti.norm_eval_le_weakLpNorm 1 _ F
    _ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1 (fun k : Fin n ↦ q.toLocalCompletion (x k)) * 1 :=
        mul_le_mul_of_nonneg_left hF_norm (apply_nonneg _ _)
    _ = TauCeti.weakLpNorm (𝕜 := 𝕜) 1 (fun k : Fin n ↦ q.toLocalCompletion (x k)) := mul_one _

end LpOneTensorEvaluation

/-- **Grothendieck's `π = ε` converse (1-summing step)**: if the canonical comparison map
`E ⊗_π ℓ¹(ℕ, 𝕜) → E ⊗_ε ℓ¹(ℕ, 𝕜)` is a homeomorphism, then every continuous seminorm `p` on `E` is
dominated by a continuous seminorm `q ≥ p` whose local linking map is absolutely 1-summing. -/
theorem IsNuclearSpace.forall_exists_absolutelySumming_one_of_isHomeomorph_toInjectiveTensor_lpOne
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (hhom : IsHomeomorph
      (LocallyConvex.ProjectiveTensor.toInjectiveTensorProduct 𝕜 E (lp (fun _ : ℕ ↦ 𝕜) 1))) :
    ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
        Seminorm.localLinkingOfLe hpq ∈
          TauCeti.absolutelySummingOperators 𝕜 1 q.LocalCompletion p.LocalCompletion := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  have hsem := LocallyConvex.isHomeomorph_toInjectiveTensor_iff_seminorm.1 hhom
  intro p hp
  obtain ⟨s, C, hs⟩ := hsem p hp (normSeminorm 𝕜 L) continuous_norm
  have hK_ex : ∀ pq : {p' : Seminorm 𝕜 E // Continuous p'} × {q' : Seminorm 𝕜 L // Continuous q'},
      ∃ K : ℝ≥0, pq.2.val ≤ K • normSeminorm 𝕜 L := fun pq ↦ by
    obtain ⟨K, hKpos, hK⟩ := Seminorm.bound_of_continuous_normedSpace pq.2.val pq.2.property
    exact ⟨⟨K, hKpos.le⟩, fun y ↦ hK y⟩
  choose K hK_le using hK_ex
  let q : Seminorm 𝕜 E := p ⊔ s.sup (fun pq ↦ K pq • pq.1.val)
  have hq_cont : Continuous q := by
    have hsup_cont : ∀ t : Finset _,
        Continuous (⇑(t.sup (fun pq ↦ K pq • pq.1.val) : Seminorm 𝕜 E)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        exact continuous_const
      | insert a t' ha ih =>
        rw [Finset.sup_insert]
        exact ((a.1.property).const_smul (K a : ℝ)).sup ih
    exact hp.sup (hsup_cont s)
  have hpq : p ≤ q := le_sup_left
  refine ⟨q, hq_cont, hpq, ?_⟩
  have hsup_le : ∀ z : E ⊗[𝕜] L,
      (s.sup (fun pq ↦ pq.1.val.injectiveTensor pq.2.val)) z ≤
        (q.injectiveTensor (normSeminorm 𝕜 L)) z := fun z ↦ by
    refine Seminorm.finset_sup_apply_le (apply_nonneg _ z) fun pq hpq_mem ↦ ?_
    have h1 : pq.1.val.injectiveTensor pq.2.val ≤
        pq.1.val.injectiveTensor (K pq • normSeminorm 𝕜 L) :=
      Seminorm.injectiveTensor_mono le_rfl (hK_le pq)
    have h2 : (K pq • pq.1.val) ≤ q :=
      (Finset.le_sup (f := fun pq ↦ K pq • pq.1.val) hpq_mem).trans le_sup_right
    have h3 : pq.1.val.injectiveTensor (K pq • normSeminorm 𝕜 L) ≤
        (1 * K pq) • (pq.1.val.injectiveTensor (normSeminorm 𝕜 L)) :=
      Seminorm.injectiveTensor_le_mul_smul (by simp) le_rfl
    have h4 : (K pq) • (pq.1.val.injectiveTensor (normSeminorm 𝕜 L)) ≤
        q.injectiveTensor (normSeminorm 𝕜 L) := by
      intro w
      have hscale : (K pq : ℝ) * (pq.1.val.injectiveTensor (normSeminorm 𝕜 L)) w ≤
          ((K pq • pq.1.val).injectiveTensor (normSeminorm 𝕜 L)) w := by
        by_cases hKz : K pq = 0
        · simp [hKz, apply_nonneg]
        · have hinv : pq.1.val ≤ (K pq)⁻¹ • (K pq • pq.1.val) := fun a ↦ by
            change pq.1.val a ≤ ((K pq)⁻¹ : ℝ) * ((K pq : ℝ) * pq.1.val a)
            rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hKz), one_mul]
          have hle' := Seminorm.injectiveTensor_le_mul_smul hinv
            (by rw [one_smul] : normSeminorm 𝕜 L ≤ (1 : ℝ≥0) • normSeminorm 𝕜 L) w
          simp only [mul_one, smul_apply, NNReal.smul_def, NNReal.coe_inv, smul_eq_mul] at hle'
          have hpos : (0 : ℝ) < (K pq : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hKz)
          exact (le_inv_mul_iff₀ hpos).1 hle'
      exact hscale.trans (Seminorm.injectiveTensor_mono h2 le_rfl w)
    exact (h1 z).trans ((h3 z).trans (by simpa only [one_mul] using h4 z))
  rw [TauCeti.mem_absolutelySummingOperators_iff]
  refine ⟨(C : ℝ), C.coe_nonneg, fun n u ↦ ?_⟩
  let lhs : (Fin n → q.LocalCompletion) → ℝ :=
    fun v ↦ ‖WithLp.toLp 1 (fun k : Fin n ↦ Seminorm.localLinkingOfLe hpq (v k))‖
  let rhs : (Fin n → q.LocalCompletion) → ℝ :=
    fun v ↦ (C : ℝ) * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 v
  have hlhs_cont : Continuous lhs := by
    have hcomp : Continuous (fun v : Fin n → q.LocalCompletion ↦
        fun k : Fin n ↦ Seminorm.localLinkingOfLe hpq (v k)) :=
      continuous_pi fun k ↦ (Seminorm.localLinkingOfLe hpq).continuous.comp (continuous_apply k)
    exact ((PiLp.continuous_toLp 1 (fun _ : Fin n ↦ p.LocalCompletion)).comp hcomp).norm
  have hrhs_cont : Continuous rhs :=
    continuous_const.mul (TauCeti.continuous_weakLpNorm (𝕜 := 𝕜) (E := q.LocalCompletion) 1)
  have hdense : DenseRange (Pi.map fun _ : Fin n ↦ q.toLocalCompletion) :=
    DenseRange.piMap (fun _ ↦ q.denseRange_toLocalCompletion)
  have hclosed : IsClosed {v : Fin n → q.LocalCompletion | lhs v ≤ rhs v} :=
    isClosed_le hlhs_cont hrhs_cont
  have hdense_le : ∀ x : Fin n → E, lhs (Pi.map (fun _ : Fin n ↦ q.toLocalCompletion) x) ≤
      rhs (Pi.map (fun _ : Fin n ↦ q.toLocalCompletion) x) := fun x ↦ by
    dsimp only [lhs, rhs, Pi.map]
    rw [PiLp.norm_eq_of_L1]
    have hnorm : ∑ k : Fin n, ‖Seminorm.localLinkingOfLe hpq (q.toLocalCompletion (x k))‖ =
        ∑ k : Fin n, p (x k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion]
    rw [hnorm, ← p.projectiveTensor_lpOne_sum_single n x]
    calc (p.projectiveTensor (normSeminorm 𝕜 L))
            (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜))
        ≤ (C : ℝ) * (s.sup (fun pq ↦ pq.1.val.injectiveTensor pq.2.val))
            (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) := hs _
      _ ≤ (C : ℝ) * (q.injectiveTensor (normSeminorm 𝕜 L))
            (∑ k : Fin n, x k ⊗ₜ[𝕜] lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k.val (1 : 𝕜)) :=
          mul_le_mul_of_nonneg_left (hsup_le _) C.coe_nonneg
      _ ≤ (C : ℝ) * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 (fun k : Fin n ↦ q.toLocalCompletion (x k)) :=
          mul_le_mul_of_nonneg_left (q.injectiveTensor_lpOne_sum_single_le n x) C.coe_nonneg
  exact hdense.induction_on u hclosed hdense_le

/-- **Grothendieck's `π = ε` converse**: if the canonical comparison map
`E ⊗_π ℓ¹(ℕ, 𝕜) → E ⊗_ε ℓ¹(ℕ, 𝕜)` is a homeomorphism, then `E` is nuclear. -/
theorem IsNuclearSpace.of_isHomeomorph_toInjectiveTensor_lpOne
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (hhom : IsHomeomorph
      (LocallyConvex.ProjectiveTensor.toInjectiveTensorProduct 𝕜 E (lp (fun _ : ℕ ↦ 𝕜) 1))) :
    IsNuclearSpace 𝕜 E := by
  refine IsNuclearSpace.of_forall_exists_absolutelySumming_two fun p hp ↦ ?_
  obtain ⟨q, hq, hpq, h1⟩ :=
    IsNuclearSpace.forall_exists_absolutelySumming_one_of_isHomeomorph_toInjectiveTensor_lpOne
      hhom p hp
  exact ⟨q, hq, hpq, TauCeti.absolutelySummingOperators_le_of_exponent_le (by norm_num) h1⟩

/-! ### 4. Full TFAE characterizations of nuclearity -/

namespace LocallyConvex

section NeighborhoodHelpers

/-- Helper: the Minkowski gauge seminorm of a balanced convex 0-neighborhood is continuous. -/
private theorem continuous_gaugeSeminorm_of_mem_nhds {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {U : Set E}
    (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E))
    (hU_abs : Absorbent ℝ U) :
    Continuous (gaugeSeminorm hU_bal hU_conv hU_abs) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine Seminorm.continuous_of_continuousAt_zero ?_
  exact continuousAt_gauge_zero hU_nhds

/-- Helper: for any seminorm `p` over `[RCLike 𝕜]`, the Minkowski gauge of `p.ball 0 1` equals
`p`. -/
private theorem gaugeSeminorm_ball_one_eq {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (p : Seminorm 𝕜 E)
    (habs : Absorbent ℝ (p.ball 0 1)) :
    gaugeSeminorm (p.balanced_ball_zero 1) (p.convex_ball 0 1) habs = p := by
  ext x
  change gauge (p.ball 0 1) x = p x
  have hball : (p.restrictScalars ℝ).ball 0 1 = p.ball 0 1 := by
    rw [Seminorm.restrictScalars_ball]
  rw [← hball, Seminorm.gauge_ball (p.restrictScalars ℝ), Seminorm.coe_restrictScalars]

end NeighborhoodHelpers

section NuclearTFAE

universe u v

/-- **Full TFAE characterizations of nuclear locally convex spaces**: for a Hausdorff polynormable
space `E` over `𝕜` (`ℝ` or `ℂ`), the following seven conditions are equivalent:

1. `IsNuclearSpace 𝕜 E` (every continuous seminorm admits a larger continuous seminorm with
   nuclear local linking map).
2. For every Hausdorff polynormable space `F : Type v`, the uncompleted comparison map
   `E ⊗_π F → E ⊗_ε F` is a homeomorphism.
3. For every Hausdorff polynormable space `F : Type v`, the completed comparison map
   `E ⊗̂_π F → E ⊗̂_ε F` is a homeomorphism.
4. For `F = ℓ¹(ℕ, 𝕜)`, the comparison map `E ⊗_π ℓ¹ → E ⊗_ε ℓ¹` is a homeomorphism.
5. Every continuous seminorm `p` admits a larger continuous seminorm `q ≥ p` whose local linking
   map is absolutely 1-summing.
6. Every continuous seminorm `p` admits a larger continuous seminorm `q ≥ p` whose local linking
   map is absolutely 2-summing.
7. Every convex balanced 0-neighborhood `U ⊆ E` contains a convex balanced 0-neighborhood `V ⊆ U`
   whose Minkowski-gauge local linking map `E_{p_V} → E_{p_U}` is nuclear. -/
theorem isNuclearSpace_tfae {𝕜 : Type v} {E : Type u} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [PolynormableSpace 𝕜 E] [T2Space E] :
    List.TFAE [
      IsNuclearSpace 𝕜 E,
      ∀ (F : Type v) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
        [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F],
        IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F),
      ∀ (F : Type v) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
        [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F],
        IsHomeomorph (CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F),
      IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E (lp (fun _ : ℕ ↦ 𝕜) 1)),
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
          Seminorm.localLinkingOfLe hpq ∈
            TauCeti.absolutelySummingOperators 𝕜 1 q.LocalCompletion p.LocalCompletion,
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
          Seminorm.localLinkingOfLe hpq ∈
            TauCeti.absolutelySummingOperators 𝕜 2 q.LocalCompletion p.LocalCompletion,
      ∀ (U : Set E) (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)),
        ∃ (V : Set E) (hV_bal : Balanced 𝕜 V) (hV_conv : Convex ℝ V) (hV_nhds : V ∈ 𝓝 (0 : E))
          (hVU : V ⊆ U),
          let _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
          Seminorm.localLinkingOfLe
              (fun x ↦ gauge_mono (absorbent_nhds_zero hV_nhds) hVU x :
                gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds) ≤
                  gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)) ∈
            TauCeti.nuclearOperators 𝕜
              (gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)).LocalCompletion
              (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion
    ] := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvexSpace
  have h12 : IsNuclearSpace 𝕜 E →
      ∀ (F : Type v) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
        [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F],
        IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F) := by
    intro hE F _ _ _ _ _ _ _
    exact (IsNuclearSpace.projectiveToInjectiveCLE (𝕜 := 𝕜) (E := E) (F := F)).toHomeomorph
      |>.isHomeomorph
  have h23 :
      (∀ (F : Type v) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
        [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F],
        IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E F)) →
      ∀ (F : Type v) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
        [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F],
        IsHomeomorph (CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F) := by
    intro h2 F _ _ _ _ _ _ _
    let _ : Module ℝ F := Module.compHom F (algebraMap ℝ 𝕜)
    have : IsScalarTower ℝ 𝕜 F := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : LocallyConvexSpace ℝ F := (PolynormableSpace.withSeminorms 𝕜 F).toLocallyConvexSpace
    have : SeparatingDual 𝕜 F := separatingDual_of_locallyConvexSpace
    exact (isHomeomorph_toInjectiveTensor_iff_completed (𝕜 := 𝕜) (E := E) (F := F)).1 (h2 F)
  have h34 :
      (∀ (F : Type v) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
        [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [PolynormableSpace 𝕜 F] [T2Space F],
        IsHomeomorph (CompletedProjectiveTensor.toCompletedInjectiveTensorProduct 𝕜 E F)) →
      IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E (lp (fun _ : ℕ ↦ 𝕜) 1)) := by
    intro h3
    let F := lp (fun _ : ℕ ↦ 𝕜) 1
    have : SeparatingDual 𝕜 F := inferInstance
    exact (isHomeomorph_toInjectiveTensor_iff_completed (𝕜 := 𝕜) (E := E) (F := F)).2 (h3 F)
  have h45 :
      IsHomeomorph (ProjectiveTensor.toInjectiveTensorProduct 𝕜 E (lp (fun _ : ℕ ↦ 𝕜) 1)) →
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
          Seminorm.localLinkingOfLe hpq ∈
            TauCeti.absolutelySummingOperators 𝕜 1 q.LocalCompletion p.LocalCompletion :=
    IsNuclearSpace.forall_exists_absolutelySumming_one_of_isHomeomorph_toInjectiveTensor_lpOne
  have h56 :
      (∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
          Seminorm.localLinkingOfLe hpq ∈
            TauCeti.absolutelySummingOperators 𝕜 1 q.LocalCompletion p.LocalCompletion) →
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
          Seminorm.localLinkingOfLe hpq ∈
            TauCeti.absolutelySummingOperators 𝕜 2 q.LocalCompletion p.LocalCompletion := by
    intro h5 p hp
    obtain ⟨q, hq, hpq, h1⟩ := h5 p hp
    exact ⟨q, hq, hpq, TauCeti.absolutelySummingOperators_le_of_exponent_le (by norm_num) h1⟩
  have h61 :
      (∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (q : Seminorm 𝕜 E) (_ : Continuous q) (hpq : p ≤ q),
          Seminorm.localLinkingOfLe hpq ∈
            TauCeti.absolutelySummingOperators 𝕜 2 q.LocalCompletion p.LocalCompletion) →
      IsNuclearSpace 𝕜 E :=
    IsNuclearSpace.of_forall_exists_absolutelySumming_two
  have h17 : IsNuclearSpace 𝕜 E →
      ∀ (U : Set E) (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)),
        ∃ (V : Set E) (hV_bal : Balanced 𝕜 V) (hV_conv : Convex ℝ V) (hV_nhds : V ∈ 𝓝 (0 : E))
          (hVU : V ⊆ U),
          let _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
          Seminorm.localLinkingOfLe
              (fun x ↦ gauge_mono (absorbent_nhds_zero hV_nhds) hVU x :
                gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds) ≤
                  gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)) ∈
            TauCeti.nuclearOperators 𝕜
              (gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)).LocalCompletion
              (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion := by
    intro hE U hU_bal hU_conv hU_nhds
    let pU : Seminorm 𝕜 E := gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)
    have hpU_cont : Continuous pU :=
      continuous_gaugeSeminorm_of_mem_nhds hU_bal hU_conv hU_nhds (absorbent_nhds_zero hU_nhds)
    obtain ⟨q, hq_cont, hpUq, hnuc⟩ := hE.exists_le_mem_nuclearOperators pU hpU_cont
    let V : Set E := q.ball 0 1
    have hV_bal : Balanced 𝕜 V := q.balanced_ball_zero 1
    have hV_conv : Convex ℝ V := q.convex_ball 0 1
    have hV_nhds : V ∈ 𝓝 (0 : E) := q.ball_mem_nhds hq_cont zero_lt_one
    have hVU : V ⊆ U := fun x hx ↦ by
      rw [Seminorm.mem_ball_zero] at hx
      have hpUx : gauge U x < 1 := (hpUq x).trans_lt hx
      exact setOfPred_gauge_lt_one_subset_self hU_conv (mem_of_mem_nhds hU_nhds)
        (absorbent_nhds_zero hU_nhds) hpUx
    have hpV_eq : gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds) = q :=
      gaugeSeminorm_ball_one_eq q (absorbent_nhds_zero hV_nhds)
    refine ⟨V, hV_bal, hV_conv, hV_nhds, hVU, ?_⟩
    have hcast : ∀ (q' : Seminorm 𝕜 E) (heq : q' = q) (hle : pU ≤ q'),
        Seminorm.localLinkingOfLe hle ∈
          TauCeti.nuclearOperators 𝕜 q'.LocalCompletion pU.LocalCompletion := by
      rintro _ rfl hle
      exact hnuc
    exact hcast _ hpV_eq _
  have h71 :
      (∀ (U : Set E) (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : E)),
        ∃ (V : Set E) (hV_bal : Balanced 𝕜 V) (hV_conv : Convex ℝ V) (hV_nhds : V ∈ 𝓝 (0 : E))
          (hVU : V ⊆ U),
          let _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
          Seminorm.localLinkingOfLe
              (fun x ↦ gauge_mono (absorbent_nhds_zero hV_nhds) hVU x :
                gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds) ≤
                  gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)) ∈
            TauCeti.nuclearOperators 𝕜
              (gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)).LocalCompletion
              (gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds)).LocalCompletion) →
      IsNuclearSpace 𝕜 E := by
    intro h7
    refine ⟨fun p hp ↦ ?_⟩
    let U : Set E := p.ball 0 1
    have hU_bal : Balanced 𝕜 U := p.balanced_ball_zero 1
    have hU_conv : Convex ℝ U := p.convex_ball 0 1
    have hU_nhds : U ∈ 𝓝 (0 : E) := p.ball_mem_nhds hp zero_lt_one
    obtain ⟨V, hV_bal, hV_conv, hV_nhds, hVU, hnuc⟩ := h7 U hU_bal hU_conv hU_nhds
    let q : Seminorm 𝕜 E := gaugeSeminorm hV_bal hV_conv (absorbent_nhds_zero hV_nhds)
    have hq_cont : Continuous q :=
      continuous_gaugeSeminorm_of_mem_nhds hV_bal hV_conv hV_nhds (absorbent_nhds_zero hV_nhds)
    have hpU_eq : gaugeSeminorm hU_bal hU_conv (absorbent_nhds_zero hU_nhds) = p :=
      gaugeSeminorm_ball_one_eq p (absorbent_nhds_zero hU_nhds)
    have hpq : p ≤ q := fun x ↦ by
      rw [← hpU_eq]
      exact gauge_mono (absorbent_nhds_zero hV_nhds) hVU x
    refine ⟨q, hq_cont, hpq, ?_⟩
    have hcast : ∀ (p' : Seminorm 𝕜 E) (heq : p' = p) (hle : p' ≤ q)
        (_ : Seminorm.localLinkingOfLe hle ∈
          TauCeti.nuclearOperators 𝕜 q.LocalCompletion p'.LocalCompletion),
        Seminorm.localLinkingOfLe (heq ▸ hle : p ≤ q) ∈
          TauCeti.nuclearOperators 𝕜 q.LocalCompletion p.LocalCompletion := by
      rintro _ rfl hle h
      exact h
    exact hcast _ hpU_eq _ hnuc
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 5 := h45
  tfae_have 5 → 6 := h56
  tfae_have 6 → 1 := h61
  tfae_have 1 → 7 := h17
  tfae_have 7 → 1 := h71
  tfae_finish

/-- **Hilbert–Schmidt characterization of nuclearity**: a topological vector space `E` over `𝕜`
(`ℝ` or `ℂ`) is nuclear if and only if every continuous seminorm `p` is dominated by a continuous
Hilbert seminorm `h₁ ≥ p` which in turn is dominated by a continuous Hilbert seminorm `h₂ ≥ h₁`
whose local linking map `h₂.LocalCompletion →L[𝕜] h₁.LocalCompletion` is Hilbert–Schmidt. -/
theorem isNuclearSpace_iff_exists_hilbertSchmidt {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] :
    IsNuclearSpace 𝕜 E ↔
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ (h₁ : Seminorm 𝕜 E) (_ : Continuous h₁) (hh₁ : h₁.IsHilbert) (_ : p ≤ h₁)
          (h₂ : Seminorm 𝕜 E) (_ : Continuous h₂) (hh₂ : h₂.IsHilbert) (hle : h₁ ≤ h₂),
          let _ : InnerProductSpace 𝕜 h₁.LocalCompletion :=
            Seminorm.LocalCompletion.innerProductSpace hh₁
          let _ : InnerProductSpace 𝕜 h₂.LocalCompletion :=
            Seminorm.LocalCompletion.innerProductSpace hh₂
          (Seminorm.localLinkingOfLe hle).IsHilbertSchmidt := by
  constructor
  · intro hE p hp
    obtain ⟨h₁, hh₁_cont, hh₁_hilb, hp_le_h₁⟩ := hE.exists_isHilbert_between hp
    obtain ⟨q, hq_cont, hh₁_le_q, hnuc⟩ := hE.exists_le_mem_nuclearOperators h₁ hh₁_cont
    obtain ⟨h₂, hh₂_cont, hh₂_hilb, hq_le_h₂⟩ := hE.exists_isHilbert_between hq_cont
    have hh₁_le_h₂ : h₁ ≤ h₂ := hh₁_le_q.trans hq_le_h₂
    refine ⟨h₁, hh₁_cont, hh₁_hilb, hp_le_h₁, h₂, hh₂_cont, hh₂_hilb, hh₁_le_h₂, ?_⟩
    let _ : InnerProductSpace 𝕜 h₁.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hh₁_hilb
    let _ : InnerProductSpace 𝕜 h₂.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hh₂_hilb
    have hcomp : Seminorm.localLinkingOfLe hh₁_le_h₂ =
        (Seminorm.localLinkingOfLe hh₁_le_q).comp (Seminorm.localLinkingOfLe hq_le_h₂) :=
      (Seminorm.localLinkingOfLe_comp hh₁_le_q hq_le_h₂).symm
    have h2sum : Seminorm.localLinkingOfLe hh₁_le_h₂ ∈
        TauCeti.absolutelySummingOperators 𝕜 2 h₂.LocalCompletion h₁.LocalCompletion := by
      rw [hcomp]
      exact TauCeti.comp_right_mem_absolutelySummingOperators
        (TauCeti.mem_absolutelySummingOperators_of_mem_nuclear 2 hnuc) _
    exact ContinuousLinearMap.isHilbertSchmidt_of_mem_absolutelySummingOperators_two h2sum
  · intro hHS
    refine ⟨fun p hp ↦ ?_⟩
    obtain ⟨h₁, hh₁_cont, hh₁_hilb, hp_le_h₁, h₂, hh₂_cont, hh₂_hilb, h₁₂, hHS₁₂⟩ := hHS p hp
    obtain ⟨h₃, hh₃_cont, hh₃_hilb, hh₂_le_h₃, h₄, hh₄_cont, hh₄_hilb, h₃₄, hHS₃₄⟩ :=
      hHS h₂ hh₂_cont
    have hp_le_h₄ : p ≤ h₄ := hp_le_h₁.trans (h₁₂.trans (hh₂_le_h₃.trans h₃₄))
    refine ⟨h₄, hh₄_cont, hp_le_h₄, ?_⟩
    let _ : InnerProductSpace 𝕜 h₁.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hh₁_hilb
    let _ : InnerProductSpace 𝕜 h₂.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hh₂_hilb
    let _ : InnerProductSpace 𝕜 h₃.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hh₃_hilb
    let _ : InnerProductSpace 𝕜 h₄.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hh₄_hilb
    have hHS₂₄ : (Seminorm.localLinkingOfLe (hh₂_le_h₃.trans h₃₄)).IsHilbertSchmidt := by
      rw [← Seminorm.localLinkingOfLe_comp hh₂_le_h₃ h₃₄]
      exact hHS₃₄.comp_left (Seminorm.localLinkingOfLe hh₂_le_h₃)
    have hnuc₁₄ : Seminorm.localLinkingOfLe (h₁₂.trans (hh₂_le_h₃.trans h₃₄)) ∈
        TauCeti.nuclearOperators 𝕜 h₄.LocalCompletion h₁.LocalCompletion := by
      rw [← Seminorm.localLinkingOfLe_comp h₁₂ (hh₂_le_h₃.trans h₃₄)]
      exact TauCeti.mem_nuclearOperators_iff_mem_traceClass.2 (hHS₁₂.comp_mem_traceClass hHS₂₄)
    rw [← Seminorm.localLinkingOfLe_comp hp_le_h₁ (h₁₂.trans (hh₂_le_h₃.trans h₃₄))]
    exact TauCeti.comp_left_mem_nuclearOperators (Seminorm.localLinkingOfLe hp_le_h₁) hnuc₁₄

/-- **Negative separation witness**: the canonical comparison map
`ℓ²(ℕ, 𝕜) ⊗_π ℓ¹(ℕ, 𝕜) → ℓ²(ℕ, 𝕜) ⊗_ε ℓ¹(ℕ, 𝕜)` is not a homeomorphism. -/
theorem not_isHomeomorph_toInjectiveTensor_lp_two_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsHomeomorph
      (ProjectiveTensor.toInjectiveTensorProduct 𝕜
        (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
  fun hhom ↦
    (not_isNuclearSpace_lp_two 𝕜).2 (IsNuclearSpace.of_isHomeomorph_toInjectiveTensor_lpOne hhom)

end NuclearTFAE

end LocallyConvex
