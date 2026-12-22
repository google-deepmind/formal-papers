module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# One-Body Density Matrices, Fourier–Sobolev Characterization, and Kinetic Energy

Spectral, Sobolev, and Fourier infrastructure for trace-class positive one-body density matrices
`γ : L²(E; ℂ) →L[ℂ] L²(E; ℂ)` on a finite-dimensional real inner product space `E` with Lebesgue
measure `volume`.

## Main declarations

* Spectral decomposition: `LiebThirring.exists_spectral_decomposition_of_isPositive_traceClass`,
  `LiebThirring.eigenvalue_le_one_of_le_one`, `LiebThirring.hasSum_spectral_apply`.
* Fourier–Sobolev characterization: `LiebThirring.w12ToL2`, `LiebThirring.dirichletEnergy`,
  `LiebThirring.lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy`,
  `LiebThirring.integrable_norm_sq_mul_bochnerPlancherel`,
  `LiebThirring.integral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy`,
  `LiebThirring.exists_w12Complex_of_lintegral_norm_sq_mul_bochnerPlancherel_lt_top`.
* One-body density: `LiebThirring.oneBodyDensity`, `LiebThirring.oneBodyDensity_nonneg`,
  `LiebThirring.integrable_oneBodyDensity`,
  `LiebThirring.integral_oneBodyDensity_eq_nuclearENorm`,
  `LiebThirring.oneBodyDensity_ae_eq_tsum_of_spectral`,
  `LiebThirring.lintegral_mul_oneBodyDensity_eq_tsum`.
* Kinetic energy: `LiebThirring.momentumOperator`, `LiebThirring.kineticEnergyENorm`,
  `LiebThirring.kineticEnergy`, `LiebThirring.kineticEnergyENorm_eq_tsum_fourier`,
  `LiebThirring.exists_w12_spectral_decomposition_of_kineticEnergyENorm_ne_top`.
* Non-vacuity witness: `LiebThirring.exists_fermionic_densityMatrix_pos_kineticEnergy`.

## References

* Robert Seiringer, Jan Philip Solovej, *A simple approach to Lieb--Thirring type inequalities*,
  arXiv:2303.04504 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient Real

namespace LiebThirring

/-! ### Spectral decomposition of positive trace-class operators -/

section SpectralDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_sum_sq_of_pairwise_inner_eq_zero {v : ℕ → H}
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) (u : Finset ℕ) :
    ‖∑ n ∈ u, v n‖ ^ 2 = ∑ n ∈ u, ‖v n‖ ^ 2 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih]
    have hinner : ⟪v a, ∑ n ∈ s, v n⟫_ℂ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦ horth a j fun h ↦ ha (h ▸ hj)
    rw [hinner, map_zero, mul_zero, add_zero]

private theorem summable_of_pairwise_inner_eq_zero_of_summable_norm_sq {v : ℕ → H}
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hsq : Summable fun n ↦ ‖v n‖ ^ 2) : Summable v := by
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.cauchySeq_iff.mp (summable_iff_cauchySeq_finset.mp hsq)
    (ε ^ 2 / 2) (by positivity)
  refine ⟨s, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  classical
  have hdiff : (∑ n ∈ t₁, v n) - (∑ n ∈ t₂, v n) =
      (∑ n ∈ t₁ \ t₂, v n) - (∑ n ∈ t₂ \ t₁, v n) := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := t₁) (s₂ := t₂)),
      ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := t₁) (s₂ := t₂)),
      show t₁ \ (t₁ ∩ t₂) = t₁ \ t₂ by ext x; simp,
      show t₂ \ (t₁ ∩ t₂) = t₂ \ t₁ by ext x; simp]; abel
  have hdisj : ⟪∑ n ∈ t₁ \ t₂, v n, ∑ n ∈ t₂ \ t₁, v n⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j hj ↦ horth i j fun hij ↦
      (Finset.mem_sdiff.mp hi).2 (hij ▸ (Finset.mem_sdiff.mp hj).1)
  have hbound (t : Finset ℕ) (ht : s ⊆ t) : ∑ n ∈ t \ s, ‖v n‖ ^ 2 < ε ^ 2 / 2 := by
    have hlt := hs t ht s le_rfl
    rwa [Real.dist_eq, ← Finset.sum_sdiff ht, add_sub_cancel_right,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hlt
  have hle (a b : Finset ℕ) (hb : s ⊆ b) : ∑ n ∈ a \ b, ‖v n‖ ^ 2 ≤ ∑ n ∈ a \ s, ‖v n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, fun hxs ↦ (Finset.mem_sdiff.mp hx).2 (hb hxs)⟩)
      (fun _ _ _ ↦ sq_nonneg _)
  have hsub_sq : ‖(∑ n ∈ t₁, v n) - (∑ n ∈ t₂, v n)‖ ^ 2 < ε ^ 2 := by
    rw [hdiff, norm_sub_sq (𝕜 := ℂ), hdisj, map_zero, mul_zero, sub_zero,
      norm_sum_sq_of_pairwise_inner_eq_zero horth, norm_sum_sq_of_pairwise_inner_eq_zero horth]
    linarith [hbound t₁ ht₁, hbound t₂ ht₂, hle t₁ t₂ ht₂, hle t₂ t₁ ht₁]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((∑ n ∈ t₁, v n) - (∑ n ∈ t₂, v n))]

/-- **Spectral expansion of a positive operator.** Any orthogonal family of normalized modes
reproducing the quadratic form `ψ ↦ (⟪ψ, γ ψ⟫_ℂ).re` of a positive operator `γ` yields the
norm-convergent expansion `γ ψ = ∑' n, (lam n * ⟪φ n, ψ⟫_ℂ) • φ n`. -/
theorem hasSum_spectral_apply {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ)
    {φ : ℕ → H} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    (ψ : H) :
    HasSum (fun n ↦ ((lam n : ℂ) * ⟪φ n, ψ⟫_ℂ) • φ n) (γ ψ) := by
  have hlam_le : ∀ n, lam n ≤ ‖γ‖ := fun n ↦ by
    by_cases h0 : lam n = 0
    · rw [h0]; exact norm_nonneg γ
    · have hsingle : HasSum (fun m ↦ lam m * ‖⟪φ m, φ n⟫_ℂ‖ ^ 2) (lam n) := by
        classical
        convert hasSum_ite_eq n (lam n) with m
        rcases eq_or_ne m n with rfl | hmn
        · simp [inner_self_eq_norm_sq_to_K, hφ_norm m h0]
        · simp [hmn, hφ_orth m n hmn]
      rw [hsingle.unique (hquad (φ n))]
      calc (⟪φ n, γ (φ n)⟫_ℂ).re
          ≤ ‖⟪φ n, γ (φ n)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖φ n‖ * ‖γ (φ n)‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ n‖ * (‖γ‖ * ‖φ n‖) := mul_le_mul_of_nonneg_left (γ.le_opNorm _) (norm_nonneg _)
        _ = ‖γ‖ := by rw [hφ_norm n h0]; ring
  have hsummable : ∀ x : H, Summable fun n ↦ ((lam n : ℂ) * ⟪φ n, x⟫_ℂ) • φ n := fun x ↦ by
    refine summable_of_pairwise_inner_eq_zero_of_summable_norm_sq
      (fun i j hij ↦ by rw [inner_smul_left, inner_smul_right, hφ_orth i j hij, mul_zero, mul_zero])
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        ((hquad x).summable.mul_left ‖γ‖))
    by_cases h0 : lam n = 0
    · simp [h0]
    · rw [norm_smul, hφ_norm n h0, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hlam_nonneg n), mul_pow]
      have hle : lam n ^ 2 ≤ ‖γ‖ * lam n := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hlam_le n) (hlam_nonneg n)
      calc lam n ^ 2 * ‖⟪φ n, x⟫_ℂ‖ ^ 2
          ≤ (‖γ‖ * lam n) * ‖⟪φ n, x⟫_ℂ‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = ‖γ‖ * (lam n * ‖⟪φ n, x⟫_ℂ‖ ^ 2) := by ring
  let S : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∑' n, ((lam n : ℂ) * ⟪φ n, x⟫_ℂ) • φ n
      map_add' := fun x y ↦ ((hsummable (x + y)).hasSum.congr_fun fun n ↦ by
        rw [inner_add_right, mul_add, add_smul]).unique
        ((hsummable x).hasSum.add (hsummable y).hasSum)
      map_smul' := fun c x ↦ ((hsummable (c • x)).hasSum.congr_fun fun n ↦ by
        rw [inner_smul_right, ← mul_assoc, mul_comm (lam n : ℂ) c, mul_assoc, smul_smul]).unique
        ((hsummable x).hasSum.const_smul c) }
  have hS_eq : γ.toLinearMap - S = 0 := by
    rw [← inner_map_self_eq_zero]; intro x
    rw [LinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.coe_coe]
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hγ_pos
    have hS_inner : HasSum (fun n ↦ ⟪((lam n : ℂ) * ⟪φ n, x⟫_ℂ) • φ n, x⟫_ℂ) ⟪S x, x⟫_ℂ := by
      have h1 : HasSum (fun n ↦ ⟪x, ((lam n : ℂ) * ⟪φ n, x⟫_ℂ) • φ n⟫_ℂ) ⟪x, S x⟫_ℂ :=
        (hsummable x).hasSum.mapL (innerSL ℂ x)
      simpa only [RCLike.star_def, inner_conj_symm] using h1.star
    have hS_eq_re : ⟪S x, x⟫_ℂ = ((⟪x, γ x⟫_ℂ).re : ℂ) :=
      hS_inner.unique (((hquad x).mapL Complex.ofRealCLM).congr_fun fun n ↦ by
        rw [inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc,
          Complex.conj_mul', Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow])
    have hγ_symm : ⟪x, γ x⟫_ℂ = ⟪γ x, x⟫_ℂ := (hpos.isSymmetric x x).symm
    have hγ_re : ((⟪γ x, x⟫_ℂ).re : ℂ) = ⟪γ x, x⟫_ℂ := by
      simpa only [RCLike.re_to_complex] using
        ((ContinuousLinearMap.isPositive_iff_complex γ).mp hpos x).1
    rw [hS_eq_re, hγ_symm, hγ_re, sub_self]
  have hval : S ψ = γ ψ := (sub_eq_zero.mp (LinearMap.congr_fun hS_eq ψ)).symm
  rw [← hval]; exact (hsummable ψ).hasSum

omit [CompleteSpace H] in
private theorem exists_nat_reindex_of_countable_support {ι : Type*} {γ : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) {r : ι → ℝ} (hr_nonneg : ∀ i, 0 ≤ r i)
    (hr_sum : Summable r) (hγb : ∀ i, γ (b i) = (r i : ℂ) • b i)
    (hS_cnt : {i : ι | 0 < r i}.Countable)
    (hhasSum_b : ∀ ψ, HasSum (fun i ↦ r i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    ∃ (φ : ℕ → H) (lam : ℕ → ℝ),
      (∀ n, 0 ≤ lam n) ∧ (∀ n, lam n ≠ 0 → ‖φ n‖ = 1) ∧ (∀ n, lam n = 0 → φ n = 0) ∧
      (∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0) ∧ Summable lam ∧ (∑' n, lam n) = ∑' i, r i ∧
      (∀ n, γ (φ n) = (lam n : ℂ) • φ n) ∧
      (∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) := by
  classical
  set S : Set ι := {i | 0 < r i}
  have hS_supp : Function.support r ⊆ S := fun i hi ↦ lt_of_le_of_ne (hr_nonneg i) (Ne.symm hi)
  have hsub_ψ (ψ : H) : HasSum (fun i : S ↦ r i.val * ‖⟪b i.val, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re :=
    (hasSum_subtype_iff_of_support_subset (fun i hi ↦ hS_supp fun h0 ↦ hi (by simp [h0]))).mpr
      (hhasSum_b ψ)
  by_cases hfin : S.Finite
  · have : Fintype S := hfin.fintype
    let k := Fintype.card S
    let e : Fin k ≃ S := (Fintype.equivFin S).symm
    let φ : ℕ → H := fun n ↦ if hn : n < k then b (e ⟨n, hn⟩).val else 0
    let lam : ℕ → ℝ := fun n ↦ if hn : n < k then r (e ⟨n, hn⟩).val else 0
    refine ⟨φ, lam, fun n ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, fun i j hij ↦ ?_, ?_, ?_,
      fun n ↦ ?_, fun ψ ↦ ?_⟩
    · dsimp only [lam]; split_ifs; exacts [hr_nonneg _, le_rfl]
    · dsimp only [lam, φ] at hn ⊢; split_ifs with hlt
      exacts [b.orthonormal.1 _, by simp [hlt] at hn]
    · dsimp only [lam, φ] at hn ⊢; split_ifs with hlt
      · simp only [hlt, ↓reduceDIte] at hn; exact absurd hn (e ⟨n, hlt⟩).property.ne'
      · rfl
    · dsimp only [φ]; split_ifs with hi hj
      · exact b.orthonormal.2 fun heq ↦ hij (congrArg Fin.val (e.injective (Subtype.ext heq)))
      all_goals simp
    · exact summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ by
        simp [lam, show ¬ n < k by simpa using hn]
    · rw [tsum_eq_sum (s := Finset.range k) (fun n hn ↦ by
            simp [lam, show ¬ n < k by simpa using hn]),
        ← Fin.sum_univ_eq_sum_range, ← tsum_subtype_eq_of_support_subset hS_supp,
        tsum_fintype, ← e.sum_comp]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [lam, m.isLt]
    · dsimp only [φ, lam]; split_ifs; exacts [hγb _, by simp]
    · have hfin_sum : HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2)
          (∑ n ∈ Finset.range k, lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [lam, show ¬ n < k by simpa using hn]
      convert hfin_sum using 1
      rw [← (by simpa [hasSum_fintype] using (hsub_ψ ψ).tsum_eq :
        ∑ i : S, r i.val * ‖⟪b i.val, ψ⟫_ℂ‖ ^ 2 = (⟪ψ, γ ψ⟫_ℂ).re),
        ← e.sum_comp, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [lam, φ, m.isLt]
  · have : Infinite S := Set.infinite_coe_iff.mpr hfin
    have : Countable S := hS_cnt.to_subtype
    let e : ℕ ≃ S := (nonempty_equiv_of_countable.some : ℕ ≃ S)
    exact ⟨fun n ↦ b (e n).val, fun n ↦ r
        (e n).val, fun _ ↦ hr_nonneg _, fun _ _ ↦ b.orthonormal.1 _,
      fun n hn ↦ absurd hn (e n).property.ne',
      fun _ _ hij ↦ b.orthonormal.2 fun heq ↦ hij (e.injective (Subtype.ext heq)),
      (e.summable_iff (f := fun i : S ↦ r i.val)).mpr (hr_sum.subtype (· ∈ S)),
      (e.tsum_eq (fun i : S ↦ r i.val)).trans (tsum_subtype_eq_of_support_subset hS_supp),
      fun _ ↦ hγb _, fun ψ ↦ e.hasSum_iff.mpr (hsub_ψ ψ)⟩

private theorem sum_re_inner_fin_le_nuclearENorm_toReal {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ)
    (hγ_tr : γ.nuclearENorm ≠ ∞) {m : ℕ} {v : Fin m → H} (hv : Orthonormal ℂ v) :
    ∑ j : Fin m, (⟪v j, γ (v j)⟫_ℂ).re ≤ γ.nuclearENorm.toReal := by
  refine le_trans (b := (γ.kyFanGauge m : ℝ)) ?_ <| by
    simpa only [ENNReal.coe_toReal] using
      ENNReal.toReal_mono hγ_tr (γ.kyFanGauge_le_nuclearENorm m)
  simpa only [RCLike.re_to_complex] using
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hγ_pos).kyFanGauge_le_iff
      (k := m) (c := (γ.kyFanGauge m : ℝ))).mp le_rfl m le_rfl v hv

/-- **Spectral decomposition of a positive trace-class operator.** Every positive operator
`γ : H →L[ℂ] H` with `γ.nuclearENorm ≠ ∞` admits a countable orthonormal sequence of
eigenfunctions `φ : ℕ → H` and nonnegative summable eigenvalues `lam : ℕ → ℝ` whose sum equals
`γ.nuclearENorm.toReal` and which reproduce the quadratic form `ψ ↦ (⟪ψ, γ ψ⟫_ℂ).re`. -/
theorem exists_spectral_decomposition_of_isPositive_traceClass {γ : H →L[ℂ] H}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    ∃ (φ : ℕ → H) (lam : ℕ → ℝ),
      (∀ n, 0 ≤ lam n) ∧ (∀ n, lam n ≠ 0 → ‖φ n‖ = 1) ∧ (∀ n, lam n = 0 → φ n = 0) ∧
      (∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0) ∧ Summable lam ∧ (∑' n, lam n) = γ.nuclearENorm.toReal ∧
      (∀ n, γ (φ n) = (lam n : ℂ) • φ n) ∧
      (∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) := by
  have hpos : γ.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hγ_pos
  have hcomp : IsCompactOperator γ := γ.isCompactOperator_of_nuclearENorm_ne_top hγ_tr
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hcomp hpos.isSymmetric
  have hγb (i : s) : γ (b i) = nu i • b i := by
    have hmem := (hev i).1
    rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hmem
    simpa only [hb_coe] using hmem
  let r : s → ℝ := fun i ↦ (nu i).re
  have hinner_nu (i : s) : ⟪γ (b i), b i⟫_ℂ = nu i := by
    have hsym : ⟪γ (b i), b i⟫_ℂ = ⟪b i, γ (b i)⟫_ℂ := hpos.isSymmetric (b i) (b i)
    rw [hsym, hγb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hr_coe (i : s) : (r i : ℂ) = nu i := by
    simpa only [hinner_nu i, RCLike.re_to_complex] using
      ((ContinuousLinearMap.isPositive_iff_complex γ).mp hpos (b i)).1
  have hr_nonneg (i : s) : 0 ≤ r i := by
    simpa only [hinner_nu i, RCLike.re_to_complex] using
      ((ContinuousLinearMap.isPositive_iff_complex γ).mp hpos (b i)).2
  have hγb' (i : s) : γ (b i) = (r i : ℂ) • b i := by rw [hγb i, ← hr_coe i]
  have hnorm_γb (i : s) : ‖γ (b i)‖ = r i := by
    rw [hγb' i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg i),
      b.orthonormal.1 i, mul_one]
  have hr_null : Tendsto r cofinite (𝓝 0) := by
    simpa only [Function.comp_def, hnorm_γb] using b.orthonormal.tendsto_norm_apply_cofinite hcomp
  have hS_cnt : {i : s | 0 < r i}.Countable := by
    have h := hr_null.countable_compl_preimage_ker; rw [ker_nhds] at h
    exact h.mono fun i (hi : 0 < r i) ↦ by simpa [Set.mem_compl_iff, Set.mem_preimage] using hi.ne'
  have hhasSum_b (ψ : H) : HasSum (fun i : s ↦ r i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re := by
    refine (((ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul γ b
      (fun i ↦ (r i : ℂ)) hγb' ψ).mapL (innerSL ℂ ψ)).mapL Complex.reCLM).congr_fun fun i ↦ ?_
    rw [Complex.reCLM_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right,
      b.repr_apply_apply, ← inner_conj_symm (b i) ψ, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, RCLike.norm_conj]
  have hfin_le (u : Finset s) : ∑ i ∈ u, r i ≤ γ.nuclearENorm.toReal := by
    let e : Fin (Fintype.card u) ≃ u := (Fintype.equivFin u).symm
    let v : Fin (Fintype.card u) → H := fun j ↦ b (e j).val
    have hv : Orthonormal ℂ v := ⟨fun j ↦ b.orthonormal.1 _, fun i j hij ↦
      b.orthonormal.2 fun h ↦ hij (e.injective (Subtype.ext h))⟩
    have hsum_eq : ∑ i ∈ u, r i = ∑ j : Fin (Fintype.card u), (⟪v j, γ (v j)⟫_ℂ).re := by
      rw [← Finset.sum_coe_sort u r, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [v, hγb', inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp
    exact hsum_eq ▸ sum_re_inner_fin_le_nuclearENorm_toReal hγ_pos hγ_tr hv
  have hr_sum : Summable r := summable_of_sum_le hr_nonneg hfin_le
  have hr_le : (∑' i, r i) ≤ γ.nuclearENorm.toReal :=
    le_of_tendsto hr_sum.hasSum (Eventually.of_forall hfin_le)
  have hr_ge : γ.nuclearENorm.toReal ≤ ∑' i, r i := by
    have hle_enn : γ.nuclearENorm ≤ ENNReal.ofReal (∑' i, r i) := by
      rw [γ.nuclearENorm_eq_iSup_kyFanGauge]
      refine iSup_le fun k ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ((hpos.kyFanGauge_le_iff).mpr fun m _ v hv ↦ ?_)
      have hsum_v : HasSum (fun i : s ↦ ∑ j : Fin m, r i * ‖⟪b i, v j⟫_ℂ‖ ^ 2)
          (∑ j : Fin m, (⟪v j, γ (v j)⟫_ℂ).re) :=
        hasSum_sum fun j _ ↦ hhasSum_b (v j)
      simpa only [RCLike.re_to_complex] using hasSum_le (fun i ↦ by
        rw [← Finset.mul_sum]
        calc r i * ∑ j : Fin m, ‖⟪b i, v j⟫_ℂ‖ ^ 2
            = r i * ∑ j : Fin m, ‖⟪v j, b i⟫_ℂ‖ ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← inner_conj_symm (v j) (b i), RCLike.norm_conj]
          _ ≤ r i * ‖b i‖ ^ 2 := mul_le_mul_of_nonneg_left
              (hv.sum_inner_products_le (b i)) (hr_nonneg i)
          _ = r i := by rw [b.orthonormal.1 i, one_pow, mul_one]) hsum_v hr_sum.hasSum
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hr_nonneg)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  have hr_tsum : (∑' i, r i) = γ.nuclearENorm.toReal := le_antisymm hr_le hr_ge
  obtain ⟨φ, lam, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_nat_reindex_of_countable_support b hr_nonneg hr_sum hγb' hS_cnt hhasSum_b
  exact ⟨φ, lam, h1, h2, h3, h4, h5, h6.trans hr_tsum, h7, h8⟩

omit [CompleteSpace H] in
/-- **Pauli eigenvalue bound.** If a self-adjoint operator satisfies `γ ≤ 1`, then every eigenvalue
corresponding to a normalized eigenfunction is at most `1`. -/
theorem eigenvalue_le_one_of_le_one {γ : H →L[ℂ] H} (hγ_le : γ ≤ 1)
    {φ : ℕ → H} {lam : ℕ → ℝ}
    (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hγ_eig : ∀ n, γ (φ n) = (lam n : ℂ) • φ n) (n : ℕ) :
    lam n ≤ 1 := by
  by_cases h0 : lam n = 0
  · linarith
  · have hre : 0 ≤ (⟪(1 - γ) (φ n), φ n⟫_ℂ).re :=
      ((ContinuousLinearMap.isPositive_iff_complex (1 - γ)).mp
        (ContinuousLinearMap.le_def.mp hγ_le) (φ n)).2
    have hval : (1 - γ) (φ n) = ((1 - lam n : ℝ) : ℂ) • φ n := by
      rw [sub_apply, one_apply_eq_self, hγ_eig n,
        Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hval, inner_smul_left, inner_self_eq_norm_sq_to_K, hφ_norm n h0, Complex.conj_ofReal] at hre
    simpa using hre

end SpectralDecomposition

/-! ### Fourier–Sobolev characterization of `TauCeti.W12Complex volume ⊤` -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_restrict_top :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma memLp_of_restrict_top {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : MemLp g 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    MemLp g 2 (volume : Measure E) := by rwa [volume_restrict_top] at hg

private lemma memLp_restrict_top_of {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : MemLp g 2 (volume : Measure E)) :
    MemLp g 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
  rwa [volume_restrict_top]

private lemma ae_of_restrict_top {P : E → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E), P x) :
    ∀ᵐ x ∂(volume : Measure E), P x := by rwa [volume_restrict_top] at h

private lemma ae_restrict_top_of {P : E → Prop} (h : ∀ᵐ x ∂(volume : Measure E), P x) :
    ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E), P x := by
  rwa [volume_restrict_top]

private lemma integral_norm_sq_eq_norm_sq_lp (g : Lp ℂ 2 (volume : Measure E)) :
    ∫ x : E, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (g x)).symm)

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq (g : Lp ℂ 2 (volume : Measure E)) :
    ∫⁻ p : E, ‖g p‖ₑ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [← integral_norm_sq_eq_norm_sq_lp g,
    ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun p ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ 2 (volume : Measure E)) :
    (⇑(∑ i ∈ s, g i) : E → ℂ) =ᵐ[volume] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero ℂ 2 (volume : Measure E)).mono fun x hx ↦ by
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a t hat ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ t, g i), ih] with x hadd hih
    simp only [Finset.sum_insert hat]; rw [hadd, Pi.add_apply, hih]

private def lpRestrictTopEquiv :
    Lp ℂ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure E) where
  toFun f := (memLp_of_restrict_top (Lp.memLp f)).toLp f
  invFun g := (memLp_restrict_top_of (Lp.memLp g)).toLp g
  left_inv f := Lp.ext <| (memLp_restrict_top_of (Lp.memLp _)).coeFn_toLp.trans
    (ae_restrict_top_of (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp)
  right_inv g := Lp.ext <| (memLp_of_restrict_top (Lp.memLp _)).coeFn_toLp.trans
    (ae_of_restrict_top (memLp_restrict_top_of (Lp.memLp g)).coeFn_toLp)
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_of_restrict_top (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_restrict_top (Lp.memLp f)).toLp f)
        ((memLp_of_restrict_top (Lp.memLp g)).toLp g),
      (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp g)).coeFn_toLp,
      ae_of_restrict_top (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_of_restrict_top (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_restrict_top (Lp.memLp f)).toLp f),
      (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp,
      ae_of_restrict_top (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  norm_map' f := by
    change ‖(memLp_of_restrict_top (Lp.memLp f)).toLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp]
    exact congrArg (fun μ ↦ (eLpNorm (f : E → ℂ) 2 μ).toReal) volume_restrict_top.symm

private lemma lpRestrictTopEquiv_apply_ae
    (f : Lp ℂ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    (lpRestrictTopEquiv f : E → ℂ) =ᵐ[volume] f :=
  (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp

/-- Canonical continuous `ℂ`-linear embedding of `TauCeti.W12Complex volume ⊤` into
`Lp ℂ 2 volume`, identifying `volume.restrict ⊤` with `volume`. -/
def w12ToL2 :
    TauCeti.W12Complex (volume : Measure E) ⊤ →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  lpRestrictTopEquiv.toLinearIsometry.toContinuousLinearMap.comp TauCeti.W12Complex.valueL

/-- The canonical embedding `w12ToL2` is injective. -/
theorem w12ToL2_injective : Function.Injective (w12ToL2 (E := E)) :=
  lpRestrictTopEquiv.injective.comp TauCeti.W12Complex.valueL_injective

/-- The `L²` norm of `w12ToL2 u` equals the `L²` norm of `TauCeti.W12Complex.value u`. -/
@[simp, grind =]
theorem norm_w12ToL2 (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    ‖w12ToL2 u‖ = ‖TauCeti.W12Complex.value u‖ :=
  lpRestrictTopEquiv.norm_map (TauCeti.W12Complex.value u)

/-- Almost-everywhere agreement of `w12ToL2 u` with `TauCeti.W12Complex.value u`. -/
theorem w12ToL2_apply_ae (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    (w12ToL2 u : E → ℂ) =ᵐ[volume] TauCeti.W12Complex.value u :=
  lpRestrictTopEquiv_apply_ae (TauCeti.W12Complex.value u)

/-- The Dirichlet energy `∫ |∇u|² = ‖∇(Re u)‖₂² + ‖∇(Im u)‖₂²` of a complex Sobolev function
on `E`. -/
def dirichletEnergy (u : TauCeti.W12Complex (volume : Measure E) ⊤) : ℝ :=
  ‖TauCeti.W12Complex.gradRe u‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u‖ ^ 2

/-- Definitional unfolding of `dirichletEnergy`. -/
theorem dirichletEnergy_def (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    dirichletEnergy u = ‖TauCeti.W12Complex.gradRe u‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u‖ ^ 2 := by
  unfold dirichletEnergy; rfl

/-- The Dirichlet energy is nonnegative. -/
theorem dirichletEnergy_nonneg (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    0 ≤ dirichletEnergy u := by rw [dirichletEnergy_def]; positivity

/-- Integral representation of `dirichletEnergy`. -/
theorem dirichletEnergy_eq_integral (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    dirichletEnergy u =
      ∫ x : E, (‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2) := by
  have hint (w : TauCeti.W1p (volume : Measure E) ⊤ 2) :
      Integrable (fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) (volume.restrict (⊤ : Opens E)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  rw [dirichletEnergy_def, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.re,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.im,
    ← integral_add (hint u.re) (hint u.im)]
  exact congrArg (integral · _) volume_restrict_top

private def dirDerivL (v : E) :
    TauCeti.W12Complex (volume : Measure E) ⊤ →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  let cRe : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  let cIm : E →L[ℝ] ℂ := ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).comp (innerSL ℝ v)
  let rL := lpRestrictTopEquiv (E := E) |>.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  rL.comp ((cRe.compLpL 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp
    TauCeti.W12Complex.gradReL) +
  rL.comp ((cIm.compLpL 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))).comp
    TauCeti.W12Complex.gradImL)

private theorem dirDerivL_apply_ae (v : E) (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    ∀ᵐ x ∂(volume : Measure E),
      dirDerivL v u x = (⟪TauCeti.W12Complex.gradRe u x, v⟫_ℝ : ℂ) +
        Complex.I * (⟪TauCeti.W12Complex.gradIm u x, v⟫_ℝ : ℂ) := by
  let μTop := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  let cRe : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v)
  let cIm : E →L[ℝ] ℂ := ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).comp (innerSL ℝ v)
  set fRe := cRe.compLpL 2 μTop (TauCeti.W12Complex.gradRe u)
  set fIm := cIm.compLpL 2 μTop (TauCeti.W12Complex.gradIm u)
  change ∀ᵐ x ∂(volume : Measure E), (lpRestrictTopEquiv fRe + lpRestrictTopEquiv fIm) x = _
  filter_upwards [Lp.coeFn_add (lpRestrictTopEquiv fRe) (lpRestrictTopEquiv fIm),
    lpRestrictTopEquiv_apply_ae fRe, ae_of_restrict_top (cRe.coeFn_compLpL (p := 2) (μ := μTop) _),
    lpRestrictTopEquiv_apply_ae fIm, ae_of_restrict_top (cIm.coeFn_compLpL (p := 2) (μ := μTop) _)]
    with x ha hr1 hr2 hi1 hi2
  rw [ha, Pi.add_apply, hr1, hr2, hi1, hi2]
  simp only [cRe, cIm, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul, real_inner_comm v, mul_comm Complex.I]

private theorem bochnerFourier_fderiv_apply {f : E → ℂ} (hf : Integrable f)
    (h'f : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f)) (v p : E) :
    bochnerFourier (fun x ↦ fderiv ℝ f x v) p =
      (Complex.I * (⟪p, v⟫_ℝ : ℂ)) * bochnerFourier f p := by
  rw [bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
    TauCeti.fourier_fderiv_apply hf h'f hf' v ((2 * Real.pi)⁻¹ • p),
    real_inner_smul_left, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  have hsimp : (2 : ℂ) * Real.pi * Complex.I * (((2 : ℂ) * Real.pi)⁻¹ * (⟪p, v⟫_ℝ : ℂ)) =
      Complex.I * (⟪p, v⟫_ℝ : ℂ) := by field_simp [hpiC]
  rw [hsimp]; ring

private theorem bochnerPlancherel_dirDerivL_testFunction (v : E) (φRe φIm : 𝓓((⊤ : Opens E), ℝ)) :
    let u := TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φRe)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φIm)
    (Lp.bochnerPlancherelEquiv E ℂ (dirDerivL v u) : E → ℂ) =ᵐ[volume]
      fun p ↦ (Complex.I * (⟪p, v⟫_ℝ : ℂ)) * Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u) p := by
  intro u
  let iCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  let f : E → ℂ := fun x ↦ (φRe x : ℂ) + Complex.I * (φIm x : ℂ)
  have hf_eq : f = (⇑Complex.ofRealCLM ∘ ⇑φRe) + (⇑iCLM ∘ ⇑φIm) := by
    ext x; simp [f, iCLM, Complex.real_smul, mul_comm Complex.I]
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := hf_eq ▸
    (Complex.ofRealCLM.contDiff.comp φRe.contDiff).add (iCLM.contDiff.comp φIm.contDiff)
  have hf_cpt : HasCompactSupport f := hf_eq ▸
    (φRe.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).add
      (φIm.hasCompactSupport.comp_left (map_zero iCLM))
  have hf_int : Integrable f := hf_smooth.continuous.integrable_of_hasCompactSupport hf_cpt
  have hf_l2 : MemLp f 2 := hf_smooth.continuous.memLp_of_hasCompactSupport hf_cpt
  have hfv_cont : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfv_cpt : HasCompactSupport fun x ↦ fderiv ℝ f x v :=
    (hf_cpt.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L v) (zero_apply v)
  have hfv_int : Integrable (fun x ↦ fderiv ℝ f x v) :=
    hfv_cont.integrable_of_hasCompactSupport hfv_cpt
  have hfv_l2 : MemLp (fun x ↦ fderiv ℝ f x v) 2 := hfv_cont.memLp_of_hasCompactSupport hfv_cpt
  have hderiv_eq (x : E) : fderiv ℝ f x v =
      (⟪∇ (φRe : E → ℝ) x, v⟫_ℝ : ℂ) + Complex.I * (⟪∇ (φIm : E → ℝ) x, v⟫_ℝ : ℂ) := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp x
      (φRe.contDiff.differentiable (by simp) x).hasFDerivAt
    have h2 := iCLM.hasFDerivAt.comp x (φIm.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [hf_eq, (h1.add h2).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, iCLM,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
      mul_comm Complex.I, inner_gradient_left]
  have hu_eq : w12ToL2 u = hf_l2.toLp f := Lp.ext <| by
    filter_upwards [w12ToL2_apply_ae u, ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae u),
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φRe,
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φIm,
      hf_l2.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, h4, h5]
  have hd_eq : dirDerivL v u = hfv_l2.toLp (fun x ↦ fderiv ℝ f x v) := Lp.ext <| by
    filter_upwards [dirDerivL_apply_ae v u,
      TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φRe,
      TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φIm,
      hfv_l2.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
      TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h2, h3, h4, hderiv_eq x]
  rw [hu_eq, hd_eq]
  filter_upwards [hfv_int.coeFn_bochnerPlancherelEquiv_toLp hfv_l2,
    hf_int.coeFn_bochnerPlancherelEquiv_toLp hf_l2] with p h1 h2
  rw [h1, h2]; exact bochnerFourier_fderiv_apply hf_int (hf_smooth.differentiable (by simp))
    ((hf_smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hf_cpt.fderiv ℝ)) v p

private theorem bochnerPlancherel_dirDerivL (v : E)
    (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    (Lp.bochnerPlancherelEquiv E ℂ (dirDerivL v u) : E → ℂ) =ᵐ[volume]
      fun p ↦ (Complex.I * (⟪p, v⟫_ℝ : ℂ)) * Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u) p := by
  have hd := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
    ENNReal.ofNat_ne_top
  have hex (k : ℕ) : ∃ (φRe φIm : 𝓓((⊤ : Opens E), ℝ)),
      ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φRe - u.re‖ < 1 / ((k : ℝ) + 1) ∧
      ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φIm - u.im‖ < 1 / ((k : ℝ) + 1) := by
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, h1, ⟨φRe, rfl⟩⟩ := Metric.dense_iff.mp hd u.re _ hε
    obtain ⟨_, h2, ⟨φIm, rfl⟩⟩ := Metric.dense_iff.mp hd u.im _ hε
    exact ⟨φRe, φIm, by simpa [Metric.mem_ball, dist_eq_norm] using h1,
      by simpa [Metric.mem_ball, dist_eq_norm] using h2⟩
  choose φRe φIm hφRe hφIm using hex
  let seq (k : ℕ) := TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φRe k))
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φIm k))
  have hseq_tendsto : Tendsto seq atTop (𝓝 u) := by
    rw [TauCeti.W12Complex.tendsto_iff_re_im]
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hφRe k).le) tendsto_one_div_add_atTop_nhds_zero_nat),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hφIm k).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  have hF_u := ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp
    w12ToL2.continuous).continuousAt.tendsto.comp hseq_tendsto
  have hF_d := ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp
    (dirDerivL v).continuous).continuousAt.tendsto.comp hseq_tendsto
  obtain ⟨ns, hns_mono, hns_u⟩ := (tendstoInMeasure_of_tendsto_Lp hF_u).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_d⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hF_d.comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hns_u, hms_d, ae_all_iff.mpr fun k ↦
    bochnerPlancherel_dirDerivL_testFunction v (φRe (ns (ms k))) (φIm (ns (ms k)))]
    with p hp_u hp_d hp_eq
  exact tendsto_nhds_unique (hp_d.congr fun k ↦ hp_eq k)
    ((hp_u.comp hms_mono.tendsto_atTop).const_mul _)

/-- **Fourier–Sobolev `lintegral` identity.** For every `u ∈ W^{1,2}(E; ℂ)`,
`∫⁻ p, ‖p‖² · |𝓕_B u(p)|² = dirichletEnergy u` in `ℝ≥0∞`. -/
theorem lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy
    (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    (∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ₑ ^ 2) =
      ENNReal.ofReal (dirichletEnergy u) := by
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      (∫⁻ p : E, ENNReal.ofReal (⟪p, e i⟫_ℝ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ₑ ^ 2) =
        ENNReal.ofReal (‖dirDerivL (e i) u‖ ^ 2) := by
    have hae : (fun p : E ↦ ENNReal.ofReal (⟪p, e i⟫_ℝ ^ 2) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ₑ ^ 2) =ᵐ[volume]
        fun p : E ↦ ‖(Lp.bochnerPlancherelEquiv E ℂ (dirDerivL (e i) u)) p‖ₑ ^ 2 := by
      filter_upwards [bochnerPlancherel_dirDerivL (e i) u] with p hp
      rw [hp, eNorm_mul, mul_pow, eNorm_mul, ← ofReal_norm Complex.I, Complex.norm_I,
        ENNReal.ofReal_one, one_mul, ← ofReal_norm (⟪p, e i⟫_ℝ : ℂ),
        ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [lintegral_congr_ae hae, lintegral_enorm_sq_eq_ofReal_norm_sq,
      Lp.norm_bochnerPlancherelEquiv]
  have hsum_lhs : (∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ₑ ^ 2) =
      ∑ i : Fin (Module.finrank ℝ E), ENNReal.ofReal (‖dirDerivL (e i) u‖ ^ 2) := by
    have hpw (p : E) : ENNReal.ofReal (‖p‖ ^ 2) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ₑ ^ 2 =
        ∑ i : Fin (Module.finrank ℝ E), ENNReal.ofReal (⟪p, e i⟫_ℝ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ₑ ^ 2 := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      congr 2
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm p] using
        (e.sum_sq_norm_inner_right p).symm
    simp_rw [hpw]
    rw [MeasureTheory.lintegral_finsetSum' _ fun i _ ↦ ?_]
    · exact Finset.sum_congr rfl fun i _ ↦ hcoord i
    · exact ((continuous_id.inner continuous_const |>.pow 2 |>
        ENNReal.continuous_ofReal.comp).aemeasurable).mul
        ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
  rw [hsum_lhs, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  congr 1
  rw [dirichletEnergy_eq_integral]
  have hcoord_int (i : Fin (Module.finrank ℝ E)) :
      ‖dirDerivL (e i) u‖ ^ 2 =
        ∫ x : E, (⟪TauCeti.W12Complex.gradRe u x, e i⟫_ℝ ^ 2 +
          ⟪TauCeti.W12Complex.gradIm u x, e i⟫_ℝ ^ 2) := by
    rw [← integral_norm_sq_eq_norm_sq_lp (dirDerivL (e i) u)]
    refine integral_congr_ae <| (dirDerivL_apply_ae (e i) u).mono fun x hx ↦ ?_
    dsimp only; rw [hx, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]; ring
  have hint_sq (i : Fin (Module.finrank ℝ E))
      (g : Lp E 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
      Integrable (fun x : E ↦ ⟪g x, e i⟫_ℝ ^ 2) volume := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (e i), Real.norm_eq_abs,
      sq_abs] using ((innerSL ℝ (e i)).comp_memLp' (memLp_of_restrict_top (Lp.memLp g)))
      |>.norm.integrable_sq
  simp_rw [hcoord_int]
  rw [← integral_finsetSum Finset.univ
    (f := fun i x ↦ ⟪TauCeti.W12Complex.gradRe u x, e i⟫_ℝ ^ 2 +
      ⟪TauCeti.W12Complex.gradIm u x, e i⟫_ℝ ^ 2) fun i _ ↦ (hint_sq i _).add (hint_sq i _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [Finset.sum_add_distrib]
  congr 1
  · simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (TauCeti.W12Complex.gradRe u x)]
      using e.sum_sq_norm_inner_right (TauCeti.W12Complex.gradRe u x)
  · simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (TauCeti.W12Complex.gradIm u x)]
      using e.sum_sq_norm_inner_right (TauCeti.W12Complex.gradIm u x)

private lemma ofReal_norm_sq_mul_sq (g : Lp ℂ 2 (volume : Measure E)) (p : E) :
    ENNReal.ofReal (‖p‖ ^ 2 * ‖g p‖ ^ 2) = ENNReal.ofReal (‖p‖ ^ 2) * ‖g p‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_mul (sq_nonneg _)]; congr 1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For every `u ∈ W^{1,2}(E; ℂ)`, the momentum-weighted Fourier density
`p ↦ ‖p‖² · |𝓕_B u(p)|²` is integrable. -/
theorem integrable_norm_sq_mul_bochnerPlancherel
    (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    Integrable (fun p : E ↦
      ‖p‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ ^ 2) volume := by
  refine ⟨((continuous_norm.pow 2).aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable _).norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)]
  simp_rw [ofReal_norm_sq_mul_sq]
  rw [lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy]
  exact ENNReal.ofReal_lt_top

/-- **Fourier–Sobolev real integral identity.** For every `u ∈ W^{1,2}(E; ℂ)`,
`∫ p, ‖p‖² · |𝓕_B u(p)|² = dirichletEnergy u`. -/
theorem integral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy
    (u : TauCeti.W12Complex (volume : Measure E) ⊤) :
    ∫ p : E, ‖p‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (w12ToL2 u)) p‖ ^ 2 =
      dirichletEnergy u := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
    (integrable_norm_sq_mul_bochnerPlancherel u).aestronglyMeasurable]
  simp_rw [ofReal_norm_sq_mul_sq]
  rw [lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy,
    ENNReal.toReal_ofReal (dirichletEnergy_nonneg u)]

private theorem fourier_ibp_of_lintegral_lt_top {f : Lp ℂ 2 (volume : Measure E)}
    (hf : (∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ f) p‖ₑ ^ 2) ≠ ∞) :
    ∃ G : E → Lp ℂ 2 (volume : Measure E),
      (∀ v : E, G v = ∑ i : Fin (Module.finrank ℝ E),
        (⟪v, stdOrthonormalBasis ℝ E i⟫_ℝ : ℂ) • G (stdOrthonormalBasis ℝ E i)) ∧
      (∀ (v : E) (φ : 𝓓((⊤ : Opens E), ℝ)),
        ∫ x : E, ((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) * f x =
          -∫ x : E, (φ x : ℂ) * G v x) := by
  let F := Lp.bochnerPlancherelEquiv E ℂ
  have hmem_mul (v : E) :
      MemLp (fun p : E ↦ (Complex.I * (⟪p, v⟫_ℝ : ℂ)) * (F f) p) 2 (volume : Measure E) := by
    have hm : AEStronglyMeasurable (fun p : E ↦ (Complex.I * (⟪p, v⟫_ℝ : ℂ)) * (F f) p) volume :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (F f))
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ⟨hm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    have hle : (∫⁻ p : E, ENNReal.ofReal (‖(Complex.I * (⟪p, v⟫_ℝ : ℂ)) * (F f) p‖ ^ 2)) ≤
        ENNReal.ofReal (‖v‖ ^ 2) * ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖(F f) p‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun p ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_mul, mul_pow, eNorm_mul,
        ← ofReal_norm Complex.I, Complex.norm_I, ENNReal.ofReal_one, one_mul,
        ← ofReal_norm (⟪p, v⟫_ℝ : ℂ), ← ENNReal.ofReal_pow (norm_nonneg _),
        Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
      calc ⟪p, v⟫_ℝ ^ 2 = |⟪p, v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖p‖ * ‖v‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm p v
        _ = ‖v‖ ^ 2 * ‖p‖ ^ 2 := by ring
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top)
  let G_hat (v : E) : Lp ℂ 2 (volume : Measure E) := (hmem_mul v).toLp _
  let G (v : E) : Lp ℂ 2 (volume : Measure E) := F.symm (G_hat v)
  let e := stdOrthonormalBasis ℝ E
  refine ⟨G, fun v ↦ ?_, fun v φ ↦ ?_⟩
  · apply F.injective
    simp only [G, map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    have hsum_ae : (⇑(∑ i, (⟪v, e i⟫_ℝ : ℂ) • G_hat (e i)) : E → ℂ) =ᵐ[volume]
        fun p ↦ ∑ i, (⟪v, e i⟫_ℝ : ℂ) * G_hat (e i) p := by
      filter_upwards [lp_coeFn_finset_sum Finset.univ (fun i ↦ (⟪v, e i⟫_ℝ : ℂ) • G_hat (e i)),
        ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul (⟪v, e i⟫_ℝ : ℂ) (G_hat (e i))).mono
          fun _ hp ↦ hp] with p hp1 hp2
      rw [hp1]; exact Finset.sum_congr rfl fun i _ ↦ hp2 i
    have hgi_ae : ∀ᵐ p ∂(volume : Measure E), ∀ i,
        G_hat (e i) p = (Complex.I * (⟪p, e i⟫_ℝ : ℂ)) * (F f) p :=
      ae_all_iff.mpr fun i ↦ (hmem_mul (e i)).coeFn_toLp
    filter_upwards [(hmem_mul v).coeFn_toLp, hsum_ae, hgi_ae] with p hp hsum hgi
    rw [hp, hsum]; simp_rw [hgi]
    have hdecomp : ⟪p, v⟫_ℝ = ∑ i, ⟪v, e i⟫_ℝ * ⟪p, e i⟫_ℝ := by
      conv_lhs => rw [← e.sum_repr' v]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, real_inner_comm (e i) v]
    rw [hdecomp, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  · let uφ := TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) 0
    have hφ_ae : (w12ToL2 uφ : E → ℂ) =ᵐ[volume] fun x ↦ (φ x : ℂ) := by
      have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) : E → ℝ)
          =ᵐ[volume] 0 := by
        rw [show TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) = 0 from map_zero _]
        exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
      filter_upwards [w12ToL2_apply_ae uφ,
        ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae uφ),
        TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ, h0] with x h1 h2 h3 h4
      rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, h4]; simp
    have hdφ_ae : (dirDerivL v uφ : E → ℂ) =ᵐ[volume]
        fun x ↦ ((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) := by
      have hg0 : (TauCeti.W12Complex.gradIm uφ : E → E) =ᵐ[volume] 0 := by
        rw [show TauCeti.W12Complex.gradIm uφ = 0 by
          rw [TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.im_mk, map_zero]]
        exact ae_of_restrict_top (Lp.coeFn_zero E 2 _)
      filter_upwards [dirDerivL_apply_ae v uφ,
        TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ, hg0] with x h1 h2 h3
      rw [h1, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.re_mk, h2, h3,
        Pi.zero_apply, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero,
        inner_gradient_left, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hparseval : ⟪dirDerivL v uφ, f⟫_ℂ = -⟪w12ToL2 uφ, G v⟫_ℂ := by
      rw [← F.inner_map_map (dirDerivL v uφ) f, ← F.inner_map_map (w12ToL2 uφ) (G v)]
      simp only [G, LinearIsometryEquiv.apply_symm_apply]
      rw [L2.inner_def, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [bochnerPlancherel_dirDerivL v uφ, (hmem_mul v).coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, RCLike.inner_apply]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    have hL : ⟪dirDerivL v uφ, f⟫_ℂ =
        ∫ x : E, ((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) * f x := by
      rw [L2.inner_def]
      exact integral_congr_ae <| hdφ_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    have hR : ⟪w12ToL2 uφ, G v⟫_ℂ = ∫ x : E, (φ x : ℂ) * G v x := by
      rw [L2.inner_def]
      exact integral_congr_ae <| hφ_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [← hL, ← hR]; exact hparseval

private theorem exists_w1p_of_complex_ibp {f : Lp ℂ 2 (volume : Measure E)}
    {G : E → Lp ℂ 2 (volume : Measure E)}
    (hG_lin : ∀ v : E, G v = ∑ i : Fin (Module.finrank ℝ E),
      (⟪v, stdOrthonormalBasis ℝ E i⟫_ℝ : ℂ) • G (stdOrthonormalBasis ℝ E i))
    (hIBP : ∀ (v : E) (φ : 𝓓((⊤ : Opens E), ℝ)),
      ∫ x : E, ((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) * f x =
        -∫ x : E, (φ x : ℂ) * G v x)
    (L : ℂ →L[ℝ] ℝ) :
    ∃ u : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value u : E → ℝ) =ᵐ[volume] fun x ↦ L (f x) := by
  let e := stdOrthonormalBasis ℝ E
  let fL : E → ℝ := fun x ↦ L (f x)
  let gL : E → E := fun x ↦ ∑ i, L (G (e i) x) • e i
  have hfL_mem : MemLp fL 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    memLp_restrict_top_of (L.comp_memLp f)
  have hgL_mem : MemLp gL 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    memLp_restrict_top_of <| memLp_finsetSum Finset.univ fun i _ ↦
      (ContinuousLinearMap.smulRight L (e i)).comp_memLp (G (e i))
  have hg_inner_ae (v : E) : ∀ᵐ x ∂(volume : Measure E), ⟪gL x, v⟫_ℝ = L (G v x) := by
    have hsum : (⇑(G v) : E → ℂ) =ᵐ[volume] fun x ↦ ∑ i, (⟪v, e i⟫_ℝ : ℂ) * G (e i) x := by
      filter_upwards [Lp.ext_iff.mp (hG_lin v),
        lp_coeFn_finset_sum Finset.univ (fun i ↦ (⟪v, e i⟫_ℝ : ℂ) • G (e i)),
        ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul (⟪v, e i⟫_ℝ : ℂ) (G (e i))).mono
          fun _ hx ↦ hx] with x hx1 hx2 hx3
      rw [hx1, hx2]; exact Finset.sum_congr rfl fun i _ ↦ hx3 i
    filter_upwards [hsum] with x hx
    rw [hx, map_sum]; simp only [gL, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (⟪v, e i⟫_ℝ : ℂ) * G (e i) x = ⟪v, e i⟫_ℝ • G (e i) x by rw [Complex.real_smul],
      map_smul, smul_eq_mul, real_inner_comm (e i) v, mul_comm]
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ fL (fun x ↦ innerSL ℝ (gL x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v; rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      ((memLp_of_restrict_top hfL_mem).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      ?_, fun φ ↦ ?_⟩
    · have hm : MemLp (fun x ↦ innerSL ℝ (gL x) v) 2 (volume : Measure E) := by
        simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm v] using
          (innerSL ℝ v).comp_memLp' (memLp_of_restrict_top hgL_mem)
      exact (hm.locallyIntegrable (by norm_num)).locallyIntegrableOn _
    · have hfun (x : E) : lineDeriv ℝ (φ : E → ℝ) x v = fderiv ℝ (φ : E → ℝ) x v :=
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hInt1 : Integrable (fun x : E ↦ ((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) * f x)
          volume := by
        simp_rw [hfun]
        exact ((Complex.continuous_ofReal.comp
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))
          |>.memLp_of_hasCompactSupport (p := 2)
            (((φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ ↦ T v)
              (zero_apply v)).comp_left Complex.ofReal_zero)).integrable_mul (Lp.memLp f)
      have hInt2 : Integrable (fun x : E ↦ (φ x : ℂ) * G v x) volume :=
        ((Complex.continuous_ofReal.comp φ.contDiff.continuous).memLp_of_hasCompactSupport (p := 2)
          (φ.hasCompactSupport.comp_left Complex.ofReal_zero)).integrable_mul (Lp.memLp (G v))
      have hL_ibp := congrArg L (hIBP v φ)
      rw [map_neg, ← L.integral_comp_comm hInt1, ← L.integral_comp_comm hInt2] at hL_ibp
      have hL1 : ∫ x : E, lineDeriv ℝ (φ : E → ℝ) x v • fL x =
          ∫ x : E, L (((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) * f x) :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [fL]
          rw [show ((lineDeriv ℝ (φ : E → ℝ) x v : ℝ) : ℂ) * f x =
            lineDeriv ℝ (φ : E → ℝ) x v • f x by rw [Complex.real_smul], map_smul])
      have hL2 : ∫ x : E, (φ : E → ℝ) x • innerSL ℝ (gL x) v =
          ∫ x : E, L ((φ x : ℂ) * G v x) :=
        integral_congr_ae <| (hg_inner_ae v).mono fun x hx ↦ by
          dsimp only
          rw [show (φ x : ℂ) * G v x = φ x • G v x by rw [Complex.real_smul], map_smul,
            innerSL_apply_apply, hx]
      rw [hL1, hL2, hL_ibp]
  refine ⟨TauCeti.W1p.mk (hfL_mem.toLp fL) (hgL_mem.toLp gL)
    ((hweak.congr_ae hfL_mem.coeFn_toLp.symm).congr_ae_deriv
      (hgL_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])), ?_⟩
  rw [TauCeti.W1p.value_mk]; exact ae_of_restrict_top hfL_mem.coeFn_toLp

/-- **Converse Fourier–Sobolev characterization.** If `f ∈ L²(E; ℂ)` has finite Fourier kinetic
integral `∫⁻ p, ‖p‖² · |𝓕_B f(p)|² ≠ ∞`, then `f` lies in the range of `w12ToL2`, i.e.
`f ∈ W^{1,2}(E; ℂ)`. -/
theorem exists_w12Complex_of_lintegral_norm_sq_mul_bochnerPlancherel_lt_top
    {f : Lp ℂ 2 (volume : Measure E)}
    (hf : (∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ f) p‖ₑ ^ 2) ≠ ∞) :
    ∃ u : TauCeti.W12Complex (volume : Measure E) ⊤, w12ToL2 u = f := by
  obtain ⟨G, hG_lin, hIBP⟩ := fourier_ibp_of_lintegral_lt_top hf
  obtain ⟨uRe, huRe⟩ := exists_w1p_of_complex_ibp hG_lin hIBP Complex.reCLM
  obtain ⟨uIm, huIm⟩ := exists_w1p_of_complex_ibp hG_lin hIBP Complex.imCLM
  refine ⟨TauCeti.W12Complex.mk uRe uIm, Lp.ext ?_⟩
  filter_upwards [w12ToL2_apply_ae (TauCeti.W12Complex.mk uRe uIm),
    ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae (TauCeti.W12Complex.mk uRe uIm)),
    huRe, huIm] with x hw hval hr hi
  rw [hw, hval, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, hr, hi]
  simp [mul_comm Complex.I]

/-! ### Canonical one-body density -/

private def indicatorMulCLM {A : Set E} (hA : MeasurableSet A) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  let hAn := hA.nullMeasurableSet
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hAn).toLp (A.indicator f)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (f + g)).indicator hAn).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).indicator hAn).toLp (A.indicator f))
            (((Lp.memLp g).indicator hAn).toLp (A.indicator g)),
          ((Lp.memLp f).indicator hAn).coeFn_toLp, ((Lp.memLp g).indicator hAn).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ A
        · simp only [Set.indicator_of_mem hx, h5, Pi.add_apply]
        · simp [hx]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • f)).indicator hAn).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hAn).toLp (A.indicator f)),
          ((Lp.memLp f).indicator hAn).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ A
        · simp only [Set.indicator_of_mem hx, h4, Pi.smul_apply]
        · simp [hx] }
    1 fun f ↦ by
      rw [one_mul]
      change ‖((Lp.memLp f).indicator hAn).toLp (A.indicator f)‖ ≤ ‖f‖
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator hAn).coeFn_toLp] with x hx
      rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA]

private theorem indicatorMulCLM_isSymmetric {A : Set E} (hA : MeasurableSet A)
    (f g : Lp ℂ 2 (volume : Measure E)) :
    ⟪indicatorMulCLM hA f, g⟫_ℂ = ⟪f, indicatorMulCLM hA g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp g).indicator hA.nullMeasurableSet).coeFn_toLp] with x hf hg
  change ⟪(((Lp.memLp f).indicator hA.nullMeasurableSet).toLp (A.indicator f)) x, g x⟫_ℂ =
    ⟪f x, (((Lp.memLp g).indicator hA.nullMeasurableSet).toLp (A.indicator g)) x⟫_ℂ
  rw [hf, hg]; by_cases hx : x ∈ A <;> simp [hx]

private theorem lintegral_indicator_mul_enorm_sq {A : Set E} (hA : MeasurableSet A)
    (f : Lp ℂ 2 (volume : Measure E)) :
    (∫⁻ x : E, A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x * ‖f x‖ₑ ^ 2) =
      ENNReal.ofReal (‖indicatorMulCLM hA f‖ ^ 2) := by
  rw [← lintegral_enorm_sq_eq_ofReal_norm_sq (indicatorMulCLM hA f)]
  refine lintegral_congr_ae ?_
  filter_upwards [((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp] with x hx
  change A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x * ‖f x‖ₑ ^ 2 =
    ‖(((Lp.memLp f).indicator hA.nullMeasurableSet).toLp (A.indicator f)) x‖ₑ ^ 2
  rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA]

private theorem lintegral_tsum_ofReal_mul_enorm_sq {φ : ℕ → Lp ℂ 2 (volume : Measure E)}
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hlam_sum : Summable lam) :
    (∫⁻ x : E, ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) =
      ENNReal.ofReal (∑' n : ℕ, lam n) := by
  rw [lintegral_tsum fun n ↦ ((Lp.aestronglyMeasurable (φ n)).eNorm.pow_const 2).const_mul _]
  have hterm (n : ℕ) :
      (∫⁻ x : E, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) = ENNReal.ofReal (lam n) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_sq_eq_ofReal_norm_sq]
    by_cases h0 : lam n = 0
    · simp [h0]
    · rw [hφ_norm n h0, one_pow, ENNReal.ofReal_one, mul_one]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg hlam_nonneg hlam_sum).symm

private theorem ae_ofReal_tsum_eq_tsum_ofReal {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hlam_sum : Summable lam) :
    ∀ᵐ x ∂(volume : Measure E),
      ENNReal.ofReal (∑' n : ℕ, lam n * ‖φ n x‖ ^ 2) =
        ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2 := by
  have hm : AEMeasurable (fun x : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) volume :=
    AEMeasurable.tsum fun n ↦ ((Lp.aestronglyMeasurable (φ n)).eNorm.pow_const 2).const_mul _
  have hlt : (∫⁻ x : E, ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2) ≠ ∞ := by
    rw [lintegral_tsum_ofReal_mul_enorm_sq hlam_nonneg hφ_norm hlam_sum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hm hlt] with x hx
  have hterm (n : ℕ) :
      ENNReal.ofReal (lam n * ‖φ n x‖ ^ 2) = ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_mul (hlam_nonneg n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum : Summable fun n : ℕ ↦ lam n * ‖φ n x‖ ^ 2 := by
    have hne : (∑' n : ℕ, ENNReal.ofReal (lam n * ‖φ n x‖ ^ 2)) ≠ ∞ := by
      simp_rw [hterm]; exact hx.ne
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (hlam_nonneg _) (sq_nonneg _))] using
      ENNReal.summable_toReal hne
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _)) hsum]
  simp_rw [hterm]

private theorem integrable_tsum_mul_norm_sq {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hlam_sum : Summable lam) :
    Integrable (fun x : E ↦ ∑' n : ℕ, lam n * ‖φ n x‖ ^ 2) volume := by
  have hm_enn : AEMeasurable (fun x : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖φ n x‖ₑ ^ 2)
      volume :=
    AEMeasurable.tsum fun n ↦ ((Lp.aestronglyMeasurable (φ n)).eNorm.pow_const 2).const_mul _
  have hae := ae_ofReal_tsum_eq_tsum_ofReal hlam_nonneg hφ_norm hlam_sum
  refine ⟨hm_enn.ennreal_toReal.aestronglyMeasurable.congr ?_, ?_⟩
  · filter_upwards [hae] with x hx
    rw [← hx, ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _))]
  · rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ tsum_nonneg fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _)),
      lintegral_congr_ae hae, lintegral_tsum_ofReal_mul_enorm_sq hlam_nonneg hφ_norm hlam_sum]
    exact ENNReal.ofReal_lt_top

private theorem lintegral_mul_tsum_eq {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hlam_sum : Summable lam) {W : E → ℝ≥0∞} (hW : AEMeasurable W volume) :
    (∫⁻ x : E, W x * ENNReal.ofReal (∑' n : ℕ, lam n * ‖φ n x‖ ^ 2)) =
      ∑' n : ℕ, ENNReal.ofReal (lam n) * ∫⁻ x : E, W x * ‖φ n x‖ₑ ^ 2 := by
  have hae : (fun x : E ↦ W x * ENNReal.ofReal (∑' n : ℕ, lam n * ‖φ n x‖ ^ 2)) =ᵐ[volume]
      fun x : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) * (W x * ‖φ n x‖ₑ ^ 2) := by
    filter_upwards [ae_ofReal_tsum_eq_tsum_ofReal hlam_nonneg hφ_norm hlam_sum] with x hx
    rw [hx, ← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [lintegral_congr_ae hae,
    lintegral_tsum (f := fun n x ↦ ENNReal.ofReal (lam n) * (W x * ‖φ n x‖ₑ ^ 2)) fun n ↦
      (hW.mul ((Lp.aestronglyMeasurable (φ n)).eNorm.pow_const 2)).const_mul _]
  exact tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem summable_spectral_eigenvalues
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    Summable lam := by
  classical
  refine summable_of_sum_le (c := γ.nuclearENorm.toReal) hlam_nonneg fun u ↦ ?_
  let u' : Finset ℕ := u.filter fun n ↦ lam n ≠ 0
  let e : Fin (Fintype.card u') ≃ u' := (Fintype.equivFin u').symm
  let v : Fin (Fintype.card u') → Lp ℂ 2 (volume : Measure E) := fun j ↦ φ (e j).val
  have hv_ne (j : Fin (Fintype.card u')) : lam (e j).val ≠ 0 :=
    (Finset.mem_filter.mp (e j).property).2
  have hv : Orthonormal ℂ v := ⟨fun j ↦ hφ_norm (e j).val (hv_ne j), fun i j hij ↦
    hφ_orth (e i).val (e j).val fun h ↦ hij (e.injective (Subtype.ext h))⟩
  have hre (j : Fin (Fintype.card u')) : (⟪v j, γ (v j)⟫_ℂ).re = lam (e j).val :=
    (hquad (v j)).unique <| by
      convert hasSum_ite_eq (e j).val (lam (e j).val) with m
      rcases eq_or_ne m (e j).val with rfl | hmn
      · simp [v, inner_self_eq_norm_sq_to_K, hφ_norm (e j).val (hv_ne j)]
      · simp [v, hmn, hφ_orth m (e j).val hmn]
  have hsum_eq : ∑ n ∈ u, lam n = ∑ j : Fin (Fintype.card u'), (⟪v j, γ (v j)⟫_ℂ).re := by
    rw [show ∑ n ∈ u, lam n = ∑ n ∈ u', lam n from (Finset.sum_filter_of_ne fun _ _ h ↦ h).symm,
      ← Finset.sum_coe_sort u' lam, ← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ (hre j).symm
  exact hsum_eq ▸ sum_re_inner_fin_le_nuclearENorm_toReal hγ_pos hγ_tr hv

private theorem ofReal_setIntegral_spectral_eq_tsum {ι : Type*}
    (b₀ : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure E)))
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hlam_sum : Summable lam)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal (∫ x in A, (∑' n : ℕ, lam n * ‖φ n x‖ ^ 2)) =
      ∑' i : ι, ENNReal.ofReal
        (⟪indicatorMulCLM hA (b₀ i), γ (indicatorMulCLM hA (b₀ i))⟫_ℂ).re := by
  have hnn : ∀ x : E, 0 ≤ ∑' n : ℕ, lam n * ‖φ n x‖ ^ 2 := fun _ ↦
    tsum_nonneg fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _)
  have hint := (integrable_tsum_mul_norm_sq hlam_nonneg hφ_norm hlam_sum).integrableOn (s := A)
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), ← lintegral_indicator hA]
  have hind_eq : A.indicator (fun x : E ↦ ENNReal.ofReal (∑' n : ℕ, lam n * ‖φ n x‖ ^ 2)) =
      fun x : E ↦ A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x *
        ENNReal.ofReal (∑' n : ℕ, lam n * ‖φ n x‖ ^ 2) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [hind_eq, lintegral_mul_tsum_eq hlam_nonneg hφ_norm hlam_sum
    (measurable_const.indicator hA).aemeasurable]
  simp_rw [lintegral_indicator_mul_enorm_sq hA]
  have hparseval (n : ℕ) :
      ENNReal.ofReal (lam n) * ENNReal.ofReal (‖indicatorMulCLM hA (φ n)‖ ^ 2) =
        ∑' i : ι, ENNReal.ofReal (lam n * ‖⟪φ n, indicatorMulCLM hA (b₀ i)⟫_ℂ‖ ^ 2) := by
    rw [← (b₀.hasSum_norm_inner_sq (indicatorMulCLM hA (φ n))).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (b₀.hasSum_norm_inner_sq (indicatorMulCLM hA (φ n))).summable,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [← ENNReal.ofReal_mul (hlam_nonneg n), ← indicatorMulCLM_isSymmetric hA (b₀ i) (φ n),
      ← inner_conj_symm (indicatorMulCLM hA (b₀ i)) (φ n), RCLike.norm_conj]
  simp_rw [hparseval]
  rw [tsum_comm]
  refine tsum_congr fun i ↦ ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _))
    (hquad (indicatorMulCLM hA (b₀ i))).summable, (hquad (indicatorMulCLM hA (b₀ i))).tsum_eq]

/-- The canonical one-body density `ρ_γ(x) = ∑' n, λ_n |φ_n(x)|²` of a positive trace-class
operator `γ : L²(E; ℂ) →L[ℂ] L²(E; ℂ)` (and `0` outside that class). -/
def oneBodyDensity (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) : E → ℝ :=
  have := Classical.propDecidable (0 ≤ γ ∧ γ.nuclearENorm ≠ ∞)
  if h : 0 ≤ γ ∧ γ.nuclearENorm ≠ ∞ then
    let hspec := exists_spectral_decomposition_of_isPositive_traceClass h.1 h.2
    fun x ↦ ∑' n : ℕ, hspec.choose_spec.choose n * ‖hspec.choose n x‖ ^ 2
  else 0

/-- The canonical one-body density is everywhere nonnegative. -/
theorem oneBodyDensity_nonneg
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x : E) :
    0 ≤ oneBodyDensity γ x := by
  unfold oneBodyDensity; dsimp only; split_ifs with h
  · exact tsum_nonneg fun n ↦ mul_nonneg
      ((exists_spectral_decomposition_of_isPositive_traceClass h.1 h.2).choose_spec.choose_spec.1 n)
      (sq_nonneg _)
  · exact le_rfl

/-- **Basis independence of the one-body density.** For any positive trace-class operator `γ`
and any orthonormal spectral decomposition `(φ, lam)` reproducing `ψ ↦ (⟪ψ, γ ψ⟫_ℂ).re`,
`oneBodyDensity γ` agrees almost everywhere with `x ↦ ∑' n, lam n * ‖φ n x‖²`. -/
theorem oneBodyDensity_ae_eq_tsum_of_spectral
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    oneBodyDensity γ =ᵐ[volume] fun x : E ↦ ∑' n : ℕ, lam n * ‖φ n x‖ ^ 2 := by
  have hdef : oneBodyDensity γ =
      let hspec := exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
      fun x ↦ ∑' n : ℕ, hspec.choose_spec.choose n * ‖hspec.choose n x‖ ^ 2 := by
    unfold oneBodyDensity; dsimp only; exact dite_eq_left ⟨hγ_pos, hγ_tr⟩
  rw [hdef]
  set hspec := exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  obtain ⟨h0_nn, h0_norm, -, -, h0_sum, -, -, h0_quad⟩ := hspec.choose_spec.choose_spec
  have hlam_sum : Summable lam :=
    summable_spectral_eigenvalues hγ_pos hγ_tr hlam_nonneg hφ_norm hφ_orth hquad
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ ↦ (integrable_tsum_mul_norm_sq h0_nn h0_norm h0_sum).integrableOn)
    (fun s _ _ ↦ (integrable_tsum_mul_norm_sq hlam_nonneg hφ_norm hlam_sum).integrableOn)
    fun s hs _ ↦ ?_
  have heq :
      ENNReal.ofReal (∫ x in s, ∑' n : ℕ, hspec.choose_spec.choose n * ‖hspec.choose n x‖ ^ 2) =
        ENNReal.ofReal (∫ x in s, ∑' n : ℕ, lam n * ‖φ n x‖ ^ 2) :=
    (ofReal_setIntegral_spectral_eq_tsum b₀ h0_nn h0_norm h0_sum h0_quad hs).trans
      (ofReal_setIntegral_spectral_eq_tsum b₀ hlam_nonneg hφ_norm hlam_sum hquad hs).symm
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hs fun _ _ ↦ tsum_nonneg fun n ↦ mul_nonneg (h0_nn n) (sq_nonneg _))
    (setIntegral_nonneg hs fun _ _ ↦ tsum_nonneg fun n ↦
      mul_nonneg (hlam_nonneg n) (sq_nonneg _))).mp heq

/-- The canonical one-body density of a positive trace-class operator is integrable. -/
theorem integrable_oneBodyDensity
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    Integrable (oneBodyDensity γ) volume := by
  obtain ⟨φ, lam, hnn, hnorm, -, horth, hsum, -, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  exact (integrable_tsum_mul_norm_sq hnn hnorm hsum).congr
    (oneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hnn hnorm horth hquad).symm

/-- The integral of the canonical one-body density equals `γ.nuclearENorm.toReal`. -/
theorem integral_oneBodyDensity_eq_nuclearENorm
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    ∫ x : E, oneBodyDensity γ x = γ.nuclearENorm.toReal := by
  obtain ⟨φ, lam, hnn, hnorm, -, horth, hsum, htsum, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  rw [integral_congr_ae (oneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hnn hnorm horth hquad),
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ tsum_nonneg fun n ↦ mul_nonneg (hnn n) (sq_nonneg _))
      (integrable_tsum_mul_norm_sq hnn hnorm hsum).aestronglyMeasurable,
    lintegral_congr_ae (ae_ofReal_tsum_eq_tsum_ofReal hnn hnorm hsum),
    lintegral_tsum_ofReal_mul_enorm_sq hnn hnorm hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnn), htsum]

/-- **Tonelli pairing against nonnegative weights.** For any positive trace-class operator `γ`,
any spectral decomposition `(φ, lam)`, and any a.e.-measurable weight `W : E → ℝ≥0∞`,
`∫⁻ x, W x * ofReal (oneBodyDensity γ x) = ∑' n, ofReal (lam n) * ∫⁻ x, W x * ‖φ n x‖ₑ²`. -/
theorem lintegral_mul_oneBodyDensity_eq_tsum
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    {W : E → ℝ≥0∞} (hW : AEMeasurable W volume) :
    (∫⁻ x : E, W x * ENNReal.ofReal (oneBodyDensity γ x)) =
      ∑' n : ℕ, ENNReal.ofReal (lam n) * ∫⁻ x : E, W x * ‖φ n x‖ₑ ^ 2 := by
  have hlam_sum :=
    summable_spectral_eigenvalues hγ_pos hγ_tr hlam_nonneg hφ_norm hφ_orth hquad
  have hae := oneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hlam_nonneg hφ_norm hφ_orth hquad
  rw [lintegral_congr_ae (hae.mono fun x hx ↦ congrArg (fun r ↦ W x * ENNReal.ofReal r) hx)]
  exact lintegral_mul_tsum_eq hlam_nonneg hφ_norm hlam_sum hW

/-! ### Momentum-space operator and canonical kinetic energy -/

/-- Conjugation of an operator `γ` on `L²(E; ℂ)` to momentum space via Bochner–Plancherel:
`𝓕_B ∘ γ ∘ 𝓕_B⁻¹`. -/
def momentumOperator
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap ∘L γ ∘L
    (Lp.bochnerPlancherelEquiv E ℂ).symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `momentumOperator`. -/
theorem momentumOperator_def
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    momentumOperator γ =
      (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap ∘L γ ∘L
        (Lp.bochnerPlancherelEquiv E ℂ).symm.toLinearIsometry.toContinuousLinearMap := by
  unfold momentumOperator; rfl

/-- Evaluation formula for `momentumOperator`. -/
@[simp, grind =]
theorem momentumOperator_apply
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    momentumOperator γ ψ =
      Lp.bochnerPlancherelEquiv E ℂ (γ ((Lp.bochnerPlancherelEquiv E ℂ).symm ψ)) := by
  rw [momentumOperator_def]; rfl

/-- Conjugation to momentum space preserves operator positivity. -/
theorem momentumOperator_nonneg
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)} (hγ : 0 ≤ γ) :
    0 ≤ momentumOperator γ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  have hinner : ⟪momentumOperator γ ψ, ψ⟫_ℂ =
      ⟪γ ((Lp.bochnerPlancherelEquiv E ℂ).symm ψ),
        (Lp.bochnerPlancherelEquiv E ℂ).symm ψ⟫_ℂ := by
    rw [momentumOperator_apply]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (Lp.bochnerPlancherelEquiv E ℂ).inner_map_map
        (γ ((Lp.bochnerPlancherelEquiv E ℂ).symm ψ)) ((Lp.bochnerPlancherelEquiv E ℂ).symm ψ)
  rw [hinner]
  exact (ContinuousLinearMap.isPositive_iff_complex γ).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hγ) _

/-- Conjugation to momentum space preserves the trace-class gauge `nuclearENorm`. -/
@[simp, grind =]
theorem nuclearENorm_momentumOperator
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    (momentumOperator γ).nuclearENorm = γ.nuclearENorm := by
  let F := Lp.bochnerPlancherelEquiv E ℂ
  have hconj (U : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E))
      (A : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
      (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap).nuclearENorm ≤ A.nuclearENorm := by
    have hle (V : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E)) :
        ‖V.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [V.norm_map x])
    calc _ ≤ ‖U.toLinearIsometry.toContinuousLinearMap‖ₑ * A.nuclearENorm *
            ‖U.symm.toLinearIsometry.toContinuousLinearMap‖ₑ :=
          ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _
      _ ≤ 1 * A.nuclearENorm * 1 := by gcongr; exacts [hle U, hle U.symm]
      _ = A.nuclearENorm := by simp
  refine le_antisymm (hconj F γ) ?_
  have hinv : γ = F.symm.toLinearIsometry.toContinuousLinearMap ∘L
      momentumOperator γ ∘L F.toLinearIsometry.toContinuousLinearMap := by
    ext x; simp [momentumOperator_apply, F]
  conv_lhs => rw [hinv]
  exact hconj F.symm (momentumOperator γ)

/-- Extended-real canonical kinetic energy `Tr(-Δ γ) = ∫⁻ p, ‖p‖² ρ_{𝓕_B γ 𝓕_B⁻¹}(p)`. -/
def kineticEnergyENorm
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ENNReal.ofReal (oneBodyDensity (momentumOperator γ) p)

/-- Definitional unfolding of `kineticEnergyENorm`. -/
theorem kineticEnergyENorm_def
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    kineticEnergyENorm γ =
      ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
        ENNReal.ofReal (oneBodyDensity (momentumOperator γ) p) := by unfold kineticEnergyENorm; rfl

/-- Real-valued canonical kinetic energy `(kineticEnergyENorm γ).toReal`. -/
def kineticEnergy
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) : ℝ :=
  (kineticEnergyENorm γ).toReal

/-- Definitional unfolding of `kineticEnergy`. -/
theorem kineticEnergy_def
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    kineticEnergy γ = (kineticEnergyENorm γ).toReal := by unfold kineticEnergy; rfl

/-- The canonical kinetic energy is nonnegative. -/
theorem kineticEnergy_nonneg
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    0 ≤ kineticEnergy γ := ENNReal.toReal_nonneg

/-- **Fourier spectral representation of the kinetic energy.** For any positive trace-class
operator `γ` and any spectral decomposition `(φ, lam)`,
`kineticEnergyENorm γ = ∑' n, ENNReal.ofReal (lam n) * ∫⁻ p, ‖p‖² |𝓕_B φ_n(p)|²`. -/
theorem kineticEnergyENorm_eq_tsum_fourier
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    kineticEnergyENorm γ =
      ∑' n : ℕ, ENNReal.ofReal (lam n) *
        ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (φ n)) p‖ₑ ^ 2 := by
  let F := Lp.bochnerPlancherelEquiv E ℂ
  have hmom_tr : (momentumOperator γ).nuclearENorm ≠ ∞ := by rwa [nuclearENorm_momentumOperator]
  have hF_quad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪F (φ n), ψ⟫_ℂ‖ ^ 2)
      (⟪ψ, momentumOperator γ ψ⟫_ℂ).re := fun ψ ↦ by
    have hinner : ⟪ψ, momentumOperator γ ψ⟫_ℂ = ⟪F.symm ψ, γ (F.symm ψ)⟫_ℂ := by
      rw [momentumOperator_apply]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        F.inner_map_map (F.symm ψ) (γ (F.symm ψ))
    rw [hinner]
    refine (hquad (F.symm ψ)).congr_fun fun n ↦ ?_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      congrArg (fun z : ℂ ↦ lam n * ‖z‖ ^ 2) (F.inner_map_map (φ n) (F.symm ψ))
  rw [kineticEnergyENorm_def]
  exact lintegral_mul_oneBodyDensity_eq_tsum (momentumOperator_nonneg hγ_pos) hmom_tr hlam_nonneg
    (fun n hn ↦ by rw [F.norm_map, hφ_norm n hn])
    (fun i j hij ↦ by rw [F.inner_map_map, hφ_orth i j hij]) hF_quad
    ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).aemeasurable)

/-- **Sobolev regularity of occupied eigenfunctions under finite kinetic energy.** If `0 ≤ γ`,
`γ.nuclearENorm ≠ ∞`, and `kineticEnergyENorm γ ≠ ∞`, then every mode `φ n` of any spectral
decomposition `(φ, lam)` lifts to `u n : TauCeti.W12Complex volume ⊤` with `w12ToL2 (u n) = φ n`,
`Summable (fun n ↦ lam n * dirichletEnergy (u n))`, and
`kineticEnergy γ = ∑' n, lam n * dirichletEnergy (u n)`. -/
theorem exists_w12_spectral_decomposition_of_kineticEnergyENorm_ne_top
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) (hkin : kineticEnergyENorm γ ≠ ∞)
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_zero : ∀ n, lam n = 0 → φ n = 0)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    ∃ u : ℕ → TauCeti.W12Complex (volume : Measure E) ⊤,
      (∀ n, w12ToL2 (u n) = φ n) ∧
      Summable (fun n ↦ lam n * dirichletEnergy (u n)) ∧
      kineticEnergy γ = ∑' n : ℕ, lam n * dirichletEnergy (u n) := by
  have htsum_eq := kineticEnergyENorm_eq_tsum_fourier hγ_pos hγ_tr hlam_nonneg hφ_norm hφ_orth hquad
  let I (m : ℕ) : ℝ≥0∞ :=
    ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖(Lp.bochnerPlancherelEquiv E ℂ (φ m)) p‖ₑ ^ 2
  have hex (n : ℕ) : ∃ un : TauCeti.W12Complex (volume : Measure E) ⊤, w12ToL2 un = φ n := by
    by_cases h0 : lam n = 0
    · exact ⟨0, by rw [map_zero, hφ_zero n h0]⟩
    · have hpos : 0 < lam n := lt_of_le_of_ne (hlam_nonneg n) (Ne.symm h0)
      have hterm_lt : ENNReal.ofReal (lam n) * I n < ∞ :=
        (le_tsum (f := fun m ↦ ENNReal.ofReal (lam m) * I m) n).trans_lt (htsum_eq ▸ hkin.lt_top)
      refine exists_w12Complex_of_lintegral_norm_sq_mul_bochnerPlancherel_lt_top fun htop ↦ ?_
      change I n = ∞ at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hterm_lt
      exact lt_irrefl ∞ hterm_lt
  choose u hu using hex
  have htsum_dir : kineticEnergyENorm γ =
      ∑' n : ℕ, ENNReal.ofReal (lam n * dirichletEnergy (u n)) := by
    rw [htsum_eq]
    exact tsum_congr fun n ↦ by
      rw [← hu n, lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy,
        ENNReal.ofReal_mul (hlam_nonneg n)]
  have hnn (n : ℕ) : 0 ≤ lam n * dirichletEnergy (u n) :=
    mul_nonneg (hlam_nonneg n) (dirichletEnergy_nonneg _)
  have hne : (∑' n : ℕ, ENNReal.ofReal (lam n * dirichletEnergy (u n))) ≠ ∞ := htsum_dir ▸ hkin
  have hsum : Summable (fun n : ℕ ↦ lam n * dirichletEnergy (u n)) := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hne
  exact ⟨u, hu, hsum, by
    rw [kineticEnergy_def, htsum_dir, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
      ENNReal.toReal_ofReal (tsum_nonneg hnn)]⟩

/-! ### Non-vacuity witness -/

private theorem exists_w12Complex_nonzero_dirichletEnergy_pos [Nontrivial E] :
    ∃ u₀ : TauCeti.W12Complex (volume : Measure E) ⊤,
      w12ToL2 u₀ ≠ 0 ∧ 0 < dirichletEnergy u₀ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : E → ℂ := fun x ↦ (b x : ℂ)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hφ_cpt : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let u₀ := TauCeti.W12Complex.ofSmoothCompactSupport (mu := (volume : Measure E)) (Omega := ⊤)
    hφ_smooth hφ_cpt
  have hv_ae := ae_of_restrict_top (TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
    (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) hφ_smooth hφ_cpt)
  refine ⟨u₀, fun h0 ↦ ?_, lt_of_le_of_ne (dirichletEnergy_nonneg u₀) (Ne.symm fun h0 ↦ ?_)⟩
  · have hae0 : (φ : E → ℂ) =ᵐ[volume] 0 :=
      ((w12ToL2_apply_ae u₀).trans hv_ae).symm.trans
        ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero ℂ 2 (volume : Measure E)))
    have hzero : φ 0 = 0 :=
      congrFun ((hφ_smooth.continuous.ae_eq_iff_eq volume continuous_const).mp hae0) 0
    have h1 : φ 0 = 1 := by
      change (b 0 : ℂ) = 1; rw [b.one_of_mem_closedBall (by simp [b])]; simp
    exact one_ne_zero (h1.symm.trans hzero)
  · rw [dirichletEnergy_def] at h0
    have hgrad_zero : TauCeti.W12Complex.gradRe u₀ = 0 := norm_eq_zero.mp (by
      nlinarith [norm_nonneg (TauCeti.W12Complex.gradRe u₀),
        norm_nonneg (TauCeti.W12Complex.gradIm u₀)])
    have hre_ae : (TauCeti.W1p.value u₀.re : E → ℝ) =ᵐ[volume] (b : E → ℝ) := by
      filter_upwards [ae_of_restrict_top (TauCeti.W12Complex.re_value_apply_ae u₀), hv_ae]
        with x hx1 hx2
      rw [← hx1, hx2]; simp [φ]
    have hgrad_ae : (TauCeti.W12Complex.gradRe u₀ : E → E) =ᵐ[volume] ∇ (b : E → ℝ) := by
      obtain ⟨w, hw_val, hw_grad, -, -⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
          (mu := (volume : Measure E)) (p := 2) (b.contDiff (n := (1 : ℕ∞))) b.hasCompactSupport
      rw [TauCeti.W12Complex.gradRe_def,
        TauCeti.W1p.ext_value (Lp.ext (ae_restrict_top_of (hre_ae.trans hw_val.symm)))]
      exact hw_grad
    have hg0_ae : ∇ (b : E → ℝ) =ᵐ[volume] 0 :=
      hgrad_ae.symm.trans (ae_of_restrict_top (hgrad_zero ▸ Lp.coeFn_zero E 2 _))
    have hg0 (x : E) : ∇ (b : E → ℝ) x = 0 :=
      congrFun ((((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((b.contDiff (n := (1 : ℕ∞))).continuous_fderiv (by simp))).ae_eq_iff_eq volume
        continuous_const).mp hg0_ae) x
    have hfd0 (x : E) : fderiv ℝ (b : E → ℝ) x = 0 := by
      ext v; rw [← inner_gradient_left, hg0 x, inner_zero_left, zero_apply]
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let x : E := (2 / ‖v‖) • v
    have hnorm_x : ‖x‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have hbx_eq : b x = b 0 :=
      is_const_of_fderiv_eq_zero ((b.contDiff (n := (1 : ℕ∞))).differentiable (by simp)) hfd0 x 0
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    have hbx0 : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right, hnorm_x])
    linarith

/-- **Non-vacuity witness.** On every nontrivial finite-dimensional real inner product space `E`,
there exists a fermionic trace-class density matrix `0 ≤ γ ≤ 1` with finite strictly positive
kinetic energy and strictly positive total density. -/
theorem exists_fermionic_densityMatrix_pos_kineticEnergy [Nontrivial E] :
    ∃ γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E),
      0 ≤ γ ∧ γ ≤ 1 ∧ γ.nuclearENorm ≠ ∞ ∧ kineticEnergyENorm γ ≠ ∞ ∧
        0 < kineticEnergy γ ∧ 0 < ∫ x : E, oneBodyDensity γ x := by
  obtain ⟨u₀, hu₀_ne, hdir_pos⟩ := exists_w12Complex_nonzero_dirichletEnergy_pos (E := E)
  have hnorm_pos : 0 < ‖w12ToL2 u₀‖ := norm_pos_iff.mpr hu₀_ne
  let c : ℝ := ‖w12ToL2 u₀‖⁻¹
  let u : TauCeti.W12Complex (volume : Measure E) ⊤ := (c : ℂ) • u₀
  let ψ : Lp ℂ 2 (volume : Measure E) := w12ToL2 u
  have hψ_norm : ‖ψ‖ = 1 := by
    simp only [ψ, u, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ c)]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  let γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := rankOne ℂ ψ ψ
  have hγ_pos : 0 ≤ γ := ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self ψ)
  have hγ_le : γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]; intro f
    have hinner : ⟪(1 - γ) f, f⟫_ℂ = ((‖f‖ ^ 2 - ‖⟪ψ, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_self_eq_norm_sq_to_K,
        rankOne_apply, inner_smul_left, Complex.conj_mul']; push_cast; rfl
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ f; rw [hψ_norm, one_mul] at hcs
    exact ⟨rfl, by nlinarith [norm_nonneg ⟪ψ, f⟫_ℂ, norm_nonneg f]⟩
  have hγ_nuc : γ.nuclearENorm = 1 := by
    simp [γ, ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, hψ_norm]
  have hγ_tr : γ.nuclearENorm ≠ ∞ := by rw [hγ_nuc]; exact ENNReal.one_ne_top
  let φ_seq : ℕ → Lp ℂ 2 (volume : Measure E) := fun n ↦ if n = 0 then ψ else 0
  let lam_seq : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hspec_nn (n : ℕ) : 0 ≤ lam_seq n := by dsimp only [lam_seq]; split_ifs <;> norm_num
  have hspec_norm (n : ℕ) (hn : lam_seq n ≠ 0) : ‖φ_seq n‖ = 1 := by
    dsimp only [lam_seq, φ_seq] at hn ⊢; split_ifs at hn ⊢ with h0
    exacts [hψ_norm, absurd rfl hn]
  have hspec_orth (i j : ℕ) (hij : i ≠ j) : ⟪φ_seq i, φ_seq j⟫_ℂ = 0 := by
    dsimp only [φ_seq]; split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    all_goals simp
  have hspec_quad (f : Lp ℂ 2 (volume : Measure E)) :
      HasSum (fun n ↦ lam_seq n * ‖⟪φ_seq n, f⟫_ℂ‖ ^ 2) (⟪f, γ f⟫_ℂ).re := by
    have hre : (⟪f, γ f⟫_ℂ).re = ‖⟪ψ, f⟫_ℂ‖ ^ 2 := by
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm ψ f, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]; convert hasSum_ite_eq 0 (‖⟪ψ, f⟫_ℂ‖ ^ 2) with n
    dsimp only [lam_seq, φ_seq]; split_ifs <;> simp
  have hkin_eq : kineticEnergyENorm γ = ENNReal.ofReal (dirichletEnergy u) := by
    rw [kineticEnergyENorm_eq_tsum_fourier hγ_pos hγ_tr hspec_nn hspec_norm hspec_orth hspec_quad,
      tsum_eq_single 0 (fun n hn ↦ by simp [lam_seq, hn])]
    simp only [lam_seq, φ_seq, ↓reduceIte, ENNReal.ofReal_one, one_mul, ψ]
    exact lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy u
  have hdir_u_pos : 0 < dirichletEnergy u := by
    have hre_u : u.re = c • u₀.re := by
      rw [show u = (c : ℂ) • u₀ from rfl, TauCeti.W12Complex.re_smul]; simp
    have him_u : u.im = c • u₀.im := by
      rw [show u = (c : ℂ) • u₀ from rfl, TauCeti.W12Complex.im_smul]; simp
    rw [dirichletEnergy_def, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
      hre_u, him_u, map_smul, map_smul,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c), mul_pow, mul_pow,
      ← mul_add, ← TauCeti.W12Complex.gradRe_def, ← TauCeti.W12Complex.gradIm_def,
      ← dirichletEnergy_def]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hnorm_pos)) hdir_pos
  refine ⟨γ, hγ_pos, hγ_le, hγ_tr, by rw [hkin_eq]; exact ENNReal.ofReal_ne_top,
    by rwa [kineticEnergy_def, hkin_eq, ENNReal.toReal_ofReal (dirichletEnergy_nonneg u)],
    by rw [integral_oneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr, hγ_nuc, ENNReal.toReal_one]
       exact zero_lt_one⟩

end Euclidean

end LiebThirring

end
