module

public import PaperLib.Analysis.PositiveDefinite.MercerTrace

import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Mercer Diagonal Bessel Bounds, Uniform Convergence, and Hilbert–Schmidt Parseval Identity

On a compact metric space `X` equipped with a finite open-positive Borel measure `μ`, this module
establishes the diagonal Bessel bound, row-wise and joint uniform convergence (via Dini's theorem),
and the Hilbert–Schmidt Parseval identity for continuous `L²(μ)`-orthonormal positive eigenfunction
families of continuous positive-semidefinite kernels `K : C(X × X, ℝ)`:

1. **Diagonal Bessel inequality and summability (`MeasureTheory.mercer_diag_sum_le_and_summable`)**:
   finite diagonal sums `∑ r ∈ f, lam r * φ r x ^ 2` are bounded by `K (x, x)`, and `(lam r)`,
   `(lam r * φ r x ^ 2)`, `(|lam r * φ r x * φ r y|)`, and `(lam r * φ r x * φ r y)` are summable.
2. **Row-wise and joint uniform convergence (`MeasureTheory.tendstoUniformly_mercer_row`,
   `MeasureTheory.tendstoUniformly_mercer_of_hasSum`)**: Cauchy–Schwarz on positive-semidefinite
   tails yields row-wise uniform convergence, and Dini's theorem upgrades pointwise `HasSum` to
   `TendstoUniformly` on `X × X`.
3. **Hilbert–Schmidt Parseval identity
   (`MeasureTheory.hilbertSchmidt_tsum_sq_of_mercer_tendstoUniformly`)**: uniform Mercer convergence
   implies `∑' r, lam r ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ`.

## Main declarations

- `MeasureTheory.mercer_diag_sum_le_and_summable`
- `MeasureTheory.tendstoUniformly_mercer_row`
- `MeasureTheory.tendstoUniformly_mercer_of_hasSum`
- `MeasureTheory.hilbertSchmidt_tsum_sq_of_mercer_tendstoUniformly`
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

universe u

namespace MeasureTheory

section MercerBesselCompact

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private lemma continuousMap_integrable_bessel (f : C(X, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm_bessel {K : C(X × X, ℝ)}
    (hK_symm : ∀ x y, K (x, y) = K (y, x)) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq (adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with p hp hpswap
  change starRingEnd ℝ ((K.toLp 2 (μ.prod μ) ℝ) p.swap) = (K.toLp 2 (μ.prod μ) ℝ) p
  have hpswap' : (K.toLp 2 (μ.prod μ) ℝ) p.swap = K p.swap := hpswap
  rw [hpswap', hp, RCLike.conj_to_real, Prod.swap, hK_symm]

private lemma hilbertSchmidtIntegralCLM_rankOne_continuousMap_bessel (φ ψ : C(X, ℝ))
    (u : Lp ℝ 2 μ) :
    hilbertSchmidtIntegralCLM
        ((⟨fun p : X × X ↦ φ p.1 * ψ p.2,
          (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩ :
          C(X × X, ℝ)).toLp 2 (μ.prod μ) ℝ) u =
      ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ • φ.toLp 2 μ ℝ := by
  set P : C(X × X, ℝ) := ⟨fun p : X × X ↦ φ p.1 * ψ p.2,
    (φ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)⟩
  have hinner : ⟪ψ.toLp 2 μ ℝ, u⟫_ℝ = ∫ y : X, ψ y * u y ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (P.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    Lp.coeFn_smul (⟪ψ.toLp 2 μ ℝ, u⟫_ℝ) (φ.toLp 2 μ ℝ),
    φ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with x hx hsmul hφ
  have hint : (∫ y : X, (P.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) =
      ∫ y : X, φ x * (ψ y * u y) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hx] with y hy
    rw [hy]; dsimp only [P, ContinuousMap.coe_mk]; ring
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hφ, smul_eq_mul, hinner, mul_comm]

private lemma inner_lp_continuousMap_eq_integral_bessel {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (v : Lp ℝ 2 ν) (g : C(α, ℝ)) :
    ⟪v, g.toLp 2 ν ℝ⟫_ℝ = ∫ y : α, g y * v y ∂ν := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ)] with y hy
  rw [hy, RCLike.inner_apply, RCLike.conj_to_real]

private lemma integral_mul_continuousMap_eq_inner_bessel {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (φ ψ : C(α, ℝ)) :
    ∫ x : α, φ x * ψ x ∂ν = ⟪φ.toLp 2 ν ℝ, ψ.toLp 2 ν ℝ⟫_ℝ := by
  rw [inner_lp_continuousMap_eq_integral_bessel]; exact integral_congr_ae <|
    (φ.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ)).mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]

private lemma hilbertSchmidtIntegralCLM_toLp_of_eigenfunction_bessel (K : C(X × X, ℝ))
    (ψ : C(X, ℝ)) (nu : ℝ) (heig : ∀ x, ∫ y, K (x, y) * ψ y ∂μ = nu * ψ x) :
    hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (ψ.toLp 2 μ ℝ) =
      nu • ψ.toLp 2 μ ℝ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) (ψ.toLp 2 μ ℝ),
    Lp.coeFn_smul nu (ψ.toLp 2 μ ℝ), ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ),
    Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))]
    with x hTKx hsmul hψx hKx
  rw [hTKx, hsmul, Pi.smul_apply, smul_eq_mul, hψx, ← heig x]
  refine integral_congr_ae ?_
  filter_upwards [hKx, ψ.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hKxy hψy
  rw [hKxy, hψy]

private lemma tendsto_tsum_compl_atTop_zero_bessel {ι : Type*} {g : ι → ℝ} (hg : Summable g) :
    Tendsto (fun f : Finset ι ↦ ∑' r : ↥(f : Set ι)ᶜ, g r.val) atTop (𝓝 0) := by
  have hlim : Tendsto (fun f : Finset ι ↦ (∑' r, g r) - ∑ r ∈ f, g r) atTop
      (𝓝 ((∑' r, g r) - ∑' r, g r)) := tendsto_const_nhds.sub hg.hasSum
  rw [sub_self] at hlim
  refine hlim.congr fun f ↦ ?_
  rw [← hg.sum_add_tsum_compl (s := f), add_sub_cancel_left]

private lemma abs_tsum_le_tsum_abs_bessel {α : Type*} {g : α → ℝ}
    (hg : Summable fun a ↦ |g a|) : |∑' a : α, g a| ≤ ∑' a : α, |g a| := by
  have hg' : Summable g := hg.of_abs
  rw [abs_le]
  refine ⟨?_, hg'.tsum_mono hg fun a ↦ le_abs_self (g a)⟩
  rw [← tsum_neg]
  exact hg.neg.tsum_mono hg' fun a ↦ neg_abs_le (g a)

private lemma sq_tsum_compl_abs_mul_le_bessel {ι : Type*} {lam : ι → ℝ}
    (hlam_pos : ∀ r, 0 < lam r) {u v : ι → ℝ} (hu_diag : Summable (fun r ↦ lam r * u r ^ 2))
    (hv_diag : Summable (fun r ↦ lam r * v r ^ 2))
    (huv_abs : Summable (fun r ↦ |lam r * u r * v r|)) (f : Finset ι) :
    (∑' r : ↥(f : Set ι)ᶜ, |lam r.val * u r.val * v r.val|) ^ 2 ≤
      (∑' r : ↥(f : Set ι)ᶜ, lam r.val * u r.val ^ 2) *
        (∑' r : ↥(f : Set ι)ᶜ, lam r.val * v r.val ^ 2) := by
  have hfin_le : ∀ g : Finset ↥(f : Set ι)ᶜ,
      (∑ r ∈ g, |lam r.val * u r.val * v r.val|) ^ 2 ≤
        (∑' r : ↥(f : Set ι)ᶜ, lam r.val * u r.val ^ 2) *
          (∑' r : ↥(f : Set ι)ᶜ, lam r.val * v r.val ^ 2) := fun g ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq g
      (fun r ↦ Real.sqrt (lam r.val) * |u r.val|) (fun r ↦ Real.sqrt (lam r.val) * |v r.val|)
    have h1 : ∑ r ∈ g, (Real.sqrt (lam r.val) * |u r.val|) * (Real.sqrt (lam r.val) * |v r.val|) =
        ∑ r ∈ g, |lam r.val * u r.val * v r.val| :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (hlam_pos r.val)]
        calc Real.sqrt (lam r.val) * |u r.val| * (Real.sqrt (lam r.val) * |v r.val|)
            = (Real.sqrt (lam r.val) * Real.sqrt (lam r.val)) * |u r.val| * |v r.val| := by ring
          _ = lam r.val * |u r.val| * |v r.val| := by rw [Real.mul_self_sqrt (hlam_pos r.val).le]
    have h2 : ∑ r ∈ g, (Real.sqrt (lam r.val) * |u r.val|) ^ 2 = ∑ r ∈ g, lam r.val * u r.val ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam_pos r.val).le, sq_abs]
    have h3 : ∑ r ∈ g, (Real.sqrt (lam r.val) * |v r.val|) ^ 2 = ∑ r ∈ g, lam r.val * v r.val ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam_pos r.val).le, sq_abs]
    rw [h1, h2, h3] at hcs
    exact hcs.trans (mul_le_mul
      ((hu_diag.subtype _).sum_le_tsum g fun _ _ ↦ mul_nonneg (hlam_pos _).le (sq_nonneg _))
      ((hv_diag.subtype _).sum_le_tsum g fun _ _ ↦ mul_nonneg (hlam_pos _).le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hlam_pos _).le (sq_nonneg _))
      (tsum_nonneg fun _ ↦ mul_nonneg (hlam_pos _).le (sq_nonneg _)))
  exact le_of_tendsto ((huv_abs.subtype _).hasSum.pow 2) (Eventually.of_forall hfin_le)

/-- **Mercer diagonal Bessel inequality and summability**: for any continuous `L²(μ)`-orthonormal
family `(lam, φ)` of positive eigenfunctions of a continuous positive-semidefinite kernel
`K : C(X × X, ℝ)`, every finite diagonal sum `∑ r ∈ f, lam r * φ r x ^ 2` is bounded by `K (x, x)`,
and `(lam r)`, `(lam r * φ r x ^ 2)`, `(|lam r * φ r x * φ r y|)`, and `(lam r * φ r x * φ r y)`
are all summable. -/
theorem mercer_diag_sum_le_and_summable [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (φ : ι → C(X, ℝ)) (hlam_pos : ∀ r, 0 < lam r)
    (hφ_orth : ∀ r₁ r₂, ∫ x, φ r₁ x * φ r₂ x ∂μ = if r₁ = r₂ then 1 else 0)
    (hφ_eig : ∀ r x, ∫ y, K (x, y) * φ r y ∂μ = lam r * φ r x) :
    (∀ (f : Finset ι) (x : X), (∑ r ∈ f, lam r * φ r x ^ 2) ≤ K (x, x)) ∧
      Summable lam ∧
      (∀ x, Summable (fun r : ι ↦ lam r * φ r x ^ 2)) ∧
      (∀ x y, Summable (fun r : ι ↦ |lam r * φ r x * φ r y|)) ∧
      (∀ x y, Summable (fun r : ι ↦ lam r * φ r x * φ r y)) := by
  have hK_symm : ∀ x y, K (x, y) = K (y, x) := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  set K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  set T_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (μ := μ) (K := K) hK_psd
  let v : ι → Lp ℝ 2 μ := fun r ↦ (φ r).toLp 2 μ ℝ
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro r₁ r₂
    rw [← integral_mul_continuousMap_eq_inner_bessel (ν := μ)]; exact hφ_orth r₁ r₂
  have hTv (r : ι) : T_K (v r) = lam r • v r :=
    hilbertSchmidtIntegralCLM_toLp_of_eigenfunction_bessel K (φ r) (lam r) (hφ_eig r)
  have hdiag_fin_le (f : Finset ι) (x : X) : (∑ r ∈ f, lam r * φ r x ^ 2) ≤ K (x, x) := by
    let P_i (r : ι) : C(X × X, ℝ) :=
      ⟨fun p ↦ φ r p.1 * φ r p.2,
        ((φ r).continuous.comp continuous_fst).mul ((φ r).continuous.comp continuous_snd)⟩
    let R_f : C(X × X, ℝ) := K - ∑ r ∈ f, lam r • P_i r
    have hRf_symm (a b : X) : R_f (a, b) = R_f (b, a) := by
      simp only [R_f, sub_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul, P_i, ContinuousMap.coe_mk, hK_symm a b]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hTR_apply (u : Lp ℝ 2 μ) :
        hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ) u =
          T_K u - ∑ r ∈ f, (lam r * ⟪v r, u⟫_ℝ) • v r := by
      simp only [R_f, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hilbertSchmidtIntegralCLM_rankOne_continuousMap_bessel, smul_smul]
    have hTR_pos : (hilbertSchmidtIntegralCLM (R_f.toLp 2 (μ.prod μ) ℝ)).IsPositive := by
      rw [ContinuousLinearMap.isPositive_iff']
      refine ⟨isSelfAdjoint_hilbertSchmidtIntegralCLM_toLp_of_symm_bessel hRf_symm, fun u ↦ ?_⟩
      rw [real_inner_comm, hTR_apply]
      let u_proj : Lp ℝ 2 μ := ∑ r ∈ f, ⟪v r, u⟫_ℝ • v r
      let u_rem : Lp ℝ 2 μ := u - u_proj
      have hu_rem_orth (r : ι) (hr : r ∈ f) : ⟪v r, u_rem⟫_ℝ = 0 := by
        simp only [u_rem, u_proj, inner_sub_right, inner_sum, inner_smul_right]
        have hterm (j : ι) : ⟪v j, u⟫_ℝ * ⟪v r, v j⟫_ℝ = if j = r then ⟪v r, u⟫_ℝ else 0 := by
          by_cases hjr : j = r
          · subst hjr; simp [hv_orth.1]
          · simp [hjr, hv_orth.inner_eq_zero (Ne.symm hjr)]
        simp_rw [hterm, Finset.sum_ite_eq' f r]; simp [hr]
      have hTK_proj : T_K u_proj = ∑ r ∈ f, (lam r * ⟪v r, u⟫_ℝ) • v r := by
        simp only [u_proj, map_sum, map_smul, hTv, smul_smul, mul_comm]
      have hproj_orth_TK : ⟪u_proj, T_K u_rem⟫_ℝ = 0 := by
        refine (hTK_pos.isSymmetric u_proj u_rem).symm.trans ?_
        change ⟪T_K u_proj, u_rem⟫_ℝ = 0; rw [hTK_proj, sum_inner]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [inner_smul_left, RCLike.conj_to_real, hu_rem_orth r hr, mul_zero]
      rw [← hTK_proj, ← map_sub]; nth_rw 1 [(sub_add_cancel u u_proj).symm]
      rw [inner_add_left, add_comm ⟪u_rem, _⟫_ℝ, hproj_orth_TK, zero_add]
      exact hTK_pos.inner_nonneg_right u_rem
    have h0 := (posSemidef_of_isPositive_hilbertSchmidtIntegralCLM
      hRf_symm hTR_pos 1 ![x]).dotProduct_mulVec_nonneg ![1]
    simp only [R_f, P_i, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, ContinuousMap.coe_mk, dotProduct, Matrix.mulVec,
      Matrix.of_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Pi.star_apply,
      RCLike.star_def, RCLike.conj_to_real, mul_one, one_mul, sub_nonneg] at h0
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ by ring)) h0
  have hdiag_summ (x : X) : Summable (fun r : ι ↦ lam r * φ r x ^ 2) :=
    summable_of_sum_le (fun r ↦ mul_nonneg (hlam_pos r).le (sq_nonneg _)) fun f ↦ hdiag_fin_le f x
  have habs_summ (x y : X) : Summable (fun r : ι ↦ |lam r * φ r x * φ r y|) := by
    have hKxx : 0 ≤ K (x, x) := by
      simpa using hdiag_fin_le ∅ x
    refine summable_of_sum_le (c := Real.sqrt (K (x, x) * K (y, y)))
      (fun _ ↦ abs_nonneg _) fun f ↦ ?_
    have hcs : (∑ r ∈ f, |lam r * φ r x * φ r y|) ^ 2 ≤ K (x, x) * K (y, y) := by
      have hrew : ∑ r ∈ f, |lam r * φ r x * φ r y| =
          ∑ r ∈ f, (Real.sqrt (lam r) * |φ r x|) * (Real.sqrt (lam r) * |φ r y|) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (hlam_pos r)]
        calc lam r * |φ r x| * |φ r y|
            = (Real.sqrt (lam r) * Real.sqrt (lam r)) * |φ r x| * |φ r y| := by
              rw [Real.mul_self_sqrt (hlam_pos r).le]
          _ = (Real.sqrt (lam r) * |φ r x|) * (Real.sqrt (lam r) * |φ r y|) := by ring
      rw [hrew]
      calc (∑ r ∈ f, (Real.sqrt (lam r) * |φ r x|) * (Real.sqrt (lam r) * |φ r y|)) ^ 2
          ≤ (∑ r ∈ f, (Real.sqrt (lam r) * |φ r x|) ^ 2) *
              (∑ r ∈ f, (Real.sqrt (lam r) * |φ r y|) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq f _ _
        _ = (∑ r ∈ f, lam r * φ r x ^ 2) * (∑ r ∈ f, lam r * φ r y ^ 2) := by
            congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
              rw [mul_pow, Real.sq_sqrt (hlam_pos r).le, sq_abs]
        _ ≤ K (x, x) * K (y, y) :=
            mul_le_mul (hdiag_fin_le f x) (hdiag_fin_le f y)
              (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam_pos r).le (sq_nonneg _)) hKxx
    exact Real.le_sqrt_of_sq_le hcs
  have hlam_sum : Summable lam := by
    refine summable_of_sum_le (c := ∫ x, K (x, x) ∂μ) (fun r ↦ (hlam_pos r).le) fun f ↦ ?_
    have hdiag_int : Integrable (fun x : X ↦ K (x, x)) μ :=
      continuousMap_integrable_bessel
        ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
    have hterm_int (r : ι) : Integrable (fun x : X ↦ lam r * φ r x ^ 2) μ :=
      continuousMap_integrable_bessel ⟨_, ((φ r).continuous.pow 2).const_mul _⟩
    have hle_int := integral_mono (integrable_finsetSum f fun r _ ↦ hterm_int r) hdiag_int
      (hdiag_fin_le f)
    rw [integral_finsetSum f fun r _ ↦ hterm_int r] at hle_int
    have heq : ∑ r ∈ f, (∫ x, lam r * φ r x ^ 2 ∂μ) = ∑ r ∈ f, lam r :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [integral_const_mul, show (fun x ↦ φ r x ^ 2) = fun x ↦ φ r x * φ r x from
          funext fun x ↦ sq _, hφ_orth r r]
        simp
    exact heq ▸ hle_int
  exact ⟨hdiag_fin_le, hlam_sum, hdiag_summ, habs_summ, fun x y ↦ (habs_summ x y).of_abs⟩

omit [MeasurableSpace X] [BorelSpace X] μ [IsFiniteMeasure μ] in
/-- **Row-wise uniform convergence of Mercer series**: for fixed `x : X`, the partial sums
`y ↦ ∑ r ∈ f, lam r * φ r x * φ r y` converge uniformly on `X` to `∑' r, lam r * φ r x * φ r y`. -/
theorem tendstoUniformly_mercer_row {ι : Type*} (K : C(X × X, ℝ))
    (lam : ι → ℝ) (φ : ι → C(X, ℝ)) (hlam_pos : ∀ r, 0 < lam r)
    (hdiag_fin_le : ∀ (f : Finset ι) (x : X), (∑ r ∈ f, lam r * φ r x ^ 2) ≤ K (x, x))
    (hdiag_summ : ∀ x, Summable (fun r : ι ↦ lam r * φ r x ^ 2))
    (habs_summ : ∀ x y, Summable (fun r : ι ↦ |lam r * φ r x * φ r y|))
    (hterm_summ : ∀ x y, Summable (fun r : ι ↦ lam r * φ r x * φ r y)) (x : X) :
    TendstoUniformly (fun f : Finset ι ↦ fun y : X ↦ ∑ r ∈ f, lam r * φ r x * φ r y)
      (fun y ↦ ∑' r : ι, lam r * φ r x * φ r y) atTop := by
  classical
  rcases isEmpty_or_nonempty X with hempty | hne
  · rw [Metric.tendstoUniformly_iff]; intro ε _; exact Eventually.of_forall fun _ y ↦ hempty.elim y
  obtain ⟨x₀⟩ := hne
  obtain ⟨M, hM_pos, hK_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ a b : X, |K (a, b)| ≤ M := by
    obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn ⟨(x₀, x₀), Set.mem_univ _⟩
      (continuous_abs.comp K.continuous).continuousOn
    refine ⟨|K p₀| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one, fun a b ↦ ?_⟩
    exact (hp₀ (Set.mem_univ (a, b))).trans (le_add_of_nonneg_right zero_le_one)
  have hdiag_bd (z : X) : (∑' r : ι, lam r * φ r z ^ 2) ≤ M :=
    (hdiag_summ z).tsum_le_of_sum_le fun f ↦
      (hdiag_fin_le f z).trans ((le_abs_self _).trans (hK_bd z z))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_tsum_compl_atTop_zero_bessel (hdiag_summ x)).eventually
    (eventually_lt_nhds (div_pos (sq_pos_of_pos hε) hM_pos))] with f hf y
  have hdiff : (∑' r : ι, lam r * φ r x * φ r y) - (∑ r ∈ f, lam r * φ r x * φ r y) =
      ∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x * φ r.val y := by
    rw [← (hterm_summ x y).sum_add_tsum_compl (s := f), add_sub_cancel_left]
  rw [Real.dist_eq, hdiff]
  have hy_tail : (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val y ^ 2) ≤ M := by
    have hsum := (hdiag_summ y).sum_add_tsum_compl (s := f)
    have hfin_nn : 0 ≤ ∑ r ∈ f, lam r * φ r y ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam_pos r).le (sq_nonneg _)
    linarith [hdiag_bd y]
  have hsq_lt : |∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x * φ r.val y| ^ 2 < ε ^ 2 :=
    calc |∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x * φ r.val y| ^ 2
        ≤ (∑' r : ↥(f : Set ι)ᶜ, |lam r.val * φ r.val x * φ r.val y|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _)
            (abs_tsum_le_tsum_abs_bessel ((habs_summ x y).subtype _)) 2
      _ ≤ (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x ^ 2) *
            (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val y ^ 2) :=
          sq_tsum_compl_abs_mul_le_bessel hlam_pos (hdiag_summ x) (hdiag_summ y) (habs_summ x y) f
      _ ≤ (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x ^ 2) * M :=
          mul_le_mul_of_nonneg_left hy_tail
            (tsum_nonneg fun _ ↦ mul_nonneg (hlam_pos _).le (sq_nonneg _))
      _ < (ε ^ 2 / M) * M := mul_lt_mul_of_pos_right hf hM_pos
      _ = ε ^ 2 := div_mul_cancel₀ _ hM_pos.ne'
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

omit [MeasurableSpace X] [BorelSpace X] μ [IsFiniteMeasure μ] in
/-- **Joint uniform convergence of Mercer series via Dini's theorem**: pointwise `HasSum` to
`K (x, y)` together with diagonal Bessel bounds implies `TendstoUniformly` on `X × X`. -/
theorem tendstoUniformly_mercer_of_hasSum {ι : Type*} (K : C(X × X, ℝ))
    (lam : ι → ℝ) (φ : ι → C(X, ℝ)) (hlam_pos : ∀ r, 0 < lam r)
    (hdiag_fin_le : ∀ (f : Finset ι) (x : X), (∑ r ∈ f, lam r * φ r x ^ 2) ≤ K (x, x))
    (hdiag_summ : ∀ x, Summable (fun r : ι ↦ lam r * φ r x ^ 2))
    (habs_summ : ∀ x y, Summable (fun r : ι ↦ |lam r * φ r x * φ r y|))
    (hterm_summ : ∀ x y, Summable (fun r : ι ↦ lam r * φ r x * φ r y))
    (hhasSum : ∀ x y, HasSum (fun r : ι ↦ lam r * φ r x * φ r y) (K (x, y))) :
    TendstoUniformly
      (fun f : Finset ι ↦ fun p : X × X ↦ ∑ r ∈ f, lam r * φ r p.1 * φ r p.2) K atTop := by
  classical
  rcases isEmpty_or_nonempty X with hempty | hne
  · rw [Metric.tendstoUniformly_iff]
    intro ε _
    exact Eventually.of_forall fun _ p ↦ hempty.elim p.1
  obtain ⟨x₀⟩ := hne
  obtain ⟨M, hM_pos, hK_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ z : X, K (z, z) ≤ M := by
    obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, Set.mem_univ _⟩
      (K.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
    refine ⟨max (K (z₀, z₀)) 0 + 1, by positivity, fun z ↦ ?_⟩
    exact (hz₀ (Set.mem_univ z)).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  let D : Finset ι → X → ℝ := fun f x ↦ ∑ r ∈ f, lam r * φ r x ^ 2
  have hD_mono : Monotone D := fun f₁ f₂ hf x ↦
    Finset.sum_le_sum_of_subset_of_nonneg hf fun r _ _ ↦ mul_nonneg (hlam_pos r).le (sq_nonneg _)
  have hD_lim : ∀ x : X, Tendsto (fun f : Finset ι ↦ D f x) atTop (𝓝 (K (x, x))) := fun x ↦
    (hhasSum x x).congr_fun fun r ↦ by ring
  have hD_unif : TendstoUniformly D (fun x : X ↦ K (x, x)) atTop :=
    Monotone.tendstoUniformly_of_forall_tendsto (fun f ↦ by dsimp only [D]; fun_prop) hD_mono
      (by fun_prop) hD_lim
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.1 hD_unif) (ε ^ 2 / M)
    (div_pos (sq_pos_of_pos hε) hM_pos)] with f hf ⟨x, y⟩
  dsimp only
  have htail_x : (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x ^ 2) < ε ^ 2 / M := by
    have hsum := (hdiag_summ x).sum_add_tsum_compl (s := f)
    have htsum : (∑' r : ι, lam r * φ r x ^ 2) = K (x, x) := by
      rw [← (hhasSum x x).tsum_eq]; exact tsum_congr fun r ↦ by ring
    have hdist : K (x, x) - ∑ r ∈ f, lam r * φ r x ^ 2 < ε ^ 2 / M := by
      have h1 := hf x
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hdiag_fin_le f x))] at h1
      exact h1
    linarith
  have htail_y : (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val y ^ 2) ≤ M := by
    have hsum := (hdiag_summ y).sum_add_tsum_compl (s := f)
    have hfin_nn : 0 ≤ ∑ r ∈ f, lam r * φ r y ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam_pos r).le (sq_nonneg _)
    have htsum : (∑' r : ι, lam r * φ r y ^ 2) = K (y, y) := by
      rw [← (hhasSum y y).tsum_eq]; exact tsum_congr fun r ↦ by ring
    linarith [hK_bd y]
  have hdiff : K (x, y) - ∑ r ∈ f, lam r * φ r x * φ r y =
      ∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x * φ r.val y := by
    rw [← (hhasSum x y).tsum_eq, ← (hterm_summ x y).sum_add_tsum_compl (s := f),
      add_sub_cancel_left]
  rw [Real.dist_eq, hdiff]
  have hsq_lt : |∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x * φ r.val y| ^ 2 < ε ^ 2 :=
    calc |∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x * φ r.val y| ^ 2
        ≤ (∑' r : ↥(f : Set ι)ᶜ, |lam r.val * φ r.val x * φ r.val y|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _)
            (abs_tsum_le_tsum_abs_bessel ((habs_summ x y).subtype _)) 2
      _ ≤ (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x ^ 2) *
            (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val y ^ 2) :=
          sq_tsum_compl_abs_mul_le_bessel hlam_pos (hdiag_summ x) (hdiag_summ y) (habs_summ x y) f
      _ ≤ (∑' r : ↥(f : Set ι)ᶜ, lam r.val * φ r.val x ^ 2) * M :=
          mul_le_mul_of_nonneg_left htail_y
            (tsum_nonneg fun _ ↦ mul_nonneg (hlam_pos _).le (sq_nonneg _))
      _ < (ε ^ 2 / M) * M := mul_lt_mul_of_pos_right htail_x hM_pos
      _ = ε ^ 2 := div_mul_cancel₀ _ hM_pos.ne'
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- **Hilbert–Schmidt Parseval identity for uniform Mercer expansions**: if `φ` is
`L²(μ)`-orthonormal and `∑ r ∈ f, lam r * φ r p.1 * φ r p.2` converges uniformly to `K` on
`X × X`, then `∑' r, lam r ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ`. -/
theorem hilbertSchmidt_tsum_sq_of_mercer_tendstoUniformly {ι : Type*} [DecidableEq ι]
    (K : C(X × X, ℝ)) (lam : ι → ℝ) (φ : ι → C(X, ℝ))
    (hφ_orth : ∀ r₁ r₂, ∫ x, φ r₁ x * φ r₂ x ∂μ = if r₁ = r₂ then 1 else 0)
    (hunif : TendstoUniformly
      (fun f : Finset ι ↦ fun p : X × X ↦ ∑ r ∈ f, lam r * φ r p.1 * φ r p.2) K atTop) :
    ∑' r : ι, lam r ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ := by
  let Ψ : ι → C(X × X, ℝ) := fun r ↦
    ⟨fun p ↦ φ r p.1 * φ r p.2,
      ((φ r).continuous.comp continuous_fst).mul ((φ r).continuous.comp continuous_snd)⟩
  let b : ι → Lp ℝ 2 (μ.prod μ) := fun r ↦ (Ψ r).toLp 2 (μ.prod μ) ℝ
  have hb_orth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]; intro r₁ r₂
    rw [← integral_mul_continuousMap_eq_inner_bessel (ν := μ.prod μ) (Ψ r₁) (Ψ r₂)]
    have hint : (∫ p : X × X, Ψ r₁ p * Ψ r₂ p ∂(μ.prod μ)) =
        (∫ x : X, φ r₁ x * φ r₂ x ∂μ) * (∫ y : X, φ r₁ y * φ r₂ y ∂μ) := by
      have hrew : (fun p : X × X ↦ Ψ r₁ p * Ψ r₂ p) =
          fun p ↦ (φ r₁ p.1 * φ r₂ p.1) * (φ r₁ p.2 * φ r₂ p.2) := by
        ext p; simp only [Ψ, ContinuousMap.coe_mk]; ring
      rw [hrew, integral_prod_mul (fun x ↦ φ r₁ x * φ r₂ x) (fun y ↦ φ r₁ y * φ r₂ y)]
    rw [hint, hφ_orth r₁ r₂]; split_ifs <;> simp
  let K_Lp : Lp ℝ 2 (μ.prod μ) := K.toLp 2 (μ.prod μ) ℝ
  let S : Finset ι → C(X × X, ℝ) := fun f ↦
    ⟨fun p : X × X ↦ ∑ r ∈ f, lam r * φ r p.1 * φ r p.2, by fun_prop⟩
  have hS_toLp (f : Finset ι) : (S f).toLp 2 (μ.prod μ) ℝ = ∑ r ∈ f, lam r • b r := by
    refine Lp.ext ?_
    have hsum_ae : ((∑ r ∈ f, lam r • b r : Lp ℝ 2 (μ.prod μ)) : X × X → ℝ) =ᵐ[μ.prod μ]
        fun p ↦ ∑ r ∈ f, lam r * Ψ r p := by
      induction f using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 (μ.prod μ)] with p hp
        rw [hp]; simp
      | insert a f ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (lam a • b a) (∑ r ∈ f, lam r • b r),
          Lp.coeFn_smul (lam a) (b a),
          (Ψ a).coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ), ih] with p hadd hsmul hΨ ihp
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hΨ, ihp,
          Finset.sum_insert ha]
    filter_upwards [(S f).coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ), hsum_ae] with p hS hp
    rw [hS, hp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Ψ, ContinuousMap.coe_mk]; ring
  have hS_tendsto : Tendsto (fun f : Finset ι ↦ ∑ r ∈ f, lam r • b r) atTop (𝓝 K_Lp) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmeas_pos : 0 < (μ.prod μ).real Set.univ + 1 :=
      add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
    set δ : ℝ := ε / Real.sqrt ((μ.prod μ).real Set.univ + 1)
    have hδ_pos : 0 < δ := div_pos hε (Real.sqrt_pos.2 hmeas_pos)
    filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) δ hδ_pos] with f hf
    rw [dist_eq_norm, ← hS_toLp f]
    have hdiff_toLp : (S f).toLp 2 (μ.prod μ) ℝ - K_Lp = (S f - K).toLp 2 (μ.prod μ) ℝ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((S f).toLp 2 (μ.prod μ) ℝ) K_Lp,
        (S f).coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
        K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
        (S f - K).coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hsub hS hK hSK
      rw [hsub, Pi.sub_apply, hS, hK, hSK, sub_apply]
    rw [hdiff_toLp]
    have hnorm_sq : ‖(S f - K).toLp 2 (μ.prod μ) ℝ‖ ^ 2 < ε ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint : (∫ p : X × X, ⟪((S f - K).toLp 2 (μ.prod μ) ℝ) p,
          ((S f - K).toLp 2 (μ.prod μ) ℝ) p⟫_ℝ ∂(μ.prod μ)) =
          ∫ p : X × X, (S f p - K p) ^ 2 ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        filter_upwards [(S f - K).coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hp
        rw [hp, RCLike.inner_apply, RCLike.conj_to_real, sub_apply, sq]
      rw [hint]
      calc ∫ p : X × X, (S f p - K p) ^ 2 ∂(μ.prod μ)
          ≤ ∫ _ : X × X, δ ^ 2 ∂(μ.prod μ) :=
            integral_mono (((S f - K) ^ 2).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun p ↦ by
                have hp : |S f p - K p| ≤ δ := by
                  rw [abs_sub_comm, ← Real.dist_eq]
                  exact (hf p).le
                rw [← sq_abs (S f p - K p)]
                exact pow_le_pow_left₀ (abs_nonneg _) hp 2
        _ = δ ^ 2 * (μ.prod μ).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ < δ ^ 2 * ((μ.prod μ).real Set.univ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (sq_pos_of_pos hδ_pos)
        _ = ε ^ 2 := by
            dsimp only [δ]; rw [div_pow, Real.sq_sqrt hmeas_pos.le]
            exact div_mul_cancel₀ (ε ^ 2) hmeas_pos.ne'
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq
  have hnorm_sum (f : Finset ι) : ‖∑ r ∈ f, lam r • b r‖ ^ 2 = ∑ r ∈ f, lam r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
    have hterm (r₂ : ι) : ⟪b r₁, lam r₂ • b r₂⟫_ℝ = if r₂ = r₁ then lam r₁ else 0 := by
      rw [inner_smul_right]
      by_cases h12 : r₂ = r₁
      · subst h12; simp [hb_orth.1 r₂]
      · have h0 : ⟪b r₁, b r₂⟫_ℝ = 0 := hb_orth.inner_eq_zero (Ne.symm h12)
        simp [h12, h0]
    have hite : (if r₁ ∈ f then lam r₁ else 0) = lam r₁ := by split_ifs; rfl
    simp_rw [hterm, Finset.sum_ite_eq' f r₁, hite, sq]
  have hhasSum_sq : HasSum (fun r : ι ↦ lam r ^ 2) (‖K_Lp‖ ^ 2) := by
    change Tendsto (fun f : Finset ι ↦ ∑ r ∈ f, lam r ^ 2) atTop (𝓝 (‖K_Lp‖ ^ 2))
    simp_rw [← hnorm_sum]
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp hS_tendsto
  have hKLp_norm : ‖K_Lp‖ ^ 2 = ∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint : (∫ p : X × X, ⟪K_Lp p, K_Lp p⟫_ℝ ∂(μ.prod μ)) =
        ∫ p : X × X, K p ^ 2 ∂(μ.prod μ) := by
      refine integral_congr_ae ?_
      filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)] with p hp
      rw [hp, RCLike.inner_apply, RCLike.conj_to_real, sq]
    rw [hint]
    exact integral_prod _
      ((K ^ 2).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact hhasSum_sq.tsum_eq.trans hKLp_norm

end MercerBesselCompact

end MeasureTheory

end
