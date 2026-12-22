module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spectral Neumann Heat Kernel and Classical Smooth Heat Semigroup

Constructs the spectral Neumann heat kernel
`p(t, x, y) = ∑' i, exp (-λ_i t) * φ_i x * φ_i y` and the smooth heat semigroup
`u(t, x) = ∑' i, exp (-λ_i t) * ⟨h, φ_i⟩ * φ_i x` from `NeumannEigenbasis`, proves
joint `C^∞` regularity for `t > 0`, termwise time/space differentiation, the classical heat PDE
and homogeneous Neumann boundary condition, integral representation, mass conservation,
Chapman–Kolmogorov, the `L²` contraction semigroup with strong continuity at `t = 0⁺`, and
large-time (`t ≥ 1`) exponential decay at rate `S.gap`.

## Main declarations

* `TauCeti.PDE.neumannHeatKernel`, `TauCeti.PDE.neumannHeatSemigroup`,
  `TauCeti.PDE.neumannHeatOpL2`: spectral Neumann heat kernel, smooth semigroup, and `L²`
  contraction operator.
* `TauCeti.PDE.contDiffAt_neumannHeatKernel_uncurry`,
  `TauCeti.PDE.contDiffAt_neumannHeatSemigroup_uncurry`,
  `TauCeti.PDE.deriv_neumannHeatSemigroup_eq_laplacian`,
  `TauCeti.PDE.neumann_neumannHeatSemigroup`: joint `C^∞` smoothness, heat PDE, and Neumann BC.
* `TauCeti.PDE.neumannHeatSemigroup_eq_integral`,
  `TauCeti.PDE.gradient_neumannHeatSemigroup_eq_integral`,
  `TauCeti.PDE.integral_neumannHeatKernel_eq_one`,
  `TauCeti.PDE.chapmanKolmogorov_neumannHeatKernel`: integral representations and identities.
* `TauCeti.PDE.exists_neumannHeatKernel_largeTime_bound`,
  `TauCeti.PDE.exists_gradient_neumannHeatKernel_largeTime_bound`: large-time exponential decay.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace TauCeti.PDE

public section

noncomputable section

/-! ### Section 1: Analytic Helpers for Smooth Spectral Series -/

section SmoothSeriesHelpers

private lemma countable_idx {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (S : NeumannEigenbasis hn Ω hΩ ρ) :
    Countable S.idx := by
  have hsupp :
      Function.support (fun i : S.idx ↦ (1 + S.eigval i)⁻¹ ^ S.traceOrder) = Set.univ := by
    ext i
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    have hlam := S.eigval_nonneg i
    positivity
  have hc : (Set.univ : Set S.idx).Countable := by
    rw [← hsupp]
    exact S.summable_inv_pow.countable_support
  exact Set.countable_univ_iff.mp hc

private def timeBump (t₀ : ℝ) (ht₀ : 0 < t₀) : ContDiffBump t₀ :=
  ⟨t₀ / 4, t₀ / 2, by linarith, by linarith⟩

private def expNegBump (t₀ : ℝ) (ht₀ : 0 < t₀) (lam : ℝ) (t : ℝ) : ℝ :=
  (timeBump t₀ ht₀) t * Real.exp (-lam * t)

private theorem contDiff_expNegBump {t₀ : ℝ} (ht₀ : 0 < t₀) (lam : ℝ) :
    ContDiff ℝ ∞ (expNegBump t₀ ht₀ lam) :=
  (timeBump t₀ ht₀).contDiff.mul ((contDiff_const.mul contDiff_id).exp)

private theorem expNegBump_eventuallyEq {t₀ : ℝ} (ht₀ : 0 < t₀) (lam : ℝ) :
    expNegBump t₀ ht₀ lam =ᶠ[𝓝 t₀] fun t ↦ Real.exp (-lam * t) := by
  filter_upwards [Metric.closedBall_mem_nhds t₀ (by linarith : (0 : ℝ) < t₀ / 4)] with t ht
  dsimp only [expNegBump]
  rw [(timeBump t₀ ht₀).one_of_mem_closedBall ht, one_mul]

private theorem exists_bound_iteratedFDeriv_expNegBump {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ (k : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ t : ℝ, ‖iteratedFDeriv ℝ k (expNegBump t₀ ht₀ lam) t‖ ≤
        C k * (1 + lam) ^ k * Real.exp (-lam * (t₀ / 2)) := by
  let b : ContDiffBump t₀ := timeBump t₀ ht₀
  have hMb : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.closedBall t₀ (t₀ / 2),
      ‖iteratedFDeriv ℝ j b t‖ ≤ M := fun j ↦ by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall t₀ (t₀ / 2)).exists_bound_of_continuousOn
      ((b.contDiff.continuous_iteratedFDeriv (m := j)
        (WithTop.coe_le_coe.mpr le_top)).continuousOn)
    exact ⟨max 0 M₀, le_max_left _ _, fun t ht ↦ (hM₀ t ht).trans (le_max_right _ _)⟩
  choose Mb hMb_nn hMb_bd using hMb
  refine ⟨fun k ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mb j,
    fun k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hMb_nn j), ?_⟩
  intro k lam hlam t
  by_cases ht : t ∈ Metric.closedBall t₀ (t₀ / 2)
  · have ht_ge : t₀ / 2 ≤ t := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      linarith
    have hexp_le : Real.exp (-lam * t) ≤ Real.exp (-lam * (t₀ / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul := norm_iteratedFDeriv_mul_le (N := ∞) (n := k) (f := (b : ℝ → ℝ))
      (g := fun s ↦ Real.exp (-lam * s)) b.contDiff ((contDiff_const.mul contDiff_id).exp) t
      (by simp)
    refine hmul.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hder : ‖iteratedFDeriv ℝ (k - j) (fun s ↦ Real.exp (-lam * s)) t‖ ≤
        (1 + lam) ^ k * Real.exp (-lam * (t₀ / 2)) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hlam,
        abs_of_pos (Real.exp_pos _)]
      have hpow : lam ^ (k - j) ≤ (1 + lam) ^ k :=
        (pow_le_pow_left₀ hlam (by linarith) (k - j)).trans
          (pow_le_pow_right₀ (by linarith) (Nat.sub_le k j))
      exact mul_le_mul hpow hexp_le (Real.exp_nonneg _) (by positivity)
    have hMbj := hMb_nn j
    calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j b t‖ *
          ‖iteratedFDeriv ℝ (k - j) (fun s ↦ Real.exp (-lam * s)) t‖
        ≤ (k.choose j : ℝ) * Mb j * ((1 + lam) ^ k * Real.exp (-lam * (t₀ / 2))) := by
          gcongr; exact hMb_bd j t ht
      _ = (k.choose j : ℝ) * Mb j * (1 + lam) ^ k * Real.exp (-lam * (t₀ / 2)) := by ring
  · have hnt : t ∉ tsupport b := fun hmem ↦ by
      have hsub : tsupport b ⊆ Metric.closedBall t₀ (t₀ / 2) := by
        rw [tsupport, b.support_eq]
        exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      exact ht (hsub hmem)
    have hev : expNegBump t₀ ht₀ lam =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hnt] with s hs
      change b s * Real.exp (-lam * s) = 0
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mb j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hMb_nn j)
    positivity

private theorem norm_iteratedFDeriv_comp_proj_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  refine ((iteratedFDeriv ℝ k f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  have hprod : ∏ _ : Fin k, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  calc ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ _ : Fin k, ‖L‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k f (L x)‖ := mul_one _

private theorem opNorm_fst_le_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_fst_le x

private theorem opNorm_snd_le_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_snd_le x

private theorem gradient_tsum_apply {n : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, Differentiable ℝ (f i))
    (hf' : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ u i) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf0 : Summable fun i ↦ f i x₀) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ ∑' i, f i y) x = ∑' i, gradient (f i) x := by
  unfold gradient
  rw [fderiv_tsum_apply hu hf hf' hf0 x]
  let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
  exact T.toContinuousLinearMap.map_tsum (Summable.of_norm_bounded hu fun i ↦ hf' i x)

private theorem laplacian_tsum_apply {n : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {v : ℕ → ι → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hv : ∀ k : ℕ, (k : ℕ∞) ≤ 2 → Summable (v k))
    (h'f : ∀ (k : ℕ) (i : ι) (x : EuclideanSpace ℝ (Fin n)), (k : ℕ∞) ≤ 2 →
      ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y ↦ ∑' i, f i y) x = ∑' i, Laplacian.laplacian (f i) x := by
  let L :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ∑ j, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) j,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) j]
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  simp_rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  rw [iteratedFDeriv_tsum_apply hf hv h'f le_rfl x]
  exact L.map_tsum (Summable.of_norm_bounded (hv 2 le_rfl) fun i ↦ h'f 2 i x le_rfl)

end SmoothSeriesHelpers

/-! ### Section 2: Spectral Neumann Heat Kernel, Smoothness, Heat PDE, and Neumann BC -/

section KernelAndSemigroup

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Spectral Neumann heat kernel `p(t, x, y) = ∑' i, exp (-λ_i t) * φ_i x * φ_i y`. -/
def neumannHeatKernel (S : NeumannEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' i : S.idx, Real.exp (-(S.eigval i) * t) * S.eigfun i x * S.eigfun i y

theorem neumannHeatKernel_eq_tsum (S : NeumannEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    neumannHeatKernel S t x y =
      ∑' i : S.idx, Real.exp (-(S.eigval i) * t) * S.eigfun i x * S.eigfun i y := by
  rw [neumannHeatKernel]

/-- Spectral smooth Neumann heat semigroup on `L²(Ω)`:
`(e^{tΔ_N} h)(x) = ∑' i, exp (-λ_i t) * ⟨h, φ_i⟩ * φ_i x`. -/
def neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' i : S.idx, Real.exp (-(S.eigval i) * t) * S.basis.repr h i * S.eigfun i x

theorem neumannHeatSemigroup_eq_tsum (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neumannHeatSemigroup S h t x =
      ∑' i : S.idx, Real.exp (-(S.eigval i) * t) * S.basis.repr h i * S.eigfun i x := by
  rw [neumannHeatSemigroup]

theorem neumannHeatKernel_symm (S : NeumannEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    neumannHeatKernel S t x y = neumannHeatKernel S t y x := by
  unfold neumannHeatKernel
  congr 1
  funext i
  ring

@[simp]
theorem neumannHeatSemigroup_zero (S : NeumannEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neumannHeatSemigroup S 0 t x = 0 := by
  simp [neumannHeatSemigroup]

private theorem norm_repr_le (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (i : S.idx) :
    ‖S.basis.repr h i‖ ≤ ‖h‖ := by
  calc ‖S.basis.repr h i‖ ≤ ‖S.basis.repr h‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ = ‖h‖ := S.basis.repr.norm_map h

private theorem norm_eigfun_le (S : NeumannEigenbasis hn Ω hΩ ρ) (i : S.idx)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖S.eigfun i x‖ ≤ S.polyBoundC 0 * (1 + S.eigval i) ^ (S.polyBoundDeg 0) := by
  simpa [norm_iteratedFDeriv_zero] using S.eigfun_iteratedFDeriv_le 0 i x

private theorem norm_fderiv_eigfun_le (S : NeumannEigenbasis hn Ω hΩ ρ) (i : S.idx)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (S.eigfun i) x‖ ≤ S.polyBoundC 1 * (1 + S.eigval i) ^ (S.polyBoundDeg 1) := by
  simpa [norm_iteratedFDeriv_one] using S.eigfun_iteratedFDeriv_le 1 i x

theorem summable_neumannHeatKernel_terms (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    Summable (fun i : S.idx ↦ Real.exp (-(S.eigval i) * t) * S.eigfun i x * S.eigfun i y) := by
  let M : ℝ := S.polyBoundC 0 * S.polyBoundC 0
  let d : ℕ := S.polyBoundDeg 0 + S.polyBoundDeg 0
  refine Summable.of_norm_bounded ((S.summable_poly_exp d ht).mul_left M) fun i ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := norm_eigfun_le S i x
  have h2 := norm_eigfun_le S i y
  have hC0 := S.polyBoundC_nonneg 0
  have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
  calc Real.exp (-(S.eigval i) * t) * ‖S.eigfun i x‖ * ‖S.eigfun i y‖
      ≤ Real.exp (-(S.eigval i) * t) *
          (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
          (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) := by
        gcongr
    _ = M * ((1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * t)) := by
        dsimp only [M, d]; rw [pow_add]; ring

theorem summable_neumannHeatSemigroup_terms (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Summable
      (fun i : S.idx ↦ Real.exp (-(S.eigval i) * t) * S.basis.repr h i * S.eigfun i x) := by
  let M : ℝ := ‖h‖ * S.polyBoundC 0
  refine Summable.of_norm_bounded
    ((S.summable_poly_exp (S.polyBoundDeg 0) ht).mul_left M) fun i ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := norm_repr_le S h i
  have h2 := norm_eigfun_le S i x
  calc Real.exp (-(S.eigval i) * t) * ‖S.basis.repr h i‖ * ‖S.eigfun i x‖
      ≤ Real.exp (-(S.eigval i) * t) * ‖h‖ *
          (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) := by
        gcongr
    _ = M * ((1 + S.eigval i) ^ S.polyBoundDeg 0 * Real.exp (-(S.eigval i) * t)) := by
        dsimp only [M]; ring

@[simp]
theorem neumannHeatSemigroup_add (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h₁ h₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    neumannHeatSemigroup S (h₁ + h₂) t x =
      neumannHeatSemigroup S h₁ t x + neumannHeatSemigroup S h₂ t x := by
  unfold neumannHeatSemigroup
  rw [← (summable_neumannHeatSemigroup_terms S h₁ ht x).tsum_add
    (summable_neumannHeatSemigroup_terms S h₂ ht x)]
  congr 1; funext i
  rw [map_add, FunLike.coe_add, Pi.add_apply]; ring

@[simp]
theorem neumannHeatSemigroup_smul (S : NeumannEigenbasis hn Ω hΩ ρ) (c : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    neumannHeatSemigroup S (c • h) t x = c * neumannHeatSemigroup S h t x := by
  unfold neumannHeatSemigroup
  rw [← tsum_mul_left]
  congr 1; funext i
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Joint `C^∞` smoothness of the Neumann heat kernel on `(0, ∞) × ℝⁿ × ℝⁿ`. -/
theorem contDiffAt_neumannHeatKernel_uncurry (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        neumannHeatKernel S z.1 z.2.1 z.2.2) (t₀, x₀, y₀) := by
  obtain ⟨Cb, hCb_nn, hCb_bd⟩ := exists_bound_iteratedFDeriv_expNegBump ht₀
  let E := ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let p1 : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
  let p2 : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let p3 : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp1 : ‖p1‖ ≤ 1 := opNorm_fst_le_one
  have hp2 : ‖p2‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul opNorm_fst_le_one opNorm_snd_le_one (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hp3 : ‖p3‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul opNorm_snd_le_one opNorm_snd_le_one (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  let g : S.idx → E → ℝ := fun i z ↦
    (expNegBump t₀ ht₀ (S.eigval i) (p1 z) * S.eigfun i (p2 z)) * S.eigfun i (p3 z)
  have hg_cd : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦
    (((contDiff_expNegBump ht₀ (S.eigval i)).comp p1.contDiff).mul
      ((S.eigfun_contDiff i).comp p2.contDiff)).mul ((S.eigfun_contDiff i).comp p3.contDiff)
  have hD : ∀ k : ℕ, ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (i : S.idx) (z : E),
      ‖iteratedFDeriv ℝ k (g i) z‖ ≤
        C * (1 + S.eigval i) ^ D * Real.exp (-(S.eigval i) * (t₀ / 2)) := by
    intro k
    let B₁ : ℕ → ℝ := fun j ↦
      ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * Cb m * S.polyBoundC (j - m)
    let D₁ : ℕ → ℕ := fun j ↦
      j + (Finset.range (j + 1)).sup (fun m ↦ S.polyBoundDeg (j - m))
    have hB₁_bd : ∀ (j : ℕ) (i : S.idx) (z : E),
        ‖iteratedFDeriv ℝ j
          (fun w ↦ expNegBump t₀ ht₀ (S.eigval i) (p1 w) * S.eigfun i (p2 w)) z‖ ≤
          B₁ j * (1 + S.eigval i) ^ D₁ j * Real.exp (-(S.eigval i) * (t₀ / 2)) :=
      fun j i z ↦ by
        refine (norm_iteratedFDeriv_mul_le (N := ∞)
          ((contDiff_expNegBump ht₀ (S.eigval i)).comp p1.contDiff)
          ((S.eigfun_contDiff i).comp p2.contDiff) z (by simp)).trans ?_
        dsimp only [B₁]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h1 : ‖iteratedFDeriv ℝ m ((expNegBump t₀ ht₀ (S.eigval i)) ∘ p1) z‖ ≤
            Cb m * (1 + S.eigval i) ^ m * Real.exp (-(S.eigval i) * (t₀ / 2)) :=
          (norm_iteratedFDeriv_comp_proj_le p1 hp1 (contDiff_expNegBump ht₀ (S.eigval i)) m z).trans
            (hCb_bd m (S.eigval i) (S.eigval_nonneg i) (p1 z))
        have h2 : ‖iteratedFDeriv ℝ (j - m) (S.eigfun i ∘ p2) z‖ ≤
            S.polyBoundC (j - m) * (1 + S.eigval i) ^ S.polyBoundDeg (j - m) :=
          (norm_iteratedFDeriv_comp_proj_le p2 hp2 (S.eigfun_contDiff i) (j - m) z).trans
            (S.eigfun_iteratedFDeriv_le (j - m) i (p2 z))
        have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
        have hpow : (1 + S.eigval i) ^ (m + S.polyBoundDeg (j - m)) ≤ (1 + S.eigval i) ^ D₁ j :=
          pow_le_pow_right₀ (by linarith [S.eigval_nonneg i])
            (Nat.add_le_add hmj (Finset.le_sup (f := fun m ↦ S.polyBoundDeg (j - m)) hm))
        have hCbm := hCb_nn m; have hCp := S.polyBoundC_nonneg (j - m)
        calc (j.choose m : ℝ) *
              ‖iteratedFDeriv ℝ m ((expNegBump t₀ ht₀ (S.eigval i)) ∘ p1) z‖ *
              ‖iteratedFDeriv ℝ (j - m) (S.eigfun i ∘ p2) z‖
            ≤ (j.choose m : ℝ) *
                (Cb m * (1 + S.eigval i) ^ m * Real.exp (-(S.eigval i) * (t₀ / 2))) *
                (S.polyBoundC (j - m) * (1 + S.eigval i) ^ S.polyBoundDeg (j - m)) := by gcongr
          _ = (j.choose m : ℝ) * Cb m * S.polyBoundC (j - m) *
                (1 + S.eigval i) ^ (m + S.polyBoundDeg (j - m)) *
                Real.exp (-(S.eigval i) * (t₀ / 2)) := by rw [pow_add]; ring
          _ ≤ (j.choose m : ℝ) * Cb m * S.polyBoundC (j - m) *
                (1 + S.eigval i) ^ D₁ j * Real.exp (-(S.eigval i) * (t₀ / 2)) := by gcongr
    let B₂ : ℝ :=
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B₁ j * S.polyBoundC (k - j)
    let D₂ : ℕ := (Finset.range (k + 1)).sup (fun j ↦ D₁ j + S.polyBoundDeg (k - j))
    have hB₁_nn : ∀ j, 0 ≤ B₁ j := fun j ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCb_nn m))
        (S.polyBoundC_nonneg _)
    refine ⟨B₂, D₂, Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hB₁_nn j)) (S.polyBoundC_nonneg _), fun i z ↦ ?_⟩
    refine (norm_iteratedFDeriv_mul_le (N := ∞)
      (((contDiff_expNegBump ht₀ (S.eigval i)).comp p1.contDiff).mul
        ((S.eigfun_contDiff i).comp p2.contDiff))
      ((S.eigfun_contDiff i).comp p3.contDiff) z (by simp)).trans ?_
    dsimp only [B₂]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have h1 := hB₁_bd j i z
    have h2 : ‖iteratedFDeriv ℝ (k - j) (S.eigfun i ∘ p3) z‖ ≤
        S.polyBoundC (k - j) * (1 + S.eigval i) ^ S.polyBoundDeg (k - j) :=
      (norm_iteratedFDeriv_comp_proj_le p3 hp3 (S.eigfun_contDiff i) (k - j) z).trans
        (S.eigfun_iteratedFDeriv_le (k - j) i (p3 z))
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    have hpow : (1 + S.eigval i) ^ (D₁ j + S.polyBoundDeg (k - j)) ≤ (1 + S.eigval i) ^ D₂ :=
      pow_le_pow_right₀ (by linarith [S.eigval_nonneg i])
        (Finset.le_sup (f := fun j ↦ D₁ j + S.polyBoundDeg (k - j)) hj)
    have hB1j := hB₁_nn j; have hCp := S.polyBoundC_nonneg (k - j)
    calc (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j
            (fun w ↦ expNegBump t₀ ht₀ (S.eigval i) (p1 w) * S.eigfun i (p2 w)) z‖ *
          ‖iteratedFDeriv ℝ (k - j) (S.eigfun i ∘ p3) z‖
        ≤ (k.choose j : ℝ) *
            (B₁ j * (1 + S.eigval i) ^ D₁ j * Real.exp (-(S.eigval i) * (t₀ / 2))) *
            (S.polyBoundC (k - j) * (1 + S.eigval i) ^ S.polyBoundDeg (k - j)) := by gcongr
      _ = (k.choose j : ℝ) * B₁ j * S.polyBoundC (k - j) *
            (1 + S.eigval i) ^ (D₁ j + S.polyBoundDeg (k - j)) *
            Real.exp (-(S.eigval i) * (t₀ / 2)) := by rw [pow_add]; ring
      _ ≤ (k.choose j : ℝ) * B₁ j * S.polyBoundC (k - j) *
            (1 + S.eigval i) ^ D₂ * Real.exp (-(S.eigval i) * (t₀ / 2)) := by gcongr
  choose Ck Dk _ hDk using hD
  have hcd_sum : ContDiff ℝ ∞ (fun z : E ↦ ∑' i : S.idx, g i z) :=
    contDiff_tsum
      (v := fun k i ↦ Ck k * ((1 + S.eigval i) ^ Dk k * Real.exp (-(S.eigval i) * (t₀ / 2))))
      hg_cd (fun k _ ↦ (S.summable_poly_exp (Dk k) (by linarith)).mul_left (Ck k))
      (fun k i z _ ↦ by simpa only [mul_assoc] using hDk k i z)
  have hev : (fun z : E ↦ neumannHeatKernel S z.1 z.2.1 z.2.2) =ᶠ[𝓝 (t₀, x₀, y₀)]
      fun z : E ↦ ∑' i : S.idx, g i z := by
    have hnbd : (Metric.closedBall t₀ (t₀ / 4) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ∈
        𝓝 (t₀, x₀, y₀) :=
      prod_mem_nhds (Metric.closedBall_mem_nhds t₀ (by linarith)) Filter.univ_mem
    filter_upwards [hnbd] with z hz
    unfold neumannHeatKernel; congr 1; funext i
    change Real.exp (-(S.eigval i) * z.1) * S.eigfun i z.2.1 * S.eigfun i z.2.2 =
      (timeBump t₀ ht₀ z.1 * Real.exp (-(S.eigval i) * z.1)) * S.eigfun i z.2.1 *
        S.eigfun i z.2.2
    rw [(timeBump t₀ ht₀).one_of_mem_closedBall hz.1, one_mul]
  exact hcd_sum.contDiffAt.congr_of_eventuallyEq hev

/-- Joint `C^∞` smoothness of `(x, t) ↦ neumannHeatSemigroup S h t x` at `(x₀, t₀)`
(`t₀ > 0`). -/
theorem contDiffAt_neumannHeatSemigroup_uncurry (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h z.2 z.1)
      (x₀, t₀) := by
  obtain ⟨Cb, hCb_nn, hCb_bd⟩ := exists_bound_iteratedFDeriv_expNegBump ht₀
  let E := EuclideanSpace ℝ (Fin n) × ℝ
  let p1 : E →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let p2 : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  let g : S.idx → E → ℝ := fun i z ↦
    (S.basis.repr h i * expNegBump t₀ ht₀ (S.eigval i) (p2 z)) * S.eigfun i (p1 z)
  have hg_cd : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦
    (contDiff_const.mul ((contDiff_expNegBump ht₀ (S.eigval i)).comp p2.contDiff)).mul
      ((S.eigfun_contDiff i).comp p1.contDiff)
  have hD : ∀ k : ℕ, ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (i : S.idx) (z : E),
      ‖iteratedFDeriv ℝ k (g i) z‖ ≤
        C * (1 + S.eigval i) ^ D * Real.exp (-(S.eigval i) * (t₀ / 2)) := by
    intro k
    let B : ℝ :=
      ‖h‖ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Cb j * S.polyBoundC (k - j)
    let D : ℕ := k + (Finset.range (k + 1)).sup (fun j ↦ S.polyBoundDeg (k - j))
    refine ⟨B, D, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCb_nn j)) (S.polyBoundC_nonneg _)),
      fun i z ↦ ?_⟩
    refine (norm_iteratedFDeriv_mul_le (N := ∞)
      (contDiff_const.mul ((contDiff_expNegBump ht₀ (S.eigval i)).comp p2.contDiff))
      ((S.eigfun_contDiff i).comp p1.contDiff) z (by simp)).trans ?_
    dsimp only [B]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ‖iteratedFDeriv ℝ j
          (fun w ↦ S.basis.repr h i * expNegBump t₀ ht₀ (S.eigval i) (p2 w)) z‖ ≤
        ‖h‖ * (Cb j * (1 + S.eigval i) ^ j * Real.exp (-(S.eigval i) * (t₀ / 2))) := by
      have hcd2 : ContDiffAt ℝ j ((expNegBump t₀ ht₀ (S.eigval i)) ∘ p2) z :=
        ((contDiff_expNegBump ht₀ (S.eigval i)).comp p2.contDiff).contDiffAt.of_le (by simp)
      change ‖iteratedFDeriv ℝ j (fun w ↦ S.basis.repr h i •
        ((expNegBump t₀ ht₀ (S.eigval i)) ∘ p2) w) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hcd2, norm_smul]
      have hcomp := (norm_iteratedFDeriv_comp_proj_le p2 opNorm_snd_le_one
        (contDiff_expNegBump ht₀ (S.eigval i)) j z).trans
        (hCb_bd j (S.eigval i) (S.eigval_nonneg i) (p2 z))
      exact mul_le_mul (norm_repr_le S h i) hcomp (norm_nonneg _) (norm_nonneg _)
    have h2 : ‖iteratedFDeriv ℝ (k - j) (S.eigfun i ∘ p1) z‖ ≤
        S.polyBoundC (k - j) * (1 + S.eigval i) ^ S.polyBoundDeg (k - j) :=
      (norm_iteratedFDeriv_comp_proj_le p1 opNorm_fst_le_one (S.eigfun_contDiff i) (k - j) z).trans
        (S.eigfun_iteratedFDeriv_le (k - j) i (p1 z))
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    have hpow : (1 + S.eigval i) ^ (j + S.polyBoundDeg (k - j)) ≤ (1 + S.eigval i) ^ D :=
      pow_le_pow_right₀ (by linarith [S.eigval_nonneg i])
        (Nat.add_le_add hjk (Finset.le_sup (f := fun j ↦ S.polyBoundDeg (k - j)) hj))
    have hCbj := hCb_nn j; have hCp := S.polyBoundC_nonneg (k - j)
    calc (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j
            (fun w ↦ S.basis.repr h i * expNegBump t₀ ht₀ (S.eigval i) (p2 w)) z‖ *
          ‖iteratedFDeriv ℝ (k - j) (S.eigfun i ∘ p1) z‖
        ≤ (k.choose j : ℝ) *
            (‖h‖ * (Cb j * (1 + S.eigval i) ^ j * Real.exp (-(S.eigval i) * (t₀ / 2)))) *
            (S.polyBoundC (k - j) * (1 + S.eigval i) ^ S.polyBoundDeg (k - j)) := by gcongr
      _ = ‖h‖ * ((k.choose j : ℝ) * Cb j * S.polyBoundC (k - j)) *
            (1 + S.eigval i) ^ (j + S.polyBoundDeg (k - j)) *
            Real.exp (-(S.eigval i) * (t₀ / 2)) := by rw [pow_add]; ring
      _ ≤ ‖h‖ * ((k.choose j : ℝ) * Cb j * S.polyBoundC (k - j)) *
            (1 + S.eigval i) ^ D * Real.exp (-(S.eigval i) * (t₀ / 2)) := by gcongr
  choose Ck Dk _ hDk using hD
  have hcd_sum : ContDiff ℝ ∞ (fun z : E ↦ ∑' i : S.idx, g i z) :=
    contDiff_tsum
      (v := fun k i ↦ Ck k * ((1 + S.eigval i) ^ Dk k * Real.exp (-(S.eigval i) * (t₀ / 2))))
      hg_cd (fun k _ ↦ (S.summable_poly_exp (Dk k) (by linarith)).mul_left (Ck k))
      (fun k i z _ ↦ by simpa only [mul_assoc] using hDk k i z)
  have hev : (fun z : E ↦ neumannHeatSemigroup S h z.2 z.1) =ᶠ[𝓝 (x₀, t₀)]
      fun z : E ↦ ∑' i : S.idx, g i z := by
    have hnbd : ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        Metric.closedBall t₀ (t₀ / 4)) ∈ 𝓝 (x₀, t₀) :=
      prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds t₀ (by linarith))
    filter_upwards [hnbd] with z hz
    unfold neumannHeatSemigroup; congr 1; funext i
    change Real.exp (-(S.eigval i) * z.2) * S.basis.repr h i * S.eigfun i z.1 =
      S.basis.repr h i * (timeBump t₀ ht₀ z.2 * Real.exp (-(S.eigval i) * z.2)) * S.eigfun i z.1
    rw [(timeBump t₀ ht₀).one_of_mem_closedBall hz.2, one_mul]; ring
  exact hcd_sum.contDiffAt.congr_of_eventuallyEq hev

theorem contDiff_neumannHeatSemigroup_space (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (neumannHeatSemigroup S h t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 := contDiffAt_neumannHeatSemigroup_uncurry S h ht x
  exact h1.comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiff_neumannHeatKernel_uncurry_space (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      neumannHeatKernel S t p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h1 := contDiffAt_neumannHeatKernel_uncurry S ht p.1 p.2
  exact h1.comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem contDiff_neumannHeatKernel_left (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (fun x ↦ neumannHeatKernel S t x y) :=
  (contDiff_neumannHeatKernel_uncurry_space S ht).comp (contDiff_id.prodMk contDiff_const)

/-- Termwise spatial gradient of `neumannHeatKernel S t · y`. -/
theorem gradient_neumannHeatKernel_eq_tsum (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ neumannHeatKernel S t z y) x =
      ∑' i : S.idx,
        (Real.exp (-(S.eigval i) * t) * S.eigfun i y) • gradient (S.eigfun i) x := by
  let f : S.idx → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (Real.exp (-(S.eigval i) * t) * S.eigfun i y) * S.eigfun i z
  have hEq : (fun z ↦ neumannHeatKernel S t z y) = fun z ↦ ∑' i, f i z := by
    funext z; unfold neumannHeatKernel; congr 1; funext i; dsimp only [f]; ring
  rw [hEq]
  let u : S.idx → ℝ := fun i ↦
    (S.polyBoundC 0 * S.polyBoundC 1) *
      ((1 + S.eigval i) ^ (S.polyBoundDeg 0 + S.polyBoundDeg 1) * Real.exp (-(S.eigval i) * t))
  have hu : Summable u :=
    (S.summable_poly_exp (S.polyBoundDeg 0 + S.polyBoundDeg 1) ht).mul_left _
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦
    (differentiable_const _).mul ((S.eigfun_contDiff i).differentiable (by simp))
  have hf_bd : ∀ i z, ‖fderiv ℝ (f i) z‖ ≤ u i := fun i z ↦ by
    have hfd : fderiv ℝ (f i) z =
        (Real.exp (-(S.eigval i) * t) * S.eigfun i y) • fderiv ℝ (S.eigfun i) z := by
      simpa only [f] using fderiv_const_mul ((S.eigfun_contDiff i).differentiable (by simp) z) _
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := norm_eigfun_le S i y
    have h2 := norm_fderiv_eigfun_le S i z
    have hC0 := S.polyBoundC_nonneg 0
    have hC1 := S.polyBoundC_nonneg 1
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    calc Real.exp (-(S.eigval i) * t) * |S.eigfun i y| * ‖fderiv ℝ (S.eigfun i) z‖
        ≤ Real.exp (-(S.eigval i) * t) *
            (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
            (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) := by
          gcongr; simpa [Real.norm_eq_abs] using h1
      _ = u i := by dsimp only [u]; rw [pow_add]; ring
  have hf0 : Summable fun i ↦ f i x := by
    convert summable_neumannHeatKernel_terms S ht x y using 1
    funext i; dsimp only [f]; ring
  rw [gradient_tsum_apply hu hf_diff hf_bd hf0 x]
  congr 1; funext i; unfold gradient
  have hfd : fderiv ℝ (f i) x =
      (Real.exp (-(S.eigval i) * t) * S.eigfun i y) • fderiv ℝ (S.eigfun i) x := by
    simpa only [f] using fderiv_const_mul ((S.eigfun_contDiff i).differentiable (by simp) x) _
  rw [hfd, map_smul]

/-- Joint `C^∞` smoothness of `(x, y) ↦ ∇_x p(t, x, y)` for fixed `t > 0`. -/
theorem contDiff_gradient_neumannHeatKernel_uncurry (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradient (fun z ↦ neumannHeatKernel S t z p.2) p.1) := by
  have hcd := contDiff_neumannHeatKernel_uncurry_space S ht
  let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
  let L : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    T.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ).flip
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
  have hEq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        gradient (fun z ↦ neumannHeatKernel S t z p.2) p.1) =
      L ∘ fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        neumannHeatKernel S t p.1 p.2) := by
    funext p
    unfold gradient
    dsimp only [Function.comp_apply, L, T, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    have hcomp : (fun z ↦ neumannHeatKernel S t z p.2) =
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          neumannHeatKernel S t q.1 q.2) ∘ (fun z ↦ (id z, p.2)) := rfl
    have hfd := ((hcd.differentiable (by simp) p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
    rw [hcomp, hfd]
    ext v
    simp [ContinuousLinearMap.compL_apply]
  rw [hEq]
  exact L.contDiff.comp (hcd.fderiv_right (m := ∞) (by simp))

/-- Termwise spatial gradient of `neumannHeatSemigroup S h t`. -/
theorem gradient_neumannHeatSemigroup_eq_tsum (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (neumannHeatSemigroup S h t) x =
      ∑' i : S.idx, (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) •
        gradient (S.eigfun i) x := by
  let f : S.idx → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) * S.eigfun i z
  have hEq : neumannHeatSemigroup S h t = fun z ↦ ∑' i, f i z := by funext z; rfl
  rw [hEq]
  let u : S.idx → ℝ := fun i ↦
    (‖h‖ * S.polyBoundC 1) *
      ((1 + S.eigval i) ^ S.polyBoundDeg 1 * Real.exp (-(S.eigval i) * t))
  have hu : Summable u := (S.summable_poly_exp (S.polyBoundDeg 1) ht).mul_left _
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦
    (differentiable_const _).mul ((S.eigfun_contDiff i).differentiable (by simp))
  have hf_bd : ∀ i z, ‖fderiv ℝ (f i) z‖ ≤ u i := fun i z ↦ by
    have hfd : fderiv ℝ (f i) z =
        (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) • fderiv ℝ (S.eigfun i) z := by
      simpa only [f] using fderiv_const_mul ((S.eigfun_contDiff i).differentiable (by simp) z) _
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := norm_repr_le S h i
    have h2 := norm_fderiv_eigfun_le S i z
    have hC1 := S.polyBoundC_nonneg 1
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    calc Real.exp (-(S.eigval i) * t) * |S.basis.repr h i| * ‖fderiv ℝ (S.eigfun i) z‖
        ≤ Real.exp (-(S.eigval i) * t) * ‖h‖ *
            (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) := by
          gcongr; simpa [Real.norm_eq_abs] using h1
      _ = u i := by dsimp only [u]; ring
  rw [gradient_tsum_apply hu hf_diff hf_bd (summable_neumannHeatSemigroup_terms S h ht x) x]
  congr 1; funext i; unfold gradient
  have hfd : fderiv ℝ (f i) x =
      (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) • fderiv ℝ (S.eigfun i) x := by
    simpa only [f] using fderiv_const_mul ((S.eigfun_contDiff i).differentiable (by simp) x) _
  rw [hfd, map_smul]

private theorem summable_grad_kernel_terms (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    Summable (fun i : S.idx ↦
      (Real.exp (-(S.eigval i) * t) * S.eigfun i y) • gradient (S.eigfun i) x) := by
  refine Summable.of_norm_bounded ((S.summable_poly_exp (S.polyBoundDeg 0 + S.polyBoundDeg 1)
    ht).mul_left (S.polyBoundC 0 * S.polyBoundC 1)) fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hg : ‖gradient (S.eigfun i) x‖ = ‖fderiv ℝ (S.eigfun i) x‖ := by
    unfold gradient; exact (InnerProductSpace.toDual ℝ _).symm.norm_map _
  rw [hg]
  have h1 := norm_eigfun_le S i y
  have h2 := norm_fderiv_eigfun_le S i x
  have hC0 := S.polyBoundC_nonneg 0
  have hC1 := S.polyBoundC_nonneg 1
  have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
  calc Real.exp (-(S.eigval i) * t) * |S.eigfun i y| * ‖fderiv ℝ (S.eigfun i) x‖
      ≤ Real.exp (-(S.eigval i) * t) *
          (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
          (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) := by
        gcongr; simpa [Real.norm_eq_abs] using h1
    _ = S.polyBoundC 0 * S.polyBoundC 1 *
          ((1 + S.eigval i) ^ (S.polyBoundDeg 0 + S.polyBoundDeg 1) *
            Real.exp (-(S.eigval i) * t)) := by rw [pow_add]; ring

/-- Homogeneous Neumann boundary condition for `neumannHeatSemigroup`. -/
theorem neumann_neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (Ω : Set _)) :
    ⟪gradient (neumannHeatSemigroup S h t) x, gradient ρ x⟫_ℝ = 0 := by
  rw [gradient_neumannHeatSemigroup_eq_tsum S h ht x]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (gradient ρ x)
  have hsum : Summable (fun i : S.idx ↦
      (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) • gradient (S.eigfun i) x) := by
    refine Summable.of_norm_bounded ((S.summable_poly_exp (S.polyBoundDeg 1) ht).mul_left
      (‖h‖ * S.polyBoundC 1)) fun i ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hg : ‖gradient (S.eigfun i) x‖ = ‖fderiv ℝ (S.eigfun i) x‖ := by
      unfold gradient; exact (InnerProductSpace.toDual ℝ _).symm.norm_map _
    rw [hg]
    have h1 := norm_repr_le S h i
    have h2 := norm_fderiv_eigfun_le S i x
    have hC1 := S.polyBoundC_nonneg 1
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    calc Real.exp (-(S.eigval i) * t) * |S.basis.repr h i| * ‖fderiv ℝ (S.eigfun i) x‖
        ≤ Real.exp (-(S.eigval i) * t) * ‖h‖ *
            (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) := by
          gcongr; simpa [Real.norm_eq_abs] using h1
      _ = ‖h‖ * S.polyBoundC 1 *
            ((1 + S.eigval i) ^ S.polyBoundDeg 1 * Real.exp (-(S.eigval i) * t)) := by ring
  rw [real_inner_comm]
  change L (∑' i, _) = 0
  rw [L.map_tsum hsum]
  have h0 : (fun i : S.idx ↦ L ((Real.exp (-(S.eigval i) * t) * S.basis.repr h i) •
      gradient (S.eigfun i) x)) = fun _ ↦ 0 := funext fun i ↦ by
    dsimp only [L]
    rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left, S.eigfun_neumann i x hx,
      mul_zero]
  rw [h0, tsum_zero]

/-- Homogeneous Neumann boundary condition for `neumannHeatKernel`. -/
theorem neumann_neumannHeatKernel (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (Ω : Set _))
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (fun z ↦ neumannHeatKernel S t z y) x, gradient ρ x⟫_ℝ = 0 := by
  rw [gradient_neumannHeatKernel_eq_tsum S ht x y]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (gradient ρ x)
  rw [real_inner_comm]
  change L (∑' i, _) = 0
  rw [L.map_tsum (summable_grad_kernel_terms S ht x y)]
  have h0 : (fun i : S.idx ↦ L ((Real.exp (-(S.eigval i) * t) * S.eigfun i y) •
      gradient (S.eigfun i) x)) = fun _ ↦ 0 := funext fun i ↦ by
    dsimp only [L]
    rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left, S.eigfun_neumann i x hx,
      mul_zero]
  rw [h0, tsum_zero]

/-- Time derivative of `neumannHeatSemigroup S h s x` for `t > 0`. -/
theorem hasDerivAt_neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ neumannHeatSemigroup S h s x)
      (∑' i : S.idx, (-(S.eigval i) * Real.exp (-(S.eigval i) * t)) * S.basis.repr h i *
        S.eigfun i x) t := by
  let u : S.idx → ℝ := fun i ↦
    (‖h‖ * S.polyBoundC 0) *
      ((1 + S.eigval i) ^ (1 + S.polyBoundDeg 0) * Real.exp (-(S.eigval i) * (t / 2)))
  have hu : Summable u := (S.summable_poly_exp (1 + S.polyBoundDeg 0) (by linarith)).mul_left _
  have ht_mem : t ∈ Set.Ioi (t / 2) := Set.mem_Ioi.mpr (by linarith)
  unfold neumannHeatSemigroup
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun i s ↦ Real.exp (-(S.eigval i) * s) * S.basis.repr h i * S.eigfun i x)
    (g' := fun i s ↦ -(S.eigval i) * Real.exp (-(S.eigval i) * s) * S.basis.repr h i *
      S.eigfun i x)
    hu isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
    (fun i s _ ↦ ?_) (fun i s hs ↦ ?_) ht_mem
    (summable_neumannHeatSemigroup_terms S h ht x) ht_mem
  · have hd1 : HasDerivAt (fun r ↦ Real.exp (-(S.eigval i) * r))
        (-(S.eigval i) * Real.exp (-(S.eigval i) * s)) s := by
      have hd := (Real.hasDerivAt_exp (-(S.eigval i) * s)).comp s
        ((hasDerivAt_id s).const_mul (-(S.eigval i)))
      have heq : (Real.exp (-(S.eigval i) * s) * (-(S.eigval i) * 1)) =
          -(S.eigval i) * Real.exp (-(S.eigval i) * s) := by ring
      simpa only [Function.comp_def, id_eq, heq] using hd
    exact (hd1.mul_const (S.basis.repr h i)).mul_const (S.eigfun i x)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (S.eigval_nonneg i),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(S.eigval i) * s) ≤ Real.exp (-(S.eigval i) * (t / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [S.eigval_nonneg i, Set.mem_Ioi.mp hs])
    have hlam_le : S.eigval i ≤ 1 + S.eigval i := by linarith
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    have h1 := norm_repr_le S h i; have h2 := norm_eigfun_le S i x
    have hC0 := S.polyBoundC_nonneg 0
    calc S.eigval i * Real.exp (-(S.eigval i) * s) * |S.basis.repr h i| * |S.eigfun i x|
        ≤ (1 + S.eigval i) * Real.exp (-(S.eigval i) * (t / 2)) * ‖h‖ *
            (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) := by
          gcongr
          · simpa [Real.norm_eq_abs] using h1
          · simpa [Real.norm_eq_abs] using h2
      _ = u i := by dsimp only [u]; rw [pow_add, pow_one]; ring

/-- Classical heat PDE `∂_t u = Δ_x u` on `closure Ω × (0, ∞)` for `neumannHeatSemigroup`. -/
theorem deriv_neumannHeatSemigroup_eq_laplacian (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _)) :
    deriv (fun s ↦ neumannHeatSemigroup S h s x) t =
      Laplacian.laplacian (neumannHeatSemigroup S h t) x := by
  have hdt := hasDerivAt_neumannHeatSemigroup S h ht x
  let f : S.idx → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) * S.eigfun i z
  have hlap : Laplacian.laplacian (neumannHeatSemigroup S h t) x =
      ∑' i : S.idx, Laplacian.laplacian (f i) x := by
    let v : ℕ → S.idx → ℝ := fun k i ↦
      (‖h‖ * S.polyBoundC k) *
        ((1 + S.eigval i) ^ S.polyBoundDeg k * Real.exp (-(S.eigval i) * t))
    refine laplacian_tsum_apply (f := f) (v := v)
      (fun i ↦ (contDiff_const.mul (S.eigfun_contDiff i)).of_le (by simp))
      (fun k _ ↦ (S.summable_poly_exp (S.polyBoundDeg k) ht).mul_left _)
      (fun k i z _ ↦ ?_) x
    have hsc : f i = (Real.exp (-(S.eigval i) * t) * S.basis.repr h i) • S.eigfun i := rfl
    rw [hsc, iteratedFDeriv_const_smul_apply ((S.eigfun_contDiff i).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := norm_repr_le S h i
    have h2 := S.eigfun_iteratedFDeriv_le k i z
    have hCk := S.polyBoundC_nonneg k
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    calc Real.exp (-(S.eigval i) * t) * |S.basis.repr h i| *
          ‖iteratedFDeriv ℝ k (S.eigfun i) z‖
        ≤ Real.exp (-(S.eigval i) * t) * ‖h‖ *
            (S.polyBoundC k * (1 + S.eigval i) ^ S.polyBoundDeg k) := by
          gcongr; simpa [Real.norm_eq_abs] using h1
      _ = v k i := by dsimp only [v]; ring
  rw [hdt.deriv, hlap]
  congr 1; funext i
  have hcd2 : ContDiffAt ℝ 2 (S.eigfun i) x := (S.eigfun_contDiff i).contDiffAt.of_le (by simp)
  change (-(S.eigval i) * Real.exp (-(S.eigval i) * t)) * S.basis.repr h i * S.eigfun i x =
    Laplacian.laplacian
      ((Real.exp (-(S.eigval i) * t) * S.basis.repr h i) • S.eigfun i) x
  rw [InnerProductSpace.laplacian_smul _ hcd2, smul_eq_mul, S.eigfun_laplacian i x hx]
  ring

end KernelAndSemigroup

/-! ### Section 3: Integral Representations, `L²` Semigroup, and Large-Time Decay -/

section IntegralAndL2Semigroup

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private theorem integral_norm_eigfun_mul_le (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (i : S.idx) :
    ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖S.eigfun i y * h y‖ ≤ ‖h‖ := by
  have h1 : ∫ y in (Ω : Set _), ‖S.eigfun i y * h y‖ =
      ∫ y in (Ω : Set _), ‖S.basis i y * h y‖ :=
    integral_congr_ae ((S.eigfun_ae i).mono fun y hy ↦ by dsimp only; rw [hy])
  rw [h1]
  have hle := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (Real.HolderConjugate.two_two) (by simpa using Lp.memLp (S.basis i)) (by simpa using Lp.memLp h)
  have hL2_sq : ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      (∫ y in (Ω : Set _), ‖f y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖f‖ := fun f ↦ by
    have hsq : ∫ y in (Ω : Set _), ‖f y‖ ^ (2 : ℝ) = ‖f‖ ^ 2 := by
      have hin : ⟪f, f⟫_ℝ = ∫ y in (Ω : Set _), ⟪f y, f y⟫_ℝ := L2.inner_def f f
      rw [real_inner_self_eq_norm_sq] at hin
      rw [hin]
      congr 1; funext y
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
      norm_cast; rw [sq_abs, sq]
    rw [hsq, one_div, ← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f)]
    norm_num
  calc ∫ y in (Ω : Set _), ‖S.basis i y * h y‖
      = ∫ y in (Ω : Set _), ‖S.basis i y‖ * ‖h y‖ := by simp_rw [norm_mul]
    _ ≤ _ := hle
    _ = ‖h‖ := by rw [hL2_sq (S.basis i), hL2_sq h, S.basis.orthonormal.1 i, one_mul]

/-- Integral representation `(e^{tΔ_N} h)(x) = ∫_Ω p(t, x, y) h(y) dy` for `t > 0`. -/
theorem neumannHeatSemigroup_eq_integral (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    neumannHeatSemigroup S h t x =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), neumannHeatKernel S t x y * h y := by
  have hcount : Countable S.idx := countable_idx S
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let F : S.idx → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i y ↦ (Real.exp (-(S.eigval i) * t) * S.eigfun i x) * (S.eigfun i y * h y)
  have hF_int : ∀ i : S.idx, Integrable (F i) (volume.restrict (Ω : Set _)) := fun i ↦
    (((Lp.memLp (S.basis i)).ae_eq (S.eigfun_ae i)).integrable_mul (Lp.memLp h)).const_mul _
  have hF_norm : ∀ i : S.idx,
      ∫ y in (Ω : Set _), ‖F i y‖ ≤
        (S.polyBoundC 0 * ‖h‖) *
          ((1 + S.eigval i) ^ S.polyBoundDeg 0 * Real.exp (-(S.eigval i) * t)) := fun i ↦ by
    have hcs := integral_norm_eigfun_mul_le S h i
    have hfac : ∫ y in (Ω : Set _), ‖F i y‖ =
        (Real.exp (-(S.eigval i) * t) * ‖S.eigfun i x‖) *
          ∫ y in (Ω : Set _), ‖S.eigfun i y * h y‖ := by
      dsimp only [F]
      simp_rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      rw [← integral_const_mul]
    rw [hfac]
    have hφx := norm_eigfun_le S i x
    have hC0 := S.polyBoundC_nonneg 0
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    calc Real.exp (-(S.eigval i) * t) * ‖S.eigfun i x‖ *
          ∫ y in (Ω : Set _), ‖S.eigfun i y * h y‖
        ≤ Real.exp (-(S.eigval i) * t) *
            (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) * ‖h‖ := by gcongr
      _ = (S.polyBoundC 0 * ‖h‖) *
            ((1 + S.eigval i) ^ S.polyBoundDeg 0 * Real.exp (-(S.eigval i) * t)) := by ring
  have hF_sum : Summable (fun i : S.idx ↦ ∫ y in (Ω : Set _), ‖F i y‖) :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
      ((S.summable_poly_exp (S.polyBoundDeg 0) ht).mul_left _)
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hrhs_eq : (fun y ↦ ∑' i, F i y) = fun y ↦ neumannHeatKernel S t x y * h y := by
    funext y; unfold neumannHeatKernel; rw [← tsum_mul_right]; congr 1; funext i; dsimp only [F]
    ring
  rw [hrhs_eq] at htsum; rw [← htsum]
  unfold neumannHeatSemigroup; congr 1; funext i; dsimp only [F]; rw [integral_const_mul]
  have hrepr : ∫ y in (Ω : Set _), S.eigfun i y * h y = S.basis.repr h i := by
    rw [S.basis.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ((S.eigfun_ae i).mono fun y hy ↦ by
      dsimp only; rw [hy]; simp [mul_comm])
  rw [hrepr]; ring

/-- Integral representation of the spatial gradient
`∇(e^{tΔ_N} h)(x) = ∫_Ω h(y) • ∇_x p(t, x, y) dy`. -/
theorem gradient_neumannHeatSemigroup_eq_integral (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (neumannHeatSemigroup S h t) x =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        h y • gradient (fun z ↦ neumannHeatKernel S t z y) x := by
  have hcount : Countable S.idx := countable_idx S
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let F : S.idx → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun i y ↦ (Real.exp (-(S.eigval i) * t) * (S.eigfun i y * h y)) • gradient (S.eigfun i) x
  have hF_int : ∀ i : S.idx, Integrable (F i) (volume.restrict (Ω : Set _)) := fun i ↦ by
    have hbi_int : Integrable (fun y ↦ S.eigfun i y * h y) (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (S.basis i)).ae_eq (S.eigfun_ae i)).integrable_mul (Lp.memLp h)
    exact (hbi_int.const_mul (Real.exp (-(S.eigval i) * t))).smul_const (gradient (S.eigfun i) x)
  have hF_norm : ∀ i : S.idx,
      ∫ y in (Ω : Set _), ‖F i y‖ ≤
        (S.polyBoundC 1 * ‖h‖) *
          ((1 + S.eigval i) ^ S.polyBoundDeg 1 * Real.exp (-(S.eigval i) * t)) := fun i ↦ by
    have hcs := integral_norm_eigfun_mul_le S h i
    have hg : ‖gradient (S.eigfun i) x‖ = ‖fderiv ℝ (S.eigfun i) x‖ := by
      unfold gradient; exact (InnerProductSpace.toDual ℝ _).symm.norm_map _
    have hfac : ∫ y in (Ω : Set _), ‖F i y‖ =
        (Real.exp (-(S.eigval i) * t) * ‖fderiv ℝ (S.eigfun i) x‖) *
          ∫ y in (Ω : Set _), ‖S.eigfun i y * h y‖ := by
      dsimp only [F]
      simp_rw [norm_smul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), hg]
      rw [← integral_const_mul]
      congr 1; funext y; ring
    rw [hfac]
    have hfd := norm_fderiv_eigfun_le S i x
    have hC1 := S.polyBoundC_nonneg 1
    have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
    calc Real.exp (-(S.eigval i) * t) * ‖fderiv ℝ (S.eigfun i) x‖ *
          ∫ y in (Ω : Set _), ‖S.eigfun i y * h y‖
        ≤ Real.exp (-(S.eigval i) * t) *
            (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) * ‖h‖ := by gcongr
      _ = (S.polyBoundC 1 * ‖h‖) *
            ((1 + S.eigval i) ^ S.polyBoundDeg 1 * Real.exp (-(S.eigval i) * t)) := by ring
  have hF_sum : Summable (fun i : S.idx ↦ ∫ y in (Ω : Set _), ‖F i y‖) :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
      ((S.summable_poly_exp (S.polyBoundDeg 1) ht).mul_left _)
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hrhs_eq : (fun y ↦ ∑' i, F i y) =
      fun y ↦ h y • gradient (fun z ↦ neumannHeatKernel S t z y) x := by
    funext y
    rw [gradient_neumannHeatKernel_eq_tsum S ht x y]
    have hsum_y := summable_grad_kernel_terms S ht x y
    have hmap := (h y • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).map_tsum hsum_y
    simp only [smul_apply, ContinuousLinearMap.id_apply] at hmap
    rw [hmap]; congr 1; funext i; dsimp only [F]; rw [smul_smul]; congr 1; ring
  rw [hrhs_eq] at htsum
  rw [← htsum, gradient_neumannHeatSemigroup_eq_tsum S h ht x]
  congr 1; funext i
  dsimp only [F]
  rw [integral_smul_const, integral_const_mul]
  have hrepr : ∫ y in (Ω : Set _), S.eigfun i y * h y = S.basis.repr h i := by
    rw [S.basis.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ((S.eigfun_ae i).mono fun y hy ↦ by
      dsimp only; rw [hy]; simp [mul_comm])
  rw [hrepr]

/-- Mass conservation: `∫_Ω p(t, x, y) dy = 1` for all `t > 0` and `x ∈ closure Ω`. -/
theorem integral_neumannHeatKernel_eq_one (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set _)) :
    ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), neumannHeatKernel S t x y = 1 := by
  have hcount : Countable S.idx := countable_idx S
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let F : S.idx → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i y ↦ Real.exp (-(S.eigval i) * t) * S.eigfun i x * S.eigfun i y
  have hF_int : ∀ i, Integrable (F i) (volume.restrict (Ω : Set _)) := fun i ↦
    ((S.eigfun_contDiff i).continuous.continuousOn.integrableOn_compact
      hΩ.isBounded.isCompact_closure |>.mono_set subset_closure).const_mul _
  have hF_norm : ∀ i, ∫ y in (Ω : Set _), ‖F i y‖ ≤
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * S.polyBoundC 0 * S.polyBoundC 0) *
        ((1 + S.eigval i) ^ (S.polyBoundDeg 0 + S.polyBoundDeg 0) *
          Real.exp (-(S.eigval i) * t)) := fun i ↦ by
    have hbd : ∀ y, ‖F i y‖ ≤
        Real.exp (-(S.eigval i) * t) * (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
          (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) := fun y ↦ by
      dsimp only [F]; rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 := norm_eigfun_le S i x; have h2 := norm_eigfun_le S i y
      have hC0 := S.polyBoundC_nonneg 0
      have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
      gcongr
    refine (integral_mono (hF_int i).norm (integrable_const _) hbd).trans ?_
    rw [setIntegral_const, smul_eq_mul, pow_add]; exact le_of_eq (by ring)
  have hF_sum : Summable (fun i : S.idx ↦ ∫ y in (Ω : Set _), ‖F i y‖) :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
      ((S.summable_poly_exp (S.polyBoundDeg 0 + S.polyBoundDeg 0) ht).mul_left _)
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  change ∫ y in (Ω : Set _), ∑' i, F i y = 1
  rw [← htsum, tsum_eq_single S.zeroIdx]
  · dsimp only [F]
    rw [S.eigval_zeroIdx, neg_zero, zero_mul, Real.exp_zero, one_mul, integral_const_mul]
    let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
    have hvol_pos : 0 < V := ENNReal.toReal_pos
      (Ω.isOpen.measure_pos volume hΩ.nonempty).ne' hΩ.isBounded.measure_lt_top.ne
    have hint0 : ∫ y in (Ω : Set _), S.eigfun S.zeroIdx y = V * (S.zeroSign * (Real.sqrt V)⁻¹) := by
      have heq : ∫ y in (Ω : Set _), S.eigfun S.zeroIdx y =
          ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), S.zeroSign * (Real.sqrt V)⁻¹ :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦
          S.eigfun_zeroIdx y (subset_closure hy)
      rw [heq, setIntegral_const, smul_eq_mul]
    rw [S.eigfun_zeroIdx x hx, hint0]
    calc S.zeroSign * (Real.sqrt V)⁻¹ * (V * (S.zeroSign * (Real.sqrt V)⁻¹))
        = S.zeroSign ^ 2 * (V * ((Real.sqrt V) ^ 2)⁻¹) := by ring
      _ = 1 := by
          rw [S.zeroSign_sq, one_mul, Real.sq_sqrt hvol_pos.le, mul_inv_cancel₀ hvol_pos.ne']
  · intro i hi; dsimp only [F]; rw [integral_const_mul, S.eigfun_integral_zero hi, mul_zero]

/-- Constant functions are fixed points of `neumannHeatSemigroup`. -/
theorem neumannHeatSemigroup_const (S : NeumannEigenbasis hn Ω hΩ ρ)
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (c : ℝ) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (Ω : Set _)) :
    neumannHeatSemigroup S
      (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c) t x = c := by
  rw [neumannHeatSemigroup_eq_integral S _ ht x]
  have heq : ∫ y in (Ω : Set _),
        neumannHeatKernel S t x y *
          (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c) y =
      ∫ y in (Ω : Set _), neumannHeatKernel S t x y * c :=
    integral_congr_ae
      ((Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c).mono
        fun y hy ↦ by dsimp only; rw [hy, Function.const_apply])
  rw [heq, integral_mul_const, integral_neumannHeatKernel_eq_one S ht hx, one_mul]

/-- Chapman–Kolmogorov identity `∫_Ω p(t, x, z) p(s, z, y) dz = p(t + s, x, y)`. -/
theorem chapmanKolmogorov_neumannHeatKernel (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : EuclideanSpace ℝ (Fin n)) :
    ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        neumannHeatKernel S t x z * neumannHeatKernel S s z y =
      neumannHeatKernel S (t + s) x y := by
  have hcount : Countable S.idx := countable_idx S
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨Ms, hMs⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    ((contDiff_neumannHeatKernel_left S hs y).continuous.continuousOn)
  have hMs_nn : 0 ≤ Ms := (norm_nonneg _).trans (hMs _ (subset_closure hΩ.nonempty.some_mem))
  let F : S.idx → EuclideanSpace ℝ (Fin n) → ℝ := fun i z ↦
    Real.exp (-(S.eigval i) * t) * S.eigfun i x * (S.eigfun i z * neumannHeatKernel S s z y)
  have hF_int : ∀ i, Integrable (F i) (volume.restrict (Ω : Set _)) := fun i ↦ by
    have hcont : Continuous (fun z ↦ S.eigfun i z * neumannHeatKernel S s z y) :=
      (S.eigfun_contDiff i).continuous.mul (contDiff_neumannHeatKernel_left S hs y).continuous
    exact ((hcont.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure).const_mul _
  have hF_norm : ∀ i, ∫ z in (Ω : Set _), ‖F i z‖ ≤
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * Ms * S.polyBoundC 0 * S.polyBoundC 0) *
        ((1 + S.eigval i) ^ (S.polyBoundDeg 0 + S.polyBoundDeg 0) *
          Real.exp (-(S.eigval i) * t)) := fun i ↦ by
    have hbd : ∀ z ∈ (Ω : Set _), ‖F i z‖ ≤
        Real.exp (-(S.eigval i) * t) * (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
          ((S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) * Ms) := fun z hz ↦ by
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 := norm_eigfun_le S i x
      have h2 := norm_eigfun_le S i z
      have h3 := hMs z (subset_closure hz)
      have hC0 := S.polyBoundC_nonneg 0
      have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
      gcongr
    refine (setIntegral_mono_on (hF_int i).norm (integrable_const _)
      Ω.isOpen.measurableSet hbd).trans ?_
    rw [setIntegral_const, smul_eq_mul, pow_add]
    exact le_of_eq (by ring)
  have hF_sum : Summable (fun i : S.idx ↦ ∫ z in (Ω : Set _), ‖F i z‖) :=
    Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
      ((S.summable_poly_exp (S.polyBoundDeg 0 + S.polyBoundDeg 0) ht).mul_left _)
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hlhs : (fun z ↦ ∑' i, F i z) =
      fun z ↦ neumannHeatKernel S t x z * neumannHeatKernel S s z y := by
    funext z
    conv_rhs => arg 1; unfold neumannHeatKernel
    rw [← tsum_mul_right]; congr 1; funext i; dsimp only [F]; ring
  rw [hlhs] at htsum
  rw [← htsum]
  unfold neumannHeatKernel
  congr 1; funext i
  dsimp only [F]
  rw [integral_const_mul]
  have hinner : ∫ z in (Ω : Set _), S.eigfun i z * neumannHeatKernel S s z y =
      Real.exp (-(S.eigval i) * s) * S.eigfun i y := by
    have hsemi := neumannHeatSemigroup_eq_integral S (S.basis i) hs y
    have hval : neumannHeatSemigroup S (S.basis i) s y =
        Real.exp (-(S.eigval i) * s) * S.eigfun i y := by
      classical
      unfold neumannHeatSemigroup
      rw [tsum_eq_single i]
      · rw [S.basis.repr_self, lp.single_apply_self, mul_one]
      · intro j hj
        rw [S.basis.repr_self, lp.single_apply_ne (E := fun _ : S.idx ↦ ℝ) 2 i (1 : ℝ) hj,
          mul_zero, zero_mul]
    rw [hval] at hsemi
    rw [hsemi]
    refine integral_congr_ae ((S.eigfun_ae i).mono fun z hz ↦ ?_)
    dsimp only; rw [hz, neumannHeatKernel_symm, mul_comm]
  rw [hinner]
  rw [show -(S.eigval i) * (t + s) = -(S.eigval i) * t + -(S.eigval i) * s by ring, Real.exp_add]
  ring

private theorem lp2_norm_sq_eq_tsum {ι : Type*} (c : lp (fun _ : ι ↦ ℝ) 2) :
    ‖c‖ ^ 2 = ∑' i : ι, (c i) ^ 2 := by
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
  have h3 : ‖c‖ ^ (2 : ℝ) = ‖c‖ ^ 2 := by norm_cast
  rw [← h3]
  simpa [Real.norm_eq_abs] using h2

private theorem lp2_summable_sq {ι : Type*} (c : lp (fun _ : ι ↦ ℝ) 2) :
    Summable fun i : ι ↦ (c i) ^ 2 := by
  have hc := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp c)
  simpa [Real.norm_eq_abs] using hc

private theorem memℓp_diagMul {ι : Type*} {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (c : lp (fun _ : ι ↦ ℝ) 2) : Memℓp (fun i ↦ w i * c i) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (memℓp_gen_iff hp2).mpr (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((memℓp_gen_iff hp2).mp (lp.memℓp c)))
  exact Real.rpow_le_rpow (norm_nonneg _)
    (by rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hw i))
    hp2.le

private def diagMulLp2Linear {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    lp (fun _ : ι ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2 where
  toFun c := ⟨fun i ↦ w i * c i, memℓp_diagMul hw c⟩
  map_add' c₁ c₂ := by apply lp.ext; funext i; exact mul_add (w i) (c₁ i) (c₂ i)
  map_smul' r c := by apply lp.ext; funext i; exact mul_left_comm (w i) r (c i)

private theorem norm_diagMulLp2Linear_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (c : lp (fun _ : ι ↦ ℝ) 2) : ‖diagMulLp2Linear w hw c‖ ≤ ‖c‖ := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hp2 (norm_nonneg c) ?_
  rw [lp.norm_rpow_eq_tsum hp2 c]
  have hc := (memℓp_gen_iff hp2).mp (lp.memℓp c)
  have hle : ∀ i, ‖diagMulLp2Linear w hw c i‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖c i‖ ^ (2 : ℝ≥0∞).toReal := fun i ↦
    Real.rpow_le_rpow (norm_nonneg _) (by
      change ‖w i * c i‖ ≤ ‖c i‖
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hw i)) hp2.le
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hc) hc

private def diagMulLp2 {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  (diagMulLp2Linear w hw).mkContinuous 1 fun c ↦ by
    simpa only [one_mul] using norm_diagMulLp2Linear_le hw c

private theorem diagMulLp2_apply {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (c : lp (fun _ : ι ↦ ℝ) 2) (i : ι) : diagMulLp2 w hw c i = w i * c i := by
  change diagMulLp2Linear w hw c i = w i * c i
  rfl

private theorem norm_diagMulLp2_le {ι : Type*} (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (c : lp (fun _ : ι ↦ ℝ) 2) : ‖diagMulLp2 w hw c‖ ≤ ‖c‖ :=
  norm_diagMulLp2Linear_le hw c

private def expDiagMulLp2 {ι : Type*} (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (t : ℝ) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  diagMulLp2 (fun i ↦ Real.exp (-lam i * max t 0)) fun i ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hlam i, le_max_right t 0])

private theorem tendsto_expDiagMulLp2_zero {ι : Type*} (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (c : lp (fun _ : ι ↦ ℝ) 2) :
    Tendsto (fun t : ℝ ↦ expDiagMulLp2 lam hlam t c) (𝓝[≥] (0 : ℝ)) (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ ↦ ∑' i : ι, ((Real.exp (-lam i * t) - 1) * c i) ^ 2)
      (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≥] (0 : ℝ))
      (f := fun t i ↦ ((Real.exp (-lam i * t) - 1) * c i) ^ 2) (g := fun _ ↦ (0 : ℝ))
      (lp2_summable_sq c) (fun i ↦ by
        have hcont : Continuous (fun t : ℝ ↦ ((Real.exp (-lam i * t) - 1) * c i) ^ 2) :=
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            continuous_const).mul continuous_const).pow 2
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht i
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hpos : 0 < Real.exp (-lam i * t) := Real.exp_pos _
        have hle : Real.exp (-lam i * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hlam i, Set.mem_Ici.mp ht])
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hpos, hle]))
    simpa only [tsum_zero] using hlim
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_apply]
  rw [← Real.sqrt_sq (norm_nonneg (expDiagMulLp2 lam hlam t c - c)), lp2_norm_sq_eq_tsum]
  congr 2; funext i
  dsimp only [expDiagMulLp2]
  rw [FunLike.coe_sub, Pi.sub_apply, diagMulLp2_apply, max_eq_left (Set.mem_Ici.mp ht),
    sub_mul, one_mul]

/-- The `L²(Ω)` Neumann heat contraction operator `e^{tΔ_N}` (`t ≥ 0`), extended as `id` for
`t ≤ 0`. -/
def neumannHeatOpL2 (S : NeumannEigenbasis hn Ω hΩ ρ) (t : ℝ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  S.basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((expDiagMulLp2 S.eigval S.eigval_nonneg t).comp
      S.basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem repr_neumannHeatOpL2 (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 ≤ t)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (i : S.idx) :
    S.basis.repr (neumannHeatOpL2 S t h) i = Real.exp (-(S.eigval i) * t) * S.basis.repr h i := by
  unfold neumannHeatOpL2 expDiagMulLp2
  simp [max_eq_left ht, diagMulLp2_apply]

@[simp]
theorem neumannHeatOpL2_zero (S : NeumannEigenbasis hn Ω hΩ ρ) :
    neumannHeatOpL2 S 0 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  apply S.basis.repr.injective; ext i
  rw [repr_neumannHeatOpL2 S le_rfl h i]; simp

theorem norm_neumannHeatOpL2_le (S : NeumannEigenbasis hn Ω hΩ ρ) (t : ℝ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖neumannHeatOpL2 S t h‖ ≤ ‖h‖ := by
  unfold neumannHeatOpL2 expDiagMulLp2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  exact (norm_diagMulLp2_le _ _ _).trans_eq (S.basis.repr.norm_map h)

theorem neumannHeatOpL2_add (S : NeumannEigenbasis hn Ω hΩ ρ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    neumannHeatOpL2 S (t + s) h = neumannHeatOpL2 S t (neumannHeatOpL2 S s h) := by
  apply S.basis.repr.injective; ext i
  rw [repr_neumannHeatOpL2 S (add_nonneg ht hs) h i,
    repr_neumannHeatOpL2 S ht _ i, repr_neumannHeatOpL2 S hs h i,
    show -(S.eigval i) * (t + s) = -(S.eigval i) * t + -(S.eigval i) * s by ring,
    Real.exp_add, mul_assoc]

private theorem integral_eigfun_mul_neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) (i : S.idx) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), S.eigfun i x * neumannHeatSemigroup S h t x =
      Real.exp (-(S.eigval i) * t) * S.basis.repr h i := by
  classical
  have hcount : Countable S.idx := countable_idx S
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let c : S.idx → ℝ := fun j ↦ Real.exp (-(S.eigval j) * t) * S.basis.repr h j
  have hc_le : ∀ j, ‖c j‖ ≤ Real.exp (-(S.eigval j) * t) * ‖h‖ := fun j ↦ by
    dsimp only [c]; rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (norm_repr_le S h j) (Real.exp_pos _).le
  let F : S.idx → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ c j * (S.eigfun i x * S.eigfun j x)
  have hF_int : ∀ j, Integrable (F j) (volume.restrict (Ω : Set _)) := fun j ↦ by
    have hc := (S.eigfun_contDiff i).continuous.mul (S.eigfun_contDiff j).continuous
    exact ((hc.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure).const_mul _
  let Mi : ℝ := S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0
  have hMi_nn : 0 ≤ Mi := mul_nonneg (S.polyBoundC_nonneg 0)
    (pow_nonneg (by linarith [S.eigval_nonneg i]) _)
  have hF_norm : ∀ j, ∫ x in (Ω : Set _), ‖F j x‖ ≤
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖h‖ * Mi * S.polyBoundC 0) *
        ((1 + S.eigval j) ^ S.polyBoundDeg 0 * Real.exp (-(S.eigval j) * t)) := fun j ↦ by
    have hbd : ∀ x, ‖F j x‖ ≤
        (Real.exp (-(S.eigval j) * t) * ‖h‖) *
          (Mi * (S.polyBoundC 0 * (1 + S.eigval j) ^ S.polyBoundDeg 0)) := fun x ↦ by
      dsimp only [F]; rw [norm_mul (c j), norm_mul (S.eigfun i x)]
      exact mul_le_mul (hc_le j) (mul_le_mul (norm_eigfun_le S i x) (norm_eigfun_le S j x)
        (norm_nonneg _) hMi_nn) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    refine (integral_mono (hF_int j).norm (integrable_const _) hbd).trans ?_
    rw [setIntegral_const, smul_eq_mul]; exact le_of_eq (by ring)
  have hF_sum : Summable (fun j : S.idx ↦ ∫ x in (Ω : Set _), ‖F j x‖) :=
    Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
      ((S.summable_poly_exp (S.polyBoundDeg 0) ht).mul_left _)
  have htsum : ∑' j : S.idx, ∫ x in (Ω : Set _), F j x =
      ∫ x in (Ω : Set _), S.eigfun i x * neumannHeatSemigroup S h t x := by
    refine (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; unfold neumannHeatSemigroup; rw [← tsum_mul_left]
    congr 1; funext j; dsimp only [F, c]; ring
  have hsing : ∑' j : S.idx, ∫ x in (Ω : Set _), F j x = ∫ x in (Ω : Set _), F i x := by
    refine tsum_eq_single i fun j hj ↦ ?_
    dsimp only [F]; rw [integral_const_mul, S.eigfun_inner_ne hj.symm, mul_zero]
  rw [← htsum, hsing]
  dsimp only [F, c]; rw [integral_const_mul, S.eigfun_inner_self i, mul_one]

/-- For `t > 0`, `neumannHeatOpL2 S t h` agrees a.e. on `Ω` with the smooth function
`neumannHeatSemigroup S h t`. -/
theorem neumannHeatOpL2_ae_eq_semigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) :
    (neumannHeatOpL2 S t h : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      neumannHeatSemigroup S h t := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hmem : MemLp (neumannHeatSemigroup S h t) 2 (volume.restrict (Ω : Set _)) := by
    obtain ⟨M, hM⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      (contDiff_neumannHeatSemigroup_space S h ht).continuous.continuousOn
    exact MemLp.of_bound
      (((contDiff_neumannHeatSemigroup_space S h ht).continuous.continuousOn.mono
        subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) M
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hM x (subset_closure hx))
  let uL2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hmem.toLp (neumannHeatSemigroup S h t)
  have heq : neumannHeatOpL2 S t h = uL2 := by
    apply S.basis.repr.injective
    ext i
    rw [repr_neumannHeatOpL2 S ht.le h i, S.basis.repr_apply_apply uL2 i, L2.inner_def]
    have hint : ∫ x in (Ω : Set _), ⟪S.basis i x, uL2 x⟫_ℝ =
        ∫ x in (Ω : Set _), S.eigfun i x * neumannHeatSemigroup S h t x := by
      refine integral_congr_ae ?_
      filter_upwards [S.eigfun_ae i, hmem.coeFn_toLp] with x h1 h2
      rw [← h1, h2]; simp [mul_comm]
    rw [hint, integral_eigfun_mul_neumannHeatSemigroup S h ht i]
  rw [heq]
  exact hmem.coeFn_toLp

theorem neumannHeatSemigroup_add_time (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    neumannHeatSemigroup S (neumannHeatOpL2 S s h) t x = neumannHeatSemigroup S h (t + s) x := by
  unfold neumannHeatSemigroup
  congr 1; funext i
  rw [repr_neumannHeatOpL2 S hs h i,
    show -(S.eigval i) * (t + s) = -(S.eigval i) * t + -(S.eigval i) * s by ring, Real.exp_add]
  ring

/-- Strong `L²(Ω)` continuity of `t ↦ neumannHeatOpL2 S t h` as `t → 0⁺`. -/
theorem tendsto_neumannHeatOpL2_zero (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun t ↦ neumannHeatOpL2 S t h) (𝓝[≥] (0 : ℝ)) (𝓝 h) := by
  have h1 := S.basis.repr.symm.continuous.continuousAt.tendsto.comp
    (tendsto_expDiagMulLp2_zero S.eigval S.eigval_nonneg (S.basis.repr h))
  unfold neumannHeatOpL2
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply] using h1

/-- Parseval identity for `neumannHeatSemigroup S h t` (`t > 0`). -/
theorem integral_sq_neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (neumannHeatSemigroup S h t x) ^ 2 =
      ∑' i : S.idx, Real.exp (-2 * S.eigval i * t) * (S.basis.repr h i) ^ 2 := by
  have h1 : ∫ x in (Ω : Set _), (neumannHeatSemigroup S h t x) ^ 2 =
      ‖neumannHeatOpL2 S t h‖ ^ 2 := by
    have hinner : ⟪neumannHeatOpL2 S t h, neumannHeatOpL2 S t h⟫_ℝ =
        ∫ x in (Ω : Set _), ⟪(neumannHeatOpL2 S t h) x, (neumannHeatOpL2 S t h) x⟫_ℝ :=
      L2.inner_def _ _
    rw [real_inner_self_eq_norm_sq] at hinner
    rw [hinner]
    refine integral_congr_ae ?_
    filter_upwards [neumannHeatOpL2_ae_eq_semigroup S h ht] with x hx
    rw [hx]; simp [sq]
  rw [h1, ← S.basis.repr.norm_map (neumannHeatOpL2 S t h), lp2_norm_sq_eq_tsum]
  congr 1; funext i
  rw [repr_neumannHeatOpL2 S ht.le h i, mul_pow, ← Real.exp_natCast_mul]
  congr 2; ring

/-- Large-time (`t ≥ 1`) uniform exponential decay of `p(t, x, y) - |Ω|⁻¹` on
`closure Ω × closure Ω`. -/
theorem exists_neumannHeatKernel_largeTime_bound (S : NeumannEigenbasis hn Ω hΩ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t →
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |neumannHeatKernel S t x y - (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))⁻¹| ≤
          C * Real.exp (-S.gap * t) := by
  let M : ℝ := S.polyBoundC 0 * S.polyBoundC 0 * Real.exp (S.gap / 2)
  let d : ℕ := S.polyBoundDeg 0 + S.polyBoundDeg 0
  let s : ℝ := ∑' i : S.idx, (1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))
  have hs_sum : Summable
      (fun i : S.idx ↦ (1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) :=
    S.summable_poly_exp d (by norm_num)
  have hs_nn : 0 ≤ s := tsum_nonneg fun i ↦ by have := S.eigval_nonneg i; positivity
  have hM_nn : 0 ≤ M := by have := S.polyBoundC_nonneg 0; positivity
  refine ⟨M * s, mul_nonneg hM_nn hs_nn, fun {t} ht x hx y hy ↦ ?_⟩
  classical
  have ht0 : 0 < t := by linarith
  have hsplit := (summable_neumannHeatKernel_terms S ht0 x y).tsum_eq_add_tsum_ite S.zeroIdx
  have hzero : Real.exp (-(S.eigval S.zeroIdx) * t) * S.eigfun S.zeroIdx x * S.eigfun S.zeroIdx y =
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))⁻¹ := by
    rw [S.eigval_zeroIdx, neg_zero, zero_mul, Real.exp_zero, one_mul, S.eigfun_zeroIdx_mul hx hy]
  have hdiff : neumannHeatKernel S t x y -
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))⁻¹ =
      ∑' i : S.idx, if i = S.zeroIdx then 0
        else Real.exp (-(S.eigval i) * t) * S.eigfun i x * S.eigfun i y := by
    unfold neumannHeatKernel
    rw [hsplit, hzero, add_sub_cancel_left]
  rw [hdiff]
  have hbd : ∀ i : S.idx,
      ‖if i = S.zeroIdx then (0 : ℝ)
        else Real.exp (-(S.eigval i) * t) * S.eigfun i x * S.eigfun i y‖ ≤
      (M * Real.exp (-S.gap * t)) *
        ((1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) := fun i ↦ by
    by_cases hi : i = S.zeroIdx
    · simp only [hi, ↓reduceIte, norm_zero]; have := S.eigval_nonneg S.zeroIdx; positivity
    · simp only [hi, ↓reduceIte]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(S.eigval i) * t) ≤
          Real.exp (S.gap / 2) * Real.exp (-S.gap * t) * Real.exp (-(S.eigval i) * (1 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [S.gap_le i hi])
      have h1 := norm_eigfun_le S i x; have h2 := norm_eigfun_le S i y
      have hC0 := S.polyBoundC_nonneg 0
      have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
      calc Real.exp (-(S.eigval i) * t) * ‖S.eigfun i x‖ * ‖S.eigfun i y‖
          ≤ (Real.exp (S.gap / 2) * Real.exp (-S.gap * t) * Real.exp (-(S.eigval i) * (1 / 2))) *
              (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
              (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) := by gcongr
        _ = (M * Real.exp (-S.gap * t)) *
              ((1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) := by
            dsimp only [M, d]; rw [pow_add]; ring
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (hs_sum.mul_left _)
  refine ((norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hbd hsum_norm (hs_sum.mul_left _))).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [s]; ring

/-- Large-time (`t ≥ 1`) uniform exponential decay of `∇_x p(t, x, y)` on
`closure Ω × closure Ω`. -/
theorem exists_gradient_neumannHeatKernel_largeTime_bound (S : NeumannEigenbasis hn Ω hΩ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t →
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient (fun z ↦ neumannHeatKernel S t z y) x‖ ≤ C * Real.exp (-S.gap * t) := by
  let M : ℝ := S.polyBoundC 0 * S.polyBoundC 1 * Real.exp (S.gap / 2)
  let d : ℕ := S.polyBoundDeg 0 + S.polyBoundDeg 1
  let s : ℝ := ∑' i : S.idx, (1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))
  have hs_sum : Summable
      (fun i : S.idx ↦ (1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) :=
    S.summable_poly_exp d (by norm_num)
  have hs_nn : 0 ≤ s := tsum_nonneg fun i ↦ by have := S.eigval_nonneg i; positivity
  have hM_nn : 0 ≤ M := by
    have := S.polyBoundC_nonneg 0; have := S.polyBoundC_nonneg 1; positivity
  have hgrad0 : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      gradient (S.eigfun S.zeroIdx) x = 0 := by
    have hcont : Continuous (gradient (S.eigfun S.zeroIdx)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((S.eigfun_contDiff S.zeroIdx).continuous_fderiv (by simp))
    have hΩ_eq : EqOn (gradient (S.eigfun S.zeroIdx)) 0 (Ω : Set _) := fun z hz ↦ by
      have hev : S.eigfun S.zeroIdx =ᶠ[𝓝 z] fun _ ↦
          S.zeroSign * (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))⁻¹ :=
        Filter.mem_of_superset (Ω.isOpen.mem_nhds hz) fun w hw ↦
          S.eigfun_zeroIdx w (subset_closure hw)
      unfold gradient
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
    exact closure_minimal hΩ_eq (isClosed_eq hcont continuous_const)
  refine ⟨M * s, mul_nonneg hM_nn hs_nn, fun {t} ht x hx y _ ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  rw [gradient_neumannHeatKernel_eq_tsum S ht0 x y]
  have hbd : ∀ i : S.idx,
      ‖(Real.exp (-(S.eigval i) * t) * S.eigfun i y) • gradient (S.eigfun i) x‖ ≤
      (M * Real.exp (-S.gap * t)) *
        ((1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) := fun i ↦ by
    by_cases hi : i = S.zeroIdx
    · rw [hi, hgrad0 x hx, smul_zero, norm_zero]
      have := S.eigval_nonneg S.zeroIdx; positivity
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hg : ‖gradient (S.eigfun i) x‖ = ‖fderiv ℝ (S.eigfun i) x‖ := by
        unfold gradient; exact (InnerProductSpace.toDual ℝ _).symm.norm_map _
      rw [hg]
      have hexp : Real.exp (-(S.eigval i) * t) ≤
          Real.exp (S.gap / 2) * Real.exp (-S.gap * t) * Real.exp (-(S.eigval i) * (1 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [S.gap_le i hi])
      have h1 := norm_eigfun_le S i y; have h2 := norm_fderiv_eigfun_le S i x
      have hC0 := S.polyBoundC_nonneg 0; have hC1 := S.polyBoundC_nonneg 1
      have hlam : 0 ≤ 1 + S.eigval i := by linarith [S.eigval_nonneg i]
      calc Real.exp (-(S.eigval i) * t) * |S.eigfun i y| * ‖fderiv ℝ (S.eigfun i) x‖
          ≤ (Real.exp (S.gap / 2) * Real.exp (-S.gap * t) * Real.exp (-(S.eigval i) * (1 / 2))) *
              (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) *
              (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) := by
            gcongr; simpa [Real.norm_eq_abs] using h1
        _ = (M * Real.exp (-S.gap * t)) *
              ((1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) := by
            dsimp only [M, d]; rw [pow_add]; ring
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (hs_sum.mul_left _)
  calc ‖∑' i, (Real.exp (-(S.eigval i) * t) * S.eigfun i y) • gradient (S.eigfun i) x‖
      ≤ ∑' i, ‖(Real.exp (-(S.eigval i) * t) * S.eigfun i y) • gradient (S.eigfun i) x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' i, (M * Real.exp (-S.gap * t)) *
          ((1 + S.eigval i) ^ d * Real.exp (-(S.eigval i) * (1 / 2))) :=
        Summable.tsum_le_tsum hbd hsum_norm (hs_sum.mul_left _)
    _ = M * s * Real.exp (-S.gap * t) := by rw [tsum_mul_left]; dsimp only [s]; ring

end IntegralAndL2Semigroup
end
end
end TauCeti.PDE
