/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherWeakSol
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Interior `H²` regularity and weak linearized PDE for truncated area weak solutions

This module upgrades the uniform `L²` difference-quotient bound of
`PaperLib.Geometry.MeanCurvatureBernstein.HigherWeakSol` to full interior `H²` regularity on
arbitrary concentric balls `B(x₀, ρ) ⊂ B(x₀, r)` (`0 < ρ < r`) in arbitrary dimension `n`, and
proves that every partial derivative `∂_k u` solves the uniformly elliptic divergence-form
linearized PDE `-div(truncAreaHessMatrix M (∇ u) ∇ (∂_k u)) = 0`. All results hold under
standard Lean axioms.

## Main results (in `PaperLib.Geometry.MeanCurvatureBernstein`)

* `exists_partial_w1p_and_linearized_pde_on_ball`: quantitative interior `H²` estimate and weak
  linearized PDE for each partial derivative `∂_k u` on `B(x₀, ρ)` for `0 < ρ < r` in `ℝⁿ`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace PaperLib.Geometry.MeanCurvatureBernstein

private theorem lp_coeFn_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero E p μ).trans (Eventually.of_forall fun _ ↦ rfl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2, Finset.sum_insert ha]

private theorem continuous_toEuclideanCLM_truncAreaHessMatrix {n : ℕ} (M : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p)) := by
  have hf : (fun p : EuclideanSpace ℝ (Fin n) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p)) =
      fderiv ℝ (truncAreaGrad M) :=
    funext fun p ↦ (hasFDerivAt_truncAreaGrad M p).fderiv.symm
  rw [hf]
  exact ((truncAreaGrad_contDiff M).of_le (by simp)).continuous_fderiv one_ne_zero

private theorem eLpNorm_toReal_le_of_setIntegral_sq_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : ℝ} (hB : 0 ≤ B)
    (hf_mem : MemLp f 2 (volume.restrict S)) (hsq : ∫ x in S, ‖f x‖ ^ 2 ≤ B ^ 2) :
    (eLpNorm f 2 (volume.restrict S)).toReal ≤ B := by
  have hsq_eq : ((eLpNorm f 2 (volume.restrict S)).toReal) ^ 2 = ∫ x in S, ‖f x‖ ^ 2 := by
    have h1 := hf_mem.norm_toLp_sq
    rwa [Lp.norm_def, eLpNorm_congr_ae hf_mem.coeFn_toLp] at h1
  have hsq' : ((eLpNorm f 2 (volume.restrict S)).toReal) ^ 2 ≤ B ^ 2 := hsq_eq.trans_le hsq
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 (volume.restrict S))]

private theorem dq_test_integral_eq_zero {n : ℕ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ r : ℝ} (_hρ : 0 < ρ) (hρr : ρ < r)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2} (hu : IsTruncAreaWeakSol M u)
    (k : Fin n)
    (φ : 𝓓((⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    {δK t : ℝ} (hδK : 0 < δK)
    (hδKB1 : cthickening δK (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆ ball x₀ ρ)
    (ht_ne : t ≠ 0) (ht_r : |t| < r - ρ) (ht_δ : |t| < δK / 2) :
    ∫ x in ball x₀ ρ,
      ⟪t⁻¹ • (truncAreaGrad M
          (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k)) -
          truncAreaGrad M (W1p.gradient u x)),
        ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB1O : B₁ ≤ Omega := ball_subset_ball hρr.le
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ k
  have hek_norm : ‖ek‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport
  have hKB1 : K ⊆ (B₁ : Set (EuclideanSpace ℝ (Fin n))) := φ.tsupport_subset
  let φ_t_fun : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (-t)⁻¹ * ((φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek) - φ x)
  have hφ_t_cd : ContDiff ℝ ∞ φ_t_fun :=
    contDiff_const.mul ((φ.contDiff.comp (contDiff_id.add contDiff_const)).sub φ.contDiff)
  have hφ_t_ts : tsupport φ_t_fun ⊆ cthickening δK K := by
    refine closure_minimal ?_ isClosed_cthickening
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have h1 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (self_subset_cthickening _ hm)
    have h2 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ?_
      refine Metric.mem_cthickening_of_dist_le x (x + (-t) • ek) δK K hm ?_
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_neg, hek_norm, mul_one]
      linarith
    have h0 : φ_t_fun x = 0 := by dsimp only [φ_t_fun]; rw [h1, h2, sub_self, mul_zero]
    exact hx h0
  have hφ_t_cpt : HasCompactSupport φ_t_fun :=
    hKc.cthickening.of_isClosed_subset (isClosed_tsupport _) hφ_t_ts
  let φ_t : 𝓓(Omega, ℝ) := ⟨φ_t_fun, hφ_t_cd, hφ_t_cpt, hφ_t_ts.trans (hδKB1.trans hB1O)⟩
  have htest_φt := (isTruncAreaWeakSol_iff_forall_testFunction M u).1 hu φ_t
  have hgrad_φt (x : EuclideanSpace ℝ (Fin n)) :
      ∇ (φ_t : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (-t)⁻¹ • (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek) -
          ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
    have hd1 : HasFDerivAt (fun y ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (y + (-t) • ek))
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek)) x := by
      have htr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y + (-t) • ek)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).add_const ((-t) • ek)
      have hc := ((φ.contDiff.differentiable (by simp) _).hasFDerivAt).comp x htr
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
    have hd2 : HasFDerivAt (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hdt := (hd1.fun_sub hd2).const_mul (-t)⁻¹
    change (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ φ_t_fun x) = _
    rw [hdt.fderiv, map_smul, map_sub]
    rfl
  let Aext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun x ↦ truncAreaGrad M (W1p.gradient u x))
  have hAext_mem : MemLp Aext 2 volume :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (memLp_truncAreaGrad_gradient M u)
  have hφ_grad_cont : Continuous (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :=
    (contDiff_gradient_testFunction φ).continuous
  have hφg_mem : MemLp (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) 2 volume :=
    hφ_grad_cont.memLp_of_hasCompactSupport
      (φ.hasCompactSupport.mono' fun x hx ↦ by_contra fun hm ↦
        hx (gradient_of_notMem_tsupport hm))
  have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient u x),
        ∇ (φ_t : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      (-t)⁻¹ * ((∫ x, ⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek)⟫_ℝ) -
        (∫ x, ⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)) := by
    rw [← integral_indicator Omega.isOpen.measurableSet]
    have heq : (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator (fun x ↦
        ⟪truncAreaGrad M (W1p.gradient u x),
          ∇ (φ_t : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =
        fun x ↦ (-t)⁻¹ *
          (⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek)⟫_ℝ -
          ⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
      ext x
      by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
      · simp only [Aext, indicator_of_mem hxO, hgrad_φt x, inner_smul_right, inner_sub_right]
      · simp only [Aext, indicator_of_notMem hxO, inner_zero_left, sub_self, mul_zero]
    rw [heq, integral_const_mul, integral_sub]
    · exact integrable_inner_of_memLp hAext_mem
        (hφg_mem.comp_measurePreserving (measurePreserving_add_right volume ((-t) • ek)))
    · exact integrable_inner_of_memLp hAext_mem hφg_mem
  have htr : ∫ x, ⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek)⟫_ℝ =
      ∫ x, ⟪Aext (x + t • ek), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
    rw [← integral_add_right_eq_self (μ := volume)
      (fun x ↦ ⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x + (-t) • ek)⟫_ℝ) (t • ek)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  have hA_trans : MemLp (fun x ↦ Aext (x + t • ek)) 2 volume :=
    hAext_mem.comp_measurePreserving (measurePreserving_add_right volume (t • ek))
  rw [htr, ← integral_sub (integrable_inner_of_memLp hA_trans hφg_mem)
    (integrable_inner_of_memLp hAext_mem hφg_mem)] at h1
  rw [h1, inv_neg, neg_mul, neg_eq_zero, mul_eq_zero] at htest_φt
  have hz := htest_φt.resolve_left (inv_ne_zero ht_ne)
  have h2 : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
      ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)),
        ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      t⁻¹ * ∫ x, (⟪Aext (x + t • ek), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ -
        ⟪Aext x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
    rw [← integral_const_mul, ← integral_indicator B₁.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxK : x ∈ K
    · have hxB1 : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n))) := hKB1 hxK
      have hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := hB1O hxB1
      have hxOt : x + t • ek ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
        change dist (x + t • ek) x₀ < r
        have hx_d : dist x x₀ < ρ := hxB1
        calc dist (x + t • ek) x₀ ≤ dist (x + t • ek) x + dist x x₀ := dist_triangle _ _ _
          _ = |t| + dist x x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                hek_norm, mul_one]
          _ < (r - ρ) + ρ := add_lt_add ht_r hx_d
          _ = r := sub_add_cancel r ρ
      simp only [Aext, indicator_of_mem hxB1, indicator_of_mem hxO, indicator_of_mem hxOt,
        inner_smul_left, inner_sub_left, conj_trivial]
    · have h0 : ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        gradient_of_notMem_tsupport hxK
      by_cases hxB1 : x ∈ (B₁ : Set (EuclideanSpace ℝ (Fin n)))
      · simp only [indicator_of_mem hxB1, h0, inner_zero_right, sub_self, mul_zero]
      · simp only [indicator_of_notMem hxB1, h0, inner_zero_right, sub_self, mul_zero]
  exact h2.trans (by rw [hz, mul_zero])

private theorem term2_coord_approx_bound {n : ℕ} (hn : 0 < n)
    {B₁ : Opens (EuclideanSpace ℝ (Fin n))}
    {u_grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin n → Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))}
    {V0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ : Fin n → 𝓓(B₁, ℝ)}
    {ek : EuclideanSpace ℝ (Fin n)} {t Bbound ε : ℝ} (hBbound0 : 0 ≤ Bbound) (hε : 0 < ε)
    (hV0_coord_mem : ∀ j : Fin n, MemLp (fun x ↦ (V0 x) j) 2 volume)
    (hg_norm : ∀ j : Fin n, ‖g j‖ ≤ Bbound)
    (hΔt_mem : MemLp (fun x ↦ t⁻¹ • (u_grad (x + t • ek) - u_grad x)) 2
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))))
    (hΔt_norm : (eLpNorm (fun x ↦ t⁻¹ • (u_grad (x + t • ek) - u_grad x)) 2
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))).toReal ≤ Bbound)
    (hχ_approx : ∀ j : Fin n,
      eLpNorm (fun x ↦ (V0 x) j - χ j x) 2 volume ≤
        ENNReal.ofReal (ε / (6 * (n : ℝ) * (Bbound + 1))))
    (ht_χ : ∀ j : Fin n,
      |(∫ x, t⁻¹ * (⟪u_grad (x + t • ek), EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ -
          ⟪u_grad x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) * χ j x) -
        (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x)| <
        ε / (3 * (n : ℝ)))
    {G_vec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_ae : G_vec =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∑ j : Fin n, (g j x) • EuclideanSpace.basisFun (Fin n) ℝ j) :
    |(∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
        ⟪t⁻¹ • (u_grad (x + t • ek) - u_grad x), V0 x⟫_ℝ) -
      (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪G_vec x, V0 x⟫_ℝ)| ≤
      2 * ε / 3 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let Δt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ t⁻¹ • (u_grad (x + t • ek) - u_grad x)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let δ_app : ℝ := ε / (6 * (n : ℝ) * (Bbound + 1))
  have hδ_app_pos : 0 < δ_app := by positivity
  have hsplit_Δ : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, V0 x⟫_ℝ =
      ∑ j : Fin n, ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
        (t⁻¹ * (⟪u_grad (x + t • ek), b j⟫_ℝ - ⟪u_grad x, b j⟫_ℝ)) * (V0 x) j := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm, ← inner_basisFun_eq_apply (Δt x) j]
      simp only [Δt, b, real_inner_smul_left, inner_sub_left]
    · intro j _
      have h1 : MemLp (fun x ↦ t⁻¹ * (⟪u_grad (x + t • ek), b j⟫_ℝ - ⟪u_grad x, b j⟫_ℝ)) 2
          (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
        (hΔt_mem.inner_const (b j)).ae_eq (Eventually.of_forall fun x ↦ by
          simp [real_inner_smul_left, inner_sub_left])
      exact h1.integrable_mul ((hV0_coord_mem j).mono_measure Measure.restrict_le_self)
  have hsplit_G : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪G_vec x, V0 x⟫_ℝ =
      ∑ j : Fin n, ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * (V0 x) j := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae ?_
      filter_upwards [hG_ae] with x hx
      rw [hx, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
      congr 1
      rw [← inner_basisFun_eq_apply (∑ i : Fin n, (g i x) • b i) j, sum_inner]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_left, inner_basisFun_eq_apply]
        simp [b, EuclideanSpace.basisFun_apply]
      · intro i _ hij
        rw [real_inner_smul_left, inner_basisFun_eq_apply]
        simp [b, EuclideanSpace.basisFun_apply, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro j _
      exact (Lp.memLp (g j)).integrable_mul
        ((hV0_coord_mem j).mono_measure Measure.restrict_le_self)
  rw [hsplit_Δ, hsplit_G, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin n, ((∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
          (t⁻¹ * (⟪u_grad (x + t • ek), b j⟫_ℝ - ⟪u_grad x, b j⟫_ℝ)) * (V0 x) j) -
          (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * (V0 x) j))|
      ≤ ∑ j : Fin n, |(∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
          (t⁻¹ * (⟪u_grad (x + t • ek), b j⟫_ℝ - ⟪u_grad x, b j⟫_ℝ)) * (V0 x) j) -
          (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * (V0 x) j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (2 * ε / (3 * (n : ℝ))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        let Dj : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ t⁻¹ * (⟪u_grad (x + t • ek), b j⟫_ℝ - ⟪u_grad x, b j⟫_ℝ)
        have hDj_mem : MemLp Dj 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
          (hΔt_mem.inner_const (b j)).ae_eq (Eventually.of_forall fun x ↦ by
            simp [Dj, real_inner_smul_left, inner_sub_left])
        have hDj_norm : ‖hDj_mem.toLp Dj‖ ≤ Bbound := by
          rw [Lp.norm_def, eLpNorm_congr_ae hDj_mem.coeFn_toLp]
          have hle : eLpNorm Dj 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) ≤
              eLpNorm Δt 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) := by
            refine eLpNorm_mono_ae hDj_mem.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
            rw [Real.norm_eq_abs, show Dj x = ⟪Δt x, b j⟫_ℝ by
              simp [Dj, Δt, real_inner_smul_left, inner_sub_left]]
            simpa [b.orthonormal.1 j] using abs_real_inner_le_norm (Δt x) (b j)
          exact (ENNReal.toReal_mono hΔt_mem.eLpNorm_ne_top hle).trans hΔt_norm
        have hdiff_mem :
            MemLp (fun x ↦ (V0 x) j - χ j x) 2
              (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
          ((hV0_coord_mem j).sub
            ((χ j).continuous.memLp_of_hasCompactSupport
              (χ j).hasCompactSupport)).mono_measure Measure.restrict_le_self
        have hdiff_norm : ‖hdiff_mem.toLp (fun x ↦ (V0 x) j - χ j x)‖ ≤ δ_app := by
          rw [Lp.norm_def, eLpNorm_congr_ae hdiff_mem.coeFn_toLp]
          have hle := (eLpNorm_mono_measure (fun x ↦ (V0 x) j - χ j x)
            (Measure.restrict_le_self (μ := volume)
              (s := (B₁ : Set (EuclideanSpace ℝ (Fin n)))))).trans (hχ_approx j)
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
            (ENNReal.toReal_ofReal hδ_app_pos.le)
        have hχ_mem : MemLp (χ j : EuclideanSpace ℝ (Fin n) → ℝ) 2
            (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
          ((χ j).continuous.memLp_of_hasCompactSupport (χ j).hasCompactSupport).mono_measure
            Measure.restrict_le_self
        have hχ_set : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * χ j x =
            ∫ x, Dj x * χ j x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            have h0 : (χ j : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((χ j).tsupport_subset hm)
            simp [h0]
        have hcs1 : |∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
            Dj x * ((V0 x) j - χ j x)| ≤ Bbound * δ_app := by
          have h1 : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
              Dj x * ((V0 x) j - χ j x) =
              ⟪hDj_mem.toLp Dj, hdiff_mem.toLp (fun x ↦ (V0 x) j - χ j x)⟫_ℝ := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hDj_mem.coeFn_toLp, hdiff_mem.coeFn_toLp] with x h1 h2
            rw [h1, h2, real_inner_comm]; rfl
          rw [h1]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hDj_norm hdiff_norm (norm_nonneg _) hBbound0)
        have hcs2 : |∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
            g j x * ((V0 x) j - χ j x)| ≤ Bbound * δ_app := by
          have h1 : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
              g j x * ((V0 x) j - χ j x) =
              ⟪g j, hdiff_mem.toLp (fun x ↦ (V0 x) j - χ j x)⟫_ℝ := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hdiff_mem.coeFn_toLp] with x h2
            rw [h2, real_inner_comm]; rfl
          rw [h1]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hg_norm j) hdiff_norm (norm_nonneg _) hBbound0)
        have hsplit_j :
            (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * (V0 x) j) -
              (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * (V0 x) j) =
            ((∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * ((V0 x) j - χ j x)) -
              (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * ((V0 x) j - χ j x))) +
            ((∫ x, Dj x * χ j x) -
              (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x)) := by
          rw [← hχ_set]
          have ha1 : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
              Dj x * ((V0 x) j - χ j x) =
              (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * (V0 x) j) -
                (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * χ j x) := by
            simp_rw [mul_sub]
            exact integral_sub
              (hDj_mem.integrable_mul ((hV0_coord_mem j).mono_measure Measure.restrict_le_self))
              (hDj_mem.integrable_mul hχ_mem)
          have ha2 : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
              g j x * ((V0 x) j - χ j x) =
              (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * (V0 x) j) -
                (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x) := by
            simp_rw [mul_sub]
            exact integral_sub
              ((Lp.memLp (g j)).integrable_mul
                ((hV0_coord_mem j).mono_measure Measure.restrict_le_self))
              ((Lp.memLp (g j)).integrable_mul hχ_mem)
          linarith
        rw [hsplit_j]
        have htri1 := abs_add_le
          ((∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * ((V0 x) j - χ j x)) -
            (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * ((V0 x) j - χ j x)))
          ((∫ x, Dj x * χ j x) -
            (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x))
        have htri2 := abs_sub
          (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), Dj x * ((V0 x) j - χ j x))
          (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * ((V0 x) j - χ j x))
        have hBδ : Bbound * δ_app ≤ ε / (6 * (n : ℝ)) := by
          dsimp only [δ_app]
          have h1 : Bbound / (Bbound + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          calc Bbound * (ε / (6 * (n : ℝ) * (Bbound + 1)))
              = (ε / (6 * (n : ℝ))) * (Bbound / (Bbound + 1)) := by
                have hpos1 : (0 : ℝ) < Bbound + 1 := by positivity
                field_simp [hpos1.ne', hnpos.ne']
            _ ≤ (ε / (6 * (n : ℝ))) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ε / (6 * (n : ℝ)) := mul_one _
        have hsum_eps : ε / (6 * (n : ℝ)) + ε / (6 * (n : ℝ)) + ε / (3 * (n : ℝ)) =
            2 * ε / (3 * (n : ℝ)) := by field_simp [hnpos.ne']; ring
        linarith [ht_χ j]
    _ = 2 * ε / 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnpos.ne']

private def hessAvg {n : ℕ} (M : ℝ)
    (z : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ s in (0 : ℝ)..1,
    Matrix.toEuclideanCLM (𝕜 := ℝ)
      (truncAreaHessMatrix M (z.1.1 + s • (z.1.2 - z.1.1))) z.2

private theorem continuous_hessAvg {n : ℕ} (M : ℝ) : Continuous (hessAvg (n := n) M) := by
  have hjoint : Continuous (fun zp : ((EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (truncAreaHessMatrix M (zp.1.1.1 + zp.2 • (zp.1.1.2 - zp.1.1.1))) zp.1.2) :=
    ((continuous_toEuclideanCLM_truncAreaHessMatrix M).comp (continuous_fst.fst.fst.add
      (continuous_snd.smul (continuous_fst.fst.snd.sub continuous_fst.fst.fst)))).clm_apply
      continuous_fst.snd
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

private theorem mapsTo_ball_shift {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ₂ r t : ℝ}
    (_hρ₂r : ρ₂ < r) (k : Fin n) (ht_r : |t| < r - ρ₂) :
    MapsTo (· + t • EuclideanSpace.basisFun (Fin n) ℝ k) (ball x₀ ρ₂) (ball x₀ r) := by
  intro x hx
  have hek_norm : ‖EuclideanSpace.basisFun (Fin n) ℝ k‖ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k
  change dist (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) x₀ < r
  calc dist (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) x₀
      ≤ dist (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) x + dist x x₀ :=
        dist_triangle _ _ _
    _ = |t| + dist x x₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
    _ < (r - ρ₂) + ρ₂ := add_lt_add ht_r hx
    _ = r := sub_add_cancel r ρ₂

private theorem memLp_dq_gradient_of_lt {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {ρ ρ₂ r t : ℝ} (hρρ₂ : ρ ≤ ρ₂) (hρ₂r : ρ₂ < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) (k : Fin n) (ht_r : |t| < r - ρ₂) :
    MemLp (fun x ↦ t⁻¹ • (W1p.gradient u
        (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) - W1p.gradient u x)) 2
      (volume.restrict (ball x₀ ρ)) := by
  let U₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ₂, isOpen_ball⟩
  have hU1O : U₁ ≤ ⟨ball x₀ r, isOpen_ball⟩ := ball_subset_ball hρ₂r.le
  have hU1_map : MapsTo (· + t • EuclideanSpace.basisFun (Fin n) ℝ k)
      (U₁ : Set (EuclideanSpace ℝ (Fin n))) (ball x₀ r) := mapsTo_ball_shift hρ₂r k ht_r
  exact ((Lp.memLp (W1p.gradient
    (W1p.differenceQuotient hU1O (EuclideanSpace.basisFun (Fin n) ℝ k) t hU1_map u))).ae_eq
    (W1p.gradient_differenceQuotient_ae hU1O _ t hU1_map u)).mono_measure
    (Measure.restrict_mono (ball_subset_ball hρρ₂) le_rfl)

private theorem term1_vt_approx_bound {n : ℕ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ ρ₂ r Bbound Cφ ε t : ℝ}
    {L_M : ℝ≥0} (_hρ : 0 < ρ) (hρρ₂ : ρ < ρ₂) (hρ₂r : ρ₂ < r)
    (hBbound0 : 0 ≤ Bbound) (hCφ0 : 0 ≤ Cφ)
    (hL_M : LipschitzWith L_M (fun p : EuclideanSpace ℝ (Fin n) ↦
      PDE.matrixBilinearForm (truncAreaHessMatrix M p)))
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2} (k : Fin n)
    (φ : 𝓓((⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hCφ_le : ∀ x, ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Cφ) (ht_r : |t| < r - ρ₂)
    (hΔt_mem : MemLp (fun x ↦ t⁻¹ • (W1p.gradient u
        (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) - W1p.gradient u x)) 2
      (volume.restrict (ball x₀ ρ)))
    (hΔt_norm : (eLpNorm (fun x ↦ t⁻¹ • (W1p.gradient u
        (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) - W1p.gradient u x)) 2
      (volume.restrict (ball x₀ ρ))).toReal ≤ Bbound)
    (hV0_mem : MemLp (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (truncAreaHessMatrix M (W1p.gradient u x))
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) 2
      (volume.restrict (ball x₀ ρ)))
    (ht_trans : (eLpNorm (fun x ↦
        (ball x₀ r).indicator
          (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
        (ball x₀ r).indicator
          (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          x) 2 volume).toReal *
        ((L_M : ℝ) * Cφ * (Bbound + 1)) < ε / 3) :
    MemLp (fun x ↦ (∫ s in (0 : ℝ)..1,
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (truncAreaHessMatrix M (W1p.gradient u x + s • (W1p.gradient u
            (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) - W1p.gradient u x)))
          (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (truncAreaHessMatrix M (W1p.gradient u x))
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) 2
      (volume.restrict (ball x₀ ρ)) ∧
    |∫ x in ball x₀ ρ,
      ⟪t⁻¹ • (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
          W1p.gradient u x),
        (∫ s in (0 : ℝ)..1,
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (truncAreaHessMatrix M (W1p.gradient u x + s • (W1p.gradient u
              (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) - W1p.gradient u x)))
            (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (truncAreaHessMatrix M (W1p.gradient u x))
          (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)⟫_ℝ| ≤ ε / 3 := by
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ k
  let U₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ₂, isOpen_ball⟩
  have hB1U1 : ball x₀ ρ ⊆ (U₁ : Set (EuclideanSpace ℝ (Fin n))) := ball_subset_ball hρρ₂.le
  have hB1O : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball (hρρ₂.trans hρ₂r).le
  have hU1_map : MapsTo (· + t • ek) (U₁ : Set (EuclideanSpace ℝ (Fin n)))
      ((⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) :=
    mapsTo_ball_shift hρ₂r k ht_r
  let p_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (ball x₀ r).indicator (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hp_ext_mem : MemLp p_ext 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2
      (Lp.memLp (W1p.gradient u))
  let Δt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)
  let V0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (W1p.gradient u x))
      (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
  let Vt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∫ s in (0 : ℝ)..1,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (truncAreaHessMatrix M (W1p.gradient u x +
          s • (W1p.gradient u (x + t • ek) - W1p.gradient u x)))
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
  have hVt_sub_bound : ∀ x ∈ ball x₀ ρ,
      ‖Vt x - V0 x‖ ≤ (L_M : ℝ) * Cφ * ‖p_ext (x + t • ek) - p_ext x‖ := by
    intro x hxB1
    by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    · have hxO : x ∈ ball x₀ r := hB1O hxB1
      have hxOt : x + t • ek ∈ ball x₀ r := hU1_map (hB1U1 hxB1)
      have h1 := norm_integral_hess_sub_le M hL_M (W1p.gradient u x)
        (W1p.gradient u (x + t • ek)) (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
      have h2 := mul_le_mul_of_nonneg_left (hCφ_le x)
        (mul_nonneg L_M.coe_nonneg
          (norm_nonneg (W1p.gradient u (x + t • ek) - W1p.gradient u x)))
      have hp_eq : p_ext (x + t • ek) - p_ext x =
          W1p.gradient u (x + t • ek) - W1p.gradient u x := by
        simp only [p_ext, indicator_of_mem hxO, indicator_of_mem hxOt]
      rw [hp_eq]
      linarith
    · have h0 : ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        gradient_of_notMem_tsupport hxK
      simp only [Vt, V0, h0, map_zero, intervalIntegral.integral_zero, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg L_M.coe_nonneg hCφ0) (norm_nonneg _)
  have hVt_mem : MemLp (fun x ↦ Vt x - V0 x) 2 (volume.restrict (ball x₀ ρ)) := by
    have hm1 : AEStronglyMeasurable (fun x ↦ W1p.gradient u (x + t • ek))
        (volume.restrict (ball x₀ ρ)) :=
      ((Lp.memLp (W1p.gradient (W1p.translate hU1_map u))).aestronglyMeasurable.congr
        (W1p.gradient_translate_ae hU1_map u)).mono_measure (Measure.restrict_mono hB1U1 le_rfl)
    have hm2 : AEStronglyMeasurable (fun x ↦ W1p.gradient u x)
        (volume.restrict (ball x₀ ρ)) :=
      (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure (Measure.restrict_mono hB1O le_rfl)
    have hVt_meas : AEStronglyMeasurable Vt (volume.restrict (ball x₀ ρ)) := by
      have hm := (continuous_hessAvg (n := n) M).comp_aestronglyMeasurable
        ((hm2.prodMk hm1).prodMk (contDiff_gradient_testFunction φ).continuous.aestronglyMeasurable)
      exact hm.congr (Eventually.of_forall fun _ ↦ rfl)
    refine ((hp_ext_mem.comp_measurePreserving
        (measurePreserving_add_right volume (t • ek))).sub
      hp_ext_mem).mono_measure Measure.restrict_le_self |>.of_le_mul (c := (L_M : ℝ) * Cφ)
      (hVt_meas.sub hV0_mem.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB1
    exact hVt_sub_bound x hxB1
  refine ⟨hVt_mem, ?_⟩
  have hcs : |∫ x in ball x₀ ρ, ⟪Δt x, Vt x - V0 x⟫_ℝ| ≤
      ‖hΔt_mem.toLp Δt‖ * ‖hVt_mem.toLp (fun x ↦ Vt x - V0 x)‖ := by
    have h1 : ∫ x in ball x₀ ρ, ⟪Δt x, Vt x - V0 x⟫_ℝ =
        ⟪hΔt_mem.toLp Δt, hVt_mem.toLp (fun x ↦ Vt x - V0 x)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΔt_mem.coeFn_toLp, hVt_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_comm]
    rw [h1]
    exact abs_real_inner_le_norm _ _
  have hnorm_Vt : ‖hVt_mem.toLp (fun x ↦ Vt x - V0 x)‖ ≤
      (L_M : ℝ) * Cφ * (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hVt_mem.coeFn_toLp]
    have he : eLpNorm (fun x ↦ Vt x - V0 x) 2 (volume.restrict (ball x₀ ρ)) ≤
        ENNReal.ofReal ((L_M : ℝ) * Cφ) *
          eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume := by
      calc eLpNorm (fun x ↦ Vt x - V0 x) 2 (volume.restrict (ball x₀ ρ))
          ≤ eLpNorm (fun x ↦ ((L_M : ℝ) * Cφ) • (p_ext (x + t • ek) - p_ext x)) 2
              (volume.restrict (ball x₀ ρ)) := by
            refine eLpNorm_mono_ae hVt_mem.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB1
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg L_M.coe_nonneg hCφ0)]
            exact hVt_sub_bound x hxB1
        _ = ENNReal.ofReal ((L_M : ℝ) * Cφ) *
              eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 (volume.restrict (ball x₀ ρ)) := by
            have hsmul : (fun x ↦ ((L_M : ℝ) * Cφ) • (p_ext (x + t • ek) - p_ext x)) =
                ((L_M : ℝ) * Cφ) • fun x ↦ p_ext (x + t • ek) - p_ext x := rfl
            rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg L_M.coe_nonneg hCφ0)]
        _ ≤ ENNReal.ofReal ((L_M : ℝ) * Cφ) *
              eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume := by
            gcongr; exact Measure.restrict_le_self
    have hfin : eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume ≠ ⊤ :=
      ((hp_ext_mem.comp_measurePreserving (measurePreserving_add_right volume (t • ek))).sub
        hp_ext_mem).eLpNorm_ne_top
    calc (eLpNorm (fun x ↦ Vt x - V0 x) 2 (volume.restrict (ball x₀ ρ))).toReal
        ≤ (ENNReal.ofReal ((L_M : ℝ) * Cφ) *
            eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
      _ = (L_M : ℝ) * Cφ *
            (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg L_M.coe_nonneg hCφ0)]
  have hnorm_Δt : ‖hΔt_mem.toLp Δt‖ ≤ Bbound + 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hΔt_mem.coeFn_toLp]; linarith
  calc |∫ x in ball x₀ ρ, ⟪Δt x, Vt x - V0 x⟫_ℝ|
      ≤ ‖hΔt_mem.toLp Δt‖ * ‖hVt_mem.toLp (fun x ↦ Vt x - V0 x)‖ := hcs
    _ ≤ (Bbound + 1) * ((L_M : ℝ) * Cφ *
          (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal) :=
        mul_le_mul hnorm_Δt hnorm_Vt (norm_nonneg _) (by positivity)
    _ = (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal *
          ((L_M : ℝ) * Cφ * (Bbound + 1)) := by ring
    _ ≤ ε / 3 := ht_trans.le

private theorem linearized_energyForm_testFunction_eq_zero {n : ℕ} {M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ r Bbound δt : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) (hBbound0 : 0 ≤ Bbound)
    (hδt : 0 < δt) (hδt_le : δt ≤ (r - ρ) / 2)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2} (hu : IsTruncAreaWeakSol M u)
    (k : Fin n)
    (hdq_bound : ∀ t : ℝ, t ≠ 0 → |t| < δt →
      ∫ x in ball x₀ ρ,
        ‖t⁻¹ • (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
          W1p.gradient u x)‖ ^ 2 ≤ Bbound ^ 2)
    (g : Fin n → Lp ℝ 2 (volume.restrict (ball x₀ ρ)))
    (hg_norm : ∀ j : Fin n, ‖g j‖ ≤ Bbound)
    (hg_weak : ∀ j : Fin n,
      HasWeakLineDerivOn volume ⟨ball x₀ ρ, isOpen_ball⟩
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) (g j)
        (EuclideanSpace.basisFun (Fin n) ℝ k))
    (w : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2)
    (hw_grad_ae :
      (W1p.gradient w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (ball x₀ ρ)]
      fun x ↦ ∑ j : Fin n, (g j x) • EuclideanSpace.basisFun (Fin n) ℝ j)
    (φ : 𝓓((⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
      (W1p.ofTestFunctionₗ volume ⟨ball x₀ ρ, isOpen_ball⟩ 2 φ) = 0 := by
  let ρ₂ : ℝ := (ρ + r) / 2
  have hρρ₂ : ρ < ρ₂ := by dsimp only [ρ₂]; linarith
  have hρ₂r : ρ₂ < r := by dsimp only [ρ₂]; linarith
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB1O : B₁ ≤ Omega := ball_subset_ball hρr.le
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr k.pos
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ek : EuclideanSpace ℝ (Fin n) := b k
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport
  have hKB1 : K ⊆ (B₁ : Set (EuclideanSpace ℝ (Fin n))) := φ.tsupport_subset
  obtain ⟨δK, hδK, hδKB1⟩ := hKc.exists_cthickening_subset_open B₁.isOpen hKB1
  obtain ⟨L_M, hL_M⟩ := matrixBilinearForm_truncAreaHessMatrix_exists_lipschitzWith (n := n) M
  let V0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (W1p.gradient u x))
      (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
  have hφ_grad_cont : Continuous (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :=
    (contDiff_gradient_testFunction φ).continuous
  obtain ⟨Cφ, hCφ⟩ :
      ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ x, ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ Cφ := by
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ K).Nonempty :=
      ⟨0, Or.inl (Metric.mem_closedBall_self zero_le_one)⟩
    obtain ⟨y₀, _, hy₀⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |>.union hKc).exists_isMaxOn
        hne hφ_grad_cont.norm.continuousOn
    refine ⟨‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact hy₀ (Or.inr hxK)
    · rw [gradient_of_notMem_tsupport hxK, norm_zero]; exact norm_nonneg _
  suffices hε_all : ∀ ε : ℝ, 0 < ε →
      |PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
        (W1p.ofTestFunctionₗ volume B₁ 2 φ)| ≤ ε by
    by_contra hne
    have hpos : 0 < |PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
        (W1p.ofTestFunctionₗ volume B₁ 2 φ)| := abs_pos.mpr hne
    linarith [hε_all _ (half_pos hpos)]
  intro ε hε
  have henergy_eq :
      PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
        (W1p.ofTestFunctionₗ volume B₁ 2 φ) =
      ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient w x, V0 x⟫_ℝ := by
    rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
    have hgrad_φ :
        (W1p.gradient (W1p.ofTestFunctionₗ volume B₁ 2 φ) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae 2 φ
    refine integral_congr_ae ?_
    filter_upwards [hgrad_φ] with x hx
    rw [hx, PDE.matrixBilinearForm_apply, truncAreaHessMatrix_dot_mulVec]
    have hrhs : ⟪W1p.gradient w x, V0 x⟫_ℝ =
        (W1p.gradient w x).ofLp ⬝ᵥ (truncAreaHessMatrix M (W1p.gradient u x) *ᵥ
          (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x).ofLp) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, V0]
      rw [mul_comm]; rfl
    rw [hrhs, truncAreaHessMatrix_dot_mulVec,
      real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) (W1p.gradient w x)]
    ring
  let δ_app : ℝ := ε / (6 * (n : ℝ) * (Bbound + 1))
  have hδ_app_pos : 0 < δ_app := by positivity
  have hcont_H := continuous_toEuclideanCLM_truncAreaHessMatrix (n := n) M
  have hV0_mem_vol : MemLp V0 2 volume := by
    have hbound : ∀ x, ‖V0 x‖ ≤ ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ := fun x ↦ by
      calc ‖V0 x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (W1p.gradient u x))‖ *
            ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ := by
            have hfd := (hasFDerivAt_truncAreaGrad M (W1p.gradient u x)).fderiv
            have h1 := norm_fderiv_truncAreaGrad_le_one M (W1p.gradient u x)
            rw [hfd] at h1
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ := one_mul _
    have hφ_mem : MemLp (fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) 2 volume :=
      hφ_grad_cont.memLp_of_hasCompactSupport
        (φ.hasCompactSupport.mono' fun x hx ↦ by_contra fun hm ↦
          hx (gradient_of_notMem_tsupport hm))
    have hmeas_V0 : AEStronglyMeasurable V0 volume := by
      have hm_ext : AEStronglyMeasurable
          ((Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
          volume :=
        ((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
          (Lp.memLp (W1p.gradient u))).aestronglyMeasurable
      have hV0_ae : V0 =ᵐ[volume] fun x ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (truncAreaHessMatrix M ((Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
              (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x))
            (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
        filter_upwards with x
        by_cases hxK : x ∈ K
        · simp only [V0, indicator_of_mem (hB1O (hKB1 hxK))]
        · simp only [V0, gradient_of_notMem_tsupport hxK, map_zero]
      have hcont_app : Continuous (fun p : (EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact (hcont_app.comp_aestronglyMeasurable
        ((hcont_H.comp_aestronglyMeasurable hm_ext).prodMk
          hφ_grad_cont.aestronglyMeasurable)).congr hV0_ae.symm
    exact hφ_mem.of_le_mul (c := 1) hmeas_V0 (Eventually.of_forall fun x ↦ by simpa using hbound x)
  have hV0_coord_mem (j : Fin n) : MemLp (fun x ↦ (V0 x) j) 2 volume :=
    hV0_mem_vol.of_le_mul (c := 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
        hV0_mem_vol.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa using PiLp.norm_apply_le (V0 x) j)
  have hV0_supp (j : Fin n) : ∀ x, x ∉ K → (V0 x) j = 0 := fun x hx ↦ by
    simp only [V0, gradient_of_notMem_tsupport hx, map_zero, PiLp.zero_apply]
  have hex_χ (j : Fin n) : ∃ χ : 𝓓(B₁, ℝ),
      eLpNorm (fun x ↦ (V0 x) j - χ x) 2 volume ≤ ENNReal.ofReal δ_app :=
    exists_testFunction_eLpNorm_sub_le_of_compactSupport hKc hKB1 (hV0_coord_mem j)
      (hV0_supp j) hδ_app_pos
  choose χ hχ_approx using hex_χ
  have hlim_χ (j : Fin n) :
      Tendsto (fun t : ℝ ↦
          ∫ x, t⁻¹ * (⟪W1p.gradient u (x + t • ek), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ) *
            χ j x)
        (𝓝[≠] 0) (𝓝 (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x)) := by
    have h1 := integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul
      (hg_weak j).locallyIntegrableOn (χ j) ek
    have h2 := (hg_weak j).integral_lineDeriv_smul_eq_neg_integral_smul (χ j)
    have h3 : -∫ x, lineDeriv ℝ (χ j : EuclideanSpace ℝ (Fin n) → ℝ) x ek *
          ⟪W1p.gradient u x, b j⟫_ℝ =
        ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x := by
      rw [← setIntegral_smul_eq_integral_smul
        (w := (g j : EuclideanSpace ℝ (Fin n) → ℝ)) (χ j)] at h2
      simp only [smul_eq_mul] at h2
      rw [h2, neg_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rwa [h3] at h1
  let p_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
      (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  have hp_ext_mem : MemLp p_ext 2 volume :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (W1p.gradient u))
  have htrans_lim : Tendsto (fun t : ℝ ↦
      eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume) (𝓝[≠] 0) (𝓝 0) :=
    ((hp_ext_mem.tendsto_eLpNorm_comp_add_sub (by simp)).comp
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const ek)).mono_left nhdsWithin_le_nhds
  have hev_all : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      |t| < min δt (δK / 2) ∧
      (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal *
        ((L_M : ℝ) * Cφ * (Bbound + 1)) < ε / 3 ∧
      ∀ j : Fin n,
        |(∫ x, t⁻¹ * (⟪W1p.gradient u (x + t • ek), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ) *
            χ j x) -
          (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x)| <
          ε / (3 * (n : ℝ)) := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < min δt (δK / 2) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
        (lt_min hδt (half_pos hδK)))] with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal *
          ((L_M : ℝ) * Cφ * (Bbound + 1)) < ε / 3 := by
      have hcont_t : Tendsto (fun t : ℝ ↦
          (eLpNorm (fun x ↦ p_ext (x + t • ek) - p_ext x) 2 volume).toReal *
            ((L_M : ℝ) * Cφ * (Bbound + 1))) (𝓝[≠] 0) (𝓝 0) := by
        simpa using
          ((ENNReal.continuousAt_toReal (by simp)).tendsto.comp htrans_lim).mul_const _
      exact hcont_t.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
    have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j : Fin n,
        |(∫ x, t⁻¹ * (⟪W1p.gradient u (x + t • ek), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ) *
            χ j x) -
          (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), g j x * χ j x)| <
          ε / (3 * (n : ℝ)) := by
      rw [eventually_all]
      intro j
      have hd := (hlim_χ j).eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (3 * (n : ℝ))))
      filter_upwards [hd] with t ht
      simpa [Real.dist_eq] using ht
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  obtain ⟨t, ⟨ht_small, ht_trans, ht_χ⟩, ht_ne⟩ := (hev_all.and self_mem_nhdsWithin).exists
  have ht_δt : |t| < δt := lt_of_lt_of_le ht_small (min_le_left _ _)
  have ht_δ : |t| < δK / 2 := lt_of_lt_of_le ht_small (min_le_right _ _)
  have ht_r2 : |t| < r - ρ₂ := by dsimp only [ρ₂]; linarith
  have hdq_φ_zero := dq_test_integral_eq_zero hρ hρr hu k φ hδK hδKB1 ht_ne (by linarith) ht_δ
  let Δt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)
  let Vt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∫ s in (0 : ℝ)..1,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (truncAreaHessMatrix M (W1p.gradient u x +
          s • (W1p.gradient u (x + t • ek) - W1p.gradient u x)))
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
  have hΔt_mem : MemLp Δt 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_dq_gradient_of_lt hρρ₂.le hρ₂r u k ht_r2
  have hΔt_norm : (eLpNorm Δt 2
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))).toReal ≤ Bbound :=
    eLpNorm_toReal_le_of_setIntegral_sq_le hBbound0 hΔt_mem (hdq_bound t ht_ne ht_δt)
  have hV0_mem_B1 : MemLp V0 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    hV0_mem_vol.mono_measure Measure.restrict_le_self
  obtain ⟨hVt_mem_B1, hterm1_bound⟩ := term1_vt_approx_bound hρ hρρ₂ hρ₂r hBbound0 hCφ.1
    hL_M k φ hCφ.2 ht_r2 hΔt_mem hΔt_norm hV0_mem_B1 ht_trans
  have hterm2_bound := term2_coord_approx_bound k.pos (B₁ := B₁)
    (u_grad := (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    hBbound0 hε hV0_coord_mem hg_norm hΔt_mem hΔt_norm hχ_approx ht_χ hw_grad_ae
  have hsum0 : (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, Vt x - V0 x⟫_ℝ) +
      (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, V0 x⟫_ℝ) = 0 := by
    rw [← integral_add (integrable_inner_of_memLp hΔt_mem hVt_mem_B1)
      (integrable_inner_of_memLp hΔt_mem hV0_mem_B1)]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hdq_φ_zero
    rw [← inner_add_right, sub_add_cancel, real_inner_smul_left, real_inner_smul_left]
    congr 1
    exact (inner_truncAreaGrad_sub_eq_inner_integral M _ _ _).symm
  rw [henergy_eq]
  have heq_fin : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient w x, V0 x⟫_ℝ =
      -(∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, Vt x - V0 x⟫_ℝ) -
      ((∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, V0 x⟫_ℝ) -
        (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient w x, V0 x⟫_ℝ)) := by
    linarith
  rw [heq_fin]
  have htri := abs_sub
    (-(∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, Vt x - V0 x⟫_ℝ))
    ((∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, V0 x⟫_ℝ) -
      (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient w x, V0 x⟫_ℝ))
  rw [abs_neg] at htri
  have h1 : |∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, Vt x - V0 x⟫_ℝ| ≤ ε / 3 :=
    hterm1_bound
  have h2 : |(∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪Δt x, V0 x⟫_ℝ) -
      (∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ⟪W1p.gradient w x, V0 x⟫_ℝ)| ≤
      2 * ε / 3 :=
    hterm2_bound
  linarith

private theorem exists_weak_grad_coord_derivs {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ r Bbound δt : ℝ}
    (_hρ : 0 < ρ) (hρr : ρ < r) (hBbound0 : 0 ≤ Bbound)
    (hδt : 0 < δt) (hδt_le : δt ≤ (r - ρ) / 2)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) (k : Fin n)
    (hdq_bound : ∀ t : ℝ, t ≠ 0 → |t| < δt →
      ∫ x in ball x₀ ρ,
        ‖t⁻¹ • (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
          W1p.gradient u x)‖ ^ 2 ≤ Bbound ^ 2) :
    ∃ g : Fin n → Lp ℝ 2 (volume.restrict (ball x₀ ρ)),
      (∀ j : Fin n, ‖g j‖ ≤ Bbound) ∧
      (∀ j : Fin n,
        HasWeakLineDerivOn volume ⟨ball x₀ ρ, isOpen_ball⟩
          (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) (g j)
          (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  let ρ₂ : ℝ := (ρ + r) / 2
  have hρρ₂ : ρ < ρ₂ := by dsimp only [ρ₂]; linarith only [hρr]
  have hρ₂r : ρ₂ < r := by dsimp only [ρ₂]; linarith only [hρr]
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB1O : B₁ ≤ ⟨ball x₀ r, isOpen_ball⟩ := ball_subset_ball hρr.le
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ek : EuclideanSpace ℝ (Fin n) := b k
  have hex_g (j : Fin n) :
      ∃ g : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))),
        ‖g‖ ≤ Bbound ∧
        HasWeakLineDerivOn volume B₁ (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) g ek := by
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) B₁ volume := by
      have hmem : MemLp (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) 2
          (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
        ((Lp.memLp (W1p.gradient u)).mono_measure
          (Measure.restrict_mono hB1O le_rfl)).inner_const (b j)
      exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (hmem.locallyIntegrable (by norm_num))
    refine exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le hloc ek
      hBbound0 ?_
    intro K hKB1 _
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδt)]
      with t ht htsmall
    have ht' : t ≠ 0 := ht
    have hts : |t| < δt := by simpa [Real.dist_eq] using htsmall
    have hts_r : |t| < r - ρ₂ := by dsimp only [ρ₂]; linarith
    have hbj_norm : ‖b j‖ = 1 := b.orthonormal.1 j
    have hpt_le : ∀ x, ‖t⁻¹ * (⟪W1p.gradient u (x + t • ek), b j⟫_ℝ -
        ⟪W1p.gradient u x, b j⟫_ℝ)‖ ≤
        ‖t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)‖ := fun x ↦ by
      rw [← inner_sub_left, ← real_inner_smul_left, Real.norm_eq_abs]
      simpa [hbj_norm] using abs_real_inner_le_norm
        (t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)) (b j)
    have hΔ_mem_B1 : MemLp (fun x ↦ t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)) 2
        (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
      memLp_dq_gradient_of_lt hρρ₂.le hρ₂r u k hts_r
    have hmono : eLpNorm (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • ek), b j⟫_ℝ -
        ⟪W1p.gradient u x, b j⟫_ℝ)) 2 (volume.restrict K) ≤
        eLpNorm (fun x ↦ t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)) 2
          (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hKB1 le_rfl)).trans ?_
      exact eLpNorm_mono_ae
        ((hΔ_mem_B1.inner_const (b j)).aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [real_inner_smul_left, inner_sub_left]))
        (Eventually.of_forall hpt_le)
    refine hmono.trans ?_
    rw [← ENNReal.ofReal_toReal hΔ_mem_B1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal
      (eLpNorm_toReal_le_of_setIntegral_sq_le hBbound0 hΔ_mem_B1 (hdq_bound t ht' hts))
  choose g hg_norm hg_weak using hex_g
  exact ⟨g, hg_norm, hg_weak⟩

private theorem exists_partial_w1p_of_coord_derivs {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ r Bbound : ℝ} (hρr : ρ < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2) (k : Fin n)
    (g : Fin n → Lp ℝ 2 (volume.restrict (ball x₀ ρ)))
    (hg_norm : ∀ j : Fin n, ‖g j‖ ≤ Bbound)
    (hg_weak : ∀ j : Fin n,
      HasWeakLineDerivOn volume ⟨ball x₀ ρ, isOpen_ball⟩
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) (g j)
        (EuclideanSpace.basisFun (Fin n) ℝ k)) :
    ∃ w : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      ((W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict (ball x₀ ρ)]
        fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ) ∧
      ((W1p.gradient w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[volume.restrict (ball x₀ ρ)]
        fun x ↦ ∑ j : Fin n, (g j x) • EuclideanSpace.basisFun (Fin n) ℝ j) ∧
      HasWeakLineDerivOn volume ⟨ball x₀ ρ, isOpen_ball⟩ (W1p.value u) (W1p.value w)
        (EuclideanSpace.basisFun (Fin n) ℝ k) ∧
      ‖W1p.gradient w‖ ≤ (n : ℝ) * Bbound := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB1O : B₁ ≤ ⟨ball x₀ r, isOpen_ball⟩ := ball_subset_ball hρr.le
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ek : EuclideanSpace ℝ (Fin n) := b k
  let uB1 : W1p volume B₁ 2 := W1p.restrictL hB1O u
  have hval_mem : MemLp (fun x ↦ ⟪W1p.gradient u x, ek⟫_ℝ) 2
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hB1O le_rfl)).inner_const ek
  let w_val : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    hval_mem.toLp _
  let G_vec : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    ∑ j : Fin n, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) (g j)
  have hG_vec_ae :
      (G_vec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∑ j : Fin n, (g j x) • b j := by
    have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin n))
      (fun j ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
        (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) (g j))
    have hcomp (j : Fin n) :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).coeFn_compLpL (p := 2)
        (μ := volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) (g j)
    have hall : ∀ᵐ x ∂volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))),
        ∀ j : Fin n, ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
          (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) (g j)) x =
          (g j x) • b j :=
      ae_all_iff.2 fun j ↦ by filter_upwards [hcomp j] with x hx; simpa using hx
    filter_upwards [hsum, hall] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hw_fd : HasWeakFDerivOn volume B₁ (w_val : EuclideanSpace ℝ (Fin n) → ℝ)
      (fun x ↦ innerSL ℝ (G_vec x)) := by
    have hweak_raw : HasWeakFDerivOn volume B₁ (fun x ↦ ⟪W1p.gradient u x, ek⟫_ℝ)
        (fun x ↦ innerSL ℝ (∑ j : Fin n, (g j x) • b j)) := by
      refine b.toBasis.hasWeakFDerivOn_of_forall
        (locallyIntegrableOn_of_locallyIntegrable_restrict
          (hval_mem.locallyIntegrable (by norm_num)))
        fun j ↦ ?_
      have hcomm_j : HasWeakLineDerivOn volume B₁
          (fun x ↦ ⟪W1p.gradient uB1 x, ek⟫_ℝ) (g j) (b j) := by
        have hgj' : HasWeakLineDerivOn volume B₁
            (fun x ↦ ⟪W1p.gradient uB1 x, b j⟫_ℝ) (g j) ek :=
          (hg_weak j).congr_ae (by
            filter_upwards [W1p.gradient_restrictL_ae hB1O u] with x hx; rw [hx])
        exact W1p.hasWeakLineDerivOn_inner_gradient_comm hgj'
      have hcomm_u : HasWeakLineDerivOn volume B₁
          (fun x ↦ ⟪W1p.gradient u x, ek⟫_ℝ) (g j) (b j) :=
        hcomm_j.congr_ae (by
          filter_upwards [W1p.gradient_restrictL_ae hB1O u] with x hx; rw [hx])
      refine hcomm_u.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp only [OrthonormalBasis.coe_toBasis, innerSL_apply_apply, sum_inner, real_inner_smul_left]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [b.inner_eq_ite, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact (hweak_raw.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv
      (hG_vec_ae.symm.fun_comp (innerSL ℝ))
  let w : W1p volume B₁ 2 := W1p.mk w_val G_vec hw_fd
  have hw_val_ae : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ⟪W1p.gradient u x, ek⟫_ℝ := by
    rw [show w = W1p.mk w_val G_vec hw_fd from rfl, W1p.value_mk]; exact hval_mem.coeFn_toLp
  have hw_grad_ae :
      (W1p.gradient w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∑ j : Fin n, (g j x) • b j := by
    rw [show w = W1p.mk w_val G_vec hw_fd from rfl, W1p.gradient_mk]; exact hG_vec_ae
  have hw_line : HasWeakLineDerivOn volume B₁ (W1p.value u) (W1p.value w) ek :=
    (((W1p.hasWeakFDerivOn u).mono hB1O).hasWeakLineDerivOn ek).congr_ae_deriv (by
      filter_upwards [hw_val_ae] with x hx; rw [innerSL_apply_apply, hx])
  have hw_grad_norm : ‖W1p.gradient w‖ ≤ (n : ℝ) * Bbound := by
    rw [show w = W1p.mk w_val G_vec hw_fd from rfl, W1p.gradient_mk]
    calc ‖G_vec‖ ≤ ∑ j : Fin n,
            ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
              (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) (g j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, Bbound := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnorm_smul : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
            simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
              norm_smul, Real.norm_eq_abs, one_mul]
            rw [b.orthonormal.1 j, mul_one]
          have h1 := ContinuousLinearMap.le_opNorm
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
              (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))) (g j)
          have h2 : ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
              (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))‖ ≤ 1 :=
            (ContinuousLinearMap.norm_compLpL_le _).trans hnorm_smul
          calc ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
                  (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) (g j)‖
              ≤ ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)).compLpL 2
                  (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))‖ * ‖g j‖ := h1
            _ ≤ 1 * Bbound := mul_le_mul h2 (hg_norm j) (norm_nonneg _) zero_le_one
            _ = Bbound := one_mul _
      _ = (n : ℝ) * Bbound := by simp
  exact ⟨w, hw_val_ae, hw_grad_ae, hw_line, hw_grad_norm⟩

private theorem linearized_pde_of_testFunction_eq_zero {n : ℕ} (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ρ r : ℝ} (hρr : ρ < r)
    (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2)
    (w : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2)
    (htest : ∀ φ : 𝓓((⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ ρ, isOpen_ball⟩ 2 φ) = 0) :
    ∀ v : W1p0 volume ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
        (v : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB1O : B₁ ≤ ⟨ball x₀ r, isOpen_ball⟩ := ball_subset_ball hρr.le
  have hmeas_a : AEStronglyMeasurable (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x))
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      (truncAreaHessMatrix_entry_contDiff M i j).continuous).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
        (Measure.restrict_mono hB1O le_rfl))
  have hcoeff : MemLp (fun x ↦ PDE.energyIntegrand
      (truncAreaHessMatrix M (W1p.gradient u x)) 0 0) ⊤
      (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    PDE.memLp_energyIntegrand_of_bounds (Lam := 1) (beta := 0) (gamma := 0) zero_le_one
      hmeas_a aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x _ η ξ ↦ by
        simpa using truncAreaHessMatrix_abs_dot_mulVec_le M (W1p.gradient u x) η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hzero_int (f : EuclideanSpace ℝ (Fin n) → ℝ) :
      ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
        (0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))) x * f x = 0 := by
    have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))
    calc ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
            (0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))) x * f x
        = ∫ _ in (B₁ : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [h0] with x hx; rw [hx, Pi.zero_apply, zero_mul]
      _ = 0 := by simp
  have h_all : ∀ v : W1p0 volume B₁ 2,
      PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
        (v : W1p volume B₁ 2) =
      ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))),
        (0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin n))))) x *
          W1p.value (v : W1p volume B₁ 2) x := by
    refine (PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff 0 w).2 ?_
    intro φ
    rw [hzero_int (φ : EuclideanSpace ℝ (Fin n) → ℝ)]
    exact htest φ
  intro v
  rw [h_all v, hzero_int]

private theorem exists_dq_gradient_l2_bound_on_ball_of_lt {n : ℕ} (hn : 0 < n) :
    ∃ C_dq : ℝ, 0 < C_dq ∧ ∀ (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {ρ r : ℝ},
      0 < ρ → ρ < r →
      ∀ (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2), IsTruncAreaWeakSol M u →
      ∀ k : Fin n, ∀ t : ℝ, t ≠ 0 → |t| < (r - ρ) / 64 →
        ∫ x in ball x₀ ρ,
          ‖t⁻¹ • (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
            W1p.gradient u x)‖ ^ 2 ≤
          (C_dq / (truncEllipticityConst M * (r - ρ)) * ‖W1p.gradient u‖) ^ 2 := by
  classical
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_dq_gradient_l2_bound_on_ball (n := n)
  let C_dq : ℝ := 2 * √((4 * (n : ℝ) + 1) ^ n) * C0
  have hpow_pos : (0 : ℝ) < (4 * (n : ℝ) + 1) ^ n := by positivity
  refine ⟨C_dq, by positivity, ?_⟩
  intro M x₀ ρ r _hρ hρr u hu k t ht_ne ht_r
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ek : EuclideanSpace ℝ (Fin n) := b k
  have hek_norm : ‖ek‖ = 1 := b.orthonormal.1 k
  let s : ℝ := (r - ρ) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hts : |t| < s / 32 := by dsimp only [s]; linarith
  let h : ℝ := s / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_pos : 0 < h := by positivity
  let y : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun m ↦ x₀ + ∑ j : Fin n, ((m j : ℝ) * h) • b j
  have hy_coord (m : Fin n → ℤ) (j : Fin n) : (y m - x₀) j = (m j : ℝ) * h := by
    rw [← inner_basisFun_eq_apply, show y m - x₀ = ∑ i : Fin n, ((m i : ℝ) * h) • b i from
      add_sub_cancel_left x₀ _, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, inner_basisFun_eq_apply]; simp [b, EuclideanSpace.basisFun_apply]
    · intro i _ hij
      rw [real_inner_smul_left, inner_basisFun_eq_apply]
      simp [b, EuclideanSpace.basisFun_apply, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let N : ℤ := ⌈(ρ + s / 4) / h⌉
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-N) N
  let S : Finset (Fin n → ℤ) := box.filter fun m ↦ dist (y m) x₀ < ρ + s / 4
  have hcover : ∀ x ∈ ball x₀ ρ, ∃ m ∈ S, x ∈ ball (y m) (3 * s / 4) := by
    intro x hx
    let m : Fin n → ℤ := fun j ↦ ⌊((x - x₀) j) / h + 1 / 2⌋
    have hm_coord (j : Fin n) : |(x - y m) j| ≤ h / 2 := by
      have h1 : (m j : ℝ) ≤ ((x - x₀) j) / h + 1 / 2 := Int.floor_le _
      have h2 : ((x - x₀) j) / h + 1 / 2 < (m j : ℝ) + 1 := Int.lt_floor_add_one _
      have habs : |((x - x₀) j) / h - (m j : ℝ)| ≤ 1 / 2 :=
        abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      have hsub : (x - y m) j = (x - x₀) j - (m j : ℝ) * h := by
        rw [show x - y m = (x - x₀) - (y m - x₀) by abel, PiLp.sub_apply, hy_coord]
      rw [hsub, show (x - x₀) j - (m j : ℝ) * h = h * (((x - x₀) j) / h - (m j : ℝ)) by
        field_simp [hh_pos.ne'], abs_mul, abs_of_pos hh_pos]
      calc h * |((x - x₀) j) / h - (m j : ℝ)| ≤ h * (1 / 2) :=
            mul_le_mul_of_nonneg_left habs hh_pos.le
        _ = h / 2 := by ring
    have hdist_sq : dist x (y m) ^ 2 ≤ (s / 4) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin n, ((x - y m) j) ^ 2
          = ∑ j : Fin n, |(x - y m) j| ^ 2 := Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
        _ ≤ ∑ _j : Fin n, (h / 2) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hm_coord j) 2
        _ = (n : ℝ) * (h / 2) ^ 2 := by simp
        _ = s ^ 2 / (16 * (n : ℝ)) := by dsimp only [h]; field_simp [hn_pos.ne']; ring
        _ ≤ s ^ 2 / 16 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            exact div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by linarith)
        _ = (s / 4) ^ 2 := by ring
    have hdist_le : dist x (y m) ≤ s / 4 := by nlinarith [dist_nonneg (x := x) (y := y m)]
    have hym_dist : dist (y m) x₀ < ρ + s / 4 := by
      calc dist (y m) x₀ ≤ dist (y m) x + dist x x₀ := dist_triangle _ _ _
        _ = dist x (y m) + dist x x₀ := by rw [dist_comm]
        _ < s / 4 + ρ := add_lt_add_of_le_of_lt hdist_le hx
        _ = ρ + s / 4 := add_comm _ _
    have hm_box : m ∈ box := by
      rw [Fintype.mem_piFinset]
      intro j
      have hcoord_le : |(m j : ℝ)| * h ≤ dist (y m) x₀ := by
        rw [← abs_of_pos hh_pos, ← abs_mul, ← hy_coord m j, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y m - x₀) j
      have hmj_lt : |(m j : ℝ)| < (N : ℝ) :=
        lt_of_lt_of_le ((lt_div_iff₀ hh_pos).2 (lt_of_le_of_lt hcoord_le hym_dist)) (Int.le_ceil _)
      rw [Finset.mem_Icc]
      have hle_both := abs_le.1 hmj_lt.le
      exact ⟨by exact_mod_cast hle_both.1, by exact_mod_cast hle_both.2⟩
    refine ⟨m, Finset.mem_filter.2 ⟨hm_box, hym_dist⟩, ?_⟩
    change dist x (y m) < 3 * s / 4; linarith
  have hmult : ∀ x : EuclideanSpace ℝ (Fin n),
      (S.filter fun m ↦ x ∈ ball (y m) s).card ≤ (4 * n + 1) ^ n := by
    intro x
    let k₀ : Fin n → ℤ := fun j ↦ ⌊((x - x₀) j) / h⌋
    let T : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun j ↦ Finset.Icc (k₀ j - 2 * (n : ℤ)) (k₀ j + 2 * (n : ℤ))
    have hsub : (S.filter fun m ↦ x ∈ ball (y m) s) ⊆ T := by
      intro m hm
      have hball : dist x (y m) < s := (Finset.mem_filter.1 hm).2
      rw [Fintype.mem_piFinset]
      intro j
      have hcoord : |(x - x₀) j - (m j : ℝ) * h| < s := by
        have h1 : |(x - y m) j| ≤ ‖x - y m‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y m) j
        have hsub_eq : (x - y m) j = (x - x₀) j - (m j : ℝ) * h := by
          rw [show x - y m = (x - x₀) - (y m - x₀) by abel, PiLp.sub_apply, hy_coord]
        rw [← hsub_eq]
        exact h1.trans_lt (by simpa [dist_eq_norm] using hball)
      have hdiv : |((x - x₀) j) / h - (m j : ℝ)| < 2 * (n : ℝ) := by
        rw [show (x - x₀) j - (m j : ℝ) * h = h * (((x - x₀) j) / h - (m j : ℝ)) by
          field_simp [hh_pos.ne'], abs_mul, abs_of_pos hh_pos] at hcoord
        have hlt := (lt_div_iff₀' hh_pos).2 hcoord
        have hs_div : s / h = 2 * (n : ℝ) := by dsimp only [h]; field_simp [hn_pos.ne']
        rwa [hs_div] at hlt
      have hk1 : (k₀ j : ℝ) ≤ ((x - x₀) j) / h := Int.floor_le _
      have hk2 : ((x - x₀) j) / h < (k₀ j : ℝ) + 1 := Int.lt_floor_add_one _
      have habs := abs_lt.1 hdiv
      have hlo : k₀ j - 2 * (n : ℤ) < m j := by exact_mod_cast (by push_cast; linarith :
        (k₀ j - 2 * (n : ℤ) : ℝ) < (m j : ℝ))
      have hhi : m j < k₀ j + 2 * (n : ℤ) + 1 := by exact_mod_cast (by push_cast; linarith :
        (m j : ℝ) < (k₀ j + 2 * (n : ℤ) + 1 : ℝ))
      rw [Finset.mem_Icc]; omega
    have hcard_T : T.card = (4 * n + 1) ^ n := by
      dsimp only [T]; rw [Fintype.card_piFinset]
      calc ∏ j : Fin n, (Finset.Icc (k₀ j - 2 * (n : ℤ)) (k₀ j + 2 * (n : ℤ))).card
          = ∏ _j : Fin n, (4 * n + 1) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [Int.card_Icc]; omega
        _ = (4 * n + 1) ^ n := by simp
    exact (Finset.card_le_card hsub).trans_eq hcard_T
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r, isOpen_ball⟩
  let Δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)
  have hΔ_mem : MemLp Δ 2 (volume.restrict (ball x₀ (ρ + s))) :=
    memLp_dq_gradient_of_lt le_rfl (by dsimp only [s]; linarith) u k (by dsimp only [s]; linarith)
  have hint_V : IntegrableOn (fun x ↦ ‖Δ x‖ ^ 2) (ball x₀ (ρ + s)) volume :=
    hΔ_mem.norm.integrable_sq
  have hm_V : ∀ m ∈ S, ball (y m) (3 * s / 4) ⊆ ball x₀ (ρ + s) := by
    intro m hm z hz
    have hym : dist (y m) x₀ < ρ + s / 4 := (Finset.mem_filter.1 hm).2
    change dist z x₀ < ρ + s
    calc dist z x₀ ≤ dist z (y m) + dist (y m) x₀ := dist_triangle _ _ _
      _ < 3 * s / 4 + (ρ + s / 4) := add_lt_add hz hym
      _ = ρ + s := by ring
  have hm_O : ∀ m ∈ S, ball (y m) s ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
    intro m hm z hz
    have hym : dist (y m) x₀ < ρ + s / 4 := (Finset.mem_filter.1 hm).2
    change dist z x₀ < r
    calc dist z x₀ ≤ dist z (y m) + dist (y m) x₀ := dist_triangle _ _ _
      _ < s + (ρ + s / 4) := add_lt_add hz hym
      _ < r := by dsimp only [s]; linarith
  have h_lhs_sum : ∫ x in ball x₀ ρ, ‖Δ x‖ ^ 2 ≤
      ∑ m ∈ S, ∫ x in ball (y m) (3 * s / 4), ‖Δ x‖ ^ 2 := by
    have hint_ρ : Integrable ((ball x₀ ρ).indicator fun x ↦ ‖Δ x‖ ^ 2) volume :=
      (hint_V.mono_set (ball_subset_ball (by linarith))).integrable_indicator measurableSet_ball
    have hint_m (m : Fin n → ℤ) (hm : m ∈ S) :
        Integrable ((ball (y m) (3 * s / 4)).indicator fun x ↦ ‖Δ x‖ ^ 2) volume :=
      (hint_V.mono_set (hm_V m hm)).integrable_indicator measurableSet_ball
    have hpt : ∀ x, (ball x₀ ρ).indicator (fun z ↦ ‖Δ z‖ ^ 2) x ≤
        ∑ m ∈ S, (ball (y m) (3 * s / 4)).indicator (fun z ↦ ‖Δ z‖ ^ 2) x := by
      intro x
      by_cases hx : x ∈ ball x₀ ρ
      · obtain ⟨m, hmS, hxm⟩ := hcover x hx
        have h1 : ‖Δ x‖ ^ 2 = (ball (y m) (3 * s / 4)).indicator (fun z ↦ ‖Δ z‖ ^ 2) x :=
          (indicator_of_mem hxm (fun z ↦ ‖Δ z‖ ^ 2)).symm
        rw [indicator_of_mem hx, h1]
        exact Finset.single_le_sum
          (f := fun m' ↦ (ball (y m') (3 * s / 4)).indicator (fun z ↦ ‖Δ z‖ ^ 2) x)
          (fun m' _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hmS
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun m' _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    calc ∫ x in ball x₀ ρ, ‖Δ x‖ ^ 2
        = ∫ x, (ball x₀ ρ).indicator (fun z ↦ ‖Δ z‖ ^ 2) x :=
          (integral_indicator measurableSet_ball).symm
      _ ≤ ∫ x, ∑ m ∈ S, (ball (y m) (3 * s / 4)).indicator (fun z ↦ ‖Δ z‖ ^ 2) x :=
          integral_mono hint_ρ (integrable_finsetSum S hint_m) hpt
      _ = ∑ m ∈ S, ∫ x, (ball (y m) (3 * s / 4)).indicator (fun z ↦ ‖Δ z‖ ^ 2) x :=
          integral_finsetSum S hint_m
      _ = ∑ m ∈ S, ∫ x in ball (y m) (3 * s / 4), ‖Δ x‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ integral_indicator measurableSet_ball
  have h_each_m (m : Fin n → ℤ) (hm : m ∈ S) :
      ∫ x in ball (y m) (3 * s / 4), ‖Δ x‖ ^ 2 ≤
        (C0 / (truncEllipticityConst M * s)) ^ 2 *
          ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2 := by
    let B_m : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball (y m) s, isOpen_ball⟩
    have hBmO : B_m ≤ Omega := hm_O m hm
    let u_m : W1p volume B_m 2 := W1p.restrictL hBmO u
    have hgrad_m :
        (fun x ↦ ‖t⁻¹ • (W1p.gradient u_m (x + t • ek) - W1p.gradient u_m x)‖ ^ 2)
          =ᵐ[volume.restrict (ball (y m) (3 * s / 4))]
        (fun x ↦ ‖Δ x‖ ^ 2) := by
      have hae0 : ∀ᵐ z ∂volume, z ∈ ball (y m) s → W1p.gradient u_m z = W1p.gradient u z :=
        (ae_restrict_iff' measurableSet_ball).1 (W1p.gradient_restrictL_ae hBmO u)
      have hae_shift : ∀ᵐ x ∂volume, x + t • ek ∈ ball (y m) s →
          W1p.gradient u_m (x + t • ek) = W1p.gradient u (x + t • ek) :=
        (measurePreserving_add_right volume (t • ek)).quasiMeasurePreserving.ae hae0
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae0,
        ae_restrict_of_ae hae_shift] with x hx34 h0 hshift
      have hx_s : x ∈ ball (y m) s := ball_subset_ball (by linarith) hx34
      have hxs_s : x + t • ek ∈ ball (y m) s := by
        change dist (x + t • ek) (y m) < s
        calc dist (x + t • ek) (y m) ≤ dist (x + t • ek) x + dist x (y m) := dist_triangle _ _ _
          _ = |t| + dist x (y m) := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                hek_norm, mul_one]
          _ < s / 32 + 3 * s / 4 := add_lt_add hts hx34
          _ < s := by linarith
      dsimp only [Δ]; rw [h0 hx_s, hshift hxs_s]
    have hnorm_um : ‖W1p.gradient u_m‖ ^ 2 = ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2 := by
      have h1 := (Lp.memLp (W1p.gradient u_m)).norm_toLp_sq
      rw [Lp.toLp_coeFn] at h1
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hBmO u] with x hx; rw [hx]
    calc ∫ x in ball (y m) (3 * s / 4), ‖Δ x‖ ^ 2
        = ∫ x in ball (y m) (3 * s / 4),
            ‖t⁻¹ • (W1p.gradient u_m (x + t • ek) - W1p.gradient u_m x)‖ ^ 2 :=
          integral_congr_ae hgrad_m.symm
      _ ≤ (C0 / (truncEllipticityConst M * s) * ‖W1p.gradient u_m‖) ^ 2 :=
          hC0 M (y m) hs_pos u_m (hu.restrictL hBmO) k t ht_ne hts
      _ = (C0 / (truncEllipticityConst M * s)) ^ 2 * ‖W1p.gradient u_m‖ ^ 2 := by ring
      _ = (C0 / (truncEllipticityConst M * s)) ^ 2 *
            ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2 := by rw [hnorm_um]
  have h_rhs_sum :
      ∑ m ∈ S, ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2 ≤
        ((4 * (n : ℝ) + 1) ^ n) * ‖W1p.gradient u‖ ^ 2 := by
    have hint_u : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
        (Omega : Set (EuclideanSpace ℝ (Fin n))) volume :=
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
    have hint_O : Integrable ((ball x₀ r).indicator fun x ↦ ‖W1p.gradient u x‖ ^ 2) volume :=
      hint_u.integrable_indicator measurableSet_ball
    have hint_m (m : Fin n → ℤ) (hm : m ∈ S) :
        Integrable ((ball (y m) s).indicator fun x ↦ ‖W1p.gradient u x‖ ^ 2) volume :=
      (hint_u.mono_set (hm_O m hm)).integrable_indicator measurableSet_ball
    have hpt : ∀ x,
        ∑ m ∈ S, (ball (y m) s).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x ≤
          ((4 * (n : ℝ) + 1) ^ n) *
            (ball x₀ r).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x := by
      intro x
      by_cases hxO : x ∈ ball x₀ r
      · rw [indicator_of_mem hxO]
        have hsum_eq :
            ∑ m ∈ S, (ball (y m) s).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x =
              ((S.filter fun m ↦ x ∈ ball (y m) s).card : ℝ) * ‖W1p.gradient u x‖ ^ 2 := by
          simp_rw [indicator_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult x) (sq_nonneg _)
      · rw [indicator_of_notMem hxO, mul_zero]
        exact (Finset.sum_eq_zero fun m hm ↦
          indicator_of_notMem (fun hx ↦ hxO (hm_O m hm hx)) _).le
    have hnorm_u : ∫ x in ball x₀ r, ‖W1p.gradient u x‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
      have h1 := (Lp.memLp (W1p.gradient u)).norm_toLp_sq; rw [Lp.toLp_coeFn] at h1; exact h1.symm
    calc ∑ m ∈ S, ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2
        = ∑ m ∈ S, ∫ x, (ball (y m) s).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x :=
          Finset.sum_congr rfl fun m _ ↦ (integral_indicator measurableSet_ball).symm
      _ = ∫ x, ∑ m ∈ S, (ball (y m) s).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x :=
          (integral_finsetSum S hint_m).symm
      _ ≤ ∫ x, ((4 * (n : ℝ) + 1) ^ n) *
            (ball x₀ r).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x :=
          integral_mono (integrable_finsetSum S hint_m) (hint_O.const_mul _) hpt
      _ = ((4 * (n : ℝ) + 1) ^ n) *
            ∫ x, (ball x₀ r).indicator (fun z ↦ ‖W1p.gradient u z‖ ^ 2) x :=
          integral_const_mul _ _
      _ = ((4 * (n : ℝ) + 1) ^ n) * ‖W1p.gradient u‖ ^ 2 := by
          rw [integral_indicator measurableSet_ball, hnorm_u]
  calc ∫ x in ball x₀ ρ, ‖Δ x‖ ^ 2
      ≤ ∑ m ∈ S, ∫ x in ball (y m) (3 * s / 4), ‖Δ x‖ ^ 2 := h_lhs_sum
    _ ≤ ∑ m ∈ S, (C0 / (truncEllipticityConst M * s)) ^ 2 *
          ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2 := Finset.sum_le_sum h_each_m
    _ = (C0 / (truncEllipticityConst M * s)) ^ 2 *
          ∑ m ∈ S, ∫ x in ball (y m) s, ‖W1p.gradient u x‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ (C0 / (truncEllipticityConst M * s)) ^ 2 *
          (((4 * (n : ℝ) + 1) ^ n) * ‖W1p.gradient u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_rhs_sum (sq_nonneg _)
    _ = (C_dq / (truncEllipticityConst M * (r - ρ)) * ‖W1p.gradient u‖) ^ 2 := by
        have hlam_ne : truncEllipticityConst M ≠ 0 := (truncEllipticityConst_pos M).ne'
        have hrρ_ne : r - ρ ≠ 0 := (sub_pos.mpr hρr).ne'
        have hsq_rt : (√((4 * (n : ℝ) + 1) ^ n)) ^ 2 = (4 * (n : ℝ) + 1) ^ n :=
          Real.sq_sqrt hpow_pos.le
        dsimp only [C_dq, s]
        simp only [div_pow, mul_pow, hsq_rt]
        field_simp [hlam_ne, hrρ_ne]

private theorem exists_partial_w1p_and_linearized_pde_on_ball_aux {n : ℕ}
    {M : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ r C_dq : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) (hC_dq_pos : 0 < C_dq)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2} (hu : IsTruncAreaWeakSol M u)
    (k : Fin n)
    (hdq_bound : ∀ t : ℝ, t ≠ 0 → |t| < (r - ρ) / 64 →
      ∫ x in ball x₀ ρ,
        ‖t⁻¹ • (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
          W1p.gradient u x)‖ ^ 2 ≤
        (C_dq / (truncEllipticityConst M * (r - ρ)) * ‖W1p.gradient u‖) ^ 2) :
    ∃ w : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict (ball x₀ ρ)]
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ) ∧
      HasWeakLineDerivOn volume ⟨ball x₀ ρ, isOpen_ball⟩ (W1p.value u)
        (W1p.value w) (EuclideanSpace.basisFun (Fin n) ℝ k) ∧
      ‖W1p.gradient w‖ ≤
        ((n : ℝ) * C_dq) / (truncEllipticityConst M * (r - ρ)) * ‖W1p.gradient u‖ ∧
      ∀ v : W1p0 volume ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
          (v : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0 := by
  have hlam_pos : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  have hBbound0 : 0 ≤ C_dq / (truncEllipticityConst M * (r - ρ)) * ‖W1p.gradient u‖ :=
    mul_nonneg (div_nonneg hC_dq_pos.le (mul_nonneg hlam_pos.le (sub_pos.mpr hρr).le))
      (norm_nonneg _)
  have hδt : 0 < (r - ρ) / 64 := by linarith
  have hδt_le : (r - ρ) / 64 ≤ (r - ρ) / 2 := by linarith
  obtain ⟨g, hg_norm, hg_weak⟩ :=
    exists_weak_grad_coord_derivs hρ hρr hBbound0 hδt hδt_le u k hdq_bound
  obtain ⟨w, hw_val_ae, hw_grad_ae, hw_line, hw_grad_norm⟩ :=
    exists_partial_w1p_of_coord_derivs hρr u k g hg_norm hg_weak
  have hlin_pde := linearized_pde_of_testFunction_eq_zero M x₀ hρr u w
    (fun φ ↦ linearized_energyForm_testFunction_eq_zero hρ hρr hBbound0 hδt hδt_le hu k
      hdq_bound g hg_norm hg_weak w hw_grad_ae φ)
  exact ⟨w, hw_val_ae, hw_line, hw_grad_norm.trans_eq (by ring), hlin_pde⟩

/-- **Quantitative interior `H²` regularity and weak linearized PDE on concentric balls.**
For any weak solution `u` of `-div(truncAreaGrad M (∇ u)) = 0` on `B(x₀, r)` and any radius
`0 < ρ < r`, every partial derivative `w_k = ∂_k u` lies in `H¹(B(x₀, ρ))`, satisfies a
quantitative `H²` estimate controlled by `(lam_M * (r - ρ))⁻¹ ‖∇ u‖_{L²(B(x₀, r))}`, and solves
the uniformly elliptic linearized PDE `-div(truncAreaHessMatrix M (∇ u) ∇ w_k) = 0` on
`B(x₀, ρ)`. -/
theorem exists_partial_w1p_and_linearized_pde_on_ball {n : ℕ} :
    ∃ C_H2 : ℝ, 0 < C_H2 ∧ ∀ (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {ρ r : ℝ},
      0 < ρ → ρ < r →
      ∀ (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2), IsTruncAreaWeakSol M u →
      ∀ k : Fin n,
        ∃ w : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ)
              =ᵐ[volume.restrict (ball x₀ ρ)]
            (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin n) ℝ k⟫_ℝ) ∧
          HasWeakLineDerivOn volume ⟨ball x₀ ρ, isOpen_ball⟩ (W1p.value u)
            (W1p.value w) (EuclideanSpace.basisFun (Fin n) ℝ k) ∧
          ‖W1p.gradient w‖ ≤
            C_H2 / (truncEllipticityConst M * (r - ρ)) * ‖W1p.gradient u‖ ∧
          ∀ v : W1p0 volume ⟨ball x₀ ρ, isOpen_ball⟩ 2,
            PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0 w
              (v : W1p volume ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0 := by
  by_cases hn : 0 < n
  · obtain ⟨C_dq, hC_dq_pos, hC_dq⟩ := exists_dq_gradient_l2_bound_on_ball_of_lt hn
    refine ⟨max (n : ℝ) 1 * C_dq,
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC_dq_pos, ?_⟩
    intro M x₀ ρ r hρ hρr u hu k
    obtain ⟨w, hw_val, hw_line, hw_norm, hw_pde⟩ :=
      exists_partial_w1p_and_linearized_pde_on_ball_aux hρ hρr hC_dq_pos hu k
        (hC_dq M x₀ hρ hρr u hu k)
    refine ⟨w, hw_val, hw_line, hw_norm.trans ?_, hw_pde⟩
    have hmul : (n : ℝ) * C_dq ≤ max (n : ℝ) 1 * C_dq :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hC_dq_pos.le
    have hdenom : 0 ≤ truncEllipticityConst M * (r - ρ) :=
      mul_nonneg (truncEllipticityConst_pos M).le (sub_pos.mpr hρr).le
    gcongr
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ k ↦ Fin.elim0 k⟩

end PaperLib.Geometry.MeanCurvatureBernstein
