module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
public import PaperLib.Geometry.TranslatingSoliton.Defs
public import PaperLib.Geometry.TranslatingSoliton.Examples

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Structural Elliptic PDE and Mean-Convexity Dichotomy for Graphical Translating Solitons

This module establishes the second-order elliptic partial differential equations satisfied by
ambient normal projections, the mean curvature `H_u`, the reciprocal area element `v_u⁻¹`, and the
weighted mean curvature `v_u · H_u` of a graphical translating soliton of mean curvature flow in
`ℝ^{n+1}`, together with the Hopf strong maximum principle for nonnegative supersolutions, the
resulting mean-convexity dichotomy, and global mean-convexity from nonnegativity outside a compact
set under standard Lean axioms (`namespace TranslatingSoliton`).

## Main declarations
- `TranslatingSoliton.hopf_strong_maximum_principle_nonneg`: if `f ∈ C²(Ω)` is nonnegative on an
  open connected domain `Ω ⊆ ℝⁿ` and satisfies `PDE.nonDivergenceOp a b 0 f ≤ 0` for a continuous
  positive-definite matrix field `a` and continuous drift `b`, then either `f ≡ 0` on `Ω` or
  `0 < f` everywhere on `Ω`.
- `TranslatingSoliton.nonDivergenceOp_inner_graphUpwardNormal_of_translator`: unified Jacobi PDE
  `∑_{i,j} g^{ij}(∇u) ∂ᵢ∂ⱼ ⟪ν_u, V⟫ + ⟪T', ∇⟪ν_u, V⟫⟫ + |A_u|² ⟪ν_u, V⟫ = 0` for any constant
  vector `V ∈ ℝ^{n+1}` on a `C³` graphical translating soliton.
- `TranslatingSoliton.nonDivergenceOp_inv_graphAreaElement_of_translator`: specialization of the
  Jacobi PDE to `v_u⁻¹ = ⟪ν_u, e_{n+1}⟫`.
- `TranslatingSoliton.nonDivergenceOp_graphMeanCurvature_of_translator`: structural elliptic PDE
  `∑_{i,j} g^{ij}(∇u) ∂ᵢ∂ⱼ H_u + ⟪T', ∇H_u⟫ + |A_u|² H_u = 0` for the mean curvature `H_u`.
- `TranslatingSoliton.graphMeanCurvature_eq_zero_or_pos_of_nonneg`,
  `TranslatingSoliton.graphMeanCurvature_eq_zero_or_pos_of_entire_nonneg`: mean-convexity dichotomy
  (`H_u ≡ 0` or `H_u > 0` everywhere) on open connected domains and on all of `ℝⁿ`.
- `TranslatingSoliton.weightedMeanCurvatureDrift`,
  `TranslatingSoliton.nonDivergenceOp_areaElement_mul_meanCurvature_of_translator`: homogeneous
  zero-zeroth-order elliptic PDE satisfied by the weighted mean curvature `v_u · H_u`.
- `TranslatingSoliton.graphMeanCurvature_nonneg_of_nonneg_outside_compact`: an entire graphical
  translating soliton on `ℝⁿ` with `H_u ≥ 0` outside a compact set satisfies `H_u ≥ 0` everywhere.
- `TranslatingSoliton.nonDivergenceOp_graphMeanCurvature_zero`,
  `TranslatingSoliton.nonDivergenceOp_graphMeanCurvature_grimReaperFun`,
  `TranslatingSoliton.nonDivergenceOp_graphMeanCurvature_rotatedGrimReaperFun`: concrete witnesses
  on the flat hyperplane, the vertical grim reaper cylinder, and the non-vertical rotated grim
  reaper.

## References

* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace Matrix Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TranslatingSoliton

/-! ### Part 1: Hopf strong maximum principle for nonnegative supersolutions -/

section HopfStrongMaximumPrinciple

private lemma exists_local_elliptic_lower_bound {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_cont : ContinuousOn a Ω) (ha_pos : ∀ x ∈ Ω, (a x).PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ lam > 0, ∀ᶠ z in 𝓝 x, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  set B := Metric.closedBall x (r / 2)
  have hB_sub : B ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hB_nhds : B ∈ 𝓝 x := Metric.closedBall_mem_nhds x (half_pos hr_pos)
  have hB_comp : IsCompact B := isCompact_closedBall x (r / 2)
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hBS_comp : IsCompact (B ×ˢ S) := hB_comp.prod hS_comp
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  have hBS_ne : (B ×ˢ S).Nonempty :=
    ⟨(x, hS_ne.some), Metric.mem_closedBall_self (half_pos hr_pos).le, hS_ne.some_mem⟩
  set φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ PDE.matrixBilinearForm (a p.1) p.2 p.2
  have hφ_cont : ContinuousOn φ (B ×ˢ S) := by
    have hL : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          PDE.matrixBilinearForm (a p.1)) (B ×ˢ S) :=
      (PDE.continuous_matrixBilinearForm.comp_continuousOn (ha_cont.mono hB_sub)).comp
        continuousOn_fst fun _ hp ↦ hp.1
    exact (hL.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hBS_comp.exists_isMinOn hBS_ne hφ_cont
  have hlam_pos : 0 < φ p₀ := by
    change 0 < PDE.matrixBilinearForm (a p₀.1) p₀.2 p₀.2
    rw [PDE.matrixBilinearForm_self]
    have hpos_def : (a p₀.1).PosDef := ha_pos p₀.1 (hB_sub hp₀_mem.1)
    have hne : (p₀.2 : Fin n → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖p₀.2‖ = 1 := by simpa [S] using hp₀_mem.2
      have hzero : p₀.2 = 0 := by ext i; exact congrFun h0 i
      simp [hzero] at hnorm
    exact hpos_def.toQuadraticForm' p₀.2 hne
  refine ⟨φ p₀, hlam_pos, Filter.mem_of_superset hB_nhds fun z hz ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp [Matrix.toQuadraticForm'_apply]
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    set η : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
    have hη_mem : η ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm hξ
    have hle : φ p₀ ≤ φ (z, η) := hp₀_min ⟨hz, hη_mem⟩
    have hscale : φ (z, η) = ‖ξ‖⁻¹ ^ 2 * (a z).toQuadraticForm' ξ := by
      change PDE.matrixBilinearForm (a z) (‖ξ‖⁻¹ • ξ) (‖ξ‖⁻¹ • ξ) = _
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, PDE.matrixBilinearForm_self]
      ring
    rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖ξ‖)
    have hcancel : ‖ξ‖⁻¹ ^ 2 * (a z).toQuadraticForm' ξ * ‖ξ‖ ^ 2 =
        (a z).toQuadraticForm' ξ := by
      field_simp [hnorm_pos.ne']
    rwa [hcancel] at hmul

/-- **Hopf strong maximum principle for nonnegative supersolutions**: if `Ω ⊆ ℝⁿ` is open and
connected, `a` is a continuous positive-definite matrix field on `Ω`, `b` is a continuous drift
vector field on `Ω`, and `f ∈ C²(Ω)` satisfies `f ≥ 0` and `PDE.nonDivergenceOp a b 0 f ≤ 0` on
`Ω`, then either `f ≡ 0` on `Ω` or `0 < f` everywhere on `Ω`. -/
theorem hopf_strong_maximum_principle_nonneg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_cont : ContinuousOn a Ω) (ha_pos : ∀ x ∈ Ω, (a x).PosDef)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hb_cont : ContinuousOn b Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiffOn ℝ 2 f Ω)
    (hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hf_super : ∀ x ∈ Ω, PDE.nonDivergenceOp a b 0 f x ≤ 0) :
    (∀ x ∈ Ω, f x = 0) ∨ (∀ x ∈ Ω, 0 < f x) := by
  by_cases hzero : ∃ p ∈ Ω, f p = 0
  · left
    obtain ⟨p, hp, hfp⟩ := hzero
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · intro x _
      rw [Subsingleton.elim x p, hfp]
    · have : NeZero n := ⟨hn_pos.ne'⟩
      have hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ -f y) x :=
        fun x hx ↦ (hf_cd.contDiffAt (hΩ_open.mem_nhds hx)).neg
      have ha_ell : ∀ x ∈ Ω, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
          ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ :=
        fun x hx ↦ exists_local_elliptic_lower_bound hΩ_open ha_cont ha_pos hx
      have htr_bdd : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace := by
        intro x hx
        have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, M i i) := by
          fun_prop
        have htr_eq : (fun z ↦ (a z).trace) = fun z ↦ ∑ i : Fin n, a z i i :=
          funext fun _ ↦ rfl
        have htr_c : ContinuousAt (fun z ↦ (a z).trace) x := by
          rw [htr_eq]
          exact hc.continuousAt.comp (ha_cont.continuousAt (hΩ_open.mem_nhds hx))
        exact htr_c.norm.isBoundedUnder_le.mono_le
          (Filter.Eventually.of_forall fun z ↦ le_abs_self _)
      have hb_bdd : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖ :=
        fun x hx ↦ (hb_cont.continuousAt (hΩ_open.mem_nhds hx)).norm.isBoundedUnder_le
      have hL : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j *
          fderiv ℝ (fderiv ℝ (-f)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (-f) x (b x) := by
        intro x hx
        have hneg := PDE.nonDivergenceOp_neg a b 0 f x
        rw [PDE.nonDivergenceOp_apply] at hneg
        simp only [Pi.zero_apply, zero_mul, add_zero] at hneg
        have hle := hf_super x hx
        linarith
      have hmax : IsMaxOn (-f) Ω p := by
        intro x hx
        simp [hfp, hf_nonneg x hx]
      have heq := PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
        hΩ_open hp hΩ_conn.isPreconnected hcd ha_ell htr_bdd hb_bdd hL hmax
      intro x hx
      have hx' := heq hx
      simp only [const_apply, hfp, neg_zero, neg_eq_zero] at hx'
      exact hx'
  · right
    push Not at hzero
    exact fun x hx ↦ lt_of_le_of_ne (hf_nonneg x hx) (hzero x hx).symm

end HopfStrongMaximumPrinciple

/-! ### Part 2: Structural elliptic PDE and Jacobi equation on graphical translators -/

section JacobiPDE

private lemma fderiv_apply_eq_sum_mul_grad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v = ∑ j : Fin n, v j * (∇ f x) j := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, gradient_euclidean_apply]

private lemma nonDivergenceOp_congr_of_eventuallyEq {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hfg : f =ᶠ[𝓝 x] g) :
    PDE.nonDivergenceOp a b c f x = PDE.nonDivergenceOp a b c g x := by
  have hf1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := hfg.fderiv
  rw [PDE.nonDivergenceOp_apply, PDE.nonDivergenceOp_apply,
    hfg.self_of_nhds, hfg.fderiv_eq, hf1.fderiv_eq]

private lemma nonDivergenceOp_finset_sum {n : ℕ} {ι : Type*}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x) :
    PDE.nonDivergenceOp a b c (fun y ↦ ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, PDE.nonDivergenceOp a b c (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact PDE.nonDivergenceOp_zero a b c x
  | insert i s hi ih =>
    have hFi : ContDiffAt ℝ 2 (F i) x := hF i (Finset.mem_insert_self i s)
    have hFs : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) x :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hsum_cd : ContDiffAt ℝ 2 (fun y ↦ ∑ j ∈ s, F j y) x :=
      ContDiffAt.sum fun j hj ↦ hFs j hj
    have heq : (fun y ↦ ∑ j ∈ insert i s, F j y) = F i + fun y ↦ ∑ j ∈ s, F j y := by
      ext y; exact Finset.sum_insert hi
    rw [heq, PDE.nonDivergenceOp_add a b c hFi hsum_cd, ih hFs, Finset.sum_insert hi]

private lemma nonDivergenceOp_mul_zero {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (ha_symm : (a x).IsSymm) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    PDE.nonDivergenceOp a b 0 (fun y ↦ f y * g y) x =
      g x * PDE.nonDivergenceOp a b 0 f x + f x * PDE.nonDivergenceOp a b 0 g x +
        2 * ∑ i : Fin n, ∑ j : Fin n, a x i j * ((∇ f x) i * (∇ g x) j) := by
  have hhess (i j : Fin n) :
      graphHessianMatrix (fun y ↦ f y * g y) x i j =
        g x * graphHessianMatrix f x i j + f x * graphHessianMatrix g x i j +
          (∇ f x) i * (∇ g x) j + (∇ f x) j * (∇ g x) i := by
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ g y * (∇ f y) j + f y * (∇ g y) j := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
      have hdf := (hyf.differentiableAt (by norm_num)).hasFDerivAt
      have hdg := (hyg.differentiableAt (by norm_num)).hasFDerivAt
      rw [(hdf.fun_mul hdg).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← gradient_euclidean_apply]; ring
    have hdf_j : HasFDerivAt (fun y ↦ (∇ f y) j)
        ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
      rw [funext fun y ↦ gradient_euclidean_apply f y j]
      exact hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hdg_j : HasFDerivAt (fun y ↦ (∇ g y) j)
        ((fderiv ℝ (fderiv ℝ g) x).flip (EuclideanSpace.single j 1)) x := by
      rw [funext fun y ↦ gradient_euclidean_apply g y j]
      exact hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have h1 := ((hg.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hdf_j).fun_add
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hdg_j)
    have hlhs := (hf.mul hg).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hlhs.congr_of_eventuallyEq hev.symm).unique h1)
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
      ← gradient_euclidean_apply, ← graphHessianMatrix_apply] at heq
    rw [heq]; ring
  have hfirst : fderiv ℝ (fun y ↦ f y * g y) x (b x) =
      g x * fderiv ℝ f x (b x) + f x * fderiv ℝ g x (b x) := by
    have hmul := (hf.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hg.differentiableAt (by norm_num)).hasFDerivAt
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [PDE.nonDivergenceOp_apply, PDE.nonDivergenceOp_apply, PDE.nonDivergenceOp_apply]
  simp only [Pi.zero_apply, zero_mul, add_zero, ← graphHessianMatrix_apply, hfirst]
  simp_rw [hhess, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, a x i j * (g x * graphHessianMatrix f x i j)) =
      g x * ∑ i : Fin n, ∑ j : Fin n, a x i j * graphHessianMatrix f x i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, a x i j * (f x * graphHessianMatrix g x i j)) =
      f x * ∑ i : Fin n, ∑ j : Fin n, a x i j * graphHessianMatrix g x i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n, a x i j * ((∇ f x) j * (∇ g x) i)) =
      ∑ i : Fin n, ∑ j : Fin n, a x i j * ((∇ f x) i * (∇ g x) j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : a x j i = a x i j := congrFun (congrFun ha_symm.eq i) j
    rw [hji]
  rw [h1, h2, h3]; ring

private lemma nonDivergenceOp_grad_coord_of_translator {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {T : EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hT : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ) (k : Fin n) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T) 0
      (fun y ↦ (∇ u y) k) x =
      2 * (1 + ‖∇ u x‖ ^ 2)⁻¹ *
          (∑ i : Fin n, graphHessianMatrix u x k i *
            (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l i)) -
        2 * (1 + ‖∇ u x‖ ^ 2)⁻¹ ^ 2 *
          (∑ i : Fin n, (∇ u x) i * (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l i)) *
          (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l k) := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hev_pde : (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j) =ᶠ[𝓝 x]
      fun y ↦ -(∑ m : Fin n, (horizontalProj T) m * (∇ u y) m) + T (Fin.last n) := by
    filter_upwards [hu.eventually (by simp), hT] with y hy hyT
    have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
    have h1 := graphMeanCurvature_eq_sum hy2
    rw [hyT, inner_graphUpwardNormal_eq_div_graphAreaElement, div_eq_mul_inv, mul_comm] at h1
    have h2 := mul_left_cancel₀ (inv_ne_zero (graphAreaElement_ne_zero u y)) h1
    simp only [← graphHessianMatrix_apply] at h2
    rw [← h2, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have hg_diff (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x := by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x := by
      have heq : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
          fun y ↦ (if i = j then (1 : ℝ) else 0) -
            (∇ u y) i * (∇ u y) j / (1 + ∑ l : Fin n, ((∇ u y) l) ^ 2) :=
        funext fun y ↦ by rw [invGraphMetricMatrix_apply, EuclideanSpace.real_norm_sq_eq]
      rw [heq]
      refine contDiffAt_const.sub
        (((contDiffAt_grad_coord (k := 2) (by simpa using hu) i).mul
          (contDiffAt_grad_coord (k := 2) (by simpa using hu) j)).div
          (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦
            (contDiffAt_grad_coord (k := 2) (by simpa using hu) l).pow 2)) ?_)
      rw [← EuclideanSpace.real_norm_sq_eq]; positivity
    exact h1.differentiableAt (by norm_num)
  have hH_diff (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ graphHessianMatrix u y i j) x :=
    (contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hu) i j).differentiableAt
      one_ne_zero
  have hsum_fd : HasFDerivAt
      (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j)
      (∑ i : Fin n, ∑ j : Fin n,
        (invGraphMetricMatrix (∇ u x) i j • fderiv ℝ (fun y ↦ graphHessianMatrix u y i j) x +
         graphHessianMatrix u x i j • fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hg_diff i j).hasFDerivAt.fun_mul (hH_diff i j).hasFDerivAt
  have hrhs_fd : HasFDerivAt
      (fun y ↦ -(∑ m : Fin n, (horizontalProj T) m * (∇ u y) m) + T (Fin.last n))
      (-(∑ m : Fin n, (horizontalProj T) m • fderiv ℝ (fun y ↦ (∇ u y) m) x)) x := by
    have hgrad_d (m : Fin n) : DifferentiableAt ℝ (fun y ↦ (∇ u y) m) x :=
      (contDiffAt_grad_coord (k := 2) (by simpa using hu) m).differentiableAt (by norm_num)
    have h1 : HasFDerivAt (fun y ↦ ∑ m : Fin n, (horizontalProj T) m * (∇ u y) m)
        (∑ m : Fin n, (horizontalProj T) m • fderiv ℝ (fun y ↦ (∇ u y) m) x) x :=
      HasFDerivAt.fun_sum fun m _ ↦ (hgrad_d m).hasFDerivAt.const_mul ((horizontalProj T) m)
    exact h1.neg.add_const (T (Fin.last n))
  have hderiv_eq :
      fderiv ℝ (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j) x
          (EuclideanSpace.single k 1) =
        fderiv ℝ (fun y ↦ -(∑ m : Fin n, (horizontalProj T) m * (∇ u y) m) + T (Fin.last n)) x
          (EuclideanSpace.single k 1) := by
    rw [hev_pde.fderiv_eq]
  rw [hsum_fd.fderiv, hrhs_fd.fderiv] at hderiv_eq
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
    fderiv_invGraphMetricMatrix_entry hu2, fderiv_graphHessianMatrix_eq_hessian_grad hu,
    fderiv_grad_coord_eq_graphHessianMatrix hu2] at hderiv_eq
  simp_rw [Finset.sum_add_distrib] at hderiv_eq
  have hdrift : fderiv ℝ (fun y ↦ (∇ u y) k) x (horizontalProj T) =
      ∑ m : Fin n, (horizontalProj T) m * graphHessianMatrix u x k m := by
    rw [fderiv_apply_eq_sum_mul_grad]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [gradient_euclidean_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2 m k,
      graphHessianMatrix_symm_apply hu2 m k]
  let p := ∇ u x; let H := graphHessianMatrix u x; let v2 : ℝ := 1 + ‖p‖ ^ 2
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hsym (a b : Fin n) : H a b = H b a := graphHessianMatrix_symm_apply hu2 a b
  have hfirst : (∑ i : Fin n, ∑ j : Fin n,
      H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) + 2 * v2⁻¹ ^ 2 * p i * p j * q k)) =
      -2 * v2⁻¹ * (∑ i : Fin n, H k i * q i) +
        2 * v2⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) * q k := by
    have hexp (i j : Fin n) :
        H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) + 2 * v2⁻¹ ^ 2 * p i * p j * q k) =
          -(v2⁻¹ * H k i * (p j * H j i)) - (v2⁻¹ * H k j * (p i * H i j)) +
            2 * v2⁻¹ ^ 2 * q k * (p i * (p j * H j i)) := by rw [hsym i j]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ha : (∑ i : Fin n, ∑ j : Fin n, v2⁻¹ * H k i * (p j * H j i)) =
        v2⁻¹ * ∑ i : Fin n, H k i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]; change v2⁻¹ * H k i * q i = _; ring
    have hb : (∑ i : Fin n, ∑ j : Fin n, v2⁻¹ * H k j * (p i * H i j)) =
        v2⁻¹ * ∑ j : Fin n, H k j * q j := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]; change v2⁻¹ * H k j * q j = _; ring
    have hc : (∑ i : Fin n, ∑ j : Fin n, 2 * v2⁻¹ ^ 2 * q k * (p i * (p j * H j i))) =
        2 * v2⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) * q k := by
      have : (∑ i : Fin n, ∑ j : Fin n, 2 * v2⁻¹ ^ 2 * q k * (p i * (p j * H j i))) =
          2 * v2⁻¹ ^ 2 * q k * ∑ i : Fin n, p i * q i := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [this]; ring
    rw [ha, hb, hc]; ring
  rw [PDE.nonDivergenceOp_apply]
  simp only [Pi.zero_apply, zero_mul, add_zero, ← graphHessianMatrix_apply, hdrift]
  change (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (∇ u y) k) x i j) +
      (∑ i : Fin n, ∑ j : Fin n,
        H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) + 2 * v2⁻¹ ^ 2 * p i * p j * q k)) =
      -(∑ m : Fin n, (horizontalProj T) m * H k m) at hderiv_eq
  rw [hfirst] at hderiv_eq; linarith

private lemma nonDivergenceOp_inv_graphAreaElement_of_translator_at {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {T : EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hT : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T)
      (graphSecondFFNormSq u) (fun y ↦ (graphAreaElement u y)⁻¹) x = 0 := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := graphAreaElement u
  have hv_cd : ContDiffAt ℝ 2 v x := contDiffAt_graphAreaElement (k := 2) (by simpa using hu)
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (v y)⁻¹) x := hv_cd.inv (graphAreaElement_ne_zero u x)
  let p := ∇ u x; let H := graphHessianMatrix u x
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hD2 (i j : Fin n) :
      graphHessianMatrix (fun y ↦ (v y)⁻¹) x i j =
        3 * (v x)⁻¹ ^ 5 * q i * q j - (v x)⁻¹ ^ 3 * (∑ l : Fin n, H i l * H l j) -
          (v x)⁻¹ ^ 3 * (∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j) := by
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ (v z)⁻¹) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ -(v y)⁻¹ ^ 3 * ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j := by
      filter_upwards [hu.eventually (by simp)] with y hy
      exact fderiv_inv_graphAreaElement (hy.of_le (by norm_num)) j
    have hpow_fd : HasFDerivAt (fun y ↦ -(v y)⁻¹ ^ 3)
        ((-3 * (v x)⁻¹ ^ 2) • fderiv ℝ (fun y ↦ (v y)⁻¹) x) x := by
      have h1 := ((hasDerivAt_pow 3 (v x)⁻¹).comp_hasFDerivAt x
        (hinv_cd.differentiableAt (by norm_num)).hasFDerivAt).neg
      refine h1.congr_fderiv ?_; ext w; simp [smul_eq_mul]
    have hq_fd : HasFDerivAt (fun y ↦ ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j)
        (∑ l : Fin n,
          (H l j • fderiv ℝ (fun y ↦ (∇ u y) l) x +
           p l • fderiv ℝ (fun y ↦ graphHessianMatrix u y l j) x)) x :=
      HasFDerivAt.fun_sum fun l _ ↦ by
        have hg_d := (contDiffAt_grad_coord (k := 2) (by simpa using hu) l).differentiableAt
          (by norm_num)
        have hH_d := (contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hu) l j)
          |>.differentiableAt one_ne_zero
        simpa [add_comm] using hg_d.hasFDerivAt.fun_mul hH_d.hasFDerivAt
    have hlhs := hinv_cd.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hlhs.congr_of_eventuallyEq hev.symm).unique (hpow_fd.fun_mul hq_fd))
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
      FunLike.coe_sum, Finset.sum_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2,
      fderiv_graphHessianMatrix_eq_hessian_grad hu] at heq
    have hdi : fderiv ℝ (fun y ↦ (v y)⁻¹) x (EuclideanSpace.single i 1) = -(v x)⁻¹ ^ 3 * q i :=
      fderiv_inv_graphAreaElement hu2 i
    have hH_sym_grad (l : Fin n) :
        graphHessianMatrix (fun y ↦ (∇ u y) i) x l j =
          graphHessianMatrix (fun y ↦ (∇ u y) l) x i j := by
      rw [← fderiv_graphHessianMatrix_eq_hessian_grad hu l j i]
      have hsym1 : (fun y ↦ graphHessianMatrix u y l j) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) l) y (EuclideanSpace.single j 1) := by
        filter_upwards [hu.eventually (by simp)] with y hy
        have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
        rw [fderiv_grad_coord_eq_graphHessianMatrix hy2 j l]
        exact graphHessianMatrix_symm_apply hy2 l j
      rw [hsym1.fderiv_eq,
        ((contDiffAt_grad_coord (k := 2) (by simpa using hu) l).hasFDerivAt_fderiv_apply
          le_rfl (EuclideanSpace.single j 1)).fderiv,
        ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
    simp_rw [hH_sym_grad, Finset.sum_add_distrib] at heq
    rw [graphHessianMatrix_apply, heq, hdi]
    have hsum1 : (∑ l : Fin n, H l j * H i l) = ∑ l : Fin n, H i l * H l j :=
      Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hsum1]
    change -(v x)⁻¹ ^ 3 * ((∑ l, H i l * H l j) +
      ∑ l, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j) +
      q j * (-3 * (v x)⁻¹ ^ 2 * (-(v x)⁻¹ ^ 3 * q i)) = _
    ring
  have hsym (a b : Fin n) : H a b = H b a := graphHessianMatrix_symm_apply hu2 a b
  have hv2_eq : (v x) ^ 2 = 1 + ‖p‖ ^ 2 := sq_graphAreaElement u x
  have hv_ne : v x ≠ 0 := graphAreaElement_ne_zero u x
  let α : ℝ := ∑ i : Fin n, p i * q i; let β : ℝ := ∑ i : Fin n, q i ^ 2
  let γ : ℝ := ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2
  have hT1 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * (3 * (v x)⁻¹ ^ 5 * q i * q j)) =
      3 * (v x)⁻¹ ^ 5 * (β - (1 + ‖p‖ ^ 2)⁻¹ * α ^ 2) := by
    simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have ha : (∑ i : Fin n, 3 * (v x)⁻¹ ^ 5 * q i * q i) = 3 * (v x)⁻¹ ^ 5 * β := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / (1 + ‖p‖ ^ 2) * (3 * (v x)⁻¹ ^ 5 * q i * q j)) =
        3 * (v x)⁻¹ ^ 5 * (1 + ‖p‖ ^ 2)⁻¹ * α ^ 2 := by
      have hsq : α ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (p i * q i) * (p j * q j) := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq]; conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
    rw [ha, hb]; ring
  have hT2 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
      (v x)⁻¹ ^ 3 * (γ - (1 + ‖p‖ ^ 2)⁻¹ * β) := by
    simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have ha : (∑ i : Fin n, (v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l i) = (v x)⁻¹ ^ 3 * γ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hsym l i, sq]
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
        (v x)⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹ * β := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n,
          p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
          ∑ l : Fin n, (v x)⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹ *
            ((∑ i : Fin n, p i * H i l) * (∑ j : Fin n, p j * H l j)) := by
        have h1 : (∑ i : Fin n, ∑ j : Fin n,
            p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * (H i l * H l j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
        rw [h1]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        conv_rhs => rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
      rw [hswap, ← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h2 : (∑ j : Fin n, p j * H l j) = q l :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hsym l j]
      rw [h2]; change q l * q l = q l ^ 2; ring
    rw [ha, hb]; ring
  have hdrift_inv : fderiv ℝ (fun y ↦ (v y)⁻¹) x (horizontalProj T) =
      -(v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * fderiv ℝ (fun y ↦ (∇ u y) l) x (horizontalProj T) := by
    rw [fderiv_apply_eq_sum_mul_grad]
    have hgrad_inv (j : Fin n) : (∇ (fun y ↦ (v y)⁻¹) x) j = -(v x)⁻¹ ^ 3 * q j := by
      rw [gradient_euclidean_apply, fderiv_inv_graphAreaElement hu2 j]
    simp_rw [hgrad_inv]
    have h1 : (∑ j : Fin n, (horizontalProj T) j * (-(v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * H l j)) =
        -(v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * ∑ j : Fin n, (horizontalProj T) j * H j l := by
      have hexp : ∀ j : Fin n,
          (horizontalProj T) j * (-(v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * H l j) =
            ∑ l : Fin n, -(v x)⁻¹ ^ 3 * (p l * ((horizontalProj T) j * H j l)) := fun j ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hsym l j]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [fderiv_apply_eq_sum_mul_grad]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_euclidean_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2 j l]
  have hT3 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j *
        ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) -
      fderiv ℝ (fun y ↦ (v y)⁻¹) x (horizontalProj T) =
      (v x)⁻¹ ^ 3 * (2 * (1 + ‖p‖ ^ 2)⁻¹ * β - 2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2) := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix p i j *
          ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) -
        fderiv ℝ (fun y ↦ (v y)⁻¹) x (horizontalProj T) =
        (v x)⁻¹ ^ 3 * ∑ l : Fin n, p l *
          PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T) 0
            (fun y ↦ (∇ u y) l) x := by
      rw [hdrift_inv, neg_mul, sub_neg_eq_add]
      have hfirst_part : (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j *
            ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) =
          (v x)⁻¹ ^ 3 * ∑ l : Fin n, p l *
            (∑ i : Fin n, ∑ j : Fin n,
              invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j) := by
        simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfirst_part, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [PDE.nonDivergenceOp_apply]
      simp only [Pi.zero_apply, zero_mul, add_zero, ← graphHessianMatrix_apply]
      ring
    rw [hswap]; congr 1
    simp_rw [nonDivergenceOp_grad_coord_of_translator hu hT, mul_sub, Finset.sum_sub_distrib]
    have ha : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ * ∑ i : Fin n, H l i * q i)) =
        2 * (1 + ‖p‖ ^ 2)⁻¹ * β := by
      have : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ * ∑ i : Fin n, H l i * q i)) =
          2 * (1 + ‖p‖ ^ 2)⁻¹ * ∑ i : Fin n, (∑ l : Fin n, p l * H l i) * q i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [this]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by change q i * q i = q i ^ 2; ring
    have hb : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * q l)) =
        2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2 := by
      have : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * q l)) =
          2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * ∑ l : Fin n, p l * q l := by
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [this]; change 2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * α = _; ring
    rw [ha, hb]
  rw [PDE.nonDivergenceOp_apply, graphSecondFFNormSq_eq_expanded hu2]
  have hhess_sum : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ fun y ↦ (graphAreaElement u y)⁻¹) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j * (3 * (v x)⁻¹ ^ 5 * q i * q j)) -
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) -
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j *
            ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) := by
    have hrewrite : ∀ i j : Fin n,
        invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ fun y ↦ (graphAreaElement u y)⁻¹) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          invGraphMetricMatrix p i j * (3 * (v x)⁻¹ ^ 5 * q i * q j) -
            invGraphMetricMatrix p i j * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j) -
            invGraphMetricMatrix p i j *
              ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j) := by
      intro i j
      rw [← graphHessianMatrix_apply]
      change invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (v y)⁻¹) x i j = _
      rw [hD2 i j]; ring
    simp_rw [hrewrite, Finset.sum_sub_distrib]
  rw [hhess_sum]
  have hcomb :
      (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j * (3 * (v x)⁻¹ ^ 5 * q i * q j)) -
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) -
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j *
            ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) +
        fderiv ℝ (fun y ↦ (v y)⁻¹) x (horizontalProj T) =
      3 * (v x)⁻¹ ^ 5 * (β - (1 + ‖p‖ ^ 2)⁻¹ * α ^ 2) -
        (v x)⁻¹ ^ 3 * (γ - (1 + ‖p‖ ^ 2)⁻¹ * β) -
        (v x)⁻¹ ^ 3 * (2 * (1 + ‖p‖ ^ 2)⁻¹ * β - 2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2) := by
    linarith [hT1, hT2, hT3]
  change ((∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * (3 * (v x)⁻¹ ^ 5 * q i * q j)) -
    (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) -
    (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j *
        ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) +
    fderiv ℝ (fun y ↦ (v y)⁻¹) x (horizontalProj T)) +
    ((1 + ‖p‖ ^ 2)⁻¹ * (γ - 2 * (1 + ‖p‖ ^ 2)⁻¹ * β + (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2)) * (v x)⁻¹ = 0
  rw [hcomb, ← hv2_eq]; field_simp [hv_ne]; ring

private lemma nonDivergenceOp_inv_graphAreaElement_mul_grad_of_translator_at {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {T : EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hT : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ) (k : Fin n) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T)
      (graphSecondFFNormSq u) (fun y ↦ (graphAreaElement u y)⁻¹ * (∇ u y) k) x = 0 := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (graphAreaElement u y)⁻¹) x :=
    (contDiffAt_graphAreaElement (k := 2) (by simpa using hu)).inv (graphAreaElement_ne_zero u x)
  have hgk_cd : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) k
  have hmul := nonDivergenceOp_mul_zero (a := fun y ↦ invGraphMetricMatrix (∇ u y))
    (invGraphMetricMatrix_isSymm (∇ u x)) (b := fun _ ↦ horizontalProj T) hinv_cd hgk_cd
  have hinv_pde := nonDivergenceOp_inv_graphAreaElement_of_translator_at hu hT
  have hinv_zero : PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (fun _ ↦ horizontalProj T) 0 (fun y ↦ (graphAreaElement u y)⁻¹) x =
      -(graphSecondFFNormSq u x * (graphAreaElement u x)⁻¹) := by
    rw [PDE.nonDivergenceOp_apply] at hinv_pde ⊢
    simp only [Pi.zero_apply, zero_mul, add_zero]
    linarith
  have hgk_pde := nonDivergenceOp_grad_coord_of_translator hu hT k
  let p := ∇ u x; let H := graphHessianMatrix u x; let v := graphAreaElement u x
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hv_ne : v ≠ 0 := graphAreaElement_ne_zero u x
  have hv2_eq : v ^ 2 = 1 + ‖p‖ ^ 2 := sq_graphAreaElement u x
  have hgrad_inv (i : Fin n) :
      (∇ (fun y ↦ (graphAreaElement u y)⁻¹) x) i = -v⁻¹ ^ 3 * q i := by
    rw [gradient_euclidean_apply, fderiv_inv_graphAreaElement hu2 i]
  have hgrad_gk (j : Fin n) : (∇ (fun y ↦ (∇ u y) k) x) j = H j k := by
    rw [gradient_euclidean_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2 j k]
  have hcross : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j *
        ((∇ (fun y ↦ (graphAreaElement u y)⁻¹) x) i * (∇ (fun y ↦ (∇ u y) k) x) j)) =
      -v⁻¹ ^ 3 *
        ((∑ i : Fin n, H k i * q i) - (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, p i * q i) * q k) := by
    simp_rw [hgrad_inv, hgrad_gk, invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have ha : (∑ i : Fin n, -v⁻¹ ^ 3 * q i * H i k) = -v⁻¹ ^ 3 * ∑ i : Fin n, H k i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym : H i k = H k i := graphHessianMatrix_symm_apply hu2 i k
      rw [hsym]; ring
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / (1 + ‖p‖ ^ 2) * (-v⁻¹ ^ 3 * q i * H j k)) =
        -v⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, p i * q i) * q k := by
      have : (∑ i : Fin n, ∑ j : Fin n,
          p i * p j / (1 + ‖p‖ ^ 2) * (-v⁻¹ ^ 3 * q i * H j k)) =
          (-v⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹) *
            ((∑ i : Fin n, p i * q i) * (∑ j : Fin n, p j * H j k)) := by
        conv_rhs => rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
      rw [this]; ring
    rw [ha, hb]; ring
  have h0_eq : PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (fun _ ↦ horizontalProj T) (graphSecondFFNormSq u)
      (fun y ↦ (graphAreaElement u y)⁻¹ * (∇ u y) k) x =
      PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
        (fun _ ↦ horizontalProj T) 0 (fun y ↦ (graphAreaElement u y)⁻¹ * (∇ u y) k) x +
        graphSecondFFNormSq u x * ((graphAreaElement u x)⁻¹ * (∇ u x) k) := by
    rw [PDE.nonDivergenceOp_apply, PDE.nonDivergenceOp_apply]
    simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [h0_eq, hmul, hinv_zero, hgk_pde, hcross]
  change p k * -(graphSecondFFNormSq u x * v⁻¹) +
      v⁻¹ * (2 * (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, H k i * q i) -
        2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) * q k) +
      2 * (-v⁻¹ ^ 3 * ((∑ i : Fin n, H k i * q i) -
        (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, p i * q i) * q k)) +
      graphSecondFFNormSq u x * (v⁻¹ * p k) = 0
  rw [← hv2_eq]; field_simp [hv_ne]; ring

/-- **Unified Jacobi equation on graphical translating solitons**: for any `C³` function `u` on an
open set `Ω ⊆ ℝⁿ` solving `H_u = ⟪ν_u, T⟫_ℝ` on `Ω` and any constant ambient vector `V ∈ ℝ^{n+1}`,
the normal projection `f(y) = ⟪ν_u(y), V⟫_ℝ` solves
`∑_{i,j} g^{ij}(∇u) ∂ᵢ∂ⱼ f + ⟪T', ∇f⟫ + |A_u|² f = 0` at every `x ∈ Ω`. -/
theorem nonDivergenceOp_inner_graphUpwardNormal_of_translator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω)
    (hT : ∀ y ∈ Ω, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (V : EuclideanSpace ℝ (Fin (n + 1))) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T)
      (graphSecondFFNormSq u) (fun y ↦ ⟪graphUpwardNormal u y, V⟫_ℝ) x = 0 := by
  have hu3 : ContDiffAt ℝ 3 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hT_ev : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) hT
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (graphAreaElement u y)⁻¹) x :=
    (contDiffAt_graphAreaElement (k := 2) (by simpa using hu3)).inv (graphAreaElement_ne_zero u x)
  have hprod_cd (k : Fin n) :
      ContDiffAt ℝ 2 (fun y ↦ (graphAreaElement u y)⁻¹ * (∇ u y) k) x :=
    hinv_cd.mul (contDiffAt_grad_coord (k := 2) (by simpa using hu3) k)
  have hdecomp : (fun y ↦ ⟪graphUpwardNormal u y, V⟫_ℝ) =
      (V (Fin.last n) • fun y ↦ (graphAreaElement u y)⁻¹) -
        fun y ↦ ∑ k : Fin n,
          (V k.castSucc • fun z ↦ (graphAreaElement u z)⁻¹ * (∇ u z) k) y := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, graphUpwardNormal_castSucc,
      graphUpwardNormal_last, RCLike.inner_apply, conj_trivial]
    have hsum : (∑ k : Fin n, V k.castSucc * (-(graphAreaElement u y)⁻¹ * (∇ u y) k)) =
        -(∑ k : Fin n, V k.castSucc * ((graphAreaElement u y)⁻¹ * (∇ u y) k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  have h1_cd : ContDiffAt ℝ 2 (V (Fin.last n) • fun y ↦ (graphAreaElement u y)⁻¹) x :=
    contDiffAt_const.smul hinv_cd
  have h2_cd (k : Fin n) :
      ContDiffAt ℝ 2 (V k.castSucc • fun z ↦ (graphAreaElement u z)⁻¹ * (∇ u z) k) x :=
    contDiffAt_const.smul (hprod_cd k)
  rw [hdecomp, PDE.nonDivergenceOp_sub _ _ _ h1_cd (ContDiffAt.sum fun k _ ↦ h2_cd k),
    PDE.nonDivergenceOp_smul, nonDivergenceOp_inv_graphAreaElement_of_translator_at hu3 hT_ev,
    nonDivergenceOp_finset_sum _ _ _ Finset.univ _ (fun k _ ↦ h2_cd k)]
  simp only [mul_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [PDE.nonDivergenceOp_smul,
    nonDivergenceOp_inv_graphAreaElement_mul_grad_of_translator_at hu3 hT_ev k, mul_zero]

/-- **Jacobi equation for the vertical normal component `v_u⁻¹ = ⟪ν_u, e_{n+1}⟫`**: on any `C³`
graphical translating soliton on open `Ω ⊆ ℝⁿ`,
`∑_{i,j} g^{ij}(∇u) ∂ᵢ∂ⱼ (v_u⁻¹) + ⟪T', ∇(v_u⁻¹)⟫ + |A_u|² v_u⁻¹ = 0` at every `x ∈ Ω`. -/
theorem nonDivergenceOp_inv_graphAreaElement_of_translator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω)
    (hT : ∀ y ∈ Ω, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T)
      (graphSecondFFNormSq u) (fun y ↦ (graphAreaElement u y)⁻¹) x = 0 := by
  have heq : (fun y ↦ (graphAreaElement u y)⁻¹) =
      fun y ↦ ⟪graphUpwardNormal u y, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ := by
    ext y
    rw [EuclideanSpace.inner_single_right, conj_trivial, graphUpwardNormal_last, one_mul]
  rw [heq]
  exact nonDivergenceOp_inner_graphUpwardNormal_of_translator hΩ hu hT hx
    (EuclideanSpace.single (Fin.last n) (1 : ℝ))

/-- **Structural elliptic PDE for graphical mean curvature**: on any `C³` graphical translating
soliton on open `Ω ⊆ ℝⁿ` solving `H_u = ⟪ν_u, T⟫_ℝ`, the mean curvature `H_u` satisfies
`∑_{i,j} g^{ij}(∇u) ∂ᵢ∂ⱼ H_u + ⟪T', ∇H_u⟫ + |A_u|² H_u = 0` at every `x ∈ Ω`. -/
theorem nonDivergenceOp_graphMeanCurvature_of_translator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω)
    (hT : ∀ y ∈ Ω, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) (fun _ ↦ horizontalProj T)
      (graphSecondFFNormSq u) (graphMeanCurvature u) x = 0 := by
  have hev : graphMeanCurvature u =ᶠ[𝓝 x] fun y ↦ ⟪graphUpwardNormal u y, T⟫_ℝ :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) hT
  rw [nonDivergenceOp_congr_of_eventuallyEq _ _ _ hev]
  exact nonDivergenceOp_inner_graphUpwardNormal_of_translator hΩ hu hT hx T

end JacobiPDE

/-! ### Part 3: Mean-convexity dichotomy and homogeneous PDE for `v_u · H_u` -/

section MeanConvexityAndWeightedPDE

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) s)
  | insert i t hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_invGraphMetricMatrix_grad {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (fun y ↦ invGraphMetricMatrix (∇ u y)) Ω := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have heq : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
      fun y ↦ (if i = j then (1 : ℝ) else 0) -
        (∇ u y) i * (∇ u y) j / (1 + ∑ l : Fin n, ((∇ u y) l) ^ 2) :=
    funext fun y ↦ by rw [invGraphMetricMatrix_apply, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  have hgrad (l : Fin n) : ContinuousOn (fun y ↦ (∇ u y) l) Ω := by
    intro x hx
    exact (contDiffAt_grad_coord (k := 1) (by simpa using hu.contDiffAt (hΩ.mem_nhds hx))
      l).continuousAt.continuousWithinAt
  exact continuousOn_const.sub (((hgrad i).mul (hgrad j)).div
    (continuousOn_const.add (continuousOn_sum_finset Finset.univ fun l _ ↦ (hgrad l).pow 2))
    fun y _ ↦ by rw [← EuclideanSpace.real_norm_sq_eq]; positivity)

private lemma contDiffOn_graphMeanCurvature_of_translator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω)
    (hT : ∀ y ∈ Ω, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ) :
    ContDiffOn ℝ 2 (graphMeanCurvature u) Ω := by
  have hν : ContDiffOn ℝ 2 (graphUpwardNormal u) Ω :=
    contDiffOn_graphUpwardNormal (k := 2) hΩ (by simpa using hu)
  have hinner : ContDiffOn ℝ 2 (fun y ↦ ⟪graphUpwardNormal u y, T⟫_ℝ) Ω :=
    hν.inner ℝ contDiffOn_const
  exact hinner.congr hT

/-- **Mean-convexity dichotomy on open connected domains**: if `u` is a graphical translating
soliton on an open connected domain `Ω ⊆ ℝⁿ` with `H_u ≥ 0` on `Ω`, then either `H_u ≡ 0` on `Ω`
or `H_u > 0` everywhere on `Ω`. -/
theorem graphMeanCurvature_eq_zero_or_pos_of_nonneg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_conn : IsConnected Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω T u)
    (hH : ∀ x ∈ Ω, 0 ≤ graphMeanCurvature u x) :
    (∀ x ∈ Ω, graphMeanCurvature u x = 0) ∨ (∀ x ∈ Ω, 0 < graphMeanCurvature u x) := by
  rcases isGraphicalTranslatorOn_iff.mp hu with ⟨_, hΩ_open, _, hu_cd, hT⟩
  have hu3 : ContDiffOn ℝ 3 u Ω := hu_cd.of_le (by simp)
  have hu2 : ContDiffOn ℝ 2 u Ω := hu_cd.of_le (by simp)
  refine hopf_strong_maximum_principle_nonneg hΩ_open hΩ_conn
    (continuousOn_invGraphMetricMatrix_grad hΩ_open hu2)
    (fun x _ ↦ invGraphMetricMatrix_posDef (∇ u x))
    (b := fun _ ↦ horizontalProj T) continuousOn_const
    (contDiffOn_graphMeanCurvature_of_translator hΩ_open hu3 hT)
    hH fun x hx ↦ ?_
  have hpde := nonDivergenceOp_graphMeanCurvature_of_translator hΩ_open hu3 hT hx
  have hA_nonneg : 0 ≤ graphSecondFFNormSq u x :=
    graphSecondFFNormSq_nonneg (hu2.contDiffAt (hΩ_open.mem_nhds hx))
  have hmul_nonneg : 0 ≤ graphSecondFFNormSq u x * graphMeanCurvature u x :=
    mul_nonneg hA_nonneg (hH x hx)
  rw [PDE.nonDivergenceOp_apply] at hpde ⊢
  simp only [Pi.zero_apply, zero_mul, add_zero]
  linarith

/-- **Mean-convexity dichotomy for entire graphical translators**: if `u` is an entire graphical
translating soliton on `ℝⁿ` with `H_u ≥ 0` everywhere, then either `H_u ≡ 0` on `ℝⁿ` or `H_u > 0`
everywhere on `ℝⁿ`. -/
theorem graphMeanCurvature_eq_zero_or_pos_of_entire_nonneg {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ graphMeanCurvature u x) :
    (∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) ∨
      (∀ x : EuclideanSpace ℝ (Fin n), 0 < graphMeanCurvature u x) := by
  have h := graphMeanCurvature_eq_zero_or_pos_of_nonneg isConnected_univ
    (isEntireGraphicalTranslator_iff_on_univ.mp hu) fun x _ ↦ hH x
  simpa using h

/-- Drift vector field `T' - 2 g⁻¹(∇ u x) ∇(log v_u)(x)` appearing in the homogeneous zero-order
elliptic PDE satisfied by the weighted mean curvature `v_u · H_u` of a graphical translator. -/
noncomputable def weightedMeanCurvatureDrift {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  horizontalProj T -
    (2 : ℝ) • WithLp.toLp 2
      (invGraphMetricMatrix (∇ u x) *ᵥ (∇ (fun y ↦ Real.log (graphAreaElement u y)) x).ofLp)

/-- Function-level unfolding identity for `TranslatingSoliton.weightedMeanCurvatureDrift`. -/
theorem weightedMeanCurvatureDrift_def {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedMeanCurvatureDrift T u = fun x ↦
      horizontalProj T -
        (2 : ℝ) • WithLp.toLp 2
          (invGraphMetricMatrix (∇ u x) *ᵥ
            (∇ (fun y ↦ Real.log (graphAreaElement u y)) x).ofLp) := by rfl

/-- Pointwise evaluation formula for `TranslatingSoliton.weightedMeanCurvatureDrift`. -/
@[simp, grind =]
theorem weightedMeanCurvatureDrift_apply {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedMeanCurvatureDrift T u x =
      horizontalProj T -
        (2 : ℝ) • WithLp.toLp 2
          (invGraphMetricMatrix (∇ u x) *ᵥ
            (∇ (fun y ↦ Real.log (graphAreaElement u y)) x).ofLp) := by rfl

/-- **Homogeneous elliptic PDE for the weighted mean curvature `ψ = v_u · H_u`**: on any `C³`
graphical translating soliton on open `Ω ⊆ ℝⁿ`, the product `ψ(y) = v_u(y) · H_u(y)` solves the
homogeneous zero-zeroth-order elliptic equation
`∑_{i,j} g^{ij}(∇u) ∂ᵢ∂ⱼ ψ + ⟪T' - 2 g⁻¹(∇u) ∇(log v_u), ∇ψ⟫ = 0` at every `x ∈ Ω`. -/
theorem nonDivergenceOp_areaElement_mul_meanCurvature_of_translator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω)
    (hT : ∀ y ∈ Ω, graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (weightedMeanCurvatureDrift T u) 0
      (fun y ↦ graphAreaElement u y * graphMeanCurvature u y) x = 0 := by
  have hu3 : ContDiffAt ℝ 3 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := graphAreaElement u
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (v y)⁻¹
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v y * graphMeanCurvature u y
  have hv_cd : ContDiffAt ℝ 2 v x := contDiffAt_graphAreaElement (k := 2) (by simpa using hu3)
  have hw_cd : ContDiffAt ℝ 2 w x := hv_cd.inv (graphAreaElement_ne_zero u x)
  have hH_cd : ContDiffAt ℝ 2 (graphMeanCurvature u) x :=
    (contDiffOn_graphMeanCurvature_of_translator hΩ hu hT).contDiffAt (hΩ.mem_nhds hx)
  have hψ_cd : ContDiffAt ℝ 2 ψ x := hv_cd.mul hH_cd
  have hprod_eq : (fun y ↦ w y * ψ y) = graphMeanCurvature u := by
    ext y; dsimp only [w, ψ, v]; exact inv_mul_cancel_left₀ (graphAreaElement_ne_zero u y) _
  have hmul := nonDivergenceOp_mul_zero (a := fun y ↦ invGraphMetricMatrix (∇ u y))
    (invGraphMetricMatrix_isSymm (∇ u x)) (b := fun _ ↦ horizontalProj T) hw_cd hψ_cd
  rw [hprod_eq] at hmul
  have hH_pde := nonDivergenceOp_graphMeanCurvature_of_translator hΩ hu hT hx
  have hw_pde := nonDivergenceOp_inv_graphAreaElement_of_translator hΩ hu hT hx
  have hH_zero : PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (fun _ ↦ horizontalProj T) 0 (graphMeanCurvature u) x =
      -(graphSecondFFNormSq u x * (w x * ψ x)) := by
    have hEq : w x * ψ x = graphMeanCurvature u x := congrFun hprod_eq x
    rw [PDE.nonDivergenceOp_apply] at hH_pde ⊢
    simp only [Pi.zero_apply, zero_mul, add_zero]
    rw [hEq]; linarith
  have hw_zero : PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (fun _ ↦ horizontalProj T) 0 w x = -(graphSecondFFNormSq u x * w x) := by
    rw [PDE.nonDivergenceOp_apply] at hw_pde ⊢
    simp only [Pi.zero_apply, zero_mul, add_zero]
    linarith
  have hcancel : w x * PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (fun _ ↦ horizontalProj T) 0 ψ x +
      2 * ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * ((∇ w x) i * (∇ ψ x) j) =
      0 := by
    rw [hH_zero, hw_zero] at hmul; linarith
  have hgrad_w (i : Fin n) :
      (∇ w x) i = -w x * (∇ (fun y ↦ Real.log (v y)) x) i := by
    have hv_d : DifferentiableAt ℝ v x := hv_cd.differentiableAt (by norm_num)
    have hv_ne : v x ≠ 0 := graphAreaElement_ne_zero u x
    have hw_fd : HasFDerivAt w ((-(v x ^ 2)⁻¹) • fderiv ℝ v x) x :=
      (hasDerivAt_inv hv_ne).comp_hasFDerivAt x hv_d.hasFDerivAt
    have hlog_fd : HasFDerivAt (fun y ↦ Real.log (v y)) ((v x)⁻¹ • fderiv ℝ v x) x :=
      (Real.hasDerivAt_log hv_ne).comp_hasFDerivAt x hv_d.hasFDerivAt
    rw [gradient_euclidean_apply, gradient_euclidean_apply, hw_fd.fderiv, hlog_fd.fderiv]
    simp only [smul_apply, smul_eq_mul, w]
    field_simp [hv_ne]
  have hcross : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * ((∇ w x) i * (∇ ψ x) j)) =
      -w x * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * ((∇ (fun y ↦ Real.log (v y)) x) i * (∇ ψ x) j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgrad_w i]; ring
  rw [hcross] at hcancel
  have hw_ne : w x ≠ 0 := inv_ne_zero (graphAreaElement_ne_zero u x)
  have hdiv : PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
      (fun _ ↦ horizontalProj T) 0 ψ x -
      2 * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * ((∇ (fun y ↦ Real.log (v y)) x) i * (∇ ψ x) j) = 0 := by
    have hfact : w x * (PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y))
        (fun _ ↦ horizontalProj T) 0 ψ x -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u x) i j *
            ((∇ (fun y ↦ Real.log (v y)) x) i * (∇ ψ x) j)) = 0 := by linarith
    exact (mul_eq_zero.mp hfact).resolve_left hw_ne
  have hdrift_eq : fderiv ℝ ψ x (weightedMeanCurvatureDrift T u x) =
      fderiv ℝ ψ x (horizontalProj T) -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u x) i j * ((∇ (fun y ↦ Real.log (v y)) x) i * (∇ ψ x) j) := by
    rw [weightedMeanCurvatureDrift_apply, map_sub, map_smul, smul_eq_mul]
    congr 1; congr 1
    rw [fderiv_apply_eq_sum_mul_grad]
    have hmulVec (j : Fin n) :
        (WithLp.toLp 2 (invGraphMetricMatrix (∇ u x) *ᵥ
          (∇ (fun y ↦ Real.log (graphAreaElement u y)) x).ofLp)) j =
          ∑ i : Fin n, invGraphMetricMatrix (∇ u x) j i *
            (∇ (fun y ↦ Real.log (graphAreaElement u y)) x) i := by
      simp [Matrix.mulVec, dotProduct]
    have hsum1 :
        (∑ j : Fin n, (WithLp.toLp 2 (invGraphMetricMatrix (∇ u x) *ᵥ
            (∇ (fun y ↦ Real.log (graphAreaElement u y)) x).ofLp)) j * (∇ ψ x) j) =
          ∑ j : Fin n, ∑ i : Fin n,
            invGraphMetricMatrix (∇ u x) j i *
              (∇ (fun y ↦ Real.log (graphAreaElement u y)) x) i * (∇ ψ x) j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmulVec j, Finset.sum_mul]
    rw [hsum1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : invGraphMetricMatrix (∇ u x) j i = invGraphMetricMatrix (∇ u x) i j :=
      congrFun (congrFun (invGraphMetricMatrix_isSymm (∇ u x)).eq i) j
    rw [hsym]; ring
  rw [PDE.nonDivergenceOp_apply] at hdiv ⊢
  simp only [Pi.zero_apply, zero_mul, add_zero] at hdiv ⊢
  rw [hdrift_eq]; linarith

private lemma continuousOn_weightedMeanCurvatureDrift {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (T : EuclideanSpace ℝ (Fin (n + 1)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 3 u Ω) :
    ContinuousOn (weightedMeanCurvatureDrift T u) Ω := by
  have hA : ContinuousOn (fun y ↦ invGraphMetricMatrix (∇ u y)) Ω :=
    continuousOn_invGraphMetricMatrix_grad hΩ (hu.of_le (by norm_num))
  have hlog_cd : ContDiffOn ℝ 2 (fun y ↦ Real.log (graphAreaElement u y)) Ω := by
    intro x hx
    have hv_cd : ContDiffAt ℝ 2 (graphAreaElement u) x :=
      contDiffAt_graphAreaElement (k := 2) (by simpa using hu.contDiffAt (hΩ.mem_nhds hx))
    exact (((Real.contDiffAt_log (n := 2)).mpr (graphAreaElement_ne_zero u x)).comp x
      hv_cd).contDiffWithinAt
  have hgrad_log (i : Fin n) :
      ContinuousOn (fun y ↦ (∇ (fun z ↦ Real.log (graphAreaElement u z)) y) i) Ω := by
    intro x hx
    exact (contDiffAt_grad_coord (k := 1) (by simpa using hlog_cd.contDiffAt (hΩ.mem_nhds hx))
      i).continuousAt.continuousWithinAt
  have hvec : ContinuousOn (fun y ↦ WithLp.toLp 2
      (invGraphMetricMatrix (∇ u y) *ᵥ
        (∇ (fun z ↦ Real.log (graphAreaElement u z)) y).ofLp)) Ω := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    have heq : (fun y ↦ (invGraphMetricMatrix (∇ u y) *ᵥ
        (∇ (fun z ↦ Real.log (graphAreaElement u z)) y).ofLp) i) =
        fun y ↦ ∑ j : Fin n, invGraphMetricMatrix (∇ u y) i j *
          (∇ (fun z ↦ Real.log (graphAreaElement u z)) y) j :=
      funext fun y ↦ by simp [Matrix.mulVec, dotProduct]
    rw [heq]
    refine continuousOn_sum_finset Finset.univ fun j _ ↦ ?_
    have hAij : ContinuousOn (fun y ↦ invGraphMetricMatrix (∇ u y) i j) Ω :=
      continuousOn_pi.mp (continuousOn_pi.mp hA i) j
    exact hAij.mul (hgrad_log j)
  rw [weightedMeanCurvatureDrift_def]
  exact continuousOn_const.sub (hvec.const_smul (2 : ℝ))

/-- **Global mean-convexity from nonnegativity outside a compact set**: if `u` is an entire
graphical translating soliton on `ℝⁿ` whose mean curvature satisfies `H_u(x) ≥ 0` outside a compact
set `K ⊆ ℝⁿ`, then `H_u(x) ≥ 0` for every `x ∈ ℝⁿ`. -/
theorem graphMeanCurvature_nonneg_of_nonneg_outside_compact {n : ℕ}
    {T : EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireGraphicalTranslator T u)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hH : ∀ x, x ∉ K → 0 ≤ graphMeanCurvature u x) :
    ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ graphMeanCurvature u x := by
  rcases isEntireGraphicalTranslator_iff.mp hu with ⟨_, hu_cd, hT_all⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · intro x
    have hsum := graphMeanCurvature_eq_sum (x := x) (hu_cd.contDiffAt.of_le (by simp))
    simp [hsum]
  · have : NeZero n := ⟨hn_pos.ne'⟩
    have hu_cd3 : ContDiffOn ℝ 3 u Set.univ := (hu_cd.of_le (by simp)).contDiffOn
    have hu_cd2 : ContDiffOn ℝ 2 u Set.univ := (hu_cd.of_le (by simp)).contDiffOn
    have hT : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        graphMeanCurvature u y = ⟪graphUpwardNormal u y, T⟫_ℝ := fun y _ ↦ hT_all y
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ graphAreaElement u y * graphMeanCurvature u y
    have hψ_cd : ContDiffOn ℝ 2 ψ Set.univ := by
      have hv_cd : ContDiffOn ℝ 2 (graphAreaElement u) Set.univ := by
        intro y _
        have hy3 : ContDiffAt ℝ 3 u y := hu_cd3.contDiffAt (isOpen_univ.mem_nhds trivial)
        exact (contDiffAt_graphAreaElement (k := 2) (by simpa using hy3)).contDiffWithinAt
      exact hv_cd.mul (contDiffOn_graphMeanCurvature_of_translator isOpen_univ hu_cd3 hT)
    have hψ_cont : Continuous ψ := continuousOn_univ.mp hψ_cd.continuousOn
    obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    intro x₀
    let R : ℝ := max (max R₀ 1) (‖x₀‖ + 1)
    have hR_pos : 0 < R :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₀ 1) (le_max_left _ _))
    have hKR : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
      hKR₀.trans (Metric.ball_subset_ball (le_trans (le_max_left R₀ 1) (le_max_left _ _)))
    have hx₀_mem : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_right (max R₀ 1) (‖x₀‖ + 1)]
    have hB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty := ⟨x₀, hx₀_mem⟩
    obtain ⟨p, hp_mem, hp_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn hB_ne
        hψ_cont.continuousOn
    have hψ_nonneg_outside (z : EuclideanSpace ℝ (Fin n))
        (hz : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) : 0 ≤ ψ z :=
      mul_nonneg (graphAreaElement_pos u z).le (hH z fun hmem ↦ hz (hKR hmem))
    have hψp_nonneg : 0 ≤ ψ p := by
      by_contra hneg
      push Not at hneg
      have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        by_contra hnot
        linarith [hψ_nonneg_outside p hnot]
      let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      have hΩ_open : IsOpen Ω := isOpen_ball
      have hΩ_conn : IsConnected Ω :=
        (convex_ball 0 R).isConnected (Metric.nonempty_ball.mpr hR_pos)
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ y - ψ p
      have hf_cd : ContDiffOn ℝ 2 f Ω := (hψ_cd.mono (Set.subset_univ Ω)).sub contDiffOn_const
      have hf_nonneg : ∀ y ∈ Ω, 0 ≤ f y := fun y hy ↦
        sub_nonneg.mpr (hp_min (Metric.ball_subset_closedBall hy))
      have hf_super : ∀ y ∈ Ω,
          PDE.nonDivergenceOp (fun z ↦ invGraphMetricMatrix (∇ u z))
            (weightedMeanCurvatureDrift T u) 0 f y ≤ 0 := by
        intro y hy
        have hψ_at : ContDiffAt ℝ 2 ψ y := hψ_cd.contDiffAt (isOpen_univ.mem_nhds trivial)
        have hsub := PDE.nonDivergenceOp_sub (fun z ↦ invGraphMetricMatrix (∇ u z))
          (weightedMeanCurvatureDrift T u) 0 hψ_at (contDiffAt_const (c := ψ p))
        have hconst := PDE.nonDivergenceOp_const (fun z ↦ invGraphMetricMatrix (∇ u z))
          (weightedMeanCurvatureDrift T u) 0 (ψ p) y
        have hpde := nonDivergenceOp_areaElement_mul_meanCurvature_of_translator
          isOpen_univ hu_cd3 hT (Set.mem_univ y)
        change PDE.nonDivergenceOp _ _ _ (ψ - fun _ ↦ ψ p) y ≤ 0
        rw [hsub, hconst, hpde]
        simp
      have hdich := hopf_strong_maximum_principle_nonneg hΩ_open hΩ_conn
        ((continuousOn_invGraphMetricMatrix_grad isOpen_univ hu_cd2).mono (Set.subset_univ Ω))
        (fun y _ ↦ invGraphMetricMatrix_posDef (∇ u y))
        ((continuousOn_weightedMeanCurvatureDrift isOpen_univ T hu_cd3).mono (Set.subset_univ Ω))
        hf_cd hf_nonneg hf_super
      have hf_zero : ∀ y ∈ Ω, ψ y = ψ p := by
        rcases hdich with h0 | hpos
        · exact fun y hy ↦ sub_eq_zero.mp (h0 y hy)
        · exact absurd (hpos p hp_ball) (by simp [f])
      let z : EuclideanSpace ℝ (Fin n) := R • EuclideanSpace.single 0 (1 : ℝ)
      have hz_norm : ‖z‖ = R := by
        simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hz_not_ball : z ∉ Ω := by
        simp [Ω, Metric.mem_ball, dist_zero_right, hz_norm]
      have hz_nonneg : 0 ≤ ψ z := hψ_nonneg_outside z hz_not_ball
      let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (1 - ((m : ℝ) + 2)⁻¹) • z
      have hseq_mem (m : ℕ) : seq m ∈ Ω := by
        have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hm_lt : ((m : ℝ) + 2)⁻¹ < 1 := by
          rw [inv_lt_one_iff₀]; right; linarith
        have hcoeff_pos : 0 < 1 - ((m : ℝ) + 2)⁻¹ := sub_pos.mpr hm_lt
        rw [Metric.mem_ball, dist_zero_right]
        simp only [seq, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, hz_norm]
        nlinarith [inv_pos.mpr hm_pos]
      have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hinv
        simpa [seq] using h1.smul_const z
      have hψ_lim : Tendsto (fun m : ℕ ↦ ψ (seq m)) atTop (𝓝 (ψ z)) :=
        (hψ_cont.tendsto z).comp hseq_tendsto
      have hψ_const : (fun m : ℕ ↦ ψ (seq m)) = fun _ ↦ ψ p :=
        funext fun m ↦ hf_zero (seq m) (hseq_mem m)
      rw [hψ_const] at hψ_lim
      have hψz_eq : ψ z = ψ p := tendsto_nhds_unique hψ_lim tendsto_const_nhds
      linarith
    have hψx₀ : 0 ≤ ψ x₀ := le_trans hψp_nonneg (hp_min hx₀_mem)
    exact nonneg_of_mul_nonneg_right hψx₀ (graphAreaElement_pos u x₀)

end MeanConvexityAndWeightedPDE

/-! ### Part 4: Concrete witnesses on flat hyperplanes and grim reaper translators -/

section Witnesses

/-- Concrete witness on the flat hyperplane `u ≡ 0`: the structural elliptic PDE holds identically
at every point `x ∈ ℝⁿ` for any ambient direction `T ∈ ℝ^{n+1}`. -/
theorem nonDivergenceOp_graphMeanCurvature_zero {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ (0 : EuclideanSpace ℝ (Fin n) → ℝ) y))
      (fun _ ↦ horizontalProj T) (graphSecondFFNormSq (0 : EuclideanSpace ℝ (Fin n) → ℝ))
      (graphMeanCurvature (0 : EuclideanSpace ℝ (Fin n) → ℝ)) x = 0 := by
  have hH0 : graphMeanCurvature (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 :=
    funext fun y ↦ (isAffineGraphFun_const (0 : ℝ)).graphMeanCurvature_eq_zero y
  rw [hH0]
  exact PDE.nonDivergenceOp_zero _ _ _ x

/-- Concrete curved witness on the vertical grim reaper cylinder `grimReaperFun` on
`grimReaperSlab n` (where `H(x) = cos(x₀) > 0` and `|A|² > 0`). -/
theorem nonDivergenceOp_graphMeanCurvature_grimReaperFun {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ grimReaperSlab n) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ grimReaperFun y))
      (fun _ ↦ horizontalProj (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)))
      (graphSecondFFNormSq grimReaperFun) (graphMeanCurvature grimReaperFun) x = 0 := by
  rcases isGraphicalTranslatorOn_iff.mp (isGraphicalTranslatorOn_grimReaperFun n) with
    ⟨_, hΩ, _, hu_cd, hT⟩
  exact nonDivergenceOp_graphMeanCurvature_of_translator hΩ (hu_cd.of_le (by simp)) hT hx

/-- Concrete curved non-vertical witness on the rotated grim reaper `rotatedGrimReaperFun θ` on
`grimReaperSlab (n + 1)` for `θ ∈ (-π/2, π/2)`, where both the drift `T'_θ` (for `θ ≠ 0`) and the
curvature `H(x) = cos(x₀) > 0` are nonvanishing. -/
theorem nonDivergenceOp_graphMeanCurvature_rotatedGrimReaperFun {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ grimReaperSlab (n + 1)) :
    PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ (rotatedGrimReaperFun θ) y))
      (fun _ ↦ horizontalProj (rotatedGrimReaperVelocity (n := n) θ))
      (graphSecondFFNormSq (rotatedGrimReaperFun θ))
      (graphMeanCurvature (rotatedGrimReaperFun θ)) x = 0 := by
  rcases isGraphicalTranslatorOn_iff.mp (isGraphicalTranslatorOn_rotatedGrimReaperFun n hθ) with
    ⟨_, hΩ, _, hu_cd, hT⟩
  exact nonDivergenceOp_graphMeanCurvature_of_translator hΩ (hu_cd.of_le (by simp)) hT hx

end Witnesses

end TranslatingSoliton
