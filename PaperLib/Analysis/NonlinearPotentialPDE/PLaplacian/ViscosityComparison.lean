module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.ViscositySolution
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity
import PaperLib.Analysis.Viscosity.SupConvolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.SpecificLimits.Stampacchia

/-!
# Viscosity Comparison Principle and Uniqueness for the Inhomogeneous `p`-Laplace Equation

This module establishes the viscosity comparison principle and Dirichlet uniqueness for the
inhomogeneous $p$-Laplace equation $\Delta_p u = f$ in the superquadratic regime $2 < p < \infty$
on bounded open subsets of nontrivial finite-dimensional real inner product spaces under standard
Lean axioms.

## Main declarations

* `Viscosity.pLaplace_comparison`: comparison principle for bounded upper/lower semicontinuous
  viscosity sub- and supersolutions of $\Delta_p u = f$ with continuous source $f$ on
  $\overline{\Omega}$.
* `Viscosity.pLaplace_comparison_of_continuousOn`: comparison principle for sub- and supersolutions
  continuous on $\overline{\Omega}$.
* `Viscosity.pLaplace_dirichlet_unique`: uniqueness of continuous viscosity solutions to the
  Dirichlet problem for $\Delta_p u = f$ on bounded open sets.
* `Viscosity.isPLaplaceSolOn_radial_rpow`,
  `Viscosity.eqOn_radial_rpow_of_isPLaplaceSolOn_ball`: explicit non-$C^2$ radial power viscosity
  solution $u(x) = \|x\|^{p / (p - 1)}$ of $\Delta_p u = (p / (p - 1))^{p - 1} \dim_{\mathbb{R}} E$
  and its Dirichlet uniqueness on balls.
* `Viscosity.not_pLaplace_comparison_without_frontier_le`: sharpness witness showing that boundary
  ordering on $\partial\Omega$ cannot be omitted.

## References

* Félix del Teso, Julio D. Rossi, *Game theoretical asymptotic mean value properties for
  non-homogeneous p-Laplace problems*, arXiv:2412.19410 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Asymptotics Bornology ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric
  Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Viscosity

/-! ### Section 1: Semicontinuous Attainment and Second-Order Mollification -/

private def shrinkBump (E : Type*) [Zero E] (n : ℕ) : ContDiffBump (0 : E) :=
  ContDiffBump.shrinking (c := (0 : E)) one_pos n

section MollificationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_mem_eq_supConvOn_of_usc {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {u : E → ℝ} (hu : UpperSemicontinuousOn u K) (ε : ℝ) (x : E) :
    ∃ y ∈ K, supConvOn K u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε) := by
  obtain ⟨y, hy, hmax⟩ := (hu.add (by fun_prop : ContinuousOn (fun y ↦
    -(‖x - y‖ ^ 2 / (2 * ε))) K).upperSemicontinuousOn).exists_isMaxOn hne hK
  refine ⟨y, hy, ?_⟩; rw [supConvOn_def]
  refine le_antisymm (csSup_le (hne.image _) ?_)
    (le_csSup ⟨u y - ‖x - y‖ ^ 2 / (2 * ε), ?_⟩ ⟨y, hy, rfl⟩)
  all_goals rintro _ ⟨z, hz, rfl⟩; have hz' : u z + _ ≤ u y + _ := hmax hz; linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma tendsto_finset_sum_aux {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_clm_of_tendsto_inner {T : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E}
    (h : ∀ v w : E, Tendsto (fun n ↦ ⟪T n v, w⟫_ℝ) atTop (𝓝 ⟪A v, w⟫_ℝ)) :
    Tendsto T atTop (𝓝 A) := by
  set b := stdOrthonormalBasis ℝ E
  have hrep : ∀ L : E →L[ℝ] E, L = ∑ i, ∑ j, ⟪L (b i), b j⟫_ℝ • (innerSL ℝ (b i)).smulRight (b j) :=
    fun L ↦ by
      ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smulRight_apply,
        innerSL_apply_apply, smul_smul]
      calc L v = L (∑ i, ⟪b i, v⟫_ℝ • b i) := by rw [b.sum_repr' v]
        _ = ∑ i, ⟪b i, v⟫_ℝ • ∑ j, ⟪b j, L (b i)⟫_ℝ • b j := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, b.sum_repr' (L (b i))]
        _ = ∑ i, ∑ j, (⟪L (b i), b j⟫_ℝ * ⟪b i, v⟫_ℝ) • b j := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [real_inner_comm (b j), smul_smul, mul_comm]
  simpa only [← hrep] using tendsto_finset_sum_aux Finset.univ fun i _ ↦ tendsto_finset_sum_aux
    Finset.univ fun j _ ↦ (h (b i) (b j)).smul_const ((innerSL ℝ (b i)).smulRight (b j))

private lemma tendsto_vec_of_tendsto_inner {q : ℕ → E} {p : E}
    (h : ∀ v : E, Tendsto (fun n ↦ ⟪q n, v⟫_ℝ) atTop (𝓝 ⟪p, v⟫_ℝ)) : Tendsto q atTop (𝓝 p) := by
  set b := stdOrthonormalBasis ℝ E
  have hrep : ∀ u : E, u = ∑ i, ⟪u, b i⟫_ℝ • b i :=
    fun u ↦ by simpa [real_inner_comm] using (b.sum_repr' u).symm
  simpa only [← hrep] using tendsto_finset_sum_aux Finset.univ fun i _ ↦ (h (b i)).smul_const (b i)

private lemma hessian_ge_of_second_diff {φ : E → ℝ} {x v : E} {c : ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (hdiff : ∀ s > (0 : ℝ), c * s ^ 2 ≤ φ (x + s • v) + φ (x - s • v) - 2 * φ x) :
    c ≤ ⟪hessianOperator φ x v, v⟫_ℝ := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hjet := mem_upperSemijet_of_touchesFromAboveOn (Ω := univ) hφ
    (touchesFromAboveOn_iff.mpr ⟨mem_univ x, rfl, .of_forall fun _ ↦ le_rfl⟩)
  rw [mem_upperSemijet_iff, isOpen_univ.nhdsWithin_eq (mem_univ x)] at hjet
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hε : 0 < η / (2 * (‖v‖ ^ 2 + 1)) := by positivity
  have hray1 : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝[>] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ x + s • v).tendsto 0).mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp)
  have hray2 : Tendsto (fun s : ℝ ↦ x - s • v) (𝓝[>] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ x - s • v).tendsto 0).mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp)
  obtain ⟨s, hs0, hs1, hs2⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s).and
    ((hray1.eventually (hjet.2.2 _ hε)).and (hray2.eventually (hjet.2.2 _ hε)))).exists
  have hmid := hdiff s hs0; have hsub2 : (x - s • v) - x = -(s • v) := by abel
  simp only [add_sub_cancel_left, hsub2, map_neg, map_smul, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le,
    mul_pow, neg_neg] at hs1 hs2
  have hdiv := le_of_mul_le_mul_right (show c * s ^ 2 ≤
    (⟪hessianOperator φ x v, v⟫_ℝ + 2 * (η / (2 * (‖v‖ ^ 2 + 1))) * ‖v‖ ^ 2) * s ^ 2 by
      linarith) (sq_pos_of_pos hs0)
  have hsmall : 2 * (η / (2 * (‖v‖ ^ 2 + 1))) * ‖v‖ ^ 2 ≤ η := by
    rw [show 2 * (η / (2 * (‖v‖ ^ 2 + 1))) * ‖v‖ ^ 2 =
      (2 * ‖v‖ ^ 2 * η) / (2 * (‖v‖ ^ 2 + 1)) by ring, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖v‖]
  linarith

private lemma norm_gradient_le_of_lipschitzOn {V : Set E} (hV : IsOpen V) {L : ℝ} (hL : 0 ≤ L)
    {φ : E → ℝ} (hlip : LipschitzOnWith L.toNNReal φ V) {x : E} (hx : x ∈ V) :
    ‖∇ φ x‖ ≤ L := by
  have h : ∇ φ x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x) := by
    rw [(InnerProductSpace.toDual ℝ E).eq_symm_apply, toDual_gradient]
  rw [h, LinearIsometryEquiv.norm_map]
  exact (norm_fderiv_le_of_lipschitzOn ℝ (hV.mem_nhds hx) hlip).trans_eq (Real.coe_toNNReal L hL)

private lemma quadratic_hasFDerivAt (c₀ : ℝ) (x q : E) {X : E →L[ℝ] E} (hX : X.IsSymmetric) :
    (∀ y : E, HasFDerivAt
      (fun z ↦ c₀ + ⟪q, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ)
      (innerSL ℝ (q + X (y - x))) y) ∧ hessianOperator
      (fun z ↦ c₀ + ⟪q, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ) x = X := by
  have hfd : ∀ y : E, HasFDerivAt
      (fun z ↦ c₀ + ⟪q, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ)
      (innerSL ℝ (q + X (y - x))) y := fun y ↦ by
    have hsub : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x
    have h1 : HasFDerivAt (fun z : E ↦ ⟪q, z - x⟫_ℝ) (innerSL ℝ q) y :=
      ((innerSL ℝ q).hasFDerivAt.comp y hsub).congr_fderiv (by ext; simp)
    have h2 : HasFDerivAt (fun z : E ↦ ⟪X (z - x), z - x⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (X (y - x))) y := by
      refine ((X.hasFDerivAt.comp y hsub).inner ℝ hsub).congr_fderiv ?_; ext v
      have hsym : ⟪X v, y - x⟫_ℝ = ⟪X (y - x), v⟫_ℝ := by
        simpa using (hX v (y - x)).trans (real_inner_comm _ _)
      simp only [comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply, Function.comp_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
      linarith [real_inner_comm (y - x) (X v)]
    refine (((hasFDerivAt_const c₀ y).add h1).add (h2.const_mul (1 / 2 : ℝ))).congr_fderiv ?_; ext v
    simp only [add_apply, zero_apply, smul_apply, innerSL_apply_apply, inner_add_left, smul_eq_mul]
    ring
  refine ⟨hfd, ?_⟩
  have hgrad : ∇ (fun z ↦ c₀ + ⟪q, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ) =
      fun y ↦ q + X (y - x) := funext fun y ↦ by
    rw [gradient, (hfd y).fderiv]; apply (InnerProductSpace.toDual ℝ E).injective; ext w; simp
  rw [← fderiv_gradient, hgrad]
  have hd : HasFDerivAt (fun y : E ↦ q + X (y - x)) (0 + X.comp (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const q x).add (X.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  simpa using hd.fderiv

omit [FiniteDimensional ℝ E] in
private lemma fderiv_comp_smul_scale {f g : E → ℝ} {C S : ℝ} (hS : S ≠ 0)
    (hfun : f = fun t ↦ C * g (S • t)) (s v : E) (hd : DifferentiableAt ℝ g s) :
    fderiv ℝ f (S⁻¹ • s) v = C * S * fderiv ℝ g s v := by
  have hd' : DifferentiableAt ℝ g (S • (S⁻¹ • s)) := by rwa [smul_inv_smul₀ hS]
  have hcomp : HasFDerivAt f (C • ((fderiv ℝ g (S • (S⁻¹ • s))).comp
      (S • ContinuousLinearMap.id ℝ E))) (S⁻¹ • s) := by
    rw [hfun]; exact (hd'.hasFDerivAt.comp (S⁻¹ • s) ((hasFDerivAt_id _).const_smul S)).const_mul _
  rw [hcomp.fderiv, smul_inv_smul₀ hS]
  simp only [smul_apply, comp_apply, id_apply, smul_eq_mul, map_smul]; ring

section WithBorel

variable [MeasurableSpace E] [BorelSpace E]

private lemma tsupport_shrinkBump_zero :
    tsupport ((shrinkBump E 0).normed (volume : Measure E)) = closedBall (0 : E) 1 := by
  rw [(shrinkBump E 0).tsupport_normed_eq]; simp [shrinkBump]

private lemma shrinkBump_normed_scale (n : ℕ) (t : E) :
    (shrinkBump E n).normed (volume : Measure E) t = ((n : ℝ) + 1) ^ finrank ℝ E *
        (shrinkBump E 0).normed (volume : Measure E) (((n : ℝ) + 1) • t) := by
  set S : ℝ := (n : ℝ) + 1; have hS : 0 < S := by positivity
  have hI : ∫ z, (shrinkBump E n : ContDiffBump (0 : E)) z =
      (S ^ finrank ℝ E)⁻¹ * ∫ s, (shrinkBump E 0 : ContDiffBump (0 : E)) s := by
    simp_rw [shrinkBump, ContDiffBump.shrinking_apply_eq one_pos n]
    rw [Measure.integral_comp_smul_of_nonneg volume _ S (hR := hS.le), smul_eq_mul]
  have hI0 : ∫ s, (shrinkBump E 0 : ContDiffBump (0 : E)) s ≠ 0 :=
    (ContDiffBump.integral_pos (f := shrinkBump E 0) (μ := volume)).ne'
  have hSd : S ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hS.ne'
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI, shrinkBump,
    ContDiffBump.shrinking_apply_eq one_pos n t]; dsimp only [shrinkBump, S]; field_simp

private lemma fderiv_shrinkBump_normed_scale (n : ℕ) (s v : E) :
    fderiv ℝ ((shrinkBump E n).normed (volume : Measure E)) (((n : ℝ) + 1)⁻¹ • s) v =
      ((n : ℝ) + 1) ^ (finrank ℝ E + 1) *
        fderiv ℝ ((shrinkBump E 0).normed (volume : Measure E)) s v := by
  have hS : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [fderiv_comp_smul_scale hS (funext (shrinkBump_normed_scale n)) s v
    (((shrinkBump E 0).contDiff_normed (n := 1)).differentiable one_ne_zero s), pow_succ]

private lemma fderiv2_shrinkBump_normed_scale (n : ℕ) (s v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ ((shrinkBump E n).normed (volume : Measure E)) z w)
      (((n : ℝ) + 1)⁻¹ • s) v = ((n : ℝ) + 1) ^ (finrank ℝ E + 2) *
        fderiv ℝ (fun z ↦ fderiv ℝ ((shrinkBump E 0).normed (volume : Measure E)) z w) s v := by
  have hS : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfun : (fun z ↦ fderiv ℝ ((shrinkBump E n).normed (volume : Measure E)) z w) =
      fun z ↦ ((n : ℝ) + 1) ^ (finrank ℝ E + 1) *
        fderiv ℝ ((shrinkBump E 0).normed (volume : Measure E)) (((n : ℝ) + 1) • z) w :=
    funext fun z ↦ by simpa [inv_smul_smul₀ hS] using
      fderiv_shrinkBump_normed_scale n (((n : ℝ) + 1) • z) w
  have hg : ContDiff ℝ 1 (fun z ↦ fderiv ℝ ((shrinkBump E 0).normed (volume : Measure E)) z w) :=
    (((shrinkBump E 0).contDiff_normed (n := 2)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const
  rw [fderiv_comp_smul_scale hS hfun s v (hg.differentiable one_ne_zero s), pow_succ, pow_succ]
  ring

private lemma convolution_add_quadratic_grad_hess (ρ : ContDiffBump (0 : E)) (c₀ : ℝ) (x q : E)
    {X : E →L[ℝ] E} (hX : X.IsSymmetric) {R : E → ℝ} (hR : Continuous R) :
    let P : E → ℝ := fun z ↦ c₀ + ⟪q, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ
    ∇ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ P z + R z)) x =
      q + ∇ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] R) x ∧
    hessianOperator (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ P z + R z)) x =
      X + hessianOperator (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] R) x := by
  intro P
  have hρc : HasCompactSupport (ρ.normed (volume : Measure E)) := ρ.hasCompactSupport_normed
  have hP_cd : ContDiff ℝ 2 P := by
    have hsub : ContDiff ℝ 2 (fun z : E ↦ z - x) := contDiff_id.sub contDiff_const
    exact (contDiff_const.add ((innerSL ℝ q).contDiff.comp hsub)).add
      (contDiff_const.mul ((X.contDiff.comp hsub).inner ℝ hsub))
  set c : ℝ := ∫ t, ρ.normed volume t * ((1 / 2 : ℝ) * ⟪X t, t⟫_ℝ)
  have hPc : ∀ y : E, (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] P) y = P y + c := fun y ↦ by
    have hti : Integrable (fun t ↦ ρ.normed volume t * ((1 / 2 : ℝ) * ⟪X t, t⟫_ℝ)) :=
      (ρ.continuous_normed.mul (continuous_const.mul
        (X.continuous.inner continuous_id))).integrable_of_hasCompactSupport hρc.mul_right
    have hi1 : Integrable (fun t ↦ ρ.normed volume t * P y) := ρ.integrable_normed.mul_const (P y)
    have hi2 : Integrable (fun t ↦ ρ.normed volume t * ⟪q + X (y - x), t⟫_ℝ) :=
      (ρ.continuous_normed.mul
        (innerSL ℝ (q + X (y - x))).continuous).integrable_of_hasCompactSupport hρc.mul_right
    have hodd : ∫ t, ρ.normed volume t * ⟪q + X (y - x), t⟫_ℝ = 0 := by
      set I := ∫ t, ρ.normed volume t * ⟪q + X (y - x), t⟫_ℝ
      have hneg : I = -I := calc I = ∫ t, ρ.normed volume (-t) * ⟪q + X (y - x), -t⟫_ℝ :=
            (MeasureTheory.integral_neg_eq_self _ volume).symm
        _ = -I := by rw [← integral_neg]; exact integral_congr_ae (.of_forall fun t ↦ by
            dsimp only; rw [ρ.normed_neg, inner_neg_right, mul_neg])
      linarith
    rw [convolution_def]; have hexp : ∀ t : E, lsmul ℝ ℝ (ρ.normed volume t) (P (y - t)) =
        (ρ.normed volume t * P y - ρ.normed volume t * ⟪q + X (y - x), t⟫_ℝ) +
          ρ.normed volume t * ((1 / 2 : ℝ) * ⟪X t, t⟫_ℝ) := fun t ↦ by
      have hsym : ⟪X t, y - x⟫_ℝ = ⟪X (y - x), t⟫_ℝ := by
        simpa using (hX t (y - x)).trans (real_inner_comm _ _)
      simp only [lsmul_apply, smul_eq_mul, P]
      rw [show (y - t) - x = (y - x) - t by abel, map_sub, inner_sub_left,
        inner_sub_right (X (y - x)) (y - x) t, inner_sub_right (X t) (y - x) t, hsym,
        inner_sub_right q (y - x) t, inner_add_left]; ring
    simp_rw [hexp]; rw [integral_add
      (f := fun t ↦ ρ.normed volume t * P y - ρ.normed volume t * ⟪q + X (y - x), t⟫_ℝ)
      (g := fun t ↦ ρ.normed volume t * ((1 / 2 : ℝ) * ⟪X t, t⟫_ℝ)) (hi1.sub hi2) hti,
      integral_sub hi1 hi2, integral_mul_const, ρ.integral_normed, one_mul, hodd, sub_zero]
  have hsplit : (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ P z + R z)) =
      fun y ↦ (P y + c) + (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] R) y := funext fun y ↦
    ((hρc.convolutionExists_left_of_continuous_right (L := lsmul ℝ ℝ)
      ρ.integrable_normed.locallyIntegrable hP_cd.continuous y).distrib_add
      (hρc.convolutionExists_left_of_continuous_right (L := lsmul ℝ ℝ)
        ρ.integrable_normed.locallyIntegrable hR y)).trans (by rw [hPc y])
  obtain ⟨hP_fd, hP_hess⟩ := quadratic_hasFDerivAt c₀ x q hX
  have hRn_c2 : ContDiff ℝ 2 (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] R) :=
    hρc.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hR.locallyIntegrable
  have hfd1 : fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ P z + R z)) =
      fun y ↦ fderiv ℝ P y + fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] R) y := by
    ext y v; rw [hsplit, fderiv_fun_add ((hP_cd.differentiable (by norm_num) y).fun_add
      (differentiableAt_const c)) (hRn_c2.differentiable (by norm_num) y), fderiv_add_const,
      add_apply]
  refine ⟨?_, ?_⟩
  · apply (InnerProductSpace.toDual ℝ E).injective; ext v
    rw [toDual_gradient, map_add, toDual_gradient, hfd1]; dsimp only
    rw [add_apply, add_apply, (hP_fd x).fderiv]; simp
  · ext v; apply (InnerProductSpace.toDual ℝ E).injective; ext w
    simp only [InnerProductSpace.toDual_apply_apply, map_add, add_apply,
      inner_hessianOperator_left, hfd1, fderiv_fun_add
        ((hP_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        ((hRn_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    rw [← inner_hessianOperator_left, ← inner_hessianOperator_left,
      show P = fun z ↦ c₀ + ⟪q, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (z - x), z - x⟫_ℝ from rfl, hP_hess]

private lemma tendsto_sq_mul_integral_littleO {ψ R : E → ℝ} (hψ : Continuous ψ)
    (hsupp : ∀ s ∉ closedBall (0 : E) 1, ψ s = 0) {x : E}
    (ho : R =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
      ∫ s, ψ s * R (x - ((n : ℝ) + 1)⁻¹ • s)) atTop (𝓝 0) := by
  have hψ_int : Integrable (fun s ↦ ‖ψ s‖) := hψ.norm.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun s hs ↦ by simp [hsupp s hs])
  rw [Metric.tendsto_nhds]; intro ε hε
  set C : ℝ := ∫ s, ‖ψ s‖; have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  set η : ℝ := ε / (C + 1); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hRδ⟩ := Metric.eventually_nhds_iff.mp (ho.bound hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  set S : ℝ := (n : ℝ) + 1; have hS_pos : 0 < S := by positivity
  have hS_inv_lt : S⁻¹ < δ := by
    have hgt : 1 / δ < S := hN.trans_le (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
    rw [one_div] at hgt; exact inv_lt_of_inv_lt₀ hδ hgt
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (sq_pos_of_pos hS_pos)]
  have hint_bound : |∫ s, ψ s * R (x - S⁻¹ • s)| ≤ C * (η * S⁻¹ ^ 2) := by
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_of_norm_le
      (hψ_int.mul_const (η * S⁻¹ ^ 2)) (.of_forall fun s ↦ ?_)).trans_eq (integral_mul_const _ _)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ψ s)]
    by_cases hs : s ∈ closedBall (0 : E) 1
    · have hsn : ‖s‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hs
      have hdist : dist (x - S⁻¹ • s) x < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
        exact (mul_le_of_le_one_right (by positivity) hsn).trans_lt hS_inv_lt
      have hb := hRδ hdist
      simp only [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, norm_smul,
        abs_of_pos (inv_pos.mpr hS_pos), mul_pow] at hb
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg S⁻¹) (sq_nonneg ‖s‖))] at hb
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (by nlinarith [norm_nonneg s])) hη.le))
        (norm_nonneg _)
    · simp [hsupp s hs]
  have hmul : S ^ 2 * (C * (η * S⁻¹ ^ 2)) = C * η := by field_simp
  have hlt : C * η < ε := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_left hint_bound (by positivity)).trans_lt (hmul.trans_lt hlt)

private lemma integral_scaled_kernel_sub {ψ ψn R : E → ℝ} {S : ℝ} (hS : 0 < S) (k : ℕ)
    (hscale : ∀ s : E, ψn (S⁻¹ • s) = S ^ (finrank ℝ E + k) * ψ s) (x : E) :
    ∫ t, ψn (x - t) * R t = S ^ k * ∫ s, ψ s * R (x - S⁻¹ • s) := by
  have hsub := MeasureTheory.integral_sub_left_eq_self (fun t ↦ ψn (x - t) * R t) volume x
  simp only [sub_sub_cancel] at hsub; rw [← hsub]
  set G : E → ℝ := fun s ↦ ψ s * R (x - S⁻¹ • s) * S ^ (finrank ℝ E + k)
  have hG : ∀ t : E, ψn t * R (x - t) = G (S • t) := fun t ↦ by
    have hs := hscale (S • t); rw [inv_smul_smul₀ hS.ne'] at hs
    simp only [G, hs, inv_smul_smul₀ hS.ne']; ring
  rw [integral_congr_ae (.of_forall hG),
    Measure.integral_comp_smul_of_nonneg volume G S (hR := hS.le)]
  simp only [G, smul_eq_mul, integral_mul_const, pow_add]
  have hSd : S ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hS.ne'; field_simp

private lemma tendsto_gradient_and_hessian_shrinkBump {g : E → ℝ} (hg : Continuous g)
    {x q : E} {X : E →L[ℝ] E} (hX : X.IsSymmetric)
    (ho : (fun y ↦ g y - g x - ⟪q, y - x⟫_ℝ - ⟪X (y - x), y - x⟫_ℝ / 2) =o[𝓝 x]
      (fun y ↦ ‖y - x‖ ^ 2)) :
    Tendsto (fun n ↦ ∇ ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] g) x) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ hessianOperator
        ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] g) x) atTop (𝓝 X) := by
  set P : E → ℝ := fun y ↦ g x + ⟪q, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ
  set R : E → ℝ := fun y ↦ g y - P y
  have hR_cont : Continuous R := hg.sub (by unfold P; fun_prop)
  have hR_o : R =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) :=
    ho.congr' (.of_forall fun y ↦ by dsimp only [R, P]; ring) .rfl
  have hR_grad_zero : ∀ v : E,
      Tendsto (fun n ↦ ⟪∇ ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) x, v⟫_ℝ)
        atTop (𝓝 ⟪(0 : E), v⟫_ℝ) := by
    intro v; rw [inner_zero_left]
    set ψ₁ : E → ℝ := fun s ↦ fderiv ℝ ((shrinkBump E 0).normed volume) s v
    have hψ₁_cont : Continuous ψ₁ :=
      (((shrinkBump E 0).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hψ₁_supp : ∀ s ∉ closedBall (0 : E) 1, ψ₁ s = 0 := fun s hs ↦ by
      have hnot : s ∉ tsupport ((shrinkBump E 0).normed (volume : Measure E)) := by
        rwa [tsupport_shrinkBump_zero]
      dsimp only [ψ₁]; rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
    have hform : ∀ n : ℕ, ⟪∇ ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) x, v⟫_ℝ =
        ((n : ℝ) + 1) * ∫ s, ψ₁ s * R (x - ((n : ℝ) + 1)⁻¹ • s) := fun n ↦ by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
        show ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) =
          R ⋆[(lsmul ℝ ℝ).flip, volume] (shrinkBump E n).normed volume from
          (convolution_flip (L := lsmul ℝ ℝ)).symm,
        ((shrinkBump E n).hasCompactSupport_normed (μ := volume)).fderiv_convolution_right_apply
          (lsmul ℝ ℝ).flip hR_cont.locallyIntegrable ((shrinkBump E n).contDiff_normed (n := 1))
          x v, convolution_def]
      simp only [flip_apply, lsmul_apply, smul_eq_mul]
      simpa [pow_one] using integral_scaled_kernel_sub
        (ψ := ψ₁) (ψn := fun z ↦ fderiv ℝ ((shrinkBump E n).normed volume) z v)
        (by positivity : 0 < (n : ℝ) + 1) 1 (fun s ↦ fderiv_shrinkBump_normed_scale n s v) x
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using (tendsto_sq_mul_integral_littleO hψ₁_cont hψ₁_supp hR_o).norm)
    rw [hform n, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    have hS1 : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have hR_hess_zero : ∀ v w : E, Tendsto (fun n ↦ ⟪hessianOperator
        ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) x v, w⟫_ℝ)
        atTop (𝓝 ⟪(0 : E →L[ℝ] E) v, w⟫_ℝ) := by
    intro v w; rw [zero_apply, inner_zero_left]
    set ψ₂ : E → ℝ := fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ ((shrinkBump E 0).normed volume) z w) s v
    have hψ₂_cont : Continuous ψ₂ :=
      ((((shrinkBump E 0).contDiff_normed (n := 2)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const |>.continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hψ₂_supp : ∀ s ∉ closedBall (0 : E) 1, ψ₂ s = 0 := fun s hs ↦ by
      have hsub : tsupport (fun z ↦ fderiv ℝ ((shrinkBump E 0).normed volume) z w) ⊆
          tsupport ((shrinkBump E 0).normed (volume : Measure E)) :=
        closure_minimal (fun z hz ↦ support_fderiv_subset ℝ fun h0 ↦ hz (by simp [h0]))
          (isClosed_tsupport _)
      have hnot : s ∉ tsupport (fun z ↦ fderiv ℝ ((shrinkBump E 0).normed volume) z w) :=
        fun hmem ↦ hs (tsupport_shrinkBump_zero (E := E) ▸ hsub hmem)
      dsimp only [ψ₂]; rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
    have hform : ∀ n : ℕ, ⟪hessianOperator
        ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) x v, w⟫_ℝ =
        ((n : ℝ) + 1) ^ 2 * ∫ s, ψ₂ s * R (x - ((n : ℝ) + 1)⁻¹ • s) := fun n ↦ by
      set Rn := (shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R
      have hRn_smooth : ContDiff ℝ 2 Rn :=
        ((shrinkBump E n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
          (lsmul ℝ ℝ) (shrinkBump E n).contDiff_normed hR_cont.locallyIntegrable
      have hfd2 : fderiv ℝ (fderiv ℝ Rn) x v w = fderiv ℝ (fun y ↦ fderiv ℝ Rn y w) x v := by
        have hdf : DifferentiableAt ℝ (fderiv ℝ Rn) x :=
          (hRn_smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
        simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
          ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv.symm
      rw [inner_hessianOperator_left, hfd2,
        show Rn = R ⋆[(lsmul ℝ ℝ).flip, volume] (shrinkBump E n).normed volume from
          (convolution_flip (L := lsmul ℝ ℝ)).symm, ((shrinkBump E n).hasCompactSupport_normed
          (μ := volume)).fderiv_fderiv_convolution_right_apply (lsmul ℝ ℝ).flip
          hR_cont.locallyIntegrable ((shrinkBump E n).contDiff_normed (n := 2)) x v w,
        convolution_def]
      simp only [flip_apply, lsmul_apply, smul_eq_mul]
      exact integral_scaled_kernel_sub (ψ := ψ₂)
        (ψn := fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ((shrinkBump E n).normed volume) y w) z v)
        (by positivity : 0 < (n : ℝ) + 1) 2 (fun s ↦ fderiv2_shrinkBump_normed_scale n s v w) x
    simpa only [← hform] using tendsto_sq_mul_integral_littleO hψ₂_cont hψ₂_supp hR_o
  have hsplit := fun n ↦ convolution_add_quadratic_grad_hess (shrinkBump E n) (g x) x q hX hR_cont
  have h1 : ∀ n, ∇ ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ P z + R z)) x =
      q + ∇ ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) x := fun n ↦ (hsplit n).1
  have h2 : ∀ n, hessianOperator
        ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] (fun z ↦ P z + R z)) x =
      X + hessianOperator
        ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] R) x := fun n ↦ (hsplit n).2
  rw [show g = fun z ↦ P z + R z from funext fun z ↦ by simp [R]]
  refine ⟨?_, ?_⟩
  · simp_rw [h1]
    simpa only [add_zero] using (tendsto_vec_of_tendsto_inner hR_grad_zero).const_add q
  · simp_rw [h2]
    simpa only [add_zero] using (tendsto_clm_of_tendsto_inner hR_hess_zero).const_add X

private lemma loewner_lower_bound_shrinkBump_of_semiconvex {g : E → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (hconv : ConvexOn ℝ univ (fun z ↦ g z + ‖z‖ ^ 2 / (2 * ε))) (n : ℕ)
    (x v : E) :
    -(1 / ε) * ‖v‖ ^ 2 ≤ ⟪hessianOperator
      ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] g) x v, v⟫_ℝ := by
  set ρ := shrinkBump E n; have hgn_c2 : ContDiff ℝ 2 (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) :=
    (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
      ρ.contDiff_normed hg.locallyIntegrable
  refine hessian_ge_of_second_diff hgn_c2.contDiffAt fun s hs ↦ ?_
  have hex := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left_of_continuous_right
    (L := lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable hg
  have hpt : ∀ z : E,
      (-(1 / ε) * ‖v‖ ^ 2) * s ^ 2 ≤ g (z + s • v) + g (z - s • v) - 2 * g z := fun z ↦ by
    have hm := @hconv.2 (z + s • v) (mem_univ _) (z - s • v) (mem_univ _) (1 / 2 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (z + s • v) + (1 / 2 : ℝ) • (z - s • v) = z by module] at hm
    simp only [smul_eq_mul] at hm
    have hpar : ‖z + s • v‖ ^ 2 + ‖z - s • v‖ ^ 2 - 2 * ‖z‖ ^ 2 = 2 * s ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]; ring
    have hq : ‖z + s • v‖ ^ 2 / (2 * ε) + ‖z - s • v‖ ^ 2 / (2 * ε) - 2 * (‖z‖ ^ 2 / (2 * ε)) =
        (1 / ε) * ‖v‖ ^ 2 * s ^ 2 := by field_simp [hε.ne']; linarith
    linarith
  have hi_add := (hex (x + s • v)).integrable.add (hex (x - s • v)).integrable
  have hi_two := (hex x).integrable.const_mul 2
  have hrew : ∀ t : E,
      ρ.normed volume t * g (x + s • v - t) + ρ.normed volume t * g (x - s • v - t) -
        2 * (ρ.normed volume t * g (x - t)) =
      ρ.normed volume t * (g ((x - t) + s • v) + g ((x - t) - s • v) - 2 * g (x - t)) := fun t ↦ by
    rw [show x + s • v - t = (x - t) + s • v by abel, show x - s • v - t = (x - t) - s • v by abel]
    ring
  have hrhs : (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) (x + s • v) +
      (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) (x - s • v) -
      2 * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x =
      ∫ t, ρ.normed volume t * (g ((x - t) + s • v) + g ((x - t) - s • v) - 2 * g (x - t)) :=
    calc (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) (x + s • v) +
          (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) (x - s • v) -
          2 * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x
        = (∫ t, ρ.normed volume t * g (x + s • v - t)) +
            (∫ t, ρ.normed volume t * g (x - s • v - t)) -
            ∫ t, 2 * (ρ.normed volume t * g (x - t)) := by
          simp only [convolution_def, lsmul_apply, smul_eq_mul, integral_const_mul]
      _ = (∫ t, (ρ.normed volume t * g (x + s • v - t) + ρ.normed volume t * g (x - s • v - t))) -
            ∫ t, 2 * (ρ.normed volume t * g (x - t)) := congrArg₂ HSub.hSub
            (integral_add (hex (x + s • v)).integrable (hex (x - s • v)).integrable).symm rfl
      _ = ∫ t, ((ρ.normed volume t * g (x + s • v - t) + ρ.normed volume t * g (x - s • v - t)) -
            2 * (ρ.normed volume t * g (x - t))) := (integral_sub hi_add hi_two).symm
      _ = ∫ t, ρ.normed volume t * (g ((x - t) + s • v) + g ((x - t) - s • v) - 2 * g (x - t)) :=
          integral_congr_ae (.of_forall hrew)
  have hi_rhs : Integrable
      (fun t ↦ ρ.normed volume t * (g ((x - t) + s • v) + g ((x - t) - s • v) - 2 * g (x - t))) :=
    (hi_add.sub hi_two).congr (.of_forall fun t ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply, lsmul_apply, smul_eq_mul]; exact hrew t)
  rw [show (-(1 / ε) * ‖v‖ ^ 2) * s ^ 2 = ∫ t, ρ.normed volume t * ((-(1 / ε) * ‖v‖ ^ 2) * s ^ 2)
    by rw [integral_mul_const, ρ.integral_normed, one_mul], hrhs]
  exact integral_mono (ρ.integrable_normed.mul_const _) hi_rhs
    fun t ↦ mul_le_mul_of_nonneg_left (hpt (x - t)) (ρ.nonneg_normed t)

end WithBorel

end MollificationHelpers

/-! ### Section 2: Sup-Convolution Weak Subsolution Inequality -/

section SupConvWeakSubsol

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma integrable_continuousOn_mul {U : Opens E} (hU : IsBounded (U : Set E))
    {ψ φ : E → ℝ} (hψ : ContinuousOn ψ (closure (U : Set E)))
    (hφ : Integrable φ ((volume : Measure E).restrict U)) :
    Integrable (fun x ↦ ψ x * φ x) ((volume : Measure E).restrict U) := by
  obtain ⟨B, hB⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hψ
  exact hφ.bdd_mul ((hψ.mono subset_closure).aestronglyMeasurable U.isOpen.measurableSet)
    ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))

private lemma lipschitzOnWith_supConv_and_mollified {K : Set E} (hK_ne : K.Nonempty)
    (hK_bdd : IsBounded K) {U : Opens E} (hU_bdd : IsBounded (U : Set E)) {u : E → ℝ} {ε M : ℝ}
    (hε : 0 < ε) (hM : ∀ z ∈ K, u z ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ LipschitzOnWith L.toNNReal (supConvOn K u ε)
      (thickening 1 (closure (U : Set E))) ∧ ∀ n : ℕ, LipschitzOnWith L.toNNReal
        ((shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] supConvOn K u ε)
        (thickening 1 (closure (U : Set E))) := by
  set V₁ := thickening 1 (closure (U : Set E)); set V₂ := thickening 2 (closure (U : Set E))
  obtain ⟨z₀, _⟩ := id hK_ne
  obtain ⟨r₁, hr₁⟩ := (hU_bdd.closure.thickening (δ := 2)).subset_closedBall z₀
  obtain ⟨r₂, hr₂⟩ := hK_bdd.subset_closedBall z₀
  set R : ℝ := max r₁ 0 + max r₂ 0; have hR : 0 ≤ R := by positivity
  have hdist : ∀ x ∈ V₂, ∀ y ∈ K, ‖x - y‖ ≤ R := fun x hx y hy ↦ by
    have hx' : ‖x - z₀‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hr₁ hx
    have hy' : ‖y - z₀‖ ≤ r₂ := by simpa [mem_closedBall, dist_eq_norm] using hr₂ hy
    have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖y - z₀‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - z₀) (y - z₀)
    linarith [le_max_left r₁ 0, le_max_left r₂ 0]
  have hlip₂ := lipschitzOnWith_supConvOn hK_ne hε hM hR hdist
  set L : ℝ := R / ε; have hL : 0 ≤ L := div_nonneg hR hε.le
  refine ⟨L, hL, hlip₂.mono (thickening_mono (by norm_num) _),
    fun n ↦ LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [Real.coe_toNNReal L hL]; have huε_cont := continuous_supConvOn hK_ne hK_bdd hε hM
  have hex := ((shrinkBump E n).hasCompactSupport_normed
    (μ := volume)).convolutionExists_left_of_continuous_right (L := lsmul ℝ ℝ)
    (shrinkBump E n).integrable_normed.locallyIntegrable huε_cont
  rw [Real.dist_eq, ← Real.norm_eq_abs, convolution_def, convolution_def,
    ← integral_sub (hex x₁).integrable (hex x₂).integrable]
  refine (norm_integral_le_of_norm_le
    ((shrinkBump E n).integrable_normed.mul_const (L * dist x₁ x₂))
    (.of_forall fun t ↦ ?_)).trans_eq
    (by rw [integral_mul_const, (shrinkBump E n).integral_normed, one_mul])
  simp only [lsmul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ((shrinkBump E n).nonneg_normed t)]
  by_cases ht : (shrinkBump E n).normed volume t = 0
  · simp [ht]
  · have ht_ball : t ∈ ball (0 : E) ((shrinkBump E n).rOut) := by
      rwa [← (shrinkBump E n).support_normed_eq (μ := volume)]
    have htn : ‖t‖ ≤ 1 := by
      rw [mem_ball, dist_zero_right, shrinkBump, ContDiffBump.rOut_shrinking] at ht_ball
      exact ht_ball.le.trans
        (div_le_self zero_le_one (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    have hmem : ∀ z ∈ V₁, z - t ∈ V₂ := fun z hz ↦ by
      obtain ⟨c, hc, hzc⟩ := mem_thickening_iff.mp hz
      refine mem_thickening_iff.mpr ⟨c, hc, ?_⟩
      have hdz : dist (z - t) z = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith [dist_triangle (z - t) z c, hdz]
    have hd_le := hlip₂.dist_le_mul (x₁ - t) (hmem x₁ hx₁) (x₂ - t) (hmem x₂ hx₂)
    rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm,
      show (x₁ - t) - (x₂ - t) = x₁ - x₂ by abel, ← dist_eq_norm] at hd_le
    exact mul_le_mul_of_nonneg_left hd_le ((shrinkBump E n).nonneg_normed t)

private lemma supConvOn_weak_subsol_integral {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) (hΩ_ne : Ω.Nonempty) {f u : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) {M : ℝ}
    (hM : ∀ z ∈ closure Ω, |u z| ≤ M) (hu_sub : IsPLaplaceSubsolOn p Ω f u) {U : Opens E}
    (hU_bdd : IsBounded (U : Set E)) (hUΩ : closure (U : Set E) ⊆ Ω) {ε δf : ℝ} (hε : 0 < ε)
    (hdisp : ∀ x ∈ closure (U : Set E), ∀ y ∈ closure Ω, ‖x - y‖ ≤ Real.sqrt (4 * ε * M) → y ∈ Ω)
    (hδf : ∀ z₁ ∈ closure Ω, ∀ z₂ ∈ closure Ω,
      ‖z₁ - z₂‖ ≤ Real.sqrt (4 * ε * M) → |f z₁ - f z₂| ≤ δf)
    {pE : ℝ≥0∞} (hpE : pE = ENNReal.ofReal p) [Fact (1 ≤ pE)] :
    ∃ (U₁ : W1p (volume : Measure E) U pE) (L : ℝ), 0 ≤ L ∧
      (∀ᵐ x ∂(volume : Measure E).restrict U, ‖W1p.gradient U₁ x‖ ≤ L) ∧
      W1p.value U₁ =ᵐ[(volume : Measure E).restrict U]
        supConvOn (closure Ω) u ε ∧
      W1p.gradient U₁ =ᵐ[(volume : Measure E).restrict U]
        ∇ (supConvOn (closure Ω) u ε) ∧ ∀ η : W1p0 (volume : Measure E) U pE,
        (∀ᵐ x ∂(volume : Measure E).restrict U,
          0 ≤ W1p.value (η : W1p (volume : Measure E) U pE) x) →
        ∫ x in U, ⟪pLaplaceVec p (W1p.gradient U₁ x),
          W1p.gradient (η : W1p (volume : Measure E) U pE) x⟫_ℝ ≤
          -∫ x in U, (f x - δf) *
            W1p.value (η : W1p (volume : Measure E) U pE) x := by
  have hp_top : pE ≠ ⊤ := hpE ▸ ENNReal.ofReal_ne_top
  have hp_toReal : pE.toReal = p := by rw [hpE, ENNReal.toReal_ofReal (by linarith)]
  have : IsFiniteMeasure ((volume : Measure E).restrict U) :=
    isFiniteMeasure_restrict.2 hU_bdd.measure_lt_top.ne
  set K := closure Ω; have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hK_ne : K.Nonempty := hΩ_ne.closure
  have hM_up : ∀ z ∈ K, u z ≤ M := fun z hz ↦ (abs_le.mp (hM z hz)).2
  set uε := supConvOn K u ε
  have huε_cont : Continuous uε := continuous_supConvOn hK_ne hbdd.closure hε hM_up
  set V := thickening 1 (closure (U : Set E)); have hV_open : IsOpen V := isOpen_thickening
  have hUV : closure (U : Set E) ⊆ V := self_subset_thickening one_pos _
  have hU_sub_V : (U : Set E) ⊆ V := subset_closure.trans hUV
  have hUK : closure (U : Set E) ⊆ K := hUΩ.trans subset_closure
  obtain ⟨L, hL, hlip_uε, hlip_un⟩ :=
    lipschitzOnWith_supConv_and_mollified hK_ne hbdd.closure hU_bdd hε hM_up
  have hloc_lip : LocallyLipschitzOn U uε := fun x _ ↦
    ⟨L.toNNReal, U, self_mem_nhdsWithin, hlip_uε.mono hU_sub_V⟩
  have hweak : HasWeakFDerivOn volume U uε (fderiv ℝ uε) := hloc_lip.hasWeakFDerivOn_fderiv
  have huε_lp : MemLp uε pE (volume.restrict U) :=
    huε_cont.continuousOn.memLp_restrict_of_subset_isCompact hU_bdd.isCompact_closure
      U.isOpen.measurableSet subset_closure pE
  have hfd_lp : MemLp (fderiv ℝ uε) pE (volume.restrict U) :=
    MemLp.of_bound hweak.locallyIntegrableOn_deriv.aestronglyMeasurable L
      ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦
        (norm_fderiv_le_of_lipschitzOn ℝ (hV_open.mem_nhds (hU_sub_V hx)) hlip_uε).trans_eq
          (Real.coe_toNNReal L hL))
  obtain ⟨U₁, hU₁_val, hU₁_grad'⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn huε_lp hfd_lp hweak
  have hU₁_grad : W1p.gradient U₁ =ᵐ[volume.restrict U] ∇ uε :=
    hU₁_grad'.trans (.of_forall fun x ↦ by
      symm; rw [(InnerProductSpace.toDual ℝ E).eq_symm_apply, toDual_gradient])
  have hU₁_gnorm : ∀ᵐ x ∂volume.restrict U, ‖W1p.gradient U₁ x‖ ≤ L := by
    filter_upwards [hU₁_grad, ae_restrict_mem U.isOpen.measurableSet] with x hxg hxU
    rw [hxg]; exact norm_gradient_le_of_lipschitzOn hV_open hL hlip_uε (hU_sub_V hxU)
  refine ⟨U₁, L, hL, hU₁_gnorm, hU₁_val, hU₁_grad, fun η hη_nn ↦ ?_⟩
  set un : ℕ → E → ℝ := fun n ↦ (shrinkBump E n).normed volume ⋆[lsmul ℝ ℝ, volume] uε
  have hun_c2 : ∀ n, ContDiff ℝ 2 (un n) := fun n ↦
    ((shrinkBump E n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (lsmul ℝ ℝ) (shrinkBump E n).contDiff_normed huε_cont.locallyIntegrable
  set w : E → ℝ := fun z ↦ uε z + ‖z‖ ^ 2 / (2 * ε)
  have hw_conv : ConvexOn ℝ univ w := convexOn_supConvOn_add_sq hK_ne hε hM_up
  have hae_alex : ∀ᵐ x ∂volume.restrict U, Tendsto (fun n ↦ ∇ (un n) x) atTop (𝓝 (∇ uε x)) ∧
      ∃ Xx : E →L[ℝ] E, Tendsto (fun n ↦ pLaplaceDiv p (un n) x) atTop
          (𝓝 (pLaplaceJetEval p (∇ uε x) Xx)) ∧ f x - δf ≤ pLaplaceJetEval p (∇ uε x) Xx := by
    filter_upwards [ae_restrict_of_ae (hw_conv.ae_existsUnique_isPositive_isLittleO (μ := volume)),
      ae_restrict_mem U.isOpen.measurableSet] with x halex hxU
    obtain ⟨hw_diff, A, ⟨hA_pos, hw_o⟩, -⟩ := halex (mem_univ x)
    set Q : E → ℝ := fun z ↦ (1 / (2 * ε)) * ‖z‖ ^ 2
    have hQ_fd : HasFDerivAt Q (innerSL ℝ ((1 / ε) • x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / (2 * ε))).congr_fderiv (by
        ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring)
    have hgrad_uε : ∇ uε x = ∇ w x - (1 / ε) • x := by
      have hg : HasGradientAt uε (∇ w x - (1 / ε) • x) x := by
        rw [show uε = fun z ↦ w z - Q z from funext fun z ↦ by dsimp only [w, Q]; ring,
          hasGradientAt_iff_hasFDerivAt, map_sub]
        exact hw_diff.hasGradientAt.hasFDerivAt.sub hQ_fd
      exact hg.gradient
    set Xx : E →L[ℝ] E := A - (1 / ε) • ContinuousLinearMap.id ℝ E
    have hXx_sym : Xx.IsSymmetric := fun v₁ v₂ ↦ by
      have hs : ⟪A v₁, v₂⟫_ℝ = ⟪v₁, A v₂⟫_ℝ := hA_pos.isSymmetric v₁ v₂
      simp [Xx, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs]
    have huε_o : (fun z ↦ uε z - uε x - ⟪∇ uε x, z - x⟫_ℝ - ⟪Xx (z - x), z - x⟫_ℝ / 2) =o[𝓝 x]
        (fun z ↦ ‖z - x‖ ^ 2) := by
      refine hw_o.congr' (.of_forall fun z ↦ ?_) .rfl
      have hsq : ‖z‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
        conv_lhs => rw [show z = x + (z - x) by abel, norm_add_sq_real]
        ring
      have hq : ‖z‖ ^ 2 / (2 * ε) - ‖x‖ ^ 2 / (2 * ε) - ⟪(1 / ε) • x, z - x⟫_ℝ -
          ⟪((1 / ε) • ContinuousLinearMap.id ℝ E) (z - x), z - x⟫_ℝ / 2 = 0 := by
        simp only [smul_apply, id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hε.ne']; linarith
      simp only [uε, w, Xx, hgrad_uε, sub_apply, inner_sub_left] at hq ⊢; linarith
    obtain ⟨ht_grad, ht_hess⟩ := tendsto_gradient_and_hessian_shrinkBump huε_cont hXx_sym huε_o
    have ht_jet : Tendsto (fun n ↦ pLaplaceDiv p (un n) x) atTop
        (𝓝 (pLaplaceJetEval p (∇ uε x) Xx)) := by
      rw [show (fun n ↦ pLaplaceDiv p (un n) x) =
        fun n ↦ pLaplaceJetEval p (∇ (un n) x) (hessianOperator (un n) x) from
        funext fun n ↦ by rw [pLaplaceDiv_def, pLaplaceJetEval_def]]
      exact (continuous_pLaplaceJetEval hp).continuousAt.tendsto.comp (ht_grad.prodMk_nhds ht_hess)
    refine ⟨ht_grad, Xx, ht_jet, ?_⟩
    have hxΩ : x ∈ Ω := hUΩ (subset_closure hxU)
    have hjet_uε : (∇ uε x, Xx) ∈ upperSemijet Ω uε x := by
      rw [mem_upperSemijet_iff]
      refine ⟨hxΩ, hXx_sym, fun η' hη' ↦ nhdsWithin_le_nhds ?_⟩
      filter_upwards [huε_o.bound hη'] with z hz
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hz; linarith [(abs_le.mp hz).2]
    obtain ⟨y, hyK, heq⟩ := exists_mem_eq_supConvOn_of_usc hK_comp hK_ne hu_usc ε x
    have hxy_le := norm_sub_le_sqrt_of_eq_supConvOn hε hM (subset_closure hxΩ) hyK heq
    have hyΩ : y ∈ Ω := hdisp x (subset_closure hxU) y hyK hxy_le
    have hjet_u := (mem_upperSemijet_of_supConvOn hΩ subset_closure hε hM_up hyΩ
      heq hjet_uε).2.1
    have hfy := (isPLaplaceSubsolOn_iff_upperSemijet hp).mp hu_sub y hyΩ (∇ uε x) Xx hjet_u
    linarith [(abs_le.mp (hδf x (subset_closure hxΩ) y hyK hxy_le)).2]
  obtain ⟨Mf, hMf⟩ := hK_comp.exists_bound_of_continuousOn hf
  have hd_nn : 0 ≤ (finrank ℝ E : ℝ) + (p - 2) := add_nonneg (Nat.cast_nonneg _) (by linarith)
  set C₀ : ℝ := ((finrank ℝ E : ℝ) + (p - 2)) * ‖-(1 / ε) • ContinuousLinearMap.id ℝ E‖ *
    L ^ (p - 2)
  set C₁ : ℝ := C₀ + max Mf 0 + |δf|
  have hdiv_lb : ∀ n : ℕ, ∀ x ∈ (U : Set E), -C₀ ≤ pLaplaceDiv p (un n) x := by
    intro n x hxU; have hloew : ∀ v : E, ⟪(-(1 / ε) • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ ≤
        ⟪hessianOperator (un n) x v, v⟫_ℝ := fun v ↦ by
      simpa [neg_apply, smul_apply, id_apply, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] using
        loewner_lower_bound_shrinkBump_of_semiconvex huε_cont hε hw_conv n x v
    have hmono := pLaplaceJetEval_mono_right hp.le (∇ (un n) x) hloew
    have hgn_le := norm_gradient_le_of_lipschitzOn hV_open hL (hlip_un n) (hU_sub_V hxU)
    have habs := (abs_pLaplaceJetEval_le hp (∇ (un n) x)
      (-(1 / ε) • ContinuousLinearMap.id ℝ E)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hgn_le (by linarith))
        (mul_nonneg hd_nn (norm_nonneg _)))
    rw [pLaplaceDiv_def, ← pLaplaceJetEval_def]; linarith [(abs_le.mp habs).1]
  set ηv := W1p.value (η : W1p volume U pE)
  set ηg := W1p.gradient (η : W1p volume U pE)
  have hηv_int : Integrable ηv (volume.restrict U) := (Lp.memLp ηv).integrable Fact.out
  have hηg_int : Integrable ηg (volume.restrict U) := (Lp.memLp ηg).integrable Fact.out
  have hp1 : 1 < p := by linarith
  have ht_lhs : Tendsto (fun n ↦ ∫ x in U, ⟪pLaplaceVec p (∇ (un n) x), ηg x⟫_ℝ)
      atTop (𝓝 (∫ x in U, ⟪pLaplaceVec p (W1p.gradient U₁ x), ηg x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ L ^ (p - 1) * ‖ηg x‖)
      (fun n ↦ ?_) (hηg_int.norm.const_mul _) (fun n ↦ ?_) ?_
    · exact (((continuous_pLaplaceVec hp1).comp
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hun_c2 n).continuous_fderiv (by norm_num)))).aestronglyMeasurable.restrict).inner
            hηg_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU
      refine (norm_inner_le_norm _ _).trans ?_; rw [norm_pLaplaceVec hp1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
        (norm_gradient_le_of_lipschitzOn hV_open hL (hlip_un n) (hU_sub_V hxU)) (by linarith))
        (norm_nonneg _)
    · filter_upwards [hae_alex, hU₁_grad] with x ⟨htg, _⟩ hxg
      rw [hxg]
      exact (((continuous_pLaplaceVec hp1).tendsto _).comp htg).inner tendsto_const_nhds
  set gn : ℕ → E → ℝ := fun n x ↦ (pLaplaceDiv p (un n) x + C₁) * ηv x
  have hgn_int : ∀ n, Integrable (gn n) (volume.restrict U) := fun n ↦
    integrable_continuousOn_mul hU_bdd
      (((continuousOn_pLaplaceDiv hp hV_open (hun_c2 n).contDiffOn).mono hUV).add
        continuousOn_const) hηv_int
  have hgn_nn : ∀ n, 0 ≤ᵐ[volume.restrict U] gn n := fun n ↦ by
    filter_upwards [hη_nn, ae_restrict_mem U.isOpen.measurableSet] with x hηx hxU
    refine mul_nonneg ?_ hηx
    have hlb := hdiv_lb n x hxU; have : 0 ≤ max Mf 0 + |δf| := by positivity
    linarith [show C₁ = C₀ + max Mf 0 + |δf| from rfl]
  have hgn_ibp : ∀ n, ∫ x in U, gn n x =
      (-∫ x in U, ⟪pLaplaceVec p (∇ (un n) x), ηg x⟫_ℝ) +
        C₁ * ∫ x in U, ηv x := fun n ↦ by
    have hibp := integral_inner_pLaplaceVec_gradient_eq_neg (m := volume) hU_bdd
      (p := pE) (by rwa [hp_toReal]) hp_top hV_open hUV (hun_c2 n).contDiffOn η
    rw [hp_toReal] at hibp; have hi1 := integrable_continuousOn_mul hU_bdd
      ((continuousOn_pLaplaceDiv hp hV_open (hun_c2 n).contDiffOn).mono hUV) hηv_int
    have hgn_eq : ∫ x in U, gn n x =
        ∫ x in U, (pLaplaceDiv p (un n) x * ηv x + C₁ * ηv x) :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only [gn]; ring)
    rw [hgn_eq, integral_add hi1 (hηv_int.const_mul C₁), integral_const_mul, hibp, neg_neg]
  set B : ℝ := (-∫ x in U, ⟪pLaplaceVec p (W1p.gradient U₁ x), ηg x⟫_ℝ) +
    C₁ * ∫ x in U, ηv x
  have ht_gn : Tendsto (fun n ↦ ∫ x in U, gn n x) atTop (𝓝 B) := by
    simp_rw [hgn_ibp]; exact ht_lhs.neg.add tendsto_const_nhds
  have hB_nn : 0 ≤ B := ge_of_tendsto' ht_gn fun n ↦ integral_nonneg_of_ae (hgn_nn n)
  set g_lim : E → ℝ := fun x ↦ (f x - δf + C₁) * ηv x
  have hg_lim_int : Integrable g_lim (volume.restrict U) :=
    integrable_continuousOn_mul hU_bdd (((hf.mono hUK).sub continuousOn_const).add
      continuousOn_const) hηv_int
  have hg_lim_nn : 0 ≤ᵐ[volume.restrict U] g_lim := by
    filter_upwards [hη_nn, ae_restrict_mem U.isOpen.measurableSet] with x hηx hxU
    refine mul_nonneg ?_ hηx
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg hd_nn (norm_nonneg _)) (Real.rpow_nonneg hL _)
    have hfx : -Mf ≤ f x := (abs_le.mp (by simpa using hMf x (hUK (subset_closure hxU)))).1
    linarith [show C₁ = C₀ + max Mf 0 + |δf| from rfl, neg_le_neg (le_abs_self δf),
      le_max_left Mf 0]
  have hfatou_pt : ∀ᵐ x ∂volume.restrict U,
      ENNReal.ofReal (g_lim x) ≤ liminf (fun n ↦ ENNReal.ofReal (gn n x)) atTop := by
    filter_upwards [hae_alex, hη_nn] with x ⟨_, Xx, ht_div, hle_f⟩ hηx
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (gn n x)) atTop
        (𝓝 (ENNReal.ofReal ((pLaplaceJetEval p (∇ uε x) Xx + C₁) * ηv x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((ht_div.add tendsto_const_nhds).mul tendsto_const_nhds)
    rw [ht.liminf_eq]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hηx)
  have hfatou : ENNReal.ofReal (∫ x in U, g_lim x) ≤ ENNReal.ofReal B :=
    calc ENNReal.ofReal (∫ x in U, g_lim x)
        = ∫⁻ x in U, ENNReal.ofReal (g_lim x) :=
          ofReal_integral_eq_lintegral_ofReal hg_lim_int hg_lim_nn
      _ ≤ ∫⁻ x in U, liminf (fun n ↦ ENNReal.ofReal (gn n x)) atTop := lintegral_mono_ae hfatou_pt
      _ ≤ liminf (fun n ↦ ∫⁻ x in U, ENNReal.ofReal (gn n x)) atTop :=
          lintegral_liminf_le' fun n ↦ (hgn_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ = ENNReal.ofReal B := by
          simp_rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int _) (hgn_nn _)]
          exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_gn).liminf_eq
  have hreal_le : ∫ x in U, g_lim x ≤ B := (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hfatou
  have hi_f : Integrable (fun x ↦ (f x - δf) * ηv x) (volume.restrict U) :=
    integrable_continuousOn_mul hU_bdd ((hf.mono hUK).sub continuousOn_const) hηv_int
  have hsplit_lim : ∫ x in U, g_lim x = (∫ x in U, (f x - δf) * ηv x) + C₁ * ∫ x in U, ηv x := by
    have hgl_eq : ∫ x in U, g_lim x = ∫ x in U, ((f x - δf) * ηv x + C₁ * ηv x) :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only [g_lim]; ring)
    rw [hgl_eq, integral_add hi_f (hηv_int.const_mul C₁), integral_const_mul]
  linarith [hreal_le, hsplit_lim, show B =
    (-∫ x in U, ⟪pLaplaceVec p (W1p.gradient U₁ x), ηg x⟫_ℝ) +
      C₁ * ∫ x in U, ηv x from rfl]

private lemma exists_sobolev_on_opens [Nontrivial E] {p : ℝ} (hp : 2 < p)
    {pE : ℝ≥0∞} (hpE : pE = ENNReal.ofReal p) [Fact (1 ≤ pE)]
    {U : Opens E} (hU_bdd : IsBounded (U : Set E)) :
    ∃ (q : ℝ≥0) (S₁ : ℝ), p < (q : ℝ) ∧ 0 < S₁ ∧
      ∀ w ∈ w1p0Submodule volume U pE,
        eLpNorm (W1p.value w : E → ℝ) q (volume.restrict U) ≤
          ENNReal.ofReal S₁ * ‖W1p.gradient w‖ₑ := by
  have hp_top : pE ≠ ⊤ := hpE ▸ ENNReal.ofReal_ne_top
  have hp_toReal : pE.toReal = p := by rw [hpE, ENNReal.toReal_ofReal (by linarith only [hp])]
  have hU_fin : (volume : Measure E) U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  obtain ⟨qE, hpqE, S₀, hsob₀⟩ :=
    W1p.exists_forall_eLpNorm_value_le_mul_enorm_gradient_of_measure_ne_top
      (mu := (volume : Measure E)) (Omega := U) hp_top hU_fin
  set q : ℝ≥0 := (min qE (ENNReal.ofReal (p + 1))).toNNReal
  have hq_coe : (q : ℝ≥0∞) = min qE (ENNReal.ofReal (p + 1)) :=
    ENNReal.coe_toNNReal ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hpq : pE < (q : ℝ≥0∞) := by
    rw [hq_coe, lt_min_iff]; refine ⟨hpqE, ?_⟩; rw [hpE]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hp])).mpr (by linarith only [hp])
  have hq : p < (q : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal hp_top ENNReal.coe_ne_top).mpr hpq
    rwa [hp_toReal, ENNReal.coe_toReal] at h
  have hq_pos : (0 : ℝ) < q := by linarith only [hp, hq]
  have hexp_nn : 0 ≤ 1 / (q : ℝ≥0∞).toReal - 1 / qE.toReal := by
    rw [sub_nonneg]; rcases eq_or_ne qE ⊤ with rfl | hqE_top
    · simp [hq_pos.le]
    · exact one_div_le_one_div_of_le (by simpa using hq_pos)
        (ENNReal.toReal_mono hqE_top (hq_coe ▸ min_le_left _ _))
  set S_enn : ℝ≥0∞ := (S₀ : ℝ≥0∞) * ((volume : Measure E) U) ^
    (1 / (q : ℝ≥0∞).toReal - 1 / qE.toReal)
  have hS_fin : S_enn ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_nn hU_fin)
  refine ⟨q, S_enn.toReal + 1, hq, by positivity, fun w hw ↦ ?_⟩
  calc eLpNorm (W1p.value w : E → ℝ) q (volume.restrict U)
      ≤ eLpNorm (W1p.value w : E → ℝ) qE (volume.restrict U) *
          (volume.restrict U) univ ^ (1 / (q : ℝ≥0∞).toReal - 1 / qE.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (hq_coe ▸ min_le_left _ _)
          (zero_le.trans_lt hpq)
    _ ≤ ((S₀ : ℝ≥0∞) * ‖W1p.gradient w‖ₑ) *
          ((volume : Measure E) U) ^ (1 / (q : ℝ≥0∞).toReal - 1 / qE.toReal) := by
        rw [Measure.restrict_apply_univ]
        exact mul_le_mul_of_nonneg_right (hsob₀ w hw) zero_le
    _ = S_enn * ‖W1p.gradient w‖ₑ := by dsimp only [S_enn]; ring
    _ ≤ ENNReal.ofReal (S_enn.toReal + 1) * ‖W1p.gradient w‖ₑ := mul_le_mul_of_nonneg_right
        (by conv_lhs => rw [← ENNReal.ofReal_toReal hS_fin]
            exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
        zero_le

private lemma exists_pos_w1p_diff_stampacchia_le [Nontrivial E]
    [(volume : Measure E).IsOpenPosMeasure]
    {p : ℝ} (hp : 2 < p) {pE : ℝ≥0∞} (hpE : pE = ENNReal.ofReal p) [Fact (1 ≤ pE)]
    {U : Opens E} (hU_bdd : IsBounded (U : Set E)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δf > (0 : ℝ), ∀ {f w_diff : E → ℝ}, ContinuousOn f (closure (U : Set E)) →
      Continuous w_diff → (∀ x ∈ frontier (U : Set E), w_diff x ≤ θ / 2) →
      ∀ {U₁ V₁' : W1p volume U pE} {LU LV : ℝ},
      (∀ᵐ x ∂volume.restrict U, ‖W1p.gradient U₁ x‖ ≤ LU) →
      (∀ᵐ x ∂volume.restrict U, ‖W1p.gradient V₁' x‖ ≤ LV) →
      (W1p.value (U₁ + V₁') =ᵐ[volume.restrict U] w_diff) →
      (∀ η : W1p0 volume U pE,
        (∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value (η : W1p volume U pE) x) →
        ∫ x in U, ⟪pLaplaceVec p (W1p.gradient U₁ x), W1p.gradient (η : W1p volume U pE) x⟫_ℝ ≤
          -∫ x in U, (f x - δf) * W1p.value (η : W1p volume U pE) x) →
      (∀ η : W1p0 volume U pE,
        (∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value (η : W1p volume U pE) x) →
        ∫ x in U, ⟪pLaplaceVec p (W1p.gradient V₁' x), W1p.gradient (η : W1p volume U pE) x⟫_ℝ ≤
          -∫ x in U, ((-f) x - δf) * W1p.value (η : W1p volume U pE) x) →
      ∀ x ∈ (U : Set E), w_diff x ≤ θ := by
  have hp_top : pE ≠ ⊤ := hpE ▸ ENNReal.ofReal_ne_top
  have hp_ne0 : pE ≠ 0 := by rw [hpE, ENNReal.ofReal_ne_zero_iff]; linarith only [hp]
  have hp_toReal : pE.toReal = p := by rw [hpE, ENNReal.toReal_ofReal (by linarith only [hp])]
  have hp1 : 1 < p := by linarith only [hp]
  have hp1_pos : 0 < p - 1 := by linarith only [hp]
  have hU_fin : (volume : Measure E) U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  obtain ⟨q, S₁, hq, hS₁, hsob⟩ := exists_sobolev_on_opens hp hpE hU_bdd
  have hq_pos : (0 : ℝ) < q := by linarith only [hp, hq]
  have hq1 : (1 : ℝ) ≤ q := by linarith only [hp, hq]
  have hqE_ne0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq_pos.ne'
  set α_st : ℝ := (q : ℝ); set β_st : ℝ := ((q : ℝ) - 1) / (p - 1)
  have hβ_gt : 1 < β_st := (one_lt_div hp1_pos).mpr (by linarith only [hp, hq])
  set C_vol : ℝ := ((volume : Measure E).real U + 1) ^ ((β_st - 1) / α_st) *
    2 ^ (β_st / (β_st - 1))
  have hC_vol_pos : 0 < C_vol := by
    have : 0 ≤ (volume : Measure E).real U := measureReal_nonneg; positivity
  set M_st : ℝ := θ / (2 * C_vol); have hM_st_pos : 0 < M_st := div_pos hθ (by positivity)
  obtain ⟨δf, hδf, hM_pow⟩ : ∃ δf > (0 : ℝ), M_st ^ (p - 1) = S₁ ^ p * 2 ^ (p - 1) * (2 * δf) :=
    ⟨M_st ^ (p - 1) / (2 * S₁ ^ p * 2 ^ (p - 1)), by positivity, by field_simp⟩
  refine ⟨δf, hδf, fun {f w_diff} hf hw_cont hbdry {U₁ V₁' LU LV} hU₁_g hV₁'_g hW_val
    hU₁_ineq hV₁'_ineq ↦ ?_⟩
  set W : W1p volume U pE := U₁ + V₁'
  have hW_grad : ⇑(W1p.gradient W) =ᵐ[volume.restrict U]
      ⇑(W1p.gradient U₁) + ⇑(W1p.gradient V₁') :=
    W1p.gradient_add_ae U₁ V₁'
  set k₀ : ℝ := θ / 2; have hk₀_nn : 0 ≤ k₀ := by positivity
  have hW₀_mem : W1p.posPartAbove hp_top hk₀_nn W ∈ w1p0Submodule volume U pE := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top hU_bdd
      (Continuous.max (hw_cont.sub continuous_const) continuous_const :
        Continuous fun x ↦ max (w_diff x - k₀) 0).continuousOn
      (fun x hx ↦ max_eq_right (by linarith only [hbdry x hx])) ?_
    filter_upwards [W1p.value_posPartAbove_ae hp_top hk₀_nn W, hW_val] with x h1 h2; rw [h1, h2]
  set φ_lvl : ℝ → ℝ := fun k ↦ (volume : Measure E).real ((U : Set E) ∩ {x | k < w_diff x})
  have hA_open : ∀ k : ℝ, IsOpen ((U : Set E) ∩ {x | k < w_diff x}) := fun k ↦
    U.isOpen.inter (isOpen_lt continuous_const hw_cont)
  have hφ_nn : ∀ k, k₀ ≤ k → 0 ≤ φ_lvl k := fun _ _ ↦ measureReal_nonneg
  have hφ_anti : AntitoneOn φ_lvl (Ici k₀) := fun k₁ _ k₂ _ hk₁₂ ↦
    measureReal_mono (fun _ ⟨hxU, hx⟩ ↦ ⟨hxU, hk₁₂.trans_lt hx⟩)
      ((measure_mono inter_subset_left).trans_lt hU_bdd.measure_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure E).restrict U) := isFiniteMeasure_restrict.2 hU_fin
  have hrec : ∀ k h, k₀ ≤ k → k < h → φ_lvl h ≤ (M_st / (h - k)) ^ α_st * φ_lvl k ^ β_st := by
    intro k h hk₀k hkh; have hk_nn : 0 ≤ k := hk₀_nn.trans hk₀k
    set Wk := W1p.posPartAbove hp_top hk_nn W
    have hWk_mem := W1p.posPartAbove_mem_w1p0Submodule_of_le hp_top hk₀_nn hk₀k hW₀_mem
    set ηk : W1p0 volume U pE := ⟨Wk, hWk_mem⟩
    set vk := W1p.value Wk; set gk := W1p.gradient Wk
    set Ak : Set E := (U : Set E) ∩ {x | k < w_diff x}
    set Ah : Set E := (U : Set E) ∩ {x | h < w_diff x}
    have hWk_val : ⇑vk =ᵐ[volume.restrict U] fun x ↦ max (w_diff x - k) 0 := by
      filter_upwards [W1p.value_posPartAbove_ae hp_top hk_nn W, hW_val] with x h1 h2; rw [h1, h2]
    have hWk_nn : ∀ᵐ x ∂volume.restrict U, 0 ≤ vk x := hWk_val.mono fun x hx ↦ hx ▸ le_max_right _ _
    have hWk_sob : eLpNorm (vk : E → ℝ) q (volume.restrict U) ≤ ENNReal.ofReal S₁ * ‖gk‖ₑ :=
      hsob Wk hWk_mem
    have hWk_int : Integrable vk (volume.restrict U) := (Lp.memLp vk).integrable Fact.out
    have hWkg_int : Integrable gk (volume.restrict U) := (Lp.memLp gk).integrable Fact.out
    have hrhs_sum : (-∫ x in U, (f x - δf) * vk x) + (-∫ x in U, ((-f) x - δf) * vk x) =
        (2 * δf) * ∫ x in U, vk x := by
      have hi1 := integrable_continuousOn_mul hU_bdd (hf.sub (continuousOn_const (c := δf))) hWk_int
      have hi2 := integrable_continuousOn_mul hU_bdd
        (hf.neg.sub (continuousOn_const (c := δf))) hWk_int
      have hsum := integral_add hi1 hi2; simp only [Pi.sub_apply] at hsum
      have hpt : ∫ x in U, ((f x - δf) * vk x + ((-f) x - δf) * vk x) =
          -(2 * δf) * ∫ x in U, vk x := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; ring)
      linarith only [hsum, hpt]
    have hWk_grad_ae : ⇑gk =ᵐ[volume.restrict U]
        Ak.indicator (⇑(W1p.gradient U₁) - -⇑(W1p.gradient V₁')) := by
      filter_upwards [W1p.gradient_posPartAbove_ae hp_top hk_nn W, hW_val, hW_grad,
        ae_restrict_mem U.isOpen.measurableSet] with x hg hv hgr hxU
      rw [hg]; have hmem : x ∈ {z | k < W1p.value W z} ↔ x ∈ Ak := by
        change k < W1p.value W x ↔ x ∈ (U : Set E) ∧ k < w_diff x; simp only [hv, hxU, true_and]
      by_cases hxA : x ∈ Ak
      · rw [indicator_of_mem (hmem.mpr hxA), indicator_of_mem hxA, hgr]
        simp [Pi.add_apply, Pi.sub_apply]
      · rw [indicator_of_notMem (mt hmem.mp hxA), indicator_of_notMem hxA]
    have hi_flux : ∀ (G : Lp E pE (volume.restrict U)) (LG : ℝ),
        (∀ᵐ x ∂volume.restrict U, ‖G x‖ ≤ LG) →
        Integrable (fun x ↦ ⟪pLaplaceVec p (G x), gk x⟫_ℝ) (volume.restrict U) := fun G LG hLG ↦
      (hWkg_int.norm.const_mul (LG ^ (p - 1))).mono'
        (((continuous_pLaplaceVec hp1).comp_aestronglyMeasurable
          (Lp.memLp G).aestronglyMeasurable).inner hWkg_int.aestronglyMeasurable)
        (hLG.mono fun x hx ↦ (norm_inner_le_norm _ _).trans (by
          rw [norm_pLaplaceVec hp1]; exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hx hp1_pos.le) (norm_nonneg _)))
    have henergy : 2 ^ (1 - p) * ‖gk‖ ^ p ≤ (2 * δf) * ∫ x in U, vk x := by
      have hp_int : ∫ x in U, ‖gk x‖ ^ p = ‖gk‖ ^ p := by
        have he := (Lp.memLp gk).eLpNorm_eq_integral_rpow_norm hp_ne0 hp_top
        have hnn : 0 ≤ ∫ x in U, ‖gk x‖ ^ p :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        rw [Lp.norm_def, he, hp_toReal, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
          ← Real.rpow_mul hnn, inv_mul_cancel₀ (by linarith only [hp]), Real.rpow_one]
      rw [← hp_int, ← integral_const_mul]
      have hi_lhs : Integrable (fun x ↦ 2 ^ (1 - p) * ‖gk x‖ ^ p) (volume.restrict U) := by
        have hm := ((Lp.memLp gk).norm_rpow hp_ne0 hp_top).integrable le_rfl
        rw [hp_toReal] at hm; exact hm.const_mul _
      have hiU := hi_flux _ LU hU₁_g; have hiV := hi_flux _ LV hV₁'_g
      refine (integral_mono_ae hi_lhs (hiU.add hiV) ?_).trans
        ((integral_add hiU hiV).trans_le ((add_le_add (hU₁_ineq ηk hWk_nn)
          (hV₁'_ineq ηk hWk_nn)).trans_eq hrhs_sum))
      filter_upwards [hWk_grad_ae] with x hxg; dsimp only [Pi.add_apply]; rw [hxg]
      by_cases hxA : x ∈ Ak
      · rw [indicator_of_mem hxA]; simp only [Pi.sub_apply, Pi.neg_apply]
        have htl := two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub hp.le
          (W1p.gradient U₁ x) (-W1p.gradient V₁' x)
        simp_rw [pLaplaceVec_neg, sub_neg_eq_add, inner_add_left] at htl ⊢; exact htl
      · rw [indicator_of_notMem hxA, norm_zero, Real.zero_rpow (by positivity), mul_zero,
          inner_zero_right, inner_zero_right, add_zero]
    have hint_Ak : ∫ x in U, vk x ≤ S₁ * ‖gk‖ * φ_lvl k ^ (1 - 1 / (q : ℝ)) := by
      have hind_eq : ∫ x in U, vk x = ∫ x, vk x ∂volume.restrict Ak := by
        have hae : (vk : E → ℝ) =ᵐ[volume.restrict U] Ak.indicator vk := by
          filter_upwards [hWk_val, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
          by_cases hxA : x ∈ Ak
          · rw [indicator_of_mem hxA]
          · have hle : w_diff x ≤ k := not_lt.mp fun hgt ↦ hxA ⟨hxU, hgt⟩
            rw [indicator_of_notMem hxA, hx, max_eq_right (by linarith only [hle])]
        rw [integral_congr_ae hae, integral_indicator (hA_open k).measurableSet,
          Measure.restrict_restrict (hA_open k).measurableSet,
          inter_eq_self_of_subset_left inter_subset_left]
      rw [hind_eq]
      have hAk_le : (volume : Measure E).restrict Ak ≤ (volume : Measure E).restrict U :=
        Measure.restrict_mono inter_subset_left le_rfl
      have hWk_Ak_int := hWk_int.mono_measure hAk_le; have hWk_Ak_nn := ae_mono hAk_le hWk_nn
      have hAk_fin : (volume : Measure E) Ak ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt
        hU_bdd.measure_lt_top).ne
      have henn : ENNReal.ofReal (∫ x, vk x ∂volume.restrict Ak) ≤
          (ENNReal.ofReal S₁ * ‖gk‖ₑ) * ((volume : Measure E) Ak) ^ (1 - 1 / (q : ℝ)) :=
        calc ENNReal.ofReal (∫ x, vk x ∂volume.restrict Ak)
            = ∫⁻ x, ENNReal.ofReal (vk x) ∂volume.restrict Ak :=
              ofReal_integral_eq_lintegral_ofReal hWk_Ak_int hWk_Ak_nn
          _ ≤ ∫⁻ x, ‖vk x‖ₑ ∂volume.restrict Ak := lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _
          _ = eLpNorm (vk : E → ℝ) 1 (volume.restrict Ak) :=
              (eLpNorm_one_eq_lintegral_eNorm hWk_Ak_int.aestronglyMeasurable).symm
          _ ≤ eLpNorm (vk : E → ℝ) q (volume.restrict Ak) *
                (volume.restrict Ak) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (q : ℝ≥0∞).toReal) :=
              eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (by exact_mod_cast hq1) zero_lt_one
          _ ≤ (ENNReal.ofReal S₁ * ‖gk‖ₑ) * ((volume : Measure E) Ak) ^ (1 - 1 / (q : ℝ)) := by
              rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, ENNReal.coe_toReal]
              exact mul_le_mul_of_nonneg_right
                ((eLpNorm_mono_measure _ hAk_le).trans hWk_sob) zero_le
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg, div_le_one hq_pos]; exact hq1) hAk_fin))
        henn
      rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hWk_Ak_nn), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hS₁.le, toReal_eNorm, ← ENNReal.toReal_rpow]
        at htr
    have hgrad_p1 : ‖gk‖ ^ (p - 1) ≤
        (2 ^ (p - 1) * (2 * δf) * S₁) * φ_lvl k ^ (1 - 1 / (q : ℝ)) := by
      rcases (norm_nonneg gk).eq_or_lt with h0 | hgn_pos
      · rw [← h0, Real.zero_rpow hp1_pos.ne']
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hφ_nn k hk₀k) _)
      · have hcomb := henergy.trans (mul_le_mul_of_nonneg_left hint_Ak (by positivity))
        have hpow_split : ‖gk‖ ^ p = ‖gk‖ ^ (p - 1) * ‖gk‖ := by
          rw [← Real.rpow_add_one hgn_pos.ne']; congr 1; ring
        have h2_inv : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1) = 1 := by
          rw [← Real.rpow_add two_pos, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
        have hmul_c : 2 ^ (1 - p) * ‖gk‖ ^ (p - 1) ≤ (2 * δf) * S₁ * φ_lvl k ^ (1 - 1 / (q : ℝ)) :=
          le_of_mul_le_mul_right (by linear_combination hcomb - 2 ^ (1 - p) * hpow_split) hgn_pos
        have hmul2 := mul_le_mul_of_nonneg_left hmul_c (Real.rpow_nonneg zero_le_two (p - 1))
        have h2_cancel : (2 : ℝ) ^ (p - 1) * (2 ^ (1 - p) * ‖gk‖ ^ (p - 1)) = ‖gk‖ ^ (p - 1) := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (p - 1)), h2_inv, one_mul]
        linarith only [hmul2, h2_cancel]
    have hcheb : (h - k) * φ_lvl h ^ (1 / (q : ℝ)) ≤ S₁ * ‖gk‖ := by
      have hAh_le : (volume : Measure E).restrict Ah ≤ (volume : Measure E).restrict U :=
        Measure.restrict_mono inter_subset_left le_rfl
      have henn : ENNReal.ofReal (h - k) * ((volume : Measure E) Ah) ^ (1 / (q : ℝ)) ≤
          ENNReal.ofReal S₁ * ‖gk‖ₑ := by
        have hc := eLpNorm_const' (h - k) hqE_ne0 ENNReal.coe_ne_top (μ := volume.restrict Ah)
        rw [Real.eNorm_eq_ofReal (sub_pos.mpr hkh).le, Measure.restrict_apply_univ,
          ENNReal.coe_toReal] at hc; rw [← hc]
        have hle_ae : ∀ᵐ x ∂volume.restrict Ah, ‖h - k‖ ≤ ‖vk x‖ := by
          filter_upwards [ae_mono hAh_le hWk_val,
            ae_restrict_mem (hA_open h).measurableSet] with x hval ⟨_, hxh⟩
          rw [hval, Real.norm_of_nonneg (sub_pos.mpr hkh).le,
            Real.norm_of_nonneg (le_max_right _ _)]
          exact le_max_of_le_left (by linarith only [show h < w_diff x from hxh])
        exact (eLpNorm_mono_ae aestronglyMeasurable_const hle_ae).trans
          ((eLpNorm_mono_measure _ hAh_le).trans hWk_sob)
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) henn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hkh).le,
        ENNReal.toReal_ofReal hS₁.le, toReal_eNorm, ← ENNReal.toReal_rpow] at htr
    have hhk_pos : 0 < h - k := sub_pos.mpr hkh
    have hφh_nn : 0 ≤ φ_lvl h := hφ_nn h (hk₀k.trans hkh.le)
    have hφk_nn : 0 ≤ φ_lvl k := hφ_nn k hk₀k
    have hstep1 : φ_lvl h ^ ((p - 1) / (q : ℝ)) ≤
        (M_st / (h - k)) ^ (p - 1) * φ_lvl k ^ (1 - 1 / (q : ℝ)) := by
      have hr1 := Real.rpow_le_rpow (by positivity) hcheb hp1_pos.le
      rw [Real.mul_rpow hhk_pos.le (by positivity), Real.mul_rpow hS₁.le (norm_nonneg _),
        ← Real.rpow_mul hφh_nn, one_div_mul_eq_div] at hr1
      have hr2 : S₁ ^ (p - 1) * ‖gk‖ ^ (p - 1) ≤ M_st ^ (p - 1) * φ_lvl k ^ (1 - 1 / (q : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hgrad_p1 (Real.rpow_nonneg hS₁.le (p - 1))
        have hSp : S₁ ^ (p - 1) * S₁ = S₁ ^ p := by
          rw [← Real.rpow_add_one hS₁.ne']; congr 1; ring
        have hS_pow : S₁ ^ (p - 1) * (2 ^ (p - 1) * (2 * δf) * S₁) = M_st ^ (p - 1) := by
          rw [hM_pow]; linear_combination 2 ^ (p - 1) * (2 * δf) * hSp
        linear_combination hm + φ_lvl k ^ (1 - 1 / (q : ℝ)) * hS_pow
      rw [Real.div_rpow hM_st_pos.le hhk_pos.le, div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hhk_pos _)]
      linarith only [hr1, hr2]
    have hstep2 := Real.rpow_le_rpow (by positivity) hstep1 (div_nonneg hq_pos.le hp1_pos.le)
    rw [← Real.rpow_mul hφh_nn, div_mul_div_cancel₀ hq_pos.ne', div_self hp1_pos.ne',
      Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (div_nonneg hM_st_pos.le hhk_pos.le), mul_div_cancel₀ _ hp1_pos.ne',
      ← Real.rpow_mul hφk_nn, show (1 - 1 / (q : ℝ)) * ((q : ℝ) / (p - 1)) = β_st by
        change (1 - 1 / (q : ℝ)) * ((q : ℝ) / (p - 1)) = ((q : ℝ) - 1) / (p - 1)
        rw [← mul_div_assoc, one_div, sub_mul, one_mul, inv_mul_cancel₀ hq_pos.ne']] at hstep2
    exact hstep2
  have hstamp := apply_add_eq_zero_of_le_div_sub_rpow_mul_rpow
    hM_st_pos hq_pos hβ_gt hφ_nn hφ_anti hrec
  set d_st : ℝ := M_st * φ_lvl k₀ ^ ((β_st - 1) / α_st) * 2 ^ (β_st / (β_st - 1))
  have hd_le : d_st ≤ θ / 2 := by
    have hφ_le : φ_lvl k₀ ≤ (volume : Measure E).real U + 1 := by
      have hm : φ_lvl k₀ ≤ (volume : Measure E).real U := measureReal_mono inter_subset_left hU_fin
      linarith only [hm]
    calc d_st = M_st * (φ_lvl k₀ ^ ((β_st - 1) / α_st) * 2 ^ (β_st / (β_st - 1))) := by
          dsimp only [d_st]; ring
      _ ≤ M_st * C_vol := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hφ_nn k₀ le_rfl) hφ_le
            (div_nonneg (by linarith only [hβ_gt]) hq_pos.le)) (by positivity)) hM_st_pos.le
      _ = θ / 2 := by change (θ / (2 * C_vol)) * C_vol = θ / 2; field_simp [hC_vol_pos.ne']
  have hA_fin : (volume : Measure E) ((U : Set E) ∩ {x | k₀ + d_st < w_diff x}) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hU_bdd.measure_lt_top).ne
  have hA_empty : (U : Set E) ∩ {x | k₀ + d_st < w_diff x} = ∅ :=
    ((hA_open _).measure_eq_zero_iff (μ := (volume : Measure E))).mp
      ((measureReal_eq_zero_iff hA_fin).mp hstamp)
  intro x hxU
  have hx_le : w_diff x ≤ k₀ + d_st := not_lt.mp fun hgt ↦
    eq_empty_iff_forall_notMem.mp hA_empty x ⟨hxU, hgt⟩
  linarith only [hx_le, hd_le, show k₀ = θ / 2 from rfl]

end SupConvWeakSubsol

/-! ### Section 3: Comparison Principle and Dirichlet Uniqueness -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_open_thickening_and_frontier_bound {Ω : Set E} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) {u v : E → ℝ} (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω)) {M : ℝ}
    (hMu : ∀ z ∈ closure Ω, |u z| ≤ M) (hMv : ∀ z ∈ closure Ω, |v z| ≤ M)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) {x_star : E} (hx_in : x_star ∈ Ω)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ (U : Opens E) (δ r_min : ℝ), 0 < δ ∧ 0 < r_min ∧ x_star ∈ (U : Set E) ∧
      IsBounded (U : Set E) ∧ (∀ x ∈ closure (U : Set E), ∀ y : E, ‖x - y‖ ≤ δ → y ∈ Ω) ∧
      ∀ ε : ℝ, 0 < ε → Real.sqrt (4 * ε * M) < r_min → ∀ x ∈ frontier (U : Set E),
          supConvOn (closure Ω) u ε x - infConvOn (closure Ω) v ε x ≤ θ / 2 := by
  set K := closure Ω; have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hK_ne : K.Nonempty := ⟨x_star, subset_closure hx_in⟩
  set K₁ : Set E := K ∩ (fun z ↦ u z + -v z) ⁻¹' Ici (θ / 4)
  have hK₁_sub : K₁ ⊆ Ω := fun z ⟨hzK, hz_ge⟩ ↦ by
    by_contra hz_not; have hzf : z ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hzK, hz_not⟩
    change θ / 4 ≤ u z + -v z at hz_ge; linarith [hbdry z hzf]
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := (((hu_usc.add hv_lsc.neg).isCompact_inter_preimage_Ici hK_comp
    _).union isCompact_singleton).exists_cthickening_subset_open hΩ
      (union_subset hK₁_sub (singleton_subset_iff.mpr hx_in))
  set δ : ℝ := δ₂ / 2; have hδ_pos : 0 < δ := half_pos hδ₂_pos
  set U : Opens E := ⟨thickening δ (K₁ ∪ {x_star}), isOpen_thickening⟩
  have hU_disp : ∀ x ∈ closure (U : Set E), ∀ y : E, ‖x - y‖ ≤ δ → y ∈ Ω := fun x hx y hxy ↦ by
    have hx_ct := mem_cthickening_iff.mp
      (closure_minimal (thickening_subset_cthickening δ _) isClosed_cthickening hx)
    refine hδ₂_sub (mem_cthickening_iff.mpr ?_)
    calc infEDist y (K₁ ∪ {x_star}) ≤ infEDist x (K₁ ∪ {x_star}) + edist y x :=
          infEDist_le_infEDist_add_edist
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hx_ct (by
          rw [edist_comm, edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hxy)
      _ = ENNReal.ofReal δ₂ := by
          rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]; congr 1; change δ₂ / 2 + δ₂ / 2 = δ₂; ring
  have hUΩ : closure (U : Set E) ⊆ Ω := fun x hx ↦ hU_disp x hx x (by simp [hδ_pos.le])
  set C_out : Set E := K \ (U : Set E)
  have hC_lt : ∀ z ∈ C_out, u z - v z < θ / 4 := fun z ⟨hzK, hzU⟩ ↦ by
    by_contra hge; exact hzU ((subset_union_left.trans (self_subset_thickening hδ_pos _))
      ⟨hzK, show θ / 4 ≤ u z + -v z by linarith [not_lt.mp hge]⟩)
  have hlocal : ∀ z : E, ∃ r > (0 : ℝ), z ∈ C_out → ∀ y ∈ K, dist y z < 2 * r →
      u y < u z + θ / 8 ∧ v z - θ / 8 < v y := fun z ↦ by
    by_cases hz : z ∈ C_out
    · obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhdsWithin_iff.mp
        (hu_usc z hz.1 (u z + θ / 8) (by linarith))
      obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhdsWithin_iff.mp
        (hv_lsc z hz.1 (v z - θ / 8) (by linarith))
      exact ⟨min r₁ r₂ / 2, by positivity, fun _ y hyK hdy ↦
        ⟨h₁ ⟨mem_ball.mpr (by linarith [min_le_left r₁ r₂]), hyK⟩,
          h₂ ⟨mem_ball.mpr (by linarith [min_le_right r₁ r₂]), hyK⟩⟩⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hz h)⟩
  choose r_fn hr_pos hr_spec using hlocal
  obtain ⟨t_fin, ht_sub, ht_cov⟩ := (hK_comp.diff U.isOpen).elim_nhds_subcover
    (fun z ↦ ball z (r_fn z)) fun z _ ↦ ball_mem_nhds z (hr_pos z)
  set r_min : ℝ := if ht : t_fin.Nonempty then t_fin.inf' ht r_fn else 1
  have hr_min_pos : 0 < r_min := by
    dsimp only [r_min]; split_ifs with ht
    · exact (Finset.lt_inf'_iff ht).mpr fun z _ ↦ hr_pos z
    · exact zero_lt_one
  refine ⟨U, δ, r_min, hδ_pos, hr_min_pos, self_subset_thickening hδ_pos _ (Or.inr rfl),
    hbdd.subset (subset_closure.trans hUΩ), hU_disp, fun ε hε hrm x hxf ↦ ?_⟩
  have hxC : x ∈ C_out :=
    ⟨(hUΩ.trans subset_closure) hxf.1, fun hxU ↦ hxf.2 (U.isOpen.interior_eq.symm ▸ hxU)⟩
  obtain ⟨z, hz_mem, hxz⟩ := mem_iUnion₂.mp (ht_cov hxC)
  have hr_le : r_min ≤ r_fn z := by
    dsimp only [r_min]; split_ifs with ht
    · exact Finset.inf'_le _ hz_mem
    · exact False.elim (ht ⟨z, hz_mem⟩)
  have hdy : ∀ y : E, ‖x - y‖ ≤ r_min → dist y z < 2 * r_fn z := fun y hy ↦ by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = ‖x - y‖ + dist x z := by rw [dist_comm y x, dist_eq_norm]
      _ < r_fn z + r_fn z := add_lt_add_of_le_of_lt (hy.trans hr_le) (mem_ball.mp hxz)
      _ = 2 * r_fn z := (two_mul _).symm
  obtain ⟨y₁, hy₁K, hy₁_eq⟩ := exists_mem_eq_supConvOn_of_usc hK_comp hK_ne hu_usc ε x
  obtain ⟨y₂, hy₂K, hy₂_eq⟩ := exists_mem_eq_supConvOn_of_usc hK_comp hK_ne hv_lsc.neg ε x
  have hd₁ := (norm_sub_le_sqrt_of_eq_supConvOn hε hMu hxC.1 hy₁K hy₁_eq).trans hrm.le
  have hd₂ := (norm_sub_le_sqrt_of_eq_supConvOn hε (fun w hw ↦ by simpa using hMv w hw)
    hxC.1 hy₂K hy₂_eq).trans hrm.le
  have hvε_eq : infConvOn K v ε x = v y₂ + ‖x - y₂‖ ^ 2 / (2 * ε) := by
    rw [infConvOn_def, hy₂_eq]; simp only [Pi.neg_apply]; ring
  have hq1 : 0 ≤ ‖x - y₁‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  have hq2 : 0 ≤ ‖x - y₂‖ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [(hr_spec z (ht_sub z hz_mem) y₁ hy₁K (hdy y₁ hd₁)).1,
    (hr_spec z (ht_sub z hz_mem) y₂ hy₂K (hdy y₂ hd₂)).2, hC_lt z (ht_sub z hz_mem)]

/-- **Viscosity comparison principle for the inhomogeneous $p$-Laplace equation** ($2 < p < \infty$)
on bounded open subsets of a nontrivial finite-dimensional real inner product space: if $f$ is
continuous on $\overline{\Omega}$, $u$ is a bounded-below upper semicontinuous viscosity subsolution
of $\Delta_p u = f$ on $\Omega$, $v$ is a bounded-above lower semicontinuous viscosity supersolution
of $\Delta_p v = f$ on $\Omega$, and $u \le v$ on $\partial\Omega$, then $u \le v$ on
$\overline{\Omega}$. -/
theorem pLaplace_comparison [Nontrivial E] {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) {f u v : E → ℝ}
    (hf : ContinuousOn f (closure Ω))
    (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_bdd : BddBelow (u '' closure Ω))
    (hv_bdd : BddAbove (v '' closure Ω))
    (hu_sub : IsPLaplaceSubsolOn p Ω f u)
    (hv_sup : IsPLaplaceSupersolOn p Ω f v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  set K := closure Ω
  have hK_comp : IsCompact K := hbdd.isCompact_closure; have hK_ne : K.Nonempty := hΩ_ne.closure
  obtain ⟨au, hau⟩ := hu_bdd; obtain ⟨bu, hbu⟩ := hu_usc.bddAbove_of_isCompact hK_comp
  obtain ⟨av, hav⟩ := hv_lsc.bddBelow_of_isCompact hK_comp; obtain ⟨bv, hbv⟩ := hv_bdd
  set M : ℝ := |au| + |bu| + |av| + |bv| + 1; have hM_pos : 0 < M := by positivity
  have hMu : ∀ z ∈ K, |u z| ≤ M := fun z hz ↦ abs_le.mpr
    ⟨by linarith [hau ⟨z, hz, rfl⟩, neg_abs_le au, abs_nonneg bu, abs_nonneg av, abs_nonneg bv],
     by linarith [hbu ⟨z, hz, rfl⟩, le_abs_self bu, abs_nonneg au, abs_nonneg av, abs_nonneg bv]⟩
  have hMv : ∀ z ∈ K, |v z| ≤ M := fun z hz ↦ abs_le.mpr
    ⟨by linarith [hav ⟨z, hz, rfl⟩, neg_abs_le av, abs_nonneg au, abs_nonneg bu, abs_nonneg bv],
     by linarith [hbv ⟨z, hz, rfl⟩, le_abs_self bv, abs_nonneg au, abs_nonneg bu, abs_nonneg av]⟩
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pE) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
  intro x_star hx_star; by_cases hx_in : x_star ∈ Ω
  · refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
    obtain ⟨U, δ, r_min, hδ_pos, hr_min_pos, hx_star_U, hU_bdd, hU_disp, hbdry_U⟩ :=
      exists_open_thickening_and_frontier_bound hΩ hbdd hu_usc hv_lsc hMu hMv hbdry hx_in hθ
    have hUΩ : closure (U : Set E) ⊆ Ω := fun x hx ↦ hU_disp x hx x (by simp [hδ_pos.le])
    obtain ⟨δf, hδf_pos, hstamp⟩ := exists_pos_w1p_diff_stampacchia_le (pE := pE) hp rfl hU_bdd hθ
    obtain ⟨r_f, hr_f_pos, hr_f_spec⟩ :=
      Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hf) δf hδf_pos
    set r_all : ℝ := min δ (min r_min r_f); have hr_all_pos : 0 < r_all := by positivity
    set ε : ℝ := r_all ^ 2 / (8 * M); have hε_pos : 0 < ε := by positivity
    have hsqrt_lt : Real.sqrt (4 * ε * M) < r_all := by
      have heq : 4 * ε * M = r_all ^ 2 / 2 := by
        change 4 * (r_all ^ 2 / (8 * M)) * M = r_all ^ 2 / 2; field_simp [hM_pos.ne']; ring
      rw [heq, Real.sqrt_lt' hr_all_pos]; nlinarith [sq_pos_of_pos hr_all_pos]
    have hdisp : ∀ x ∈ closure (U : Set E), ∀ y ∈ K,
        ‖x - y‖ ≤ Real.sqrt (4 * ε * M) → y ∈ Ω := fun x hx y _ hxy ↦
      hU_disp x hx y (hxy.trans (hsqrt_lt.le.trans (min_le_left _ _)))
    have hmod_f : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖z₁ - z₂‖ ≤ Real.sqrt (4 * ε * M) → |f z₁ - f z₂| ≤ δf :=
      fun z₁ hz₁ z₂ hz₂ hz ↦ (hr_f_spec z₁ hz₁ z₂ hz₂ (by
        rw [dist_eq_norm]
        exact hz.trans_lt (hsqrt_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).le
    obtain ⟨U₁, LU, _, hU₁_g, hU₁_val, _, hU₁_ineq⟩ :=
      supConvOn_weak_subsol_integral hp hΩ hbdd hΩ_ne hf hu_usc hMu hu_sub hU_bdd hUΩ hε_pos
        hdisp hmod_f rfl
    obtain ⟨V₁', LV, _, hV₁'_g, hV₁'_val, _, hV₁'_ineq⟩ :=
      supConvOn_weak_subsol_integral hp hΩ hbdd hΩ_ne hf.neg hv_lsc.neg
        (fun z hz ↦ by simpa using hMv z hz)
        ((isPLaplaceSupersolOn_iff_subsol_neg (p := p)).mp hv_sup) hU_bdd hUΩ hε_pos hdisp
        (fun z₁ hz₁ z₂ hz₂ hz ↦ by
          rw [show (-f) z₁ - (-f) z₂ = -(f z₁ - f z₂) by simp [Pi.neg_apply]; ring, abs_neg]
          exact hmod_f z₁ hz₁ z₂ hz₂ hz) rfl
    have hW_val : W1p.value (U₁ + V₁') =ᵐ[volume.restrict U]
        fun x ↦ supConvOn K u ε x - infConvOn K v ε x := by
      filter_upwards [W1p.value_add_ae U₁ V₁', hU₁_val, hV₁'_val] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, infConvOn_def]; ring
    have hw_le := hstamp (hf.mono (hUΩ.trans subset_closure))
      ((continuous_supConvOn hK_ne hbdd.closure hε_pos (fun z hz ↦ (abs_le.mp (hMu z hz)).2)).sub
        (continuous_infConvOn hK_ne hbdd.closure hε_pos (fun z hz ↦ (abs_le.mp (hMv z hz)).1)))
      (hbdry_U ε hε_pos (hsqrt_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      hU₁_g hV₁'_g hW_val hU₁_ineq hV₁'_ineq x_star hx_star_U
    simp only [Pi.sub_apply] at hw_le
    linarith [le_supConvOn hε_pos (fun z hz ↦ (abs_le.mp (hMu z hz)).2) hx_star,
      infConvOn_le hε_pos (fun z hz ↦ (abs_le.mp (hMv z hz)).1) hx_star]
  · exact hbdry x_star (by rw [hΩ.frontier_eq]; exact ⟨hx_star, hx_in⟩)

/-- **Comparison principle for continuous viscosity sub- and supersolutions** of $\Delta_p u = f$
($2 < p < \infty$) on bounded open sets. -/
theorem pLaplace_comparison_of_continuousOn [Nontrivial E] {p : ℝ} (hp : 2 < p) {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f u v : E → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω)) (hu_sub : IsPLaplaceSubsolOn p Ω f u)
    (hv_sup : IsPLaplaceSupersolOn p Ω f v) (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  pLaplace_comparison hp hΩ hbdd hf hu.upperSemicontinuousOn hv.lowerSemicontinuousOn
    (hbdd.isCompact_closure.bddBelow_image hu) (hbdd.isCompact_closure.bddAbove_image hv)
    hu_sub hv_sup hbdry

/-- **Dirichlet uniqueness for continuous viscosity solutions** of $\Delta_p u = f$
($2 < p < \infty$) on bounded open sets. -/
theorem pLaplace_dirichlet_unique [Nontrivial E] {p : ℝ} (hp : 2 < p) {Ω : Set E}
    (hΩ : IsOpen Ω) (hbdd : IsBounded Ω) {f u v : E → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω)) (hu_sol : IsPLaplaceSolOn p Ω f u)
    (hv_sol : IsPLaplaceSolOn p Ω f v) (hbdry : EqOn u v (frontier Ω)) :
    EqOn u v (closure Ω) := fun x hx ↦
  le_antisymm
    (pLaplace_comparison_of_continuousOn hp hΩ hbdd hf hu hv hu_sol.subsol hv_sol.supersol
      (fun _ hz ↦ (hbdry hz).le) x hx)
    (pLaplace_comparison_of_continuousOn hp hΩ hbdd hf hv hu hv_sol.subsol hu_sol.supersol
      (fun _ hz ↦ (hbdry hz).symm.le) x hx)

/-! ### Section 4: Non-`C²` Radial Viscosity Solution and Sharpness -/

/-- **Explicit non-$C^2$ radial power viscosity solution**: for $2 < p < \infty$, the profile
$u(x) = \|x\|^{p / (p - 1)}$ (which is $C^1$ but not $C^2$ at $0$ since $1 < p / (p - 1) < 2$) is
a viscosity solution of $\Delta_p u = (p / (p - 1))^{p - 1} \dim_{\mathbb{R}} E$ on every open set
$\Omega \subseteq E$. -/
theorem isPLaplaceSolOn_radial_rpow [Nontrivial E] {p : ℝ} (hp : 2 < p) {Ω : Set E}
    (hΩ : IsOpen Ω) :
    IsPLaplaceSolOn p Ω (fun _ ↦ (p / (p - 1)) ^ (p - 1) * (finrank ℝ E : ℝ))
      (fun x ↦ ‖x‖ ^ (p / (p - 1))) := by
  set α : ℝ := p / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hα1 : 1 < α := (one_lt_div hp1).mpr (by linarith)
  have hα_pos : 0 < α := zero_lt_one.trans hα1
  have hα2 : α < 2 := (div_lt_iff₀ hp1).mpr (by linarith)
  set ur : E → ℝ := fun x ↦ ‖x‖ ^ α
  have hur_c2 : ∀ x ≠ (0 : E), ContDiffAt ℝ 2 ur x := fun x hx ↦
    ((Real.contDiffAt_rpow_const_of_ne (n := 2) (p := α / 2)
      (pow_pos (norm_pos_iff.mpr hx) 2).ne').comp x
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt).congr_of_eventuallyEq
      (.of_forall fun y ↦ by
        dsimp only [ur, Function.comp_apply]
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; congr 1; push_cast; ring)
  have hflux : ∀ y : E, pLaplaceVec p (∇ ur y) = α ^ (p - 1) • y := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · have h0 : HasFDerivAt ur (0 : E →L[ℝ] ℝ) 0 := by simpa using hasFDerivAt_norm_rpow (0 : E) hα1
      rw [show ∇ ur 0 = 0 by rw [gradient, h0.fderiv, map_zero],
        pLaplaceVec_zero (E := E) p, smul_zero]
    · have hfd : HasFDerivAt ur ((α * ‖y‖ ^ (α - 2)) • innerSL ℝ y) y :=
        hasFDerivAt_norm_rpow_of_ne α hy
      have hgr : ∇ ur y = (α * ‖y‖ ^ (α - 2)) • y := by
        rw [gradient, hfd.fderiv]; apply (InnerProductSpace.toDual ℝ E).injective; ext w; simp
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [hgr, pLaplaceVec_smul_of_nonneg (by linarith) (by positivity),
        pLaplaceVec_def, smul_smul, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hpos.le, mul_assoc, ← Real.rpow_add hpos,
        show (α - 2) * (p - 1) + (p - 2) = 0 by dsimp only [α]; field_simp; ring,
        Real.rpow_zero, mul_one]
  have hsol_ne : IsPLaplaceSolOn p (Ω \ {0}) (fun _ ↦ α ^ (p - 1) * (finrank ℝ E : ℝ)) ur :=
    (isPLaplaceSolOn_iff_classical hp (hΩ.sdiff isClosed_singleton)
      (fun x hx ↦ (hur_c2 x hx.2).contDiffWithinAt)).mpr fun x hx ↦ by
      have htr := trace_fderiv_pLaplaceVec_comp_gradient hp (hur_c2 x hx.2)
      have hfl_fd : fderiv ℝ (fun y : E ↦ α ^ (p - 1) • y) x =
          α ^ (p - 1) • ContinuousLinearMap.id ℝ E :=
        ((hasFDerivAt_id x).const_smul (α ^ (p - 1))).fderiv
      rw [classicalPLaplacian_eq_pLaplaceJetEval, pLaplaceJetEval_def, ← pLaplaceDiv_def,
        ← htr, funext hflux, hfl_fd]
      change LinearMap.trace ℝ E (α ^ (p - 1) • LinearMap.id) = _
      rw [map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [isPLaplaceSolOn_iff]
  refine ⟨(isPLaplaceSubsolOn_iff_unrestricted hp).mpr fun x₀ hx₀ φ hφ htouch ↦ ?_,
    (isPLaplaceSupersolOn_iff_unrestricted hp).mpr fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
  · rcases eq_or_ne x₀ 0 with rfl | hx₀0
    · exfalso; have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [touchesFromAboveOn_iff, hΩ.nhdsWithin_eq hx₀] at htouch
      have hmin : IsLocalMin φ 0 := by
        filter_upwards [htouch.2.2] with y hy
        rw [← htouch.2.1]; dsimp only [ur] at hy ⊢; rw [norm_zero, Real.zero_rpow hα_pos.ne']
        exact (Real.rpow_nonneg (norm_nonneg y) _).trans hy
      have hgrad0 : ∇ φ 0 = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
      have hjet := mem_upperSemijet_of_touchesFromAboveOn (Ω := univ) hφ
        (touchesFromAboveOn_iff.mpr ⟨mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩)
      rw [mem_upperSemijet_iff, isOpen_univ.nhdsWithin_eq (mem_univ 0)] at hjet
      set C : ℝ := |(1 / 2 : ℝ) * ⟪hessianOperator φ 0 v, v⟫_ℝ| + ‖v‖ ^ 2 + 1
      have hray : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun t : ℝ ↦ t • v).tendsto 0).mono_left nhdsWithin_le_nhds
          |>.trans_eq (by simp)
      have ht0 : Tendsto (fun t : ℝ ↦ C * |t| ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ C * |t| ^ (2 - α)) 0 :=
          continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith)))
        simpa [Real.zero_rpow (by linarith : 2 - α ≠ 0)] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      have ht_lim : Tendsto (fun t : ℝ ↦ C * t ^ (2 - α)) (𝓝[>] 0) (𝓝 0) :=
        ht0.congr' ((eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t).mono
          fun t ht ↦ by dsimp only; rw [abs_of_pos ht])
      obtain ⟨t, ht_pos, htu, htφ, htsmall⟩ :=
        ((eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t).and
          ((hray.eventually htouch.2.2).and ((hray.eventually (hjet.2.2 1 one_pos)).and
            (ht_lim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hv_pos α)))))).exists
      have hφ0 : φ 0 = 0 := by rw [← htouch.2.1]; simp [ur, Real.zero_rpow hα_pos.ne']
      simp only [hφ0, hgrad0, sub_zero, zero_add, inner_zero_left, map_smul, real_inner_smul_left,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, one_mul] at htφ
      have h1 : t ^ α * ‖v‖ ^ α ≤ C * t ^ 2 := by
        have hl : (t * ‖v‖) ^ α ≤ φ (t • v) := by
          simpa [ur, norm_smul, Real.norm_of_nonneg ht_pos.le] using htu
        rw [Real.mul_rpow ht_pos.le hv_pos.le] at hl
        have hu' : (1 / 2 : ℝ) * (t * (t * ⟪(hessianOperator φ 0) v, v⟫_ℝ)) +
            t ^ 2 * ‖v‖ ^ 2 ≤ C * t ^ 2 := by
          dsimp only [C]
          nlinarith [le_abs_self ((1 / 2 : ℝ) * ⟪(hessianOperator φ 0) v, v⟫_ℝ),
            sq_pos_of_pos ht_pos]
        linarith
      have hpow : t ^ 2 = t ^ (2 - α) * t ^ α := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
      rw [mul_comm (t ^ α), hpow, ← mul_assoc] at h1
      linarith [le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos ht_pos α),
        show C * t ^ (2 - α) < ‖v‖ ^ α from htsmall]
    · rw [touchesFromAboveOn_iff] at htouch
      exact (isPLaplaceSubsolOn_iff_unrestricted hp).mp hsol_ne.subsol x₀ ⟨hx₀, hx₀0⟩ φ hφ
        (touchesFromAboveOn_iff.mpr
          ⟨⟨hx₀, hx₀0⟩, htouch.2.1, htouch.2.2.filter_mono (nhdsWithin_mono x₀ sdiff_subset)⟩)
  · rcases eq_or_ne x₀ 0 with rfl | hx₀0
    · rw [touchesFromBelowOn_iff, hΩ.nhdsWithin_eq hx₀] at htouch
      have h0 : HasFDerivAt ur (0 : E →L[ℝ] ℝ) 0 := by simpa using hasFDerivAt_norm_rpow (0 : E) hα1
      have hmax : IsLocalMax (fun y ↦ φ y - ur y) 0 := by
        filter_upwards [htouch.2.2] with y hy; linarith [htouch.2.1]
      have hfd_zero : fderiv ℝ φ 0 = 0 := by
        have hm := hmax.fderiv_eq_zero
        rwa [fderiv_fun_sub (hφ.differentiableAt (by norm_num)) h0.differentiableAt, h0.fderiv,
          sub_zero] at hm
      rw [classicalPLaplacian_eq_pLaplaceJetEval,
        show ∇ φ 0 = 0 by simp [gradient, hfd_zero], pLaplaceJetEval_zero_left hp.ne']; positivity
    · rw [touchesFromBelowOn_iff] at htouch
      exact (isPLaplaceSupersolOn_iff_unrestricted hp).mp hsol_ne.supersol x₀ ⟨hx₀, hx₀0⟩ φ hφ
        (touchesFromBelowOn_iff.mpr
          ⟨⟨hx₀, hx₀0⟩, htouch.2.1, htouch.2.2.filter_mono (nhdsWithin_mono x₀ sdiff_subset)⟩)

/-- **Dirichlet uniqueness for the radial power profile on balls**: any continuous viscosity
solution of $\Delta_p u = (p / (p - 1))^{p - 1} \dim_{\mathbb{R}} E$ on $B(0, R)$ ($R > 0$) taking
constant boundary value $R^{p / (p - 1)}$ on $\partial B(0, R)$ equals $\|x\|^{p / (p - 1)}$ on
$\overline{B}(0, R)$. -/
theorem eqOn_radial_rpow_of_isPLaplaceSolOn_ball [Nontrivial E] {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {u : E → ℝ} (hu_cont : ContinuousOn u (closedBall (0 : E) R))
    (hu_sol : IsPLaplaceSolOn p (ball (0 : E) R)
      (fun _ ↦ (p / (p - 1)) ^ (p - 1) * (finrank ℝ E : ℝ)) u)
    (hbdry : ∀ x ∈ sphere (0 : E) R, u x = R ^ (p / (p - 1))) :
    EqOn u (fun x ↦ ‖x‖ ^ (p / (p - 1))) (closedBall (0 : E) R) := by
  have hcl : closure (ball (0 : E) R) = closedBall (0 : E) R := closure_ball 0 hR.ne'
  have hfr : frontier (ball (0 : E) R) = sphere (0 : E) R := frontier_ball 0 hR.ne'
  have hur_cont : ContinuousOn (fun x : E ↦ ‖x‖ ^ (p / (p - 1))) (closure (ball (0 : E) R)) :=
    (continuous_norm.rpow_const fun _ ↦
      Or.inr (div_nonneg (by linarith) (by linarith))).continuousOn
  rw [← hcl]; exact pLaplace_dirichlet_unique hp isOpen_ball isBounded_ball continuousOn_const
    (hcl ▸ hu_cont) hur_cont hu_sol (isPLaplaceSolOn_radial_rpow hp isOpen_ball) fun x hx ↦ by
      rw [hfr] at hx; rw [hbdry x hx]; simp [mem_sphere_zero_iff_norm.mp hx]

/-- **Sharpness of the boundary ordering hypothesis** in `pLaplace_comparison`: without
$u \le v$ on $\partial\Omega$, bounded continuous viscosity sub- and supersolutions on a bounded
open set need not satisfy $u \le v$ on $\overline{\Omega}$. -/
theorem not_pLaplace_comparison_without_frontier_le {p : ℝ} (hp : 2 < p) :
    ∃ (Ω : Set E) (f u v : E → ℝ), IsOpen Ω ∧ IsBounded Ω ∧ ContinuousOn f (closure Ω) ∧
      ContinuousOn u (closure Ω) ∧ ContinuousOn v (closure Ω) ∧
      IsPLaplaceSubsolOn p Ω f u ∧ IsPLaplaceSupersolOn p Ω f v ∧ ∃ x ∈ closure Ω, ¬ u x ≤ v x :=
  ⟨ball (0 : E) 1, 0, fun _ ↦ 1, fun _ ↦ 0, isOpen_ball, isBounded_ball, continuousOn_const,
    continuousOn_const, continuousOn_const, (isPLaplaceSolOn_const_zero hp isOpen_ball 1).subsol,
    (isPLaplaceSolOn_const_zero hp isOpen_ball 0).supersol,
    0, subset_closure (mem_ball_self zero_lt_one), by norm_num⟩

end Comparison

end Viscosity
