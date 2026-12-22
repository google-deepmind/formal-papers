/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.Asplund
public import PaperLib.Analysis.BanachIdeal.Basic
public import PaperLib.Analysis.BanachIdeal.Rosenthal
public import PaperLib.Analysis.BanachIdeal.WeakCompactHull
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mujica's Linearization Theorem for Bounded Holomorphic Maps

Linearization of bounded holomorphic mappings on open subsets of complex normed spaces via the
geometric predual $\mathcal{G}^\infty(U)$ (`Muj-91, Thm. 2.1`; `JimRuiSep-22, §1–2`).

## Main declarations

* `TauCeti.BoundedHolomorphicFunctions.postcomp`,
  `TauCeti.BoundedHolomorphicFunctions.smulLeft`,
  `TauCeti.BoundedHolomorphicFunctions.compHolomorphic`,
  `TauCeti.BoundedHolomorphicFunctions.const`: functorial postcomposition, rank-one scalar
  multiplication, holomorphic pullback, and constant bounded holomorphic mappings.
* `TauCeti.BoundedHolomorphicFunctions.evalFunctional`,
  `TauCeti.BoundedHolomorphicFunctions.geometricPredual`: point evaluation functionals
  $\delta(x) \in H^\infty(U)^*$ and the Banach geometric predual
  $\mathcal{G}^\infty(U) = \overline{\mathrm{span}}\{\delta(x) : x \in U\}$.
* `TauCeti.BoundedHolomorphicFunctions.mujicaMap`: the universal holomorphic map
  $g_U \in H^\infty(U, \mathcal{G}^\infty(U))$ with $g_U(U) \subseteq S_{\mathcal{G}^\infty(U)}$.
* `TauCeti.BoundedHolomorphicFunctions.predualDualEquiv`: the isometric isomorphism
  $J_U : H^\infty(U) \simeq_{\mathrm{li}} \mathcal{G}^\infty(U)^*$.
* `TauCeti.BoundedHolomorphicFunctions.linearization`,
  `TauCeti.BoundedHolomorphicFunctions.linearizationEquiv`: unique linearization
  $T_f \in \mathcal{L}(\mathcal{G}^\infty(U), F)$ factoring $f = T_f \circ g_U$ with
  $\|T_f\| = \|f\|_\infty$.
* `TauCeti.BoundedHolomorphicFunctions.predualMap`,
  `TauCeti.BoundedHolomorphicFunctions.transpose`: predual pullback $\widehat{h}$ for holomorphic
  $h : V \to U$ (`JimRuiSep-22, Cor. 1.4`) and holomorphic transpose $f^t = J_U^{-1} \circ T_f^*$
  (`JimRuiSep-22, Prop. 1.11`).
* `TauCeti.BoundedHolomorphicFunctions.closedBall_subset_closure_complexAbsConvexHull_mujicaMap`:
  the closed unit ball of $\mathcal{G}^\infty(U)$ lies in the closed balanced convex hull of
  $g_U(U)$ when $U \neq \emptyset$ (`Muj-91, Thm. 2.1(c)`), together with range-type operator
  characterizations of $T_f$ (`Muj-91, Props. 3.1, 3.4`; `JimRuiSep-22, Cor. 2.11`) and
  infinite-dimensional witnesses on the unit ball of $\ell^2$.

## References

* J. Mujica, *Linearization of bounded holomorphic mappings on Banach spaces*, Trans. Amer. Math.
  Soc. 324 (1991), 867–887.
* A. Jiménez-Vargas, D. Ruiz-Casternado, and J. M. Sepulcre, *On holomorphic mappings with
  compact type range*, Bull. Malays. Math. Sci. Soc. 46 (2023), Paper No. 20.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace Topology
open scoped ENNReal Pointwise

namespace TauCeti.BoundedHolomorphicFunctions

/-! ### 1. Basic bounded holomorphic operations -/

section BasicOperations

variable {H E G F K : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Constant bounded holomorphic mapping on an open set `U`. -/
def const (U : Opens E) (y : F) : boundedHolomorphicFunctions F U :=
  of U (fun _ ↦ y) (differentiableOn_const y) ‖y‖ (fun _ _ ↦ le_rfl)

@[simp]
theorem const_apply (U : Opens E) (y : F) (z : U) : (const U y : U →ᵇ F) z = y := by
  simp [const, of_apply]

/-- The supremum norm of a constant bounded holomorphic mapping is at most `‖y‖`. -/
theorem norm_const_le (U : Opens E) (y : F) : ‖const U y‖ ≤ ‖y‖ := by
  rw [← Submodule.norm_coe]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg y)).2 fun z ↦ ?_
  simp [const_apply]

/-- On a nonempty open set, the constant mapping `const U y` has supremum norm `‖y‖`. -/
theorem norm_const_of_nonempty {U : Opens E} (hU : (U : Set E).Nonempty) (y : F) :
    ‖const U y‖ = ‖y‖ := by
  refine le_antisymm (norm_const_le U y) ?_
  obtain ⟨z, hz⟩ := hU
  have h1 := (BoundedContinuousFunction.norm_coe_le_norm (const U y : U →ᵇ F) ⟨z, hz⟩).trans_eq
    (Submodule.norm_coe (const U y)).symm
  simpa [const_apply] using h1

/-- Postcomposition of bounded holomorphic maps by a continuous linear operator
`T : G →L[ℂ] F`. -/
def postcomp {U : Opens E} (T : G →L[ℂ] F) :
    boundedHolomorphicFunctions G U →L[ℂ] boundedHolomorphicFunctions F U :=
  LinearMap.mkContinuous
    { toFun f :=
        of U (T ∘ extend f) (T.differentiable.comp_differentiableOn (differentiableOn_extend f))
          (‖T‖ * ‖f‖) fun z _ ↦
            (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_extend_apply_le f z)
              (norm_nonneg T))
      map_add' f₁ f₂ := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        simp [of_apply, extend_apply])
      map_smul' c f := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        simp [of_apply, extend_apply]) }
    ‖T‖ fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.norm_coe]
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg T) (norm_nonneg f))).2
        fun z ↦ ?_
      rw [of_apply, Function.comp_apply, extend_apply]
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left
          ((BoundedContinuousFunction.norm_coe_le_norm (f : U →ᵇ G) z).trans_eq
            (Submodule.norm_coe f).symm)
          (norm_nonneg T))

@[simp]
theorem postcomp_apply {U : Opens E} (T : G →L[ℂ] F)
    (f : boundedHolomorphicFunctions G U) (z : U) :
    (postcomp T f : U →ᵇ F) z = T ((f : U →ᵇ G) z) := by
  simp [postcomp, of_apply, extend_apply]

/-- Operator-norm bound for `postcomp`. -/
theorem norm_postcomp_le (U : Opens E) (T : G →L[ℂ] F) :
    ‖postcomp (U := U) T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Pointwise operator-norm bound for `postcomp`. -/
theorem norm_postcomp_apply_le {U : Opens E} (T : G →L[ℂ] F)
    (f : boundedHolomorphicFunctions G U) : ‖postcomp T f‖ ≤ ‖T‖ * ‖f‖ :=
  ((postcomp T).le_opNorm f).trans (mul_le_mul_of_nonneg_right (norm_postcomp_le U T)
    (norm_nonneg f))

@[simp]
theorem postcomp_id (U : Opens E) :
    postcomp (U := U) (ContinuousLinearMap.id ℂ F) =
      ContinuousLinearMap.id ℂ (boundedHolomorphicFunctions F U) := by
  ext f z; simp

@[simp]
theorem postcomp_comp {U : Opens E} (S : F →L[ℂ] K) (T : G →L[ℂ] F) :
    postcomp (U := U) (S.comp T) = (postcomp S).comp (postcomp T) := by
  ext f z; simp

/-- Rank-one scalar multiplication `(g · y)(x) = g(x) • y` as a bounded holomorphic mapping. -/
def smulLeft {U : Opens E} (g : boundedHolomorphicFunctions ℂ U) (y : F) :
    boundedHolomorphicFunctions F U :=
  postcomp (ContinuousLinearMap.toSpanSingleton ℂ y) g

@[simp]
theorem smulLeft_apply {U : Opens E} (g : boundedHolomorphicFunctions ℂ U) (y : F) (z : U) :
    (smulLeft g y : U →ᵇ F) z = (g : U →ᵇ ℂ) z • y := by
  simp [smulLeft]

/-- Norm identity `‖g · y‖_∞ = ‖g‖_∞ ‖y‖` for rank-one bounded holomorphic mappings. -/
theorem norm_smulLeft {U : Opens E} (g : boundedHolomorphicFunctions ℂ U) (y : F) :
    ‖smulLeft g y‖ = ‖g‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · rw [← Submodule.norm_coe]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg g) (norm_nonneg y))).2
      fun z ↦ ?_
    rw [smulLeft_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((BoundedContinuousFunction.norm_coe_le_norm (g : U →ᵇ ℂ) z).trans_eq
        (Submodule.norm_coe g).symm)
      (norm_nonneg y)
  · by_cases hy : ‖y‖ = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      have hg_le : ‖g‖ ≤ ‖smulLeft g y‖ / ‖y‖ := by
        rw [← Submodule.norm_coe]
        refine (BoundedContinuousFunction.norm_le (div_nonneg (norm_nonneg _) hy_pos.le)).2
          fun z ↦ ?_
        rw [le_div_iff₀ hy_pos, ← norm_smul, ← smulLeft_apply g y z]
        exact (BoundedContinuousFunction.norm_coe_le_norm (smulLeft g y : U →ᵇ F) z).trans_eq
          (Submodule.norm_coe (smulLeft g y)).symm
      rwa [le_div_iff₀ hy_pos] at hg_le

/-- Pullback of bounded holomorphic mappings along a holomorphic map `h : V → U`. -/
def compHolomorphic {V : Opens H} {U : Opens E} (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) :
    boundedHolomorphicFunctions F U →L[ℂ] boundedHolomorphicFunctions F V :=
  LinearMap.mkContinuous
    { toFun f := of V (extend f ∘ h) ((differentiableOn_extend f).comp hh hUV) ‖f‖
        fun z _ ↦ norm_extend_apply_le f (h z)
      map_add' f₁ f₂ := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        simp [of_apply, extend_apply _ ⟨h z.val, hUV z.property⟩])
      map_smul' c f := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        simp [of_apply, extend_apply _ ⟨h z.val, hUV z.property⟩]) }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.norm_coe]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun z ↦ ?_
      rw [of_apply, Function.comp_apply]
      exact norm_extend_apply_le f (h z.val)

@[simp]
theorem compHolomorphic_apply {V : Opens H} {U : Opens E} {h : H → E}
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (f : boundedHolomorphicFunctions F U) (z : V) :
    (compHolomorphic h hh hUV f : V →ᵇ F) z = (f : U →ᵇ F) ⟨h z.val, hUV z.property⟩ := by
  simp [compHolomorphic, of_apply, extend_apply f ⟨h z.val, hUV z.property⟩]

/-- Pullback along a holomorphic map has operator norm at most one. -/
theorem norm_compHolomorphic_le {V : Opens H} {U : Opens E} (h : H → E)
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U) :
    ‖compHolomorphic (F := F) h hh hUV‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pullback along a holomorphic map does not increase the supremum norm. -/
theorem norm_compHolomorphic_apply_le {V : Opens H} {U : Opens E} {h : H → E}
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (f : boundedHolomorphicFunctions F U) :
    ‖compHolomorphic h hh hUV f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using ((compHolomorphic (F := F) h hh hUV).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_compHolomorphic_le h hh hUV) (norm_nonneg f))

/-- Pullback along `h` commutes with postcomposition by `S : F →L[ℂ] K`. -/
theorem compHolomorphic_postcomp {V : Opens H} {U : Opens E} (h : H → E)
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (S : F →L[ℂ] K) (f : boundedHolomorphicFunctions F U) :
    compHolomorphic h hh hUV (postcomp S f) = postcomp S (compHolomorphic h hh hUV f) := by
  ext z; simp

/-- Pullback along `h` commutes with rank-one scalar multiplication `smulLeft`. -/
theorem compHolomorphic_smulLeft {V : Opens H} {U : Opens E} (h : H → E)
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (g : boundedHolomorphicFunctions ℂ U) (y : F) :
    compHolomorphic h hh hUV (smulLeft g y) = smulLeft (compHolomorphic h hh hUV g) y := by
  ext z; simp

@[simp]
theorem compHolomorphic_id (U : Opens E) :
    compHolomorphic (F := F) (id : E → E) differentiableOn_id (Set.mapsTo_id (U : Set E)) =
      ContinuousLinearMap.id ℂ (boundedHolomorphicFunctions F U) := by
  ext f z; simp

theorem compHolomorphic_comp {W : Opens K} {V : Opens H} {U : Opens E}
    {h₁ : H → E} (hh₁ : DifferentiableOn ℂ h₁ V) (hVU : Set.MapsTo h₁ V U)
    {h₂ : K → H} (hh₂ : DifferentiableOn ℂ h₂ W) (hWV : Set.MapsTo h₂ W V) :
    compHolomorphic (V := W) (U := U) (F := F) (h₁ ∘ h₂)
        (by fun_prop) (hVU.comp hWV) =
      (compHolomorphic h₂ hh₂ hWV).comp (compHolomorphic h₁ hh₁ hVU) := by
  ext f z; simp

end BasicOperations

/-! ### 2. Geometric predual and the universal holomorphic map $g_U$ -/

section PredualAndMujicaMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Point evaluation functional $\delta(x)(f) = f(x)$ on $H^\infty(U)$. -/
def evalFunctional (U : Opens E) (x : U) : StrongDual ℂ (boundedHolomorphicFunctions ℂ U) :=
  LinearMap.mkContinuous
    { toFun f := (f : U →ᵇ ℂ) x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      exact (BoundedContinuousFunction.norm_coe_le_norm (f : U →ᵇ ℂ) x).trans_eq
        (Submodule.norm_coe f).symm

@[simp]
theorem evalFunctional_apply (U : Opens E) (x : U) (f : boundedHolomorphicFunctions ℂ U) :
    evalFunctional U x f = (f : U →ᵇ ℂ) x := by
  simp [evalFunctional]

/-- Every point evaluation functional has norm one on $H^\infty(U)$. -/
@[simp]
theorem norm_evalFunctional (U : Opens E) (x : U) : ‖evalFunctional U x‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 := (evalFunctional U x).le_opNorm (const U (1 : ℂ))
  have hnorm : ‖const U (1 : ℂ)‖ ≤ 1 := by simpa using norm_const_le U (1 : ℂ)
  have heval : ‖evalFunctional U x (const U (1 : ℂ))‖ = 1 := by simp
  rw [heval] at h1
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

/-- The geometric predual $\mathcal{G}^\infty(U)$ of $H^\infty(U)$, defined as the norm-closed
linear span of the point evaluations $\{\delta(x) : x \in U\}$ in $H^\infty(U)^*$. -/
def geometricPredual (U : Opens E) :
    Submodule ℂ (StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) :=
  (Submodule.span ℂ (Set.range (evalFunctional U))).topologicalClosure

/-- Unfolding characterization of membership in `geometricPredual U`. -/
theorem mem_geometricPredual_iff (U : Opens E)
    (γ : StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) :
    γ ∈ geometricPredual U ↔
      γ ∈ (Submodule.span ℂ (Set.range (evalFunctional U))).topologicalClosure :=
  Iff.rfl

/-- `geometricPredual U` is norm-closed in $H^\infty(U)^*$. -/
theorem isClosed_geometricPredual (U : Opens E) :
    IsClosed (geometricPredual U :
      Set (StrongDual ℂ (boundedHolomorphicFunctions ℂ U))) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceGeometricPredual (U : Opens E) :
    CompleteSpace (geometricPredual U) :=
  (isClosed_geometricPredual U).completeSpace_coe

/-- Every point evaluation functional belongs to `geometricPredual U`. -/
theorem evalFunctional_mem_geometricPredual (U : Opens E) (x : U) :
    evalFunctional U x ∈ geometricPredual U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)

private def mujicaMapFun (U : Opens E) (x : U) : geometricPredual U :=
  ⟨evalFunctional U x, evalFunctional_mem_geometricPredual U x⟩

private lemma dense_span_mujicaMapFun (U : Opens E) :
    Dense (Submodule.span ℂ (Set.range (mujicaMapFun U)) : Set (geometricPredual U)) := by
  have himg : Subtype.val ''
      (Submodule.span ℂ (Set.range (mujicaMapFun U)) : Set (geometricPredual U)) =
      (Submodule.span ℂ (Set.range (evalFunctional U)) :
        Set (StrongDual ℂ (boundedHolomorphicFunctions ℂ U))) := by
    rw [← Submodule.coe_subtype, ← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [dense_iff_closure_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himg,
    ← Submodule.topologicalClosure_coe]
  ext ⟨γ, hγ⟩
  exact ⟨fun _ ↦ trivial, fun _ ↦ hγ⟩

private def evalDerivLinear (U : Opens E) (c : E) (hc : c ∈ U) (v : E) :
    boundedHolomorphicFunctions ℂ U →ₗ[ℂ] ℂ where
  toFun f := fderiv ℂ (extend f) c v
  map_add' f₁ f₂ := by
    have heq : extend (f₁ + f₂) =ᶠ[𝓝 c] extend f₁ + extend f₂ := by
      filter_upwards [U.isOpen.mem_nhds hc] with w hw
      simp [extend_apply _ ⟨w, hw⟩]
    have hd₁ : DifferentiableAt ℂ (extend f₁) c :=
      (differentiableOn_extend f₁).differentiableAt (U.isOpen.mem_nhds hc)
    have hd₂ : DifferentiableAt ℂ (extend f₂) c :=
      (differentiableOn_extend f₂).differentiableAt (U.isOpen.mem_nhds hc)
    rw [heq.fderiv_eq, fderiv_add hd₁ hd₂, add_apply]
  map_smul' a f := by
    have heq : extend (a • f) =ᶠ[𝓝 c] a • extend f := by
      filter_upwards [U.isOpen.mem_nhds hc] with w hw
      simp [extend_apply _ ⟨w, hw⟩]
    have hd : DifferentiableAt ℂ (extend f) c :=
      (differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds hc)
    rw [heq.fderiv_eq, fderiv_const_smul hd, smul_apply, RingHom.id_apply]

omit [NormedSpace ℂ E] in
private def ballRadius (U : Opens E) (c : E) (hc : c ∈ U) : ℝ :=
  (Metric.isOpen_iff.1 U.isOpen c hc).choose

omit [NormedSpace ℂ E] in
private lemma ballRadius_pos (U : Opens E) (c : E) (hc : c ∈ U) : 0 < ballRadius U c hc :=
  (Metric.isOpen_iff.1 U.isOpen c hc).choose_spec.1

omit [NormedSpace ℂ E] in
private lemma ball_ballRadius_subset (U : Opens E) (c : E) (hc : c ∈ U) :
    ball c (ballRadius U c hc) ⊆ U :=
  (Metric.isOpen_iff.1 U.isOpen c hc).choose_spec.2

private lemma evalDerivLinear_bound (U : Opens E) (c : E) (hc : c ∈ U) (v : E)
    (f : boundedHolomorphicFunctions ℂ U) :
    ‖evalDerivLinear U c hc v f‖ ≤ (2 / ballRadius U c hc * ‖v‖) * ‖f‖ := by
  have hR : 0 < ballRadius U c hc := ballRadius_pos U c hc
  have hcU : ball c (ballRadius U c hc) ⊆ U := ball_ballRadius_subset U c hc
  have hmaps : MapsTo (extend f) (ball c (ballRadius U c hc))
      (closedBall (extend f c) (2 * ‖f‖)) := by
    intro w _
    rw [mem_closedBall, dist_eq_norm]
    calc ‖extend f w - extend f c‖ ≤ ‖extend f w‖ + ‖extend f c‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_extend_apply_le f w) (norm_extend_apply_le f c)
      _ = 2 * ‖f‖ := by ring
  have hfderiv := Complex.norm_fderiv_le_div_of_mapsTo_ball
    ((differentiableOn_extend f).mono hcU) hmaps hR
  change ‖fderiv ℂ (extend f) c v‖ ≤ (2 / ballRadius U c hc * ‖v‖) * ‖f‖
  calc ‖fderiv ℂ (extend f) c v‖
      ≤ ‖fderiv ℂ (extend f) c‖ * ‖v‖ := (fderiv ℂ (extend f) c).le_opNorm v
    _ ≤ (2 * ‖f‖ / ballRadius U c hc) * ‖v‖ := by gcongr
    _ = (2 / ballRadius U c hc * ‖v‖) * ‖f‖ := by ring

private def evalDerivAt (U : Opens E) (c : E) (hc : c ∈ U) :
    E →L[ℂ] StrongDual ℂ (boundedHolomorphicFunctions ℂ U) :=
  let R := ballRadius U c hc
  let hR : 0 ≤ 2 / R := div_nonneg zero_le_two (ballRadius_pos U c hc).le
  let derivCLM (v : E) : StrongDual ℂ (boundedHolomorphicFunctions ℂ U) :=
    (evalDerivLinear U c hc v).mkContinuous (2 / R * ‖v‖) (evalDerivLinear_bound U c hc v)
  LinearMap.mkContinuous
    { toFun := derivCLM
      map_add' v₁ v₂ := by ext f; simp [derivCLM, evalDerivLinear]
      map_smul' a v := by ext f; simp [derivCLM, evalDerivLinear] }
    (2 / R) fun v ↦
      LinearMap.mkContinuous_norm_le (evalDerivLinear U c hc v)
        (mul_nonneg hR (norm_nonneg v)) (evalDerivLinear_bound U c hc v)

private lemma evalDerivAt_apply (U : Opens E) (c : E) (hc : c ∈ U) (v : E)
    (f : boundedHolomorphicFunctions ℂ U) :
    evalDerivAt U c hc v f = fderiv ℂ (extend f) c v := by
  simp [evalDerivAt, evalDerivLinear]

private lemma hasFDerivAt_evalAmbient (U : Opens E) (c : E) (hc : c ∈ U) :
    HasFDerivAt (Function.extend Subtype.val (evalFunctional U) (fun _ ↦ 0))
      (evalDerivAt U c hc) c := by
  let evalAmb : E → StrongDual ℂ (boundedHolomorphicFunctions ℂ U) :=
    Function.extend Subtype.val (evalFunctional U) (fun _ ↦ 0)
  let R₀ : ℝ := ballRadius U c hc
  have hR₀ : 0 < R₀ := ballRadius_pos U c hc
  have hcU₀ : ball c R₀ ⊆ U := ball_ballRadius_subset U c hc
  have hbound : ∀ w ∈ ball c R₀,
      ‖evalAmb w - evalAmb c - evalDerivAt U c hc (w - c)‖ ≤ (4 / R₀ ^ 2) * ‖w - c‖ ^ 2 := by
    intro w hw
    have hwU : w ∈ U := hcU₀ hw
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    let g : E → ℂ := fun z ↦ extend f z - fderiv ℂ (extend f) c (z - c)
    have hg_diff : DifferentiableOn ℂ g (ball c R₀) :=
      ((differentiableOn_extend f).mono hcU₀).sub
        ((fderiv ℂ (extend f) c).differentiable.comp
          (differentiable_id.sub_const c)).differentiableOn
    have hgc : g c = extend f c := by simp [g]
    have hg_maps : MapsTo g (ball c R₀) (closedBall (g c) (4 * ‖f‖)) := by
      intro z hz
      rw [mem_closedBall, hgc, dist_eq_norm]
      have hmaps_f : MapsTo (extend f) (ball c R₀) (closedBall (extend f c) (2 * ‖f‖)) := by
        intro u _
        rw [mem_closedBall, dist_eq_norm]
        calc ‖extend f u - extend f c‖ ≤ ‖extend f u‖ + ‖extend f c‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_extend_apply_le f u) (norm_extend_apply_le f c)
          _ = 2 * ‖f‖ := by ring
      have hfd_le : ‖fderiv ℂ (extend f) c‖ ≤ 2 * ‖f‖ / R₀ :=
        Complex.norm_fderiv_le_div_of_mapsTo_ball ((differentiableOn_extend f).mono hcU₀)
          hmaps_f hR₀
      calc ‖g z - extend f c‖
          = ‖(extend f z - extend f c) - fderiv ℂ (extend f) c (z - c)‖ := by
            dsimp only [g]; ring_nf
        _ ≤ ‖extend f z‖ + ‖extend f c‖ + ‖fderiv ℂ (extend f) c‖ * ‖z - c‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _)
              ((fderiv ℂ (extend f) c).le_opNorm _))
        _ ≤ ‖f‖ + ‖f‖ + (2 * ‖f‖ / R₀) * R₀ := by
            gcongr
            · exact norm_extend_apply_le f z
            · exact norm_extend_apply_le f c
            · exact (mem_ball_iff_norm.1 hz).le
        _ = 4 * ‖f‖ := by field_simp; ring
    have hg_littleO : (fun z ↦ g z - g c) =o[𝓝 c] (fun z ↦ ‖z - c‖ ^ 1) := by
      have hfd : HasFDerivAt (extend f) (fderiv ℂ (extend f) c) c :=
        ((differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds hc)).hasFDerivAt
      have hsub : (fun z ↦ g z - g c) =
          (fun z ↦ extend f z - extend f c - fderiv ℂ (extend f) c (z - c)) := by
        funext z; simp only [g, hgc]; ring
      rw [hsub]
      simpa only [pow_one] using hfd.isLittleO.norm_right
    have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1)
      hg_diff hg_maps hg_littleO hw
    have hw_ev : evalAmb w = evalFunctional U ⟨w, hwU⟩ :=
      Subtype.val_injective.extend_apply (evalFunctional U) (fun _ ↦ 0) ⟨w, hwU⟩
    have hc_ev : evalAmb c = evalFunctional U ⟨c, hc⟩ :=
      Subtype.val_injective.extend_apply (evalFunctional U) (fun _ ↦ 0) ⟨c, hc⟩
    have heval_eq : (evalAmb w - evalAmb c - evalDerivAt U c hc (w - c)) f = g w - g c := by
      rw [sub_apply, sub_apply, hw_ev, hc_ev, evalFunctional_apply, evalFunctional_apply,
        evalDerivAt_apply, ← extend_apply f ⟨w, hwU⟩, ← extend_apply f ⟨c, hc⟩]
      dsimp only [g]
      simp only [sub_self, map_zero, sub_zero]
      ring
    rw [heval_eq, ← dist_eq_norm]
    refine hsch.trans ?_
    rw [dist_eq_norm, div_pow]
    exact le_of_eq (by ring)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun h ↦ evalAmb (c + h) - evalAmb c - evalDerivAt U c hc h) =O[𝓝 0]
      (fun h ↦ ‖h‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.2 ⟨4 / R₀ ^ 2, ?_⟩
    filter_upwards [ball_mem_nhds 0 hR₀] with h hh
    have hch : c + h ∈ ball c R₀ := by simpa [mem_ball, dist_eq_norm] using hh
    simpa [Real.norm_of_nonneg (sq_nonneg ‖h‖)] using hbound (c + h) hch
  have hpow : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h : E ↦ h) := by
    have h1 : (fun h : E ↦ ‖h‖) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_id_one (E'' := E)).norm_left
    have h2 : (fun h : E ↦ ‖h‖) =O[𝓝 0] (fun h : E ↦ ‖h‖) :=
      Asymptotics.isBigO_refl _ _
    have h3 : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h : E ↦ ‖h‖) := by
      simpa only [pow_two, mul_one] using h2.mul_isLittleO h1
    exact Asymptotics.isLittleO_norm_right.1 h3
  exact hbig.trans_isLittleO hpow

private lemma evalDerivAt_mem_geometricPredual (U : Opens E) (c : E) (hc : c ∈ U) (v : E) :
    evalDerivAt U c hc v ∈ geometricPredual U := by
  let evalAmb : E → StrongDual ℂ (boundedHolomorphicFunctions ℂ U) :=
    Function.extend Subtype.val (evalFunctional U) (fun _ ↦ 0)
  have hline : HasDerivAt (fun t : ℂ ↦ c + t • v) v (0 : ℂ) := by
    simpa only [zero_smul, add_zero, one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add c
  have hF : HasFDerivAt evalAmb (evalDerivAt U c hc) ((fun t : ℂ ↦ c + t • v) (0 : ℂ)) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_evalAmbient U c hc
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℂ) hF hline
  have hslope : Tendsto (slope (fun t : ℂ ↦ evalAmb (c + t • v)) 0) (𝓝[≠] (0 : ℂ))
      (𝓝 (evalDerivAt U c hc v)) :=
    hasDerivAt_iff_tendsto_slope.1 hcomp
  have hct : ContinuousAt (fun t : ℂ ↦ c + t • v) (0 : ℂ) := by fun_prop
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℂ), c + t • v ∈ U :=
    nhdsWithin_le_nhds (hct (by simpa only [zero_smul, add_zero] using U.isOpen.mem_nhds hc))
  refine (isClosed_geometricPredual U).mem_of_tendsto hslope ?_
  filter_upwards [hmem] with t ht
  rw [slope_def_module, sub_zero, zero_smul, add_zero]
  have hft : evalAmb (c + t • v) ∈ geometricPredual U := by
    change Function.extend Subtype.val (evalFunctional U) (fun _ ↦ 0) (c + t • v) ∈ _
    rw [Subtype.val_injective.extend_apply (evalFunctional U) (fun _ ↦ 0) ⟨c + t • v, ht⟩]
    exact evalFunctional_mem_geometricPredual U ⟨c + t • v, ht⟩
  have hf0 : evalAmb c ∈ geometricPredual U := by
    change Function.extend Subtype.val (evalFunctional U) (fun _ ↦ 0) c ∈ _
    rw [Subtype.val_injective.extend_apply (evalFunctional U) (fun _ ↦ 0) ⟨c, hc⟩]
    exact evalFunctional_mem_geometricPredual U ⟨c, hc⟩
  exact (geometricPredual U).smul_mem t⁻¹ ((geometricPredual U).sub_mem hft hf0)

private lemma differentiableOn_mujicaAmbient (U : Opens E) :
    DifferentiableOn ℂ (Function.extend Subtype.val (mujicaMapFun U) (fun _ ↦ 0)) U := by
  intro c hc
  let mujicaAmb : E → geometricPredual U :=
    Function.extend Subtype.val (mujicaMapFun U) (fun _ ↦ 0)
  let evalAmb : E → StrongDual ℂ (boundedHolomorphicFunctions ℂ U) :=
    Function.extend Subtype.val (evalFunctional U) (fun _ ↦ 0)
  let D : E →L[ℂ] geometricPredual U :=
    (evalDerivAt U c hc).codRestrict (geometricPredual U) (evalDerivAt_mem_geometricPredual U c hc)
  refine DifferentiableAt.differentiableWithinAt ⟨D, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hval (x : E) : (mujicaAmb x : StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) =
      evalAmb x := by
    by_cases hx : x ∈ U
    · simp only [mujicaAmb, evalAmb]
      rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩,
        Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
      rfl
    · have hn : ¬ ∃ y : U, (y : E) = x := fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)
      simp only [mujicaAmb, evalAmb]
      rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
      rfl
  have hsub : ∀ h : E, ‖mujicaAmb (c + h) - mujicaAmb c - D h‖ =
      ‖evalAmb (c + h) - evalAmb c - evalDerivAt U c hc h‖ := fun h ↦ by
    have hD : ((D h : geometricPredual U) :
        StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) = evalDerivAt U c hc h := rfl
    have hcoe : ((mujicaAmb (c + h) - mujicaAmb c - D h : geometricPredual U) :
        StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) =
        evalAmb (c + h) - evalAmb c - evalDerivAt U c hc h := by
      rw [Submodule.coe_sub, Submodule.coe_sub, hval, hval, hD]
    exact congrArg norm hcoe
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hasFDerivAt_evalAmbient U c hc)).norm_left
  rw [← Asymptotics.isLittleO_norm_left, funext hsub]
  exact ho

/-- The universal bounded holomorphic map $g_U : U \to \mathcal{G}^\infty(U)$ given by
$g_U(x) = \delta(x)$ (`Muj-91, Thm. 2.1(b)`). -/
def mujicaMap (U : Opens E) : boundedHolomorphicFunctions (geometricPredual U) U :=
  of U (Function.extend Subtype.val (mujicaMapFun U) (fun _ ↦ 0))
    (differentiableOn_mujicaAmbient U) 1 fun x hx ↦ by
      rw [Subtype.val_injective.extend_apply (mujicaMapFun U) (fun _ ↦ 0) ⟨x, hx⟩]
      exact (norm_evalFunctional U ⟨x, hx⟩).le

@[simp]
theorem mujicaMap_apply_coe (U : Opens E) (x : U) :
    ((mujicaMap U : U →ᵇ geometricPredual U) x :
      StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) = evalFunctional U x := by
  simp [mujicaMap, of_apply, mujicaMapFun]

/-- Every point evaluation `mujicaMap U x` has norm one in $\mathcal{G}^\infty(U)$. -/
@[simp]
theorem norm_mujicaMap_apply (U : Opens E) (x : U) :
    ‖(mujicaMap U : U →ᵇ geometricPredual U) x‖ = 1 := by
  change ‖((mujicaMap U : U →ᵇ geometricPredual U) x :
    StrongDual ℂ (boundedHolomorphicFunctions ℂ U))‖ = 1
  rw [mujicaMap_apply_coe, norm_evalFunctional]

/-- The image of $g_U$ lies in the unit sphere of $\mathcal{G}^\infty(U)$. -/
theorem range_mujicaMap_subset_sphere (U : Opens E) :
    Set.range (mujicaMap U : U →ᵇ geometricPredual U) ⊆ Metric.sphere 0 1 := by
  rintro _ ⟨x, rfl⟩
  simp

/-- The supremum norm of $g_U$ is at most one. -/
theorem norm_mujicaMap_le (U : Opens E) : ‖mujicaMap U‖ ≤ 1 := by
  rw [← Submodule.norm_coe]
  exact (BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ (norm_mujicaMap_apply U x).le

/-- When $U$ is nonempty, $\|g_U\|_\infty = 1$. -/
theorem norm_mujicaMap_of_nonempty {U : Opens E} (hU : (U : Set E).Nonempty) :
    ‖mujicaMap U‖ = 1 := by
  refine le_antisymm (norm_mujicaMap_le U) ?_
  obtain ⟨x, hx⟩ := hU
  have h1 : ‖(mujicaMap U : U →ᵇ geometricPredual U) ⟨x, hx⟩‖ = 1 :=
    norm_mujicaMap_apply U ⟨x, hx⟩
  have h2 := BoundedContinuousFunction.norm_coe_le_norm
    (mujicaMap U : U →ᵇ geometricPredual U) ⟨x, hx⟩
  rw [h1] at h2
  exact h2.trans_eq (Submodule.norm_coe (mujicaMap U)).symm

/-- The linear span of $g_U(U)$ is dense in $\mathcal{G}^\infty(U)$. -/
theorem dense_span_range_mujicaMap (U : Opens E) :
    Dense (Submodule.span ℂ (Set.range (mujicaMap U : U →ᵇ geometricPredual U)) :
      Set (geometricPredual U)) := by
  have heq : (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) = mujicaMapFun U := by
    funext x
    exact Subtype.ext (mujicaMap_apply_coe U x)
  simpa only [heq] using dense_span_mujicaMapFun U

/-- Density of `Finsupp.linearCombination ℂ (mujicaMap U)` into $\mathcal{G}^\infty(U)$. -/
theorem denseRange_linearCombination_mujicaMap (U : Opens E) :
    DenseRange (Finsupp.linearCombination ℂ
      (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x)) := by
  rw [DenseRange]
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ
    (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x)) : Set (geometricPredual U))
  rw [Finsupp.range_linearCombination]
  exact dense_span_range_mujicaMap U

/-- Two continuous linear maps out of $\mathcal{G}^\infty(U)$ coincide iff they agree on all
point evaluations $g_U(x)$. -/
theorem continuousLinearMap_ext_mujicaMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} {S T : geometricPredual U →L[ℂ] F}
    (h : ∀ x : U, S ((mujicaMap U : U →ᵇ geometricPredual U) x) =
      T ((mujicaMap U : U →ᵇ geometricPredual U) x)) : S = T := by
  refine ContinuousLinearMap.ext fun γ ↦ ?_
  have hsub : (Submodule.span ℂ (Set.range (mujicaMap U : U →ᵇ geometricPredual U)) :
      Set (geometricPredual U)) ⊆ {y : geometricPredual U | S y = T y} := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ S y = T y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, rfl⟩; exact h x
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro a u _ hu; simp [hu]
  have hcl := closure_minimal hsub (isClosed_eq S.continuous T.continuous)
  rw [(dense_span_range_mujicaMap U).closure_eq] at hcl
  exact hcl (Set.mem_univ γ)

end PredualAndMujicaMap

/-! ### 3. Duality isomorphism $J_U : H^\infty(U) \simeq \mathcal{G}^\infty(U)^*$ and $T_f$ -/

section LinearizationTheorem

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

private def predualDualCLM (U : Opens E) (f : boundedHolomorphicFunctions ℂ U) :
    StrongDual ℂ (geometricPredual U) :=
  LinearMap.mkContinuous
    { toFun γ := γ.val f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    ‖f‖ fun γ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm ‖f‖]
      exact γ.val.le_opNorm f

private lemma norm_predualDualCLM_le (U : Opens E) (f : boundedHolomorphicFunctions ℂ U) :
    ‖predualDualCLM U f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun γ ↦ by
    change ‖γ.val f‖ ≤ ‖f‖ * ‖γ‖
    rw [mul_comm ‖f‖]
    exact γ.val.le_opNorm f

private lemma norm_predualDualCLM_eq (U : Opens E) (f : boundedHolomorphicFunctions ℂ U) :
    ‖predualDualCLM U f‖ = ‖f‖ := by
  refine le_antisymm (norm_predualDualCLM_le U f) ?_
  rw [← Submodule.norm_coe f]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (predualDualCLM U f))).2 fun x ↦ ?_
  have hev : (f : U →ᵇ ℂ) x =
      predualDualCLM U f ((mujicaMap U : U →ᵇ geometricPredual U) x) := by
    simp [predualDualCLM]
  calc ‖(f : U →ᵇ ℂ) x‖
      = ‖predualDualCLM U f ((mujicaMap U : U →ᵇ geometricPredual U) x)‖ := congrArg norm hev
    _ ≤ ‖predualDualCLM U f‖ * ‖(mujicaMap U : U →ᵇ geometricPredual U) x‖ :=
        (predualDualCLM U f).le_opNorm _
    _ = ‖predualDualCLM U f‖ := by rw [norm_mujicaMap_apply, mul_one]

/-- The canonical evaluation pairing $J_U : H^\infty(U) \to \mathcal{G}^\infty(U)^*$ given by
$J_U(f)(\gamma) = \gamma(f)$ (`Muj-91, Thm. 2.1(a)`). -/
def predualDualLinearIsometry (U : Opens E) :
    boundedHolomorphicFunctions ℂ U →ₗᵢ[ℂ] StrongDual ℂ (geometricPredual U) where
  toFun := predualDualCLM U
  map_add' _ _ := by ext γ; simp [predualDualCLM]
  map_smul' _ _ := by ext γ; simp [predualDualCLM]
  norm_map' f := norm_predualDualCLM_eq U f

/-- The isometric isomorphism $J_U : H^\infty(U) \simeq_{\mathrm{li}} \mathcal{G}^\infty(U)^*$
(`Muj-91, Thm. 2.1(a)`). -/
def predualDualEquiv (U : Opens E) :
    boundedHolomorphicFunctions ℂ U ≃ₗᵢ[ℂ] StrongDual ℂ (geometricPredual U) :=
  LinearIsometryEquiv.ofSurjective (predualDualLinearIsometry U) fun φ ↦ by
    refine ⟨postcomp φ (mujicaMap U), continuousLinearMap_ext_mujicaMap fun x ↦ ?_⟩
    change predualDualCLM U (postcomp φ (mujicaMap U))
        ((mujicaMap U : U →ᵇ geometricPredual U) x) =
      φ ((mujicaMap U : U →ᵇ geometricPredual U) x)
    simp [predualDualCLM]

@[simp]
theorem predualDualEquiv_apply (U : Opens E) (f : boundedHolomorphicFunctions ℂ U)
    (γ : geometricPredual U) : predualDualEquiv U f γ = γ.val f := by
  simp [predualDualEquiv, predualDualLinearIsometry, predualDualCLM]

@[simp]
theorem predualDualEquiv_symm_eq_postcomp (U : Opens E)
    (φ : StrongDual ℂ (geometricPredual U)) :
    (predualDualEquiv U).symm φ = postcomp φ (mujicaMap U) := by
  have h1 : predualDualEquiv U (postcomp φ (mujicaMap U)) = φ := by
    refine continuousLinearMap_ext_mujicaMap fun x ↦ ?_
    simp only [predualDualEquiv_apply, postcomp_apply, mujicaMap_apply_coe, evalFunctional_apply]
  exact (LinearIsometryEquiv.symm_apply_eq (predualDualEquiv U)).2 h1.symm

theorem predualDualEquiv_symm_apply (U : Opens E)
    (φ : StrongDual ℂ (geometricPredual U)) (x : U) :
    ((predualDualEquiv U).symm φ : U →ᵇ ℂ) x =
      φ ((mujicaMap U : U →ᵇ geometricPredual U) x) := by
  rw [predualDualEquiv_symm_eq_postcomp, postcomp_apply]

/-- Mujica's linearization $T_f \in \mathcal{L}(\mathcal{G}^\infty(U), F)$ of a bounded
holomorphic map $f \in H^\infty(U, F)$ into a complex Banach space (`Muj-91, Thm. 2.1(c)-(d)`). -/
def linearization [CompleteSpace F] {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    geometricPredual U →L[ℂ] F :=
  (Finsupp.linearCombination ℂ (fun x : U ↦ (f : U →ᵇ F) x)).extendOfNorm
    (Finsupp.linearCombination ℂ (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x))

private lemma finsupp_eval_linearCombination {U : Opens E}
    (f : boundedHolomorphicFunctions F U) (yStar : StrongDual ℂ F) (c : U →₀ ℂ) :
    (Finsupp.linearCombination ℂ
        (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) c :
        StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) (postcomp yStar f) =
      yStar (Finsupp.linearCombination ℂ (fun x : U ↦ (f : U →ᵇ F) x) c) := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b c _ _ ih =>
    simp only [map_add, map_smul, Finsupp.linearCombination_single, Submodule.coe_add,
      Submodule.coe_smul, add_apply, smul_apply, smul_eq_mul, mujicaMap_apply_coe,
      evalFunctional_apply, postcomp_apply, ih]

private lemma linearization_finsupp_bound {U : Opens E} (f : boundedHolomorphicFunctions F U)
    (c : U →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun x : U ↦ (f : U →ᵇ F) x) c‖ ≤
      ‖f‖ * ‖Finsupp.linearCombination ℂ
        (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) c‖ := by
  set v : F := Finsupp.linearCombination ℂ (fun x : U ↦ (f : U →ᵇ F) x) c
  by_cases hv : v = 0
  · simp only [hv, norm_zero]
    positivity
  · obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.2 hv)
    let g : boundedHolomorphicFunctions ℂ U := postcomp yStar f
    have hg_norm : ‖g‖ ≤ ‖f‖ := by
      refine (norm_postcomp_apply_le yStar f).trans ?_
      rw [hyStar_norm, one_mul]
    have heval := finsupp_eval_linearCombination f yStar c
    have hnorm_v : ‖yStar v‖ = ‖v‖ := by
      rw [hyStar_val]
      simp
    calc ‖v‖ = ‖yStar v‖ := hnorm_v.symm
      _ = ‖(Finsupp.linearCombination ℂ
            (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) c :
            StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) g‖ := congrArg norm heval.symm
      _ ≤ ‖Finsupp.linearCombination ℂ
            (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) c‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ g
      _ ≤ ‖Finsupp.linearCombination ℂ
            (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) c‖ * ‖f‖ := by gcongr
      _ = ‖f‖ * ‖Finsupp.linearCombination ℂ
            (fun x : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) x) c‖ := mul_comm _ _

/-- Factorization identity $T_f(g_U(x)) = f(x)$ (`Muj-91, Thm. 2.1(c)`). -/
@[simp]
theorem linearization_apply_mujicaMap [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) (x : U) :
    linearization f ((mujicaMap U : U →ᵇ geometricPredual U) x) = (f : U →ᵇ F) x := by
  have heq := LinearMap.extendOfNorm_eq (denseRange_linearCombination_mujicaMap U)
    ⟨‖f‖, linearization_finsupp_bound f⟩ (Finsupp.single x (1 : ℂ))
  have hL : (Finsupp.linearCombination ℂ (fun y : U ↦ (f : U →ᵇ F) y))
      (Finsupp.single x (1 : ℂ)) = (f : U →ᵇ F) x := by simp
  have hR : (Finsupp.linearCombination ℂ
      (fun y : U ↦ (mujicaMap U : U →ᵇ geometricPredual U) y)) (Finsupp.single x (1 : ℂ)) =
      (mujicaMap U : U →ᵇ geometricPredual U) x := by simp
  rw [hL, hR] at heq
  exact heq

/-- Factorization identity $T_f \circ g_U = f$ in $H^\infty(U, F)$. -/
@[simp]
theorem postcomp_linearization_mujicaMap [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    postcomp (G := geometricPredual U) (linearization (U := U) f) (mujicaMap U) = f :=
  Subtype.ext (BoundedContinuousFunction.ext fun x ↦ by
    rw [postcomp_apply, linearization_apply_mujicaMap f x])

/-- Uniqueness of the linearization $T_f$ (`Muj-91, Thm. 2.1(c)`). -/
theorem eq_linearization_of_comp_mujicaMap [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) {T : geometricPredual U →L[ℂ] F}
    (hT : ∀ x : U, T ((mujicaMap U : U →ᵇ geometricPredual U) x) = (f : U →ᵇ F) x) :
    T = linearization f :=
  continuousLinearMap_ext_mujicaMap fun x ↦ (hT x).trans (linearization_apply_mujicaMap f x).symm

/-- Isometric norm equality $\|T_f\| = \|f\|_\infty$ (`Muj-91, Thm. 2.1(c)`). -/
@[simp]
theorem norm_linearization [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    ‖linearization f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.opNorm_extendOfNorm_le (denseRange_linearCombination_mujicaMap U)
      (norm_nonneg f) (linearization_finsupp_bound f)
  · rw [← Submodule.norm_coe f]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg (linearization f))).2 fun x ↦ ?_
    calc ‖(f : U →ᵇ F) x‖
        = ‖linearization f ((mujicaMap U : U →ᵇ geometricPredual U) x)‖ := by
          rw [linearization_apply_mujicaMap f x]
      _ ≤ ‖linearization f‖ * ‖(mujicaMap U : U →ᵇ geometricPredual U) x‖ :=
          (linearization f).le_opNorm _
      _ = ‖linearization f‖ := by rw [norm_mujicaMap_apply U x, mul_one]

@[simp]
theorem linearization_zero [CompleteSpace F] (U : Opens E) :
    linearization (0 : boundedHolomorphicFunctions F U) = 0 :=
  (eq_linearization_of_comp_mujicaMap (U := U) (F := F) 0 fun _ ↦ by simp).symm

@[simp]
theorem linearization_add [CompleteSpace F] {U : Opens E}
    (f₁ f₂ : boundedHolomorphicFunctions F U) :
    linearization (f₁ + f₂) = linearization f₁ + linearization f₂ :=
  (eq_linearization_of_comp_mujicaMap (f₁ + f₂) fun x ↦ by
    simp only [add_apply, linearization_apply_mujicaMap]
    rfl).symm

@[simp]
theorem linearization_sub [CompleteSpace F] {U : Opens E}
    (f₁ f₂ : boundedHolomorphicFunctions F U) :
    linearization (f₁ - f₂) = linearization f₁ - linearization f₂ :=
  (eq_linearization_of_comp_mujicaMap (f₁ - f₂) fun x ↦ by
    simp only [sub_apply, linearization_apply_mujicaMap]
    rfl).symm

@[simp]
theorem linearization_smul [CompleteSpace F] {U : Opens E} (c : ℂ)
    (f : boundedHolomorphicFunctions F U) :
    linearization (c • f) = c • linearization f :=
  (eq_linearization_of_comp_mujicaMap (c • f) fun x ↦ by
    simp only [smul_apply, linearization_apply_mujicaMap]
    rfl).symm

/-- Linearization postcomposition law $T_{S \circ f} = S \circ T_f$. -/
theorem linearization_postcomp [CompleteSpace F] [CompleteSpace G] {U : Opens E}
    (S : F →L[ℂ] G) (f : boundedHolomorphicFunctions F U) :
    linearization (postcomp S f) = S.comp (linearization f) :=
  (eq_linearization_of_comp_mujicaMap (postcomp S f) fun x ↦ by
    simp only [ContinuousLinearMap.comp_apply, linearization_apply_mujicaMap, postcomp_apply]).symm

end LinearizationTheorem

section LinearizationEquivSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def linearizationLI (U : Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    boundedHolomorphicFunctions F U →ₗᵢ[ℂ] (geometricPredual U →L[ℂ] F) where
  toFun := linearization
  map_add' := linearization_add
  map_smul' := linearization_smul
  norm_map' := norm_linearization

/-- Mujica's isometric isomorphism $H^\infty(U, F) \simeq_{\mathrm{li}}
\mathcal{L}(\mathcal{G}^\infty(U), F)$ (`Muj-91, Thm. 2.1(d)`). -/
def linearizationEquiv (U : Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    boundedHolomorphicFunctions F U ≃ₗᵢ[ℂ] (geometricPredual U →L[ℂ] F) :=
  LinearIsometryEquiv.ofSurjective (linearizationLI U F) fun T ↦
    ⟨postcomp T (mujicaMap U),
      (eq_linearization_of_comp_mujicaMap (postcomp T (mujicaMap U)) fun x ↦ by
        rw [postcomp_apply]).symm⟩

@[simp]
theorem linearizationEquiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    linearizationEquiv U F f = linearization f := by
  change (linearizationLI U F) f = linearization f
  rfl

@[simp]
theorem linearizationEquiv_symm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Opens E} (T : geometricPredual U →L[ℂ] F) :
    (linearizationEquiv U F).symm T = postcomp (G := geometricPredual U) T (mujicaMap U) := by
  have h1 : linearizationEquiv U F (postcomp (G := geometricPredual U) T (mujicaMap U)) = T := by
    rw [linearizationEquiv_apply]
    exact (eq_linearization_of_comp_mujicaMap (postcomp (G := geometricPredual U) T (mujicaMap U))
      fun x ↦ by rw [postcomp_apply]).symm
  exact (LinearIsometryEquiv.symm_apply_eq (linearizationEquiv U F)).2 h1.symm

end LinearizationEquivSection

/-! ### 4. Predual pullback $\widehat{h}$ and holomorphic transpose $f^t$ -/

section PullbackAndTranspose

variable {H E G F : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Predual pullback $\widehat{h} : \mathcal{G}^\infty(V) \to \mathcal{G}^\infty(U)$ induced by a
holomorphic map $h : V \to U$, satisfying $\widehat{h} \circ g_V = g_U \circ h$
(`JimRuiSep-22, Cor. 1.4`). -/
def predualMap {V : Opens H} {U : Opens E} (h : H → E) (hh : DifferentiableOn ℂ h V)
    (hUV : Set.MapsTo h V U) :
    geometricPredual V →L[ℂ] geometricPredual U :=
  linearization (compHolomorphic h hh hUV (mujicaMap U))

@[simp]
theorem predualMap_apply_mujicaMap {V : Opens H} {U : Opens E} (h : H → E)
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U) (x : V) :
    predualMap h hh hUV ((mujicaMap V : V →ᵇ geometricPredual V) x) =
      (mujicaMap U : U →ᵇ geometricPredual U) ⟨h x.val, hUV x.property⟩ := by
  simp [predualMap]

/-- The predual pullback $\widehat{h}$ is contractive: $\|\widehat{h}\| \le 1$. -/
theorem norm_predualMap_le {V : Opens H} {U : Opens E} (h : H → E)
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U) :
    ‖predualMap h hh hUV‖ ≤ 1 := by
  rw [predualMap, norm_linearization]
  exact (norm_compHolomorphic_apply_le hh hUV _).trans (norm_mujicaMap_le U)

/-- When $V$ is nonempty, $\|\widehat{h}\| = 1$ (`JimRuiSep-22, Cor. 1.4`). -/
@[simp]
theorem norm_predualMap_of_nonempty {V : Opens H} {U : Opens E} (hV : (V : Set H).Nonempty)
    (h : H → E) (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U) :
    ‖predualMap h hh hUV‖ = 1 := by
  refine le_antisymm (norm_predualMap_le h hh hUV) ?_
  obtain ⟨z, hz⟩ := hV
  have h1 : ‖predualMap h hh hUV ((mujicaMap V : V →ᵇ geometricPredual V) ⟨z, hz⟩)‖ = 1 := by
    rw [predualMap_apply_mujicaMap, norm_mujicaMap_apply]
  have h2 := (predualMap h hh hUV).le_opNorm ((mujicaMap V : V →ᵇ geometricPredual V) ⟨z, hz⟩)
  rw [h1, norm_mujicaMap_apply, mul_one] at h2
  exact h2

/-- Naturality of linearization under holomorphic pullback:
$T_{f \circ h} = T_f \circ \widehat{h}$. -/
theorem linearization_compHolomorphic [CompleteSpace F] {V : Opens H} {U : Opens E}
    (h : H → E) (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (f : boundedHolomorphicFunctions F U) :
    linearization (compHolomorphic h hh hUV f) =
      (linearization f).comp (predualMap h hh hUV) :=
  (eq_linearization_of_comp_mujicaMap (compHolomorphic h hh hUV f) fun x ↦ by
    simp only [ContinuousLinearMap.comp_apply, predualMap_apply_mujicaMap,
      linearization_apply_mujicaMap, compHolomorphic_apply]).symm

/-- Holomorphic transpose $f^t : F^* \to H^\infty(U)$ defined by $f^t(y^*) = y^* \circ f$
(`AroSch-76`; `Rya-88`; `JimRuiSep-22, Prop. 1.11`). -/
def transpose {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    StrongDual ℂ F →L[ℂ] boundedHolomorphicFunctions ℂ U :=
  LinearMap.mkContinuous
    { toFun yStar := postcomp yStar f
      map_add' y₁ y₂ := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by simp)
      map_smul' c y := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by simp) }
    ‖f‖ fun yStar ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm ‖f‖]
      exact norm_postcomp_apply_le yStar f

@[simp]
theorem transpose_apply {U : Opens E} (f : boundedHolomorphicFunctions F U)
    (yStar : StrongDual ℂ F) (z : U) :
    (transpose f yStar : U →ᵇ ℂ) z = yStar ((f : U →ᵇ F) z) := by
  simp [transpose]

/-- The operator norm of the holomorphic transpose equals $\|f\|_\infty$
(`JimRuiSep-22, Prop. 1.11`). -/
@[simp]
theorem norm_transpose {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    ‖transpose f‖ = ‖f‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _) ?_
  rw [← Submodule.norm_coe]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun z ↦ ?_
  by_cases hfz : (f : U →ᵇ F) z = 0
  · simp [hfz]
  · obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector ℂ ((f : U →ᵇ F) z)
      (norm_ne_zero_iff.2 hfz)
    have hnorm_fz : ‖yStar ((f : U →ᵇ F) z)‖ = ‖(f : U →ᵇ F) z‖ := by
      rw [hyStar_val]; simp
    calc ‖(f : U →ᵇ F) z‖ = ‖yStar ((f : U →ᵇ F) z)‖ := hnorm_fz.symm
      _ = ‖(transpose f yStar : U →ᵇ ℂ) z‖ := by rw [transpose_apply]
      _ ≤ ‖(transpose f yStar : U →ᵇ ℂ)‖ := BoundedContinuousFunction.norm_coe_le_norm _ z
      _ = ‖transpose f yStar‖ := Submodule.norm_coe (transpose f yStar)
      _ ≤ ‖transpose f‖ * ‖yStar‖ := (transpose f).le_opNorm yStar
      _ = ‖transpose f‖ := by rw [hyStar_norm, mul_one]

/-- Commutation $J_U \circ f^t = (T_f)^*$ (`JimRuiSep-22, Prop. 1.11`). -/
theorem predualDualEquiv_comp_transpose [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    (predualDualEquiv U).toLinearIsometry.toContinuousLinearMap.comp (transpose f) =
      ContinuousLinearMap.precomp ℂ (linearization f) := by
  apply ContinuousLinearMap.ext
  intro yStar
  refine continuousLinearMap_ext_mujicaMap fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, predualDualEquiv_apply, mujicaMap_apply_coe,
    evalFunctional_apply, transpose_apply, ContinuousLinearMap.precomp_apply,
    linearization_apply_mujicaMap]

/-- Factorization $f^t = J_U^{-1} \circ (T_f)^*$ (`JimRuiSep-22, Prop. 1.11`). -/
theorem transpose_eq_symm_comp_precomp [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    transpose f =
      (predualDualEquiv U).symm.toLinearIsometry.toContinuousLinearMap.comp
        (ContinuousLinearMap.precomp ℂ (linearization f)) := by
  apply ContinuousLinearMap.ext
  intro yStar
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, predualDualEquiv_symm_apply,
    ContinuousLinearMap.precomp_apply, linearization_apply_mujicaMap, transpose_apply]

/-- Functoriality $(S \circ f)^t = f^t \circ S^*$ for $S \in \mathcal{L}(G, F)$ and
$f \in H^\infty(U, G)$. -/
theorem transpose_postcomp {U : Opens E} (S : G →L[ℂ] F)
    (g : boundedHolomorphicFunctions G U) :
    transpose (postcomp S g) = (transpose g).comp (ContinuousLinearMap.precomp ℂ S) := by
  apply ContinuousLinearMap.ext
  intro yStar
  ext z
  simp

/-- Functoriality $(f \circ h)^t = h^\sharp \circ f^t$ under holomorphic pullback. -/
theorem transpose_compHolomorphic {V : Opens H} {U : Opens E} (h : H → E)
    (hh : DifferentiableOn ℂ h V) (hUV : Set.MapsTo h V U)
    (f : boundedHolomorphicFunctions F U) :
    transpose (compHolomorphic h hh hUV f) =
      (compHolomorphic h hh hUV).comp (transpose f) := by
  apply ContinuousLinearMap.ext
  intro yStar
  ext z
  simp

end PullbackAndTranspose

/-! ### 5. Closed unit ball hull theorem and range-type operator characterizations -/

section HullAndRangeCharacterizations

open NormedSpace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma norm_extendRCLike_le_one_of_balanced {M : Type*} [SeminormedAddCommGroup M]
    [NormedSpace ℂ M] {C : Set M} (hC_bal : Balanced ℂ C) (L₁ : M →L[ℝ] ℝ)
    (hL₁ : ∀ y ∈ C, L₁ y < 1) {y : M} (hy : y ∈ C) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) L₁ y‖ ≤ 1 := by
  set Φ : M →L[ℂ] ℂ := StrongDual.extendRCLike (𝕜 := ℂ) L₁
  by_cases h0 : Φ y = 0
  · simp [h0]
  · have hnorm_ne : ‖Φ y‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    set θ : ℂ := star (Φ y) / (‖Φ y‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      simp only [θ, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, div_self hnorm_ne]
    have hθy : θ • y ∈ C := hC_bal.smul_mem hθ_norm.le hy
    have hprod : θ * Φ y = (‖Φ y‖ : ℂ) := by
      have hc : star (Φ y) * Φ y = (‖Φ y‖ : ℂ) * (‖Φ y‖ : ℂ) := by
        simpa [Complex.star_def, pow_two] using Complex.conj_mul' (Φ y)
      calc θ * Φ y = (star (Φ y) * Φ y) / (‖Φ y‖ : ℂ) := div_mul_eq_mul_div _ _ _
        _ = ((‖Φ y‖ : ℂ) * (‖Φ y‖ : ℂ)) / (‖Φ y‖ : ℂ) := by rw [hc]
        _ = (‖Φ y‖ : ℂ) := mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_ne)
    have hre : L₁ (θ • y) = ‖Φ y‖ := by
      have h1 : RCLike.re (Φ (θ • y)) = L₁ (θ • y) :=
        StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L₁ (θ • y)
      rw [← h1, map_smul, smul_eq_mul, hprod]
      simp
    exact (hre ▸ hL₁ (θ • y) hθy).le

private lemma opNorm_le_one_of_forall_mujicaMap_le_one (U : Opens E)
    (Φ : StrongDual ℂ (geometricPredual U))
    (hΦ_pt : ∀ x : U, ‖Φ ((mujicaMap U : U →ᵇ geometricPredual U) x)‖ ≤ 1) :
    ‖Φ‖ ≤ 1 := by
  let f : boundedHolomorphicFunctions ℂ U := postcomp Φ (mujicaMap U)
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [← Submodule.norm_coe f]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ ?_
    rw [postcomp_apply]
    exact hΦ_pt x
  have hΦ_eq : Φ = predualDualCLM U f := by
    refine continuousLinearMap_ext_mujicaMap fun x ↦ ?_
    change Φ ((mujicaMap U : U →ᵇ geometricPredual U) x) =
      ((mujicaMap U : U →ᵇ geometricPredual U) x :
        StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) f
    rw [mujicaMap_apply_coe, evalFunctional_apply, postcomp_apply]
  rw [hΦ_eq, norm_predualDualCLM_eq]
  exact hf_norm

private lemma exists_complex_dual_gt_one_of_notMem_closure_complexAbsConvexHull
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {S : Set M} (hS : S.Nonempty)
    {γ : M} (hγ : γ ∉ closure (complexAbsConvexHull S)) :
    ∃ Φ : StrongDual ℂ M, (∀ y ∈ closure (complexAbsConvexHull S), ‖Φ y‖ ≤ 1) ∧ 1 < ‖Φ γ‖ := by
  set C : Set M := closure (complexAbsConvexHull S)
  have hC_conv : Convex ℝ C := (convex_complexAbsConvexHull).closure
  have hC_bal : Balanced ℂ C := balanced_closure_complexAbsConvexHull
  obtain ⟨L, u, hLu, hLγ⟩ := geometric_hahn_banach_closed_point hC_conv isClosed_closure hγ
  have h0C : (0 : M) ∈ C := subset_closure (zero_mem_complexAbsConvexHull hS)
  have hu_pos : 0 < u := by simpa using hLu 0 h0C
  let L₁ : M →L[ℝ] ℝ := u⁻¹ • L
  have hL₁_lt (y : M) (hy : y ∈ C) : L₁ y < 1 := by
    change u⁻¹ * L y < 1
    rw [← div_eq_inv_mul, div_lt_one hu_pos]
    exact hLu y hy
  have hL₁_gt : 1 < L₁ γ := by
    change 1 < u⁻¹ * L γ
    rw [← div_eq_inv_mul, one_lt_div hu_pos]
    exact hLγ
  let Φ : StrongDual ℂ M := StrongDual.extendRCLike (𝕜 := ℂ) L₁
  refine ⟨Φ, fun y hy ↦ norm_extendRCLike_le_one_of_balanced hC_bal L₁ hL₁_lt hy, ?_⟩
  have hre : L₁ γ = RCLike.re (Φ γ) := (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L₁ γ).symm
  exact hL₁_gt.trans_le (hre ▸ Complex.re_le_norm (Φ γ))

/-- Mujica's unit ball theorem (`Muj-91, Thm. 2.1(c)`): when $U$ is nonempty, the closed unit ball
of $\mathcal{G}^\infty(U)$ lies in the closed complex balanced convex hull of $g_U(U)$. -/
theorem closedBall_subset_closure_complexAbsConvexHull_mujicaMap {U : Opens E}
    (hU : (U : Set E).Nonempty) :
    Metric.closedBall (0 : geometricPredual U) 1 ⊆
      closure (complexAbsConvexHull (Set.range (mujicaMap U : U →ᵇ geometricPredual U))) := by
  intro γ hγ
  by_contra hnot
  have hrange_ne : (Set.range (mujicaMap U : U →ᵇ geometricPredual U)).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨Φ, hΦ_C, hΦ_γ⟩ :=
    exists_complex_dual_gt_one_of_notMem_closure_complexAbsConvexHull hrange_ne hnot
  have hΦ_norm : ‖Φ‖ ≤ 1 := opNorm_le_one_of_forall_mujicaMap_le_one U Φ fun x ↦
    hΦ_C _ (subset_closure (subset_complexAbsConvexHull ⟨x, rfl⟩))
  have hΦ_le : ‖Φ γ‖ ≤ 1 := calc
    ‖Φ γ‖ ≤ ‖Φ‖ * ‖γ‖ := Φ.le_opNorm γ
    _ ≤ 1 * 1 := mul_le_mul hΦ_norm (mem_closedBall_zero_iff.1 hγ) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
  linarith

/-- The range of $f \in H^\infty(U, F)$ is contained in $T_f(B_{\mathcal{G}^\infty(U)})$. -/
theorem range_subset_linearization_image_closedBall [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    Set.range (f : U →ᵇ F) ⊆ linearization f '' Metric.closedBall 0 1 := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(mujicaMap U : U →ᵇ geometricPredual U) x, ?_, linearization_apply_mujicaMap f x⟩
  rw [mem_closedBall_zero_iff, norm_mujicaMap_apply]

/-- For nonempty $U$, $T_f(B_{\mathcal{G}^\infty(U)})$ lies in the closed balanced convex hull
of $f(U)$ (`Muj-91, Thm. 2.1(c)`). -/
theorem linearization_image_closedBall_subset_closure_complexAbsConvexHull [CompleteSpace F]
    {U : Opens E} (hU : (U : Set E).Nonempty) (f : boundedHolomorphicFunctions F U) :
    linearization f '' Metric.closedBall 0 1 ⊆
      closure (complexAbsConvexHull (Set.range (f : U →ᵇ F))) := by
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ_mem := closedBall_subset_closure_complexAbsConvexHull_mujicaMap hU hγ
  have himg : linearization f ''
      closure (complexAbsConvexHull (Set.range (mujicaMap U : U →ᵇ geometricPredual U))) ⊆
      closure (complexAbsConvexHull (Set.range (f : U →ᵇ F))) := by
    refine (image_closure_subset_closure_image (linearization f).continuous).trans
      (closure_mono ?_)
    have hbal : Balanced ℂ (complexAbsConvexHull (Set.range (f : U →ᵇ F))) :=
      balanced_complexAbsConvexHull
    have hconv : Convex ℝ (complexAbsConvexHull (Set.range (f : U →ᵇ F))) :=
      convex_complexAbsConvexHull
    have hbal_pre : Balanced ℂ
        ((linearization f) ⁻¹' complexAbsConvexHull (Set.range (f : U →ᵇ F))) :=
      balanced_iff_smul_mem.2 fun a ha y hy ↦ by
        rw [Set.mem_preimage, map_smul]
        exact hbal.smul_mem ha hy
    have hconv_pre : Convex ℝ
        ((linearization f) ⁻¹' complexAbsConvexHull (Set.range (f : U →ᵇ F))) := by
      intro x hx y hy a b ha hb hab
      rw [Set.mem_preimage, map_add, ContinuousLinearMap.map_smul_of_tower,
        ContinuousLinearMap.map_smul_of_tower]
      exact hconv hx hy ha hb hab
    rintro _ ⟨η, hη, rfl⟩
    refine complexAbsConvexHull_min ?_ hbal_pre hconv_pre hη
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, linearization_apply_mujicaMap]
    exact subset_complexAbsConvexHull ⟨x, rfl⟩
  exact himg ⟨γ, hγ_mem, rfl⟩

/-- Unconditional hull inclusion holding even when $U = \emptyset$:
$T_f(B_{\mathcal{G}^\infty(U)}) \subseteq
\overline{\mathrm{aco}}(\{0\} \cup f(U))$. -/
theorem linearization_image_closedBall_subset_closure_complexAbsConvexHull_insert_zero
    [CompleteSpace F] {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    linearization f '' Metric.closedBall 0 1 ⊆
      closure (complexAbsConvexHull (insert 0 (Set.range (f : U →ᵇ F)))) := by
  rcases (U : Set E).eq_empty_or_nonempty with hU | hU
  · rintro _ ⟨γ, _, rfl⟩
    have hsub : IsEmpty U := ⟨fun x ↦ by
      have hx : (x : E) ∈ (U : Set E) := x.property
      rw [hU] at hx
      exact hx⟩
    have hdom : Subsingleton (geometricPredual U) := by
      refine ⟨fun a b ↦ ?_⟩
      have ha : (a : StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) = 0 := by
        ext g; have hg : g = 0 := Subtype.ext (BoundedContinuousFunction.ext fun x ↦ hsub.elim x)
        simp [hg]
      have hb : (b : StrongDual ℂ (boundedHolomorphicFunctions ℂ U)) = 0 := by
        ext g; have hg : g = 0 := Subtype.ext (BoundedContinuousFunction.ext fun x ↦ hsub.elim x)
        simp [hg]
      exact Subtype.ext (ha.trans hb.symm)
    rw [Subsingleton.elim γ 0, map_zero]
    exact subset_closure (subset_complexAbsConvexHull (Set.mem_insert 0 _))
  · exact (linearization_image_closedBall_subset_closure_complexAbsConvexHull hU f).trans
      (closure_mono (complexAbsConvexHull_mono (Set.subset_insert 0 _)))

private lemma insert_zero_range_subset_linearization_image_closedBall [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    insert (0 : F) (Set.range (f : U →ᵇ F)) ⊆ linearization f '' Metric.closedBall 0 1 := by
  rintro y (rfl | hy)
  · exact ⟨0, mem_closedBall_self zero_le_one, map_zero _⟩
  · exact range_subset_linearization_image_closedBall f hy

/-- Range equality for finite-rank bounded holomorphic mappings: when
$\mathrm{span}_{\mathbb{C}}(f(U))$ is finite-dimensional, it equals $\mathrm{ran}(T_f)$. -/
theorem range_linearization_eq_span_of_finiteDimensional [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (f : U →ᵇ F)))) :
    LinearMap.range (linearization f : geometricPredual U →ₗ[ℂ] F) =
      Submodule.span ℂ (Set.range (f : U →ᵇ F)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    have hclosed : IsClosed (Submodule.span ℂ (Set.range (f : U →ᵇ F)) : Set F) :=
      Submodule.isClosed_of_finiteDimensional _
    have hsub : (Submodule.span ℂ (Set.range (mujicaMap U : U →ᵇ geometricPredual U)) :
        Set (geometricPredual U)) ⊆
        (linearization f) ⁻¹' (Submodule.span ℂ (Set.range (f : U →ᵇ F)) : Set F) := by
      intro η hη
      refine Submodule.span_induction (p := fun η _ ↦ linearization f η ∈
          Submodule.span ℂ (Set.range (f : U →ᵇ F))) ?_ ?_ ?_ ?_ hη
      · rintro _ ⟨x, rfl⟩
        rw [linearization_apply_mujicaMap]
        exact Submodule.subset_span ⟨x, rfl⟩
      · simp
      · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro a u _ hu; rw [map_smul]; exact Submodule.smul_mem _ a hu
    have hcl := closure_minimal hsub (hclosed.preimage (linearization f).continuous)
    rw [(dense_span_range_mujicaMap U).closure_eq] at hcl
    exact hcl (Set.mem_univ γ)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(mujicaMap U : U →ᵇ geometricPredual U) x, linearization_apply_mujicaMap f x⟩

/-- Characterization of finite-rank linearizations (`Muj-91, Prop. 3.1`): $T_f$ has finite rank
iff $\mathrm{span}_{\mathbb{C}}(f(U))$ is finite-dimensional. -/
theorem hasFiniteRange_linearization_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    ((linearization f : geometricPredual U →ₗ[ℂ] F).HasFiniteRange) ↔
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range (f : U →ᵇ F))) := by
  refine ⟨fun hfr ↦ ?_, fun hfin ↦ ?_⟩
  · have : Module.Finite ℂ (LinearMap.range (linearization f : geometricPredual U →ₗ[ℂ] F)) :=
      Module.Finite.iff_fg.mpr hfr
    have hle : Submodule.span ℂ (Set.range (f : U →ᵇ F)) ≤
        LinearMap.range (linearization f : geometricPredual U →ₗ[ℂ] F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨(mujicaMap U : U →ᵇ geometricPredual U) x, linearization_apply_mujicaMap f x⟩
    exact Submodule.finiteDimensional_of_le hle
  · rw [LinearMap.HasFiniteRange, range_linearization_eq_span_of_finiteDimensional f hfin]
    exact Module.Finite.iff_fg.mp hfin

/-- Characterization of approximable linearizations (`Muj-91, Prop. 3.1`):
$T_f \in \overline{\mathcal{F}}(\mathcal{G}^\infty(U), F)$ iff $f$ lies in the norm closure of
finite-rank bounded holomorphic mappings. -/
theorem linearization_mem_approximableIdeal_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    linearization f ∈ closure {T : geometricPredual U →L[ℂ] F |
        (T : geometricPredual U →ₗ[ℂ] F).HasFiniteRange} ↔
      f ∈ closure {g : boundedHolomorphicFunctions F U |
        FiniteDimensional ℂ (Submodule.span ℂ (Set.range (g : U →ᵇ F)))} := by
  let Φ := linearizationEquiv U F
  let S : Set (geometricPredual U →L[ℂ] F) :=
    {T : geometricPredual U →L[ℂ] F | (T : geometricPredual U →ₗ[ℂ] F).HasFiniteRange}
  have hpre : {g : boundedHolomorphicFunctions F U |
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range (g : U →ᵇ F)))} =
      Φ.toHomeomorph ⁻¹' S := by
    ext g
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (g : U →ᵇ F))) ↔
      ((linearizationEquiv U F g : geometricPredual U →ₗ[ℂ] F).HasFiniteRange)
    rw [linearizationEquiv_apply, hasFiniteRange_linearization_iff]
  rw [hpre, ← Φ.toHomeomorph.preimage_closure]
  rfl

/-- Characterization of compact linearizations (`Muj-91, Prop. 3.4(a)`): $T_f$ is compact iff
$f(U)$ is totally bounded. -/
theorem isCompactOperator_linearization_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    IsCompactOperator (linearization f) ↔ TotallyBounded (Set.range (f : U →ᵇ F)) := by
  rw [isCompactOperator_iff_totallyBounded_of_hull
      (insert_zero_range_subset_linearization_image_closedBall f)
      (linearization_image_closedBall_subset_closure_complexAbsConvexHull_insert_zero f)]
  exact ⟨fun h ↦ h.subset (Set.subset_insert 0 _), fun h ↦ h.insert 0⟩

/-- Characterization of compact linearizations (`Muj-91, Prop. 3.4(a)`): $T_f$ is compact iff
$f(U)$ is relatively compact in $F$. -/
theorem isCompactOperator_linearization_iff_isCompact_closure [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    IsCompactOperator (linearization f) ↔ IsCompact (closure (Set.range (f : U →ᵇ F))) := by
  rw [isCompactOperator_linearization_iff]
  exact ⟨fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure,
    fun h ↦ h.totallyBounded.subset subset_closure⟩

/-- Characterization of separable linearizations (`JimRuiSep-22, Cor. 2.11`):
$T_f$ is a separable operator iff $f(U)$ is separable in $F$. -/
theorem isSeparableOperator_linearization_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    (linearization f).IsSeparableOperator ↔
      TopologicalSpace.IsSeparable (Set.range (f : U →ᵇ F)) := by
  rw [isSeparableOperator_def, isSeparable_image_closedBall_iff_of_hull
      (insert_zero_range_subset_linearization_image_closedBall f)
      (linearization_image_closedBall_subset_closure_complexAbsConvexHull_insert_zero f)]
  exact ⟨fun h ↦ h.mono (Set.subset_insert 0 _),
    fun h ↦ (Set.countable_singleton (0 : F)).isSeparable.union h⟩

private lemma isWeaklyCompactSet_insert_zero_iff {s : Set F} :
    IsWeaklyCompactSet (insert (0 : F) s) ↔ IsWeaklyCompactSet s := by
  classical
  refine ⟨fun h ↦ h.mono (Set.subset_insert 0 _), fun hs ↦ ?_⟩
  rw [isWeaklyCompactSet_iff_forall_tendsto_subseq] at hs ⊢
  intro u hu
  by_cases hinf : {n : ℕ | u n = 0}.Infinite
  · let σ : ℕ → ℕ := Nat.rec hinf.nonempty.some fun _ k ↦ (hinf.exists_gt k).choose
    have hσ_mem : ∀ n, u (σ n) = 0
      | 0 => hinf.nonempty.some_mem
      | n + 1 => (hinf.exists_gt (σ n)).choose_spec.1
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦
      (hinf.exists_gt (σ n)).choose_spec.2
    refine ⟨0, σ, hσ_mono, tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)⟩
    simp [hσ_mem n]
  · rw [Set.not_infinite] at hinf
    let N : ℕ := hinf.toFinset.sup id + 1
    have hN : ∀ m ≥ N, u m ≠ 0 := fun m hm h0 ↦ by
      have hm_lt : m < N := Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (hinf.mem_toFinset.2 h0))
      omega
    have hu_tail (n : ℕ) : u (N + n) ∈ s := by
      rcases hu (N + n) with h0 | hs_mem
      · exact False.elim (hN (N + n) (Nat.le_add_right N n) h0)
      · exact hs_mem
    obtain ⟨x, σ, hσ, hlim⟩ := hs (fun n ↦ u (N + n)) hu_tail
    refine ⟨x, fun n ↦ N + σ n, hσ.const_add N, hlim⟩

/-- Characterization of weakly compact linearizations (`Muj-91, Prop. 3.4(b)`):
$T_f$ is weakly compact iff $f(U)$ is relatively weakly compact in $F$. -/
theorem isWeaklyCompact_linearization_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    (linearization f).IsWeaklyCompact ↔ IsWeaklyCompactSet (Set.range (f : U →ᵇ F)) := by
  rw [isWeaklyCompact_iff_isWeaklyCompactSet_of_hull
      (insert_zero_range_subset_linearization_image_closedBall f)
      (linearization_image_closedBall_subset_closure_complexAbsConvexHull_insert_zero f)]
  exact isWeaklyCompactSet_insert_zero_iff

/-- Characterization of Rosenthal linearizations (`JimRuiSep-22, Cor. 2.11`):
$T_f$ is a Rosenthal operator iff $f(U)$ is a Rosenthal set in $F$. -/
theorem isRosenthalOperator_linearization_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    (linearization f).IsRosenthalOperator ↔ IsRosenthalSet (Set.range (f : U →ᵇ F)) := by
  rw [isRosenthalOperator_iff_isRosenthalSet_of_subset
      (insert_zero_range_subset_linearization_image_closedBall f)
      (linearization_image_closedBall_subset_closure_complexAbsConvexHull_insert_zero f)]
  exact ⟨fun h ↦ h.subset (Set.subset_insert 0 _),
    fun h ↦ (isRosenthalSet_singleton (0 : F)).union h⟩

/-- Characterization of Asplund linearizations (`JimRuiSep-22, Cor. 2.11`):
$T_f$ is an Asplund operator iff $f(U)$ is an Asplund set in $F$. -/
theorem isAsplundOperator_linearization_iff [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    (linearization f).IsAsplundOperator ↔ IsAsplundSet (Set.range (f : U →ᵇ F)) := by
  rw [isAsplundOperator_iff_isAsplundSet_of_subset
      (insert_zero_range_subset_linearization_image_closedBall f)
      (linearization_image_closedBall_subset_closure_complexAbsConvexHull_insert_zero f)]
  exact ⟨fun h ↦ h.subset (Set.subset_insert 0 _),
    fun h ↦ (isAsplundSet_singleton (0 : F)).union h⟩

end HullAndRangeCharacterizations

/-! ### 6. Concrete infinite-dimensional witness on the unit ball of $\ell^2$ -/

section Witnesses

open NormedSpace ContinuousLinearMap

/-- Infinite-dimensional witness on the open unit ball of $H = \ell^2(\mathbb{N}, \mathbb{C})$:
the inclusion $f(x) = x$ belongs to $H^\infty(B_H, H)$ with $\|f\|_\infty = 1$, its linearization
$T_f : \mathcal{G}^\infty(B_H) \to H$ is weakly compact and separable (and hence Rosenthal and
Asplund), yet $T_f$ is not compact. -/
theorem id_ball_lp_two_linearization_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let B : Opens H := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let f : boundedHolomorphicFunctions H B :=
      of B id differentiableOn_id 1 (fun _ hz ↦ (mem_ball_zero_iff.1 hz).le)
    ‖f‖ = 1 ∧
    ‖linearization f‖ = 1 ∧
    ‖transpose f‖ = 1 ∧
    (linearization f).IsWeaklyCompact ∧
    (linearization f).IsSeparableOperator ∧
    (linearization f).IsRosenthalOperator ∧
    (linearization f).IsAsplundOperator ∧
    ¬ IsCompactOperator (linearization f) := by
  intro H B f
  have hf_range : Set.range (f : B →ᵇ H) = Metric.ball (0 : H) 1 := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨⟨z, hz⟩, ?_⟩⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      rw [of_apply, id_eq]
      exact hw
    · rw [of_apply, id_eq]
  have hf_norm : ‖f‖ = 1 := by
    rw [← Submodule.norm_coe]
    refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).2 fun z ↦ ?_) ?_
    · rw [of_apply, id_eq]
      exact (mem_ball_zero_iff.1 z.property).le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ 1 ≤ δ + ε := by
        rcases le_or_gt 1 ε with _ | _
        · exact ⟨0, le_rfl, zero_lt_one, by linarith⟩
        · exact ⟨1 - ε / 2, by linarith, by linarith, by linarith⟩
      have hv_mem : δ • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∈ B := by
        rw [Opens.mem_mk, mem_ball_zero_iff, norm_smul,
          lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one,
          Real.norm_of_nonneg hδ0, mul_one]
        exact hδ1
      have hv_norm :=
        BoundedContinuousFunction.norm_coe_le_norm (f : B →ᵇ H) ⟨_, hv_mem⟩
      have hval : ‖(f : B →ᵇ H) ⟨δ • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), hv_mem⟩‖ =
          δ := by
        rw [of_apply, id_eq, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
          norm_one, Real.norm_of_nonneg hδ0, mul_one]
      rw [hval] at hv_norm
      linarith
  have hwc : (linearization f).IsWeaklyCompact := by
    rw [isWeaklyCompact_linearization_iff, hf_range]
    have hid : IsWeaklyCompactSet ((ContinuousLinearMap.id ℂ H) '' Metric.closedBall 0 1) := by
      rw [isWeaklyCompactSet_iff, ← isWeaklyCompact_def, ← mem_weaklyCompactIdeal_iff]
      exact id_mem_weaklyCompactIdeal_lp_two
    exact hid.mono (by simpa using Metric.ball_subset_closedBall)
  have hsep : (linearization f).IsSeparableOperator := by
    rw [isSeparableOperator_linearization_iff, hf_range]
    have : TopologicalSpace.SeparableSpace H := lp.separableSpace (p := 2) (by simp)
    exact IsSeparable.of_separableSpace _
  have hros : (linearization f).IsRosenthalOperator := hwc.isRosenthalOperator
  have hasp : (linearization f).IsAsplundOperator := hwc.isAsplundOperator
  have hncomp : ¬ IsCompactOperator (linearization f) := by
    rw [isCompactOperator_linearization_iff_isCompact_closure, hf_range,
      closure_ball 0 one_ne_zero]
    intro hcomp
    have hfin : FiniteDimensional ℂ H :=
      FiniteDimensional.of_isCompact_closedBall ℂ one_pos hcomp
    exact Module.Finite.not_linearIndependent_of_infinite
      (fun i : ℕ ↦ lp.single 2 i (1 : ℂ))
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℂ) (p := 2))
  exact ⟨hf_norm, by rw [norm_linearization, hf_norm], by rw [norm_transpose, hf_norm],
    hwc, hsep, hros, hasp, hncomp⟩

end Witnesses

end TauCeti.BoundedHolomorphicFunctions

end
