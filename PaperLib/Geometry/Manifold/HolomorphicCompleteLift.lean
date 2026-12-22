/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.HolomorphicVectorField
public import PaperLib.Geometry.Manifold.RealCompleteLift
public import PaperLib.Geometry.Manifold.TangentAlmostComplex

import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Complex Complete Lifts and Vertical Lifts on Holomorphic Tangent Bundles

Complex complete lifts and vertical lifts of $(1,0)$-vector fields on a complex manifold $M$ to
the holomorphic tangent bundle $T^{1,0}M$, coordinate and trivialization formulas, holomorphicity,
$J$-commutation, full Lie bracket algebra ($[\widetilde{U}, \widetilde{V}] = \widetilde{[U, V]}$,
$[\widetilde{U}, V^{\mathrm{vert}}] = [U, V]^{\mathrm{vert}}$,
$[U^{\mathrm{vert}}, V^{\mathrm{vert}}] = 0$), frame product rules, and witnesses on $\mathbb{C}$.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Manifold.completeLift`: complex complete lift $\widetilde{V}$ of a $(1,0)$-vector field
  $V$ on $M$ to $T^{1,0}M$.
- `Manifold.completeLiftOfReal`: complex complete lift $\widetilde{X^\#}$ of a real vector field
  $X$ on $M$ to $T^{1,0}M$.
- `Manifold.verticalLiftComplex`: vertical lift $V^{\mathrm{vert}}$ of a $(1,0)$-vector field
  $V$ on $M$ to $T^{1,0}M$.
- `Manifold.completeLiftSection`: bundled holomorphic section of $T^{1,0}(T^{1,0}M) \to T^{1,0}M$
  for $\widetilde{V}$.

## Main results

- `Manifold.completeLift_def`, `Manifold.completeLiftOfReal_def`,
  `Manifold.completeLiftOfReal_realVectorField`, `Manifold.verticalLiftComplex_def`,
  `Manifold.verticalLiftComplex_apply`, `Manifold.verticalLiftComplex_add`,
  `Manifold.verticalLiftComplex_smul`, `Manifold.contMDiff_verticalLiftComplex`:
  definitional identities, algebraic laws, and holomorphicity of $V^{\mathrm{vert}}$.
- `Manifold.completeLift_eq_completeLiftReal`, `Manifold.trivializationAt_completeLift`,
  `Manifold.mpullback_extChartAt_symm_completeLift`, `Manifold.completeLift_apply`: coordinate and
  trivialization formulas for $\widetilde{V}$.
- `Manifold.contMDiff_completeLift`, `Manifold.mdifferentiable_completeLift`,
  `Manifold.completeLiftSection_def`, `Manifold.completeLiftSection_apply`: holomorphicity and
  section evaluation for $\widetilde{V}$.
- `Manifold.mfderiv_proj_completeLift`, `Manifold.completeLift_add`, `Manifold.completeLift_smul`,
  `Manifold.completeLiftReal_ofComplexManifold`: projection, $\mathbb{C}$-linearity, and
  $J$-commutation $\widetilde{J_M(V^\circ)} = J_{TM}(\widetilde{V^\circ})$.
- `Manifold.mlieBracket_completeLift`, `Manifold.mlieBracket_completeLift_verticalLiftComplex`,
  `Manifold.mlieBracket_verticalLiftComplex`: Lie bracket algebra of complete and vertical lifts.
- `Manifold.completeLift_smul_fun`, `Manifold.completeLift_sum_smul`: holomorphic function and
  frame product rules.
- `Manifold.completeLift_scaling_witness`, `Manifold.completeLift_quadratic_witness`,
  `Manifold.mlieBracket_completeLift_witness`: concrete witnesses on $\mathbb{C}$.

## References

- K. Yano and S. Ishihara, *Tangent and Cotangent Bundles: Differential Geometry*, Marcel Dekker,
  1973, Chapter I.
- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Mathematics
  1591, Springer, 1994, Chapter 2.
- K. Yano and S. Kobayashi, *Prolongations of tensor fields and connections to tangent bundles
  I — General theory*, J. Math. Soc. Japan **18** (1966), 194–210, DOI
  `10.2969/jmsj/01820194`.
- S. Kobayashi, *Differential Geometry of Complex Vector Bundles*, Princeton University Press,
  1987, DOI `10.1515/9781400858682`.
* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Set Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Manifold

open TauCeti

section ComplexCompleteLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The complex complete lift $\widetilde{V}$ of a $(1,0)$-vector field $V$ on $M$ to the
holomorphic tangent bundle $T^{1,0}M$, characterized by
$(\widetilde{V})^\circ = \widetilde{V^\circ}$ under the canonical isomorphism
$T^{1,0}M \cong TM$. -/
@[expose]
def completeLift (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) : TangentSpace 𝓘(ℂ, E).tangent p :=
  (tangentSpaceCastModel 𝓘(ℂ, E).tangent p).symm
    (tangentSpaceCastModel 𝓘(ℝ, E).tangent p
      (VectorField.mpullback 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent
        (TangentBundle.restrictScalarsDiffeomorph (E := E) ℝ M ∞)
        (completeLiftReal (realVectorField V)) p))

/-- Definitional formula for `Manifold.completeLift`. -/
theorem completeLift_def (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLift V p =
      (tangentSpaceCastModel 𝓘(ℂ, E).tangent p).symm
        (tangentSpaceCastModel 𝓘(ℝ, E).tangent p
          (VectorField.mpullback 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent
            (TangentBundle.restrictScalarsDiffeomorph (E := E) ℝ M ∞)
            (completeLiftReal (realVectorField V)) p)) :=
  rfl

/-- The complex complete lift of a real vector field $X$ on $M$ to $T^{1,0}M$, defined as
$\widetilde{X^\#}$ where $(X^\#)^\circ = X$. -/
@[expose]
def completeLiftOfReal (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) : TangentSpace 𝓘(ℂ, E).tangent p :=
  completeLift (ofRealVectorField X) p

/-- Definitional formula for `Manifold.completeLiftOfReal`. -/
theorem completeLiftOfReal_def (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLiftOfReal X p = completeLift (ofRealVectorField X) p :=
  rfl

/-- On a $(1,0)$-vector field $V$, `completeLiftOfReal (realVectorField V)` recovers
`completeLift V`. -/
@[simp, grind =]
theorem completeLiftOfReal_realVectorField (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) :
    completeLiftOfReal (realVectorField V) = completeLift V := by
  funext p
  rw [completeLiftOfReal_def, ofRealVectorField_realVectorField]

/-- The vertical lift $V^{\mathrm{vert}}$ of a $(1,0)$-vector field $V$ on $M$ to $T^{1,0}M$. -/
@[expose]
def verticalLiftComplex (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) : TangentSpace 𝓘(ℂ, E).tangent p :=
  ((0 : E), V p.proj)

/-- Pointwise evaluation of `Manifold.verticalLiftComplex`. -/
@[simp, grind =]
theorem verticalLiftComplex_apply (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    verticalLiftComplex V p = ((0 : E), V p.proj) :=
  rfl

/-- Definitional formula for `Manifold.verticalLiftComplex` (alias of
`Manifold.verticalLiftComplex_apply`). -/
theorem verticalLiftComplex_def (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    verticalLiftComplex V p = ((0 : E), V p.proj) :=
  verticalLiftComplex_apply V p

/-- Additivity of `Manifold.verticalLiftComplex`. -/
theorem verticalLiftComplex_add (U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    verticalLiftComplex (U + V) p = verticalLiftComplex U p + verticalLiftComplex V p :=
  Prod.ext (add_zero 0).symm rfl

/-- Complex scalar homogeneity of `Manifold.verticalLiftComplex`. -/
theorem verticalLiftComplex_smul (c : ℂ) (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    verticalLiftComplex (c • V) p = c • verticalLiftComplex V p :=
  Prod.ext (smul_zero c).symm rfl

private lemma trivializationAt_verticalLiftComplex
    (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p q : TangentBundle 𝓘(ℂ, E) M) (hq : q.proj ∈ (chartAt E p.proj).source) :
    (trivializationAt (E × E) (TangentSpace 𝓘(ℂ, E).tangent) p
        ⟨q, verticalLiftComplex V q⟩).2 =
      ((0 : E), (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj ⟨q.proj, V q.proj⟩).2) := by
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange 𝓘(ℂ, E).tangent q p q ((0 : E), (V q.proj : E)) = _
  rw [tangentCoordChange_tangent_apply p q hq]
  simp only [map_zero]
  refine Prod.ext rfl ?_
  change ((0 : E) + _ : E) = _
  rw [zero_add, TangentBundle.trivializationAt_apply]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- Holomorphicity of the vertical lift `Manifold.verticalLiftComplex V` on $T^{1,0}M$. -/
theorem contMDiff_verticalLiftComplex {n : ℕ∞ω} {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent n
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent n
      (fun q ↦ (⟨q, verticalLiftComplex V q⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) M))) := by
  intro p
  rw [contMDiffAt_section_iff]
  have hV_triv : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) n
      (fun q : TangentBundle 𝓘(ℂ, E) M ↦
        (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj ⟨q.proj, V q.proj⟩).2) p :=
    ((contMDiffAt_section_iff (IB := 𝓘(ℂ, E)) (E := TangentSpace 𝓘(ℂ, E))
      (s := V) p.proj).mp (hV p.proj)).comp p (contMDiffAt_proj (TangentSpace 𝓘(ℂ, E)))
  refine ((contMDiffAt_const (c := (0 : E))).prodMk_space hV_triv).congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ q : TangentBundle 𝓘(ℂ, E) M in 𝓝 p, q.proj ∈ (chartAt E p.proj).source :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E))).continuousAt.eventually
      ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))
  filter_upwards [hsrc] with q hq
  exact trivializationAt_verticalLiftComplex V p q hq

private lemma mpullback_extChartAt_symm_verticalLift (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) {w : E × E} (hw : w.1 ∈ (chartAt E p.proj).target) :
    VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
        (extChartAt 𝓘(ℂ, E).tangent p).symm (verticalLiftComplex V) w =
      ((0 : E),
       VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V w.1) := by
  have hw_tgt : w ∈ (extChartAt 𝓘(ℂ, E).tangent p).target := by
    rw [extChartAt_target]
    exact ⟨(TangentBundle.mem_chart_target_iff w p).2 hw, mem_range_self _⟩
  let q := (extChartAt 𝓘(ℂ, E).tangent p).symm w
  have hq_src : q ∈ (extChartAt 𝓘(ℂ, E).tangent p).source :=
    (extChartAt 𝓘(ℂ, E).tangent p).map_target hw_tgt
  have hq_chart : q.proj ∈ (chartAt E p.proj).source := by
    rwa [extChartAt_source, TangentBundle.mem_chart_source_iff] at hq_src
  have hmp := VectorField.mpullbackWithin_extChartAt_symm_apply
    (I := 𝓘(ℂ, E).tangent) (verticalLiftComplex V) hq_src
  rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ,
    (extChartAt 𝓘(ℂ, E).tangent p).right_inv hw_tgt] at hmp
  change (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
      (extChartAt 𝓘(ℂ, E).tangent p).symm (verticalLiftComplex V) w : E × E) =
    (trivializationAt (E × E) (TangentSpace 𝓘(ℂ, E).tangent) p
      ⟨q, verticalLiftComplex V q⟩).2 at hmp
  rw [hmp, trivializationAt_verticalLiftComplex V p q hq_chart]
  refine Prod.ext rfl ?_
  have hq1_src : q.proj ∈ (extChartAt 𝓘(ℂ, E) p.proj).source := by rwa [extChartAt_source]
  have hw1 : extChartAt 𝓘(ℂ, E) p.proj q.proj = w.1 :=
    congrArg Prod.fst ((extChartAt 𝓘(ℂ, E).tangent p).right_inv hw_tgt)
  have hmp1 := VectorField.mpullbackWithin_extChartAt_symm_apply (I := 𝓘(ℂ, E)) V hq1_src
  rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ, hw1] at hmp1
  exact hmp1.symm

private lemma mfderiv_restrictScalarsDiffeomorph_inverse (p : TangentBundle 𝓘(ℂ, E) M)
    (w : TangentSpace 𝓘(ℝ, E).tangent
      ((TangentBundle.restrictScalarsDiffeomorph (𝕜' := ℂ) (E := E) ℝ M ∞) p)) :
    ((mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent
        (TangentBundle.restrictScalarsDiffeomorph (𝕜' := ℂ) (E := E) ℝ M ∞) p).inverse w :
      E × E) = (w : E × E) := by
  have := isManifold_real_tangentBundle E M
  have : IsManifold 𝓘(ℝ, E).tangent ∞ (TangentBundle 𝓘(ℂ, E) M) := inferInstance
  let Φ := TangentBundle.restrictScalarsDiffeomorph (𝕜' := ℂ) (E := E) ℝ M ∞
  let Φh := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) M
  have hΦ_coe : (Φ : TangentBundle 𝓘(ℂ, E) M → TangentBundle 𝓘(ℝ, E) M) = Φh :=
    TangentBundle.coe_restrictScalarsDiffeomorph ℝ M ∞
  set eC := extChartAt 𝓘(ℝ, E).tangent p
  set eR := extChartAt 𝓘(ℝ, E).tangent (Φ p)
  have hchart := ((Φ.contMDiff.mdifferentiable (by simp)) p).mfderiv
  simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ] at hchart
  have hev : (eR ∘ Φ ∘ eC.symm) =ᶠ[𝓝 (eC p)] id := by
    filter_upwards [extChartAt_target_mem_nhds p] with a ha
    let q := eC.symm a
    have hq_src : q ∈ eC.source := eC.map_target ha
    have hq1 : q.proj ∈ (chartAt E p.proj).source := by
      rwa [extChartAt_source, TangentBundle.mem_chart_source_iff] at hq_src
    have hright : eC q = a := eC.right_inv ha
    simp only [Function.comp_apply, id_eq]
    have hΦq : Φ q = Φh q := congrFun hΦ_coe q
    have hΦp : Φ p = Φh p := congrFun hΦ_coe p
    apply Prod.ext
    · change extChartAt 𝓘(ℝ, E) (Φ p).proj (Φ q).proj = a.1
      rw [hΦp, hΦq, TangentBundle.restrictScalarsHomeomorph_proj,
        TangentBundle.restrictScalarsHomeomorph_proj]
      exact congrArg Prod.fst hright
    · change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (Φ p).proj (Φ q)).2 = a.2
      rw [hΦp, hΦq, TangentBundle.restrictScalarsHomeomorph_proj,
        TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ M p.proj q hq1]
      exact congrArg Prod.snd hright
  let T : TangentSpace 𝓘(ℝ, E).tangent p →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent (Φ p) :=
    (tangentSpaceCastModel 𝓘(ℝ, E).tangent (Φ p)).symm.toContinuousLinearMap.comp
      (tangentSpaceCastModel 𝓘(ℝ, E).tangent p).toContinuousLinearMap
  let Tinv : TangentSpace 𝓘(ℝ, E).tangent (Φ p) →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent p :=
    (tangentSpaceCastModel 𝓘(ℝ, E).tangent p).symm.toContinuousLinearMap.comp
      (tangentSpaceCastModel 𝓘(ℝ, E).tangent (Φ p)).toContinuousLinearMap
  have hL_eq : mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent Φ p = T := by
    rw [hchart, hev.fderiv_eq, fderiv_id]
    ext v; rfl
  have h1 : T.comp Tinv = ContinuousLinearMap.id ℝ _ := by
    ext v; rfl
  have h2 : Tinv.comp T = ContinuousLinearMap.id ℝ _ := by
    ext v; rfl
  rw [hL_eq, ContinuousLinearMap.inverse_eq h1 h2]
  rfl

/-- Direct evaluation of `Manifold.completeLift V p` as `completeLiftReal (realVectorField V)`
evaluated at `TangentBundle.restrictScalarsHomeomorph ℝ M p`. -/
theorem completeLift_eq_completeLiftReal (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    (completeLift V p : E × E) =
      completeLiftReal (realVectorField V) (TangentBundle.restrictScalarsHomeomorph ℝ M p) := by
  rw [completeLift_def, VectorField.mpullback_apply]
  change ((mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent
    (TangentBundle.restrictScalarsDiffeomorph (𝕜' := ℂ) (E := E) ℝ M ∞) p).inverse
      (completeLiftReal (realVectorField V)
        ((TangentBundle.restrictScalarsDiffeomorph (𝕜' := ℂ) (E := E) ℝ M ∞) p)) :
    E × E) = _
  rw [mfderiv_restrictScalarsDiffeomorph_inverse p,
    TangentBundle.coe_restrictScalarsDiffeomorph]

private lemma mpullback_realVectorField_eventuallyEq
    (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) {x₀ x : M}
    (hx : x ∈ (chartAt E x₀).source) :
    (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V) z : E)) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, E) x₀ x)]
      fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E)
        (extChartAt 𝓘(ℂ, E) x₀).symm V z : E) := by
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set eC₀ := extChartAt 𝓘(ℂ, E) x₀
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (by
    change eC₀ x ∈ eC₀.target
    exact eC₀.map_source (by rw [extChartAt_source]; exact hx))] with z hz
  obtain ⟨y, hyC, rfl⟩ : ∃ y ∈ (extChartAt 𝓘(ℂ, E) x₀).source, extChartAt 𝓘(ℂ, E) x₀ y = z :=
    ⟨eC₀.symm z, eC₀.map_target hz, eC₀.right_inv hz⟩
  have hyR : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := hyC
  have hL := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (realVectorField V) hyR
    (by simp)
  have hR := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hyC (by simp)
  have heC_m : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) y :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℂ, E))
      (by rw [← extChartAt_source (I := 𝓘(ℂ, E))]; exact hyC)
  have hmf :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (realVectorField V y) : E) =
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) y (V y) : E) := by
    have h := (heC_m.mfderiv_restrictScalarsSelf_apply ℝ
      ((RestrictScalars.addEquiv ℝ ℂ _).symm (V y))).symm
    simp only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
      AddEquiv.apply_symm_apply] at h
    exact h
  change @Eq E
    (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V)
      (extChartAt 𝓘(ℝ, E) x₀ y))
    (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm V
      (extChartAt 𝓘(ℂ, E) x₀ y))
  have hL' : @Eq E
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V)
        (extChartAt 𝓘(ℝ, E) x₀ y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (realVectorField V y)) := hL
  have hR' : @Eq E
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀).symm V
        (extChartAt 𝓘(ℂ, E) x₀ y))
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) x₀) y (V y)) := hR
  rw [hL', hR']
  exact hmf

private lemma eventuallyEq_mpullback_verticalLift
    (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (p : TangentBundle 𝓘(ℂ, E) M) :
    (fun a : E × E ↦
        (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
          (extChartAt 𝓘(ℂ, E).tangent p).symm (verticalLiftComplex V) a : E × E)) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, E).tangent p p)]
      fun a : E × E ↦
        ((0 : E),
         (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V a.1 : E)) := by
  filter_upwards [extChartAt_target_mem_nhds p] with a ha
  rw [extChartAt_target] at ha
  exact mpullback_extChartAt_symm_verticalLift V p
    ((TangentBundle.mem_chart_target_iff a p).1 ha.1)

private lemma hasFDerivAt_verticalLiftModel {V₀ : E → E} {z₀ v₀ : E}
    (hV₀ : DifferentiableAt ℂ V₀ z₀) :
    HasFDerivAt (fun a : E × E ↦ ((0 : E), V₀ a.1))
      ((0 : E × E →L[ℂ] E).prod ((fderiv ℂ V₀ z₀).comp (ContinuousLinearMap.fst ℂ E E)))
      (z₀, v₀) :=
  (hasFDerivAt_const (0 : E) (z₀, v₀)).prodMk
    (HasFDerivAt.comp (g := V₀) (f := Prod.fst) (z₀, v₀) hV₀.hasFDerivAt
      (hasFDerivAt_fst (𝕜 := ℂ) (E := E) (F := E)))

private lemma contMDiff_zero_section :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, (0 : TangentSpace 𝓘(ℂ, E) y)⟩ : TangentBundle 𝓘(ℂ, E) M)) := by
  intro y
  rw [contMDiffAt_section_iff]
  have htriv : (fun x : M ↦ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) y
      ⟨x, (0 : TangentSpace 𝓘(ℂ, E) x)⟩).2) = fun _ ↦ (0 : E) := by
    funext x; rw [TangentBundle.trivializationAt_apply]; exact map_zero _
  rw [htriv]
  exact contMDiffAt_const

private lemma contMDiff_sum_smul_section {ι : Type*} (s : Finset ι)
    (f : ι → M → ℂ) (hf : ∀ i ∈ s, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (f i))
    (V : ι → ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (hV : ∀ i ∈ s, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V i y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, ∑ i ∈ s, f i y • V i y⟩ : TangentBundle 𝓘(ℂ, E) M)) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using contMDiff_zero_section
  | cons a u ha ihu =>
    have hsum : (fun y ↦ (⟨y, ∑ i ∈ Finset.cons a u ha, f i y • V i y⟩ :
        TangentBundle 𝓘(ℂ, E) M)) =
        fun y ↦ (⟨y, f a y • V a y + ∑ i ∈ u, f i y • V i y⟩ :
          TangentBundle 𝓘(ℂ, E) M) := by
      funext y; rw [Finset.sum_cons]
    rw [hsum]
    exact (hf a (Finset.mem_cons_self a u)).smul_section
      (hV a (Finset.mem_cons_self a u)) |>.add_section
      (ihu (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hV i (Finset.mem_cons_of_mem hi)))

private lemma tangentCoordChange_restrictScalarsHomeomorph_eq
    (p q : TangentBundle 𝓘(ℂ, E) M) (hq : q.proj ∈ (chartAt E p.proj).source) (w : E × E) :
    tangentCoordChange 𝓘(ℝ, E).tangent
        (TangentBundle.restrictScalarsHomeomorph ℝ M q)
        (TangentBundle.restrictScalarsHomeomorph ℝ M p)
        (TangentBundle.restrictScalarsHomeomorph ℝ M q) w =
      tangentCoordChange 𝓘(ℂ, E).tangent q p q w := by
  let Φ := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) M
  have hp_proj : (Φ p).proj = p.proj := TangentBundle.restrictScalarsHomeomorph_proj ℝ M p
  have hq_proj : (Φ q).proj = q.proj := TangentBundle.restrictScalarsHomeomorph_proj ℝ M q
  have hq_Φ : (Φ q).proj ∈ (chartAt E (Φ p).proj).source := by rwa [hp_proj, hq_proj]
  rw [tangentCoordChange_tangent_apply (Φ p) (Φ q) hq_Φ w,
    tangentCoordChange_tangent_apply p q hq w]
  have hφ_cd : ContDiffAt ℂ 2
      (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
      (extChartAt 𝓘(ℂ, E) q.proj q.proj) := by
    have he₀_m : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) p.proj) q.proj :=
      contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) (x := p.proj) (x' := q.proj) hq
    have he_symm_m : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) q.proj).symm
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) :=
      (contMDiffOn_extChartAt_symm q.proj).contMDiffAt (extChartAt_target_mem_nhds q.proj)
    exact (contMDiffAt_iff_contDiffAt.mp
      (he₀_m.comp_of_eq he_symm_m (extChartAt_to_inv q.proj))).of_le (by norm_num)
  have hf1 : (fun z : E ↦ fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm) z)
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) q.proj q.proj)] fun z : E ↦
        (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm) z).restrictScalars
          ℝ := by
    filter_upwards [hφ_cd.eventually (by norm_num)] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hf1_eq : fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
      (extChartAt 𝓘(ℂ, E) q.proj q.proj) =
      (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
        (extChartAt 𝓘(ℂ, E) q.proj q.proj)).restrictScalars ℝ := hf1.self_of_nhds
  have hfd_cd : DifferentiableAt ℂ
      (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm))
      (extChartAt 𝓘(ℂ, E) q.proj q.proj) :=
    ((hφ_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hf2_base : fderiv ℝ (fun z : E ↦
      fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm) z)
      (extChartAt 𝓘(ℂ, E) q.proj q.proj) =
      fderiv ℝ (fun z : E ↦ (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘
        (extChartAt 𝓘(ℂ, E) q.proj).symm) z).restrictScalars ℝ)
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) :=
    hf1.fderiv_eq
  have hres_lin : (fun z : E ↦ (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘
        (extChartAt 𝓘(ℂ, E) q.proj).symm) z).restrictScalars ℝ) =
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ :
        (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E)) ∘
        fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)) := rfl
  have hf2_at : fderiv ℝ (fun z : E ↦ fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘
        (extChartAt 𝓘(ℂ, E) q.proj).symm) z) (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.1 =
      (fderiv ℂ (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm))
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.1).restrictScalars ℝ := by
    rw [hf2_base, hres_lin, fderiv_comp _ (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
      |>.differentiableAt) (hfd_cd.restrictScalars ℝ)]
    have hfdR := (hfd_cd.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hfdR, ContinuousLinearMap.fderiv]
    rfl
  have hΦq2 : ((Φ q).snd : E) = (q.snd : E) := by
    rcases q with ⟨qy, qv⟩
    rw [show Φ ⟨qy, qv⟩ = TangentBundle.restrictScalarsHomeomorph ℝ M ⟨qy, qv⟩ from rfl,
      TangentBundle.restrictScalarsHomeomorph_apply]
    rfl
  have hp1 : extChartAt 𝓘(ℝ, E) (Φ p).proj = extChartAt 𝓘(ℂ, E) p.proj := by
    rw [hp_proj]; rfl
  have hq1 : extChartAt 𝓘(ℝ, E) (Φ q).proj = extChartAt 𝓘(ℂ, E) q.proj := by
    rw [hq_proj]; rfl
  rw [hp1, hq1, hq_proj]
  refine Prod.ext ?_ ?_
  · change fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.1 =
      fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.1
    rw [hf1_eq]; rfl
  · change (fderiv ℝ (fun z : E ↦ fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘
        (extChartAt 𝓘(ℂ, E) q.proj).symm) z) (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.1)
        ((Φ q).snd : E) +
      fderiv ℝ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.2 =
      (fderiv ℂ (fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm))
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.1) (q.snd : E) +
      fderiv ℂ (extChartAt 𝓘(ℂ, E) p.proj ∘ (extChartAt 𝓘(ℂ, E) q.proj).symm)
        (extChartAt 𝓘(ℂ, E) q.proj q.proj) w.2
    rw [hf1_eq, hf2_at, hΦq2]; rfl

variable [FiniteDimensional ℂ E] [T2Space M]

/-- In the canonical holomorphic tangent trivialization at `p`, the complex complete lift
`completeLift V` of a holomorphic vector field `V` evaluates at any `q` over
`(chartAt E p.proj).source` to `(V_hol z, D_ℂ V_hol z u)`. -/
theorem trivializationAt_completeLift {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p q : TangentBundle 𝓘(ℂ, E) M) (hq : q.proj ∈ (chartAt E p.proj).source) :
    (trivializationAt (E × E) (TangentSpace 𝓘(ℂ, E).tangent) p
        ⟨q, completeLift V q⟩).2 =
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V
          (extChartAt 𝓘(ℂ, E) p.proj q.proj),
       fderiv ℂ (fun z : E ↦
          (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V z : E))
          (extChartAt 𝓘(ℂ, E) p.proj q.proj)
          (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj q).2) := by
  -- Step 1: Reduce via scalar restriction to `trivializationAt_completeLiftReal`.
  set x₀ := p.proj
  set x := q.proj
  set eC₀ := extChartAt 𝓘(ℂ, E) x₀
  let Φ := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) M
  have hp_proj : (Φ p).proj = x₀ := TangentBundle.restrictScalarsHomeomorph_proj ℝ M p
  have hq_proj : (Φ q).proj = x := TangentBundle.restrictScalarsHomeomorph_proj ℝ M q
  have hq_Φ : (Φ q).proj ∈ (chartAt E (Φ p).proj).source := by rwa [hp_proj, hq_proj]
  have htriv_R := trivializationAt_completeLiftReal
    ((contMDiff_realVectorField hV).of_le (by simp)) (Φ p) (Φ q) hq_Φ
  rw [hp_proj, hq_proj] at htriv_R
  -- Step 2: Match the holomorphic and real local vector field pullbacks near `eC₀ x`.
  let V_hol : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) eC₀.symm V z
  have hV_hol_smooth : ContDiffAt ℂ ∞ V_hol (eC₀ x) := by
    have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := x₀) (by simp)
    rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at h
    exact h.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (by
      change eC₀ x ∈ eC₀.target
      exact eC₀.map_source (by rw [extChartAt_source]; exact hq)))
  have hV_eq := mpullback_realVectorField_eventuallyEq V hq
  -- Step 3: Transport the tangent trivialization through `tangentCoordChange` compatibility.
  have htriv_C_eq : (trivializationAt (E × E) (TangentSpace 𝓘(ℂ, E).tangent) p
      ⟨q, completeLift V q⟩).2 =
      (trivializationAt (E × E) (TangentSpace 𝓘(ℝ, E).tangent) (Φ p)
        ⟨Φ q, completeLiftReal (realVectorField V) (Φ q)⟩).2 := by
    rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
    change tangentCoordChange 𝓘(ℂ, E).tangent q p q (completeLift V q : E × E) =
      tangentCoordChange 𝓘(ℝ, E).tangent (Φ q) (Φ p) (Φ q)
        (completeLiftReal (realVectorField V) (Φ q) : E × E)
    exact (congrArg (tangentCoordChange 𝓘(ℂ, E).tangent q p q)
      (completeLift_eq_completeLiftReal V q)).trans
      (tangentCoordChange_restrictScalarsHomeomorph_eq p q hq _).symm
  rw [htriv_C_eq, htriv_R]
  have htriv_q_eq : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (Φ q)).2 =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀ q).2 :=
    congrArg Prod.snd (TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ M x₀ q hq)
  rw [htriv_q_eq]
  -- Step 4: Compare real and complex derivatives via `HasFDerivAt.restrictScalars`.
  apply Prod.ext
  · exact hV_eq.self_of_nhds
  · have hdV : fderiv ℝ V_hol (eC₀ x) = (fderiv ℂ V_hol (eC₀ x)).restrictScalars ℝ :=
      ((hV_hol_smooth.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    change fderiv ℝ (fun z : E ↦ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x₀).symm (realVectorField V) z : E))
      (eC₀ x) ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀ q).2 : E) =
      fderiv ℂ (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) eC₀.symm V z : E))
        (eC₀ x) ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀ q).2 : E)
    rw [hV_eq.fderiv_eq, hdV]; rfl

/-- Extended-chart pullback formula for `Manifold.completeLift V` when `V` is holomorphic. -/
theorem mpullback_extChartAt_symm_completeLift {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) {w : E × E} (hw : w.1 ∈ (chartAt E p.proj).target) :
    VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
        (extChartAt 𝓘(ℂ, E).tangent p).symm (completeLift V) w =
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V w.1,
       fderiv ℂ (fun z : E ↦
          (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V z : E))
         w.1 w.2) := by
  have hw_tgt : w ∈ (extChartAt 𝓘(ℂ, E).tangent p).target := by
    rw [extChartAt_target]
    exact ⟨(TangentBundle.mem_chart_target_iff w p).2 hw, mem_range_self _⟩
  let q := (extChartAt 𝓘(ℂ, E).tangent p).symm w
  have hq_src : q ∈ (extChartAt 𝓘(ℂ, E).tangent p).source :=
    (extChartAt 𝓘(ℂ, E).tangent p).map_target hw_tgt
  have hq_chart : q.proj ∈ (chartAt E p.proj).source := by
    rwa [extChartAt_source, TangentBundle.mem_chart_source_iff] at hq_src
  have hmp := VectorField.mpullbackWithin_extChartAt_symm_apply
    (I := 𝓘(ℂ, E).tangent) (completeLift V) hq_src
  rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ,
    (extChartAt 𝓘(ℂ, E).tangent p).right_inv hw_tgt] at hmp
  change @Eq (E × E)
    (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
      (extChartAt 𝓘(ℂ, E).tangent p).symm (completeLift V) w)
    (trivializationAt (E × E) (TangentSpace 𝓘(ℂ, E).tangent) p ⟨q, completeLift V q⟩).2 at hmp
  change @Eq (E × E)
    (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
      (extChartAt 𝓘(ℂ, E).tangent p).symm (completeLift V) w) _
  rw [hmp, trivializationAt_completeLift hV p q hq_chart]
  have hright : extChartAt 𝓘(ℂ, E).tangent p q = w :=
    (extChartAt 𝓘(ℂ, E).tangent p).right_inv hw_tgt
  have hw1 : extChartAt 𝓘(ℂ, E) p.proj q.proj = w.1 := congrArg Prod.fst hright
  have hw2 : (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj q).2 = w.2 :=
    congrArg Prod.snd hright
  refine Prod.ext ?_ ?_
  · change @Eq E
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V
        (extChartAt 𝓘(ℂ, E) p.proj q.proj))
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V w.1)
    rw [hw1]
  · let V₀ : E → E :=
      fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V z
    change fderiv ℂ V₀ (extChartAt 𝓘(ℂ, E) p.proj q.proj)
        (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj q).2 =
      fderiv ℂ V₀ w.1 w.2
    rw [hw1, hw2]

/-- Pointwise coordinate formula for `Manifold.completeLift V p` when `V` is holomorphic:
in the canonical holomorphic chart at `p`,
$\widetilde{V}(z, w) = (V(z), D_{\mathbb{C}} V(z)(w))$. -/
theorem completeLift_apply {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLift V p =
      (V p.proj,
       fderiv ℂ (fun z : E ↦
          (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V z : E))
         (extChartAt 𝓘(ℂ, E) p.proj p.proj) p.snd) := by
  have h := trivializationAt_completeLift hV p p (mem_chart_source E p.proj)
  have htriv : (trivializationAt (E × E) (TangentSpace 𝓘(ℂ, E).tangent) p
      ⟨p, completeLift V p⟩).2 = completeLift V p := by
    rw [TangentBundle.trivializationAt_apply]
    exact tangentCoordChange_self (mem_extChartAt_source p)
  have hself1 : (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p.proj).symm V
      (extChartAt 𝓘(ℂ, E) p.proj p.proj) : E) = V p.proj := by
    have hs := VectorField.mpullbackWithin_extChartAt_symm_self V p.proj
    rwa [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hs
  have hself2 : (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj p).2 = p.snd := by
    rw [TangentBundle.trivializationAt_apply]
    exact tangentCoordChange_self (mem_extChartAt_source p.proj)
  rwa [htriv, hself1, hself2] at h

/-- **Holomorphicity of complete lifts**: the complete lift $\widetilde{V}$ of a holomorphic
vector field $V$ on $M$ is a holomorphic vector field on $T^{1,0}M$. -/
theorem contMDiff_completeLift {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent ∞
      (fun p ↦ (⟨p, completeLift V p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) M))) := by
  intro p
  rw [contMDiffAt_section_iff]
  set e₀ := extChartAt 𝓘(ℂ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e₀.symm V z
  have hV₀_smooth : ContDiffAt ℂ ∞ V₀ (e₀ p.proj) := by
    have hV₀_on := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := p.proj) (by simp)
    rw [preimage_univ, inter_univ, (isOpen_extChartAt_target p.proj).interior_eq] at hV₀_on
    exact hV₀_on.contDiffAt (extChartAt_target_mem_nhds p.proj)
  have he₀_q : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) ∞
      (fun q : TangentBundle 𝓘(ℂ, E) M ↦ e₀ q.proj) p :=
    (contMDiffAt_extChartAt (I := 𝓘(ℂ, E)) (x := p.proj)).comp p
      (contMDiffAt_proj (TangentSpace 𝓘(ℂ, E)))
  have h1 : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) ∞
      (fun q : TangentBundle 𝓘(ℂ, E) M ↦ V₀ (e₀ q.proj)) p :=
    hV₀_smooth.contMDiffAt.comp p he₀_q
  have h2 : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) ∞
      (fun q : TangentBundle 𝓘(ℂ, E) M ↦
        fderiv ℂ V₀ (e₀ q.proj) (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.proj q).2) p :=
    ((hV₀_smooth.fderiv_right (m := ∞) le_rfl).contMDiffAt.comp p he₀_q).clm_apply
      (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := 𝓘(ℂ, E)) (n := ∞) p)
  refine (h1.prodMk_space h2).congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ q : TangentBundle 𝓘(ℂ, E) M in 𝓝 p, q.proj ∈ (chartAt E p.proj).source :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E))).continuousAt.eventually
      ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))
  filter_upwards [hsrc] with q hq
  exact trivializationAt_completeLift hV p q hq

/-- Differentiability of `Manifold.completeLift V` on $T^{1,0}M$. -/
theorem mdifferentiable_completeLift {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    MDifferentiable 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent
      (fun p ↦ (⟨p, completeLift V p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) M))) :=
  (contMDiff_completeLift hV).mdifferentiable (by simp)

/-- The complex complete lift as a bundled holomorphic section of
$T^{1,0}(T^{1,0}M) \to T^{1,0}M$. -/
@[expose]
def completeLiftSection
    (V : ContMDiffSection 𝓘(ℂ, E) E ∞ (TangentSpace 𝓘(ℂ, E) : M → Type _)) :
    ContMDiffSection 𝓘(ℂ, E).tangent (E × E) ∞
      (TangentSpace 𝓘(ℂ, E).tangent : TangentBundle 𝓘(ℂ, E) M → Type _) where
  toFun := completeLift V
  contMDiff_toFun := contMDiff_completeLift V.contMDiff

/-- Definitional formula for `Manifold.completeLiftSection`. -/
theorem completeLiftSection_def
    (V : ContMDiffSection 𝓘(ℂ, E) E ∞ (TangentSpace 𝓘(ℂ, E) : M → Type _)) :
    ⇑(completeLiftSection V) = completeLift V :=
  rfl

/-- Pointwise evaluation of `Manifold.completeLiftSection`. -/
@[simp, grind =]
theorem completeLiftSection_apply
    (V : ContMDiffSection 𝓘(ℂ, E) E ∞ (TangentSpace 𝓘(ℂ, E) : M → Type _))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLiftSection V p = completeLift V p :=
  rfl

/-- The holomorphic bundle projection $\pi : T^{1,0}M \to M$ maps $\widetilde{V}(p)$ to
$V(\pi(p))$. -/
theorem mfderiv_proj_completeLift {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p (completeLift V p) = V p.proj := by
  rw [mfderiv_proj_apply p (completeLift V p), completeLift_apply hV p]

/-- Additivity of `Manifold.completeLift` on holomorphic vector fields. -/
theorem completeLift_add {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLift (U + V) p = completeLift U p + completeLift V p := by
  have hUV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, (U + V) y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hU.add_section hV
  rw [completeLift_apply hUV p, completeLift_apply hU p, completeLift_apply hV p]
  set e := extChartAt 𝓘(ℂ, E) p.proj
  let U₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U z
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z
  have hU₀ : DifferentiableAt ℂ U₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm (hU.of_le (by simp)) p.proj p.proj
      (mem_chart_source E p.proj)
  have hV₀ : DifferentiableAt ℂ V₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm (hV.of_le (by simp)) p.proj p.proj
      (mem_chart_source E p.proj)
  have hsum : (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (U + V) z : E)) =
      U₀ + V₀ := by
    funext z; change (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (U + V) z : E) = U₀ z + V₀ z
    dsimp only [U₀, V₀]; rw [VectorField.mpullback_apply, VectorField.mpullback_apply,
      VectorField.mpullback_apply]; exact map_add _ _ _
  refine Prod.ext rfl ?_
  change fderiv ℂ (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (U + V) z : E))
      (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd) =
    fderiv ℂ U₀ (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd) +
      fderiv ℂ V₀ (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd)
  rw [hsum, fderiv_add hU₀ hV₀]
  rfl

/-- Complex scalar homogeneity of `Manifold.completeLift` on holomorphic vector fields. -/
theorem completeLift_smul (c : ℂ) {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLift (c • V) p = c • completeLift V p := by
  have hcV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, (c • V) y⟩ : TangentBundle 𝓘(ℂ, E) M)) := contMDiff_const.smul_section hV
  rw [completeLift_apply hcV p, completeLift_apply hV p]
  set e := extChartAt 𝓘(ℂ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z
  have hV₀ : DifferentiableAt ℂ V₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm (hV.of_le (by simp)) p.proj p.proj
      (mem_chart_source E p.proj)
  have hsm : (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (c • V) z : E)) =
      c • V₀ := by
    funext z; change (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (c • V) z : E) = c • V₀ z
    dsimp only [V₀]; rw [VectorField.mpullback_apply, VectorField.mpullback_apply]
    exact map_smul _ _ _
  refine Prod.ext rfl ?_
  change fderiv ℂ (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (c • V) z : E))
      (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd) =
    c • fderiv ℂ V₀ (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd)
  rw [hsm, fderiv_const_smul hV₀ c]
  rfl

/-- **$J$-commutation of complete lifts**: for any holomorphic vector field $V$ on $M$,
$\widetilde{J_M(V^\circ)} = J_{TM}(\widetilde{V^\circ})$. -/
theorem completeLiftReal_ofComplexManifold {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (q : TangentBundle 𝓘(ℝ, E) M) :
    completeLiftReal (fun x ↦ SmoothAlmostComplexStructure.ofComplexManifold E M x
        (realVectorField V x)) q =
      tangentBundleAlmostComplexStructure E M q (completeLiftReal (realVectorField V) q) := by
  have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h_eq : (fun x ↦ SmoothAlmostComplexStructure.ofComplexManifold E M x
      (realVectorField V x)) = realVectorField (Complex.I • V) := by
    funext x; exact (realVectorField_I_smul V x).symm
  change @Eq (E × E)
    (completeLiftReal (fun x ↦ SmoothAlmostComplexStructure.ofComplexManifold E M x
      (realVectorField V x)) q)
    (tangentBundleAlmostComplexStructure E M q (completeLiftReal (realVectorField V) q))
  rw [h_eq, tangentBundleAlmostComplexStructure_apply (E := E) (M := M) q
    (completeLiftReal (realVectorField V) q)]
  let Φ := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) M
  let p : TangentBundle 𝓘(ℂ, E) M := Φ.symm q
  have hpq : Φ p = q := Φ.apply_symm_apply q
  have h1 := completeLift_eq_completeLiftReal (Complex.I • V) p
  have h2 := completeLift_eq_completeLiftReal V p
  rw [hpq] at h1 h2
  have hsm : (completeLift (Complex.I • V) p : E × E) = Complex.I • (completeLift V p : E × E) :=
    completeLift_smul Complex.I hV p
  exact h1.symm.trans (hsm.trans (congrArg (Complex.I • ·) h2))

/-- **Lie bracket preservation for complex complete lifts**: for any two holomorphic vector fields
$U, V$ on $M$, $[\widetilde{U}, \widetilde{V}] = \widetilde{[U, V]}$. -/
theorem mlieBracket_completeLift {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (completeLift U) (completeLift V) =
      completeLift (VectorField.mlieBracket 𝓘(ℂ, E) U V) := by
  have : IsManifold 𝓘(ℂ, E) (minSmoothness ℂ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)
  have hUV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, VectorField.mlieBracket 𝓘(ℂ, E) U V y⟩ : TangentBundle 𝓘(ℂ, E) M)) :=
    fun y ↦ (hU y).mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (hV y) (by simp)
  exact mlieBracket_tangentLift_chart_eq completeLift ⊤ ⊤ (by simp)
    mdifferentiable_completeLift mpullback_extChartAt_symm_completeLift
    completeLift_apply hU hV hUV

/-- **Lie bracket of a complete lift and a vertical lift**: for any two holomorphic vector
fields $U, V$ on $M$, $[\widetilde{U}, V^{\mathrm{vert}}] = [U, V]^{\mathrm{vert}}$. -/
theorem mlieBracket_completeLift_verticalLiftComplex {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (completeLift U) (verticalLiftComplex V) =
      verticalLiftComplex (VectorField.mlieBracket 𝓘(ℂ, E) U V) := by
  have : IsManifold 𝓘(ℂ, E) (minSmoothness ℂ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have h_eq_lie : ∀ A B : ∀ x : E, TangentSpace 𝓘(ℂ, E) x,
      VectorField.mlieBracket 𝓘(ℂ, E) A B = lieBracket ℂ (A : E → E) (B : E → E) := fun A B ↦ by
    ext z; rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact congrFun (lieBracketWithin_univ (𝕜 := ℂ) (V := (A : E → E)) (W := (B : E → E))) z
  ext p
  rw [verticalLiftComplex_apply]
  set x₀ := p.proj
  set v₀ : E := p.snd
  set e := extChartAt 𝓘(ℂ, E) x₀
  set eT := extChartAt 𝓘(ℂ, E).tangent p
  let U₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U z
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z
  have hU₀_smooth : ContDiffAt ℂ 2 U₀ (e x₀) := by
    have h := (hU.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := x₀) (by simp)
    rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at h
    exact (h.contDiffAt (extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) x₀)).of_le (by norm_num)
  have hV₀_diff : DifferentiableAt ℂ V₀ (e x₀) :=
    differentiableAt_mpullback_extChartAt_symm (hV.of_le (by simp)) x₀ x₀ (mem_chart_source E x₀)
  -- Step 1: Identify `[U, V]` at `x₀` with the flat `ℂ`-Lie bracket `[U₀, V₀] (e x₀)`.
  have hUV₀_eq : (fun z : E ↦
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm
        (VectorField.mlieBracket 𝓘(ℂ, E) U V) z : E)) =ᶠ[𝓝 (e x₀)]
      fun z : E ↦
        (lieBracket ℂ (U₀ : ∀ x : E, TangentSpace 𝓘(ℂ, E) x)
          (V₀ : ∀ x : E, TangentSpace 𝓘(ℂ, E) x) z : E) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) x₀] with z hz
    have he_symm := (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
    have hmp := VectorField.mpullback_mlieBracket (𝕜 := ℂ) (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E))
      (n := ∞) ((hU (e.symm z)).mdifferentiableAt (by simp))
      ((hV (e.symm z)).mdifferentiableAt (by simp)) he_symm (by simp)
    change (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm
        (VectorField.mlieBracket 𝓘(ℂ, E) U V) z : E) = _
    rw [hmp, h_eq_lie]
  have hmlie_x₀ : (VectorField.mlieBracket 𝓘(ℂ, E) U V x₀ : E) =
      lieBracket ℂ (U₀ : ∀ x : E, TangentSpace 𝓘(ℂ, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(ℂ, E) x) (e x₀) := by
    have hself := VectorField.mpullbackWithin_extChartAt_symm_self
      (VectorField.mlieBracket 𝓘(ℂ, E) U V) x₀
    rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hself
    exact hself.symm.trans hUV₀_eq.self_of_nhds
  -- Step 2: Pull back `completeLift U` and `verticalLiftComplex V` along `eT.symm`.
  let Utilde : E × E → E × E := fun a ↦ (U₀ a.1, fderiv ℂ U₀ a.1 a.2)
  let Vvert : E × E → E × E := fun a ↦ ((0 : E), V₀ a.1)
  have hUtilde_eq : (fun a : E × E ↦
      (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent eT.symm (completeLift U) a : E × E)) =ᶠ[
        𝓝 (eT p)] Utilde := by
    filter_upwards [extChartAt_target_mem_nhds p] with a ha
    rw [extChartAt_target] at ha
    exact mpullback_extChartAt_symm_completeLift hU p
      ((TangentBundle.mem_chart_target_iff a p).1 ha.1)
  have hVvert_eq := eventuallyEq_mpullback_verticalLift V p
  have heT_p : eT p = (e x₀, v₀) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x₀))
  have hbr := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := ℂ)
    (completeLift U) (verticalLiftComplex V) univ p
  rw [preimage_univ, univ_inter, mlieBracketWithin_univ, ModelWithCorners.range_eq_univ,
    VectorField.mpullbackWithin_univ, VectorField.mpullbackWithin_univ] at hbr
  change lieBracketWithin ℂ
    (fun a : E × E ↦ (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent eT.symm
      (completeLift U) a : E × E))
    (fun a : E × E ↦ (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent eT.symm
      (verticalLiftComplex V) a : E × E)) univ (eT p) =
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (completeLift U) (verticalLiftComplex V) p at hbr
  rw [← hbr, Filter.EventuallyEq.lieBracketWithin_vectorField_eq_nhds hUtilde_eq hVvert_eq,
    congrFun (lieBracketWithin_univ (𝕜 := ℂ)) (eT p), heT_p, lieBracket_eq]
  -- Step 3: Differentiate the local models `Utilde` and `Vvert` and match the bracket components.
  have hU_d : HasFDerivAt Utilde
      ((fderiv ℂ U₀ (e x₀)).comp (ContinuousLinearMap.fst ℂ E E) |>.prod
        (((fderiv ℂ (fderiv ℂ U₀) (e x₀)).comp (ContinuousLinearMap.fst ℂ E E)).flip v₀ +
          (fderiv ℂ U₀ (e x₀)).comp (ContinuousLinearMap.snd ℂ E E))) (e x₀, v₀) := by
    have h1 : HasFDerivAt (fun a : E × E ↦ U₀ a.1)
        ((fderiv ℂ U₀ (e x₀)).comp (ContinuousLinearMap.fst ℂ E E)) (e x₀, v₀) :=
      HasFDerivAt.comp (g := U₀) (f := Prod.fst) (e x₀, v₀)
        (hU₀_smooth.differentiableAt (by norm_num)).hasFDerivAt
        (hasFDerivAt_fst (𝕜 := ℂ) (E := E) (F := E))
    have h2a : HasFDerivAt (fun a : E × E ↦ fderiv ℂ U₀ a.1)
        ((fderiv ℂ (fderiv ℂ U₀) (e x₀)).comp (ContinuousLinearMap.fst ℂ E E)) (e x₀, v₀) :=
      HasFDerivAt.comp (g := fderiv ℂ U₀) (f := Prod.fst) (e x₀, v₀)
        ((hU₀_smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_fst (𝕜 := ℂ) (E := E) (F := E))
    have h2 : HasFDerivAt (fun a : E × E ↦ fderiv ℂ U₀ a.1 a.2)
        (((fderiv ℂ (fderiv ℂ U₀) (e x₀)).comp (ContinuousLinearMap.fst ℂ E E)).flip v₀ +
          (fderiv ℂ U₀ (e x₀)).comp (ContinuousLinearMap.snd ℂ E E)) (e x₀, v₀) :=
      (h2a.clm_apply (hasFDerivAt_snd (𝕜 := ℂ) (E := E) (F := E))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
    exact h1.prodMk h2
  have hV_d := hasFDerivAt_verticalLiftModel (v₀ := v₀) hV₀_diff
  change (fderiv ℂ Vvert (e x₀, v₀) (Utilde (e x₀, v₀)) -
    fderiv ℂ Utilde (e x₀, v₀) (Vvert (e x₀, v₀))) =
    ((0 : E), (VectorField.mlieBracket 𝓘(ℂ, E) U V x₀ : E))
  rw [hU_d.fderiv, hV_d.fderiv, hmlie_x₀, lieBracket_eq]
  simp only [Utilde, Vvert, Prod.mk_sub_mk, sub_zero, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- **Lie bracket of vertical lifts**: for any two holomorphic vector fields $U, V$ on $M$,
$[U^{\mathrm{vert}}, V^{\mathrm{vert}}] = 0$. -/
theorem mlieBracket_verticalLiftComplex {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent
      (verticalLiftComplex U) (verticalLiftComplex V) = 0 := by
  ext p
  set x₀ := p.proj
  set v₀ : E := p.snd
  set e := extChartAt 𝓘(ℂ, E) x₀
  set eT := extChartAt 𝓘(ℂ, E).tangent p
  let U₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U z
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z
  have hU₀_diff : DifferentiableAt ℂ U₀ (e x₀) :=
    differentiableAt_mpullback_extChartAt_symm (hU.of_le (by simp)) x₀ x₀ (mem_chart_source E x₀)
  have hV₀_diff : DifferentiableAt ℂ V₀ (e x₀) :=
    differentiableAt_mpullback_extChartAt_symm (hV.of_le (by simp)) x₀ x₀ (mem_chart_source E x₀)
  let Uvert : E × E → E × E := fun a ↦ ((0 : E), U₀ a.1)
  let Vvert : E × E → E × E := fun a ↦ ((0 : E), V₀ a.1)
  have hUvert_eq := eventuallyEq_mpullback_verticalLift U p
  have hVvert_eq := eventuallyEq_mpullback_verticalLift V p
  have heT_p : eT p = (e x₀, v₀) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x₀))
  have hbr := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := ℂ)
    (verticalLiftComplex U) (verticalLiftComplex V) univ p
  rw [preimage_univ, univ_inter, mlieBracketWithin_univ, ModelWithCorners.range_eq_univ,
    VectorField.mpullbackWithin_univ, VectorField.mpullbackWithin_univ] at hbr
  change lieBracketWithin ℂ
    (fun a : E × E ↦ (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent eT.symm
      (verticalLiftComplex U) a : E × E))
    (fun a : E × E ↦ (VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent eT.symm
      (verticalLiftComplex V) a : E × E)) univ (eT p) =
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (verticalLiftComplex U) (verticalLiftComplex V) p at hbr
  rw [← hbr, Filter.EventuallyEq.lieBracketWithin_vectorField_eq_nhds hUvert_eq hVvert_eq,
    congrFun (lieBracketWithin_univ (𝕜 := ℂ)) (eT p), heT_p, lieBracket_eq]
  have hU_d := hasFDerivAt_verticalLiftModel (v₀ := v₀) hU₀_diff
  have hV_d := hasFDerivAt_verticalLiftModel (v₀ := v₀) hV₀_diff
  change (fderiv ℂ Vvert (e x₀, v₀) (Uvert (e x₀, v₀)) -
    fderiv ℂ Uvert (e x₀, v₀) (Vvert (e x₀, v₀))) = (0 : E × E)
  rw [hU_d.fderiv, hV_d.fderiv]
  simp [Uvert, Vvert]

/-- Holomorphic function product rule for `Manifold.completeLift`:
$\widetilde{fV}(p) = f(p.\mathrm{proj}) \widetilde{V}(p) +
(df_{p.\mathrm{proj}} p.\mathrm{snd}) V^{\mathrm{vert}}(p)$. -/
theorem completeLift_smul_fun {f : M → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f)
    {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLift (fun x ↦ f x • V x) p =
      f p.proj • completeLift V p +
        (tangentSpaceCastModel 𝓘(ℂ, ℂ) (f p.proj)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f p.proj p.snd)) • verticalLiftComplex V p := by
  have hfV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, f y • V y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hf.smul_section hV
  rw [completeLift_apply hfV p, completeLift_apply hV p, verticalLiftComplex_apply]
  set e := extChartAt 𝓘(ℂ, E) p.proj
  let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z
  let f₀ : E → ℂ := f ∘ e.symm
  have hV₀_diff : DifferentiableAt ℂ V₀ (e p.proj) :=
    differentiableAt_mpullback_extChartAt_symm (hV.of_le (by simp)) p.proj p.proj
      (mem_chart_source E p.proj)
  have hf₀_diff : DifferentiableAt ℂ f₀ (e p.proj) :=
    (contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp (hf p.proj)).differentiableAt (by simp)
  have hprod_eq : (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm
      (fun x ↦ f x • V x) z : E)) = f₀ • V₀ := by
    funext z; change (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm
      (fun x ↦ f x • V x) z : E) = f₀ z • V₀ z
    dsimp only [f₀, V₀]; rw [VectorField.mpullback_apply, VectorField.mpullback_apply]
    exact map_smul _ _ _
  apply Prod.ext
  · change (f p.proj • tangentSpaceCastModel 𝓘(ℂ, E) p.proj (V p.proj) : E) =
      f p.proj • (tangentSpaceCastModel 𝓘(ℂ, E) p.proj (V p.proj) : E) +
        (tangentSpaceCastModel 𝓘(ℂ, ℂ) (f p.proj)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f p.proj p.snd)) • (0 : E)
    simp
  · change fderiv ℂ (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm
        (fun x ↦ f x • V x) z : E)) (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd) =
      f p.proj • fderiv ℂ V₀ (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd) +
        (tangentSpaceCastModel 𝓘(ℂ, ℂ) (f p.proj)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f p.proj p.snd)) •
          (tangentSpaceCastModel 𝓘(ℂ, E) p.proj (V p.proj))
    rw [hprod_eq, fderiv_smul hf₀_diff hV₀_diff]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hf₀_self : f₀ (e p.proj) = f p.proj := by simp [f₀, e]
    have hV₀_self : (V₀ (e p.proj) : E) = tangentSpaceCastModel 𝓘(ℂ, E) p.proj (V p.proj) := by
      have hs := VectorField.mpullbackWithin_extChartAt_symm_self V p.proj
      rwa [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hs
    have hdf₀ : fderiv ℂ f₀ (e p.proj) (tangentSpaceCastModel 𝓘(ℂ, E) p.proj p.snd) =
        tangentSpaceCastModel 𝓘(ℂ, ℂ) (f p.proj) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f p.proj p.snd) := by
      have h :=
        ((hf p.proj).mdifferentiableAt (by simp)).tangentSpaceCastModel_mfderiv_apply p.snd
      simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp, f₀, e] using h.symm
    rw [hf₀_self, hV₀_self, hdf₀]

/-- Frame expansion formula for `Manifold.completeLift` of a finite linear combination of
holomorphic vector fields with holomorphic coefficients. -/
theorem completeLift_sum_smul {ι : Type*} (s : Finset ι)
    (f : ι → M → ℂ) (hf : ∀ i ∈ s, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (f i))
    (V : ι → ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (hV : ∀ i ∈ s, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V i y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    completeLift (fun x ↦ ∑ i ∈ s, f i x • V i x) p =
      ∑ i ∈ s, (f i p.proj • completeLift (V i) p +
        (tangentSpaceCastModel 𝓘(ℂ, ℂ) (f i p.proj)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f i) p.proj p.snd)) • verticalLiftComplex (V i) p) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [completeLift_apply contMDiff_zero_section p]
    refine Prod.ext rfl ?_
    have hz : (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E)
          (extChartAt 𝓘(ℂ, E) p.proj).symm (fun _ ↦ 0) z : E)) = fun _ ↦ (0 : E) := by
      funext z; rw [VectorField.mpullback_apply]; exact map_zero _
    change fderiv ℂ (fun z : E ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E)
        (extChartAt 𝓘(ℂ, E) p.proj).symm (fun _ ↦ 0) z : E))
        (extChartAt 𝓘(ℂ, E) p.proj p.proj) p.snd = 0
    rw [hz, fderiv_const_apply]; rfl
  | cons a s ha ih =>
    have hf_a : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (f a) := hf a (Finset.mem_cons_self a s)
    have hV_a : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
        (fun y ↦ (⟨y, V a y⟩ : TangentBundle 𝓘(ℂ, E) M)) := hV a (Finset.mem_cons_self a s)
    have hf_s : ∀ i ∈ s, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (f i) :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hV_s : ∀ i ∈ s, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
        (fun y ↦ (⟨y, V i y⟩ : TangentBundle 𝓘(ℂ, E) M)) :=
      fun i hi ↦ hV i (Finset.mem_cons_of_mem hi)
    have hsum_eq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x • V i x) =
        (fun x ↦ f a x • V a x) + (fun x ↦ ∑ i ∈ s, f i x • V i x) := by
      funext x; exact Finset.sum_cons ha
    have hadd := completeLift_add (U := fun x ↦ f a x • V a x)
      (V := fun x ↦ ∑ i ∈ s, f i x • V i x) (hf_a.smul_section hV_a)
      (contMDiff_sum_smul_section s f hf_s V hV_s) p
    rw [hsum_eq, hadd, completeLift_smul_fun hf_a hV_a p, ih hf_s hV_s, Finset.sum_cons]

end ComplexCompleteLift

section Witnesses

private lemma contMDiff_of_contDiff_C {g : ℂ → ℂ} (hg : ContDiff ℂ ∞ g) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent ∞
      (fun z ↦ (⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm (g z)⟩ :
        TangentBundle 𝓘(ℂ, ℂ) ℂ)) := by
  intro z
  rw [contMDiffAt_section_iff]
  have htriv : (fun x : ℂ ↦ (trivializationAt ℂ (TangentSpace 𝓘(ℂ, ℂ)) z
      ⟨x, (tangentSpaceCastModel 𝓘(ℂ, ℂ) x).symm (g x)⟩).2) = g := by
    funext x
    rw [TangentBundle.trivializationAt_apply]
    change tangentCoordChange 𝓘(ℂ, ℂ) x z x (g x) = g x
    rw [tangentCoordChange_def]
    simp
  rw [htriv]
  exact hg.contDiffAt.contMDiffAt

private lemma mpullback_extChartAt_symm_C (g : ℂ → ℂ) (z : ℂ) :
    (fun ζ : ℂ ↦ (VectorField.mpullback 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extChartAt 𝓘(ℂ, ℂ) z).symm
      (fun η : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) η).symm (g η)) ζ : ℂ)) = g := by
  funext ζ
  rw [VectorField.mpullback_apply]
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
    PartialEquiv.coe_trans_symm, PartialEquiv.refl_symm, PartialEquiv.refl_coe, comp_apply,
    id_eq, comp_id, mfderiv_id]
  change (ContinuousLinearMap.id ℂ ℂ).inverse (g ζ) = g ζ
  rw [ContinuousLinearMap.inverse_id]
  rfl

/-- On $\mathbb{C}$, the complex complete lift of the Euler vector field $V(z) = z \partial_z$ at
$(z, w) \in T^{1,0}\mathbb{C}$ equals $(z, w)$. -/
theorem completeLift_scaling_witness (z w : ℂ) :
    completeLift (fun ζ : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm ζ)
      ⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm w⟩ = (z, w) := by
  let V : ∀ ζ : ℂ, TangentSpace 𝓘(ℂ, ℂ) ζ := fun ζ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm ζ
  have hV : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent ∞
      (fun ζ ↦ (⟨ζ, V ζ⟩ : TangentBundle 𝓘(ℂ, ℂ) ℂ)) :=
    contMDiff_of_contDiff_C contDiff_id
  change @Eq (ℂ × ℂ) (completeLift V ⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm w⟩) (z, w)
  rw [completeLift_apply hV ⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm w⟩]
  rw [mpullback_extChartAt_symm_C (fun ζ : ℂ ↦ ζ) z]
  change (z, fderiv ℂ id z w) = (z, w)
  rw [fderiv_id]
  rfl

/-- On $\mathbb{C}$, the complex complete lift of the quadratic holomorphic vector field
$W(z) = z^2 \partial_z$ at $(z, w) \in T^{1,0}\mathbb{C}$ equals $(z^2, 2zw)$. -/
theorem completeLift_quadratic_witness (z w : ℂ) :
    completeLift (fun ζ : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm (ζ ^ 2))
      ⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm w⟩ = (z ^ 2, 2 * z * w) := by
  let W : ∀ ζ : ℂ, TangentSpace 𝓘(ℂ, ℂ) ζ :=
    fun ζ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm (ζ ^ 2)
  have hW : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ).tangent ∞
      (fun ζ ↦ (⟨ζ, W ζ⟩ : TangentBundle 𝓘(ℂ, ℂ) ℂ)) :=
    contMDiff_of_contDiff_C (contDiff_id.pow 2)
  change @Eq (ℂ × ℂ) (completeLift W ⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm w⟩)
    (z ^ 2, 2 * z * w)
  rw [completeLift_apply hW ⟨z, (tangentSpaceCastModel 𝓘(ℂ, ℂ) z).symm w⟩]
  rw [mpullback_extChartAt_symm_C (fun ζ : ℂ ↦ ζ ^ 2) z]
  change (z ^ 2, fderiv ℂ (fun ζ : ℂ ↦ ζ ^ 2) z w) = (z ^ 2, 2 * z * w)
  rw [(hasDerivAt_pow 2 z).hasFDerivAt.fderiv]
  refine Prod.ext rfl ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, smul_eq_mul]
  ring

/-- Lie bracket preservation witness on $T^{1,0}\mathbb{C}$ for $V(z) = z \partial_z$ and
$W(z) = z^2 \partial_z$. -/
theorem mlieBracket_completeLift_witness :
    VectorField.mlieBracket 𝓘(ℂ, ℂ).tangent
        (completeLift (fun ζ : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm ζ))
        (completeLift (fun ζ : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm (ζ ^ 2))) =
      completeLift (VectorField.mlieBracket 𝓘(ℂ, ℂ)
        (fun ζ : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm ζ)
        (fun ζ : ℂ ↦ (tangentSpaceCastModel 𝓘(ℂ, ℂ) ζ).symm (ζ ^ 2))) :=
  mlieBracket_completeLift (contMDiff_of_contDiff_C contDiff_id)
    (contMDiff_of_contDiff_C (contDiff_id.pow 2))

end Witnesses

end Manifold

end
