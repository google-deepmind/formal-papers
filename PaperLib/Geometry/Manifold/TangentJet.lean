module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Tangent-Bundle Coordinate Formulas and Chart-Level Lie Bracket Lifts

Reusable chart-coordinate transition formulas on the second-order tangent bundle $T(TM)$,
evaluation of the manifold derivative of the tangent-bundle projection, differentiability of
extended-chart pullbacks of vector fields, and chart-level Lie bracket preservation for lifts
of the form $(V_0(z), DV_0(z)(w))$. All results are proved under standard Lean axioms.

## Main declarations

- `Manifold.differentiableAt_mpullback_extChartAt_symm`: Fréchet differentiability of the
  extended-chart pullback of a $C^2$ vector field.
- `Manifold.tangentCoordChange_tangent_apply`: jet formula for the tangent coordinate change of
  $T(TM)$.
- `Manifold.mfderiv_proj_apply`: pointwise evaluation of $d\pi_p : T_p(TM) \to T_{p.1}M$.
- `Manifold.mlieBracket_tangentLift_chart_eq`: chart-level Lie bracket preservation
  $[\widetilde{U}, \widetilde{V}] = \widetilde{[U, V]}$.
- `Manifold.mfderiv_proj_tangent_witness`: concrete evaluation of $d\pi$ on $T\mathbb{C}$.

## References

- K. Yano and S. Ishihara, *Tangent and Cotangent Bundles: Differential Geometry*, Marcel Dekker,
  1973, Chapter I.
- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Mathematics
  1591, Springer, 1994, Chapter 2.
* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Set Topology VectorField
open scoped Bundle ContDiff Manifold

noncomputable section

namespace Manifold

/-- Fréchet differentiability of the extended-chart pullback of a $C^2$ vector field at any
point in the domain of the chart centered at `x₀`. -/
theorem differentiableAt_mpullback_extChartAt_symm
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M]
    {V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x}
    (hV : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)))
    (x₀ x : M) (hx : x ∈ (chartAt E x₀).source) :
    DifferentiableAt 𝕜 (fun z : E ↦
      (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) x₀).symm V z : E))
      (extChartAt 𝓘(𝕜, E) x₀ x) := by
  have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
    (n := ∞) (x := x₀) (by simp)
  rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at h
  have hmem : extChartAt 𝓘(𝕜, E) x₀ x ∈ (extChartAt 𝓘(𝕜, E) x₀).target :=
    (extChartAt 𝓘(𝕜, E) x₀).map_source (by rw [extChartAt_source]; exact hx)
  exact (h.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hmem)).differentiableAt (by norm_num)

/-- Transition map formula for the second-order tangent bundle $T(TM)$ in preferred charts:
for $q \in TM$ over the domain of the chart at $p.1$, the fiber coordinate change at $q$ is the
jet $(D\varphi(w_1), D^2\varphi(w_1, q_2) + D\varphi(w_2))$ of the base transition map
$\varphi = e_p \circ e_q^{-1}$. -/
theorem tangentCoordChange_tangent_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M]
    (p q : TangentBundle 𝓘(𝕜, E) M) (hq : q.proj ∈ (chartAt E p.proj).source) (w : E × E) :
    tangentCoordChange 𝓘(𝕜, E).tangent q p q w =
      (fderiv 𝕜 (extChartAt 𝓘(𝕜, E) p.proj ∘ (extChartAt 𝓘(𝕜, E) q.proj).symm)
          (extChartAt 𝓘(𝕜, E) q.proj q.proj) w.1,
       fderiv 𝕜 (fderiv 𝕜 (extChartAt 𝓘(𝕜, E) p.proj ∘ (extChartAt 𝓘(𝕜, E) q.proj).symm))
          (extChartAt 𝓘(𝕜, E) q.proj q.proj) w.1 q.snd +
        fderiv 𝕜 (extChartAt 𝓘(𝕜, E) p.proj ∘ (extChartAt 𝓘(𝕜, E) q.proj).symm)
          (extChartAt 𝓘(𝕜, E) q.proj q.proj) w.2) := by
  set x₀ := p.proj
  set x := q.proj
  set v : E := q.snd
  set e₀ := extChartAt 𝓘(𝕜, E) x₀
  set e := extChartAt 𝓘(𝕜, E) x
  set eT₀ := extChartAt 𝓘(𝕜, E).tangent p
  set eT := extChartAt 𝓘(𝕜, E).tangent q
  let φ : E → E := e₀ ∘ e.symm
  have heT_q : eT q = (e x, v) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x))
  have hev : (eT₀ ∘ eT.symm) =ᶠ[𝓝 (eT q)]
      fun a : E × E ↦ (φ a.1, fderiv 𝕜 φ a.1 a.2) := by
    have hfst : ContinuousAt (Prod.fst : E × E → E) (eT q) := continuousAt_fst
    have ha1 : ∀ᶠ a : E × E in 𝓝 (eT q), a.1 ∈ e.target := by
      refine hfst.eventually ((isOpen_extChartAt_target x).mem_nhds ?_)
      rw [heT_q]
      exact mem_extChartAt_target x
    have ha2 : ∀ᶠ a : E × E in 𝓝 (eT q), e.symm a.1 ∈ (chartAt E x₀).source := by
      have hcomp : ContinuousAt (fun a : E × E ↦ e.symm a.1) (eT q) := by
        rw [heT_q]
        exact (continuousAt_extChartAt_symm (I := 𝓘(𝕜, E)) x).comp
          (f := Prod.fst) continuousAt_fst
      refine hcomp.eventually ((chartAt E x₀).open_source.mem_nhds ?_)
      rw [heT_q]
      change e.symm (e x) ∈ (chartAt E x₀).source
      rw [extChartAt_to_inv]
      exact hq
    filter_upwards [ha1, ha2] with a ha1' ha2'
    have hxa : e.symm a.1 ∈ (extChartAt 𝓘(𝕜, E) x).source := e.map_target ha1'
    have ha2'' : e.symm a.1 ∈ (extChartAt 𝓘(𝕜, E) x₀).source := by
      rw [extChartAt_source]
      exact ha2'
    let b : TangentBundle 𝓘(𝕜, E) M := eT.symm a
    have hb1 : b.proj = e.symm a.1 := TangentBundle.coe_chartAt_symm_fst a q
    have ha1'' : a.1 ∈ (chartAt E q.proj).target := by simpa [e] using ha1'
    have ha_tgt : a ∈ eT.target := by
      rw [extChartAt_target]
      exact ⟨(TangentBundle.mem_chart_target_iff a q).2 ha1'', mem_range_self _⟩
    have hright : eT b = a := eT.right_inv ha_tgt
    have hfiber : tangentCoordChange 𝓘(𝕜, E) b.proj x b.proj b.snd = a.2 := congrArg Prod.snd hright
    have hcc : tangentCoordChange 𝓘(𝕜, E) x x₀ (e.symm a.1) = fderiv 𝕜 φ a.1 := by
      rw [tangentCoordChange_def]
      simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      rw [e.right_inv ha1']
    apply Prod.ext
    · change e₀ b.proj = φ a.1
      rw [hb1]
      rfl
    · change tangentCoordChange 𝓘(𝕜, E) b.proj x₀ b.proj b.snd = fderiv 𝕜 φ a.1 a.2
      rw [← hcc, ← hfiber, ← hb1]
      have hmem :
          (b.proj ∈ (extChartAt 𝓘(𝕜, E) b.proj).source ∧ b.proj ∈ (extChartAt 𝓘(𝕜, E) x).source) ∧
            b.proj ∈ (extChartAt 𝓘(𝕜, E) x₀).source :=
        ⟨⟨mem_extChartAt_source b.proj, hb1 ▸ hxa⟩, hb1 ▸ ha2''⟩
      exact (tangentCoordChange_comp (I := 𝓘(𝕜, E)) (w := b.proj) (x := x) (y := x₀) (z := b.proj)
        (v := b.snd) hmem).symm
  have hφ_smooth : ContDiffAt 𝕜 2 φ (e x) := by
    have he₀_m : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ e₀ x :=
      contMDiffAt_extChartAt' (I := 𝓘(𝕜, E)) (x := x₀) (x' := x) hq
    have he_symm_m : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ e.symm (e x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (he₀_m.comp_of_eq he_symm_m (extChartAt_to_inv x))).of_le (by norm_num)
  have hderiv : HasFDerivAt (fun a : E × E ↦ (φ a.1, fderiv 𝕜 φ a.1 a.2))
      ((fderiv 𝕜 φ (e x)).comp (ContinuousLinearMap.fst 𝕜 E E) |>.prod
        (((fderiv 𝕜 (fderiv 𝕜 φ) (e x)).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v +
          (fderiv 𝕜 φ (e x)).comp (ContinuousLinearMap.snd 𝕜 E E))) (e x, v) := by
    have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst 𝕜 E E) (e x, v) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : E × E → E) (ContinuousLinearMap.snd 𝕜 E E) (e x, v) :=
      hasFDerivAt_snd
    have h1 : HasFDerivAt (fun a : E × E ↦ φ a.1)
        ((fderiv 𝕜 φ (e x)).comp (ContinuousLinearMap.fst 𝕜 E E)) (e x, v) :=
      (hφ_smooth.differentiableAt (by norm_num)).hasFDerivAt.comp (e x, v) hfst
    have h2a : HasFDerivAt (fun a : E × E ↦ fderiv 𝕜 φ a.1)
        ((fderiv 𝕜 (fderiv 𝕜 φ) (e x)).comp (ContinuousLinearMap.fst 𝕜 E E)) (e x, v) :=
      ((hφ_smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp
        (e x, v) hfst
    have h2 : HasFDerivAt (fun a : E × E ↦ fderiv 𝕜 φ a.1 a.2)
        (((fderiv 𝕜 (fderiv 𝕜 φ) (e x)).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v +
          (fderiv 𝕜 φ (e x)).comp (ContinuousLinearMap.snd 𝕜 E E)) (e x, v) :=
      (h2a.clm_apply hsnd).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp [add_comm])
    exact h1.prodMk h2
  rw [tangentCoordChange_def]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change fderiv 𝕜 (eT₀ ∘ eT.symm) (eT q) w = _
  rw [hev.fderiv_eq, heT_q, hderiv.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.flip_apply]
  rfl

/-- Pointwise evaluation of the manifold derivative $d\pi_p : T_p(TM) \to T_{p.1}M$ of the
bundle projection $\pi : TM \to M$: in preferred coordinates it projects
$(w_1, w_2) \mapsto w_1$. -/
theorem mfderiv_proj_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M]
    (p : TangentBundle 𝓘(𝕜, E) M) (v : TangentSpace 𝓘(𝕜, E).tangent p) :
    (mfderiv 𝓘(𝕜, E).tangent 𝓘(𝕜, E) Bundle.TotalSpace.proj p v : E) = (v : E × E).1 := by
  have : IsManifold 𝓘(𝕜, E).tangent ∞ (TangentBundle 𝓘(𝕜, E) M) := inferInstance
  set e := extChartAt 𝓘(𝕜, E) p.proj
  set eT := extChartAt 𝓘(𝕜, E).tangent p
  have hproj_mdiff : MDifferentiableAt 𝓘(𝕜, E).tangent 𝓘(𝕜, E) Bundle.TotalSpace.proj p :=
    (contMDiffAt_proj (TangentSpace 𝓘(𝕜, E)) (n := ∞)).mdifferentiableAt (by simp)
  have hchart := DFunLike.congr_fun hproj_mdiff.mfderiv (v : E × E)
  simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ] at hchart
  have hev : (e ∘ Bundle.TotalSpace.proj ∘ eT.symm) =ᶠ[𝓝 (eT p)] Prod.fst := by
    filter_upwards [extChartAt_target_mem_nhds p] with a ha
    have ha1 : a.1 ∈ (chartAt E p.proj).target := by
      rw [extChartAt_target] at ha
      exact (TangentBundle.mem_chart_target_iff a p).1 ha.1
    change (chartAt E p.proj) ((chartAt (ModelProd E E) p).symm a).proj = a.1
    rw [TangentBundle.coe_chartAt_symm_fst a p, (chartAt E p.proj).right_inv ha1]
  rw [hchart, hev.fderiv_eq, fderiv_fst]
  rfl

private lemma lieBracket_tangentLift_apply
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {U₀ V₀ : E → E} {z v : E}
    (hU₀ : ContDiffAt 𝕜 3 U₀ z) (hV₀ : ContDiffAt 𝕜 3 V₀ z) :
    lieBracket 𝕜 (fun a : E × E ↦ (U₀ a.1, fderiv 𝕜 U₀ a.1 a.2))
        (fun a : E × E ↦ (V₀ a.1, fderiv 𝕜 V₀ a.1 a.2)) (z, v) =
      (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) z,
       fderiv 𝕜 (fun ζ : E ↦
        (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
          (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) ζ : E)) z v) := by
  let Utilde : E × E → E × E := fun a ↦ (U₀ a.1, fderiv 𝕜 U₀ a.1 a.2)
  let Vtilde : E × E → E × E := fun a ↦ (V₀ a.1, fderiv 𝕜 V₀ a.1 a.2)
  have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst 𝕜 E E) (z, v) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : E × E → E) (ContinuousLinearMap.snd 𝕜 E E) (z, v) :=
    hasFDerivAt_snd
  have hU_d : HasFDerivAt Utilde
      ((fderiv 𝕜 U₀ z).comp (ContinuousLinearMap.fst 𝕜 E E) |>.prod
        (((fderiv 𝕜 (fderiv 𝕜 U₀) z).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v +
          (fderiv 𝕜 U₀ z).comp (ContinuousLinearMap.snd 𝕜 E E))) (z, v) := by
    have h1 : HasFDerivAt (fun a : E × E ↦ U₀ a.1)
        ((fderiv 𝕜 U₀ z).comp (ContinuousLinearMap.fst 𝕜 E E)) (z, v) :=
      (hU₀.differentiableAt (by norm_num)).hasFDerivAt.comp (z, v) hfst
    have h2a : HasFDerivAt (fun a : E × E ↦ fderiv 𝕜 U₀ a.1)
        ((fderiv 𝕜 (fderiv 𝕜 U₀) z).comp (ContinuousLinearMap.fst 𝕜 E E)) (z, v) :=
      ((hU₀.fderiv_right (m := 2) le_rfl).differentiableAt (by norm_num)).hasFDerivAt.comp
        (z, v) hfst
    have h2 : HasFDerivAt (fun a : E × E ↦ fderiv 𝕜 U₀ a.1 a.2)
        (((fderiv 𝕜 (fderiv 𝕜 U₀) z).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v +
          (fderiv 𝕜 U₀ z).comp (ContinuousLinearMap.snd 𝕜 E E)) (z, v) :=
      (h2a.clm_apply hsnd).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
    exact h1.prodMk h2
  have hV_d : HasFDerivAt Vtilde
      ((fderiv 𝕜 V₀ z).comp (ContinuousLinearMap.fst 𝕜 E E) |>.prod
        (((fderiv 𝕜 (fderiv 𝕜 V₀) z).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v +
          (fderiv 𝕜 V₀ z).comp (ContinuousLinearMap.snd 𝕜 E E))) (z, v) := by
    have h1 : HasFDerivAt (fun a : E × E ↦ V₀ a.1)
        ((fderiv 𝕜 V₀ z).comp (ContinuousLinearMap.fst 𝕜 E E)) (z, v) :=
      (hV₀.differentiableAt (by norm_num)).hasFDerivAt.comp (z, v) hfst
    have h2a : HasFDerivAt (fun a : E × E ↦ fderiv 𝕜 V₀ a.1)
        ((fderiv 𝕜 (fderiv 𝕜 V₀) z).comp (ContinuousLinearMap.fst 𝕜 E E)) (z, v) :=
      ((hV₀.fderiv_right (m := 2) le_rfl).differentiableAt (by norm_num)).hasFDerivAt.comp
        (z, v) hfst
    have h2 : HasFDerivAt (fun a : E × E ↦ fderiv 𝕜 V₀ a.1 a.2)
        (((fderiv 𝕜 (fderiv 𝕜 V₀) z).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v +
          (fderiv 𝕜 V₀ z).comp (ContinuousLinearMap.snd 𝕜 E E)) (z, v) :=
      (h2a.clm_apply hsnd).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
    exact h1.prodMk h2
  have h_eq : (fun ζ : E ↦
      (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) ζ : E)) =
      fun ζ ↦ fderiv 𝕜 V₀ ζ (U₀ ζ) - fderiv 𝕜 U₀ ζ (V₀ ζ) := by
    funext ζ
    rw [lieBracket_eq]
  have hlie_d : HasFDerivAt (fun ζ : E ↦
      (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) ζ : E))
      (((fderiv 𝕜 (fderiv 𝕜 V₀) z).flip (U₀ z) + (fderiv 𝕜 V₀ z).comp (fderiv 𝕜 U₀ z)) -
        ((fderiv 𝕜 (fderiv 𝕜 U₀) z).flip (V₀ z) + (fderiv 𝕜 U₀ z).comp (fderiv 𝕜 V₀ z))) z := by
    rw [h_eq]
    have hdV : HasFDerivAt (fun ζ ↦ fderiv 𝕜 V₀ ζ (U₀ ζ))
        ((fderiv 𝕜 (fderiv 𝕜 V₀) z).flip (U₀ z) + (fderiv 𝕜 V₀ z).comp (fderiv 𝕜 U₀ z)) z :=
      (((hV₀.fderiv_right (m := 2) le_rfl).differentiableAt
        (by norm_num)).hasFDerivAt.clm_apply
        (hU₀.differentiableAt (by norm_num)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
    have hdU : HasFDerivAt (fun ζ ↦ fderiv 𝕜 U₀ ζ (V₀ ζ))
        ((fderiv 𝕜 (fderiv 𝕜 U₀) z).flip (V₀ z) + (fderiv 𝕜 U₀ z).comp (fderiv 𝕜 V₀ z)) z :=
      (((hU₀.fderiv_right (m := 2) le_rfl).differentiableAt
        (by norm_num)).hasFDerivAt.clm_apply
        (hV₀.differentiableAt (by norm_num)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
    exact hdV.sub hdU
  have hU_fd : fderiv 𝕜 (fun a : E × E ↦ (U₀ a.1, fderiv 𝕜 U₀ a.1 a.2)) (z, v) = _ :=
    hU_d.fderiv
  have hV_fd : fderiv 𝕜 (fun a : E × E ↦ (V₀ a.1, fderiv 𝕜 V₀ a.1 a.2)) (z, v) = _ :=
    hV_d.fderiv
  rw [lieBracket_eq]
  change (fderiv 𝕜 (fun a : E × E ↦ (V₀ a.1, fderiv 𝕜 V₀ a.1 a.2)) (z, v)
      (U₀ z, fderiv 𝕜 U₀ z v) -
    fderiv 𝕜 (fun a : E × E ↦ (U₀ a.1, fderiv 𝕜 U₀ a.1 a.2)) (z, v)
      (V₀ z, fderiv 𝕜 V₀ z v)) = _
  rw [hU_fd, hV_fd, hlie_d.fderiv]
  refine Prod.ext ?_ ?_
  · rw [lieBracket_eq]
    rfl
  · simp only [Prod.snd_sub, sub_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_apply, ContinuousLinearMap.flip_apply]
    have hsymmV : fderiv 𝕜 (fderiv 𝕜 V₀) z (U₀ z) v = fderiv 𝕜 (fderiv 𝕜 V₀) z v (U₀ z) :=
      (hV₀.isSymmSndFDerivAt (by norm_num)).eq (U₀ z) v
    have hsymmU : fderiv 𝕜 (fderiv 𝕜 U₀) z (V₀ z) v = fderiv 𝕜 (fderiv 𝕜 U₀) z v (V₀ z) :=
      (hU₀.isSymmSndFDerivAt (by norm_num)).eq (V₀ z) v
    rw [hsymmV, hsymmU]

/-- Chart-level Lie bracket identity for any tangent-bundle lift $V \mapsto \widetilde{V}$
whose coordinate expression is $(V_0(z), DV_0(z)(w))$. -/
theorem mlieBracket_tangentLift_chart_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M]
    (L : (∀ x : M, TangentSpace 𝓘(𝕜, E) x) → ∀ p : TangentBundle 𝓘(𝕜, E) M,
      TangentSpace 𝓘(𝕜, E).tangent p)
    (m k : ℕ∞) (hm : 3 ≤ m)
    (_hL_md : ∀ {V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x},
      ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent m
        (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)) →
      MDifferentiable 𝓘(𝕜, E).tangent 𝓘(𝕜, E).tangent.tangent
        (fun q ↦ (⟨q, L V q⟩ :
          TangentBundle 𝓘(𝕜, E).tangent (TangentBundle 𝓘(𝕜, E) M))))
    (hL_pb : ∀ {V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x},
      ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent m
        (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)) →
      ∀ (p : TangentBundle 𝓘(𝕜, E) M) {w : E × E}, w.1 ∈ (chartAt E p.proj).target →
        VectorField.mpullback 𝓘(𝕜, E × E) 𝓘(𝕜, E).tangent
          (extChartAt 𝓘(𝕜, E).tangent p).symm (L V) w =
          (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) p.proj).symm V w.1,
           fderiv 𝕜 (fun z : E ↦
             (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) p.proj).symm V z : E))
             w.1 w.2))
    (hL_apply : ∀ {V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x},
      ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent k
        (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)) →
      ∀ p : TangentBundle 𝓘(𝕜, E) M,
        L V p =
          (V p.proj,
           fderiv 𝕜 (fun z : E ↦
             (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) p.proj).symm V z : E))
             (extChartAt 𝓘(𝕜, E) p.proj p.proj) p.snd))
    {U V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x}
    (hU : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent m
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(𝕜, E) M)))
    (hV : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent m
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)))
    (hUV : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent k
      (fun y ↦ (⟨y, VectorField.mlieBracket 𝓘(𝕜, E) U V y⟩ : TangentBundle 𝓘(𝕜, E) M))) :
    VectorField.mlieBracket 𝓘(𝕜, E).tangent (L U) (L V) =
      L (VectorField.mlieBracket 𝓘(𝕜, E) U V) := by
  have : IsManifold 𝓘(𝕜, E) (2 : ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(𝕜, E) (minSmoothness 𝕜 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(𝕜, E).tangent ∞ (TangentBundle 𝓘(𝕜, E) M) := inferInstance
  have hm2 : (2 : ℕ∞ω) ≤ m := le_trans (by norm_num) (WithTop.coe_le_coe.mpr hm)
  have hm3 : (3 : ℕ∞ω) ≤ m := WithTop.coe_le_coe.mpr hm
  have hU2 : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent 2
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(𝕜, E) M)) := hU.of_le hm2
  have hV2 : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent 2
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)) := hV.of_le hm2
  have h_eq_lie : ∀ A B : ∀ x : E, TangentSpace 𝓘(𝕜, E) x,
      VectorField.mlieBracket 𝓘(𝕜, E) A B = lieBracket 𝕜 (A : E → E) (B : E → E) := fun A B ↦ by
    ext z
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact congrFun (lieBracketWithin_univ (𝕜 := 𝕜) (V := (A : E → E)) (W := (B : E → E))) z
  ext p
  · rw [hL_apply hUV p]
    set x₀ := p.proj
    set v₀ : E := p.snd
    set e := extChartAt 𝓘(𝕜, E) x₀
    set eT := extChartAt 𝓘(𝕜, E).tangent p
    let U₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm U z
    let V₀ : E → E := fun z ↦ VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z
    have hU₀_smooth : ContDiffAt 𝕜 3 U₀ (e x₀) := by
      have h := (hU.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
        (n := ∞) (x := x₀) (by simp)
      rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at h
      exact (h.contDiffAt (extChartAt_target_mem_nhds (I := 𝓘(𝕜, E)) x₀)).of_le hm3
    have hV₀_smooth : ContDiffAt 𝕜 3 V₀ (e x₀) := by
      have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
        (n := ∞) (x := x₀) (by simp)
      rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at h
      exact (h.contDiffAt (extChartAt_target_mem_nhds (I := 𝓘(𝕜, E)) x₀)).of_le hm3
    have hUV₀_eq : (fun z : E ↦
        (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm
          (VectorField.mlieBracket 𝓘(𝕜, E) U V) z : E)) =ᶠ[𝓝 (e x₀)]
        fun z : E ↦
          (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
            (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) z : E) := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(𝕜, E)) x₀] with z hz
      have he_symm := (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)
      have hmp := VectorField.mpullback_mlieBracket (𝕜 := 𝕜) (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, E))
        (n := ∞) ((hU2 (e.symm z)).mdifferentiableAt (by norm_num))
        ((hV2 (e.symm z)).mdifferentiableAt (by norm_num))
        he_symm (by simp)
      change (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm
          (VectorField.mlieBracket 𝓘(𝕜, E) U V) z : E) = _
      rw [hmp, h_eq_lie]
    have hmlie_x₀ : (VectorField.mlieBracket 𝓘(𝕜, E) U V x₀ : E) =
        lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
          (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) (e x₀) := by
      have hself := VectorField.mpullbackWithin_extChartAt_symm_self
        (VectorField.mlieBracket 𝓘(𝕜, E) U V) x₀
      rw [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hself
      have h0 := hUV₀_eq.self_of_nhds
      change (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm
          (VectorField.mlieBracket 𝓘(𝕜, E) U V) (e x₀) : E) = _ at h0
      change (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm
          (VectorField.mlieBracket 𝓘(𝕜, E) U V) (e x₀) : E) =
        VectorField.mlieBracket 𝓘(𝕜, E) U V x₀ at hself
      exact hself.symm.trans h0
    let Utilde : E × E → E × E := fun a ↦ (U₀ a.1, fderiv 𝕜 U₀ a.1 a.2)
    let Vtilde : E × E → E × E := fun a ↦ (V₀ a.1, fderiv 𝕜 V₀ a.1 a.2)
    have hUtilde_eq : (fun a : E × E ↦
        (VectorField.mpullback 𝓘(𝕜, E × E) 𝓘(𝕜, E).tangent eT.symm (L U) a : E × E)) =ᶠ[𝓝 (eT p)]
        Utilde := by
      filter_upwards [extChartAt_target_mem_nhds p] with a ha
      rw [extChartAt_target] at ha
      exact hL_pb hU p ((TangentBundle.mem_chart_target_iff a p).1 ha.1)
    have hVtilde_eq : (fun a : E × E ↦
        (VectorField.mpullback 𝓘(𝕜, E × E) 𝓘(𝕜, E).tangent eT.symm (L V) a : E × E)) =ᶠ[𝓝 (eT p)]
        Vtilde := by
      filter_upwards [extChartAt_target_mem_nhds p] with a ha
      rw [extChartAt_target] at ha
      exact hL_pb hV p ((TangentBundle.mem_chart_target_iff a p).1 ha.1)
    have heT_p : eT p = (e x₀, v₀) :=
      Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x₀))
    have hmlie_p : VectorField.mlieBracket 𝓘(𝕜, E).tangent (L U) (L V) p =
        lieBracket 𝕜 (Utilde : ∀ x : E × E, TangentSpace 𝓘(𝕜, E × E) x)
          (Vtilde : ∀ x : E × E, TangentSpace 𝓘(𝕜, E × E) x) (e x₀, v₀) := by
      have hbr := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := 𝕜) (L U) (L V) univ p
      rw [preimage_univ, univ_inter, mlieBracketWithin_univ, ModelWithCorners.range_eq_univ,
        VectorField.mpullbackWithin_univ, VectorField.mpullbackWithin_univ] at hbr
      change lieBracketWithin 𝕜
        (fun a : E × E ↦ (VectorField.mpullback 𝓘(𝕜, E × E) 𝓘(𝕜, E).tangent eT.symm
          (L U) a : E × E))
        (fun a : E × E ↦ (VectorField.mpullback 𝓘(𝕜, E × E) 𝓘(𝕜, E).tangent eT.symm
          (L V) a : E × E)) univ (eT p) =
        VectorField.mlieBracket 𝓘(𝕜, E).tangent (L U) (L V) p at hbr
      rw [← hbr, Filter.EventuallyEq.lieBracketWithin_vectorField_eq_nhds hUtilde_eq hVtilde_eq]
      exact (congrFun (lieBracketWithin_univ (𝕜 := 𝕜)) (eT p)).trans
        (congrArg (lieBracket 𝕜 Utilde Vtilde) heT_p)
    rw [hmlie_p, lieBracket_tangentLift_apply hU₀_smooth hV₀_smooth, hmlie_x₀]
    change (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) (e x₀),
      fderiv 𝕜 (fun ζ : E ↦ (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) ζ : E)) (e x₀) v₀) =
      (lieBracket 𝕜 (U₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x)
        (V₀ : ∀ x : E, TangentSpace 𝓘(𝕜, E) x) (e x₀),
      fderiv 𝕜 (fun z : E ↦ (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm
        (VectorField.mlieBracket 𝓘(𝕜, E) U V) z : E)) (e x₀) v₀)
    rw [hUV₀_eq.fderiv_eq]

/-- Non-vacuity witness on $T\mathbb{C}$: the bundle projection differential projects $(w_1, w_2)$
onto its horizontal component $w_1$. -/
theorem mfderiv_proj_tangent_witness
    (p : TangentBundle 𝓘(ℂ, ℂ) ℂ) (v : TangentSpace 𝓘(ℂ, ℂ).tangent p) :
    (mfderiv 𝓘(ℂ, ℂ).tangent 𝓘(ℂ, ℂ) Bundle.TotalSpace.proj p v : ℂ) = (v : ℂ × ℂ).1 :=
  mfderiv_proj_apply p v

end Manifold

end
