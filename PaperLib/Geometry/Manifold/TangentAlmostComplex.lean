module

public import PaperLib.Geometry.Manifold.TangentJet
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Canonical Integrable Almost Complex Structures on Tangent Bundles

Construction and integrability of the canonical smooth almost complex structures on the real
tangent bundle $TM$ and the holomorphic tangent bundle $T^{1,0}M$ of a complex manifold $M$,
together with pseudoholomorphicity of the bundle projection $\pi : TM \to M$. All results are
proved under standard Lean axioms.

## Main declarations

- `Manifold.isManifold_real_tangentBundle`: smooth real manifold structure on
  `TangentBundle 𝓘(ℂ, E) M`.
- `Manifold.tangentCoordChange_tangent_smul_I`: $\mathbb{C}$-linearity of the real tangent
  coordinate changes on $TM$.
- `Manifold.tangentBundleAlmostComplexStructure`,
  `Manifold.tangentBundleAlmostComplexStructure_def`,
  `Manifold.tangentBundleAlmostComplexStructure_apply`: canonical almost complex structure
  $J_{TM}$ on $TM$.
- `Manifold.toEndomorphism_tangentBundleAlmostComplexStructure`: endomorphism representation of
  $J_{TM}$.
- `Manifold.nijenhuis_tangentBundleAlmostComplexStructure`: vanishing of the Nijenhuis tensor of
  $J_{TM}$.
- `Manifold.isPseudoholomorphic_proj_tangentBundleAlmostComplexStructure`: pseudoholomorphicity
  of $\pi : TM \to M$.
- `Manifold.tangentCoordChange_holomorphicTangent_smul_I`,
  `Manifold.holomorphicTangentBundleAlmostComplexStructure`,
  `Manifold.holomorphicTangentBundleAlmostComplexStructure_def`,
  `Manifold.holomorphicTangentBundleAlmostComplexStructure_apply`,
  `Manifold.nijenhuis_holomorphicTangentBundleAlmostComplexStructure`: canonical integrable almost
  complex structure on $T^{1,0}M$.

## References

- K. Yano and S. Ishihara, *Tangent and Cotangent Bundles: Differential Geometry*, Marcel Dekker,
  1973, Chapter I.
- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Mathematics
  1591, Springer, 1994, Chapter 2.
* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter Function Set Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Manifold

open TauCeti

/-- The holomorphic tangent bundle `TangentBundle 𝓘(ℂ, E) M`, viewed as a real manifold modelled
on `𝓘(ℝ, E).tangent`, is smooth (`C^∞`). -/
theorem isManifold_real_tangentBundle (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsManifold 𝓘(ℝ, E).tangent ∞ (TangentBundle 𝓘(ℂ, E) M) := by
  have h1 : IsManifold (𝓘(ℂ, E).tangent.restrictScalars ℝ) ∞ (TangentBundle 𝓘(ℂ, E) M) :=
    ModelWithCorners.isManifold_restrictScalars (I := 𝓘(ℂ, E).tangent) (𝕜 := ℝ) inferInstance
  have h2 : 𝓘(ℂ, E).tangent.restrictScalars ℝ = 𝓘(ℝ, E).tangent := by
    change (𝓘(ℂ, E).prod 𝓘(ℂ, E)).restrictScalars ℝ = 𝓘(ℝ, E).prod 𝓘(ℝ, E)
    rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars]
  rwa [h2] at h1

/-- Complex linearity of the real tangent coordinate changes on $TM$ for a complex manifold $M$. -/
theorem tangentCoordChange_tangent_smul_I
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p q r : TangentBundle 𝓘(ℝ, E) M)
    (hr : r ∈ (chartAt (ModelProd E E) p).source ∩ (chartAt (ModelProd E E) q).source)
    (w : E × E) :
    tangentCoordChange 𝓘(ℝ, E).tangent p q r (Complex.I • w) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E).tangent p q r w := by
  let Φ := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) M
  have hrp : r.proj ∈ (chartAt E p.proj).source := (TangentBundle.mem_chart_source_iff r p).1 hr.1
  have hrq : r.proj ∈ (chartAt E q.proj).source := (TangentBundle.mem_chart_source_iff r q).1 hr.2
  have hΦ_proj : ∀ b : TangentBundle 𝓘(ℝ, E) M, (Φ.symm b).proj = b.proj := fun b ↦
    TangentBundle.restrictScalarsHomeomorph_symm_proj (𝕜 := ℝ) (𝕜' := ℂ) (M := M) b
  have h : Φ.symm r ∈ (extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).source ∩
      (extChartAt 𝓘(ℂ, E).tangent (Φ.symm q)).source := by
    rw [extChartAt_source (I := 𝓘(ℂ, E).tangent), extChartAt_source (I := 𝓘(ℂ, E).tangent)]
    refine ⟨(TangentBundle.mem_chart_source_iff (Φ.symm r) (Φ.symm p)).2 ?_,
      (TangentBundle.mem_chart_source_iff (Φ.symm r) (Φ.symm q)).2 ?_⟩
    · rw [hΦ_proj, hΦ_proj]; exact hrp
    · rw [hΦ_proj, hΦ_proj]; exact hrq
  have h1 := (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, E).tangent) h).restrictScalars ℝ
  have hR : r ∈ (extChartAt 𝓘(ℝ, E).tangent p).source ∩
      (extChartAt 𝓘(ℝ, E).tangent q).source := by
    rw [extChartAt_source (I := 𝓘(ℝ, E).tangent), extChartAt_source (I := 𝓘(ℝ, E).tangent)]
    exact hr
  have h2 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E).tangent) hR
  simp only [ModelWithCorners.range_eq_univ] at h1 h2
  have hp_eq : ∀ b : TangentBundle 𝓘(ℝ, E) M, b.proj ∈ (chartAt E p.proj).source →
      extChartAt 𝓘(ℂ, E).tangent (Φ.symm p) (Φ.symm b) = extChartAt 𝓘(ℝ, E).tangent p b := by
    intro b hb
    have hp1 : (Φ.symm p).proj = p.proj := hΦ_proj p
    have hb1 : (Φ.symm b).proj = b.proj := hΦ_proj b
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℂ, E) (Φ.symm p).proj (Φ.symm b).proj = extChartAt 𝓘(ℝ, E) p.proj b.proj
      rw [hp1, hb1]; rfl
    · change (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (Φ.symm p).proj (Φ.symm b)).2 =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.proj b).2
      rw [hp1]
      exact congrArg Prod.snd
        (TangentBundle.trivializationAt_restrictScalarsHomeomorph_symm
          (𝕜 := ℝ) (𝕜' := ℂ) M p.proj b hb)
  have hq_eq : ∀ b : TangentBundle 𝓘(ℝ, E) M, b.proj ∈ (chartAt E q.proj).source →
      extChartAt 𝓘(ℂ, E).tangent (Φ.symm q) (Φ.symm b) = extChartAt 𝓘(ℝ, E).tangent q b := by
    intro b hb
    have hq1 : (Φ.symm q).proj = q.proj := hΦ_proj q
    have hb1 : (Φ.symm b).proj = b.proj := hΦ_proj b
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℂ, E) (Φ.symm q).proj (Φ.symm b).proj = extChartAt 𝓘(ℝ, E) q.proj b.proj
      rw [hq1, hb1]; rfl
    · change (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (Φ.symm q).proj (Φ.symm b)).2 =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q.proj b).2
      rw [hq1]
      exact congrArg Prod.snd
        (TangentBundle.trivializationAt_restrictScalarsHomeomorph_symm
          (𝕜 := ℝ) (𝕜' := ℂ) M q.proj b hb)
  have hpt : extChartAt 𝓘(ℂ, E).tangent (Φ.symm p) (Φ.symm r) =
      extChartAt 𝓘(ℝ, E).tangent p r := hp_eq r hrp
  have hev : (extChartAt 𝓘(ℂ, E).tangent (Φ.symm q) ∘
      (extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).symm : E × E → E × E) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ, E).tangent p r)]
      extChartAt 𝓘(ℝ, E).tangent q ∘ (extChartAt 𝓘(ℝ, E).tangent p).symm := by
    have ha1 : ∀ᶠ a in 𝓝 (extChartAt 𝓘(ℝ, E).tangent p r),
        a ∈ (extChartAt 𝓘(ℝ, E).tangent p).target :=
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E).tangent) p).mem_nhds
        ((extChartAt 𝓘(ℝ, E).tangent p).map_source hR.1)
    have ha2 : ∀ᶠ a in 𝓝 (extChartAt 𝓘(ℝ, E).tangent p r),
        (extChartAt 𝓘(ℝ, E).tangent p).symm a ∈ (extChartAt 𝓘(ℝ, E).tangent q).source := by
      have hinv_mem : (extChartAt 𝓘(ℝ, E).tangent p).symm (extChartAt 𝓘(ℝ, E).tangent p r) ∈
          (extChartAt 𝓘(ℝ, E).tangent q).source := by
        rw [(extChartAt 𝓘(ℝ, E).tangent p).left_inv hR.1]; exact hR.2
      exact (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, E).tangent) hR.1).tendsto.eventually
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E).tangent) q).mem_nhds hinv_mem)
    filter_upwards [ha1, ha2] with a ha1' ha2'
    let b := (extChartAt 𝓘(ℝ, E).tangent p).symm a
    have hb_src : b ∈ (extChartAt 𝓘(ℝ, E).tangent p).source :=
      (extChartAt 𝓘(ℝ, E).tangent p).map_target ha1'
    have hbp : b.proj ∈ (chartAt E p.proj).source :=
      (TangentBundle.mem_chart_source_iff b p).1 (by simpa only [extChartAt_source] using hb_src)
    have hbq : b.proj ∈ (chartAt E q.proj).source :=
      (TangentBundle.mem_chart_source_iff b q).1 (by simpa only [extChartAt_source] using ha2')
    have hΦb_src : Φ.symm b ∈ (extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).source := by
      rw [extChartAt_source (I := 𝓘(ℂ, E).tangent), TangentBundle.mem_chart_source_iff,
        hΦ_proj, hΦ_proj]
      exact hbp
    have ha_eq : extChartAt 𝓘(ℂ, E).tangent (Φ.symm p) (Φ.symm b) = a :=
      (hp_eq b hbp).trans ((extChartAt 𝓘(ℝ, E).tangent p).right_inv ha1')
    simp only [Function.comp_apply]
    conv_lhs =>
      rw [← ha_eq, (extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).left_inv hΦb_src, hq_eq b hbq]
  rw [hpt] at h1
  have h0 : (extChartAt 𝓘(ℝ, E).tangent q ∘ (extChartAt 𝓘(ℝ, E).tangent p).symm)
      (extChartAt 𝓘(ℝ, E).tangent p r) =
      (extChartAt 𝓘(ℂ, E).tangent (Φ.symm q) ∘ (extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).symm)
        (extChartAt 𝓘(ℝ, E).tangent p r) := by
    have hΦr_src : Φ.symm r ∈ (extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).source := by
      rw [extChartAt_source (I := 𝓘(ℂ, E).tangent), TangentBundle.mem_chart_source_iff,
        hΦ_proj, hΦ_proj]
      exact hrp
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, E).tangent p).left_inv hR.1]
    nth_rw 1 [← hpt]
    rw [(extChartAt 𝓘(ℂ, E).tangent (Φ.symm p)).left_inv hΦr_src, hq_eq r hrq]
  rw [← nhdsWithin_univ] at hev
  have heq : tangentCoordChange 𝓘(ℝ, E).tangent p q r =
      (tangentCoordChange 𝓘(ℂ, E).tangent (Φ.symm p) (Φ.symm q) (Φ.symm r)).restrictScalars ℝ :=
    (uniqueDiffWithinAt_univ (𝕜 := ℝ)).eq h2 (h1.congr_of_eventuallyEq hev.symm h0)
  rw [heq, ContinuousLinearMap.coe_restrictScalars']
  exact (tangentCoordChange 𝓘(ℂ, E).tangent (Φ.symm p) (Φ.symm q) (Φ.symm r)).map_smul
    Complex.I w

private lemma nijenhuis_eq_zero_of_smul_I
    {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace N] [ChartedSpace (ModelProd E E) N]
    [IsManifold 𝓘(ℝ, E).tangent ∞ N] [FiniteDimensional ℂ E]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E).tangent N)
    (hJ_apply : ∀ p (v : E × E), (J p v : E × E) = Complex.I • v)
    (hcc : ∀ p q r : N,
      r ∈ (chartAt (ModelProd E E) p).source ∩ (chartAt (ModelProd E E) q).source →
      ∀ w : E × E, tangentCoordChange 𝓘(ℝ, E).tangent p q r (Complex.I • w) =
        Complex.I • tangentCoordChange 𝓘(ℝ, E).tangent p q r w) :
    J.nijenhuis = 0 := by
  rw [SmoothAlmostComplexStructure.nijenhuis_eq_zero_iff]
  intro X Y p hX hY
  let I' := 𝓘(ℝ, E).tangent
  let pb : (∀ q : N, TangentSpace I' q) → (E × E) → (E × E) :=
    fun V ↦ VectorField.mpullbackWithin 𝓘(ℝ, E × E) I' (extChartAt I' p).symm V (range I')
  let z₀ := extChartAt I' p p
  let L : (E × E) →L[ℝ] (E × E) := Complex.I • ContinuousLinearMap.id ℝ (E × E)
  have hbr (V W : ∀ q : N, TangentSpace I' q) :
      VectorField.mlieBracket I' V W p = lieBracketWithin ℝ (pb V) (pb W) (range I') z₀ := by
    have h := lieBracketWithin_mpullbackWithin_extChartAt_symm (𝕜 := ℝ) V W univ p
    rw [preimage_univ, univ_inter, mlieBracketWithin_univ] at h
    exact h.symm
  have hd {V : ∀ q : N, TangentSpace I' q}
      (hV : MDifferentiableAt I' I'.tangent (fun q ↦ (V q : TangentBundle I' N)) p) :
      DifferentiableWithinAt ℝ (pb V) (range I') z₀ := by
    simpa only [preimage_univ, univ_inter] using
      (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  have hJ (V : ∀ q : N, TangentSpace I' q) :
      pb (fun q ↦ J q (V q)) =ᶠ[𝓝 z₀] fun z ↦ L (pb V z) := by
    filter_upwards [extChartAt_target_mem_nhds (I := I') p] with z hz
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (extChartAt I' p).source, extChartAt I' p q = z :=
      ⟨_, (extChartAt I' p).map_target hz, (extChartAt I' p).right_inv hz⟩
    dsimp only [pb]
    rw [VectorField.mpullbackWithin_extChartAt_symm_apply _ hq,
      VectorField.mpullbackWithin_extChartAt_symm_apply _ hq,
      TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
      TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
    have h : q ∈ (chartAt (ModelProd E E) q).source ∩ (chartAt (ModelProd E E) p).source := by
      simpa using hq
    rw [smul_apply, ContinuousLinearMap.id_apply]
    exact (congrArg (tangentCoordChange I' q p q) (hJ_apply q (V q))).trans (hcc q p q h _)
  have hL {V : ∀ q : N, TangentSpace I' q}
      (hV : MDifferentiableAt I' I'.tangent (fun q ↦ (V q : TangentBundle I' N)) p) :
      fderivWithin ℝ (fun z ↦ L (pb V z)) (range I') z₀ =
        L.comp (fderivWithin ℝ (pb V) (range I') z₀) :=
    (L.hasFDerivAt.comp_hasFDerivWithinAt z₀ (hd hV).hasFDerivWithinAt).fderivWithin
      (I'.uniqueDiffOn _ (mem_range_self _))
  have hEndo (q : N) : J.toEndomorphism q =
      (Complex.I • ContinuousLinearMap.id ℝ (E × E) : TangentSpace I' q →L[ℝ] TangentSpace I' q) :=
    ContinuousLinearMap.ext fun v ↦ hJ_apply q v
  rw [hbr, hbr, hbr, hbr, (hJ X).lieBracketWithin_vectorField_eq_nhds (hJ Y),
    (hJ X).lieBracketWithin_vectorField_eq_nhds EventuallyEq.rfl,
    EventuallyEq.rfl.lieBracketWithin_vectorField_eq_nhds (hJ Y)]
  simp only [lieBracketWithin_eq, hL hX, hL hY, hEndo]
  have key (DA DB : (E × E) →L[ℝ] (E × E)) (a b : E × E) :
      L (DB (L a)) - L (DA (L b)) =
        DB a - DA b + L (DB (L a) - L (DA b)) + L (L (DB a) - DA (L b)) := by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_sub,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  exact key _ _ _ _

/-- The canonical smooth almost complex structure $J_{TM}$ on the real tangent bundle $TM$ of a
complex manifold $M$. In every preferred bundle chart, it acts as multiplication by $i$ on both the
horizontal and vertical model coordinates. -/
def tangentBundleAlmostComplexStructure (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    SmoothAlmostComplexStructure 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℝ, E) M) :=
  SmoothAlmostComplexStructure.ofTangentCoordChangeISMul 𝓘(ℝ, E).tangent
    (TangentBundle 𝓘(ℝ, E) M) (fun hr w ↦ tangentCoordChange_tangent_smul_I _ _ _ hr w)

/-- Definitional formula for `Manifold.tangentBundleAlmostComplexStructure`. -/
theorem tangentBundleAlmostComplexStructure_def
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    tangentBundleAlmostComplexStructure E M =
      SmoothAlmostComplexStructure.ofTangentCoordChangeISMul 𝓘(ℝ, E).tangent
        (TangentBundle 𝓘(ℝ, E) M) (fun hr w ↦ tangentCoordChange_tangent_smul_I _ _ _ hr w) :=
  rfl

/-- Pointwise evaluation of `Manifold.tangentBundleAlmostComplexStructure`: it acts as
multiplication by $i$ on each tangent fiber `E × E`. -/
@[simp, grind =]
theorem tangentBundleAlmostComplexStructure_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p : TangentBundle 𝓘(ℝ, E) M) (v : E × E) :
    (tangentBundleAlmostComplexStructure E M p v : E × E) = Complex.I • v :=
  SmoothAlmostComplexStructure.ofTangentCoordChangeISMul_apply
    (E' := E × E) (H' := ModelProd E E) (I' := 𝓘(ℝ, E).tangent) (N := TangentBundle 𝓘(ℝ, E) M)
    (fun hr w ↦ tangentCoordChange_tangent_smul_I _ _ _ hr w) p v

/-- Endomorphism representation of `Manifold.tangentBundleAlmostComplexStructure`. -/
theorem toEndomorphism_tangentBundleAlmostComplexStructure
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p : TangentBundle 𝓘(ℝ, E) M) :
    (tangentBundleAlmostComplexStructure E M).toEndomorphism p =
      (Complex.I • ContinuousLinearMap.id ℝ (E × E) :
        TangentSpace 𝓘(ℝ, E).tangent p →L[ℝ] TangentSpace 𝓘(ℝ, E).tangent p) :=
  ContinuousLinearMap.ext fun v ↦ tangentBundleAlmostComplexStructure_apply p v

/-- The canonical almost complex structure on $TM$ is integrable: its Nijenhuis tensor
vanishes identically. -/
@[simp]
theorem nijenhuis_tangentBundleAlmostComplexStructure
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] :
    (tangentBundleAlmostComplexStructure E M).nijenhuis = 0 :=
  nijenhuis_eq_zero_of_smul_I (tangentBundleAlmostComplexStructure E M)
    tangentBundleAlmostComplexStructure_apply tangentCoordChange_tangent_smul_I

/-- The bundle projection `Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) M → M` is
pseudoholomorphic with respect to `tangentBundleAlmostComplexStructure E M` and
`SmoothAlmostComplexStructure.ofComplexManifold E M`. -/
theorem isPseudoholomorphic_proj_tangentBundleAlmostComplexStructure
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsPseudoholomorphic (tangentBundleAlmostComplexStructure E M)
      (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) M → M) := by
  have : IsManifold 𝓘(ℝ, E).tangent ∞ (TangentBundle 𝓘(ℝ, E) M) := inferInstance
  rw [isPseudoholomorphic_iff]
  intro p
  rw [isPseudoholomorphicAt_iff_isComplexLinearMap]
  have hproj : MDifferentiableAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p :=
    (contMDiffAt_proj (TangentSpace 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p, hproj.hasMFDerivAt,
    (isComplexLinearMap_iff_apply _ _ _).mpr fun v ↦ ?_⟩
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  let v' : E × E := v
  let w : E × E := Complex.I • v'
  let u : E := mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p v
  change (mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p
      (tangentBundleAlmostComplexStructure E M p v') : E) =
    (SmoothAlmostComplexStructure.ofComplexManifold E M p.proj u : E)
  rw [tangentBundleAlmostComplexStructure_apply p v',
    SmoothAlmostComplexStructure.ofComplexManifold_apply p.proj u]
  change (mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p w : E) = Complex.I • u
  have hu : u = (mfderiv 𝓘(ℝ, E).tangent 𝓘(ℝ, E) Bundle.TotalSpace.proj p v' : E) := rfl
  rw [mfderiv_proj_apply p w, hu, mfderiv_proj_apply p v']
  rfl

/-- Complex linearity of the real tangent coordinate changes on $T(T^{1,0}M)$ for a complex
manifold $M$. -/
theorem tangentCoordChange_holomorphicTangent_smul_I
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p q r : TangentBundle 𝓘(ℂ, E) M)
    (hr : r ∈ (chartAt (ModelProd E E) p).source ∩ (chartAt (ModelProd E E) q).source)
    (w : E × E) :
    let _ := isManifold_real_tangentBundle E M
    tangentCoordChange 𝓘(ℝ, E).tangent p q r (Complex.I • w) =
      Complex.I • tangentCoordChange 𝓘(ℝ, E).tangent p q r w := by
  intro instR
  have h : r ∈ (extChartAt 𝓘(ℂ, E).tangent p).source ∩
      (extChartAt 𝓘(ℂ, E).tangent q).source := by
    simpa only [extChartAt_source] using hr
  have h1 := (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, E).tangent) h).restrictScalars ℝ
  have h2 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E).tangent) h
  have hfun : (extChartAt 𝓘(ℂ, E).tangent q ∘ (extChartAt 𝓘(ℂ, E).tangent p).symm :
      E × E → E × E) =
      extChartAt 𝓘(ℝ, E).tangent q ∘ (extChartAt 𝓘(ℝ, E).tangent p).symm := rfl
  have hpt : extChartAt 𝓘(ℂ, E).tangent p r = extChartAt 𝓘(ℝ, E).tangent p r := rfl
  rw [hfun, hpt] at h1
  simp only [ModelWithCorners.range_eq_univ] at h1 h2
  have heq : tangentCoordChange 𝓘(ℝ, E).tangent p q r =
      (tangentCoordChange 𝓘(ℂ, E).tangent p q r).restrictScalars ℝ :=
    (uniqueDiffWithinAt_univ (𝕜 := ℝ)).eq h2 h1
  rw [heq, ContinuousLinearMap.coe_restrictScalars']
  exact (tangentCoordChange 𝓘(ℂ, E).tangent p q r).map_smul Complex.I w

/-- The canonical smooth almost complex structure on the holomorphic tangent bundle
`TangentBundle 𝓘(ℂ, E) M` (regarded as a real manifold via
`Manifold.isManifold_real_tangentBundle`). -/
def holomorphicTangentBundleAlmostComplexStructure (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    @SmoothAlmostComplexStructure (E × E) (ModelProd E E) _ _ _ 𝓘(ℝ, E).tangent
      (TangentBundle 𝓘(ℂ, E) M) _ _ (isManifold_real_tangentBundle E M) :=
  @SmoothAlmostComplexStructure.ofTangentCoordChangeISMul
    (E × E) (ModelProd E E) _ _ _ 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℂ, E) M) _ _
    (isManifold_real_tangentBundle E M)
    (fun hr w ↦ tangentCoordChange_holomorphicTangent_smul_I _ _ _ hr w)

/-- Definitional formula for `Manifold.holomorphicTangentBundleAlmostComplexStructure`. -/
theorem holomorphicTangentBundleAlmostComplexStructure_def
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    holomorphicTangentBundleAlmostComplexStructure E M =
      @SmoothAlmostComplexStructure.ofTangentCoordChangeISMul
        (E × E) (ModelProd E E) _ _ _ 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℂ, E) M) _ _
        (isManifold_real_tangentBundle E M)
        (fun hr w ↦ tangentCoordChange_holomorphicTangent_smul_I _ _ _ hr w) :=
  rfl

/-- Pointwise evaluation of `Manifold.holomorphicTangentBundleAlmostComplexStructure`: it acts as
multiplication by $i$ on each tangent fiber. -/
@[simp, grind =]
theorem holomorphicTangentBundleAlmostComplexStructure_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (p : TangentBundle 𝓘(ℂ, E) M) (v : E × E) :
    (holomorphicTangentBundleAlmostComplexStructure E M p v : E × E) = Complex.I • v :=
  @SmoothAlmostComplexStructure.ofTangentCoordChangeISMul_apply
    (E × E) (ModelProd E E) _ _ _ 𝓘(ℝ, E).tangent (TangentBundle 𝓘(ℂ, E) M) _ _
    (isManifold_real_tangentBundle E M)
    (fun hr w ↦ tangentCoordChange_holomorphicTangent_smul_I _ _ _ hr w) p v

/-- The canonical almost complex structure on $T^{1,0}M$ is integrable: its Nijenhuis tensor
vanishes identically. -/
@[simp]
theorem nijenhuis_holomorphicTangentBundleAlmostComplexStructure
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] :
    @SmoothAlmostComplexStructure.nijenhuis (E × E) (ModelProd E E) (TangentBundle 𝓘(ℂ, E) M)
      _ _ _ 𝓘(ℝ, E).tangent _ _ (isManifold_real_tangentBundle E M)
      (holomorphicTangentBundleAlmostComplexStructure E M) _ = 0 :=
  @nijenhuis_eq_zero_of_smul_I E (TangentBundle 𝓘(ℂ, E) M) _ _ _ _
    (isManifold_real_tangentBundle E M) _
    (holomorphicTangentBundleAlmostComplexStructure E M)
    holomorphicTangentBundleAlmostComplexStructure_apply
    tangentCoordChange_holomorphicTangent_smul_I

end Manifold

end
