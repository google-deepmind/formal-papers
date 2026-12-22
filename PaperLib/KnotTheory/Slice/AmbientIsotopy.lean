module

public import PaperLib.KnotTheory.Concordance.ConnectedSum.Concordance
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Collar
public import TauCeti.KnotTheory.UnorientedSmoothCircle

import TauCeti.Geometry.Manifold.LocallyFlat.Concordance.Smooth
import TauCeti.KnotTheory.Slice.Reparametrization

/-!
# Circle Reparametrization, Collar Damping, Ambient Isotopy, and Slice Connected Sums

This module develops the geometric invariance and concordance-sum foundations of slice knot theory
on top of `TauCeti.KnotTheory.Slice` and `PaperLib.KnotTheory.Concordance.ConnectedSum.Concordance`:

1. **Circle lifting, equal-image reparametrization, and unoriented knots**: `Circle.exp` is a $C^k$
   local diffeomorphism (`1 ≤ k`), inducing `TauCeti.addCircleDiffeomorphCircle`, real lifts of
   smooth circle diffeomorphisms, unique equal-image reparametrization, and canonical descent of
   sliceness and slice genera to `TauCeti.UnorientedSmoothCircleEmbedding`.
2. **Collar damping and ambient isotopy**: `TauCeti.ballCollar` is a $C^k$ local diffeomorphism via
   `TauCeti.ballCollarDiffeomorph`, and radial collar damping extends any sphere diffeotopy to
   `TauCeti.Diffeotopy.closedBallDiffeomorph`, proving ambient-isotopy invariance and non-vacuity.
3. **Concordance forgetfulness and connected sums**: smooth concordance in $S^n$ implies
   topological concordance with model $\mathbb{R}^{n - 1}$ and preserves topological sliceness,
   and for $2 \le n$ every knot is ambient isotopic to a representative `K'` in connected-sum
   position with `K' # (-K'^m)` smoothly slice.

## Main declarations

* **Circle lifting & unoriented slice invariants**: `TauCeti.isImmersion_circleExp`,
  `TauCeti.isLocalDiffeomorph_circleExp`, `TauCeti.addCircleDiffeomorphCircle`,
  `Diffeomorph.exists_circle_lift`,
  `TauCeti.SmoothCircleEmbedding.existsUnique_diffeomorph_of_range_eq`,
  `TauCeti.SmoothCircleEmbedding.range_eq_iff_exists_compDiffeomorph`,
  `TauCeti.isSmoothlySlice_compDiffeomorph_iff`, `TauCeti.isTopologicallySlice_compDiffeomorph_iff`,
  `TauCeti.sliceGenus_compDiffeomorph`, `TauCeti.topologicalSliceGenus_compDiffeomorph`,
  `TauCeti.isSmoothlySlice_congr_range`, `TauCeti.isTopologicallySlice_congr_range`,
  `TauCeti.UnorientedSmoothCircleEmbedding.iInf_forgetOrientation_eq`,
  `TauCeti.UnorientedSmoothCircleEmbedding.iInf_forgetOrientation_congr_range`,
  `TauCeti.UnorientedSmoothCircleEmbedding.IsSmoothlySlice`,
  `TauCeti.UnorientedSmoothCircleEmbedding.isSmoothlySlice_iff_exists`,
  `TauCeti.UnorientedSmoothCircleEmbedding.IsTopologicallySlice`,
  `TauCeti.UnorientedSmoothCircleEmbedding.isTopologicallySlice_iff_exists`,
  `TauCeti.UnorientedSmoothCircleEmbedding.sliceGenus`,
  `TauCeti.UnorientedSmoothCircleEmbedding.topologicalSliceGenus`.
* **Collar damping & ambient isotopy**: `TauCeti.ballCollarDiffeomorph`,
  `TauCeti.isLocalDiffeomorph_ballCollar`, `TauCeti.Diffeotopy.closedBallDiffeomorph`,
  `TauCeti.SliceSurfaceData.mapDiffeotopy`, `TauCeti.SmoothSliceSurface.mapDiffeotopy`,
  `TauCeti.TopologicalSliceSurface.mapDiffeotopy`,
  `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.isSmoothlySlice_iff`,
  `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.isTopologicallySlice_iff`,
  `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.sliceGenus_eq`,
  `TauCeti.SmoothEmbedding.SmoothAmbientIsotopic.topologicalSliceGenus_eq`,
  `TauCeti.not_isSmoothSliceDisc_const_zero`, `TauCeti.not_isTopologicalSliceDisc_const_zero`.
* **Concordance forgetfulness & connected sums**:
  `TauCeti.SmoothEmbedding.Concordant.topologicallyConcordant`,
  `TauCeti.SmoothEmbedding.Concordant.isTopologicallySlice_iff`,
  `SmoothCircleEmbedding.exists_smoothAmbientIsotopic_isSmoothlySlice_connectedSum_reverseMirror`.

## References

* Sang-hyun Kim, Nicolás Matte Bon, Mikael de la Salle, Michele Triestino, *Subexponential
  growth and $C^1$ actions on one-manifolds*, arXiv:2410.02614 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section
open Manifold Metric Module Set Topology
open scoped ContDiff EuclideanSpace Manifold

/-! ### 1. Circle diffeomorphism lifting, equal-image reparametrization, and unoriented knots -/

namespace TauCeti

/-- Positivity of `2 * Real.pi` for smooth manifold structures on `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoMulPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- For `1 ≤ k`, the exponential map `Circle.exp : ℝ → Circle` is a `C^k` immersion. -/
theorem isImmersion_circleExp {k : ℕ∞ω} (hk : 1 ≤ k) : IsImmersion 𝓘(ℝ) (𝓡 1) k Circle.exp :=
  (contMDiff_circleExp (m := k)).isImmersion_of_injective_mfderiv hk injective_mfderiv_circleExp

/-- For `1 ≤ k`, the exponential map `Circle.exp : ℝ → Circle` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_circleExp {k : ℕ∞ω} (hk : 1 ≤ k) :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) k Circle.exp :=
  (isImmersion_circleExp hk).isLocalDiffeomorph (by simp) hk

/-- The `C^k` diffeomorphism `AddCircle (2 * Real.pi) ≃ₘ^k⟮𝓘(ℝ), 𝓡 1⟯ Circle` extending
`AddCircle.homeomorphCircle'`. -/
def addCircleDiffeomorphCircle (k : ℕ∞ω) :
    AddCircle (2 * Real.pi) ≃ₘ^k⟮𝓘(ℝ), 𝓡 1⟯ Circle where
  toEquiv := AddCircle.homeomorphCircle'.toEquiv
  contMDiff_toFun := ContMDiff.of_le
    (((AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ω).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl).1
      ((contMDiff_circleExp (m := ω)).congr fun x ↦ (AddCircle.homeomorphCircle'_apply_mk x).symm))
    le_top
  contMDiff_invFun := ContMDiff.of_le
    (((isLocalDiffeomorph_circleExp (k := ω) (by simp)).contMDiff_comp_iff
      Circle.exp_surjective le_rfl).1 <|
      (AddCircle.contMDiff_coe (2 * Real.pi) ω).congr fun x ↦ by
        change AddCircle.homeomorphCircle'.symm (Circle.exp x) = (x : AddCircle (2 * Real.pi))
        rw [← AddCircle.homeomorphCircle'_apply_mk x]
        exact AddCircle.homeomorphCircle'.symm_apply_apply _)
    le_top

/-- The underlying equivalence of `addCircleDiffeomorphCircle` is `AddCircle.homeomorphCircle'`. -/
theorem addCircleDiffeomorphCircle_def (k : ℕ∞ω) :
    (addCircleDiffeomorphCircle k).toEquiv = AddCircle.homeomorphCircle'.toEquiv := rfl

/-- The underlying homeomorphism of `addCircleDiffeomorphCircle` is
`AddCircle.homeomorphCircle'`. -/
theorem toHomeomorph_addCircleDiffeomorphCircle (k : ℕ∞ω) :
    (addCircleDiffeomorphCircle k).toHomeomorph = AddCircle.homeomorphCircle' := rfl

/-- The underlying function of `addCircleDiffeomorphCircle k` is `AddCircle.homeomorphCircle'`. -/
@[simp, grind =] theorem coe_addCircleDiffeomorphCircle (k : ℕ∞ω) :
    ⇑(addCircleDiffeomorphCircle k) = AddCircle.homeomorphCircle' := rfl

/-- The underlying function of `(addCircleDiffeomorphCircle k).symm` is
`AddCircle.homeomorphCircle'.symm`. -/
@[simp, grind =] theorem coe_addCircleDiffeomorphCircle_symm (k : ℕ∞ω) :
    ⇑(addCircleDiffeomorphCircle k).symm = AddCircle.homeomorphCircle'.symm := rfl

/-- Evaluating `addCircleDiffeomorphCircle` on `(x : AddCircle (2 * Real.pi))` gives
`Circle.exp x`. -/
theorem addCircleDiffeomorphCircle_apply_mk (k : ℕ∞ω) (x : ℝ) :
    addCircleDiffeomorphCircle k (x : AddCircle (2 * Real.pi)) = Circle.exp x :=
  AddCircle.homeomorphCircle'_apply_mk x

/-- Evaluating `(addCircleDiffeomorphCircle k).symm` on `Circle.exp x` recovers
`(x : AddCircle (2 * Real.pi))`. -/
theorem addCircleDiffeomorphCircle_symm_apply_exp (k : ℕ∞ω) (x : ℝ) :
    (addCircleDiffeomorphCircle k).symm (Circle.exp x) = (x : AddCircle (2 * Real.pi)) := by
  rw [coe_addCircleDiffeomorphCircle_symm, ← AddCircle.homeomorphCircle'_apply_mk x]
  exact AddCircle.homeomorphCircle'.symm_apply_apply _

end TauCeti

namespace Diffeomorph
open TauCeti
open scoped TauCeti

/-- Every smooth self-diffeomorphism `σ` of `Circle` lifts across `Circle.exp` to a smooth map
`F : ℝ → ℝ` satisfying `Circle.exp (F t) = σ (Circle.exp t)` such that either `F` increases by
`2 * Real.pi` per period with `0 < deriv F t` everywhere, or `F` decreases by `2 * Real.pi` per
period with `deriv F t < 0` everywhere. -/
theorem exists_circle_lift (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t : ℝ, Circle.exp (F t) = σ (Circle.exp t)) ∧
      ((∀ t : ℝ, F (t + 2 * Real.pi) = F t + 2 * Real.pi ∧ 0 < deriv F t) ∨
        (∀ t : ℝ, F (t + 2 * Real.pi) = F t - 2 * Real.pi ∧ deriv F t < 0)) := by
  let e := addCircleDiffeomorphCircle ∞
  let φ : AddCircle (2 * Real.pi) ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (2 * Real.pi) :=
    (e.trans σ).trans e.symm
  obtain ⟨F, hF, hφ, hderiv⟩ := φ.exists_addCircle_lift (by simp)
  refine ⟨F, hF, fun t ↦ ?_,
    hderiv.imp (fun ⟨hp, hd⟩ t ↦ ⟨hp t, hd t⟩) fun ⟨hp, hd⟩ t ↦ ⟨hp t, hd t⟩⟩
  have hlhs : e (φ (t : AddCircle (2 * Real.pi))) = σ (Circle.exp t) := by
    simp [φ, e, AddCircle.homeomorphCircle'_apply_mk]
  exact (addCircleDiffeomorphCircle_apply_mk ∞ (F t)).symm.trans
    ((congrArg e (hφ t)).symm.trans hlhs)

end Diffeomorph

namespace TauCeti
namespace SmoothCircleEmbedding
section Reparametrization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If two smooth circle embeddings `K, K' : SmoothCircleEmbedding I M` have the same image, then
there exists a unique smooth diffeomorphism `σ` of `Circle` with `K' = K.compDiffeomorph σ`. -/
theorem existsUnique_diffeomorph_of_range_eq {K K' : SmoothCircleEmbedding I M}
    (h : Set.range K = Set.range K') :
    ∃! σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, K' = K.compDiffeomorph σ := by
  let e : Circle ≃ₜ Circle :=
    K'.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr h.symm).trans K.isEmbedding.toHomeomorph.symm)
  have hKe (z : Circle) : K (e z) = K' z := by
    simp only [e, Homeomorph.trans_apply]
    rw [← K.isEmbedding.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
    exact (K'.isEmbedding.toHomeomorph_apply_coe z).symm
  have hK'e (z : Circle) : K' (e.symm z) = K z := by rw [← hKe (e.symm z), e.apply_symm_apply]
  have he : ContMDiff (𝓡 1) (𝓡 1) ∞ e :=
    (ContMDiff.iff_comp_isImmersion K.isImmersion).2 ⟨e.continuous, K'.contMDiff.congr hKe⟩
  have he_symm : ContMDiff (𝓡 1) (𝓡 1) ∞ e.symm :=
    (ContMDiff.iff_comp_isImmersion K'.isImmersion).2 ⟨e.symm.continuous, K.contMDiff.congr hK'e⟩
  refine ⟨⟨e.toEquiv, he, he_symm⟩, SmoothEmbedding.ext fun z ↦ ?_,
    fun τ hτ ↦ _root_.Diffeomorph.ext fun z ↦ K.isEmbedding.injective ?_⟩
  · rw [SmoothEmbedding.compDiffeomorph_apply]; exact (hKe z).symm
  · have hz := DFunLike.congr_fun hτ z
    rw [SmoothEmbedding.compDiffeomorph_apply] at hz
    exact hz.symm.trans (hKe z).symm

/-- Two smooth circle embeddings have the same image if and only if they differ by precomposition
with a smooth self-diffeomorphism of `Circle`. -/
theorem range_eq_iff_exists_compDiffeomorph {K K' : SmoothCircleEmbedding I M} :
    Set.range K = Set.range K' ↔
      ∃ σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, K' = K.compDiffeomorph σ :=
  ⟨fun h ↦ (existsUnique_diffeomorph_of_range_eq h).exists,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ (K.range_compDiffeomorph σ).symm⟩

/-- The orientation-forgetting quotient projection `SmoothCircleEmbedding.forgetOrientation` is
surjective. -/
theorem forgetOrientation_surjective : Function.Surjective (forgetOrientation (I := I) (M := M)) :=
  fun u ↦ u.inductionOn fun K ↦ ⟨K, rfl⟩

end Reparametrization
end SmoothCircleEmbedding

section SliceReparametrization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- Smooth sliceness is invariant under precomposing a knot with any smooth self-diffeomorphism of
`Circle`. -/
@[simp, grind =] theorem isSmoothlySlice_compDiffeomorph_iff
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    IsSmoothlySlice (K.compDiffeomorph σ) ↔ IsSmoothlySlice K := by
  obtain ⟨F, hF, hσ, hpos | hneg⟩ := σ.exists_circle_lift
  · exact isSmoothlySlice_congr_lift (fun t ↦ (hpos t).1) hF (fun t ↦ (hpos t).2)
      (fun t ↦ (hσ t).symm) (K.compDiffeomorph_apply σ)
  · exact isSmoothlySlice_congr_lift_of_deriv_neg (fun t ↦ (hneg t).1) hF (fun t ↦ (hneg t).2)
      (fun t ↦ (hσ t).symm) (K.compDiffeomorph_apply σ)

/-- Topological sliceness is invariant under precomposing a knot with any smooth
self-diffeomorphism of `Circle`. -/
@[simp, grind =] theorem isTopologicallySlice_compDiffeomorph_iff
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    IsTopologicallySlice (K.compDiffeomorph σ) ↔ IsTopologicallySlice K := by
  obtain ⟨F, hF, hσ, hpos | hneg⟩ := σ.exists_circle_lift
  · exact isTopologicallySlice_congr_lift (fun t ↦ (hpos t).1) hF (fun t ↦ (hpos t).2)
      (fun t ↦ (hσ t).symm) (K.compDiffeomorph_apply σ)
  · exact isTopologicallySlice_congr_lift_of_deriv_neg (fun t ↦ (hneg t).1) hF (fun t ↦ (hneg t).2)
      (fun t ↦ (hσ t).symm) (K.compDiffeomorph_apply σ)

/-- The smooth slice genus is invariant under precomposing a knot with any smooth
self-diffeomorphism of `Circle`. -/
@[simp, grind =] theorem sliceGenus_compDiffeomorph
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    sliceGenus (K.compDiffeomorph σ) = sliceGenus K :=
  sliceGenus_congr_range (K.range_compDiffeomorph σ)

/-- The topological slice genus is invariant under precomposing a knot with any smooth
self-diffeomorphism of `Circle`. -/
@[simp, grind =] theorem topologicalSliceGenus_compDiffeomorph
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    topologicalSliceGenus (K.compDiffeomorph σ) = topologicalSliceGenus K :=
  topologicalSliceGenus_congr_range (K.range_compDiffeomorph σ)

/-- Smooth knots in `Sⁿ` with the same image are smoothly slice together. -/
theorem isSmoothlySlice_congr_range {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : Set.range K = Set.range K') : IsSmoothlySlice K ↔ IsSmoothlySlice K' := by
  obtain ⟨σ, rfl, -⟩ := SmoothCircleEmbedding.existsUnique_diffeomorph_of_range_eq h
  exact (isSmoothlySlice_compDiffeomorph_iff K σ).symm

/-- Smooth knots in `Sⁿ` with the same image are topologically slice together. -/
theorem isTopologicallySlice_congr_range {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : Set.range K = Set.range K') : IsTopologicallySlice K ↔ IsTopologicallySlice K' := by
  obtain ⟨σ, rfl, -⟩ := SmoothCircleEmbedding.existsUnique_diffeomorph_of_range_eq h
  exact (isTopologicallySlice_compDiffeomorph_iff K σ).symm

end SliceReparametrization

namespace UnorientedSmoothCircleEmbedding
section InvariantDescent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The infimum of a reversal-invariant function `f : SmoothCircleEmbedding I M → α` over all
oriented representatives of `K₀.forgetOrientation` equals `f K₀`. -/
theorem iInf_forgetOrientation_eq {α : Type*} [CompleteLattice α]
    (f : SmoothCircleEmbedding I M → α) (hf : ∀ K, f K.reverse = f K)
    (K₀ : SmoothCircleEmbedding I M) :
    (⨅ K : {K : SmoothCircleEmbedding I M // K.forgetOrientation = K₀.forgetOrientation},
      f K.val) = f K₀ := by
  refine le_antisymm
    (iInf_le _ (⟨K₀, rfl⟩ : {L // L.forgetOrientation = K₀.forgetOrientation}))
    (le_iInf fun ⟨L, hL⟩ ↦ ?_)
  rcases SmoothCircleEmbedding.forgetOrientation_eq_iff.1 hL with rfl | rfl
  · exact le_rfl
  · exact (hf K₀).ge

/-- If `f : SmoothCircleEmbedding I M → α` depends only on the image `Set.range K`, then its
infimum over all oriented representatives of an unoriented smooth circle embedding `u` depends
only on `u.range`. -/
theorem iInf_forgetOrientation_congr_range {α : Type*} [CompleteLattice α]
    (f : SmoothCircleEmbedding I M → α)
    (hrange : ∀ {K₁ K₂ : SmoothCircleEmbedding I M}, Set.range K₁ = Set.range K₂ → f K₁ = f K₂)
    {u₁ u₂ : UnorientedSmoothCircleEmbedding I M} (h : u₁.range = u₂.range) :
    (⨅ K : {K // K.forgetOrientation = u₁}, f K.val) =
      (⨅ K : {K // K.forgetOrientation = u₂}, f K.val) := by
  revert h
  refine u₁.inductionOn fun K₁ ↦ u₂.inductionOn fun K₂ h ↦ ?_
  rw [range_forgetOrientation, range_forgetOrientation] at h
  rw [iInf_forgetOrientation_eq f (fun K ↦ hrange K.range_reverse) K₁,
    iInf_forgetOrientation_eq f (fun K ↦ hrange K.range_reverse) K₂]
  exact hrange h

end InvariantDescent

section SliceInvariants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- An unoriented smooth knot in `Sⁿ` is **smoothly slice** if every oriented representative
bounds a smooth slice disc in `Dⁿ⁺¹`. -/
def IsSmoothlySlice (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  ∀ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
    K.forgetOrientation = u → TauCeti.IsSmoothlySlice K

/-- Unfolding characterization of `UnorientedSmoothCircleEmbedding.IsSmoothlySlice`. -/
theorem isSmoothlySlice_def (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.IsSmoothlySlice ↔
      ∀ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
        K.forgetOrientation = u → TauCeti.IsSmoothlySlice K :=
  Iff.rfl

/-- The unoriented knot `K.forgetOrientation` is smoothly slice if and only if `K` is smoothly
slice. -/
@[simp, grind =] theorem isSmoothlySlice_forgetOrientation
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    K.forgetOrientation.IsSmoothlySlice ↔ TauCeti.IsSmoothlySlice K := by
  rw [isSmoothlySlice_def]
  refine ⟨fun h ↦ h K rfl, fun hK L hL ↦ ?_⟩
  rcases SmoothCircleEmbedding.forgetOrientation_eq_iff.1 hL with rfl | rfl
  · exact hK
  · exact isSmoothlySlice_reverse_iff.2 hK

/-- An unoriented smooth knot in `Sⁿ` is smoothly slice if and only if some oriented
representative is smoothly slice. -/
theorem isSmoothlySlice_iff_exists
    {u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} :
    u.IsSmoothlySlice ↔
      ∃ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
        K.forgetOrientation = u ∧ TauCeti.IsSmoothlySlice K :=
  u.inductionOn fun K ↦
    ⟨fun h ↦ ⟨K, rfl, (isSmoothlySlice_forgetOrientation K).1 h⟩,
      fun ⟨L, hL, hLs⟩ ↦ hL ▸ (isSmoothlySlice_forgetOrientation L).2 hLs⟩

/-- Unoriented smooth knots in `Sⁿ` with the same image are smoothly slice together. -/
theorem isSmoothlySlice_congr_range
    {u u' : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.range = u'.range) :
    u.IsSmoothlySlice ↔ u'.IsSmoothlySlice := by
  revert h; refine u.inductionOn fun K ↦ u'.inductionOn fun K' h ↦ ?_
  rw [range_forgetOrientation, range_forgetOrientation] at h
  rw [isSmoothlySlice_forgetOrientation, isSmoothlySlice_forgetOrientation]
  exact TauCeti.isSmoothlySlice_congr_range h

/-- An unoriented smooth knot in `Sⁿ` is **topologically slice** if every oriented representative
bounds a locally flat slice disc in `Dⁿ⁺¹`. -/
def IsTopologicallySlice (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  ∀ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
    K.forgetOrientation = u → TauCeti.IsTopologicallySlice K

/-- Unfolding characterization of `UnorientedSmoothCircleEmbedding.IsTopologicallySlice`. -/
theorem isTopologicallySlice_def (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.IsTopologicallySlice ↔
      ∀ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
        K.forgetOrientation = u → TauCeti.IsTopologicallySlice K :=
  Iff.rfl

/-- The unoriented knot `K.forgetOrientation` is topologically slice if and only if `K` is
topologically slice. -/
@[simp, grind =] theorem isTopologicallySlice_forgetOrientation
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    K.forgetOrientation.IsTopologicallySlice ↔ TauCeti.IsTopologicallySlice K := by
  rw [isTopologicallySlice_def]
  refine ⟨fun h ↦ h K rfl, fun hK L hL ↦ ?_⟩
  rcases SmoothCircleEmbedding.forgetOrientation_eq_iff.1 hL with rfl | rfl
  · exact hK
  · exact isTopologicallySlice_reverse_iff.2 hK

/-- An unoriented smooth knot in `Sⁿ` is topologically slice if and only if some oriented
representative is topologically slice. -/
theorem isTopologicallySlice_iff_exists
    {u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} :
    u.IsTopologicallySlice ↔
      ∃ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1),
        K.forgetOrientation = u ∧ TauCeti.IsTopologicallySlice K :=
  u.inductionOn fun K ↦
    ⟨fun h ↦ ⟨K, rfl, (isTopologicallySlice_forgetOrientation K).1 h⟩,
      fun ⟨L, hL, hLs⟩ ↦ hL ▸ (isTopologicallySlice_forgetOrientation L).2 hLs⟩

/-- Unoriented smooth knots in `Sⁿ` with the same image are topologically slice together. -/
theorem isTopologicallySlice_congr_range
    {u u' : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.range = u'.range) :
    u.IsTopologicallySlice ↔ u'.IsTopologicallySlice := by
  revert h; refine u.inductionOn fun K ↦ u'.inductionOn fun K' h ↦ ?_
  rw [range_forgetOrientation, range_forgetOrientation] at h
  rw [isTopologicallySlice_forgetOrientation, isTopologicallySlice_forgetOrientation]
  exact TauCeti.isTopologicallySlice_congr_range h

/-- The **smooth slice genus** of an unoriented smooth knot in `Sⁿ`. -/
def sliceGenus (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : ℕ∞ :=
  ⨅ K : {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) // K.forgetOrientation = u},
    TauCeti.sliceGenus K.val

/-- Unfolding formula for `UnorientedSmoothCircleEmbedding.sliceGenus`. -/
theorem sliceGenus_def (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.sliceGenus =
      ⨅ K : {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) // K.forgetOrientation = u},
        TauCeti.sliceGenus K.val :=
  rfl

/-- The smooth slice genus of `K.forgetOrientation` equals the smooth slice genus of `K`. -/
@[simp, grind =] theorem sliceGenus_forgetOrientation
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    K.forgetOrientation.sliceGenus = TauCeti.sliceGenus K :=
  iInf_forgetOrientation_eq TauCeti.sliceGenus (fun _ ↦ sliceGenus_reverse) K

/-- Unoriented smooth knots in `Sⁿ` with the same image have equal smooth slice genus. -/
theorem sliceGenus_congr_range
    {u u' : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.range = u'.range) :
    u.sliceGenus = u'.sliceGenus :=
  iInf_forgetOrientation_congr_range TauCeti.sliceGenus TauCeti.sliceGenus_congr_range h

/-- The **topological slice genus** of an unoriented smooth knot in `Sⁿ`. -/
def topologicalSliceGenus (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : ℕ∞ :=
  ⨅ K : {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) // K.forgetOrientation = u},
    TauCeti.topologicalSliceGenus K.val

/-- Unfolding formula for `UnorientedSmoothCircleEmbedding.topologicalSliceGenus`. -/
theorem topologicalSliceGenus_def
    (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.topologicalSliceGenus =
      ⨅ K : {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) // K.forgetOrientation = u},
        TauCeti.topologicalSliceGenus K.val :=
  rfl

/-- The topological slice genus of `K.forgetOrientation` equals the topological slice genus of
`K`. -/
@[simp, grind =] theorem topologicalSliceGenus_forgetOrientation
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    K.forgetOrientation.topologicalSliceGenus = TauCeti.topologicalSliceGenus K :=
  iInf_forgetOrientation_eq TauCeti.topologicalSliceGenus
    (fun _ ↦ topologicalSliceGenus_reverse) K

/-- Unoriented smooth knots in `Sⁿ` with the same image have equal topological slice genus. -/
theorem topologicalSliceGenus_congr_range
    {u u' : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.range = u'.range) :
    u.topologicalSliceGenus = u'.topologicalSliceGenus :=
  iInf_forgetOrientation_congr_range TauCeti.topologicalSliceGenus
    TauCeti.topologicalSliceGenus_congr_range h

/-- Every smoothly slice unoriented smooth knot is topologically slice. -/
theorem IsSmoothlySlice.isTopologicallySlice
    {u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.IsSmoothlySlice) :
    u.IsTopologicallySlice := by
  revert h; refine u.inductionOn fun K ↦ ?_
  rw [isSmoothlySlice_forgetOrientation, isTopologicallySlice_forgetOrientation]
  exact TauCeti.IsSmoothlySlice.isTopologicallySlice

/-- Every smoothly slice unoriented smooth knot has smooth slice genus `0`. -/
theorem IsSmoothlySlice.sliceGenus_eq_zero
    {u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.IsSmoothlySlice) :
    u.sliceGenus = 0 := by
  revert h; refine u.inductionOn fun K ↦ ?_
  rw [isSmoothlySlice_forgetOrientation, sliceGenus_forgetOrientation]
  exact TauCeti.IsSmoothlySlice.sliceGenus_eq_zero

/-- Every topologically slice unoriented smooth knot has topological slice genus `0`. -/
theorem IsTopologicallySlice.topologicalSliceGenus_eq_zero
    {u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.IsTopologicallySlice) :
    u.topologicalSliceGenus = 0 := by
  revert h; refine u.inductionOn fun K ↦ ?_
  rw [isTopologicallySlice_forgetOrientation, topologicalSliceGenus_forgetOrientation]
  exact TauCeti.IsTopologicallySlice.topologicalSliceGenus_eq_zero

/-- For every unoriented smooth knot, the topological slice genus is at most the smooth slice
genus. -/
theorem topologicalSliceGenus_le_sliceGenus
    (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.topologicalSliceGenus ≤ u.sliceGenus :=
  u.inductionOn fun K ↦ by
    rw [topologicalSliceGenus_forgetOrientation, sliceGenus_forgetOrientation]
    exact TauCeti.topologicalSliceGenus_le_sliceGenus

/-- Every unoriented equatorial great circle in `Sⁿ` is smoothly slice. -/
theorem isSmoothlySlice_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    (SmoothCircleEmbedding.greatCircle (n := n) ι).forgetOrientation.IsSmoothlySlice :=
  (isSmoothlySlice_forgetOrientation _).2 (TauCeti.isSmoothlySlice_greatCircle ι)

/-- Every unoriented equatorial great circle in `Sⁿ` is topologically slice. -/
theorem isTopologicallySlice_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    (SmoothCircleEmbedding.greatCircle (n := n) ι).forgetOrientation.IsTopologicallySlice :=
  (isSmoothlySlice_greatCircle ι).isTopologicallySlice

/-- Every unoriented equatorial great circle in `Sⁿ` has smooth slice genus `0`. -/
@[grind =] theorem sliceGenus_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    (SmoothCircleEmbedding.greatCircle (n := n) ι).forgetOrientation.sliceGenus = 0 :=
  (isSmoothlySlice_greatCircle ι).sliceGenus_eq_zero

/-- Every unoriented equatorial great circle in `Sⁿ` has topological slice genus `0`. -/
@[grind =] theorem topologicalSliceGenus_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    (SmoothCircleEmbedding.greatCircle (n := n) ι).forgetOrientation.topologicalSliceGenus = 0 :=
  (isTopologicallySlice_greatCircle ι).topologicalSliceGenus_eq_zero

end SliceInvariants
end UnorientedSmoothCircleEmbedding

/-! ### 2. Radial collar local diffeomorphism, damped ball extension, and ambient isotopy -/

section CollarAndDamping
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The radial collar `ballCollar` as a `C^k` diffeomorphism from
`sphere (0 : E) 1 × EuclideanHalfSpace 1` onto the open submanifold `puncturedClosedBall E`. -/
def ballCollarDiffeomorph (k : ℕ∞ω) :
    (sphere (0 : E) 1 × EuclideanHalfSpace 1) ≃ₘ^k⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯
      puncturedClosedBall E where
  toFun q := ⟨ballCollar q, by
    rw [mem_puncturedClosedBall, coe_ballCollar]
    exact smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere q.1)⟩
  invFun y := ballCollarInv y.val (mem_puncturedClosedBall.1 y.property)
  left_inv q := ballCollarInv_ballCollar q <| by
    rw [coe_ballCollar]
    exact smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere q.1)
  right_inv y := Subtype.ext (ballCollar_ballCollarInv y.val (mem_puncturedClosedBall.1 y.property))
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (puncturedClosedBall E) _).1 contMDiff_ballCollar
  contMDiff_invFun := contMDiff_ballCollarInv

/-- Explicit characterization of the forward map of `ballCollarDiffeomorph`. -/
@[simp, grind =] theorem coe_ballCollarDiffeomorph_apply (k : ℕ∞ω)
    (q : sphere (0 : E) 1 × EuclideanHalfSpace 1) :
    (ballCollarDiffeomorph (n := n) k q : closedBall (0 : E) 1) = ballCollar q := rfl

/-- Explicit characterization of the inverse map of `ballCollarDiffeomorph`. -/
@[simp, grind =] theorem ballCollarDiffeomorph_symm_apply (k : ℕ∞ω) (y : puncturedClosedBall E) :
    (ballCollarDiffeomorph (n := n) k).symm y =
      ballCollarInv y.val (mem_puncturedClosedBall.1 y.property) := rfl

/-- The radial collar `ballCollar : sphere (0 : E) 1 × EuclideanHalfSpace 1 → closedBall (0 : E) 1`
is a `C^k` local diffeomorphism of manifolds with boundary. -/
theorem isLocalDiffeomorph_ballCollar {k : ℕ∞ω} :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k (ballCollar (V := E)) := fun q ↦
  ((ballCollarDiffeomorph (n := n) k).isLocalDiffeomorph q).comp
    (hg := isLocalDiffeomorph_subtype_val (ballCollarDiffeomorph (n := n) k q))

end CollarAndDamping
end TauCeti
end
end
public section
noncomputable section
open Manifold Metric Module Set Topology
open scoped ContDiff EuclideanSpace Manifold

namespace TauCeti
namespace Diffeotopy
section ClosedBallDiffeomorph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

private def collarCutoff (s : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (Real.smoothTransition (2 - s))

private theorem contMDiff_collarCutoff : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ collarCutoff :=
  contMDiffOn_projIcc.comp_contMDiff
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem collarCutoff_eq_one_of_le {s : ℝ} (hs : s ≤ 1) : collarCutoff s = 1 :=
  Subtype.ext <| by
    rw [collarCutoff, Set.coe_projIcc, Real.smoothTransition.one_of_one_le (by linarith)]; simp

private theorem collarCutoff_eq_zero_of_ge {s : ℝ} (hs : 2 ≤ s) : collarCutoff s = 0 :=
  Subtype.ext <| by
    rw [collarCutoff, Set.coe_projIcc, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp

private def dampedCollar (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (q : sphere (0 : E) 1 × EuclideanHalfSpace 1) : sphere (0 : E) 1 × EuclideanHalfSpace 1 :=
  (Φ (collarCutoff (q.2.val 0), q.1), q.2)

private theorem contMDiff_dampedCollar (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (dampedCollar Φ) := by
  have hs : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (fun q : sphere (0 : E) 1 × EuclideanHalfSpace 1 ↦ collarCutoff (q.2.val 0)) :=
    contMDiff_collarCutoff.comp ((EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp
      ((𝓡∂ 1).contMDiff.comp contMDiff_snd))
  exact (Φ.contMDiff.comp (hs.prodMk contMDiff_fst)).prodMk contMDiff_snd

private theorem dampedCollar_symm_apply (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (q : sphere (0 : E) 1 × EuclideanHalfSpace 1) : dampedCollar Φ.symm (dampedCollar Φ q) = q := by
  refine Prod.ext ?_ rfl
  simp only [dampedCollar, ← Φ.symm_timeSlice_apply, ← Φ.timeSlice_apply]
  exact (Φ.timeSlice (collarCutoff (q.2.val 0))).symm_apply_apply q.1

private def closedBallFun (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (y : closedBall (0 : E) 1) : closedBall (0 : E) 1 := by
  classical exact if hy : (y : E) = 0 then 0 else ballCollar (dampedCollar Φ (ballCollarInv y hy))

private theorem closedBallFun_zero (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    closedBallFun Φ 0 = 0 := by classical simp [closedBallFun]

private theorem closedBallFun_of_ne_zero (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    {y : closedBall (0 : E) 1} (hy : (y : E) ≠ 0) :
    closedBallFun Φ y = ballCollar (dampedCollar Φ (ballCollarInv y hy)) := by
  classical exact dite_eq_right hy

private theorem norm_closedBallFun (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (y : closedBall (0 : E) 1) : ‖(closedBallFun Φ y : E)‖ = ‖(y : E)‖ := by
  by_cases hy : (y : E) = 0
  · obtain rfl : y = 0 := Subtype.ext hy; rw [closedBallFun_zero]
  · rw [closedBallFun_of_ne_zero Φ hy]
    have hnorm (q : sphere (0 : E) 1 × EuclideanHalfSpace 1) :
        ‖(ballCollar q : E)‖ = Real.exp (-q.2.val 0) := by
      rw [coe_ballCollar, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm, show (dampedCollar Φ (ballCollarInv y hy)).2 = (ballCollarInv y hy).2 from rfl,
      ← hnorm, ballCollar_ballCollarInv y hy]

private theorem closedBallFun_eq_self_of_norm_le (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    {y : closedBall (0 : E) 1} (hy : ‖(y : E)‖ ≤ Real.exp (-2)) : closedBallFun Φ y = y := by
  by_cases hy0 : (y : E) = 0
  · obtain rfl : y = 0 := Subtype.ext hy0; exact closedBallFun_zero Φ
  · rw [closedBallFun_of_ne_zero Φ hy0]
    have hlog : Real.log ‖(y : E)‖ ≤ -2 := by simpa using Real.log_le_log (norm_pos_iff.2 hy0) hy
    have hs : 2 ≤ (ballCollarInv y hy0).2.val 0 := by
      rw [ballCollarInv_snd, EuclideanHalfSpace.normalRay_coe_apply]
      exact (by linarith : 2 ≤ -Real.log ‖(y : E)‖).trans (le_max_left _ _)
    have hdamp : dampedCollar Φ (ballCollarInv y hy0) = ballCollarInv y hy0 :=
      Prod.ext (by simp only [dampedCollar, collarCutoff_eq_zero_of_ge hs, Φ.apply_zero]) rfl
    rw [hdamp, ballCollar_ballCollarInv y hy0]

private theorem closedBallFun_symm_apply (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (y : closedBall (0 : E) 1) : closedBallFun Φ.symm (closedBallFun Φ y) = y := by
  by_cases hy : (y : E) = 0
  · obtain rfl : y = 0 := Subtype.ext hy; rw [closedBallFun_zero, closedBallFun_zero]
  · have hy' : (closedBallFun Φ y : E) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_closedBallFun]; exact norm_ne_zero_iff.2 hy
    rw [closedBallFun_of_ne_zero Φ.symm hy']
    have hinv : ballCollarInv (closedBallFun Φ y) hy' = dampedCollar Φ (ballCollarInv y hy) :=
      isOpenEmbedding_ballCollar.injective
        ((ballCollar_ballCollarInv _ hy').trans (closedBallFun_of_ne_zero Φ hy))
    rw [hinv, dampedCollar_symm_apply, ballCollar_ballCollarInv y hy]

private theorem contMDiff_closedBallFun (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (closedBallFun Φ) := fun y ↦ by
  by_cases hy : (y : E) = 0
  · have hopen : IsOpen {z : closedBall (0 : E) 1 | ‖(z : E)‖ < Real.exp (-2)} :=
      isOpen_lt (continuous_norm.comp continuous_subtypeVal) continuous_const
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simpa [hy] using Real.exp_pos (-2))] with z hz
    exact closedBallFun_eq_self_of_norm_le Φ (le_of_lt hz)
  · let y' : puncturedClosedBall E := ⟨y, mem_puncturedClosedBall.2 hy⟩
    exact (contMDiffAt_subtype_iff (x := y')).1 <|
      ((contMDiff_ballCollar.comp
        ((contMDiff_dampedCollar Φ).comp contMDiff_ballCollarInv)).contMDiffAt
        (x := y')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦
        closedBallFun_of_ne_zero Φ (mem_puncturedClosedBall.1 z.property))

/-- Extend a smooth diffeotopy `Φ` of `sphere (0 : E) 1` radially across the inward collar of
`closedBall (0 : E) 1` via `τ(s) = smoothTransition (2 - s)` to obtain a global smooth
self-diffeomorphism of `closedBall (0 : E) 1` preserving norms, fixing `{y | ‖y‖ ≤ exp (-2)}`
pointwise, and restricting to `Φ.final` on `sphere (0 : E) 1`. -/
def closedBallDiffeomorph (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    closedBall (0 : E) 1 ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ closedBall (0 : E) 1 where
  toFun := closedBallFun Φ
  invFun := closedBallFun Φ.symm
  left_inv := closedBallFun_symm_apply Φ
  right_inv y := by simpa [Φ.symm_symm] using closedBallFun_symm_apply Φ.symm y
  contMDiff_toFun := contMDiff_closedBallFun Φ
  contMDiff_invFun := contMDiff_closedBallFun Φ.symm

/-- The damped ball extension `Φ.closedBallDiffeomorph` fixes the origin `0`. -/
@[simp, grind =] theorem closedBallDiffeomorph_zero (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    Φ.closedBallDiffeomorph 0 = 0 := closedBallFun_zero Φ

/-- As a vector in `E`, `Φ.closedBallDiffeomorph 0` equals `0`. -/
@[grind =] theorem coe_closedBallDiffeomorph_zero (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    (Φ.closedBallDiffeomorph 0 : E) = 0 := congrArg Subtype.val (closedBallDiffeomorph_zero Φ)

/-- The damped ball extension `Φ.closedBallDiffeomorph` preserves the ambient norm on
`closedBall (0 : E) 1`. -/
@[simp, grind =] theorem norm_closedBallDiffeomorph (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (y : closedBall (0 : E) 1) : ‖(Φ.closedBallDiffeomorph y : E)‖ = ‖(y : E)‖ :=
  norm_closedBallFun Φ y

/-- On the inner closed ball of radius `Real.exp (-2)`, `Φ.closedBallDiffeomorph` is the identity
map. -/
theorem closedBallDiffeomorph_eq_self_of_norm_le (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    {y : closedBall (0 : E) 1} (hy : ‖(y : E)‖ ≤ Real.exp (-2)) : Φ.closedBallDiffeomorph y = y :=
  closedBallFun_eq_self_of_norm_le Φ hy

/-- On the boundary sphere `sphere (0 : E) 1`, `Φ.closedBallDiffeomorph` evaluates to `Φ.final`. -/
@[simp, grind =] theorem coe_closedBallDiffeomorph_sphere
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (x : sphere (0 : E) 1) :
    (Φ.closedBallDiffeomorph ⟨x, sphere_subset_closedBall x.property⟩ : E) = Φ.final x := by
  let y : closedBall (0 : E) 1 := ⟨x, sphere_subset_closedBall x.property⟩
  have hy : (y : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  change (closedBallFun Φ y : E) = Φ.final x
  rw [closedBallFun_of_ne_zero Φ hy]
  have hnorm : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hs0 : (ballCollarInv y hy).2.val 0 = 0 := by
    rw [ballCollarInv_snd, hnorm, Real.log_one, neg_zero, EuclideanHalfSpace.normalRay_coe_apply,
      max_self]
  have hfst : (ballCollarInv y hy).1 = x :=
    Subtype.ext <| by rw [coe_ballCollarInv_fst, hnorm, inv_one, one_smul]
  rw [coe_ballCollar]
  simp only [dampedCollar, hs0, collarCutoff_eq_one_of_le zero_le_one, hfst, neg_zero,
    Real.exp_zero, one_smul, Φ.final_apply]

/-- Inverting `Φ.closedBallDiffeomorph` agrees with extending the reversed diffeotopy `Φ.symm`. -/
@[simp, grind =] theorem closedBallDiffeomorph_symm (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) :
    Φ.closedBallDiffeomorph.symm = Φ.symm.closedBallDiffeomorph :=
  _root_.Diffeomorph.ext fun _ ↦ rfl

/-- Extending the constant diffeotopy `Diffeotopy.refl` yields the identity diffeomorphism on
`closedBall (0 : E) 1`. -/
@[simp, grind =] theorem closedBallDiffeomorph_refl :
    (Diffeotopy.refl (𝓡 n) ∞ (sphere (0 : E) 1)).closedBallDiffeomorph =
      _root_.Diffeomorph.refl (𝓡∂ (n + 1)) (closedBall (0 : E) 1) ∞ := by
  ext y
  by_cases hy : (y : E) = 0
  · obtain rfl : y = 0 := Subtype.ext hy; simp
  · change (closedBallFun (Diffeotopy.refl (𝓡 n) ∞ (sphere (0 : E) 1)) y : E) = y
    rw [closedBallFun_of_ne_zero _ hy,
      show dampedCollar (Diffeotopy.refl (𝓡 n) ∞ (sphere (0 : E) 1)) (ballCollarInv y hy) =
        ballCollarInv y hy from Prod.ext (by simp [dampedCollar]) rfl,
      ballCollar_ballCollarInv y hy]

end ClosedBallDiffeomorph
end Diffeotopy

section AmbientIsotopyInvariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {K K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-- Transport a smooth slice disc for `K` along the damped ball extension of a sphere diffeotopy
`Φ` carrying `K` to `K'`. -/
theorem IsSmoothSliceDisc.mapDiffeotopy {Ψ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1}
    (hΨ : IsSmoothSliceDisc K Ψ) (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (hK' : ∀ z, Φ.final (K z) = K' z) :
    IsSmoothSliceDisc K' (Φ.closedBallDiffeomorph ∘ Ψ) where
  isSmoothEmbedding :=
    isSmoothEmbedding_diffeomorph_comp hΨ.isSmoothEmbedding Φ.closedBallDiffeomorph
  preimage_boundary := Set.ext fun x ↦ by simpa [boundary_closedBall] using hΨ.norm_eq_one_iff x
  apply_inclusion z := by
    rw [Function.comp_apply, show Ψ (Set.inclusion sphere_subset_closedBall z) =
      ⟨K z, sphere_subset_closedBall (K z).property⟩ from Subtype.ext (hΨ.apply_inclusion z),
      Φ.coe_closedBallDiffeomorph_sphere, hK']

/-- Transport a locally flat topological slice disc for `K` along the damped ball extension of a
sphere diffeotopy `Φ` carrying `K` to `K'`. -/
theorem IsTopologicalSliceDisc.mapDiffeotopy {Ψ : closedBall (0 : ℂ) 1 → closedBall (0 : E) 1}
    (hΨ : IsTopologicalSliceDisc K Ψ) (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (hK' : ∀ z, Φ.final (K z) = K' z) :
    IsTopologicalSliceDisc K' (Φ.closedBallDiffeomorph ∘ Ψ) where
  isLocallyFlat := by
    have h := hΨ.isLocallyFlat.homeomorph_comp Φ.closedBallDiffeomorph.toHomeomorph
    rwa [Diffeomorph.coe_toHomeomorph] at h
  norm_eq_one_iff x := by rw [Function.comp_apply, Φ.norm_closedBallDiffeomorph, hΨ.norm_eq_one_iff]
  apply_inclusion z := by
    rw [Function.comp_apply, show Ψ (Set.inclusion sphere_subset_closedBall z) =
      ⟨K z, sphere_subset_closedBall (K z).property⟩ from Subtype.ext (hΨ.apply_inclusion z),
      Φ.coe_closedBallDiffeomorph_sphere, hK']

/-- Transport `SliceSurfaceData` for `K` along the damped ball extension of a sphere diffeotopy
`Φ` carrying `K` to `K'`. -/
@[expose] def SliceSurfaceData.mapDiffeotopy (S : SliceSurfaceData K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    SliceSurfaceData K' where
  carrier := S.carrier
  toFun := Φ.closedBallDiffeomorph ∘ S.toFun
  isEmbedding := Φ.closedBallDiffeomorph.toHomeomorph.isEmbedding.comp S.isEmbedding
  preimage_boundary := by
    rw [← S.preimage_boundary]; ext x; simp [boundary_closedBall]
  image_boundary := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨z, rfl⟩, hxz⟩ : (S.toFun x : E) ∈ Subtype.val '' Set.range K :=
        S.image_boundary ▸ Set.mem_image_of_mem (Subtype.val ∘ S.toFun) hx
      refine ⟨K' z, Set.mem_range_self z, ?_⟩
      simp [Function.comp_apply, show S.toFun x =
          ⟨K z, sphere_subset_closedBall (K z).property⟩ from
        Subtype.ext hxz.symm, hK' z]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxz⟩ : (K z : E) ∈ (Subtype.val ∘ S.toFun) '' (𝓡∂ 2).boundary S.carrier :=
        S.image_boundary.symm ▸ ⟨K z, Set.mem_range_self z, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp [Function.comp_apply, show S.toFun x =
          ⟨K z, sphere_subset_closedBall (K z).property⟩ from
        Subtype.ext hxz, hK' z]

/-- Transporting `SliceSurfaceData` along a sphere diffeotopy preserves its carrier surface. -/
@[simp, grind =] theorem SliceSurfaceData.carrier_mapDiffeotopy (S : SliceSurfaceData K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    (S.mapDiffeotopy Φ hK').carrier = S.carrier := rfl

/-- Transporting `SliceSurfaceData` along a sphere diffeotopy preserves its genus. -/
@[simp, grind =] theorem SliceSurfaceData.genus_mapDiffeotopy (S : SliceSurfaceData K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    (S.mapDiffeotopy Φ hK').genus = S.genus := by
  rw [SliceSurfaceData.genus_def, SliceSurfaceData.genus_def]; rfl

/-- Transport a smooth slice surface for `K` along the damped ball extension of a sphere
diffeotopy `Φ` carrying `K` to `K'`. -/
@[expose] def SmoothSliceSurface.mapDiffeotopy (S : SmoothSliceSurface K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    SmoothSliceSurface K' where
  toSliceSurfaceData := S.toSliceSurfaceData.mapDiffeotopy Φ hK'
  isSmoothEmbedding :=
    isSmoothEmbedding_diffeomorph_comp S.isSmoothEmbedding Φ.closedBallDiffeomorph

/-- `SmoothSliceSurface.mapDiffeotopy` transports the underlying `SliceSurfaceData`. -/
theorem SmoothSliceSurface.toSliceSurfaceData_mapDiffeotopy (S : SmoothSliceSurface K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    (SmoothSliceSurface.mapDiffeotopy S Φ hK').toSliceSurfaceData =
      S.toSliceSurfaceData.mapDiffeotopy Φ hK' := rfl

/-- Transporting a `SmoothSliceSurface` along a sphere diffeotopy preserves its genus. -/
@[simp, grind =] theorem SmoothSliceSurface.genus_mapDiffeotopy (S : SmoothSliceSurface K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    (SmoothSliceSurface.mapDiffeotopy S Φ hK').genus = S.genus :=
  S.toSliceSurfaceData.genus_mapDiffeotopy Φ hK'

/-- Transport a locally flat topological slice surface for `K` along the damped ball extension of
a sphere diffeotopy `Φ` carrying `K` to `K'`. -/
@[expose] def TopologicalSliceSurface.mapDiffeotopy (S : TopologicalSliceSurface K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    TopologicalSliceSurface K' where
  toSliceSurfaceData := S.toSliceSurfaceData.mapDiffeotopy Φ hK'
  isLocallyFlat := by
    have h := S.isLocallyFlat.homeomorph_comp Φ.closedBallDiffeomorph.toHomeomorph
    rwa [Diffeomorph.coe_toHomeomorph] at h

/-- `TopologicalSliceSurface.mapDiffeotopy` transports the underlying `SliceSurfaceData`. -/
theorem TopologicalSliceSurface.toSliceSurfaceData_mapDiffeotopy (S : TopologicalSliceSurface K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    (TopologicalSliceSurface.mapDiffeotopy S Φ hK').toSliceSurfaceData =
      S.toSliceSurfaceData.mapDiffeotopy Φ hK' := rfl

/-- Transporting a `TopologicalSliceSurface` along a sphere diffeotopy preserves its genus. -/
@[simp, grind =] theorem TopologicalSliceSurface.genus_mapDiffeotopy (S : TopologicalSliceSurface K)
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (hK' : ∀ z, Φ.final (K z) = K' z) :
    (TopologicalSliceSurface.mapDiffeotopy S Φ hK').genus = S.genus :=
  S.toSliceSurfaceData.genus_mapDiffeotopy Φ hK'

namespace SmoothEmbedding.SmoothAmbientIsotopic

/-- Smoothly ambient isotopic knots in `Sⁿ` are smoothly slice together. -/
theorem isSmoothlySlice_iff (h : K.SmoothAmbientIsotopic K') :
    IsSmoothlySlice K ↔ IsSmoothlySlice K' := by
  refine ⟨fun hK ↦ ?_, fun hK' ↦ ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hK.elim
    obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h
    exact (hΨ.mapDiffeotopy Φ hΦ).isSmoothlySlice
  · obtain ⟨Ψ, hΨ⟩ := hK'.elim
    obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h.symm
    exact (hΨ.mapDiffeotopy Φ hΦ).isSmoothlySlice

/-- Smoothly ambient isotopic knots in `Sⁿ` are topologically slice together. -/
theorem isTopologicallySlice_iff (h : K.SmoothAmbientIsotopic K') :
    IsTopologicallySlice K ↔ IsTopologicallySlice K' := by
  refine ⟨fun hK ↦ ?_, fun hK' ↦ ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hK.elim
    obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h
    exact (hΨ.mapDiffeotopy Φ hΦ).isTopologicallySlice
  · obtain ⟨Ψ, hΨ⟩ := hK'.elim
    obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h.symm
    exact (hΨ.mapDiffeotopy Φ hΦ).isTopologicallySlice

/-- Smoothly ambient isotopic knots in `Sⁿ` have equal smooth slice genus. -/
theorem sliceGenus_eq (h : K.SmoothAmbientIsotopic K') : sliceGenus K = sliceGenus K' := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h
  obtain ⟨Φ', hΦ'⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h.symm
  exact le_antisymm
    (le_sliceGenus_iff.2 fun S ↦ by
      simpa using sliceGenus_le_genus (SmoothSliceSurface.mapDiffeotopy S Φ' hΦ'))
    (le_sliceGenus_iff.2 fun S ↦ by
      simpa using sliceGenus_le_genus (SmoothSliceSurface.mapDiffeotopy S Φ hΦ))

/-- Smoothly ambient isotopic knots in `Sⁿ` have equal topological slice genus. -/
theorem topologicalSliceGenus_eq (h : K.SmoothAmbientIsotopic K') :
    topologicalSliceGenus K = topologicalSliceGenus K' := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h
  obtain ⟨Φ', hΦ'⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.1 h.symm
  exact le_antisymm
    (le_topologicalSliceGenus_iff.2 fun S ↦ by
      simpa using topologicalSliceGenus_le_genus (TopologicalSliceSurface.mapDiffeotopy S Φ' hΦ'))
    (le_topologicalSliceGenus_iff.2 fun S ↦ by
      simpa using topologicalSliceGenus_le_genus (TopologicalSliceSurface.mapDiffeotopy S Φ hΦ))

end SmoothEmbedding.SmoothAmbientIsotopic
/-- The constant origin map `fun _ ↦ 0` is never a smooth slice disc for any smooth knot `K` in
`Sⁿ`. -/
theorem not_isSmoothSliceDisc_const_zero (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    ¬ IsSmoothSliceDisc K (fun _ ↦ 0) := fun h ↦ by
  have hnorm := congrArg norm (h.apply_inclusion 1); simp [norm_eq_of_mem_sphere] at hnorm

/-- The constant origin map `fun _ ↦ 0` is never a locally flat topological slice disc for any
smooth knot `K` in `Sⁿ`. -/
theorem not_isTopologicalSliceDisc_const_zero
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    ¬ IsTopologicalSliceDisc K (fun _ ↦ 0) := fun h ↦ by
  have hnorm := congrArg norm (h.apply_inclusion 1); simp [norm_eq_of_mem_sphere] at hnorm

/-- Every equatorial great circle in `Sⁿ` has smooth slice genus `0`. -/
@[simp, grind =] theorem sliceGenus_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    sliceGenus (SmoothCircleEmbedding.greatCircle (n := n) ι) = 0 :=
  (isSmoothlySlice_greatCircle ι).sliceGenus_eq_zero

/-- Every equatorial great circle in `Sⁿ` has topological slice genus `0`. -/
@[simp, grind =] theorem topologicalSliceGenus_greatCircle (ι : ℂ →ₗᵢ[ℝ] E) :
    topologicalSliceGenus (SmoothCircleEmbedding.greatCircle (n := n) ι) = 0 :=
  (isTopologicallySlice_greatCircle ι).topologicalSliceGenus_eq_zero

end AmbientIsotopyInvariance

/-! ### 3. Smooth-to-topological concordance forgetfulness and connected-sum slice closure -/

section ConcordanceAndConnectedSum
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

private theorem one_le_of_smoothCircleEmbedding
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : 1 ≤ n := by
  simpa using LinearMap.finrank_le_finrank_of_injective
    (K.isImmersion.mfderiv_injective (by simp) (1 : Circle))

/-- Smoothly concordant knots in `Sⁿ` are topologically concordant with tangential model `ℝ¹` and
complementary normal model `ℝⁿ⁻¹`. -/
theorem SmoothEmbedding.Concordant.topologicallyConcordant
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : K₀.Concordant K₁) :
    TopologicallyConcordant (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (n - 1))) K₀ K₁ := by
  have hn : 1 ≤ n := one_le_of_smoothCircleEmbedding K₀
  obtain ⟨Φ⟩ := SmoothEmbedding.concordant_iff_nonempty.1 h
  let C := Φ.toSmoothEmbedding.isImmersion.complement
  let e := (Φ.toSmoothEmbedding.isImmersion.isImmersionOfComplement_complement (1, 0)).equiv
  have : FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × C) :=
    e.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) := inferInstance
  have : FiniteDimensional ℝ C :=
    Module.Finite.of_surjective
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) C) Prod.snd_surjective
  have hdim : finrank ℝ C = finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) := by
    have he : finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × C) =
        finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod (R := ℝ) (M := EuclideanSpace ℝ (Fin 1) × ℝ) (M' := C),
      Module.finrank_prod, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self] at he
    rw [finrank_euclideanSpace_fin]; omega
  let L : C ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) := ContinuousLinearEquiv.ofFinrankEq hdim
  exact topologicallyConcordant_iff_nonempty.2
    ⟨{ toFun := Φ
       isLocallyFlat_toFun := by
         simpa only [SmoothEmbedding.Concordance.coe_toTopologicalConcordance] using
           Φ.toTopologicalConcordance.isLocallyFlat.transHomeomorph L.toHomeomorph (by simp)
       isCollaredTrack_toFun := Φ.isCollaredTrack }⟩

/-- Smoothly concordant knots in `Sⁿ` are topologically slice together. -/
theorem SmoothEmbedding.Concordant.isTopologicallySlice_iff
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : K₀.Concordant K₁) :
    IsTopologicallySlice K₀ ↔ IsTopologicallySlice K₁ :=
  h.topologicallyConcordant.isTopologicallySlice_iff (by simp) (by simp)

namespace SmoothCircleEmbedding

/-- When `2 ≤ n`, every smooth knot `K` in `Sⁿ` is smoothly ambient isotopic to a knot `K'` in
connected-sum position for `ι` whose connected sum `K' # reverseMirror ι K'` is smoothly slice. -/
theorem exists_smoothAmbientIsotopic_isSmoothlySlice_connectedSum_reverseMirror
    (hn : 2 ≤ n) (ι : ℂ →ₗᵢ[ℝ] E) (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    ∃ (K' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (hK' : IsConnectedSumPosition ι K'),
      K.SmoothAmbientIsotopic K' ∧
        IsSmoothlySlice (connectedSum K' (reverseMirror ι K') hK' hK'.reverseMirror) := by
  obtain ⟨K', haiso, hpos⟩ := exists_smoothAmbientIsotopic_isConnectedSumPosition_of_two_le hn ι K
  exact ⟨K', hpos, SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.2 haiso,
    isSmoothlySlice_connectedSum_reverseMirror hpos⟩

end SmoothCircleEmbedding
end ConcordanceAndConnectedSum
end TauCeti
