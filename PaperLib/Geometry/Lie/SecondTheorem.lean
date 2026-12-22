module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Differential
import PaperLib.Geometry.Lie.BCHSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Faithfulness
import TauCeti.Geometry.Lie.InvariantVectorField.Distribution
import TauCeti.Geometry.Lie.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Topology
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Integration of Lie Subalgebras and Lie's Second Theorem

This module establishes the global correspondence from Lie subalgebras and Lie algebra
homomorphisms to connected immersed Lie subgroups and smooth Lie group homomorphisms on
finite-dimensional smooth real Lie groups:

1. **Integration of Lie subalgebras**
   (`LieIntegration.exists_immersedLieSubgroupData_of_lieSubalgebra`): every Lie subalgebra `𝔥` of
   `LeftInvariantDerivation I G` integrates to a subgroup `K ≤ G` carrying a connected immersed
   Lie subgroup presentation `d : TauCeti.Lie.ImmersedLieSubgroupData I K` whose differential range
   equals `𝔥`. The proof transports `𝔥` by left translation to a smooth constant-rank involutive
   distribution `D` on `G`, constructs an intrinsic manifold structure on `WithTopology G t` via
   Frobenius integral plaques, shows that the connected component of `1` in `WithTopology G t` is a
   connected Lie group immersed in `G`, and identifies its Lie algebra range with `𝔥` via
   one-parameter subgroups and dimension count.
2. **Lie's second theorem** (`LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom`):
   when `G` is connected and simply connected, every Lie algebra homomorphism
   `L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G'` integrates to a unique
   smooth Lie group homomorphism `a : ContMDiffMonoidMorphism I I' ∞ G G'` with `lieMap a = L`,
   obtained by applying subalgebra integration to the graph subalgebra in `G × G'` and inverting
   the first projection via covering-space theory.
3. **Euclidean specialization** (`LieIntegration.contMDiffMonoidMorphismOfLinearMapEuclidean`):
   explicit integration of any `ℝ`-linear map `(Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)` to a smooth additive
   monoid morphism.

## Main declarations

* `LieIntegration.exists_immersedLieSubgroupData_of_lieSubalgebra`: every Lie subalgebra of a
  finite-dimensional smooth real Lie group is the differential range of a connected immersed
  Lie subgroup presentation.
* `LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom`: Lie's second theorem integrating
  any Lie algebra homomorphism out of a connected, simply connected finite-dimensional real Lie
  group to a unique smooth Lie group homomorphism.
* `LieIntegration.contMDiffMonoidMorphismOfLinearMapEuclidean`: explicit smooth additive monoid
  morphism integrating an `ℝ`-linear map between Euclidean spaces `Fin n → ℝ` and `Fin m → ℝ`.
* `LieIntegration.contMDiffMonoidMorphismOfLinearMapEuclidean_apply`: pointwise evaluation of
  `contMDiffMonoidMorphismOfLinearMapEuclidean`.
* `LieIntegration.mfderiv_contMDiffMonoidMorphismOfLinearMapEuclidean`: manifold differential of
  `contMDiffMonoidMorphismOfLinearMapEuclidean`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapters 19–20
  (Theorems 19.25, 20.11, and 20.19).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94 (1983),
  Chapter 3 (Theorems 3.19 and 3.27).
* Mohamed Elhamdadi, Bryce Virgin, *Classifying Leibniz racks*, arXiv:2610.35534 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology
namespace LieIntegration
open TauCeti TauCeti.Lie
section Euclidean

/-- An `ℝ`-linear map between finite-dimensional Euclidean spaces `Fin n → ℝ` and `Fin m → ℝ`
integrates directly to a smooth additive monoid morphism. -/
def contMDiffMonoidMorphismOfLinearMapEuclidean {n m : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    ContMDiffAddMonoidMorphism 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
      (Fin n → ℝ) (Fin m → ℝ) where
  toAddMonoidHom := L.toAddMonoidHom
  contMDiff_toFun := L.toContinuousLinearMap.contDiff.contMDiff

/-- Pointwise evaluation of `contMDiffMonoidMorphismOfLinearMapEuclidean`. -/
@[simp]
theorem contMDiffMonoidMorphismOfLinearMapEuclidean_apply {n m : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (x : Fin n → ℝ) :
    contMDiffMonoidMorphismOfLinearMapEuclidean L x = L x := by
  rw [contMDiffMonoidMorphismOfLinearMapEuclidean]
  rfl

/-- The manifold differential of `contMDiffMonoidMorphismOfLinearMapEuclidean L` at any point
equals `L` as a continuous linear map. -/
@[simp]
theorem mfderiv_contMDiffMonoidMorphismOfLinearMapEuclidean {n m : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (x : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin m → ℝ)
      (contMDiffMonoidMorphismOfLinearMapEuclidean L) x = L.toContinuousLinearMap := by
  rw [mfderiv_congr (funext (contMDiffMonoidMorphismOfLinearMapEuclidean_apply L))]
  exact L.toContinuousLinearMap.hasMFDerivAt.mfderiv

end Euclidean
section SubalgebraIntegration
universe u_E u_H u_G

variable {E : Type u_E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u_H} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u_G} [tG : TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [BoundarylessManifold I G]
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
private noncomputable local instance instCompleteSpaceModel : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
private noncomputable local instance instFiniteDimensionalLieAlg :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
/-- Left translation `g * ·` on a Lie group is a smooth diffeomorphism of class `∞`. -/
private def mulLeftDiffeomorph (g : G) : G ≃ₘ^∞⟮I, I⟯ G where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left
omit [FiniteDimensional ℝ E] [T2Space G] [BoundarylessManifold I G] in
/-- Left translating an integral manifold of a left-invariant distribution produces another
integral manifold of the same distribution. -/
private theorem isIntegralManifold_mul_left
    {W : Submodule ℝ E} {U : Type*} [TopologicalSpace U] [ChartedSpace W U]
    {S : Submodule ℝ (GroupLieAlgebra I G)}
    {f₀ : U → G} (hf₀ : IsIntegralManifold 𝓘(ℝ, W) (⊤ : ℕ∞) (mulInvariantDistribution S) f₀)
    (g : G) :
    IsIntegralManifold 𝓘(ℝ, W) (⊤ : ℕ∞) (mulInvariantDistribution S) (fun u ↦ g * f₀ u) := by
  have hcomp : (fun u ↦ g * f₀ u) = mulLeftDiffeomorph (I := I) g ∘ f₀ := rfl
  rw [hcomp, isIntegralManifold_iff]
  refine ⟨hf₀.nonempty, ?_, ?_⟩
  · exact hf₀.isImmersion.comp_diffeomorph (mulLeftDiffeomorph (I := I) g)
  · intro u
    have hdiff1 : MDifferentiableAt I I (mulLeftDiffeomorph (I := I) g) (f₀ u) :=
      ((mulLeftDiffeomorph (I := I) g).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    have hdiff2 : MDifferentiableAt 𝓘(ℝ, W) I f₀ u :=
      (hf₀.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    rw [mfderiv_comp u hdiff1 hdiff2, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      hf₀.range_mfderiv u]
    exact map_mfderiv_mul_left_mulInvariantDistribution g (f₀ u)

/-- A Lie subalgebra `𝔥` is invariant under the adjoint action of `lieExp X` for `X ∈ 𝔥`. -/
private theorem ad_lieExp_mem_of_mem {𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)}
    {X Y : LeftInvariantDerivation I G} (hX : X ∈ 𝔥) (hY : Y ∈ 𝔥) :
    Ad (I := I) (lieExp X) Y ∈ 𝔥 := by
  rw [LeftInvariantDerivation.Ad_lieExp_apply]
  let T := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)
  have hpow : ∀ n : ℕ, (T ^ n) Y ∈ 𝔥 := Nat.rec (by simpa using hY) fun n ih ↦ by
    rw [pow_succ', mul_apply_eq_comp]; exact 𝔥.lie_mem hX ih
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
    (ContinuousLinearMap.apply ℝ (LeftInvariantDerivation I G) Y)
    (ContinuousLinearMap.apply ℝ (LeftInvariantDerivation I G) Y).continuous
  refine 𝔥.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto hs ?_
  filter_upwards with s
  refine 𝔥.toSubmodule.sum_mem fun n _ ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply]
  exact 𝔥.toSubmodule.smul_mem _ (hpow n)

omit [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] in
/-- A smooth curve starting at `1` whose velocity lies in a distribution `D` remains in the
slice plaque through `1` on any centered ball mapped into the flat chart source. -/
private theorem mem_range_of_isSliceChart_of_velocity_mem
    {W₀ : Submodule ℝ E} {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, E) G E (⊤ : ℕ∞)}
    {U₀ : Type*} {f₀ : U₀ → G} {D : ∀ g : G, Submodule ℝ (TangentSpace I g)}
    (hΦ₀_flat : ∀ y ∈ Φ₀.source, (D y).map (mfderiv I 𝓘(ℝ, E) Φ₀ y).toLinearMap = W₀)
    (hf₀_slice : IsSliceChart Φ₀.toOpenPartialHomeomorph (range fun w : W₀ ↦ Φ₀ 1 + (w : E))
      (range f₀))
    {γ : ℝ → G} (hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ0 : γ 0 = 1)
    {R : ℝ} (hR_pos : 0 < R) (hγ_src : ∀ u ∈ Metric.ball (0 : ℝ) R, γ u ∈ Φ₀.source)
    (hγ_vel : ∀ u ∈ Metric.ball (0 : ℝ) R, mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ) ∈ D (γ u))
    {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) R) :
    γ s ∈ range f₀ := by
  let _ : IsClosed (W₀ : Set E) := W₀.isClosed_of_finiteDimensional
  let q : E →L[ℝ] E ⧸ W₀ := W₀.mkQL
  have hq_iff : ∀ v : E, q v = 0 ↔ v ∈ W₀ := fun _ ↦ Submodule.Quotient.mk_eq_zero W₀
  have hconst : q (Φ₀ (γ s) - Φ₀ 1) = 0 := by
    let η : ℝ → E ⧸ W₀ := fun u ↦ q (Φ₀ (γ u) - Φ₀ 1)
    have hcomp : ∀ u ∈ Metric.ball (0 : ℝ) R,
        ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun v ↦ Φ₀ (γ v)) u := fun u hu ↦
      (Φ₀.contMDiffOn.contMDiffAt (Φ₀.open_source.mem_nhds (hγ_src u hu))).comp u (hγ_smooth u)
    have hη_diff : ∀ u ∈ Metric.ball (0 : ℝ) R, DifferentiableAt ℝ η u := fun u hu ↦
      q.differentiableAt.comp u
        (((contMDiffAt_iff_contDiffAt.mp (hcomp u hu)).differentiableAt (by simp)).sub_const
          (Φ₀ 1))
    have hη_fderiv : ∀ u ∈ Metric.ball (0 : ℝ) R, fderiv ℝ η u = 0 := by
      intro u hu
      have hdiff_sub : DifferentiableAt ℝ (fun v ↦ Φ₀ (γ v) - Φ₀ 1) u :=
        ((contMDiffAt_iff_contDiffAt.mp (hcomp u hu)).differentiableAt (by simp)).sub_const
          (Φ₀ 1)
      have hfd_val : fderiv ℝ (fun v ↦ Φ₀ (γ v)) u (1 : ℝ) =
          (mfderiv I 𝓘(ℝ, E) Φ₀ (γ u)) (mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ)) := by
        have hcomp_deriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun v ↦ Φ₀ (γ v)) u =
            (mfderiv I 𝓘(ℝ, E) Φ₀ (γ u)).comp (mfderiv 𝓘(ℝ, ℝ) I γ u) :=
          mfderiv_comp u
            ((Φ₀.contMDiffOn.contMDiffAt
              (Φ₀.open_source.mem_nhds (hγ_src u hu))).mdifferentiableAt (by simp))
            ((hγ_smooth u).mdifferentiableAt (by simp))
        let v1 : TangentSpace 𝓘(ℝ, ℝ) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm 1
        have hmv : fderiv ℝ (fun v ↦ Φ₀ (γ v)) u (1 : ℝ) =
            mvfderiv 𝓘(ℝ, ℝ) (fun v ↦ Φ₀ (γ v)) u v1 := by
          rw [mvfderiv_eq_fderiv]; rfl
        have hmv2 : mvfderiv 𝓘(ℝ, ℝ) (fun v ↦ Φ₀ (γ v)) u v1 =
            NormedSpace.fromTangentSpace (Φ₀ (γ u))
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun v ↦ Φ₀ (γ v)) u v1) :=
          mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _
        have hmv3 : fderiv ℝ (fun v ↦ Φ₀ (γ v)) u (1 : ℝ) =
            NormedSpace.fromTangentSpace (Φ₀ (γ u))
              ((mfderiv I 𝓘(ℝ, E) Φ₀ (γ u)) (mfderiv 𝓘(ℝ, ℝ) I γ u v1)) := by
          rw [hmv, hmv2, hcomp_deriv]; rfl
        exact hmv3
      have hmem_map : (mfderiv I 𝓘(ℝ, E) Φ₀ (γ u)).toLinearMap
          (mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ)) ∈
          (D (γ u)).map (mfderiv I 𝓘(ℝ, E) Φ₀ (γ u)).toLinearMap :=
        Submodule.mem_map_of_mem (hγ_vel u hu)
      rw [hΦ₀_flat (γ u) (hγ_src u hu)] at hmem_map
      ext
      change fderiv ℝ (⇑q ∘ fun v ↦ Φ₀ (γ v) - Φ₀ 1) u (1 : ℝ) = 0
      rw [fderiv_comp u q.differentiableAt hdiff_sub, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply, fderiv_sub_const, hfd_val]
      exact (hq_iff _).mpr hmem_map
    have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := Metric.mem_ball_self hR_pos
    have heq := (convex_ball (0 : ℝ) R).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hη_diff u hu).differentiableWithinAt)
      (fun u hu ↦ by
        rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hu) (hη_diff u hu),
          hη_fderiv u hu])
      hs h0_ball
    simpa [η, hγ0] using heq
  rw [hq_iff] at hconst
  have hslice_mem : Φ₀ (γ s) ∈ range (fun w : W₀ ↦ Φ₀ 1 + (w : E)) :=
    ⟨⟨Φ₀ (γ s) - Φ₀ 1, hconst⟩, add_sub_cancel _ _⟩
  exact (isSliceChart_iff.mp hf₀_slice (γ s) (hγ_src s hs)).mpr hslice_mem

/-- A group equipped with a topology is a topological group if left translations and conjugation
by every element are continuous, multiplication is continuous at `(1, 1)`, and inversion is
continuous at `1`. -/
private theorem isTopologicalGroup_of_nhds_one {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    (hmul_left : ∀ a : H₀, Continuous fun x : H₀ ↦ a * x)
    (hconj : ∀ a : H₀, Continuous fun x : H₀ ↦ a * x * a⁻¹)
    (hmul_one : ContinuousAt (fun p : H₀ × H₀ ↦ p.1 * p.2) (1, 1))
    (hinv_one : ContinuousAt (fun x : H₀ ↦ x⁻¹) 1) :
    IsTopologicalGroup H₀ where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b⟩
    have hpair : ContinuousAt
        (fun p : H₀ × H₀ ↦ (b⁻¹ * (a⁻¹ * p.1) * b, b⁻¹ * p.2)) (a, b) := by
      convert (((hconj b⁻¹).comp (hmul_left a⁻¹)).continuousAt.comp
        (continuousAt_fst : ContinuousAt Prod.fst (a, b))).prodMk
        ((hmul_left b⁻¹).continuousAt.comp
          (continuousAt_snd : ContinuousAt Prod.snd (a, b))) using 1
      ext p <;> simp
    have h1 : (b⁻¹ * (a⁻¹ * a) * b, b⁻¹ * b) = ((1 : H₀), (1 : H₀)) := by simp
    have hcomp : ContinuousAt (fun p : H₀ × H₀ ↦
        (a * b) * ((b⁻¹ * (a⁻¹ * p.1) * b) * (b⁻¹ * p.2))) (a, b) :=
      (hmul_left (a * b)).continuousAt.comp (hmul_one.comp_of_eq hpair h1)
    refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    group
  continuous_inv := by
    rw [continuous_iff_continuousAt]
    intro a
    have hcomp : ContinuousAt (fun x : H₀ ↦ a⁻¹ * (a * (a⁻¹ * x) * a⁻¹)⁻¹) a := by
      refine (hmul_left a⁻¹).continuousAt.comp (hinv_one.comp_of_eq ?_ ?_)
      · exact ((hconj a).comp (hmul_left a⁻¹)).continuousAt
      · simp
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp

/-- In a connected group with continuous left translations, every element acts continuously by
conjugation once every element of a symmetric neighborhood of `1` does. -/
private theorem forall_continuous_conj_of_mem_nhds_one {H₀ : Type*} [Group H₀]
    [TopologicalSpace H₀] [ConnectedSpace H₀]
    (hmul_left : ∀ a : H₀, Continuous fun x : H₀ ↦ a * x)
    {U : Set H₀} (hU : U ∈ 𝓝 (1 : H₀)) (hU_symm : ∀ g ∈ U, g⁻¹ ∈ U)
    (hU_conj : ∀ g ∈ U, Continuous fun x : H₀ ↦ g * x * g⁻¹) :
    ∀ g : H₀, Continuous fun x : H₀ ↦ g * x * g⁻¹ := by
  let K : Subgroup H₀ :=
    { carrier := Submonoid.closure U
      one_mem' := Submonoid.one_mem _
      mul_mem' := fun ha hb ↦ Submonoid.mul_mem _ ha hb
      inv_mem' := by
        intro x hx
        induction hx using Submonoid.closure_induction with
        | mem u hu => exact Submonoid.subset_closure (hU_symm u hu)
        | one => simp
        | mul a b _ _ iha ihb =>
          rw [mul_inv_rev]
          exact Submonoid.mul_mem _ ihb iha }
  have hK_open : IsOpen (K : Set H₀) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hmap : MapsTo (fun u : H₀ ↦ g * u) U (K : Set H₀) := fun u hu ↦
      K.mul_mem hg (Submonoid.subset_closure hu)
    have hpre : (fun y : H₀ ↦ g⁻¹ * y) ⁻¹' U ∈ 𝓝 g := by
      refine (hmul_left g⁻¹).continuousAt.preimage_mem_nhds ?_
      simpa using hU
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    simpa [mul_inv_cancel_left] using hmap hy
  have hK_closed : IsClosed (K : Set H₀) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    have hpre : (fun y : H₀ ↦ g⁻¹ * y) ⁻¹' U ∈ 𝓝 g := by
      refine (hmul_left g⁻¹).continuousAt.preimage_mem_nhds ?_
      simpa using hU
    refine Filter.mem_of_superset hpre fun y hy hyK ↦ hg ?_
    have hgu : g⁻¹ * y ∈ K := Submonoid.subset_closure hy
    have hprod := K.mul_mem hyK (K.inv_mem hgu)
    simpa [mul_inv_rev, mul_assoc] using hprod
  have htop : K = ⊤ := by
    rcases isClopen_iff.mp ⟨hK_closed, hK_open⟩ with hemp | huniv
    · exfalso; have h1 : (1 : H₀) ∈ (K : Set H₀) := K.one_mem; rw [hemp] at h1; exact h1
    · ext g; exact ⟨fun _ ↦ Subgroup.mem_top g, fun _ ↦ (Set.ext_iff.mp huniv g).mpr (mem_univ g)⟩
  intro g
  have hg : g ∈ Submonoid.closure U := by
    change g ∈ K; rw [htop]; exact Subgroup.mem_top g
  induction hg using Submonoid.closure_induction with
  | mem u hu => exact hU_conj u hu
  | one => exact continuous_id.congr fun x ↦ by simp
  | mul a b _ _ ha hb =>
    exact (ha.comp hb).congr fun x ↦ by
      simp only [Function.comp_apply]
      group

attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup ImmersedLieSubgroupData.connectedSpace

omit [T2Space G] [BoundarylessManifold I G] in
/-- Packages a connected Lie group `H₀` modeled on a subspace `W₀ ≤ E` together with an
injective smooth immersion `ι : H₀ →* G` into an `ImmersedLieSubgroupData I (MonoidHom.range ι)`
whose model chart target is universe-aligned with `H`. -/
private theorem exists_immersedLieSubgroupData_of_modelSpace
    (W₀ : Submodule ℝ E) (H₀ : Type u_G) [TopologicalSpace H₀] [Group H₀]
    [instChartedH₀ : ChartedSpace W₀ H₀] [instLieGroupH₀ : LieGroup 𝓘(ℝ, W₀) ∞ H₀]
    [instConnectedH₀ : ConnectedSpace H₀] [T2Space H₀]
    (ι : H₀ →* G) (hι_inj : Function.Injective ι)
    (hι_imm : IsImmersion.{u_E} 𝓘(ℝ, W₀) I ∞ ι) :
    ∃ d : ImmersedLieSubgroupData.{u_E, u_H, u_G, u_E, u_H, u_G} I (MonoidHom.range ι),
      let _ : T2Space d.X := d.I'.t2Space_of_lieGroup ∞
      (∀ φ1 : ContinuousMonoidHom (Multiplicative ℝ) H₀,
        ∃ Yd : LeftInvariantDerivation d.I' d.X,
          ∀ s : ℝ, d.toHom (lieExp (s • Yd)) = ι (φ1 (Multiplicative.ofAdd s))) ∧
      Module.finrank ℝ (LeftInvariantDerivation d.I' d.X) = Module.finrank ℝ W₀ := by
  have instManifoldH₀ : IsManifold 𝓘(ℝ, W₀) ∞ H₀ := inferInstance
  let k : ℕ := Module.finrank ℝ W₀
  let H_lift := ULift.{u_H} (Fin k → ℝ)
  let eW₀ : W₀ ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofFinrankEq W₀ (Fin k → ℝ) (Module.finrank_fin_fun ℝ).symm
  let hLift : H_lift ≃ₜ W₀ :=
    Homeomorph.ulift.trans eW₀.toContinuousLinearEquiv.toHomeomorph.symm
  have hLift_range : range (hLift.toPartialEquiv : H_lift → W₀) = univ :=
    hLift.surjective.range_eq
  let I_W₀ : ModelWithCorners ℝ W₀ H_lift :=
    { toPartialEquiv := hLift.toPartialEquiv
      source_eq := rfl
      convex_range' := by
        rw [hLift_range]
        split_ifs <;> simp [convex_univ]
      nonempty_interior' := by
        rw [hLift_range, interior_univ]
        exact univ_nonempty
      continuous_toFun := hLift.continuous
      continuous_invFun := hLift.symm.continuous }
  have hrange_I_W₀ : range I_W₀ = univ := hLift_range
  let _ : I_W₀.Boundaryless := ⟨hrange_I_W₀⟩
  let instChartedH₀_lift : ChartedSpace H_lift H₀ :=
    { atlas := (fun e : OpenPartialHomeomorph H₀ W₀ ↦ e.transHomeomorph hLift.symm) ''
        instChartedH₀.atlas
      chartAt := fun x ↦ (instChartedH₀.chartAt x).transHomeomorph hLift.symm
      mem_chart_source := fun x ↦ instChartedH₀.mem_chart_source x
      chart_mem_atlas := fun x ↦ ⟨instChartedH₀.chartAt x, instChartedH₀.chart_mem_atlas x, rfl⟩ }
  have instManifold_lift : IsManifold I_W₀ ∞ H₀ := by
    refine { compatible := ?_ }
    rintro _ _ ⟨(e₁ : OpenPartialHomeomorph H₀ W₀), he₁, rfl⟩
      ⟨(e₂ : OpenPartialHomeomorph H₀ W₀), he₂, rfl⟩
    have h12 := instManifoldH₀.compatible he₁ he₂
    change ContDiffOn ℝ ∞ (hLift ∘ (((e₁.transHomeomorph hLift.symm).symm ≫ₕ
        (e₂.transHomeomorph hLift.symm) : OpenPartialHomeomorph H_lift H_lift) :
          H_lift → H_lift) ∘ hLift.symm)
      (hLift.symm ⁻¹' ((e₁.transHomeomorph hLift.symm).symm ≫ₕ
        (e₂.transHomeomorph hLift.symm)).source ∩ range hLift) ∧
      ContDiffOn ℝ ∞ (hLift ∘ (((e₁.transHomeomorph hLift.symm).symm ≫ₕ
        (e₂.transHomeomorph hLift.symm) : OpenPartialHomeomorph H_lift H_lift).symm :
          H_lift → H_lift) ∘ hLift.symm)
      (hLift.symm ⁻¹' ((e₁.transHomeomorph hLift.symm).symm ≫ₕ
        (e₂.transHomeomorph hLift.symm)).target ∩ range hLift)
    change ContDiffOn ℝ ∞ (id ∘
        ((e₁.symm ≫ₕ e₂ : OpenPartialHomeomorph W₀ W₀) : W₀ → W₀) ∘ id)
      (id ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ range id) ∧
      ContDiffOn ℝ ∞ (id ∘
        ((e₁.symm ≫ₕ e₂ : OpenPartialHomeomorph W₀ W₀).symm : W₀ → W₀) ∘ id)
      (id ⁻¹' (e₁.symm ≫ₕ e₂).target ∩ range id) at h12
    convert h12 using 2 <;> ext w <;> simp
  have hext : ∀ x : H₀,
      extChartAt I_W₀ x = extChartAt (M := H₀) 𝓘(ℝ, ↥W₀) x := fun x ↦ by
    let _ : ChartedSpace H_lift H₀ := instChartedH₀_lift
    have hch : chartAt H_lift x = (instChartedH₀.chartAt x).transHomeomorph hLift.symm := rfl
    refine PartialEquiv.ext (fun y ↦ ?_) (fun w ↦ ?_)
      (by ext z; simp [extChartAt, OpenPartialHomeomorph.extend, hch])
    · dsimp only [extChartAt, OpenPartialHomeomorph.extend, I_W₀]
      rw [hch]; simp [hLift.apply_symm_apply]
    · dsimp only [extChartAt, OpenPartialHomeomorph.extend, I_W₀]; rw [hch]; simp
  have _ : BoundarylessManifold I_W₀ H₀ := inferInstance
  let d : ImmersedLieSubgroupData I (MonoidHom.range ι) :=
    { X := H₀, group := inferInstance, topologicalSpace := inferInstance
      E' := W₀, normedAddCommGroup := inferInstance, normedSpace := inferInstance
      finiteDimensional := inferInstance, H' := H_lift, modelTopology := inferInstance
      I' := I_W₀, chartedSpace := instChartedH₀_lift
      lieGroup :=
        { contMDiff_mul := by
            have hm := instLieGroupH₀.contMDiff_mul; rw [contMDiff_iff] at hm ⊢
            simpa only [extChartAt_prod, hext, hrange_I_W₀, ModelWithCorners.range_prod,
              modelWithCornersSelf_coe, range_id] using hm
          contMDiff_inv := by
            have hi := instLieGroupH₀.contMDiff_inv; rw [contMDiff_iff] at hi ⊢
            simpa only [hext, hrange_I_W₀, modelWithCornersSelf_coe, range_id] using hi }
      connectedSpace := instConnectedH₀, toHom := ι, injective := hι_inj, range_eq := rfl
      isImmersion := by
        refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun x ↦ ?_
        let hF := (hι_imm.isImmersionAt x).isImmersionAtOfComplement_complement
        let dom' : OpenPartialHomeomorph H₀ H_lift := hF.domChart.transHomeomorph hLift.symm
        have hext_tgt : ∀ b : H_lift, extChartAt (M := H_lift) I_W₀ b = I_W₀.toPartialEquiv :=
          fun _ ↦ PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
            (by ext z; simp [extChartAt, OpenPartialHomeomorph.extend])
        have hdom_on := contMDiffOn_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas
        have hdom_symm_on := contMDiffOn_symm_of_mem_maximalAtlas hF.domChart_mem_maximalAtlas
        have hdom'_atlas : dom' ∈ IsManifold.maximalAtlas I_W₀ ∞ H₀ := by
          refine dom'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
          · rw [contMDiffOn_iff] at hdom_on ⊢
            refine ⟨hLift.symm.continuous.comp_continuousOn hF.domChart.continuousOn, fun a b ↦ ?_⟩
            rw [hext a, hext_tgt b]
            have hfun : (↑I_W₀.toPartialEquiv ∘ ⇑dom' ∘ ↑(extChartAt 𝓘(ℝ, W₀) a).symm) =
                (↑(extChartAt 𝓘(ℝ, W₀) (hLift b)) ∘ ⇑hF.domChart ∘
                  ↑(extChartAt 𝓘(ℝ, W₀) a).symm) := by
              funext u; simp [dom', I_W₀, hLift.apply_symm_apply]
            have hset : (extChartAt 𝓘(ℝ, W₀) a).target ∩ (extChartAt 𝓘(ℝ, W₀) a).symm ⁻¹'
                (dom'.source ∩ ⇑dom' ⁻¹' I_W₀.toPartialEquiv.source) =
                (extChartAt 𝓘(ℝ, W₀) a).target ∩ (extChartAt 𝓘(ℝ, W₀) a).symm ⁻¹'
                  (hF.domChart.source ∩ ⇑hF.domChart ⁻¹'
                    (extChartAt 𝓘(ℝ, W₀) (hLift b)).source) := by
              ext u; simp [dom', I_W₀]
            rw [hfun, hset]; exact hdom_on.2 a (hLift b)
          · rw [contMDiffOn_iff] at hdom_symm_on ⊢
            refine ⟨hF.domChart.symm.continuousOn.comp hLift.continuous.continuousOn
              (fun _ hy ↦ hy), fun a b ↦ ?_⟩
            rw [hext b, hext_tgt a]
            have hfun : (↑(extChartAt 𝓘(ℝ, W₀) b) ∘ ⇑dom'.symm ∘ ↑I_W₀.toPartialEquiv.symm) =
                (↑(extChartAt 𝓘(ℝ, W₀) b) ∘ ⇑hF.domChart.symm ∘
                  ↑(extChartAt 𝓘(ℝ, W₀) (hLift a)).symm) := by
              funext u; simp [dom', I_W₀]
            have hset : I_W₀.toPartialEquiv.target ∩ I_W₀.toPartialEquiv.symm ⁻¹'
                (dom'.target ∩ ⇑dom'.symm ⁻¹' (extChartAt 𝓘(ℝ, W₀) b).source) =
                (extChartAt 𝓘(ℝ, W₀) (hLift a)).target ∩ (extChartAt 𝓘(ℝ, W₀) (hLift a)).symm ⁻¹'
                  (hF.domChart.target ∩ ⇑hF.domChart.symm ⁻¹' (extChartAt 𝓘(ℝ, W₀) b).source) := by
              ext u; simp [dom', I_W₀, hLift.apply_symm_apply]
            rw [hfun, hset]; exact hdom_symm_on.2 (hLift a) b
        refine (IsImmersionAtOfComplement.mk_of_charts hF.equiv dom' hF.codChart
          hF.mem_domChart_source hF.mem_codChart_source hdom'_atlas
          hF.codChart_mem_maximalAtlas hF.source_subset_preimage_source fun u hu ↦ ?_).isImmersionAt
        have hu' : u ∈ (hF.domChart.extend 𝓘(ℝ, W₀)).target := by
          simpa [dom', OpenPartialHomeomorph.extend_target, hrange_I_W₀, I_W₀,
            hLift.apply_symm_apply] using hu
        have hwr := hF.writtenInCharts hu'
        have hsymm_eq : (dom'.extend I_W₀).symm u = (hF.domChart.extend 𝓘(ℝ, W₀)).symm u := by
          simp [dom', I_W₀, hLift.apply_symm_apply]
        dsimp only [Function.comp_def] at hwr ⊢; rwa [hsymm_eq] }
  let _ : T2Space d.X := ‹T2Space H₀›
  let _ : LieGroup d.I' ∞ d.X := d.lieGroup
  refine ⟨d, fun φ1 ↦ ?_, ?_⟩
  · obtain ⟨Yd, hYd⟩ := oneParameterSubgroup_surjective (I := d.I') (G := d.X) φ1
    exact ⟨Yd, fun s ↦ by rw [← oneParameterSubgroup_apply, hYd]⟩
  · exact (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := d.I') (G := d.X)).toLinearEquiv.finrank_eq

/-- Constructs the connected integral leaf manifold `H₀` immersed in `G` tangent to `𝔥`,
equipped with its group structure, continuous left translations, and local exponential map
`expW₀ : W₀ → H₀` smooth at `0`. -/
private theorem exists_integralLeafSubgroup_of_lieSubalgebra
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (h𝔥 : 𝔥 ≠ ⊥) :
    ∃ (W₀ : Submodule ℝ E) (H₀ : Type u_G) (_ : TopologicalSpace H₀) (_ : Group H₀)
      (_ : ChartedSpace W₀ H₀) (_ : IsManifold 𝓘(ℝ, W₀) ∞ H₀)
      (_ : ConnectedSpace H₀) (ι : H₀ →* G),
      Function.Injective ι ∧ IsImmersion 𝓘(ℝ, W₀) I ∞ ι ∧
      Module.finrank ℝ 𝔥 = Module.finrank ℝ W₀ ∧
      (∀ a : H₀, Continuous fun x : H₀ ↦ a * x) ∧
      ∃ (ψ : W₀ ≃ₗ[ℝ] 𝔥) (expW₀ : W₀ → H₀),
        (∀ w : W₀, ι (expW₀ w) = lieExp (ψ w).val) ∧
        ContMDiffAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ expW₀ 0 := by
  let e₁ := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
  let S : LieSubalgebra ℝ (GroupLieAlgebra I G) := 𝔥.map e₁.toLieHom
  let D : ∀ g : G, Submodule ℝ (TangentSpace I g) := mulInvariantDistribution S.toSubmodule
  have hD_smooth :
      IsContMDiffDistribution I ((⊤ : ℕ∞) : ℕ∞ω) (Module.finrank ℝ S.toSubmodule) D := by
    simpa using isContMDiffDistribution_mulInvariantDistribution
      (m := ((⊤ : ℕ∞) : ℕ∞ω)) (n := ∞) (by simp)
  have hD_inv : IsInvolutiveDistribution I D :=
    isInvolutiveDistribution_mulInvariantDistribution fun v hv w hw ↦ S.lie_mem hv hw
  obtain ⟨e₀, W₀, he₀, hx₀, hW₀, hflat⟩ :=
    hD_inv.exists_flatChart (m := (⊤ : ℕ∞)) le_top (n := ∞) (by simp) hD_smooth
      (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
  let Φ₀ : PartialDiffeomorph I 𝓘(ℝ, E) G E (⊤ : ℕ∞) :=
    { toPartialEquiv := (e₀.trans I.interiorChart).toPartialEquiv
      open_source := (e₀.trans I.interiorChart).open_source
      open_target := (e₀.trans I.interiorChart).open_target
      contMDiffOn_toFun := by
        have h1 : ContMDiffOn I 𝓘(ℝ, E) (⊤ : ℕ∞) (↑(e₀.extend I)) e₀.source :=
          e₀.contMDiffOn_extend he₀
        rw [OpenPartialHomeomorph.extend_coe] at h1
        refine (h1.mono inter_subset_left).congr fun y _ ↦ ?_
        exact congrFun (ModelWithCorners.interiorChart_coe (I := I)) (e₀ y)
      contMDiffOn_invFun := by
        have h2 : ContMDiffOn 𝓘(ℝ, E) I (⊤ : ℕ∞) (↑(e₀.extend I).symm) (↑I '' e₀.target) :=
          contMDiffOn_extend_symm he₀
        rw [OpenPartialHomeomorph.extend_coe_symm] at h2
        rw [OpenPartialHomeomorph.trans_target]
        refine (h2.mono ?_).congr fun z _ ↦ ?_
        · rintro z ⟨hz1, hz2⟩
          rw [ModelWithCorners.interiorChart_target] at hz1
          rw [ModelWithCorners.interiorChart_coe_symm] at hz2
          exact ⟨I.symm z, hz2, I.right_inv (interior_subset hz1)⟩
        · exact congrArg e₀.symm (congrFun (ModelWithCorners.interiorChart_coe_symm (I := I)) z) }
  have hΦ₀_coe : (Φ₀.toPartialEquiv : G → E) = I ∘ e₀ := by
    funext y; exact congrFun (ModelWithCorners.interiorChart_coe (I := I)) (e₀ y)
  have hΦ₀_flat : ∀ y ∈ Φ₀.source, (D y).map (mfderiv I 𝓘(ℝ, E) Φ₀ y).toLinearMap = W₀ := by
    intro y hy; rw [hΦ₀_coe]; exact hflat y hy.1
  have h1Φ₀ : (1 : G) ∈ Φ₀.source := by
    refine ⟨hx₀, ?_⟩
    have he₀_loc : IsLocalDiffeomorphAt I I ∞ e₀ 1 :=
      e₀.isLocalDiffeomorphAt_of_mem_maximalAtlas he₀ hx₀
    have h_int_H : I.IsInteriorPoint (e₀ 1) :=
      (he₀_loc.isInteriorPoint_iff (by simp)).mp
        (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
    rw [ModelWithCorners.interiorChart_source, mem_preimage]
    simpa [ModelWithCorners.IsInteriorPoint] using h_int_H
  let p₀ : W₀ → E := fun w ↦ Φ₀ 1 + (w : E)
  have hp₀ : ContMDiff 𝓘(ℝ, W₀) 𝓘(ℝ, E) (⊤ : ℕ∞) p₀ :=
    (contDiff_const.add W₀.subtypeL.contDiff).contMDiff
  let U₀ : TopologicalSpace.Opens W₀ := ⟨p₀ ⁻¹' Φ₀.target, Φ₀.open_target.preimage hp₀.continuous⟩
  have h0_U₀ : (0 : W₀) ∈ U₀ := by simpa [U₀, p₀] using Φ₀.map_source h1Φ₀
  let u₀ : U₀ := ⟨0, h0_U₀⟩
  let f₀ : U₀ → G := fun w ↦ Φ₀.symm (p₀ w)
  have hf₀_smooth : ContMDiff 𝓘(ℝ, W₀) I (⊤ : ℕ∞) f₀ :=
    Φ₀.symm.contMDiffOn.comp_contMDiff (hp₀.comp contMDiff_subtypeVal) fun w ↦ w.property
  have hf₀_src_pt (w : U₀) : f₀ w ∈ Φ₀.source := Φ₀.map_target w.property
  have hcomp₀ : (Φ₀ ∘ f₀ : U₀ → E) = p₀ ∘ (Subtype.val : U₀ → W₀) :=
      funext fun w ↦ Φ₀.right_inv w.property
  have hdpm₀ (w : W₀) : mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, E) p₀ w = W₀.subtypeL := by
    ext v
    have hp₀_eq : p₀ = fun x : W₀ ↦ Φ₀ 1 + W₀.subtypeL x := rfl
    apply (NormedSpace.fromTangentSpace (p₀ w)).injective
    rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mvfderiv_eq_fderiv, hp₀_eq,
      (W₀.subtypeL.hasFDerivAt.const_add (Φ₀ 1)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_apply]; rfl
  have hsub_inv (w : U₀) :
      (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) (Subtype.val : U₀ → W₀) w).IsInvertible :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, W₀)) (n := (⊤ : ℕ∞))
      w).isInvertible_mfderiv (by simp)
  have hchain₀ (w : U₀) :
      (mfderiv I 𝓘(ℝ, E) Φ₀ (f₀ w)).comp (mfderiv 𝓘(ℝ, W₀) I f₀ w) =
        W₀.subtypeL.comp (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) (Subtype.val : U₀ → W₀) w) := by
    rw [← mfderiv_comp w (Φ₀.mdifferentiableAt (by simp) (hf₀_src_pt w))
      ((hf₀_smooth w).mdifferentiableAt (by simp)), hcomp₀,
      mfderiv_comp w ((hp₀ w.val).mdifferentiableAt (by simp))
        ((contMDiff_subtypeVal (I := 𝓘(ℝ, W₀)) (n := (⊤ : ℕ∞)) w).mdifferentiableAt (by simp)),
      hdpm₀]; rfl
  have hf₀_u₀ : f₀ u₀ = 1 := by
    simpa only [f₀, p₀, u₀, ZeroMemClass.coe_zero, add_zero, PartialDiffeomorph.symm_toPartialEquiv]
      using Φ₀.left_inv h1Φ₀
  have hf₀_emb : Topology.IsEmbedding f₀ := by
    have hpEmb : Topology.IsEmbedding p₀ :=
      (Homeomorph.addLeft (Φ₀ 1)).isEmbedding.comp Topology.IsEmbedding.subtypeVal
    let q : U₀ → Φ₀.target := fun w ↦ ⟨p₀ w, w.property⟩
    have hq : Topology.IsEmbedding q :=
      Topology.IsEmbedding.codRestrict (hpEmb.comp Topology.IsEmbedding.subtypeVal)
        (Φ₀.target) fun w ↦ w.property
    exact Φ₀.symm.toOpenPartialHomeomorph.toPartialHomeomorph.isEmbedding_restrict.comp hq
  have hf₀_slice : IsSliceChart Φ₀.toOpenPartialHomeomorph (range fun w : W₀ ↦ Φ₀ 1 + (w : E))
      (range f₀) := by
    apply isSliceChart_iff.mpr; intro y hy; constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      simpa only [f₀, p₀, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
        PartialDiffeomorph.symm_toPartialEquiv] using (Φ₀.right_inv w.property).symm
    · rintro ⟨w, hw⟩
      have hw' : p₀ w = Φ₀ y := by
        simpa only [p₀, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using hw
      refine ⟨⟨w, Set.mem_preimage.mpr (hw'.symm ▸ Φ₀.map_source hy)⟩, ?_⟩
      simpa only [f₀, hw', PartialDiffeomorph.symm_toPartialEquiv] using Φ₀.left_inv hy
  have hf₀_imm : Manifold.IsImmersion 𝓘(ℝ, W₀) I (⊤ : ℕ∞) f₀ := by
    obtain ⟨X_ne, hX_mem, hX_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h ↦ h𝔥 (LieSubalgebra.toSubmodule_injective h) : 𝔥.toSubmodule ≠ ⊥)
    let _ : Nontrivial W₀ := (Module.finrank_pos_iff (R := ℝ)).mp (hW₀.symm ▸
      Module.finrank_pos_iff.mpr ⟨⟨⟨e₁ X_ne, ⟨X_ne, hX_mem, rfl⟩⟩, 0,
        fun h ↦ hX_nz (e₁.injective (by simpa using congrArg Subtype.val h))⟩⟩)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W₀)
    have hv₀E : (v₀ : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
    obtain ⟨z₀₀, hz₀₀⟩ := I.nonempty_interior
    have hne_z₀ : ∃ z₀ ∈ interior (range I), z₀ ≠ (0 : E) := by
      by_cases hz : z₀₀ = 0
      · subst hz
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz₀₀
        let c₀ : ℝ := r / (2 * ‖(v₀ : E)‖)
        have hc₀_pos : 0 < c₀ := div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hv₀E))
        refine ⟨c₀ • (v₀ : E), hr_sub ?_, fun hy0 ↦ ?_⟩
        · simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos hc₀_pos, c₀]
          rw [div_mul_eq_div_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀E)]; linarith
        · exact (smul_eq_zero.mp hy0).elim (fun h ↦ hc₀_pos.ne' h) hv₀E
      · exact ⟨z₀₀, hz₀₀, hz⟩
    obtain ⟨z₀, hz₀_int, hz₀_ne⟩ := hne_z₀
    let Lv := Submodule.span ℝ ({(v₀ : E)} : Set E)
    let Lz := Submodule.span ℝ ({z₀} : Set E)
    obtain ⟨Cv, hCv⟩ := Lv.exists_isCompl; obtain ⟨Cz, hCz⟩ := Lz.exists_isCompl
    have hfinC : Module.finrank ℝ Cv = Module.finrank ℝ Cz := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Lv Cv
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq Lz Cz
      rw [hCv.sup_eq_top, hCv.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        finrank_span_singleton hv₀E] at h1
      rw [hCz.sup_eq_top, hCz.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        finrank_span_singleton hz₀_ne] at h2; omega
    let eL : Lv ≃ₗ[ℝ] Lz := (LinearEquiv.toSpanNonzeroSingleton ℝ E (v₀ : E) hv₀E).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton ℝ E z₀ hz₀_ne)
    let T_lin : E ≃L[ℝ] E :=
      (((Lv.prodEquivOfIsCompl Cv hCv).symm.trans
        (eL.prodCongr (LinearEquiv.ofFinrankEq Cv Cz hfinC))).trans
        (Lz.prodEquivOfIsCompl Cz hCz)).toContinuousLinearEquiv
    have hTv₀ : T_lin (v₀ : E) = z₀ := by
      have h1 : (Lv.prodEquivOfIsCompl Cv hCv).symm (v₀ : E) =
          (⟨(v₀ : E), Submodule.mem_span_singleton_self _⟩, 0) :=
        (Lv.prodEquivOfIsCompl Cv hCv).symm_apply_eq.mpr (by simp)
      have h1v : (LinearEquiv.toSpanNonzeroSingleton ℝ E (v₀ : E) hv₀E).symm
          ⟨(v₀ : E), Submodule.mem_span_singleton_self _⟩ = 1 :=
        (LinearEquiv.toSpanNonzeroSingleton ℝ E (v₀ : E) hv₀E).symm_apply_eq.mpr
          (LinearEquiv.toSpanNonzeroSingleton_one ℝ E (v₀ : E) hv₀E).symm
      have h2 : eL ⟨(v₀ : E), Submodule.mem_span_singleton_self _⟩ =
          ⟨z₀, Submodule.mem_span_singleton_self _⟩ := by
        change (LinearEquiv.toSpanNonzeroSingleton ℝ E z₀ hz₀_ne)
          ((LinearEquiv.toSpanNonzeroSingleton ℝ E (v₀ : E) hv₀E).symm _) = _
        rw [h1v]; exact LinearEquiv.toSpanNonzeroSingleton_one ℝ E z₀ hz₀_ne
      change (Lz.prodEquivOfIsCompl Cz hCz) ((eL.prodCongr (LinearEquiv.ofFinrankEq Cv Cz hfinC))
        ((Lv.prodEquivOfIsCompl Cv hCv).symm (v₀ : E))) = z₀
      rw [h1, LinearEquiv.prodCongr_apply, map_zero, h2]; simp
    obtain ⟨W₀_c, hcompl⟩ := W₀.exists_isCompl
    let equiv_f₀ : (W₀ × W₀_c) ≃L[ℝ] E :=
      (W₀.prodEquivOfIsCompl W₀_c hcompl).toContinuousLinearEquiv.trans T_lin
    refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun w₀ ↦ ?_
    let σ_homeo : E ≃ₜ E :=
      { toFun := fun y ↦ T_lin (y - p₀ w₀.val) + z₀, invFun :=
          fun y ↦ T_lin.symm (y - z₀) + p₀ w₀.val
        left_inv := fun y ↦ by simp, right_inv := fun y ↦ by simp
        continuous_toFun := (T_lin.continuous.comp (continuous_id.sub continuous_const)).add
          continuous_const
        continuous_invFun := (T_lin.symm.continuous.comp (continuous_id.sub continuous_const)).add
          continuous_const }
    have hσ_atlas : σ_homeo.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) E :=
      σ_homeo.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
        ((T_lin.contDiff.comp (contDiff_id.sub contDiff_const)).add
          contDiff_const).contMDiff.contMDiffOn
        ((T_lin.symm.contDiff.comp (contDiff_id.sub contDiff_const)).add
          contDiff_const).contMDiff.contMDiffOn
    let ψ : OpenPartialHomeomorph G H :=
      (Φ₀.toOpenPartialHomeomorph.trans σ_homeo.toOpenPartialHomeomorph).trans I.interiorChart.symm
    have hψ_atlas : ψ ∈ IsManifold.maximalAtlas I (⊤ : ℕ∞) G :=
      Φ₀.trans_trans_interiorChart_symm_mem_maximalAtlas hσ_atlas
    have hψ_src_mem : f₀ w₀ ∈ ψ.source := by
      refine ⟨⟨hf₀_src_pt w₀, mem_univ _⟩, ?_⟩
      rw [OpenPartialHomeomorph.symm_source, ModelWithCorners.interiorChart_target, mem_preimage]
      have hr₀ : Φ₀.toOpenPartialHomeomorph (Φ₀.symm.toPartialEquiv (p₀ w₀.val)) = p₀ w₀.val :=
        Φ₀.right_inv w₀.property
      simp only [f₀, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_apply, hr₀]
      simpa [σ_homeo] using hz₀_int
    let S_sub : Set U₀ := f₀ ⁻¹' ψ.source
    have hS_open : IsOpen S_sub := ψ.open_source.preimage hf₀_smooth.continuous
    let T_add : W₀ ≃ₜ W₀ := (Homeomorph.subRight w₀.val).trans (Homeomorph.addRight v₀)
    let domChart : OpenPartialHomeomorph U₀ W₀ :=
      ((OpenPartialHomeomorph.ofSet S_sub hS_open).trans
        (U₀.openPartialHomeomorphSubtypeCoe ⟨w₀⟩)).transHomeomorph T_add
    have hdom_src : domChart.source = S_sub := by ext w; simp [domChart]
    have hdom_atlas : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, W₀) (⊤ : ℕ∞) U₀ := by
      rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
      refine ⟨((contMDiff_subtypeVal.sub contMDiff_const).add contMDiff_const).contMDiffOn, ?_⟩
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff]
      refine ContMDiffOn.congr (f := fun u : W₀ ↦ u - v₀ + w₀.val)
        ((contDiff_id.sub contDiff_const).add contDiff_const).contMDiff.contMDiffOn
        fun u hu ↦ ?_
      exact ((U₀.openPartialHomeomorphSubtypeCoe ⟨w₀⟩).right_inv hu.1).trans
        (by simp [T_add, sub_eq_add_neg]; rfl)
    refine (IsImmersionAtOfComplement.mk_of_charts equiv_f₀ domChart ψ
      (hdom_src.symm ▸ hψ_src_mem) hψ_src_mem hdom_atlas hψ_atlas
      (by rw [hdom_src]) fun u hu ↦ ?_).isImmersionAt
    let w : U₀ := (domChart.extend 𝓘(ℝ, W₀)).symm u
    have hw_src : w ∈ domChart.source := by
      have hmt := (domChart.extend 𝓘(ℝ, W₀)).map_target hu
      rwa [OpenPartialHomeomorph.extend_source] at hmt
    have hdw : domChart w = u := by
      simpa [w, OpenPartialHomeomorph.extend_coe] using (domChart.extend 𝓘(ℝ, W₀)).right_inv hu
    have hw_eq : w.val - w₀.val + v₀ = u := by simpa [domChart, T_add] using hdw
    have hψ_val : ψ.extend I (f₀ w) = σ_homeo (Φ₀.toPartialEquiv (f₀ w)) := by
      have hfw_src : f₀ w ∈ ψ.source := by change w ∈ S_sub; rwa [← hdom_src]
      have h2 := hfw_src.2
      rw [OpenPartialHomeomorph.symm_source, ModelWithCorners.interiorChart_target,
        mem_preimage] at h2
      change I (I.interiorChart.symm (σ_homeo (Φ₀.toPartialEquiv (f₀ w)))) = _
      rw [congrFun (ModelWithCorners.interiorChart_coe_symm (I := I)) _]
      exact I.right_inv (interior_subset h2)
    have hrw : Φ₀.toPartialEquiv (Φ₀.symm.toPartialEquiv (p₀ w.val)) = p₀ w.val :=
        Φ₀.right_inv w.property
    dsimp only [Function.comp_def]; change ψ.extend I (f₀ w) = equiv_f₀ (u, 0)
    rw [hψ_val]; dsimp only [f₀]; rw [hrw]
    calc σ_homeo (p₀ w.val)
        = T_lin ((w.val - w₀.val : W₀) : E) + z₀ := by simp [σ_homeo, p₀]
      _ = T_lin ((w.val - w₀.val + v₀ : W₀) : E) := by
          rw [← hTv₀, ← map_add]; exact congrArg T_lin (by simp)
      _ = T_lin (u : E) := by rw [hw_eq]
      _ = equiv_f₀ (u, 0) := by change T_lin (u : E) = T_lin ((u : E) + (0 : E)); rw [add_zero]
  have hf₀_int : IsIntegralManifold 𝓘(ℝ, W₀) (⊤ : ℕ∞) D f₀ := by
    rw [isIntegralManifold_iff]
    refine ⟨⟨u₀⟩, hf₀_imm, fun w ↦ ?_⟩
    apply Submodule.map_injective_of_injective
      ((Φ₀.isLocalDiffeomorphAt I 𝓘(ℝ, E) (⊤ : ℕ∞) (hf₀_src_pt w)).isInvertible_mfderiv
        (by simp)).injective
    rw [hΦ₀_flat _ (hf₀_src_pt w), ← LinearMap.range_comp]
    ext v; simp only [LinearMap.mem_range]; constructor
    · rintro ⟨u, rfl⟩
      have h1 := congrArg (fun T ↦ T u) (hchain₀ w)
      rw [ContinuousLinearMap.comp_apply] at h1
      change (mfderiv I 𝓘(ℝ, E) Φ₀ (f₀ w)) ((mfderiv 𝓘(ℝ, W₀) I f₀ w) u) ∈ W₀
      rw [h1]; exact (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) Subtype.val w u).property
    · intro hv
      obtain ⟨u, hu⟩ := (hsub_inv w).surjective ⟨v, hv⟩
      refine ⟨u, ?_⟩
      have h1 := congrArg (fun T ↦ T u) (hchain₀ w)
      rw [ContinuousLinearMap.comp_apply] at h1
      change (mfderiv I 𝓘(ℝ, E) Φ₀ (f₀ w)) ((mfderiv 𝓘(ℝ, W₀) I f₀ w) u) = v
      rw [h1]; exact congrArg Subtype.val hu
  let f : G → U₀ → G := fun g w ↦ g * f₀ w
  have hf_inj : ∀ g : G, Function.Injective (f g) := fun g ↦
    (mul_right_injective g).comp hf₀_emb.injective
  have hf_cover : ∀ g : G, ∃ (i : G) (y : U₀), f i y = g := fun g ↦ ⟨g, u₀, by simp [f, hf₀_u₀]⟩
  have hf_int : ∀ g : G, IsIntegralManifold 𝓘(ℝ, W₀) (⊤ : ℕ∞) D (f g) := fun g ↦
    isIntegralManifold_mul_left hf₀_int g
  let t : TopologicalSpace G := ⨆ g : G, TopologicalSpace.coinduced (f g) inferInstance
  let _ : TopologicalSpace G := tG
  let G_t := WithTopology G t
  let instChartedGt : ChartedSpace W₀ G_t :=
    chartedSpaceOfIntegralManifolds hf_int le_top (r := ∞) (by simp) hD_inv hD_smooth
      hf_inj hf_cover
  have instManifoldGt : IsManifold 𝓘(ℝ, W₀) (⊤ : ℕ∞) G_t :=
    isManifold_chartedSpaceOfIntegralManifolds hf_int le_top (r := ∞) (by simp) hD_inv hD_smooth
      hf_inj hf_cover
  have instManifoldGtInf : IsManifold 𝓘(ℝ, W₀) ∞ G_t := by simpa using instManifoldGt
  have h_ofTop_int : IsIntegralManifold 𝓘(ℝ, W₀) (⊤ : ℕ∞) D (WithTopology.ofTopology (t := t)) :=
    isIntegralManifold_ofTopology hf_int le_top (by simp) hD_inv hD_smooth hf_inj hf_cover
  have h_ofTop_imm : Manifold.IsImmersion 𝓘(ℝ, W₀) I ∞ (WithTopology.ofTopology (t := t)) := by
    simpa using h_ofTop_int.isImmersion
  let φ : G → U₀ → G_t := fun g ↦ WithTopology.toTopology t ∘ f g
  have hφ_emb : ∀ g : G, IsOpenEmbedding (φ g) := fun g ↦
    isOpenEmbedding_integral_coinduced hf_int le_top (r := ∞) (by simp) hD_inv hD_smooth hf_inj g
  have hφ_loc : ∀ g : G, IsLocalDiffeomorph 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ (φ g) := fun g ↦ by
    simpa using isLocalDiffeomorph_chartedSpaceOfIntegralManifolds hf_int le_top (r := ∞)
      (by simp) hD_inv hD_smooth hf_inj hf_cover g
  let mulLeftGt : G → G_t → G_t := fun g x ↦
    WithTopology.toTopology t (g * WithTopology.ofTopology x)
  have hmulLeftGt_smooth : ∀ g : G, ContMDiff 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ (mulLeftGt g) := by
    intro g x
    obtain ⟨h, w, hw⟩ := hf_cover (WithTopology.ofTopology x)
    have hφw : φ h w = x := by simp [φ, hw]
    have hcomp : mulLeftGt g ∘ φ h = φ (g * h) := by funext u; simp [mulLeftGt, φ, f, mul_assoc]
    have hfe : IsLocalDiffeomorphAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ (mulLeftGt g ∘ φ h) w := by
      rw [hcomp]; exact hφ_loc (g * h) w
    have hloc_x : IsLocalDiffeomorphAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ (mulLeftGt g) x := by
      rw [← hφw]; exact hfe.of_comp_right (hφ_loc h w)
    exact hloc_x.contMDiffAt
  have hmulLeftGt_cont : ∀ g : G, Continuous (mulLeftGt g) := fun g ↦
    (hmulLeftGt_smooth g).continuous
  let eGt : G_t := WithTopology.toTopology t 1
  let H₀Set : Set G_t := connectedComponent eGt
  have instLocPathGt : LocallyPathConnectedSpace G_t :=
    ChartedSpace.locallyPathConnectedSpace W₀ G_t
  have instLocConnGt : LocallyConnectedSpace G_t := inferInstance
  have hH₀_open : IsOpen H₀Set := isOpen_connectedComponent
  have hH₀_conn : IsConnected H₀Set := isConnected_connectedComponent
  have hH₀_one : eGt ∈ H₀Set := mem_connectedComponent
  have hH₀_mul : ∀ x ∈ H₀Set, ∀ y ∈ H₀Set, mulLeftGt (WithTopology.ofTopology x) y ∈ H₀Set := by
    intro x hx y hy
    let gx := WithTopology.ofTopology x
    have hpre : IsPreconnected (mulLeftGt gx '' H₀Set) :=
      hH₀_conn.isPreconnected.image (mulLeftGt gx) (hmulLeftGt_cont gx).continuousOn
    have hx_mem : x ∈ mulLeftGt gx '' H₀Set := ⟨eGt, hH₀_one, by simp [mulLeftGt, gx, eGt]⟩
    have hx' : x ∈ connectedComponent eGt := hx
    have hsub := hpre.subset_connectedComponent hx_mem ⟨y, hy, rfl⟩
    rwa [← connectedComponent_eq hx'] at hsub
  have hH₀_inv : ∀ x ∈ H₀Set, WithTopology.toTopology t (WithTopology.ofTopology x)⁻¹ ∈ H₀Set := by
    intro x hx
    let gx := WithTopology.ofTopology x
    have hpre : IsPreconnected (mulLeftGt gx⁻¹ '' H₀Set) :=
      hH₀_conn.isPreconnected.image (mulLeftGt gx⁻¹) (hmulLeftGt_cont gx⁻¹).continuousOn
    have h1_mem : eGt ∈ mulLeftGt gx⁻¹ '' H₀Set := ⟨x, hx, by simp [mulLeftGt, gx, eGt]⟩
    have hres := hpre.subset_connectedComponent h1_mem ⟨eGt, hH₀_one, rfl⟩
    simpa [mulLeftGt, gx, eGt] using hres
  let H₀Opens : TopologicalSpace.Opens G_t := ⟨H₀Set, hH₀_open⟩
  let H₀ := H₀Opens
  let instGroupH₀ : Group H₀ :=
    { mul := fun x y ↦ ⟨mulLeftGt
        (WithTopology.ofTopology x.val) y.val, hH₀_mul x.val x.property y.val y.property⟩
      mul_assoc := fun a b c ↦ by
        apply Subtype.ext
        change mulLeftGt (WithTopology.ofTopology
          (mulLeftGt (WithTopology.ofTopology a.val) b.val)) c.val =
          mulLeftGt (WithTopology.ofTopology a.val) (mulLeftGt
              (WithTopology.ofTopology b.val) c.val)
        apply WithTopology.ofTopology_injective t; simp [mulLeftGt, mul_assoc]
      one := ⟨eGt, hH₀_one⟩
      one_mul := fun a ↦ by
        apply Subtype.ext
        change mulLeftGt (WithTopology.ofTopology eGt) a.val = a.val
        apply WithTopology.ofTopology_injective t; simp [mulLeftGt, eGt]
      mul_one := fun a ↦ by
        apply Subtype.ext
        change mulLeftGt (WithTopology.ofTopology a.val) eGt = a.val
        apply WithTopology.ofTopology_injective t; simp [mulLeftGt, eGt]
      inv := fun x ↦ ⟨WithTopology.toTopology t
          (WithTopology.ofTopology x.val)⁻¹, hH₀_inv x.val x.property⟩
      inv_mul_cancel := fun a ↦ by
        apply Subtype.ext
        change mulLeftGt (WithTopology.ofTopology
          (WithTopology.toTopology t (WithTopology.ofTopology a.val)⁻¹)) a.val = eGt
        apply WithTopology.ofTopology_injective t; simp [mulLeftGt, eGt] }
  let instChartedH₀ : ChartedSpace W₀ H₀ := Opens.instChartedSpace H₀Opens
  have instManifoldH₀ : IsManifold 𝓘(ℝ, W₀) ∞ H₀ := inferInstance
  have instConnectedH₀ : ConnectedSpace H₀ := isConnected_iff_connectedSpace.mp hH₀_conn
  let ι : H₀ →* G :=
    { toFun := fun x ↦ WithTopology.ofTopology x.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun _ _ hxy ↦
    Subtype.ext (WithTopology.ofTopology_injective t hxy)
  have hι_imm : Manifold.IsImmersion 𝓘(ℝ, W₀) I ∞ (ι : H₀ → G) :=
    TauCeti.isImmersion_comp_subtypeVal_iff.mpr fun x _ ↦ h_ofTop_imm.isImmersionAt x
  have hmul_left_H₀ : ∀ a : H₀, Continuous fun x : H₀ ↦ a * x := fun a ↦
    continuous_induced_rng.mpr ((hmulLeftGt_cont (ι a)).comp continuous_subtypeVal)
  have hexp_vel : ∀ (X : LeftInvariantDerivation I G) (hX : X ∈ 𝔥) (u : ℝ),
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ lieExp (s • X)) u (1 : ℝ) ∈ D (lieExp (u • X)) := by
    intro X hX u
    have hfun : mulInvariantIntegralCurve (e₁ X) 1 = fun s : ℝ ↦ lieExp (s • X) :=
      funext fun s ↦ by
        rw [lieExp_eq_mulInvariantExp, map_smul, mulInvariantExp_smul]; simp [e₁]
    have hc := isMIntegralCurve_mulInvariantIntegralCurve (I := I) (G := G) (e₁ X) 1 u
    rw [hfun] at hc
    dsimp only at hc
    have hvel : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ lieExp (s • X)) u (1 : ℝ) =
        mulInvariantVectorField (e₁ X) (lieExp (u • X)) := by
      rw [hc.mfderiv]
      change (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • mulInvariantVectorField (e₁ X) (lieExp (u • X)) = _
      rw [one_apply_eq_self, one_smul]
    rw [hvel]
    exact mulInvariantVectorField_mem_mulInvariantDistribution
      (Submodule.mem_map_of_mem hX) (lieExp (u • X))
  have hlift_at_zero : ∀ (P : Type u_E) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (g : P → G) (gGt : P → G_t), ContMDiff 𝓘(ℝ, P) I ∞ g →
      (∀ p, WithTopology.ofTopology (t := t) (gGt p) = g p) →
      (∀ᶠ p in 𝓝 (0 : P), g p ∈ range f₀) →
      ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, W₀) ∞ gGt 0 := by
    intro P _ _ g gGt hg_smooth hg_eq hg_f₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hg_f₀
    let ballOpens : TopologicalSpace.Opens P := ⟨Metric.ball (0 : P) r, Metric.isOpen_ball⟩
    have hex : ∀ p : ballOpens, ∃ w : U₀, f₀ w = g p.val := fun p ↦ hr_sub p.val p.property
    choose w hw using hex
    have hw_cont : Continuous w := hf₀_emb.continuous_iff.mpr
      (by rw [show f₀ ∘ w = g ∘ Subtype.val from funext hw]
          exact hg_smooth.continuous.comp continuous_subtypeVal)
    have hφw_eq : ∀ p : ballOpens, φ 1 (w p) = gGt p.val := fun p ↦
      WithTopology.ofTopology_injective t (by simp [φ, f, hw p, hg_eq])
    have hcomp_imm : ContMDiff 𝓘(ℝ, P) I ∞
        (WithTopology.ofTopology (t := t) ∘ (φ 1 ∘ w)) := by
      have h1 : WithTopology.ofTopology (t := t) ∘ (φ 1 ∘ w) = g ∘ Subtype.val :=
        funext fun p ↦ by dsimp only [Function.comp_def]; rw [hφw_eq p, hg_eq]
      rw [h1]; exact hg_smooth.comp contMDiff_subtypeVal
    let p0 : ballOpens := ⟨0, Metric.mem_ball_self hr_pos⟩
    have hmd_ball : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, W₀) ∞ (φ 1 ∘ w) p0 := by
      rw [ContMDiffAt.iff_comp_isImmersionAt (h_ofTop_imm.isImmersionAt _)]
      exact ⟨((hφ_emb 1).continuous.comp hw_cont).continuousAt, hcomp_imm p0⟩
    refine (hmd_ball.extend_subtypeVal gGt).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : P) hr_pos] with p hp
    have hspec := Subtype.val_injective.extend_apply (φ 1 ∘ w) gGt ⟨p, hp⟩
    simpa [hφw_eq ⟨p, hp⟩] using hspec.symm
  have hup_cd : ContDiff ℝ ∞ (ULift.up : ℝ → ULift.{u_E} ℝ) :=
    ({ toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := continuous_uliftUp } : ℝ →L[ℝ] ULift.{u_E} ℝ).contDiff
  have hdown_cd : ContDiff ℝ ∞ (ULift.down : ULift.{u_E} ℝ → ℝ) :=
    ({ toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := continuous_uliftDown } : ULift.{u_E} ℝ →L[ℝ] ℝ).contDiff
  have hexp_mem_H₀ : ∀ (X : LeftInvariantDerivation I G) (hX : X ∈ 𝔥),
      WithTopology.toTopology t (lieExp X) ∈ H₀Set := by
    intro X hX
    let γ : ℝ → G := fun s ↦ lieExp (s • X)
    let γGt : ℝ → G_t := fun s ↦ WithTopology.toTopology t (γ s)
    have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
      simpa only [γ, oneParameterSubgroup_apply] using contMDiff_oneParameterSubgroup (I := I) X
    have hγ_src : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ Φ₀.source := by
      refine hγ_smooth.continuous.continuousAt.preimage_mem_nhds ?_
      rw [show γ 0 = 1 by simp [γ]]; exact Φ₀.open_source.mem_nhds h1Φ₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hγ_src
    have hγGt_zero : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, W₀) ∞ γGt 0 := by
      have hlift_u : ContMDiffAt 𝓘(ℝ, ULift.{u_E} ℝ) 𝓘(ℝ, W₀) ∞
          (fun s : ULift.{u_E} ℝ ↦ γGt s.down) 0 := by
        refine hlift_at_zero (ULift.{u_E} ℝ) (fun s : ULift.{u_E} ℝ ↦ γ s.down)
          (fun s : ULift.{u_E} ℝ ↦ γGt s.down) (hγ_smooth.comp hdown_cd.contMDiff)
          (fun s : ULift.{u_E} ℝ ↦ WithTopology.ofTopology_toTopology t (γ s.down)) ?_
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ range f₀ := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with s hs
          exact mem_range_of_isSliceChart_of_velocity_mem hΦ₀_flat hf₀_slice hγ_smooth
            (by simp [γ]) hr_pos hr_sub (fun u _ ↦ hexp_vel X hX u) hs
        exact hdown_cd.continuous.continuousAt.preimage_mem_nhds hev
      exact hlift_u.comp 0 hup_cd.contMDiff.contMDiffAt
    have hγGt_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, W₀) ∞ γGt := by
      intro s₀
      have htrans : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, W₀) ∞
          (fun u : ℝ ↦ mulLeftGt (γ s₀) (γGt (u - s₀))) s₀ :=
        (hmulLeftGt_smooth (γ s₀)).contMDiffAt.comp s₀
          (hγGt_zero.comp_of_eq (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
            (sub_self s₀))
      refine htrans.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [mulLeftGt, γGt, γ, ← lieExp_add_smul]
    have hpre : IsPreconnected (range γGt) := isPreconnected_range hγGt_smooth.continuous
    simpa [γGt, γ] using hpre.subset_connectedComponent
      ⟨0, by simp [γGt, γ, eGt]⟩ ⟨1, rfl⟩
  let expH₀ : 𝔥 → H₀ :=
      fun X ↦ ⟨WithTopology.toTopology t (lieExp X.val), hexp_mem_H₀ X.val X.property⟩
  have hι_expH₀ : ∀ X : 𝔥, ι (expH₀ X) = lieExp X.val := fun _ ↦ rfl
  have hdim_eq : Module.finrank ℝ 𝔥 = Module.finrank ℝ W₀ := by
    rw [hW₀]; exact (e₁.toLinearEquiv.finrank_map_eq 𝔥.toSubmodule).symm
  let _ : FiniteDimensional ℝ 𝔥 := (inferInstance : FiniteDimensional ℝ 𝔥.toSubmodule)
  let ψ : W₀ ≃ₗ[ℝ] 𝔥 := LinearEquiv.ofFinrankEq W₀ 𝔥 hdim_eq.symm
  let expW₀ : W₀ → H₀ := fun w ↦ expH₀ (ψ w)
  have hι_expW₀ : ∀ w : W₀, ι (expW₀ w) = lieExp (ψ w).val := fun _ ↦ rfl
  let incW₀ : W₀ →L[ℝ] LeftInvariantDerivation I G :=
    (𝔥.subtype.comp ψ.toLinearMap).toContinuousLinearMap
  have hexpW₀_at_zero : ContMDiffAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ expW₀ 0 := by
    let F : W₀ → G := fun w ↦ lieExp (incW₀ w)
    have hF_smooth : ContMDiff 𝓘(ℝ, W₀) I ∞ F :=
      (contMDiff_lieExp (I := I) (G := G)).comp incW₀.contDiff.contMDiff
    have hF_src : ∀ᶠ w in 𝓝 (0 : W₀), F w ∈ Φ₀.source := by
      refine hF_smooth.continuous.continuousAt.preimage_mem_nhds ?_
      simpa [F] using Φ₀.open_source.mem_nhds h1Φ₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hF_src
    have hmd_gt : ContMDiffAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) ∞ (fun v : W₀ ↦ (expW₀ v).val) 0 := by
      refine hlift_at_zero W₀ F (fun v : W₀ ↦ (expW₀ v).val) hF_smooth
        (fun v ↦ WithTopology.ofTopology_toTopology t (F v)) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : W₀) (half_pos hr_pos)] with v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      let γ : ℝ → G := fun s ↦ lieExp (s • (ψ v).val)
      have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
        simpa only [γ, oneParameterSubgroup_apply] using
          contMDiff_oneParameterSubgroup (I := I) (ψ v).val
      have hγ_src : ∀ s ∈ Metric.ball (0 : ℝ) 2, γ s ∈ Φ₀.source := by
        intro s hs
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        have hγs : γ s = F (s • v) := by simp only [γ, F, incW₀, map_smul]; rfl
        rw [hγs]
        apply hr_sub
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
        calc |s| * ‖v‖ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg v)
          _ < 2 * (r / 2) := mul_lt_mul_of_pos_left hv zero_lt_two
          _ = r := mul_div_cancel₀ r two_ne_zero
      have h1_ball : (1 : ℝ) ∈ Metric.ball (0 : ℝ) 2 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg zero_le_one]; norm_num
      simpa [γ, F, incW₀] using mem_range_of_isSliceChart_of_velocity_mem hΦ₀_flat hf₀_slice
        hγ_smooth (by simp [γ]) zero_lt_two hγ_src (fun s _ ↦ hexp_vel (ψ v).val
            (ψ v).property s) h1_ball
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff]
    exact hmd_gt
  exact ⟨W₀, H₀, inferInstance, instGroupH₀, instChartedH₀, instManifoldH₀,
    instConnectedH₀, ι, hι_inj, hι_imm, hdim_eq, hmul_left_H₀, ψ, expW₀, hι_expW₀,
    hexpW₀_at_zero⟩

/-- Constructs the connected leaf Lie group `H₀` immersed in `G` tangent to `𝔥` along with the
one-parameter subgroups generated by elements of `𝔥`. -/
private theorem exists_subgroup_lieGroup_of_lieSubalgebra
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (h𝔥 : 𝔥 ≠ ⊥) :
    ∃ (W₀ : Submodule ℝ E) (H₀ : Type u_G) (_ : TopologicalSpace H₀) (_ : Group H₀)
      (_ : ChartedSpace W₀ H₀) (_ : LieGroup 𝓘(ℝ, W₀) ∞ H₀)
      (_ : ConnectedSpace H₀) (_ : T2Space H₀) (ι : H₀ →* G),
      Function.Injective ι ∧ IsImmersion 𝓘(ℝ, W₀) I ∞ ι ∧
      Module.finrank ℝ 𝔥 = Module.finrank ℝ W₀ ∧
      ∀ X ∈ 𝔥, ∃ φ1 : ContinuousMonoidHom (Multiplicative ℝ) H₀,
        ∀ s : ℝ, ι (φ1 (Multiplicative.ofAdd s)) = lieExp (s • X) := by
  obtain ⟨W₀, H₀, instTopH₀, instGroupH₀, instChartedH₀, instManifoldH₀, instConnectedH₀,
    ι, hι_inj, hι_imm, hdim_eq, hmul_left_H₀, ψ, expW₀, hι_expW₀, hexpW₀_at_zero⟩ :=
    exists_integralLeafSubgroup_of_lieSubalgebra 𝔥 h𝔥
  let expH₀ : 𝔥 → H₀ := fun X ↦ expW₀ (ψ.symm X)
  have hι_expH₀ : ∀ X : 𝔥, ι (expH₀ X) = lieExp X.val := fun X ↦ by simp [expH₀, hι_expW₀]
  have hexpW₀_zero_val : expW₀ 0 = 1 := by apply hι_inj; simp [hι_expW₀]
  let incW₀ : W₀ →L[ℝ] LeftInvariantDerivation I G :=
    (𝔥.subtype.comp ψ.toLinearMap).toContinuousLinearMap
  have hexpW₀_inj_mfderiv : Function.Injective (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) expW₀ 0) := by
    have hcomp : ι ∘ expW₀ = (lieExp (I := I) (G := G)) ∘ incW₀ := funext hι_expW₀
    have hchain : (mfderiv 𝓘(ℝ, W₀) I ι (expW₀ 0)).comp (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) expW₀ 0) =
        mfderiv 𝓘(ℝ, W₀) I ((lieExp (I := I) (G := G)) ∘ incW₀) 0 := by
      rw [← mfderiv_comp 0 (hι_imm.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (hexpW₀_at_zero.mdifferentiableAt (by simp)), hcomp]
    have hchain2 : mfderiv 𝓘(ℝ, W₀) I ((lieExp (I := I) (G := G)) ∘ incW₀) 0 =
        (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) 0).comp
          (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, LeftInvariantDerivation I G) incW₀ 0) := by
      have hc := mfderiv_comp 0
        ((contMDiff_lieExp (I := I) (G := G)).mdifferentiable (n := ∞) (by simp)).mdifferentiableAt
        (incW₀.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)).mdifferentiableAt
      rwa [map_zero] at hc
    intro u v huv
    have h1 := congrArg (mfderiv 𝓘(ℝ, W₀) I ι (expW₀ 0)) huv
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hchain, hchain2] at h1
    have hlie_inj : Function.Injective
        (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) 0) :=
      ((isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)).isInvertible_mfderiv
        (by simp)).injective
    have hinc_inj : Function.Injective
        (mfderiv 𝓘(ℝ, W₀) 𝓘(ℝ, LeftInvariantDerivation I G) incW₀ 0) := by
      rw [incW₀.hasMFDerivAt.mfderiv]
      exact Subtype.val_injective.comp ψ.injective
    exact hinc_inj (hlie_inj h1)
  have hexpW₀_loc : IsLocalDiffeomorphAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) 1 expW₀ 0 := by
    obtain ⟨U_exp, hU_exp_nhds, _, hU_exp_on⟩ :=
      hexpW₀_at_zero.contMDiffOn (m := 1) (by decide) (by simp)
    rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hU_exp_nhds
    obtain ⟨V_exp, hV_sub, hV_open, h0V⟩ := mem_nhds_iff.mp hU_exp_nhds
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (hU_exp_on.mono hV_sub) hV_open h0V
      (ModelWithCorners.isInteriorPoint_iff.mpr (by simp)) le_rfl hexpW₀_inj_mfderiv rfl
  let logW₀ : H₀ → W₀ := hexpW₀_loc.localInverse
  have hlogW₀_at_one : ContMDiffAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) 1 logW₀ 1 := by
    rw [← hexpW₀_zero_val]; exact hexpW₀_loc.localInverse_isLocalDiffeomorphAt.contMDiffAt
  have hlogW₀_one : logW₀ 1 = 0 := by
    rw [← hexpW₀_zero_val]
    exact hexpW₀_loc.localInverse_left_inv hexpW₀_loc.localInverse_mem_target
  have hexp_logW₀ : ∀ᶠ x in 𝓝 (1 : H₀), expW₀ (logW₀ x) = x := by
    have h1_src : (1 : H₀) ∈ hexpW₀_loc.localInverse.source := by
      rw [← hexpW₀_zero_val]; exact hexpW₀_loc.localInverse_mem_source
    filter_upwards [hexpW₀_loc.localInverse.open_source.mem_nhds h1_src] with x hx
    exact hexpW₀_loc.localInverse_right_inv hx
  have hinv_one : ContinuousAt (fun x : H₀ ↦ x⁻¹) 1 := by
    have hsmooth : ContMDiffAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) 1 (fun x : H₀ ↦ expW₀ (-logW₀ x)) 1 := by
      refine (hexpW₀_at_zero.of_le (by decide)).comp_of_eq
        (contDiff_neg.contMDiff.contMDiffAt.comp 1 hlogW₀_at_one) ?_
      simp [hlogW₀_one]
    refine hsmooth.continuousAt.congr ?_
    filter_upwards [hexp_logW₀] with x hx
    apply hι_inj
    have hneg : ι (expW₀ (-logW₀ x)) = (ι (expW₀ (logW₀ x)))⁻¹ := by simp [hι_expW₀, lieExp_neg]
    simpa [hx] using hneg
  have hmul_one : ContinuousAt (fun p : H₀ × H₀ ↦ p.1 * p.2) (1, 1) := by
    let _ : NormedAddCommGroup 𝔥 := (inferInstance : NormedAddCommGroup 𝔥.toSubmodule)
    let _ : NormedSpace ℝ 𝔥 := (inferInstance : NormedSpace ℝ 𝔥.toSubmodule)
    let bchW₀ : W₀ × W₀ → W₀ := fun p ↦ ψ.symm (LieAlgebra.bch (ψ p.1) (ψ p.2))
    let ψCLM : W₀ →L[ℝ] 𝔥 := ψ.toLinearMap.toContinuousLinearMap
    have hbch_smooth : ContMDiffAt (𝓘(ℝ, W₀).prod 𝓘(ℝ, W₀)) 𝓘(ℝ, W₀) 1 bchW₀ (0, 0) := by
      rw [contMDiffAt_iff]
      refine ⟨(LieAlgebra.analyticAt_bch_comp_zero ψ.symm).continuousAt, ?_⟩
      simpa [extChartAt_prod] using
        (LieAlgebra.analyticAt_bch_comp_zero ψ.symm).contDiffAt.contDiffWithinAt
    have hlog_pair : ContMDiffAt (𝓘(ℝ, W₀).prod 𝓘(ℝ, W₀)) (𝓘(ℝ, W₀).prod 𝓘(ℝ, W₀)) 1
        (fun p : H₀ × H₀ ↦ (logW₀ p.1, logW₀ p.2)) (1, 1) :=
      (hlogW₀_at_one.comp ((1 : H₀), (1 : H₀)) contMDiffAt_fst).prodMk
        (hlogW₀_at_one.comp ((1 : H₀), (1 : H₀)) contMDiffAt_snd)
    have hsmooth : ContMDiffAt (𝓘(ℝ, W₀).prod 𝓘(ℝ, W₀)) 𝓘(ℝ, W₀) 1
        (fun p : H₀ × H₀ ↦ expW₀ (bchW₀ (logW₀ p.1, logW₀ p.2))) (1, 1) := by
      refine (hexpW₀_at_zero.of_le (by decide)).comp_of_eq (hbch_smooth.comp_of_eq hlog_pair ?_) ?_
      · simp [hlogW₀_one]
      · simp [hlogW₀_one, bchW₀]
    refine hsmooth.continuousAt.congr ?_
    have hconv_nhds : ∀ᶠ q : 𝔥 × 𝔥 in 𝓝 (0, 0), LieAlgebra.BCHConverges q.1 q.2 :=
      LieAlgebra.eventually_bchConverges (L := 𝔥)
    have hlog_tendsto : Tendsto (fun p : H₀ × H₀ ↦ (ψ (logW₀ p.1), ψ (logW₀ p.2)))
        (𝓝 (1, 1)) (𝓝 (0, 0)) := by
      have h1 : Tendsto (fun p : H₀ × H₀ ↦ (logW₀ p.1, logW₀ p.2)) (𝓝 (1, 1)) (𝓝 (0, 0)) := by
        simpa [hlogW₀_one] using hlog_pair.continuousAt.tendsto
      have h2 : Tendsto (fun q : W₀ × W₀ ↦ (ψCLM q.1, ψCLM q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
        simpa using (((ψCLM.continuous.comp continuous_fst).prodMk
          (ψCLM.continuous.comp continuous_snd)).tendsto ((0 : W₀), (0 : W₀)))
      exact h2.comp h1
    filter_upwards [hexp_logW₀.prodMk_nhds hexp_logW₀, hlog_tendsto.eventually hconv_nhds] with
      p ⟨hp1, hp2⟩ hconv
    apply hι_inj
    have hconvG : LieAlgebra.BCHConverges (ψ (logW₀ p.1)).val (ψ (logW₀ p.2)).val :=
      hconv.map_lieHom_of_finiteDimensional 𝔥.incl
    have hbchG : (ψ (bchW₀ (logW₀ p.1, logW₀ p.2))).val =
        LieAlgebra.bch (ψ (logW₀ p.1)).val (ψ (logW₀ p.2)).val := by
      simp only [bchW₀, LinearEquiv.apply_symm_apply]
      exact LieHom.map_bch_of_finiteDimensional 𝔥.incl hconv
    calc ι (expW₀ (bchW₀ (logW₀ p.1, logW₀ p.2)))
        = lieExp (LieAlgebra.bch (ψ (logW₀ p.1)).val (ψ (logW₀ p.2)).val) := by
            simp [hι_expW₀, hbchG]
      _ = lieExp (ψ (logW₀ p.1)).val * lieExp (ψ (logW₀ p.2)).val :=
            hconvG.lieExp_mul_lieExp_eq_bch.symm
      _ = ι (expW₀ (logW₀ p.1)) * ι (expW₀ (logW₀ p.2)) := by simp [hι_expW₀]
      _ = ι (p.1 * p.2) := by rw [hp1, hp2, map_mul]
  have hconj_exp : ∀ X : 𝔥, Continuous fun y : H₀ ↦ expH₀ X * y * (expH₀ X)⁻¹ := by
    intro X
    let adjOp : W₀ →L[ℝ] W₀ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ ψ.symm ⟨Ad (I := I) (lieExp X.val) (ψ w).val,
            ad_lieExp_mem_of_mem X.property (ψ w).property⟩
          map_add' := fun u v ↦ by
            have h1 : (⟨Ad (I := I) (lieExp X.val) (ψ (u + v)).val,
                ad_lieExp_mem_of_mem X.property (ψ (u + v)).property⟩ : 𝔥) =
                ⟨Ad (I := I) (lieExp X.val) (ψ u).val, ad_lieExp_mem_of_mem X.property
                    (ψ u).property⟩ +
                ⟨Ad (I := I) (lieExp X.val) (ψ v).val, ad_lieExp_mem_of_mem X.property
                    (ψ v).property⟩ := by
              ext; simp [map_add]
            rw [h1, map_add]
          map_smul' := fun c u ↦ by
            have h1 : (⟨Ad (I := I) (lieExp X.val) (ψ (c • u)).val,
                ad_lieExp_mem_of_mem X.property (ψ (c • u)).property⟩ : 𝔥) =
                c • ⟨Ad (I := I) (lieExp X.val) (ψ u).val, ad_lieExp_mem_of_mem X.property
                    (ψ u).property⟩ := by
              ext; simp [map_smul]
            rw [h1, map_smul]; rfl }
    have hconj_one : ContinuousAt (fun y : H₀ ↦ expH₀ X * y * (expH₀ X)⁻¹) 1 := by
      have hsmooth : ContMDiffAt 𝓘(ℝ, W₀) 𝓘(ℝ, W₀) 1
          (fun y : H₀ ↦ expW₀ (adjOp (logW₀ y))) 1 := by
        refine (hexpW₀_at_zero.of_le (by decide)).comp_of_eq
          (adjOp.contDiff.contMDiff.contMDiffAt.comp 1 hlogW₀_at_one) ?_
        simp [hlogW₀_one]
      refine hsmooth.continuousAt.congr ?_
      filter_upwards [hexp_logW₀] with y hy
      apply hι_inj
      have hadj_apply : (ψ (adjOp (logW₀ y))).val = Ad (I :=
          I) (lieExp X.val) (ψ (logW₀ y)).val := by
        simp [adjOp]
      calc ι (expW₀ (adjOp (logW₀ y)))
          = lieExp (Ad (I := I) (lieExp X.val) (ψ (logW₀ y)).val) := by simp [hι_expW₀, hadj_apply]
        _ = lieExp X.val * lieExp (ψ (logW₀ y)).val * (lieExp X.val)⁻¹ :=
              (conj_lieExp (I := I) (lieExp X.val) (ψ (logW₀ y)).val).symm
        _ = ι (expH₀ X) * ι (expW₀ (logW₀ y)) * (ι (expH₀ X))⁻¹ := by simp [hι_expH₀, hι_expW₀]
        _ = ι (expH₀ X * y * (expH₀ X)⁻¹) := by rw [hy, map_mul, map_mul, map_inv]
    refine continuous_iff_continuousAt.mpr fun a ↦ ?_
    have hcomp : ContinuousAt
        (fun y : H₀ ↦ (expH₀ X * a * (expH₀ X)⁻¹) * (expH₀ X * (a⁻¹ * y) * (expH₀ X)⁻¹)) a := by
      refine (hmul_left_H₀ _).continuousAt.comp (hconj_one.comp_of_eq
        (hmul_left_H₀ a⁻¹).continuousAt (inv_mul_cancel a))
    refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    group
  have hrange_exp_nhds : range expH₀ ∈ 𝓝 (1 : H₀) := by
    have h1_src : (1 : H₀) ∈ hexpW₀_loc.localInverse.source := by
      rw [← hexpW₀_zero_val]; exact hexpW₀_loc.localInverse_mem_source
    refine Filter.mem_of_superset
      (hexpW₀_loc.localInverse.open_source.mem_nhds h1_src) fun x hx ↦ ?_
    refine ⟨ψ (logW₀ x), ?_⟩
    dsimp only [expH₀, logW₀]
    rw [LinearEquiv.symm_apply_apply]
    exact hexpW₀_loc.localInverse_right_inv hx
  have hrange_exp_symm : ∀ g ∈ range expH₀, g⁻¹ ∈ range expH₀ := by
    rintro _ ⟨X, rfl⟩
    exact ⟨-X, hι_inj (by simp [hι_expH₀, lieExp_neg])⟩
  have hconj_all : ∀ a : H₀, Continuous fun y : H₀ ↦ a * y * a⁻¹ :=
    forall_continuous_conj_of_mem_nhds_one hmul_left_H₀ hrange_exp_nhds hrange_exp_symm <| by
      rintro _ ⟨X, rfl⟩; exact hconj_exp X
  have instTopGroupH₀ : IsTopologicalGroup H₀ :=
    isTopologicalGroup_of_nhds_one hmul_left_H₀ hconj_all hmul_one hinv_one
  have instLieGroupH₀ : LieGroup 𝓘(ℝ, W₀) ∞ H₀ :=
    { contMDiff_mul := by
        intro p
        rw [ContMDiffAt.iff_comp_isImmersionAt (hι_imm.isImmersionAt _)]
        refine ⟨continuous_mul.continuousAt, ?_⟩
        rw [show (ι : H₀ → G) ∘ (fun q : H₀ × H₀ ↦ q.1 * q.2) =
          fun q : H₀ × H₀ ↦ ι q.1 * ι q.2 from funext fun q ↦ map_mul ι q.1 q.2]
        exact ((hι_imm.contMDiff.comp contMDiff_fst).mul
          (hι_imm.contMDiff.comp contMDiff_snd)) p
      contMDiff_inv := by
        intro a
        rw [ContMDiffAt.iff_comp_isImmersionAt (hι_imm.isImmersionAt _)]
        refine ⟨continuous_inv.continuousAt, ?_⟩
        rw [show (ι : H₀ → G) ∘ (fun x : H₀ ↦ x⁻¹) = fun x : H₀ ↦ (ι x)⁻¹ from
          funext fun x ↦ map_inv ι x]
        exact ((contMDiff_inv I ∞).comp hι_imm.contMDiff) a }
  refine ⟨W₀, H₀, instTopH₀, instGroupH₀, instChartedH₀, instLieGroupH₀,
    instConnectedH₀, (𝓘(ℝ, W₀)).t2Space_of_lieGroup ∞, ι, hι_inj, hι_imm, hdim_eq, ?_⟩
  intro X hX
  let φ1 : ContinuousMonoidHom (Multiplicative ℝ) H₀ :=
    { toFun := fun t ↦ expH₀ ⟨Multiplicative.toAdd t • X, 𝔥.smul_mem _ hX⟩
      map_one' := hι_inj (by simp [hι_expH₀])
      map_mul' := fun s t ↦
        hι_inj (by simp only [hι_expH₀, map_mul, toAdd_mul, lieExp_add_smul])
      continuous_toFun := by
        have hexp_curve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, W₀) ∞
            (fun s : ℝ ↦ expH₀ ⟨s • X, 𝔥.smul_mem _ hX⟩) := by
          intro s
          rw [ContMDiffAt.iff_comp_isImmersionAt (hι_imm.isImmersionAt _)]
          rw [show (ι : H₀ → G) ∘ (fun u : ℝ ↦ expH₀ ⟨u • X, 𝔥.smul_mem _ hX⟩) =
            fun u : ℝ ↦ lieExp (u • X) from funext fun u ↦ hι_expH₀ _]
          have hcont_at : ContinuousAt (fun u : ℝ ↦ expH₀ ⟨u • X, 𝔥.smul_mem _ hX⟩) s := by
            have hshift : ContinuousAt
                (fun u : ℝ ↦ expH₀ ⟨s • X, 𝔥.smul_mem _ hX⟩ *
                  expW₀ ((u - s) • ψ.symm ⟨X, hX⟩)) s :=
              (hmul_left_H₀ _).continuousAt.comp (hexpW₀_at_zero.continuousAt.comp_of_eq
                ((continuous_id.sub continuous_const).smul continuous_const).continuousAt
                (by simp))
            refine hshift.congr (Filter.Eventually.of_forall fun u ↦ hι_inj ?_)
            have hlhs : ι (expH₀ ⟨s • X, 𝔥.smul_mem _ hX⟩ *
                expW₀ ((u - s) • ψ.symm ⟨X, hX⟩)) =
                lieExp (s • X) * lieExp ((u - s) • X) := by
              rw [map_mul, hι_expH₀, hι_expW₀, map_smul, LinearEquiv.apply_symm_apply]; rfl
            rw [hlhs, hι_expH₀, ← lieExp_add_smul, add_sub_cancel]
          exact ⟨hcont_at, by
            simpa only [oneParameterSubgroup_apply] using (contMDiff_oneParameterSubgroup X) s⟩
        exact hexp_curve.continuous }
  exact ⟨φ1, fun s ↦ hι_expH₀ _⟩

/-- Integration of a nontrivial Lie subalgebra `𝔥 ≠ ⊥` without assuming `I.Boundaryless`. -/
private theorem exists_immersedLieSubgroupData_of_lieSubalgebra_of_ne_bot
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (h𝔥 : 𝔥 ≠ ⊥) :
    ∃ (K : Subgroup G) (d : ImmersedLieSubgroupData.{u_E, u_H, u_G, u_E, u_H, u_G} I K),
      d.lieMapToHom.range = 𝔥 := by
  obtain ⟨W₀, H₀, _, _, _, _, _, _, ι, hι_inj, hι_imm, hdim_eq, h_oneParam⟩ :=
    exists_subgroup_lieGroup_of_lieSubalgebra 𝔥 h𝔥
  obtain ⟨d, hd_oneParam, hfin_dX⟩ :=
    exists_immersedLieSubgroupData_of_modelSpace W₀ H₀ ι hι_inj hι_imm
  let _ : T2Space d.X := d.I'.t2Space_of_lieGroup ∞
  have hle : 𝔥 ≤ d.lieMapToHom.range := by
    intro X hX
    obtain ⟨φ1, hφ1⟩ := h_oneParam X hX
    obtain ⟨Yd, hYd⟩ := hd_oneParam φ1
    refine ⟨Yd, oneParameterSubgroup_injective (I := I) (G := G) (DFunLike.ext _ _ fun t ↦ ?_)⟩
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective t
    simpa [map_smul, oneParameterSubgroup_apply, hYd, hφ1] using (d.toHom_lieExp (s • Yd)).symm
  have hfin_eq : Module.finrank ℝ d.lieMapToHom.range = Module.finrank ℝ 𝔥 :=
    (LinearMap.finrank_range_of_inj d.injective_lieMapToHom).trans (hfin_dX.trans hdim_eq.symm)
  exact ⟨MonoidHom.range ι, d, LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_eq hle hfin_eq.symm).symm⟩

/-- **Integration of Lie subalgebras to connected immersed Lie subgroups.**
Given any Lie subalgebra `𝔥` of left-invariant derivations on a finite-dimensional smooth real
Lie group `G` modeled on `I`, assuming either `𝔥 ≠ ⊥` or `0 ∈ interior (range I)` (automatic when
`I.Boundaryless` holds, and necessary when `𝔥 = ⊥` for Mathlib's chart-based immersion normal form
`(u, 0)` at `u = 0`), there exist a subgroup `K : Subgroup G` and a connected immersed Lie subgroup
presentation `d : TauCeti.Lie.ImmersedLieSubgroupData I K` whose differential range equals `𝔥`. -/
theorem exists_immersedLieSubgroupData_of_lieSubalgebra
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (h_ne_or_zero : 𝔥 ≠ ⊥ ∨ (0 : E) ∈ interior (range I)) :
    ∃ (K : Subgroup G) (d : ImmersedLieSubgroupData.{u_E, u_H, u_G, u_E, u_H, u_G} I K),
      d.lieMapToHom.range = 𝔥 := by
  by_cases h𝔥 : 𝔥 = ⊥
  · subst h𝔥
    have h0 : (0 : E) ∈ interior (range I) := h_ne_or_zero.resolve_left (fun h ↦ h rfl)
    let X0 := ULift.{u_G} Unit; let E0 := ULift.{u_E} (Fin 0 → ℝ); let H0 := ULift.{u_H} (Fin 0 → ℝ)
    let hLift : H0 ≃ₜ E0 := (Homeomorph.ulift : H0 ≃ₜ (Fin 0 → ℝ)).trans Homeomorph.ulift.symm
    have hLift_range : range (hLift.toPartialEquiv : H0 → E0) = univ := hLift.surjective.range_eq
    let I0 : ModelWithCorners ℝ E0 H0 :=
      { toPartialEquiv := hLift.toPartialEquiv, source_eq := rfl
        convex_range' := by rw [hLift_range]; split_ifs <;> simp [convex_univ]
        nonempty_interior' := by rw [hLift_range, interior_univ]; exact univ_nonempty }
    let hChart : X0 ≃ₜ H0 :=
      { toEquiv := ⟨fun _ ↦ ⟨0⟩, fun _ ↦ ⟨()⟩, fun ⟨()⟩ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    let _ : Subsingleton E0 := ⟨fun ⟨a⟩ ⟨b⟩ ↦ congrArg ULift.up (Subsingleton.elim a b)⟩
    have hcd0 {α β : Type u_E} [NormedAddCommGroup α] [NormedSpace ℝ α] [Subsingleton α]
        [NormedAddCommGroup β] [NormedSpace ℝ β] (f : α → β) (s : Set α) : ContDiffOn ℝ ∞ f s :=
      (show f = fun _ : α ↦ f 0 from funext fun x ↦ congrArg f (Subsingleton.elim x 0)) ▸
        contDiffOn_const
    let instChart0 : ChartedSpace H0 X0 := Homeomorph.pullbackChartedSpace hChart
    have instMan0 : IsManifold I0 ∞ X0 := Homeomorph.pullback_isManifold (I := I0) (n := ∞) hChart
    have hconst_sm : ContMDiff I0 I ∞ (fun _ : X0 ↦ (1 : G)) :=
      contMDiff_iff.mpr ⟨continuous_const, fun _ _ ↦ hcd0 _ _⟩
    let Ψ := TauCeti.extChartPartialDiffeomorph I ∞ (1 : G)
    let c : E := extChartAt I (1 : G) (1 : G); let ρ : E ≃ₜ E := Homeomorph.subRight c
    have hρ_atlas : ρ.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) E :=
      ρ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
    let codChart : OpenPartialHomeomorph G H :=
      (Ψ.toOpenPartialHomeomorph.trans ρ.toOpenPartialHomeomorph).trans I.interiorChart.symm
    have hcod_atlas : codChart ∈ IsManifold.maximalAtlas I (⊤ : ℕ∞) G :=
      Ψ.trans_trans_interiorChart_symm_mem_maximalAtlas hρ_atlas
    have h1_Ψ : (1 : G) ∈ Ψ.source :=
      (TauCeti.mem_extChartPartialDiffeomorph_source I ∞ (1 : G)).2
        BoundarylessManifold.isInteriorPoint
    have h1_cod : (1 : G) ∈ codChart.source := by
      refine ⟨⟨h1_Ψ, mem_univ _⟩, ?_⟩
      rw [mem_preimage, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans,
        Function.comp_apply, OpenPartialHomeomorph.symm_source,
        ModelWithCorners.interiorChart_target,
        show (Ψ.toOpenPartialHomeomorph : G → E) 1 = c from
          (congrArg (fun f : G → E ↦ f 1) (TauCeti.coe_extChartPartialDiffeomorph I ∞ (1 : G)))]
      simpa [ρ, c] using h0
    let equiv0 : (E0 × E) ≃L[ℝ] E :=
      { toFun := Prod.snd, invFun := fun v ↦ (0, v)
        left_inv := fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_snd
        continuous_invFun := continuous_const.prodMk continuous_id }
    let domChart : OpenPartialHomeomorph X0 H0 := hChart.toOpenPartialHomeomorph
    have hdom_atlas : domChart ∈ IsManifold.maximalAtlas I0 (⊤ : ℕ∞) X0 :=
      domChart.mem_maximalAtlas_of_contMDiffOn
        (contMDiff_iff.mpr ⟨continuous_of_discreteTopology, fun _ _ ↦ hcd0 _ _⟩).contMDiffOn
        (contMDiff_iff.mpr ⟨continuous_of_discreteTopology, fun _ _ ↦ hcd0 _ _⟩).contMDiffOn
    have hconst_imm : Manifold.IsImmersion I0 I ∞ (fun _ : X0 ↦ (1 : G)) :=
      TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun x ↦
        (Manifold.IsImmersionAtOfComplement.mk_of_charts equiv0 domChart codChart
          (mem_univ x) h1_cod hdom_atlas hcod_atlas (fun _ _ ↦ h1_cod) fun u _ ↦ by
            have hu0 : u = 0 := Subsingleton.elim u 0
            have hΨ1 : (Ψ.toOpenPartialHomeomorph : G → E) 1 = c :=
              congrArg (fun f : G → E ↦ f 1) (TauCeti.coe_extChartPartialDiffeomorph I ∞ (1 : G))
            have hval : codChart (1 : G) = I.symm 0 := by
              change I.interiorChart.symm (ρ ((Ψ.toOpenPartialHomeomorph : G → E) 1)) = I.symm 0
              rw [hΨ1, ModelWithCorners.interiorChart_coe_symm]
              simp [ρ, c]
            simp only [Function.comp_def, OpenPartialHomeomorph.extend_coe, hval,
              I.right_inv (interior_subset h0), hu0]
            rfl).isImmersionAt
    let d0 : ImmersedLieSubgroupData I (⊥ : Subgroup G) :=
      { X := X0, group := inferInstance, topologicalSpace := inferInstance
        E' := E0, normedAddCommGroup := inferInstance, normedSpace := inferInstance
        finiteDimensional := inferInstance, H' := H0, modelTopology := inferInstance
        I' := I0, chartedSpace := instChart0
        lieGroup :=
          { contMDiff_mul := contMDiff_iff.mpr ⟨continuous_of_discreteTopology, fun _ _ ↦ hcd0 _ _⟩
            contMDiff_inv :=
              contMDiff_iff.mpr ⟨continuous_of_discreteTopology, fun _ _ ↦ hcd0 _ _⟩ }
        connectedSpace :=
          { isPreconnected_univ := fun _ _ _ _ _ ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦
              ⟨x, mem_univ x, hxu, Subsingleton.elim y x ▸ hyv⟩
            toNonempty := ⟨⟨()⟩⟩ }
        toHom := 1, injective := fun _ _ _ ↦ Subsingleton.elim _ _
        range_eq := by ext g; simp
        isImmersion := hconst_imm }
    let _ : LieGroup d0.I' ∞ d0.X := d0.lieGroup
    let _ := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := d0.I') (G := d0.X)).toEquiv.subsingleton
    refine ⟨⊥, d0, ?_⟩
    ext X; simp only [LieHom.mem_range, LieSubalgebra.mem_bot]
    exact ⟨fun ⟨Y, hY⟩ ↦ by rw [← hY, Subsingleton.elim Y 0, map_zero],
      fun hX ↦ ⟨0, by rw [hX, map_zero]⟩⟩
  · exact exists_immersedLieSubgroupData_of_lieSubalgebra_of_ne_bot 𝔥 h𝔥
end SubalgebraIntegration
section SecondTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [T2Space G'] [BoundarylessManifold I' G']
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup ImmersedLieSubgroupData.connectedSpace
private noncomputable local instance instFiniteDimensionalLieAlgSrc :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
/-- The graph Lie subalgebra `{(X, L X) | X ∈ 𝔤}` inside the Lie algebra of `G × G'`. -/
private def graphLieSubalgebra
    (L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G') :
    LieSubalgebra ℝ (LeftInvariantDerivation (I.prod I') (G × G')) where
  carrier := {Z | lieMap ContMDiffMonoidMorphism.snd Z = L (lieMap ContMDiffMonoidMorphism.fst Z)}
  zero_mem' := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ := by simp only [Set.mem_ofPred_eq, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  smul_mem' c {Z} h := by simp only [Set.mem_ofPred_eq, map_smul] at h ⊢; rw [h]
  lie_mem' {Z₁ Z₂} h₁ h₂ := by simp only [Set.mem_ofPred_eq, LieHom.map_lie] at h₁ h₂ ⊢; rw [h₁, h₂]
omit [T2Space G] [BoundarylessManifold I G] [T2Space G'] [BoundarylessManifold I' G'] in
private theorem mem_graphLieSubalgebra_iff
    (L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G')
    (Z : LeftInvariantDerivation (I.prod I') (G × G')) :
    Z ∈ graphLieSubalgebra L ↔
      lieMap ContMDiffMonoidMorphism.snd Z = L (lieMap ContMDiffMonoidMorphism.fst Z) := Iff.rfl
omit [T2Space G] [BoundarylessManifold I G] [T2Space G'] [BoundarylessManifold I' G'] in
private theorem prodLieEquiv_symm_mem_graphLieSubalgebra
    (L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G')
    (X : LeftInvariantDerivation I G) :
    prodLieEquiv.symm (X, L X) ∈ graphLieSubalgebra L := by simp [graphLieSubalgebra]

/-- **Lie's second theorem.**
If `G` is a connected, simply connected finite-dimensional smooth real Lie group and `G'` is any
finite-dimensional smooth real Lie group, then every Lie algebra homomorphism
`L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G'` integrates to a unique
smooth Lie group homomorphism `a : ContMDiffMonoidMorphism I I' ∞ G G'` with `lieMap a = L`. -/
theorem existsUnique_contMDiffMonoidMorphism_of_lieHom
    [SimplyConnectedSpace G]
    (L : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G') :
    ∃! a : ContMDiffMonoidMorphism I I' ∞ G G', lieMap a = L := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h𝔤_sub : Subsingleton (LeftInvariantDerivation I G) :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := I) (G := G)).toEquiv.subsingleton
    have hG_sub : Subsingleton G := by
      have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, LeftInvariantDerivation I G) I ∞
          (lieExp (I := I) (G := G)) 0 := isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)
      have h1_src : (1 : G) ∈ hloc.localInverse.source :=
        lieExp_zero (I := I) (G := G) ▸ hloc.localInverse_mem_source
      have hsub1 : hloc.localInverse.source ⊆ {(1 : G)} := fun y hy ↦ by
        have heq := hloc.localInverse_right_inv hy
        rw [Subsingleton.elim (hloc.localInverse y) 0, lieExp_zero] at heq
        exact mem_singleton_iff.mpr heq.symm
      have hopen : IsOpen ({(1 : G)} : Set G) := isOpen_iff_mem_nhds.mpr fun g hg ↦ by
        rw [mem_singleton_iff.mp hg]
        exact Filter.mem_of_superset (hloc.localInverse.open_source.mem_nhds h1_src) hsub1
      have huniv : ({(1 : G)} : Set G) = univ :=
        (isClopen_iff.mp ⟨isClosed_singleton, hopen⟩).resolve_left (singleton_nonempty 1).ne_empty
      have h1 : ∀ x : G, x = 1 := fun x ↦ mem_singleton_iff.mp (huniv.symm ▸ mem_univ x)
      exact ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
    refine ⟨1, LieHom.ext fun X ↦ by rw [Subsingleton.elim X 0, map_zero, map_zero], fun a' _ ↦ ?_⟩
    exact DFunLike.coe_injective (funext fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one])
  · have h𝔤_nt : Nontrivial (LeftInvariantDerivation I G) :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := I) (G := G)).toEquiv.nontrivial
    have hΓ_ne : graphLieSubalgebra L ≠ ⊥ := by
      obtain ⟨X₀, hX₀⟩ := exists_ne (0 : LeftInvariantDerivation I G)
      intro hbot
      have hmem : prodLieEquiv.symm (X₀, L X₀) ∈ (⊥ : LieSubalgebra ℝ _) :=
        hbot ▸ prodLieEquiv_symm_mem_graphLieSubalgebra L X₀
      rw [LieSubalgebra.mem_bot] at hmem
      have h0 : lieMap ContMDiffMonoidMorphism.fst (prodLieEquiv.symm (X₀, L X₀)) = 0 :=
        hmem ▸ map_zero _
      rw [lieMap_fst_prodLieEquiv_symm] at h0; exact hX₀ h0
    obtain ⟨K, d, hd_range⟩ :=
      exists_immersedLieSubgroupData_of_lieSubalgebra_of_ne_bot (graphLieSubalgebra L) hΓ_ne
    let p₁ : ContMDiffMonoidMorphism d.I' I ∞ d.X G :=
      ContMDiffMonoidMorphism.fst.comp d.toContMDiffMonoidMorphism
    let p₂ : ContMDiffMonoidMorphism d.I' I' ∞ d.X G' :=
      ContMDiffMonoidMorphism.snd.comp d.toContMDiffMonoidMorphism
    have hp₁_lie_bij : Function.Bijective (lieMap p₁) := by
      constructor
      · intro Y₁ Y₂ hY
        apply d.injective_lieMapToHom; apply prodLieEquiv.injective
        have hm₁ : d.lieMapToHom Y₁ ∈ graphLieSubalgebra L := hd_range ▸ ⟨Y₁, rfl⟩
        have hm₂ : d.lieMapToHom Y₂ ∈ graphLieSubalgebra L := hd_range ▸ ⟨Y₂, rfl⟩
        rw [mem_graphLieSubalgebra_iff] at hm₁ hm₂
        have hf : lieMap ContMDiffMonoidMorphism.fst (d.lieMapToHom Y₁) =
            lieMap ContMDiffMonoidMorphism.fst (d.lieMapToHom Y₂) := by
          simpa only [p₁, lieMap_comp, LieHom.comp_apply,
            d.lieMap_toContMDiffMonoidMorphism] using hY
        apply Prod.ext
        · change (prodLieEquiv (d.lieMapToHom Y₁)).1 = (prodLieEquiv (d.lieMapToHom Y₂)).1
          rw [prodLieEquiv_apply, prodLieEquiv_apply]; exact hf
        · change (prodLieEquiv (d.lieMapToHom Y₁)).2 = (prodLieEquiv (d.lieMapToHom Y₂)).2
          rw [prodLieEquiv_apply, prodLieEquiv_apply, hm₁, hm₂, hf]
      · intro X
        obtain ⟨Y, hY⟩ : prodLieEquiv.symm (X, L X) ∈ d.lieMapToHom.range :=
          hd_range.symm ▸ prodLieEquiv_symm_mem_graphLieSubalgebra L X
        refine ⟨Y, ?_⟩
        rw [lieMap_comp, LieHom.comp_apply, d.lieMap_toContMDiffMonoidMorphism]
        exact (congrArg (lieMap ContMDiffMonoidMorphism.fst) hY).trans
          (lieMap_fst_prodLieEquiv_symm (X, L X))
    have hp₁_bij : Function.Bijective p₁ :=
      p₁.bijective_of_lieMap_bijective_of_simplyConnectedSpace hp₁_lie_bij
    have hp₁_loc : IsLocalDiffeomorph d.I' I ∞ p₁ :=
      p₁.isLocalDiffeomorph_of_lieMap_bijective hp₁_lie_bij
    let φ₁ : d.X ≃ₘ^∞⟮d.I', I⟯ G := hp₁_loc.diffeomorphOfBijective hp₁_bij
    let e₁ : d.X ≃* G := MulEquiv.ofBijective p₁.toMonoidHom hp₁_bij
    have hsymm_eq : (e₁.symm : G → d.X) = φ₁.symm := funext fun g ↦ hp₁_bij.1
      ((e₁.apply_symm_apply g).trans
        ((hp₁_loc.coe_diffeomorphOfBijective hp₁_bij ▸ φ₁.apply_symm_apply g)).symm)
    let q₁ : ContMDiffMonoidMorphism I d.I' ∞ G d.X :=
      { toMonoidHom := e₁.symm.toMonoidHom
        contMDiff_toFun := by
          change ContMDiff I d.I' ∞ (e₁.symm : G → d.X); rw [hsymm_eq]; exact φ₁.symm.contMDiff }
    have hq₁_p₁ : q₁.comp p₁ = ContMDiffMonoidMorphism.id := by
      apply DFunLike.coe_injective; funext x
      rw [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id]
      exact e₁.symm_apply_apply x
    let a : ContMDiffMonoidMorphism I I' ∞ G G' := p₂.comp q₁
    have ha_lie : lieMap a = L := by
      apply LieHom.ext; intro X
      obtain ⟨Y, hY⟩ := hp₁_lie_bij.2 X
      have hmem : d.lieMapToHom Y ∈ graphLieSubalgebra L := hd_range ▸ ⟨Y, rfl⟩
      rw [mem_graphLieSubalgebra_iff] at hmem
      have hfstY : lieMap ContMDiffMonoidMorphism.fst (d.lieMapToHom Y) = X := by
        simpa only [p₁, lieMap_comp, LieHom.comp_apply, d.lieMap_toContMDiffMonoidMorphism] using hY
      have hq₁X : lieMap q₁ X = Y := by
        simpa [lieMap_comp, LieHom.comp_apply, lieMap_id, hY] using
          congrArg (fun φ ↦ lieMap φ Y) hq₁_p₁
      rw [lieMap_comp, LieHom.comp_apply, hq₁X, lieMap_comp, LieHom.comp_apply,
        d.lieMap_toContMDiffMonoidMorphism, hmem, hfstY]
    exact ⟨a, ha_lie, fun a' ha' ↦ lieMap_injective (ha'.trans ha_lie.symm)⟩

end SecondTheorem
end LieIntegration
