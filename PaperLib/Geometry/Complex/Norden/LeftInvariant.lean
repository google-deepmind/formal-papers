module

public import PaperLib.Geometry.Complex.Norden.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Left-Invariant Norden Structures on Lie Groups and Neutral Model

Constructs smooth left-invariant almost complex structures and Norden metrics on arbitrary
finite-dimensional Lie groups from pointwise Lie-algebra data `(J₀, b)`, proves the left-invariant
Nijenhuis and Milnor–Koszul formulas for the fundamental `(0, 3)`-tensor `F` and constancy of `θ`
and `‖∇J‖²`, and provides the flat neutral `(2, 2)` Kähler–Norden model on
`EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- `Manifold.leftInvariantSmoothAlmostComplexStructure`, `Manifold.leftInvariantAlmostComplex`,
  `Manifold.leftInvariantNordenStructure`,
  `Manifold.leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_toAlmostComplex`,
  `Manifold.leftInvariantNordenStructure_J_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_metric_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_associatedMetric_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_nijenhuis_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_two_mul_tensorF_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_covDerivJ_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_tensorF_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_leeFormTheta_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_leeFormThetaStar_mulInvariant`,
  `Manifold.leftInvariantNordenStructure_normSqCovDerivJ_const`.
- `Manifold.stdAlmostComplex4`, `Manifold.stdNordenBilin4`,
  `Manifold.isNordenMetric_stdNordenBilin4`, `Manifold.stdNordenMetric4`,
  `Manifold.stdNordenStructure4`, `Manifold.stdNordenStructure4_signature_metric`,
  `Manifold.isW0_stdNordenStructure4`, `Manifold.isW2_stdNordenStructure4`,
  `Manifold.isW3_stdNordenStructure4`,
  `Manifold.isIsotropicKahler_stdNordenStructure4`.

## References

* Marta Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden
  metric*, arXiv:1104.5349 (2011) (source licensed under CC-PDDC).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

open TauCeti.Manifold

namespace Manifold

private lemma bilin_nondegenerate_of_isSymm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hS : B.IsSymm)
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) : B.Nondegenerate :=
  ⟨hL, fun v hv ↦ hL v fun u ↦ by rw [hS.eq]; exact hv u⟩

/-! ### 1. Left-Invariant Norden Structures on Lie Groups -/

section LeftInvariant

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

private def leftTransEquiv (x : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x :=
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a x, invFun := mfderiv I I (x⁻¹ * ·) x
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem contMDiff_finset_sum_section {ι : Type*} (s : Finset ι)
    (F : ι → Π x : G, TangentSpace I x) (hF : ∀ i ∈ s, CMDiff ∞ (T% (F i))) :
    CMDiff ∞ (T% fun x : G ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : CMDiff ∞ (T% (0 : Π x : G, TangentSpace I x)) := contMDiff_zeroSection _ _
    exact h0.congr fun x ↦ by simp
  | @insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (h1.add_section h2).congr fun x ↦ congrArg (TotalSpace.mk' E x) (Finset.sum_insert ha)

private def leftTransEndo (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G)) (x : G) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((leftTransEquiv (I := I) x).toLinearMap.comp
    (J₀.toLinearMap.comp (leftTransEquiv (I := I) x).symm.toLinearMap)).toContinuousLinearMap

private theorem contMDiff_leftTransEndo
    (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : G ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : G ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (leftTransEndo (I := I) J₀ x)) := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  let bas := Module.finBasis ℝ (GroupLieAlgebra I G)
  let b₀ : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
    ∑ i, ((bas.coord i).toContinuousLinearMap).smulRight ((bas.coord i).toContinuousLinearMap)
  have hb₀_apply (u v : GroupLieAlgebra I G) :
      b₀ u v = ∑ i, bas.repr u i * bas.repr v i := by
    simp [b₀]
  have hb₀_symm : b₀.toBilinForm.IsSymm := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, hb₀_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  have hb₀_nondeg : b₀.toBilinForm.Nondegenerate := by
    refine bilin_nondegenerate_of_isSymm hb₀_symm fun u hu ↦ bas.ext_elem fun j ↦ ?_
    have hj := hu (bas j)
    simp only [ContinuousLinearMap.toBilinForm_apply, hb₀_apply, bas.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    simpa using hj
  let g₀ := leftInvariantNondegenerateMetric b₀ hb₀_symm hb₀_nondeg
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (M := G)
    (leftTransEndo (I := I) J₀)).2 fun X hX ↦ ?_
  have hrepr (x : G) (v : TangentSpace I x) :
      leftTransEndo (I := I) J₀ x v =
        ∑ i, g₀ x (mulInvariantVectorField (bas i) x) v •
          mulInvariantVectorField (J₀ (bas i)) x := by
    let a := (leftTransEquiv (I := I) x).symm v
    have hv : v = mulInvariantVectorField a x :=
      ((leftTransEquiv (I := I) x).apply_symm_apply v).symm
    have ha : a = ∑ i, b₀ (bas i) a • bas i := by
      conv_lhs => rw [← bas.sum_repr a]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • bas i) ?_
      simp only [hb₀_apply, bas.repr_self, Finsupp.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change leftTransEquiv (I := I) x (J₀ a) = _
    conv_lhs => rw [ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hv, leftInvariantNondegenerateMetric_mulInvariantVectorField]; rfl
  refine (contMDiff_finset_sum_section Finset.univ
    (fun i x ↦ g₀ x (mulInvariantVectorField (bas i) x) (X x) •
      mulInvariantVectorField (J₀ (bas i)) x) fun i _ ↦ ?_).congr fun x ↦
    congrArg (TotalSpace.mk' E x) (hrepr x (X x))
  have hsc : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ g₀ x (mulInvariantVectorField (bas i) x) (X x)) := fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp (((g₀.contMDiff.clm_bundle_apply
      (contMDiff_mulInvariantVectorField_infty (bas i))).clm_bundle_apply hX) x)).2
  exact hsc.smul_section (contMDiff_mulInvariantVectorField_infty (J₀ (bas i)))

/-- Left-invariant smooth almost complex structure on a finite-dimensional Lie group `G`
induced by a pointwise almost complex structure `J₀` on `GroupLieAlgebra I G`. -/
def leftInvariantSmoothAlmostComplexStructure
    (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G)) :
    TauCeti.SmoothAlmostComplexStructure I G where
  toEndomorphism := ⟨leftTransEndo (I := I) J₀, contMDiff_leftTransEndo J₀⟩
  square_neg x := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
    change leftTransEquiv (I := I) x (J₀ ((leftTransEquiv (I := I) x).symm
      (leftTransEquiv (I := I) x (J₀ ((leftTransEquiv (I := I) x).symm v))))) = -v
    rw [LinearEquiv.symm_apply_apply, J₀.apply_apply, map_neg, LinearEquiv.apply_symm_apply]

@[simp] theorem leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant
    (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G))
    (a : GroupLieAlgebra I G) (x : G) :
    leftInvariantSmoothAlmostComplexStructure (I := I) J₀ x (mulInvariantVectorField a x) =
      mulInvariantVectorField (J₀ a) x := by
  change leftTransEquiv (I := I) x (J₀ ((leftTransEquiv (I := I) x).symm
    (leftTransEquiv (I := I) x a))) = leftTransEquiv (I := I) x (J₀ a)
  rw [LinearEquiv.symm_apply_apply]

/-- Compatibility wrapper for the left-invariant smooth almost complex structure on `G` determined
by `J₀` on `T₁G`. -/
@[expose] def leftInvariantAlmostComplex
    (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hnm : J₀.IsNordenMetric b.toBilinForm) : TauCeti.SmoothAlmostComplexStructure I G :=
  let _ := b
  let _ := hnm
  leftInvariantSmoothAlmostComplexStructure (I := I) J₀

theorem leftInvariantAlmostComplex_def
    (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hnm : J₀.IsNordenMetric b.toBilinForm) :
    leftInvariantAlmostComplex J₀ b hnm =
      leftInvariantSmoothAlmostComplexStructure (I := I) J₀ := by rfl

/-- The **left-invariant smooth Norden structure** on a finite-dimensional Lie group `G` determined
by an almost complex structure `J₀` and a compatible Norden metric `b` on `GroupLieAlgebra I G`. -/
@[expose] def leftInvariantNordenStructure
    (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hnm : J₀.IsNordenMetric b.toBilinForm) : NordenStructure I G where
  toAlmostComplex := leftInvariantAlmostComplex J₀ b hnm
  metric := leftInvariantNondegenerateMetric b hnm.isSymm hnm.nondegenerate
  metric_apply_J_J x u v := by
    rw [leftInvariantNondegenerateMetric_apply, leftInvariantNondegenerateMetric_apply]
    have hmap (w : TangentSpace I x) :
        mfderiv I I (x⁻¹ * ·) x (leftInvariantAlmostComplex J₀ b hnm x w) =
          J₀ (mfderiv I I (x⁻¹ * ·) x w) :=
      LinearEquiv.symm_apply_apply (leftTransEquiv (I := I) x) _
    rw [hmap u, hmap v]
    exact hnm.apply_J_J _ _

section LeftInvariantEval

variable (J₀ : TauCeti.AlmostComplexStructure (GroupLieAlgebra I G))
  (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hnm : J₀.IsNordenMetric b.toBilinForm)

@[simp] theorem leftInvariantNordenStructure_toAlmostComplex :
    (leftInvariantNordenStructure J₀ b hnm).toAlmostComplex =
      leftInvariantSmoothAlmostComplexStructure (I := I) J₀ := by rfl

@[simp] theorem leftInvariantNordenStructure_J_mulInvariant (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).J x (mulInvariantVectorField a x) =
      mulInvariantVectorField (J₀ a) x :=
  leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant J₀ a x

@[simp] theorem leftInvariantNordenStructure_metric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).metric x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c :=
  leftInvariantNondegenerateMetric_mulInvariantVectorField b hnm.isSymm hnm.nondegenerate x a c

theorem leftInvariantNordenStructure_associatedMetric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).associatedMetric x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      J₀.associatedNordenMetric b.toBilinForm a c := by
  rw [NordenStructure.associatedMetric_apply, leftInvariantNordenStructure_J_mulInvariant,
    leftInvariantNordenStructure_metric_mulInvariant,
    TauCeti.AlmostComplexStructure.associatedNordenMetric_apply]
  rfl

/-- Left-invariant Nijenhuis tensor formula:
`N_x(X_a, X_c) = X_{[J₀ a, J₀ c] - [a, c] - J₀[J₀ a, c] - J₀[a, J₀ c]}(x)`. -/
theorem leftInvariantNordenStructure_nijenhuis_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).toAlmostComplex.nijenhuis x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      mulInvariantVectorField
        (⁅J₀ a, J₀ c⁆ - ⁅a, c⁆ - J₀ ⁅J₀ a, c⁆ - J₀ ⁅a, J₀ c⁆) x := by
  have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  have hJ (u : GroupLieAlgebra I G) :
      (fun y ↦ (leftInvariantNordenStructure J₀ b hnm).toAlmostComplex y
        (mulInvariantVectorField u y)) = mulInvariantVectorField (J₀ u) :=
    funext fun y ↦ leftInvariantNordenStructure_J_mulInvariant J₀ b hnm u y
  have hbr (u v : GroupLieAlgebra I G) :
      mlieBracket I (mulInvariantVectorField u) (mulInvariantVectorField v) =
        mulInvariantVectorField ⁅u, v⁆ := by
    rw [GroupLieAlgebra.bracket_def]; exact (mulInvariantVectorField_mlieBracket u v).symm
  rw [(leftInvariantNordenStructure J₀ b hnm).toAlmostComplex.nijenhuis_apply
      (mdifferentiableAt_mulInvariantVectorField a)
      (mdifferentiableAt_mulInvariantVectorField c),
    hJ a, hJ c, hbr, hbr, hbr, hbr]
  change mulInvariantVectorField ⁅J₀ a, J₀ c⁆ x - mulInvariantVectorField ⁅a, c⁆ x -
      (leftInvariantNordenStructure J₀ b hnm).J x (mulInvariantVectorField ⁅J₀ a, c⁆ x) -
      (leftInvariantNordenStructure J₀ b hnm).J x (mulInvariantVectorField ⁅a, J₀ c⁆ x) = _
  rw [leftInvariantNordenStructure_J_mulInvariant, leftInvariantNordenStructure_J_mulInvariant]
  have hsub (u v : GroupLieAlgebra I G) :
      mulInvariantVectorField (u - v) x =
        mulInvariantVectorField u x - mulInvariantVectorField v x :=
    (leftTransEquiv (I := I) x).map_sub u v
  rw [hsub, hsub, hsub]

/-- **Milnor–Koszul formula for `F` on a left-invariant Norden Lie group**:
`2 F(X_a, X_c, X_d) = b([a, J₀ c] - J₀[a, c], d) + b(J₀[d, a] - [J₀ d, a], c)
  + b([d, J₀ c] - [J₀ d, c], a)`. -/
theorem leftInvariantNordenStructure_two_mul_tensorF_mulInvariant
    (a c d : GroupLieAlgebra I G) (x : G) :
    2 * (leftInvariantNordenStructure J₀ b hnm).tensorF x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x)
        (mulInvariantVectorField d x) =
      b (⁅a, J₀ c⁆ - J₀ ⁅a, c⁆) d + b (J₀ ⁅d, a⁆ - ⁅J₀ d, a⁆) c +
        b (⁅d, J₀ c⁆ - ⁅J₀ d, c⁆) a := by
  let S := leftInvariantNordenStructure J₀ b hnm
  have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  have hL : ∀ (y : G) (u v : GroupLieAlgebra I G),
      S.metric y (mulInvariantVectorField u y) (mulInvariantVectorField v y) = S.metric 1 u v := by
    intro y u v
    have h1 := leftInvariantNordenStructure_metric_mulInvariant J₀ b hnm u v 1
    simp only [mulInvariantVectorField_one] at h1
    exact (leftInvariantNordenStructure_metric_mulInvariant J₀ b hnm u v y).trans h1.symm
  have hm1 (u v : GroupLieAlgebra I G) : S.metric 1 u v = b u v := by
    have h1 := leftInvariantNordenStructure_metric_mulInvariant J₀ b hnm u v 1
    simpa only [mulInvariantVectorField_one] using h1
  have hJc : (fun y ↦ S.J y (mulInvariantVectorField c y)) = mulInvariantVectorField (J₀ c) :=
    funext fun y ↦ leftInvariantNordenStructure_J_mulInvariant J₀ b hnm c y
  have hF : S.tensorF x (mulInvariantVectorField a x) (mulInvariantVectorField c x)
      (mulInvariantVectorField d x) =
      S.metric x (S.cov (mulInvariantVectorField (J₀ c)) x (mulInvariantVectorField a x))
        (mulInvariantVectorField d x) -
      S.metric x (S.cov (mulInvariantVectorField c) x (mulInvariantVectorField a x))
        (mulInvariantVectorField (J₀ d) x) := by
    rw [S.tensorF_apply (mdifferentiableAt_mulInvariantVectorField c), hJc, map_sub, sub_apply,
      S.metric_J_apply, leftInvariantNordenStructure_J_mulInvariant]
  have hk1 := S.isLeviCivitaConnection.two_apply_mulInvariantVectorField hL a (J₀ c) d x
  have hk2 := S.isLeviCivitaConnection.two_apply_mulInvariantVectorField hL a c (J₀ d) x
  simp only [hm1] at hk1 hk2
  have hJadj (u v : GroupLieAlgebra I G) : b (J₀ u) v = b u (J₀ v) := hnm.apply_J_left u v
  have hskew (u v : GroupLieAlgebra I G) : ⁅u, v⁆ = -⁅v, u⁆ :=
    neg_eq_iff_eq_neg.mp (lie_skew v u)
  have hs1 : b ⁅J₀ c, d⁆ a = -b ⁅d, J₀ c⁆ a := by rw [hskew (J₀ c) d, map_neg, neg_apply]
  have hs2 : b ⁅c, J₀ d⁆ a = -b ⁅J₀ d, c⁆ a := by rw [hskew c (J₀ d), map_neg, neg_apply]
  have hs3 : b ⁅d, a⁆ (J₀ c) = b (J₀ ⁅d, a⁆) c := (hJadj ⁅d, a⁆ c).symm
  have hs4 : b ⁅a, c⁆ (J₀ d) = b (J₀ ⁅a, c⁆) d := (hJadj ⁅a, c⁆ d).symm
  rw [hF, mul_sub, hk1, hk2]
  simp only [map_sub, sub_apply]
  linarith [hs1, hs2, hs3, hs4]

private theorem leftInvariant_metric_isom (x : G) (u v : GroupLieAlgebra I G) :
    ((leftInvariantNordenStructure J₀ b hnm).metric x).toBilinForm
        (leftTransEquiv (I := I) x u) (leftTransEquiv (I := I) x v) =
      ((leftInvariantNordenStructure J₀ b hnm).metric 1).toBilinForm u v := by
  change (leftInvariantNordenStructure J₀ b hnm).metric x
      (mulInvariantVectorField u x) (mulInvariantVectorField v x) =
    (leftInvariantNordenStructure J₀ b hnm).metric 1 u v
  rw [leftInvariantNordenStructure_metric_mulInvariant]
  have h1 := leftInvariantNordenStructure_metric_mulInvariant J₀ b hnm u v 1
  simp only [mulInvariantVectorField_one] at h1; exact h1.symm

section NablaAlg

variable (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)
  (hnabla : ∀ (a c : GroupLieAlgebra I G) (y : G),
    (leftInvariantNordenStructure J₀ b hnm).cov (mulInvariantVectorField c) y
      (mulInvariantVectorField a y) = mulInvariantVectorField (nablaAlg a c) y)
include nablaAlg hnabla

/-- Left-invariant covariant derivative of `J`:
`(∇_{X_a} J)(X_c) = X_{∇_a(J₀ c) - J₀(∇_a c)}`. -/
theorem leftInvariantNordenStructure_covDerivJ_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).covDerivJ x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      mulInvariantVectorField (nablaAlg a (J₀ c) - J₀ (nablaAlg a c)) x := by
  rw [NordenStructure.covDerivJ_def]
  exact hom_mulInvariantVectorField nablaAlg (leftInvariantNordenStructure J₀ b hnm).J
    J₀.toLinearMap x ((leftInvariantNordenStructure J₀ b hnm).mdifferentiableAt_J x)
    (fun y d ↦ leftInvariantNordenStructure_J_mulInvariant J₀ b hnm d y) hnabla a c

/-- Left-invariant fundamental tensor formula via `nablaAlg`:
`F_x(X_a, X_c, X_d) = b(∇_a(J₀ c) - J₀(∇_a c), d)`. -/
theorem leftInvariantNordenStructure_tensorF_mulInvariant
    (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      b (nablaAlg a (J₀ c) - J₀ (nablaAlg a c)) d := by
  rw [NordenStructure.tensorF_apply_eq,
    leftInvariantNordenStructure_covDerivJ_mulInvariant J₀ b hnm nablaAlg hnabla a c x,
    leftInvariantNordenStructure_metric_mulInvariant]

private theorem leftInvariant_tensorF_eq_one (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      (leftInvariantNordenStructure J₀ b hnm).tensorF 1 a c d := by
  have h1 := leftInvariantNordenStructure_tensorF_mulInvariant J₀ b hnm nablaAlg hnabla a c d 1
  simp only [mulInvariantVectorField_one] at h1
  rw [leftInvariantNordenStructure_tensorF_mulInvariant J₀ b hnm nablaAlg hnabla a c d x, h1]

/-- Constancy of `θ` along left-invariant vector fields. -/
theorem leftInvariantNordenStructure_leeFormTheta_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).leeFormTheta x (mulInvariantVectorField a x) =
      (leftInvariantNordenStructure J₀ b hnm).leeFormTheta 1 a := by
  let S := leftInvariantNordenStructure J₀ b hnm
  rw [S.leeFormTheta_def, S.leeFormTheta_def,
    LinearMap.BilinForm.metricTrace_isometry (S.metric.nondegenerate 1)
      (S.metric.nondegenerate x) _ (leftTransEquiv (I := I) x)
      (leftInvariant_metric_isom J₀ b hnm x)]
  congr 1; ext u v
  exact leftInvariant_tensorF_eq_one J₀ b hnm nablaAlg hnabla u v a x

/-- Constancy of `θ*` along left-invariant vector fields. -/
theorem leftInvariantNordenStructure_leeFormThetaStar_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).leeFormThetaStar x (mulInvariantVectorField a x) =
      (leftInvariantNordenStructure J₀ b hnm).leeFormThetaStar 1 a := by
  rw [NordenStructure.leeFormThetaStar_apply, NordenStructure.leeFormThetaStar_apply,
    leftInvariantNordenStructure_J_mulInvariant,
    leftInvariantNordenStructure_leeFormTheta_mulInvariant J₀ b hnm nablaAlg hnabla (J₀ a) x]
  have h1 : (leftInvariantNordenStructure J₀ b hnm).J 1 a = J₀ a := by
    simpa only [mulInvariantVectorField_one] using
      leftInvariantNordenStructure_J_mulInvariant J₀ b hnm a 1
  rw [h1]

/-- Constancy of `‖∇J‖²` on a left-invariant Norden Lie group. -/
theorem leftInvariantNordenStructure_normSqCovDerivJ_const (x : G) :
    (leftInvariantNordenStructure J₀ b hnm).normSqCovDerivJ x =
      (leftInvariantNordenStructure J₀ b hnm).normSqCovDerivJ 1 := by
  let S := leftInvariantNordenStructure J₀ b hnm
  let bas := Module.finBasis ℝ (GroupLieAlgebra I G)
  let bx := bas.map (leftTransEquiv (I := I) x)
  have h1 : (S.metric 1).toBilinForm.dualBasis (S.metric.nondegenerate 1) bas =
      (leftTransEquiv (I := I) x).symm.toLinearMap ∘
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) bx) := by
    ext i
    have hd := (LinearMap.BilinForm.dualBasis_eq_iff (S.metric.nondegenerate 1) bas
      (fun k ↦ (leftTransEquiv (I := I) x).symm
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) bx k))).2 fun k j ↦ by
      rw [← leftInvariant_metric_isom J₀ b hnm x, LinearEquiv.apply_symm_apply]
      simpa only [bx, Module.Basis.coe_map, Function.comp_apply] using
        LinearMap.BilinForm.apply_dualBasis_left (S.metric.nondegenerate x) bx k j
    exact congrFun hd i
  have hdx (i) : (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) bx i =
      mulInvariantVectorField ((S.metric 1).toBilinForm.dualBasis (S.metric.nondegenerate 1) bas i)
        x := by
    have hi := congrFun h1 i
    change (S.metric 1).toBilinForm.dualBasis (S.metric.nondegenerate 1) bas i =
      (leftTransEquiv (I := I) x).symm
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) bx i) at hi
    exact ((leftTransEquiv (I := I) x).symm_apply_eq.1 hi.symm)
  rw [S.normSqCovDerivJ_eq_triple_sum_dualBasis x bx,
    S.normSqCovDerivJ_eq_triple_sum_dualBasis 1 bas]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hdx i, hdx k, hdx p]
  change S.tensorF x _ _ _ * S.tensorF x (mulInvariantVectorField (bas i) x)
      (mulInvariantVectorField (bas k) x) (mulInvariantVectorField (bas p) x) = _
  rw [leftInvariant_tensorF_eq_one J₀ b hnm nablaAlg hnabla _ _ _ x,
    leftInvariant_tensorF_eq_one J₀ b hnm nablaAlg hnabla _ _ _ x]

end NablaAlg
end LeftInvariantEval
end LeftInvariant

/-! ### 2. Flat Neutral Model Witness on `EuclideanSpace ℝ (Fin 4)` -/

section NeutralWitness

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def projE4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private def stdJ4CLM : E4 →L[ℝ] E4 :=
  (projE4 0).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 2) +
  (projE4 1).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 3) -
  (projE4 2).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 0) -
  (projE4 3).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 1)

private lemma stdJ4CLM_apply (v : E4) :
    stdJ4CLM v = WithLp.toLp 2 ![-v 2, -v 3, v 0, v 1] := by
  ext i
  fin_cases i <;>
    simp [stdJ4CLM, projE4, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]

/-- Standard pointwise almost complex structure on `EuclideanSpace ℝ (Fin 4)` with
`J(e₀) = e₂`, `J(e₁) = e₃`, `J(e₂) = -e₀`, `J(e₃) = -e₁`. -/
def stdAlmostComplex4 : TauCeti.AlmostComplexStructure (EuclideanSpace ℝ (Fin 4)) where
  toLinearMap := stdJ4CLM.toLinearMap
  square_neg := by
    ext v i
    change (stdJ4CLM (stdJ4CLM v)) i = -v i
    rw [stdJ4CLM_apply, stdJ4CLM_apply]
    fin_cases i <;> simp

@[simp, grind =] theorem stdAlmostComplex4_apply (v : EuclideanSpace ℝ (Fin 4)) :
    stdAlmostComplex4 v = WithLp.toLp 2 ![-v 2, -v 3, v 0, v 1] :=
  stdJ4CLM_apply v

/-- Standard neutral Norden bilinear form `g(u, v) = u₀ v₀ + u₁ v₁ - u₂ v₂ - u₃ v₃` on
`EuclideanSpace ℝ (Fin 4)` (signature `(2, 2)`). -/
def stdNordenBilin4 :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (projE4 0).smulRight (projE4 0) + (projE4 1).smulRight (projE4 1) -
  (projE4 2).smulRight (projE4 2) - (projE4 3).smulRight (projE4 3)

@[simp, grind =] theorem stdNordenBilin4_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    stdNordenBilin4 u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp only [stdNordenBilin4, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, projE4, EuclideanSpace.proj]; rfl

/-- `stdNordenBilin4` is a Norden metric compatible with `stdAlmostComplex4`. -/
theorem isNordenMetric_stdNordenBilin4 :
    stdAlmostComplex4.IsNordenMetric stdNordenBilin4.toBilinForm := by
  have hsym : stdNordenBilin4.toBilinForm.IsSymm :=
    ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, stdNordenBilin4_apply]; ring⟩
  have hnd : stdNordenBilin4.toBilinForm.Nondegenerate := by
    refine bilin_nondegenerate_of_isSymm hsym fun u hu ↦ ?_
    ext i
    have hi := hu (EuclideanSpace.basisFun (Fin 4) ℝ i)
    fin_cases i
    · simpa [stdNordenBilin4_apply] using hi
    · simpa [stdNordenBilin4_apply] using hi
    · have h2 : -(u 2) = 0 := by simpa [stdNordenBilin4_apply] using hi
      have h2' : u 2 = 0 := by linarith
      simpa using h2'
    · have h3 : -(u 3) = 0 := by simpa [stdNordenBilin4_apply] using hi
      have h3' : u 3 = 0 := by linarith
      simpa using h3'
  rw [TauCeti.AlmostComplexStructure.isNordenMetric_iff]
  refine ⟨hsym, hnd, fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, stdNordenBilin4_apply, stdAlmostComplex4_apply]
  simp; ring

/-- Constant flat neutral Norden metric on `EuclideanSpace ℝ (Fin 4)`. -/
def stdNordenMetric4 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection :=
    ⟨fun _ ↦ stdNordenBilin4, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := E4) (V := TangentSpace 𝓘(ℝ, E4)) (F₂ := E4 →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ)
        (c := fun _ ↦ stdNordenBilin4) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ := stdNordenBilin4 u
      change ((trivializationAt (E4 →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := isNordenMetric_stdNordenBilin4.isSymm
  nondegenerate _ := isNordenMetric_stdNordenBilin4.nondegenerate

@[simp, grind =] theorem stdNordenMetric4_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    stdNordenMetric4 x u v = stdNordenBilin4 u v := by rfl

private lemma stdJ4CLM_sq (v : EuclideanSpace ℝ (Fin 4)) : stdJ4CLM (stdJ4CLM v) = -v :=
  stdAlmostComplex4.apply_apply v

/-- Flat neutral Kähler–Norden structure on `EuclideanSpace ℝ (Fin 4)` of signature `(2, 2)`. -/
def stdNordenStructure4 :
    NordenStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) where
  toAlmostComplex := TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM stdJ4CLM_sq
  metric := stdNordenMetric4
  metric_apply_J_J x u v := by
    have hcu : TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM stdJ4CLM_sq x u = stdJ4CLM u :=
      TauCeti.SmoothAlmostComplexStructure.const_apply stdJ4CLM stdJ4CLM_sq x u
    have hcv : TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM stdJ4CLM_sq x v = stdJ4CLM v :=
      TauCeti.SmoothAlmostComplexStructure.const_apply stdJ4CLM stdJ4CLM_sq x v
    change stdNordenMetric4 x (TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM stdJ4CLM_sq x u)
        (TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM stdJ4CLM_sq x v) =
      -stdNordenMetric4 x u v
    rw [hcu, hcv]
    change stdNordenBilin4 (stdAlmostComplex4 u) (stdAlmostComplex4 v) = -stdNordenBilin4 u v
    exact isNordenMetric_stdNordenBilin4.apply_J_J u v

@[simp, grind =] theorem stdNordenStructure4_J_apply (x : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    stdNordenStructure4.J x v = stdAlmostComplex4 v := by
  change TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM stdJ4CLM_sq x v = stdJ4CLM v
  exact TauCeti.SmoothAlmostComplexStructure.const_apply stdJ4CLM stdJ4CLM_sq x v

@[simp, grind =] theorem stdNordenStructure4_metric_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    stdNordenStructure4.metric x u v = stdNordenBilin4 u v := stdNordenMetric4_apply x u v

theorem stdNordenStructure4_signature_metric (x : EuclideanSpace ℝ (Fin 4)) :
    stdNordenStructure4.metric.signature x = (2, 2) := by
  rw [stdNordenStructure4.signature_metric, NordenStructure.halfDim_def, finrank_euclideanSpace]
  norm_num

theorem stdNordenStructure4_cov_eq_flat :
    ∀ (x : EuclideanSpace ℝ (Fin 4))
      (Y : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y),
      MDiffAt (T% Y) x → ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
        stdNordenStructure4.cov Y x u =
          CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace ℝ (Fin 4)) Y x u := by
  have hlc : stdNordenStructure4.metric.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))) := by
    refine ⟨?_, CovariantDerivative.torsion_leviCivitaConnection_eq_zero _⟩
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro x Y Z hY hZ v
    have hfY : DifferentiableAt ℝ Y x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hfZ : DifferentiableAt ℝ Z x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hd := (stdNordenBilin4.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
      (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
    have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
    have hfun : (fun y ↦ stdNordenStructure4.metric y (Y y) (Z y)) =
        (fun p : E4 × E4 ↦ stdNordenBilin4 p.1 p.2) ∘ fun y ↦ (Y y, Z y) := rfl
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    change stdNordenBilin4 (Y x) (fderiv ℝ Z x v) + stdNordenBilin4 (fderiv ℝ Y x v) (Z x) =
      stdNordenBilin4 (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) E4 Y x v) (Z x) +
      stdNordenBilin4 (Y x) (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) E4 Z x v)
    change CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) E4 Y x v = fderiv ℝ Y x v at hY'
    change CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) E4 Z x v = fderiv ℝ Z x v at hZ'
    rw [hY', hZ', add_comm]
  intro x Y hY u
  exact stdNordenStructure4.isLeviCivitaConnection.uniqueness hlc hY u

/-- Flat neutral `ℝ⁴` is a Kähler–Norden (`𝒲₀`) manifold. -/
theorem isW0_stdNordenStructure4 : stdNordenStructure4.IsW0 := by
  rw [NordenStructure.isW0_iff]
  intro x u v w
  let v₀ : E4 := tangentSpaceCastModel 𝓘(ℝ, E4) x v
  let Y : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun _ ↦ v₀
  have hY : MDiffAt (T% Y) x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hJY : MDiffAt (T% fun y ↦ stdNordenStructure4.J y (Y y)) x :=
    stdNordenStructure4.toAlmostComplex.mdifferentiableAt_apply hY
  change stdNordenStructure4.tensorF x u (Y x) w = 0
  rw [stdNordenStructure4.tensorF_apply hY u w, stdNordenStructure4_cov_eq_flat x _ hJY u,
    stdNordenStructure4_cov_eq_flat x _ hY u]
  have h1 : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) (fun y : EuclideanSpace ℝ (Fin 4) ↦
        stdNordenStructure4.J y (Y y)) x u = 0 := by
    have hc : (fun y : EuclideanSpace ℝ (Fin 4) ↦ stdNordenStructure4.J y (Y y)) =
        fun _ : EuclideanSpace ℝ (Fin 4) ↦ (stdJ4CLM v₀ : E4) := funext fun y ↦ by
      change TauCeti.SmoothAlmostComplexStructure.const stdJ4CLM _ y v₀ = stdJ4CLM v₀
      exact TauCeti.SmoothAlmostComplexStructure.const_apply stdJ4CLM _ y v₀
    have hdiff : DifferentiableAt ℝ (fun _ : E4 ↦ (stdJ4CLM v₀ : E4)) x := differentiableAt_const _
    rw [hc]
    apply (tangentSpaceCastModel 𝓘(ℝ, E4) x).injective
    rw [map_zero]
    exact (leviCivitaConnection_eq_fderiv_model_space (x := x) hdiff u).trans
      (by rw [fderiv_const_apply]; rfl)
  have h2 : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) Y x u = 0 := by
    have hdiff : DifferentiableAt ℝ (fun _ : E4 ↦ v₀) x := differentiableAt_const _
    apply (tangentSpaceCastModel 𝓘(ℝ, E4) x).injective
    rw [map_zero]
    exact (leviCivitaConnection_eq_fderiv_model_space (V := fun _ ↦ v₀) (x := x)
      hdiff u).trans (by rw [fderiv_const_apply]; rfl)
  rw [h1, h2]
  simp only [map_zero, sub_zero, zero_apply]

theorem isW2_stdNordenStructure4 : stdNordenStructure4.IsW2 := isW0_stdNordenStructure4.isW2

theorem isW3_stdNordenStructure4 : stdNordenStructure4.IsW3 := isW0_stdNordenStructure4.isW3

theorem isIsotropicKahler_stdNordenStructure4 : stdNordenStructure4.IsIsotropicKahler :=
  isW0_stdNordenStructure4.isIsotropicKahler

end NeutralWitness

end Manifold
