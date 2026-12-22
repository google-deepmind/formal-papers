module

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Lie.UniversalCover
public import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Lie.InvariantVectorField.Commutation

/-!
# Left-Invariant Differential Forms, Symplectic Lie Groups, and Holonomy

Real manifold-level differential geometry of left-invariant differential forms on finite-dimensional
smooth real Lie groups `G` with Lie algebra `𝔤 = GroupLieAlgebra I G`.

## Main results

- **Left-invariant forms & Chevalley--Eilenberg**: `TauCeti.SmoothForm.IsLeftInvariant`,
  `TauCeti.leftInvariantOneForm`, `TauCeti.leftInvariantTwoForm`, Maurer--Cartan and
  Chevalley--Eilenberg exterior derivative formulas, and `isSymplectic` iff
  `LinearMap.IsSymplecticLieAlgebra`.
- **Symplectic, Frobenius & Hamiltonian Lie groups**: `TauCeti.IsSymplecticLieGroup`,
  `TauCeti.IsFrobeniusLieGroup`, `TauCeti.IsHamiltonianSymplecticLieGroup`,
  `TauCeti.IsMomentumCocycle`, local-diffeomorphism moment maps, and discrete closed zero subgroups.
- **Existence, affine holonomy & Chu identities**: existence for simply connected and Frobenius
  symplectic Lie groups, `TauCeti.affineCocycleRep`, `TauCeti.holonomyRep`, the Holonomy Triviality
  Theorem (`TauCeti.isHamiltonianSymplecticLieGroup_iff_holonomyRep_eq_one`), Chu affine-map
  derivative identities, the compact obstruction, and 2-torus / universal-cover witnesses.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

private lemma map_vec1 {α β : Type*} (f : α → β) (a : α) :
    (fun i ↦ f (![a] i)) = ![f a] := funext fun i ↦ by fin_cases i; rfl

private lemma map_vec2 {α β : Type*} (f : α → β) (a b : α) :
    (fun i ↦ f (![a, b] i)) = ![f a, f b] := funext fun i ↦ by fin_cases i <;> rfl

private lemma update_vec1 {α : Type*} (a b : α) : Function.update ![a] 0 b = ![b] :=
  funext fun i ↦ by fin_cases i; rfl

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-! ### 1. Left-Invariant Smooth Differential Forms and Chevalley--Eilenberg Formulas -/

section LeftInvariantForms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} [LieGroup I ∞ G]

namespace SmoothForm

/-- A smooth `k`-form `φ` on `G` is *left-invariant* if pullback by every `L_g` fixes `φ`. -/
def IsLeftInvariant (φ : SmoothForm I G F k) : Prop :=
  ∀ g : G, SmoothForm.mpullback (g * ·) contMDiff_mul_left φ = φ

/-- Characterization of `TauCeti.SmoothForm.IsLeftInvariant` via smooth pullback. -/
@[simp, grind =]
theorem isLeftInvariant_iff {φ : SmoothForm I G F k} :
    φ.IsLeftInvariant ↔ ∀ g : G, SmoothForm.mpullback (g * ·) contMDiff_mul_left φ = φ := Iff.rfl

/-- `φ` is left-invariant iff its evaluation on left-invariant vector fields is constant. -/
theorem isLeftInvariant_iff_apply_mulInvariantVectorField {φ : SmoothForm I G F k} :
    φ.IsLeftInvariant ↔ ∀ (g : G) (X : Fin k → GroupLieAlgebra I G),
      φ.val g (fun i ↦ mulInvariantVectorField (X i) g) = φ.val 1 X := by
  refine ⟨fun h g X ↦ ?_, fun h g ↦ SmoothBundleForm.ext fun x v ↦ ?_⟩
  · have h1 : (SmoothForm.mpullback (g * ·) contMDiff_mul_left φ).val 1 X = φ.val 1 X := by rw [h g]
    rw [SmoothForm.mpullback_apply] at h1
    have h2 : ∀ y : G, y = g → φ.val y (fun i ↦ mfderiv I I (g * ·) 1 (X i)) = φ.val 1 X →
        φ.val g (fun i ↦ mfderiv I I (g * ·) 1 (X i)) = φ.val 1 X := by rintro _ rfl h'; exact h'
    simpa only [GroupLieAlgebra.mulInvariantVectorField_apply] using h2 (g * 1) (mul_one g) h1
  · choose X hX using fun i ↦ exists_mulInvariantVectorField_eq (v i)
    rw [SmoothForm.mpullback_apply, show v = fun i ↦ mulInvariantVectorField (X i) x from
      funext fun i ↦ (hX i).symm]
    simp only [mfderiv_mul_left_mulInvariantVectorField, h (g * x) X, h x X]

/-- `φ` is left-invariant iff its value at `g` pulls back from `1` along `d(L_{g⁻¹})_g`. -/
theorem isLeftInvariant_iff_apply_mfderiv_inv_mul {φ : SmoothForm I G F k} :
    φ.IsLeftInvariant ↔ ∀ (g : G) (v : Fin k → TangentSpace I g),
      φ.val g v = φ.val 1 (fun i ↦ mfderiv I I (g⁻¹ * ·) g (v i)) := by
  rw [isLeftInvariant_iff_apply_mulInvariantVectorField]
  refine ⟨fun h g v ↦ ?_, fun h g X ↦ ?_⟩
  · conv_lhs => rw [show v = fun i ↦ mulInvariantVectorField (mfderiv I I (g⁻¹ * ·) g (v i)) g from
      funext fun i ↦ (mulInvariantVectorField_mfderiv_inv_mul (v i)).symm]
    exact h g _
  · rw [h g]; congr 1; funext i; exact mfderiv_inv_mul_mulInvariantVectorField (X i) g

/-- Evaluating a left-invariant smooth `2`-form on left-invariant vector fields recovers `σ₁`. -/
theorem IsLeftInvariant.eval₂_mulInvariantVectorField {σ : SmoothTwoForm I G}
    (hσ : σ.IsLeftInvariant) (g : G) (X Y : GroupLieAlgebra I G) :
    σ.eval₂ g (mulInvariantVectorField X g) (mulInvariantVectorField Y g) =
      σ.bilinFormAt 1 X Y := by
  have h := isLeftInvariant_iff_apply_mulInvariantVectorField.mp hσ g ![X, Y]
  rw [map_vec2 (fun Z ↦ mulInvariantVectorField Z g)] at h
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  exact h

/-- The exterior derivative of a left-invariant smooth form is left-invariant. -/
theorem IsLeftInvariant.mextDerivₗ {φ : SmoothForm I G F k} (hφ : φ.IsLeftInvariant) :
    (TauCeti.mextDerivₗ I k φ).IsLeftInvariant := fun g ↦ by
  rw [← SmoothForm.mextDerivₗ_mpullback, hφ g]

/-- The Lie derivative of any left-invariant smooth `k`-form along `ξ⁻` vanishes identically. -/
theorem IsLeftInvariant.mlieDerivForm_mulRightInvariantVectorField_eq_zero [FiniteDimensional ℝ E]
    {φ : SmoothForm I G F k} (hφ : φ.IsLeftInvariant) (ξ : GroupLieAlgebra I G) :
    mlieDerivForm (mulRightInvariantVectorField (I := I) ξ) φ.val = 0 := by
  funext g; ext v; choose X hX using fun i ↦ exists_mulInvariantVectorField_eq (v i)
  rw [show v = fun i ↦ mulInvariantVectorField (X i) g from funext fun i ↦ (hX i).symm,
    Pi.zero_apply, FunLike.coe_zero, Pi.zero_apply,
    mlieDerivForm_apply_vectorField (φ.mdifferentiableAt g)
      (fun i ↦ (contMDiff_mulInvariantVectorField_infty (X i)).mdifferentiable (by simp) g),
    show (fun y : G ↦ φ.val y (fun i ↦ mulInvariantVectorField (X i) y)) = fun _ ↦ φ.val 1 X from
      funext fun y ↦ isLeftInvariant_iff_apply_mulInvariantVectorField.mp hφ y X,
    mvfderiv_const, zero_apply, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField, Pi.zero_apply]
  exact (φ.val g).map_coord_zero i (Function.update_self i 0 _)

/-- A left-invariant smooth `2`-form is nondegenerate iff its value at `1` is nondegenerate. -/
theorem IsLeftInvariant.isNondegenerate_iff_bilinFormAt_one {σ : SmoothTwoForm I G}
    (hσ : σ.IsLeftInvariant) : σ.IsNondegenerate ↔ (σ.bilinFormAt 1).Nondegenerate := by
  refine ⟨fun h ↦ h.nondegenerate_bilinFormAt 1,
    fun h1 ↦ SmoothTwoForm.isNondegenerate_iff_separatingLeft.mpr fun g v hv ↦ ?_⟩
  refine mfderiv_inv_mul_injective g ?_
  rw [map_zero]
  refine h1.1 _ fun Y ↦ ?_
  have h := isLeftInvariant_iff_apply_mfderiv_inv_mul.mp hσ g ![v, mulInvariantVectorField Y g]
  rw [map_vec2 (mfderiv I I (g⁻¹ * ·) g), mfderiv_inv_mul_mulInvariantVectorField] at h
  exact (SmoothForm.bilinFormAt_apply σ 1 _ Y).trans
    ((SmoothBundleForm.eval₂_apply σ 1 _ Y).trans
      (h.symm.trans ((SmoothBundleForm.eval₂_apply σ g v _).symm.trans
        (hv (mulInvariantVectorField Y g)))))

end SmoothForm

private theorem contMDiffAt_mfderiv_inv_mul_comp_symmL (x₀ : G) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y : G ↦ (show E →L[ℝ] E from (mfderiv I I (y⁻¹ * ·) y).comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y))) x₀ := by
  refine (ContMDiffAt.mfderiv (I := I) (I' := I) (J := I) (m := ∞) (n := ∞)
    (fun x y : G ↦ x⁻¹ * y) (fun x : G ↦ x)
    (((contMDiff_inv I ∞).comp contMDiff_fst).mul contMDiff_snd).contMDiffAt
    contMDiffAt_id (by simp) (x₀ := x₀)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  ext v; simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hid : (trivializationAt E (TangentSpace I) (x₀⁻¹ * x₀)).continuousLinearMapAt ℝ (y⁻¹ * y) =
      ContinuousLinearMap.id ℝ E := by
    rw [inv_mul_cancel, inv_mul_cancel]; ext w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H (1 : G))]
    exact (tangentBundleCore I G).coordChange_self _ _ (mem_chart_source H (1 : G)) w
  exact (DFunLike.congr_fun hid _).symm

section FiniteDimConstructors

variable [FiniteDimensional ℝ E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The left-invariant smooth `k`-form on `G` determined by `A : 𝔤 [⋀^Fin k]→L[ℝ] F`. -/
def leftInvariantForm (A : GroupLieAlgebra I G [⋀^Fin k]→L[ℝ] F) : SmoothForm I G F k :=
  ⟨fun g ↦ A.compContinuousLinearMap (mfderiv I I (g⁻¹ * ·) g), by
    refine IsSmoothForm.mem_smoothBundleForms <|
      isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x₀ v ↦ ?_
    let ev : (E →L[ℝ] E) →L[ℝ] (Fin k → E) :=
      ContinuousLinearMap.pi fun i : Fin k ↦ ContinuousLinearMap.apply ℝ E (v i)
    exact ((show E [⋀^Fin k]→L[ℝ] F from A).contDiff (n := ∞)).comp_contMDiffAt
      ((ev.contDiff (n := ∞)).comp_contMDiffAt
        (contMDiffAt_mfderiv_inv_mul_comp_symmL (I := I) (G := G) x₀))⟩

/-- Evaluation of `leftInvariantForm A` at `g`. -/
@[simp, grind =]
theorem leftInvariantForm_apply (A : GroupLieAlgebra I G [⋀^Fin k]→L[ℝ] F) (g : G)
    (v : Fin k → TangentSpace I g) :
    (leftInvariantForm A).val g v = A (fun i ↦ mfderiv I I (g⁻¹ * ·) g (v i)) := rfl

/-- Every `leftInvariantForm A` is left-invariant. -/
theorem isLeftInvariant_leftInvariantForm (A : GroupLieAlgebra I G [⋀^Fin k]→L[ℝ] F) :
    (leftInvariantForm A).IsLeftInvariant :=
  SmoothForm.isLeftInvariant_iff_apply_mulInvariantVectorField.mpr fun g X ↦ by
    simp only [leftInvariantForm_apply, mfderiv_inv_mul_mulInvariantVectorField]
    congr 1; funext i; rw [show ((1 : G)⁻¹ * ·) = id by funext y; simp, mfderiv_id]; rfl

/-- The left-invariant smooth `1`-form on `G` generated by `α : Module.Dual ℝ 𝔤`. -/
def leftInvariantOneForm (α : Module.Dual ℝ (GroupLieAlgebra I G)) : SmoothForm I G ℝ 1 :=
  leftInvariantForm (ContinuousAlternatingMap.ofSubsingleton ℝ (GroupLieAlgebra I G) ℝ (0 : Fin 1)
    (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from α)))

/-- Evaluation of `leftInvariantOneForm α` at `g`. -/
@[simp, grind =]
theorem leftInvariantOneForm_apply (α : Module.Dual ℝ (GroupLieAlgebra I G)) (g : G)
    (v : TangentSpace I g) : (leftInvariantOneForm α).val g ![v] = α (mfderiv I I (g⁻¹ * ·) g v) :=
  rfl

/-- Value of `leftInvariantOneForm α` at the identity. -/
@[grind =]
theorem leftInvariantOneForm_one (α : Module.Dual ℝ (GroupLieAlgebra I G))
    (X : GroupLieAlgebra I G) : (leftInvariantOneForm α).val 1 ![X] = α X := by
  rw [leftInvariantOneForm_apply, show ((1 : G)⁻¹ * ·) = id by funext y; simp, mfderiv_id]; rfl

/-- Evaluating `leftInvariantOneForm α` on a left-invariant vector field recovers `α`. -/
@[grind =]
theorem leftInvariantOneForm_mulInvariantVectorField (α : Module.Dual ℝ (GroupLieAlgebra I G))
    (g : G) (X : GroupLieAlgebra I G) :
    (leftInvariantOneForm α).val g ![mulInvariantVectorField X g] = α X := by
  rw [leftInvariantOneForm_apply, mfderiv_inv_mul_mulInvariantVectorField]

/-- Every `leftInvariantOneForm α` is left-invariant. -/
theorem isLeftInvariant_leftInvariantOneForm (α : Module.Dual ℝ (GroupLieAlgebra I G)) :
    (leftInvariantOneForm α).IsLeftInvariant := isLeftInvariant_leftInvariantForm _

/-- Package an alternating bilinear form on `𝔤` as a continuous alternating `2`-form. -/
def bilinToContinuousAlternatingMap (Ω : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hΩ : Ω.IsAlt) : GroupLieAlgebra I G [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := Ω (v 0) (v 1)
  map_update_add' _ i _ _ := by fin_cases i <;> simp
  map_update_smul' _ i _ _ := by fin_cases i <;> simp
  cont := by
    let B : E →L[ℝ] E →L[ℝ] ℝ :=
      LinearMap.toContinuousBilinearMap (show LinearMap.BilinForm ℝ E from Ω)
    have hp : Continuous (fun v : Fin 2 → E ↦ (v 0, v 1)) :=
      (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
    exact B.isBoundedBilinearMap.continuous.comp hp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hv ▸ hΩ (v 0)
    · exact hv.symm ▸ hΩ (v 0)
    · exact absurd rfl hij

/-- The left-invariant smooth `2`-form on `G` generated by an alternating bilinear form `Ω`. -/
def leftInvariantTwoForm (Ω : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hΩ : Ω.IsAlt) :
    SmoothTwoForm I G := leftInvariantForm (bilinToContinuousAlternatingMap Ω hΩ)

/-- Evaluation of `leftInvariantTwoForm Ω hΩ` at `g`. -/
@[grind =]
theorem leftInvariantTwoForm_eval₂ (Ω : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hΩ : Ω.IsAlt) (g : G) (v w : TangentSpace I g) :
    (leftInvariantTwoForm Ω hΩ).eval₂ g v w =
      Ω (mfderiv I I (g⁻¹ * ·) g v) (mfderiv I I (g⁻¹ * ·) g w) := by
  rw [SmoothBundleForm.eval₂_apply, leftInvariantTwoForm, leftInvariantForm_apply]; rfl

/-- Value of `leftInvariantTwoForm Ω hΩ` at the identity. -/
@[simp, grind =]
theorem leftInvariantTwoForm_bilinFormAt_one (Ω : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hΩ : Ω.IsAlt) : (leftInvariantTwoForm Ω hΩ).bilinFormAt 1 = Ω := by
  ext X Y; rw [SmoothForm.bilinFormAt_apply, leftInvariantTwoForm_eval₂,
    show ((1 : G)⁻¹ * ·) = id by funext y; simp, mfderiv_id]; rfl

/-- Evaluating `leftInvariantTwoForm Ω hΩ` on left-invariant vector fields recovers `Ω`. -/
@[grind =]
theorem leftInvariantTwoForm_mulInvariantVectorField
    (Ω : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hΩ : Ω.IsAlt)
    (g : G) (X Y : GroupLieAlgebra I G) :
    (leftInvariantTwoForm Ω hΩ).eval₂ g (mulInvariantVectorField X g)
      (mulInvariantVectorField Y g) = Ω X Y := by
  rw [leftInvariantTwoForm_eval₂, mfderiv_inv_mul_mulInvariantVectorField,
    mfderiv_inv_mul_mulInvariantVectorField]

/-- Every `leftInvariantTwoForm Ω hΩ` is left-invariant. -/
theorem isLeftInvariant_leftInvariantTwoForm (Ω : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hΩ : Ω.IsAlt) : (leftInvariantTwoForm Ω hΩ).IsLeftInvariant :=
  isLeftInvariant_leftInvariantForm _

private lemma mlieBracket_mulInvariant_apply (g : G) (A B : GroupLieAlgebra I G) :
    VectorField.mlieBracket I (mulInvariantVectorField A) (mulInvariantVectorField B) g =
      mulInvariantVectorField ⁅A, B⁆ g := by
  rw [GroupLieAlgebra.bracket_def, ← mulInvariantVectorField_mlieBracket,
    mulInvariantVectorField_one]

/-- **Maurer--Cartan formula**: `(dν)_g(X⁺_g, Y⁺_g) = -ν_1([X, Y])` for left-invariant `ν`. -/
theorem SmoothForm.IsLeftInvariant.mextDeriv_one_mulInvariantVectorField {ν : SmoothForm I G ℝ 1}
    (hν : ν.IsLeftInvariant) (g : G) (X Y : GroupLieAlgebra I G) :
    mextDeriv ν.val g ![mulInvariantVectorField X g, mulInvariantVectorField Y g] =
      -ν.val 1 ![⁅X, Y⁆] := by
  rw [SmoothForm.mextDeriv_apply_one
    ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g)
    ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g)]
  have hconst (Z : GroupLieAlgebra I G) :
      (fun y : G ↦ ν.val y ![mulInvariantVectorField Z y]) = fun _ ↦ ν.val 1 ![Z] :=
          funext fun y ↦ by
    have h := SmoothForm.isLeftInvariant_iff_apply_mulInvariantVectorField.mp hν y ![Z]
    rwa [map_vec1 (fun W ↦ mulInvariantVectorField W y)] at h
  rw [hconst Y, hconst X, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero,
    zero_sub, mlieBracket_mulInvariant_apply, congrFun (hconst _) g]

/-- **Chevalley--Eilenberg formula**: `(dσ)_g(X⁺_g, Y⁺_g, Z⁺_g) = -∑_{cyc} σ₁([X, Y], Z)`. -/
theorem SmoothForm.IsLeftInvariant.mextDeriv_two_mulInvariantVectorField {σ : SmoothTwoForm I G}
    (hσ : σ.IsLeftInvariant) (g : G) (X Y Z : GroupLieAlgebra I G) :
    mextDeriv σ.val g
        ![mulInvariantVectorField X g, mulInvariantVectorField Y g, mulInvariantVectorField Z g] =
      -(σ.bilinFormAt 1 ⁅X, Y⁆ Z + σ.bilinFormAt 1 ⁅Y, Z⁆ X + σ.bilinFormAt 1 ⁅Z, X⁆ Y) := by
  rw [SmoothForm.mextDeriv_apply_two
    ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g)
    ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g)
    ((contMDiff_mulInvariantVectorField_infty Z).mdifferentiable (by simp) g)]
  have hconst (A B : GroupLieAlgebra I G) :
      (fun y : G ↦ σ.val y ![mulInvariantVectorField A y, mulInvariantVectorField B y]) =
        fun _ ↦ σ.bilinFormAt 1 A B := funext fun y ↦ by
    rw [← SmoothBundleForm.eval₂_apply, hσ.eval₂_mulInvariantVectorField]
  rw [hconst Y Z, hconst X Z, hconst X Y, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply, mlieBracket_mulInvariant_apply,
    mlieBracket_mulInvariant_apply, mlieBracket_mulInvariant_apply, ← SmoothBundleForm.eval₂_apply,
    hσ.eval₂_mulInvariantVectorField g ⁅X, Y⁆ Z, ← SmoothBundleForm.eval₂_apply,
    hσ.eval₂_mulInvariantVectorField g ⁅X, Z⁆ Y, ← SmoothBundleForm.eval₂_apply,
    hσ.eval₂_mulInvariantVectorField g ⁅Y, Z⁆ X, ← lie_skew Z X, map_neg, LinearMap.neg_apply]
  ring

/-- A left-invariant smooth `2`-form is closed iff its value at `1` is a Lie `2`-cocycle. -/
theorem SmoothForm.IsLeftInvariant.isClosed_iff_isLieTwoCocycle {σ : SmoothTwoForm I G}
    (hσ : σ.IsLeftInvariant) : σ.IsClosed ↔ (σ.bilinFormAt 1).IsLieTwoCocycle := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero,
    LinearMap.BilinForm.isLieTwoCocycle_iff]
  refine ⟨fun h X Y Z ↦ ?_, fun h g ↦ ?_⟩
  · have h1 : mextDeriv σ.val 1 ![mulInvariantVectorField X 1, mulInvariantVectorField Y 1,
        mulInvariantVectorField Z 1] = 0 := by
      simpa only [mulInvariantVectorField_one, FunLike.coe_zero,
        Pi.zero_apply] using DFunLike.congr_fun (h 1) ![X, Y, Z]
    rwa [hσ.mextDeriv_two_mulInvariantVectorField 1 X Y Z, neg_eq_zero] at h1
  · ext v
    obtain ⟨X, hX⟩ := exists_mulInvariantVectorField_eq (v 0)
    obtain ⟨Y, hY⟩ := exists_mulInvariantVectorField_eq (v 1)
    obtain ⟨Z, hZ⟩ := exists_mulInvariantVectorField_eq (v 2)
    rw [show v = ![mulInvariantVectorField X g, mulInvariantVectorField Y g,
      mulInvariantVectorField Z g] from funext fun i ↦ by fin_cases i <;> simp [hX, hY, hZ],
      hσ.mextDeriv_two_mulInvariantVectorField g X Y Z, h X Y Z, neg_zero]; rfl

/-- A left-invariant smooth `2`-form is symplectic iff `(𝔤, σ₁)` is a symplectic Lie algebra. -/
theorem SmoothForm.IsLeftInvariant.isSymplectic_iff_isSymplecticLieAlgebra {σ : SmoothTwoForm I G}
    (hσ : σ.IsLeftInvariant) :
    σ.IsSymplectic ↔ LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket ℝ
      (GroupLieAlgebra I G)) (σ.bilinFormAt 1) := by
  rw [LinearMap.isSymplecticLieAlgebra_lieBracket_iff, ← hσ.isNondegenerate_iff_bilinFormAt_one,
    ← hσ.isClosed_iff_isLieTwoCocycle]
  exact ⟨fun h ↦ ⟨SmoothForm.isAlt_bilinFormAt σ 1, h.isNondegenerate, h.isClosed⟩,
    fun h ↦ ⟨h.2.2, h.2.1⟩⟩

end FiniteDimConstructors

end LeftInvariantForms

/-! ### 2. Symplectic, Frobenius, and Hamiltonian Symplectic Lie Groups & Momentum-Cocycles -/

section SymplecticLieGroups

variable [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Right-invariant vector fields express via left-invariant ones: `ξ⁻_g = (Ad_{g⁻¹} ξ)⁺_g`. -/
theorem mulRightInvariantVectorField_eq_mulInvariantVectorField
    (ξ : GroupLieAlgebra I G) (g : G) :
    mulRightInvariantVectorField (I := I) ξ g =
      mulInvariantVectorField (Lie.adjointContinuousLinearMap (I := I) g⁻¹ ξ) g := by
  have h := Lie.mfderiv_mul_right_mulInvariantVectorField (I := I) g 1 ξ
  rw [mulInvariantVectorField_one, one_mul] at h; rw [mulRightInvariantVectorField_apply]; exact h

/-- A Lie group `(G, σ)` is a *symplectic Lie group* if `σ` is left-invariant and symplectic. -/
def IsSymplecticLieGroup (σ : SmoothTwoForm I G) : Prop := σ.IsLeftInvariant ∧ σ.IsSymplectic

/-- Characterization of `TauCeti.IsSymplecticLieGroup`. -/
@[simp, grind =]
theorem isSymplecticLieGroup_iff {σ : SmoothTwoForm I G} :
    IsSymplecticLieGroup σ ↔ σ.IsLeftInvariant ∧ σ.IsSymplectic := Iff.rfl

/-- A Lie group `(G, σ)` is *Frobenius* if `σ` is nondegenerate and equals `dν` for left-invariant
`ν`. -/
def IsFrobeniusLieGroup (σ : SmoothTwoForm I G) : Prop :=
  σ.IsNondegenerate ∧ ∃ ν : SmoothForm I G ℝ 1, ν.IsLeftInvariant ∧ mextDeriv ν.val = σ.val

/-- Characterization of `TauCeti.IsFrobeniusLieGroup`. -/
@[simp, grind =]
theorem isFrobeniusLieGroup_iff {σ : SmoothTwoForm I G} :
    IsFrobeniusLieGroup σ ↔
      σ.IsNondegenerate ∧ ∃ ν : SmoothForm I G ℝ 1, ν.IsLeftInvariant ∧ mextDeriv ν.val = σ.val :=
  Iff.rfl

/-- Every Frobenius Lie group is a symplectic Lie group. -/
theorem IsFrobeniusLieGroup.isSymplecticLieGroup {σ : SmoothTwoForm I G}
    (h : IsFrobeniusLieGroup σ) : IsSymplecticLieGroup σ := by
  obtain ⟨hnd, ν, hν, hνσ⟩ := h
  have hσeq : σ = TauCeti.mextDerivₗ I 1 ν :=
    Subtype.ext (hνσ.symm.trans (mextDerivₗ_apply I 1 ν).symm)
  exact ⟨hσeq ▸ hν.mextDerivₗ, ⟨hσeq ▸ SmoothForm.isClosed_mextDerivₗ ν, hnd⟩⟩

section FiniteDimMomentum

variable [FiniteDimensional ℝ E]

/-- A symplectic Lie group `(G, σ)` is *Hamiltonian* if left translation admits a moment map. -/
def IsHamiltonianSymplecticLieGroup (σ : SmoothTwoForm I G) : Prop :=
  IsSymplecticLieGroup σ ∧
    ∃ J : G → Module.Dual ℝ (GroupLieAlgebra I G),
      σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J

/-- Characterization of `TauCeti.IsHamiltonianSymplecticLieGroup`. -/
@[simp, grind =]
theorem isHamiltonianSymplecticLieGroup_iff {σ : SmoothTwoForm I G} :
    IsHamiltonianSymplecticLieGroup σ ↔
      IsSymplecticLieGroup σ ∧
        ∃ J : G → Module.Dual ℝ (GroupLieAlgebra I G),
          σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J := Iff.rfl

/-- A *momentum-cocycle* is a moment map `J : G → 𝔤*` for `L_G` with `momentDefect J g h = J g`. -/
def IsMomentumCocycle (σ : SmoothTwoForm I G)
    (J : G → Module.Dual ℝ (GroupLieAlgebra I G)) : Prop :=
  σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J ∧
    ∀ g h : G, momentDefect J g h = J g

/-- Characterization of `TauCeti.IsMomentumCocycle`. -/
@[simp, grind =]
theorem isMomentumCocycle_iff {σ : SmoothTwoForm I G}
    {J : G → Module.Dual ℝ (GroupLieAlgebra I G)} :
    IsMomentumCocycle σ J ↔
      σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J ∧
        ∀ g h : G, momentDefect J g h = J g := Iff.rfl

variable {σ : SmoothTwoForm I G} {J : G → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- Every momentum-cocycle vanishes at the identity. -/
theorem IsMomentumCocycle.apply_one (hJ : IsMomentumCocycle σ J) : J 1 = 0 := by
  have h := hJ.2 1 1
  simp only [momentDefect_def, smul_eq_mul, mul_one, map_one, one_apply_eq_self, sub_self] at h
  exact h.symm

/-- **The momentum-cocycle identity**: `J (g * h) = J g + Ad*_g (J h)`. -/
theorem IsMomentumCocycle.apply_mul (hJ : IsMomentumCocycle σ J) (g h : G) :
    J (g * h) = J g + Lie.coadjointRepresentation ℝ I G g (J h) := by
  have hd := hJ.2 g h; rw [momentDefect_def, smul_eq_mul] at hd; exact eq_add_of_sub_eq hd

/-- On a connected Lie group, a momentum-cocycle is uniquely determined by `σ`. -/
theorem IsMomentumCocycle.eq_of_isMomentumCocycle [PreconnectedSpace G]
    {J₁ J₂ : G → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h₁ : IsMomentumCocycle σ J₁) (h₂ : IsMomentumCocycle σ J₂) : J₁ = J₂ := by
  obtain ⟨ν, hν⟩ := h₁.1.isMomentMap_iff_exists_eq_add.mp h₂.1
  have hν0 : ν = 0 := by
    have h1 := congrFun hν 1; rw [h₁.apply_one, h₂.apply_one, zero_add] at h1; exact h1.symm
  funext g; rw [congrFun hν g, hν0, add_zero]

/-- On a connected Lie group with left-invariant `σ`, `g ↦ J g - J 1` is a momentum-cocycle. -/
theorem SmoothTwoForm.IsMomentMap.isMomentumCocycle_sub_one [PreconnectedSpace G]
    (hσ : σ.IsLeftInvariant) (hJ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J) :
    IsMomentumCocycle σ (fun g ↦ J g - J 1) := by
  have hJ' : σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) (fun g ↦ J g - J 1) := by
    simpa [sub_eq_add_neg] using hJ.add_const (-J 1)
  exact ⟨hJ', fun g h ↦ by
    simpa [momentDefect_def, smul_eq_mul, mul_one, sub_self, map_zero, sub_zero] using
      hJ'.momentDefect_eq (hσ g) h 1⟩

/-- On a connected Lie group with left-invariant `σ`, a moment map is a cocycle iff `J 1 = 0`. -/
theorem isMomentumCocycle_iff_apply_one [PreconnectedSpace G] (hσ : σ.IsLeftInvariant) :
    IsMomentumCocycle σ J ↔
      σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J ∧ J 1 = 0 :=
  ⟨fun h ↦ ⟨h.1, h.apply_one⟩, fun ⟨hJ, h1⟩ ↦ by
    simpa [h1, sub_zero] using hJ.isMomentumCocycle_sub_one hσ⟩

/-- A connected symplectic Lie group is Hamiltonian iff it admits a momentum-cocycle. -/
theorem isHamiltonianSymplecticLieGroup_iff_exists_isMomentumCocycle [PreconnectedSpace G] :
    IsHamiltonianSymplecticLieGroup σ ↔ IsSymplecticLieGroup σ ∧ ∃ J, IsMomentumCocycle σ J :=
  ⟨fun ⟨hσ, J, hJ⟩ ↦ ⟨hσ, fun g ↦ J g - J 1, hJ.isMomentumCocycle_sub_one hσ.1⟩,
    fun ⟨hσ, J, hJ⟩ ↦ ⟨hσ, J, hJ.1⟩⟩

omit [LieGroup I ∞ G] in
/-- Package a moment map `J : G → 𝔤*` as a map into `StrongDual ℝ E`. -/
def momentMapStrongDual (J : G → Module.Dual ℝ (GroupLieAlgebra I G)) (g : G) :
    StrongDual ℝ E := LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from J g)

/-- The differential of a moment map for `L_G` on a nondegenerate `2`-form is bijective. -/
theorem SmoothTwoForm.IsMomentMap.differential_bijective_of_isNondegenerate
    (hnd : σ.IsNondegenerate) (hJ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J)
    (g : G) : Function.Bijective (hJ.differential g) := by
  have horb : (InfinitesimalAction.fundamental I G I G).orbitTangent g = ⊤ := eq_top_iff.mpr
    fun v _ ↦ by
      let w : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g v
      refine (InfinitesimalAction.mem_orbitTangent_iff ..).mpr
        ⟨Lie.adjointContinuousLinearMap (I := I) g w, ?_⟩
      rw [InfinitesimalAction.fundamental_apply,
        fundamentalVectorField_eq_mulRightInvariantVectorField,
        mulRightInvariantVectorField_eq_mulInvariantVectorField,
        ← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul, inv_mul_cancel,
        Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
      exact mulInvariantVectorField_mfderiv_inv_mul v
  have hker : LinearMap.ker (hJ.differential g) = ⊥ := by
    rw [hJ.ker_differential, horb]; ext v
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, forall_true_left,
      Submodule.mem_bot]
    exact ⟨fun h ↦ (hnd.nondegenerate_bilinFormAt g).2 v h, fun hv w ↦ by rw [hv, map_zero]⟩
  have hinj := LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; rfl)).mp hinj⟩

/-- The differential of a moment map for left translation as `T_g G ≃ₗ[ℝ] 𝔤*`. -/
def SmoothTwoForm.IsMomentMap.differentialEquiv (hnd : σ.IsNondegenerate)
    (hJ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J) (g : G) :
    TangentSpace I g ≃ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) :=
  LinearEquiv.ofBijective (hJ.differential g) (hJ.differential_bijective_of_isNondegenerate hnd g)

/-- The `StrongDual`-valued version of a moment map is smooth. -/
theorem SmoothTwoForm.IsMomentMap.contMDiff_momentMapStrongDual
    (hJ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J) :
    ContMDiff I 𝓘(ℝ, StrongDual ℝ E) ∞ (momentMapStrongDual J) := by
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  rw [show momentMapStrongDual J = fun g ↦ ∑ i, ((fun x ↦ J x (b i)) • fun _ : G ↦
      LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from b.coord i)) g from funext fun g ↦ by
    ext v; let v' : GroupLieAlgebra I G := v
    change (J g) v' = (∑ i, J g (b i) •
      LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from b.coord i)) v
    conv_lhs => rw [← b.sum_repr v']
    simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  exact ContMDiff.sum fun i _ ↦ (hJ.contMDiff (b i)).smul contMDiff_const

/-- Every moment map for `L_G` on a nondegenerate `2`-form is a local diffeomorphism. -/
theorem SmoothTwoForm.IsMomentMap.isLocalDiffeomorph_momentMapStrongDual [BoundarylessManifold I G]
    (hnd : σ.IsNondegenerate) (hJ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I G) J) :
    IsLocalDiffeomorph I 𝓘(ℝ, StrongDual ℝ E) ∞ (momentMapStrongDual J) := by
  refine isLocalDiffeomorph_of_mfderiv_eq hJ.contMDiff_momentMapStrongDual (by simp) fun g ↦ ?_
  let toStrong : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun α ↦ LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from α)
      invFun := fun α ↦ (α : E →ₗ[ℝ] ℝ), map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨((hJ.differentialEquiv hnd g).trans toStrong).toContinuousLinearEquiv, ?_⟩
  ext v; change (toStrong (hJ.differential g v) : StrongDual ℝ E) =
    (show StrongDual ℝ E from mfderiv I 𝓘(ℝ, StrongDual ℝ E) (momentMapStrongDual J) g v)
  ext ξ; let ξ' : GroupLieAlgebra I G := ξ
  have heval : HasMFDerivAt I 𝓘(ℝ) (fun y : G ↦ J y ξ') g
      ((ContinuousLinearMap.apply ℝ ℝ ξ).comp
        (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (momentMapStrongDual J) g)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.hasMFDerivAt).comp g
      (hJ.contMDiff_momentMapStrongDual.mdifferentiable (by simp) g).hasMFDerivAt
  rw [show toStrong (hJ.differential g v) ξ = hJ.differential g v ξ' from rfl,
    hJ.differential_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, heval.mfderiv]; rfl

/-- The zero locus `D = {g ∈ G | J g = 0}` of a momentum-cocycle is a subgroup of `G`. -/
def IsMomentumCocycle.zeroSubgroup (hJ : IsMomentumCocycle σ J) : Subgroup G where
  carrier := {g | J g = 0}
  one_mem' := hJ.apply_one
  mul_mem' {a b} ha hb := by change J (a * b) = 0; rw [hJ.apply_mul, ha, hb, map_zero, add_zero]
  inv_mem' {a} ha := by
    have h1 : J (a * a⁻¹) = 0 := by rw [mul_inv_cancel, hJ.apply_one]
    rw [hJ.apply_mul, ha, zero_add] at h1
    simpa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_zero] using
      congrArg (Lie.coadjointRepresentation ℝ I G a⁻¹) h1

/-- Membership in `zeroSubgroup` is vanishing of the momentum-cocycle. -/
@[simp, grind =]
theorem IsMomentumCocycle.mem_zeroSubgroup_iff (hJ : IsMomentumCocycle σ J) (g : G) :
    g ∈ hJ.zeroSubgroup ↔ J g = 0 := Iff.rfl

/-- The zero subgroup of a momentum-cocycle is closed in `G`. -/
theorem IsMomentumCocycle.isClosed_zeroSubgroup (hJ : IsMomentumCocycle σ J) :
    IsClosed (hJ.zeroSubgroup : Set G) := by
  rw [show (hJ.zeroSubgroup : Set G) = momentMapStrongDual J ⁻¹' {0} from Set.ext fun g ↦ by
    simp only [SetLike.mem_coe, hJ.mem_zeroSubgroup_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by ext v; exact DFunLike.congr_fun h v,
      fun h ↦ by ext v; exact DFunLike.congr_fun h v⟩]
  exact isClosed_singleton.preimage hJ.1.contMDiff_momentMapStrongDual.continuous

/-- The zero subgroup of a momentum-cocycle on a nondegenerate `2`-form is discrete. -/
theorem IsMomentumCocycle.discreteTopology_zeroSubgroup [BoundarylessManifold I G]
    (hnd : σ.IsNondegenerate) (hJ : IsMomentumCocycle σ J) : DiscreteTopology hJ.zeroSubgroup := by
  rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨g, hg⟩
  obtain ⟨t, ht, hinj⟩ := (hJ.1.isLocalDiffeomorph_momentMapStrongDual hnd g).exists_mem_nhds_injOn
  obtain ⟨U, hUt, hUopen, hgU⟩ := mem_nhds_iff.mp ht
  refine isOpen_induced_iff.mpr ⟨U, hUopen, Set.ext fun ⟨y, hy⟩ ↦ ?_⟩
  simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
  refine ⟨fun hyU ↦ hinj (hUt hyU) (hUt hgU) ?_, fun hyx ↦ hyx ▸ hgU⟩
  ext v; change J y v = J g v
  rw [(hJ.mem_zeroSubgroup_iff y).mp hy, (hJ.mem_zeroSubgroup_iff g).mp hg]

end FiniteDimMomentum

end SymplecticLieGroups

/-! ### 3. Simply Connected and Frobenius Symplectic Lie Groups Are Hamiltonian -/

section Existence

variable [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Every simply connected symplectic Lie group admits a unique momentum-cocycle. -/
theorem IsSymplecticLieGroup.existsUnique_isMomentumCocycle_of_simplyConnectedSpace
    [FiniteDimensional ℝ E] [SimplyConnectedSpace G] [T2Space G] {σ : SmoothTwoForm I G}
    (hσ : IsSymplecticLieGroup σ) :
    ∃! J : G → Module.Dual ℝ (GroupLieAlgebra I G), IsMomentumCocycle σ J := by
  have hprim (ξ : GroupLieAlgebra I G) : ∃ f : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f 1 = 0 ∧
      σ.IsHamiltonianVectorField f (mulRightInvariantVectorField (I := I) ξ) := by
    have hV := contMDiff_mulRightInvariantVectorField_infty (I := I) (G := G) ξ
    have hcl : mextDeriv (RoughForm.interior (mulRightInvariantVectorField (I := I) ξ) σ.val) = 0 :=
      by rw [← SmoothForm.mlieDerivForm_eq_mextDeriv_interior (hV.mdifferentiable (by simp))
        hσ.2.isClosed, hσ.1.mlieDerivForm_mulRightInvariantVectorField_eq_zero]
    obtain ⟨ψ, hψs, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (I := I) (r := ⊤)
      (by simp) (σ.isSmoothForm.interior hV) hcl
    let f₀ : G → ℝ := fun g ↦ ψ g 0
    have hψeq : ψ = RoughForm.ofFunction I f₀ := RoughForm.eq_ofFunction ψ
    have hf₀ : ContMDiff I 𝓘(ℝ) ∞ f₀ := isSmoothForm_ofFunction_iff.mp (hψeq ▸ hψs)
    refine ⟨f₀ - fun _ ↦ f₀ 1, hf₀.sub contMDiff_const, sub_self _,
      SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun g v ↦ ?_⟩
    have hd : mextDeriv (RoughForm.ofFunction I f₀) g ![v] =
        RoughForm.interior (mulRightInvariantVectorField (I := I) ξ) σ.val g ![v] := by
      rw [← hψeq, hdψ]
    rw [mextDeriv_ofFunction_apply, RoughForm.interior_apply] at hd
    rw [mvfderiv_sub (hf₀.mdifferentiable (by simp) g) mdifferentiableAt_const, mvfderiv_const,
      sub_zero, SmoothBundleForm.eval₂_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]; exact hd.symm
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  choose f hf_sm hf_one hf_ham using fun i ↦ hprim (b i)
  let J : G → Module.Dual ℝ (GroupLieAlgebra I G) := fun g ↦
    { toFun := fun ξ ↦ ∑ i, b.repr ξ i * f i g
      map_add' := fun _ _ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, mul_assoc, Finset.mul_sum] }
  have hJ : IsMomentumCocycle σ J :=
    (isMomentumCocycle_iff_apply_one hσ.1).mpr ⟨SmoothTwoForm.isMomentMap_iff.mpr fun ξ ↦
      ⟨by change ContMDiff I 𝓘(ℝ) ∞ fun g ↦ ∑ i, (fun _ ↦ b.repr ξ i) g * f i g
          exact ContMDiff.sum fun i _ ↦ contMDiff_const.mul (hf_sm i),
        SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun g v ↦ by
          let L : Fin (Module.finrank ℝ (GroupLieAlgebra I G)) → TangentSpace I g →L[ℝ] ℝ :=
            fun i ↦ b.repr ξ i • (mfderiv I 𝓘(ℝ) (f i) g : TangentSpace I g →L[ℝ] ℝ)
          have hsum : HasMFDerivAt I 𝓘(ℝ) (∑ i, b.repr ξ i • f i) g (∑ i, L i) :=
            HasMFDerivAt.sum fun i _ ↦
              ((hf_sm i).mdifferentiable (by simp) g).hasMFDerivAt.const_smul (b.repr ξ i)
          rw [show (fun y ↦ J y ξ) = ∑ i, b.repr ξ i • f i from
              funext fun y ↦ by simp [J, Finset.sum_apply],
            mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
            hsum.mfderiv, InfinitesimalAction.fundamental_apply,
            fundamentalVectorField_eq_mulRightInvariantVectorField, ← SmoothForm.bilinFormAt_apply,
            show mulRightInvariantVectorField (I := I) ξ g =
              ∑ i, b.repr ξ i • mulRightInvariantVectorField (I := I) (b i) g from by
                conv_lhs => rw [← b.sum_repr ξ]
                simp only [mulRightInvariantVectorField_apply, map_sum, map_smul]; rfl,
            map_sum, LinearMap.sum_apply]
          change ∑ i, _ = (∑ i, L i) v; rw [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, SmoothForm.bilinFormAt_apply,
            (SmoothTwoForm.isHamiltonianVectorField_iff.mp (hf_ham i)) g v,
            mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            NormedSpace.fromTangentSpace_apply]; rfl⟩,
      by ext ξ; simp [J, hf_one]⟩
  exact ⟨J, hJ, fun J' hJ' ↦ hJ'.eq_of_isMomentumCocycle hJ⟩

/-- Every simply connected symplectic Lie group is Hamiltonian. -/
theorem IsSymplecticLieGroup.isHamiltonianSymplecticLieGroup_of_simplyConnectedSpace
    [FiniteDimensional ℝ E] [SimplyConnectedSpace G] [T2Space G] {σ : SmoothTwoForm I G}
    (hσ : IsSymplecticLieGroup σ) : IsHamiltonianSymplecticLieGroup σ :=
  let ⟨J, hJ, _⟩ := hσ.existsUnique_isMomentumCocycle_of_simplyConnectedSpace; ⟨hσ, J, hJ.1⟩

/-- The canonical coadjoint-equivariant moment map `J_ν(g)(ξ) = -ν_g(ξ⁻_g)` for a `1`-form `ν`. -/
def frobeniusMomentMap (ν : SmoothForm I G ℝ 1) (g : G) : Module.Dual ℝ (GroupLieAlgebra I G) where
  toFun ξ := -ν.val g ![mulRightInvariantVectorField (I := I) ξ g]
  map_add' ξ η := by
    have h := (ν.val g).map_update_add ![mulRightInvariantVectorField (I := I) ξ g] 0
      (mulRightInvariantVectorField (I := I) ξ g) (mulRightInvariantVectorField (I := I) η g)
    rw [update_vec1, update_vec1, update_vec1,
      show mulRightInvariantVectorField (I := I) ξ g + mulRightInvariantVectorField (I := I) η g =
        mulRightInvariantVectorField (I := I) (ξ + η) g from by
          simp only [mulRightInvariantVectorField_apply, map_add]; rfl] at h
    rw [h, neg_add]
  map_smul' c ξ := by
    have h := (ν.val g).map_update_smul ![mulRightInvariantVectorField (I := I) ξ g] 0 c
      (mulRightInvariantVectorField (I := I) ξ g)
    rw [update_vec1, update_vec1, show c • mulRightInvariantVectorField (I := I) ξ g =
      mulRightInvariantVectorField (I := I) (c • ξ) g from by
        simp only [mulRightInvariantVectorField_apply, map_smul]; rfl] at h
    rw [h, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_neg]

/-- Evaluation of `frobeniusMomentMap`. -/
@[simp, grind =]
theorem frobeniusMomentMap_apply (ν : SmoothForm I G ℝ 1) (g : G) (ξ : GroupLieAlgebra I G) :
    frobeniusMomentMap ν g ξ = -ν.val g ![mulRightInvariantVectorField (I := I) ξ g] := rfl

/-- For a left-invariant `1`-form `ν`, `frobeniusMomentMap ν g = Ad*_g (frobeniusMomentMap ν 1)`. -/
theorem frobeniusMomentMap_eq_coadjointRepresentation {ν : SmoothForm I G ℝ 1}
    (hν : ν.IsLeftInvariant) (g : G) :
    frobeniusMomentMap ν g = Lie.coadjointRepresentation ℝ I G g (frobeniusMomentMap ν 1) := by
  ext ξ; rw [frobeniusMomentMap_apply, mulRightInvariantVectorField_eq_mulInvariantVectorField]
  have h := SmoothForm.isLeftInvariant_iff_apply_mulInvariantVectorField.mp hν g
    ![Lie.adjointContinuousLinearMap (I := I) g⁻¹ ξ]
  rw [map_vec1 (fun W ↦ mulInvariantVectorField W g)] at h
  rw [h, Lie.coadjointRepresentation_apply, frobeniusMomentMap_apply,
    mulRightInvariantVectorField_one]

/-- If `σ = dν` for a left-invariant `1`-form `ν`, then `frobeniusMomentMap ν` is a
coadjoint-equivariant smooth moment map for `L_G`. -/
theorem isEquivariantMomentMap_frobeniusMomentMap [FiniteDimensional ℝ E] {σ : SmoothTwoForm I G}
    {ν : SmoothForm I G ℝ 1} (hν : ν.IsLeftInvariant) (hνσ : mextDeriv ν.val = σ.val) :
    σ.IsEquivariantMomentMap (frobeniusMomentMap ν) := by
  refine ⟨SmoothTwoForm.isMomentMap_iff.mpr fun ξ ↦ ⟨?_, ?_⟩, fun g h ↦ ?_⟩
  · rw [show (fun g ↦ frobeniusMomentMap ν g ξ) =
      fun g ↦ Lie.coadjointRepresentation ℝ I G g (frobeniusMomentMap ν 1) ξ from
      funext fun g ↦ DFunLike.congr_fun (frobeniusMomentMap_eq_coadjointRepresentation hν g) ξ]
    exact Lie.contMDiff_coadjointRepresentation_apply _ _
  · rw [SmoothTwoForm.isHamiltonianVectorField_iff]; intro g v
    let f : G → ℝ := fun y ↦ ν.val y ![mulRightInvariantVectorField (I := I) ξ y]
    have hcartan := mlieDerivForm_apply_eq_mextDeriv_add (I := I) (φ := ν.val) (f := f)
      (V := mulRightInvariantVectorField (I := I) ξ) (fun _ ↦ rfl) (ν.mdifferentiableAt g)
      ((contMDiff_mulRightInvariantVectorField_infty ξ).mdifferentiable (by simp) g) v
    rw [hν.mlieDerivForm_mulRightInvariantVectorField_eq_zero ξ, Pi.zero_apply,
      FunLike.coe_zero, Pi.zero_apply, hνσ] at hcartan
    change _ = mvfderiv I (-f) g v
    rw [mvfderiv_neg, neg_apply, InfinitesimalAction.fundamental_apply,
      fundamentalVectorField_eq_mulRightInvariantVectorField, SmoothBundleForm.eval₂_apply]
    linarith
  · rw [smul_eq_mul, frobeniusMomentMap_eq_coadjointRepresentation hν (g * h),
      frobeniusMomentMap_eq_coadjointRepresentation hν h, map_mul, mul_apply_eq_comp]

/-- Every Frobenius Lie group is a Hamiltonian symplectic Lie group. -/
theorem IsFrobeniusLieGroup.isHamiltonianSymplecticLieGroup [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I G} (h : IsFrobeniusLieGroup σ) : IsHamiltonianSymplecticLieGroup σ := by
  have hsymp := h.isSymplecticLieGroup; obtain ⟨-, ν, hν, hνσ⟩ := h
  exact ⟨hsymp, frobeniusMomentMap ν,
    (isEquivariantMomentMap_frobeniusMomentMap hν hνσ).toIsMomentMap⟩

end Existence

/-! ### 4. Affine Cocycle Representation and Universal-Cover Holonomy -/

section Holonomy

variable [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The affine representation `g ↦ (α ↦ Ad*_g α + J g)` of `G` on `𝔤*` for a momentum-cocycle. -/
def affineCocycleRep [FiniteDimensional ℝ E] {σ : SmoothTwoForm I G}
    {J : G → Module.Dual ℝ (GroupLieAlgebra I G)} (hJ : IsMomentumCocycle σ J) :
    G →* (Module.Dual ℝ (GroupLieAlgebra I G) ≃ᵃ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G)) where
  toFun g := AffineEquiv.mk' (fun α ↦ Lie.coadjointRepresentation ℝ I G g α + J g)
    (LinearEquiv.ofLinearMap (Lie.coadjointRepresentation ℝ I G g)
      (Lie.coadjointRepresentation ℝ I G g⁻¹)
      (by ext α; simp [← mul_apply_eq_comp, ← map_mul])
      (by ext α; simp [← mul_apply_eq_comp, ← map_mul]))
    0 (fun α ↦ by simp [add_comm])
  map_one' := by
    ext α X; change (Lie.coadjointRepresentation ℝ I G 1 α + J 1) X = α X; simp [hJ.apply_one]
  map_mul' g h := by
    ext α X
    change (Lie.coadjointRepresentation ℝ I G (g * h) α + J (g * h)) X =
      (Lie.coadjointRepresentation ℝ I G g (Lie.coadjointRepresentation ℝ I G h α + J h) + J g) X
    simp only [map_mul, mul_apply_eq_comp, map_add, hJ.apply_mul, LinearMap.add_apply]; ring

/-- Evaluation of `affineCocycleRep`. -/
@[simp, grind =]
theorem affineCocycleRep_apply [FiniteDimensional ℝ E] {σ : SmoothTwoForm I G}
    {J : G → Module.Dual ℝ (GroupLieAlgebra I G)} (hJ : IsMomentumCocycle σ J)
    (g : G) (α : Module.Dual ℝ (GroupLieAlgebra I G)) :
    affineCocycleRep hJ g α = Lie.coadjointRepresentation ℝ I G g α + J g := rfl

/-- Evaluating `affineCocycleRep` at `0` recovers `J g`. -/
@[grind =]
theorem affineCocycleRep_apply_zero [FiniteDimensional ℝ E] {σ : SmoothTwoForm I G}
    {J : G → Module.Dual ℝ (GroupLieAlgebra I G)} (hJ : IsMomentumCocycle σ J) (g : G) :
    affineCocycleRep hJ g 0 = J g := by rw [affineCocycleRep_apply, map_zero, zero_add]

/-- The affine cocycle action on `J h` recovers `J (g * h)`. -/
theorem affineCocycleRep_apply_self [FiniteDimensional ℝ E] {σ : SmoothTwoForm I G}
    {J : G → Module.Dual ℝ (GroupLieAlgebra I G)} (hJ : IsMomentumCocycle σ J) (g h : G) :
    affineCocycleRep hJ g (J h) = J (g * h) := by
  rw [affineCocycleRep_apply, hJ.apply_mul, add_comm]

section UniversalCoverHolonomy

variable [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]

/-- Pullback of a smooth `2`-form on `G` to `UniversalCover (1 : G)` via `UniversalCover.proj`. -/
def universalCoverPullback (σ : SmoothTwoForm I G) : SmoothTwoForm I (UniversalCover (1 : G)) :=
  SmoothForm.mpullback (UniversalCover.proj (x₀ := (1 : G)))
    (UniversalCover.contMDiff_proj (I := I) (n := ∞) (1 : G)) σ

variable [IsTopologicalGroup G]

/-- The pullback of a symplectic Lie group form to the universal cover is symplectic. -/
theorem IsSymplecticLieGroup.universalCoverPullback [ConnectedSpace G] {σ : SmoothTwoForm I G}
    (hσ : IsSymplecticLieGroup σ) : IsSymplecticLieGroup (universalCoverPullback σ) := by
  have : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
  have hloc := UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞) (1 : G)
  refine ⟨fun g ↦ ?_, (hloc.isSymplectic_mpullback_iff UniversalCover.proj_surjective).mpr hσ.2⟩
  rw [TauCeti.universalCoverPullback, SmoothForm.mpullback_mpullback]
  have hcomm : UniversalCover.proj (x₀ := (1 : G)) ∘ (g * ·) =
      (UniversalCover.proj g * ·) ∘ UniversalCover.proj (x₀ := (1 : G)) :=
    funext fun x ↦ UniversalCover.proj_mul g x
  have hsub : SmoothForm.mpullback (UniversalCover.proj (x₀ := (1 : G)) ∘ (g * ·))
      ((UniversalCover.contMDiff_proj (I := I) (n := ∞) (1 : G)).comp
        (contMDiff_mul_left (I := I) (n := ∞))) σ =
      SmoothForm.mpullback ((UniversalCover.proj g * ·) ∘ UniversalCover.proj (x₀ := (1 : G)))
        ((contMDiff_mul_left (I := I) (n := ∞)).comp
          (UniversalCover.contMDiff_proj (I := I) (n := ∞) (1 : G))) σ := by congr 1
  rw [hsub, ← SmoothForm.mpullback_mpullback (hg := contMDiff_mul_left (I := I) (n := ∞)),
    hσ.1 (UniversalCover.proj g)]

private theorem coadjointRepresentation_eq_one_of_mem_ker_projHom {γ : UniversalCover (1 : G)}
    (hγ : γ ∈ (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker) :
    Lie.coadjointRepresentation ℝ I (UniversalCover (1 : G)) γ = 1 := by
  have hcent := Subgroup.inv_mem _ (UniversalCover.ker_projHom_le_center hγ)
  have hconj : (Lie.conjDiffeomorph (I := I) (n := 1) γ⁻¹ :
      UniversalCover (1 : G) → UniversalCover (1 : G)) = id := funext fun x ↦ by
    rw [Lie.conjDiffeomorph_apply, id_eq, ← Subgroup.mem_center_iff.mp hcent x,
      mul_inv_cancel_right]
  ext α X
  rw [Lie.coadjointRepresentation_apply, one_apply_eq_self, Lie.adjointContinuousLinearMap_apply,
    hconj, mfderiv_id]; rfl

variable [FiniteDimensional ℝ E]

private theorem eval₂_universalCoverPullback_fundamental (σ : SmoothTwoForm I G)
    (ξ : GroupLieAlgebra I (UniversalCover (1 : G))) (x : UniversalCover (1 : G))
    (v : TangentSpace I x) :
    (universalCoverPullback σ).eval₂ x
        (InfinitesimalAction.fundamental I (UniversalCover (1 : G)) I (UniversalCover (1 : G)) ξ x)
        v =
      σ.eval₂ (UniversalCover.proj x)
        (InfinitesimalAction.fundamental I G I G
          (mfderiv I I (UniversalCover.proj (x₀ := (1 : G))) 1 ξ) (UniversalCover.proj x))
        (mfderiv I I (UniversalCover.proj (x₀ := (1 : G))) x v) := by
  let p : UniversalCover (1 : G) → G := UniversalCover.proj
  have hp : ContMDiff I I ∞ p := UniversalCover.contMDiff_proj (I := I) (n := ∞) (1 : G)
  have h1 : HasMFDerivAt I I ((· * p x) ∘ p) 1
      ((mfderiv I I p (1 * x)).comp (mfderiv I I (· * x) 1)) := by
    rw [show (· * p x) ∘ p = p ∘ (· * x) from funext fun y ↦ (UniversalCover.proj_mul y x).symm]
    exact (hp.mdifferentiable (by simp) _).hasMFDerivAt.comp 1
      ((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp) 1).hasMFDerivAt
  have h2 : HasMFDerivAt I I ((· * p x) ∘ p) 1
      ((mfderiv I I (· * p x) (p 1)).comp (mfderiv I I p 1)) :=
    ((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp) _).hasMFDerivAt.comp 1
      (hp.mdifferentiable (by simp) 1).hasMFDerivAt
  have hproj_r : mfderiv I I p x (mulRightInvariantVectorField (I := I) ξ x) =
      mulRightInvariantVectorField (I := I) (mfderiv I I p 1 ξ) (p x) := by
    have heq := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) ξ
    simp only [ContinuousLinearMap.comp_apply] at heq
    rw [mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply]
    have hl : ∀ y, y = x → mfderiv I I p y (mfderiv I I (· * x) 1 ξ) =
        mfderiv I I p x (mfderiv I I (· * x) 1 ξ) := by rintro _ rfl; rfl
    have hr : ∀ z, z = 1 → mfderiv I I (· * p x) z (mfderiv I I p 1 ξ) =
        mfderiv I I (· * p x) 1 (mfderiv I I p 1 ξ) := by rintro _ rfl; rfl
    exact (hl (1 * x) (one_mul x)).symm.trans (heq.trans (hr (p 1) UniversalCover.proj_one))
  rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_eq_mulRightInvariantVectorField,
    fundamentalVectorField_eq_mulRightInvariantVectorField, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply, universalCoverPullback, SmoothForm.mpullback_apply,
    map_vec2 (mfderiv I I p x), hproj_r]

variable [ConnectedSpace G] [T2Space G]

/-- The unique momentum-cocycle on the universal cover of a connected symplectic Lie group. -/
def universalCoverMomentumCocycle {σ : SmoothTwoForm I G} (hσ : IsSymplecticLieGroup σ) :
    UniversalCover (1 : G) → Module.Dual ℝ (GroupLieAlgebra I (UniversalCover (1 : G))) :=
  have : T2Space (UniversalCover (1 : G)) := (UniversalCover.isCoveringMap (1 : G)).t2Space
  hσ.universalCoverPullback.existsUnique_isMomentumCocycle_of_simplyConnectedSpace.choose

/-- `universalCoverMomentumCocycle hσ` is a momentum-cocycle for `universalCoverPullback σ`. -/
theorem isMomentumCocycle_universalCoverMomentumCocycle {σ : SmoothTwoForm I G}
    (hσ : IsSymplecticLieGroup σ) :
    IsMomentumCocycle (universalCoverPullback σ) (universalCoverMomentumCocycle hσ) := by
  have : T2Space (UniversalCover (1 : G)) := (UniversalCover.isCoveringMap (1 : G)).t2Space
  exact hσ.universalCoverPullback.existsUnique_isMomentumCocycle_of_simplyConnectedSpace
    |>.choose_spec.1

/-- The **holonomy representation** of `ker(projHom) ≅ π₁(G)` on `𝔤̃*`. -/
def holonomyRep {σ : SmoothTwoForm I G} (hσ : IsSymplecticLieGroup σ) :
    (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker →*
      (Module.Dual ℝ (GroupLieAlgebra I (UniversalCover (1 : G))) ≃ᵃ[ℝ]
        Module.Dual ℝ (GroupLieAlgebra I (UniversalCover (1 : G)))) :=
  (affineCocycleRep (isMomentumCocycle_universalCoverMomentumCocycle hσ)).comp
    (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker.subtype

/-- Deck elements act on `𝔤̃*` by pure translations `α ↦ α + J̃ γ`. -/
theorem holonomyRep_apply {σ : SmoothTwoForm I G} (hσ : IsSymplecticLieGroup σ)
    (γ : (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker)
    (α : Module.Dual ℝ (GroupLieAlgebra I (UniversalCover (1 : G)))) :
    holonomyRep hσ γ α = α + universalCoverMomentumCocycle hσ γ := by
  change affineCocycleRep (isMomentumCocycle_universalCoverMomentumCocycle hσ) γ.val α = _
  rw [affineCocycleRep_apply, coadjointRepresentation_eq_one_of_mem_ker_projHom γ.property,
    one_apply_eq_self]

/-- The holonomy action shifts `J̃ g` to `J̃ (γ * g)`. -/
theorem holonomyRep_apply_universalCoverMomentumCocycle {σ : SmoothTwoForm I G}
    (hσ : IsSymplecticLieGroup σ)
    (γ : (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker)
    (g : UniversalCover (1 : G)) :
    holonomyRep hσ γ (universalCoverMomentumCocycle hσ g) =
      universalCoverMomentumCocycle hσ (γ * g) :=
  affineCocycleRep_apply_self (isMomentumCocycle_universalCoverMomentumCocycle hσ) γ.val g

/-- A deck element has trivial holonomy iff `universalCoverMomentumCocycle hσ` vanishes on it. -/
theorem holonomyRep_eq_one_iff {σ : SmoothTwoForm I G} (hσ : IsSymplecticLieGroup σ)
    (γ : (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker) :
    holonomyRep hσ γ = 1 ↔ universalCoverMomentumCocycle hσ γ = 0 :=
  ⟨fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    rwa [holonomyRep_apply, zero_add, AffineEquiv.coe_one, id_eq] at h0,
    fun h ↦ by ext α; rw [holonomyRep_apply, h, add_zero, AffineEquiv.coe_one, id_eq]⟩

/-- **Holonomy Triviality Theorem (cocycle form)**: a connected symplectic Lie group `(G, σ)` is
Hamiltonian iff `universalCoverMomentumCocycle hσ` vanishes on `ker(projHom)`. -/
theorem isHamiltonianSymplecticLieGroup_iff_universalCoverMomentumCocycle_eq_zero
    {σ : SmoothTwoForm I G} (hσ : IsSymplecticLieGroup σ) :
    IsHamiltonianSymplecticLieGroup σ ↔
      ∀ γ ∈ (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker,
        universalCoverMomentumCocycle hσ γ = 0 := by
  have : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
  let p : UniversalCover (1 : G) → G := UniversalCover.proj
  have hp_loc := UniversalCover.isLocalDiffeomorph_proj (I := I) (n := ∞) (1 : G)
  have hp_sm : ContMDiff I I ∞ p := UniversalCover.contMDiff_proj (I := I) (n := ∞) (1 : G)
  have hp_surj : Function.Surjective p := UniversalCover.proj_surjective
  let d1 := (hp_loc 1).mfderivToContinuousLinearEquiv (by simp)
  constructor
  · intro hham γ hγ
    obtain ⟨-, J, hJ⟩ := isHamiltonianSymplecticLieGroup_iff_exists_isMomentumCocycle.mp hham
    let Jpull : UniversalCover (1 : G) →
        Module.Dual ℝ (GroupLieAlgebra I (UniversalCover (1 : G))) :=
      fun x ↦ (J (p x)).comp d1.toLinearMap
    have hJpull_coc : IsMomentumCocycle (universalCoverPullback σ) Jpull :=
      (isMomentumCocycle_iff_apply_one hσ.universalCoverPullback.1).mpr
        ⟨SmoothTwoForm.isMomentMap_iff.mpr fun ξ ↦ ⟨(hJ.1.contMDiff (d1 ξ)).comp hp_sm,
          SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ by
            have hcomp : HasMFDerivAt I 𝓘(ℝ) (fun y ↦ J (p y) (d1 ξ)) x
                ((mfderiv I 𝓘(ℝ) (fun z ↦ J z (d1 ξ)) (p x)).comp (mfderiv I I p x)) :=
              ((hJ.1.contMDiff (d1 ξ)).mdifferentiable (by simp) _).hasMFDerivAt.comp x
                (hp_sm.mdifferentiable (by simp) x).hasMFDerivAt
            rw [eval₂_universalCoverPullback_fundamental σ]
            change σ.eval₂ (p x) (InfinitesimalAction.fundamental I G I G (d1 ξ) (p x))
              (mfderiv I I p x v) = mvfderiv I (fun y ↦ J (p y) (d1 ξ)) x v
            rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hcomp.mfderiv,
              ContinuousLinearMap.comp_apply, hJ.1.eval₂_apply (d1 ξ) (p x),
              mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]⟩,
        by ext ξ; change J (UniversalCover.proj (1 : UniversalCover (1 : G))) (d1 ξ) = 0
           rw [UniversalCover.proj_one, hJ.apply_one]; rfl⟩
    rw [← hJpull_coc.eq_of_isMomentumCocycle (isMomentumCocycle_universalCoverMomentumCocycle hσ)]
    ext ξ; change J (UniversalCover.proj γ) (d1 ξ) = 0
    rw [UniversalCover.mem_ker_projHom.mp hγ, hJ.apply_one]; rfl
  · intro hker
    have hJinv : ∀ x y : UniversalCover (1 : G), p x = p y →
        universalCoverMomentumCocycle hσ x = universalCoverMomentumCocycle hσ y := fun x y hxy ↦ by
      have hmem : x * y⁻¹ ∈ (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker :=
        UniversalCover.mem_ker_projHom.mpr <| by
          rw [UniversalCover.proj_mul, UniversalCover.proj_inv]; exact mul_inv_eq_one.mpr hxy
      have heq := holonomyRep_apply_universalCoverMomentumCocycle hσ ⟨x * y⁻¹, hmem⟩ y
      rw [holonomyRep_apply, hker _ hmem, add_zero] at heq
      simpa [mul_inv_cancel_right] using heq.symm
    let J : G → Module.Dual ℝ (GroupLieAlgebra I G) := fun g ↦
      (universalCoverMomentumCocycle hσ (hp_surj g).choose).comp d1.symm.toLinearMap
    have hJcomp (η : GroupLieAlgebra I G) :
        (fun y ↦ universalCoverMomentumCocycle hσ y (d1.symm η)) = (fun z ↦ J z η) ∘ p :=
      funext fun x ↦
        (DFunLike.congr_fun (hJinv (hp_surj (p x)).choose x (hp_surj (p x)).choose_spec) _).symm
    have hJsm (η : GroupLieAlgebra I G) : ContMDiff I 𝓘(ℝ) ∞ (fun g ↦ J g η) :=
      (hp_loc.contMDiff_comp_iff hp_surj le_rfl).mp <| by
        rw [← hJcomp η]; exact (isMomentumCocycle_universalCoverMomentumCocycle hσ).1.contMDiff _
    refine ⟨hσ, J, SmoothTwoForm.isMomentMap_iff.mpr fun η ↦ ⟨hJsm η,
      SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun g v ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := hp_surj g
    let dx := (hp_loc x).mfderivToContinuousLinearEquiv (by simp)
    have hv : mfderiv I I p x (dx.symm v) = v := dx.apply_symm_apply v
    have hcomp : HasMFDerivAt I 𝓘(ℝ) ((fun z ↦ J z η) ∘ p) x
        ((mfderiv I 𝓘(ℝ) (fun z ↦ J z η) (p x)).comp (mfderiv I I p x)) :=
      ((hJsm η).mdifferentiable (by simp) _).hasMFDerivAt.comp x
        (hp_sm.mdifferentiable (by simp) x).hasMFDerivAt
    have htilde := (isMomentumCocycle_universalCoverMomentumCocycle hσ).1.eval₂_apply
      (d1.symm η) x (dx.symm v)
    rw [eval₂_universalCoverPullback_fundamental σ, hJcomp η,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      hcomp.mfderiv, ContinuousLinearMap.comp_apply, hv,
      show mfderiv I I p 1 (d1.symm η) = η from d1.apply_symm_apply η] at htilde
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]; exact htilde

/-- **Holonomy Triviality Theorem**: a connected symplectic Lie group `(G, σ)` is Hamiltonian iff
the universal-cover holonomy representation `holonomyRep hσ` is trivial. -/
theorem isHamiltonianSymplecticLieGroup_iff_holonomyRep_eq_one
    {σ : SmoothTwoForm I G} (hσ : IsSymplecticLieGroup σ) :
    IsHamiltonianSymplecticLieGroup σ ↔
      ∀ γ : (UniversalCover.projHom : UniversalCover (1 : G) →ₜ* G).ker,
        holonomyRep hσ γ = 1 := by
  rw [isHamiltonianSymplecticLieGroup_iff_universalCoverMomentumCocycle_eq_zero hσ]
  exact ⟨fun h γ ↦ (holonomyRep_eq_one_iff hσ γ).mpr (h γ.val γ.property),
    fun h γ hγ ↦ (holonomyRep_eq_one_iff hσ ⟨γ, hγ⟩).mp (h ⟨γ, hγ⟩)⟩

end UniversalCoverHolonomy

end Holonomy

/-! ### 5. Chu Affine-Map Derivative Identities -/

section ChuDerivative

variable [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **First-order left-invariant derivative**: if `dJ_z = ι_{z⁻} σ`, then
`Y⁺(J_z)(g) = σ₁(Ad_{g⁻¹} z, Y)`. -/
theorem SmoothForm.IsLeftInvariant.mvfderiv_mulInvariantVectorField_of_isHamiltonian
    {σ : SmoothTwoForm I G} (hσ : σ.IsLeftInvariant) {J_z : G → ℝ} {z : GroupLieAlgebra I G}
    (hJ : σ.IsHamiltonianVectorField J_z (mulRightInvariantVectorField (I := I) z))
    (g : G) (Y : GroupLieAlgebra I G) :
    mvfderiv I J_z g (mulInvariantVectorField Y g) =
      σ.bilinFormAt 1 (Lie.adjointContinuousLinearMap (I := I) g⁻¹ z) Y := by
  rw [← (SmoothTwoForm.isHamiltonianVectorField_iff.mp hJ) g (mulInvariantVectorField Y g),
    mulRightInvariantVectorField_eq_mulInvariantVectorField, hσ.eval₂_mulInvariantVectorField]

/-- **Chu affine-map / vanishing-Hessian identity**: for `(G, σ)` with Chu product `mul` on
`(𝔤, σ₁)` and any Hamiltonian component `J_z` of `z⁻`, `X⁺(Y⁺(J_z)) = (mul X Y)⁺(J_z)`. -/
theorem SmoothForm.IsLeftInvariant.mvfderiv_mvfderiv_mulInvariantVectorField_eq_chuProduct
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I G} (hσ : σ.IsLeftInvariant) {J_z : G → ℝ}
    {z : GroupLieAlgebra I G}
    (hJ : σ.IsHamiltonianVectorField J_z (mulRightInvariantVectorField (I := I) z))
    {mul : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G}
    (hmul : LinearMap.IsChuProduct (LieAlgebra.lieBracket ℝ (GroupLieAlgebra I G))
      (σ.bilinFormAt 1) mul) (g : G) (X Y : GroupLieAlgebra I G) :
    mvfderiv I (fun x ↦ mvfderiv I J_z x (mulInvariantVectorField Y x)) g
        (mulInvariantVectorField X g) =
      mvfderiv I J_z g (mulInvariantVectorField (mul X Y) g) := by
  let α : Module.Dual ℝ (GroupLieAlgebra I G) := (σ.bilinFormAt 1).flip Y
  rw [show (fun x : G ↦ mvfderiv I J_z x (mulInvariantVectorField Y x)) =
      fun x ↦ Lie.coadjointRepresentation ℝ I G x α z from funext fun x ↦ by
        rw [hσ.mvfderiv_mulInvariantVectorField_of_isHamiltonian hJ x Y,
          Lie.coadjointRepresentation_apply]; rfl,
    hσ.mvfderiv_mulInvariantVectorField_of_isHamiltonian hJ g (mul X Y)]
  have hcomp : HasMFDerivAt I 𝓘(ℝ) (fun y : G ↦ Lie.coadjointRepresentation ℝ I G (g * y) α z) 1
      ((mfderiv I 𝓘(ℝ) (fun x ↦ Lie.coadjointRepresentation ℝ I G x α z) (g * 1)).comp
        (mfderiv I I (g * ·) 1)) :=
    ((Lie.contMDiff_coadjointRepresentation_apply α z).mdifferentiable
      (by simp) _).hasMFDerivAt.comp 1
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiable (by simp) 1).hasMFDerivAt
  have h1 : mvfderiv I (fun x ↦ Lie.coadjointRepresentation ℝ I G x α z) g
      (mulInvariantVectorField X g) =
      mvfderiv I (fun y ↦ Lie.coadjointRepresentation ℝ I G (g * y) α z) 1 X := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_apply, hcomp.mfderiv,
      ContinuousLinearMap.comp_apply, GroupLieAlgebra.mulInvariantVectorField_apply]
    exact (fun y (hy : y = g) ↦ hy ▸ rfl : ∀ y, y = g →
      mfderiv I 𝓘(ℝ) (fun x ↦ Lie.coadjointRepresentation ℝ I G x α z) g
        (mfderiv I I (g * ·) 1 X) = mfderiv I 𝓘(ℝ)
        (fun x ↦ Lie.coadjointRepresentation ℝ I G x α z) y (mfderiv I I (g * ·) 1 X))
      (g * 1) (mul_one g)
  rw [h1, show (fun y : G ↦ Lie.coadjointRepresentation ℝ I G (g * y) α z) =
      fun y ↦ Lie.coadjointRepresentation ℝ I G y α (Lie.adjointContinuousLinearMap (I := I) g⁻¹ z)
      from funext fun y ↦ by simp only [Lie.coadjointRepresentation_apply, mul_inv_rev,
        Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply],
    Lie.mvfderiv_coadjointRepresentation_apply_one]
  change σ.bilinFormAt 1 ⁅Lie.adjointContinuousLinearMap (I := I) g⁻¹ z, X⁆ Y =
    σ.bilinFormAt 1 (Lie.adjointContinuousLinearMap (I := I) g⁻¹ z) (mul X Y)
  have hchu := hmul X Y (Lie.adjointContinuousLinearMap (I := I) g⁻¹ z)
  rw [LieAlgebra.lieBracket_apply, ← lie_skew X (Lie.adjointContinuousLinearMap (I := I) g⁻¹ z),
    map_neg, neg_neg] at hchu
  have hskew1 := (SmoothForm.isAlt_bilinFormAt σ 1).neg_eq (mul X Y)
    (Lie.adjointContinuousLinearMap (I := I) g⁻¹ z)
  have hskew2 := (SmoothForm.isAlt_bilinFormAt σ 1).neg_eq Y
    ⁅Lie.adjointContinuousLinearMap (I := I) g⁻¹ z, X⁆
  linarith

end ChuDerivative

/-! ### 6. Compact Obstruction and Positive/Negative Witnesses -/

section CompactObstructionAndWitnesses

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Compact obstruction**: no compact positive-dimensional boundaryless Lie group admits a
Hamiltonian left-invariant symplectic form. -/
theorem not_isHamiltonianSymplecticLieGroup_of_compactSpace [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] [CompactSpace G] [Nontrivial E] [I.Boundaryless] {σ : SmoothTwoForm I G} :
    ¬ IsHamiltonianSymplecticLieGroup σ := by
  rintro ⟨hσ, J, hJ⟩
  obtain ⟨ξ0, hξ0⟩ : ∃ ξ : E, ξ ≠ 0 := exists_ne 0
  let ξ : GroupLieAlgebra I G := ξ0
  let f : G → ℝ := fun g ↦ J g ξ
  obtain ⟨g₀, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hJ.contMDiff ξ).continuous.continuousOn
  have hmax' : IsLocalMax (f ∘ (extChartAt I g₀).symm) (extChartAt I g₀ g₀) :=
    Eventually.of_forall fun y ↦ by
      change f ((extChartAt I g₀).symm y) ≤ f ((extChartAt I g₀).symm (extChartAt I g₀ g₀))
      rw [(extChartAt I g₀).left_inv (mem_extChartAt_source g₀)]; exact hmax (mem_univ _)
  have hzero : mulRightInvariantVectorField (I := I) ξ g₀ = 0 :=
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hσ.2.isNondegenerate g₀ _ fun v ↦ by
      rw [← fundamentalVectorField_eq_mulRightInvariantVectorField,
        ← InfinitesimalAction.fundamental_apply, hJ.eval₂_apply ξ g₀ v,
        TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
      change fderiv ℝ (f ∘ (extChartAt I g₀).symm) (extChartAt I g₀ g₀) v = 0
      rw [hmax'.fderiv_eq_zero]; rfl
  rw [mulRightInvariantVectorField_eq_mulInvariantVectorField] at hzero
  have hAd0 : Lie.adjointContinuousLinearMap (I := I) g₀⁻¹ ξ = 0 := by
    rw [← mfderiv_inv_mul_mulInvariantVectorField
      (Lie.adjointContinuousLinearMap (I := I) g₀⁻¹ ξ) g₀, hzero]
    exact map_zero _
  have h := congrArg (Lie.adjointContinuousLinearMap (I := I) g₀) hAd0
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul,
    mul_inv_cancel, Lie.adjointContinuousLinearMap_one] at h
  exact hξ0 h

/-- Standard symplectic bilinear form `((x₁, y₁), (x₂, y₂)) ↦ x₁ y₂ - y₁ x₂` on the 2-torus. -/
def torusSymplecticBilin :
    LinearMap.BilinForm ℝ (GroupLieAlgebra ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :=
  (LinearMap.mk₂ ℝ
    (fun (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      v.1 0 * w.2 0 - v.2 0 * w.1 0)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))

/-- `torusSymplecticBilin` is alternating. -/
theorem isAlt_torusSymplecticBilin : torusSymplecticBilin.IsAlt := fun v ↦ by
  change v.1 0 * v.2 0 - v.2 0 * v.1 0 = 0; ring

/-- Standard left-invariant symplectic 2-form on the compact 2-torus `Circle × Circle`. -/
def twoTorusSymplecticForm : SmoothTwoForm ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  leftInvariantTwoForm torusSymplecticBilin isAlt_torusSymplecticBilin

/-- The 2-torus `(Circle × Circle, twoTorusSymplecticForm)` is a symplectic Lie group. -/
theorem isSymplecticLieGroup_torusSymplecticForm : IsSymplecticLieGroup twoTorusSymplecticForm := by
  have hli : twoTorusSymplecticForm.IsLeftInvariant :=
    isLeftInvariant_leftInvariantTwoForm torusSymplecticBilin isAlt_torusSymplecticBilin
  refine ⟨hli, SmoothForm.isClosed_of_finrank_le (by rw [Module.finrank_prod,
    finrank_euclideanSpace_fin]) _, ?_⟩
  rw [hli.isNondegenerate_iff_bilinFormAt_one]
  change (leftInvariantTwoForm torusSymplecticBilin isAlt_torusSymplecticBilin).bilinFormAt 1
    |>.Nondegenerate
  rw [leftInvariantTwoForm_bilinFormAt_one, LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    Submodule.eq_bot_iff]
  intro v hv
  have h0 : ∀ w, torusSymplecticBilin v w = 0 := LinearMap.mem_ker.mp hv |> fun h w ↦
    congrArg (fun f : Module.Dual ℝ _ ↦ f w) h
  have h1 : v.1 0 = 0 := by
    have := h0 ((0, WithLp.toLp 2 (fun _ ↦ 1)) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    change v.1 0 * 1 - v.2 0 * 0 = 0 at this; linarith
  have h2 : v.2 0 = 0 := by
    have := h0 ((WithLp.toLp 2 (fun _ ↦ 1), 0) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    change v.1 0 * 0 - v.2 0 * 1 = 0 at this; linarith
  change (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 0
  exact Prod.ext (by ext i; fin_cases i; exact h1) (by ext i; fin_cases i; exact h2)

/-- Non-vacuity witness: the zero 2-form on `Circle × Circle` is not symplectic. -/
theorem not_isSymplecticLieGroup_zero_torus :
    ¬ IsSymplecticLieGroup (0 : SmoothTwoForm ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) := by
  rintro ⟨-, -, hnd⟩
  let e₁ : TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) :=
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0)
  have h0 : e₁ = 0 := SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hnd 1 e₁
    fun _ ↦ by rw [SmoothBundleForm.eval₂_apply]; rfl
  exact one_ne_zero (congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0)
    h0)

/-- Negative witness: the compact symplectic 2-torus is symplectic yet NOT Hamiltonian. -/
theorem not_isHamiltonianSymplecticLieGroup_torusSymplecticForm :
    ¬ IsHamiltonianSymplecticLieGroup twoTorusSymplecticForm :=
  not_isHamiltonianSymplecticLieGroup_of_compactSpace (I := (𝓡 1).prod (𝓡 1))

/-- Negative witness: the compact symplectic 2-torus is NOT Frobenius. -/
theorem not_isFrobeniusLieGroup_torusSymplecticForm :
    ¬ IsFrobeniusLieGroup twoTorusSymplecticForm := fun h ↦
  not_isHamiltonianSymplecticLieGroup_torusSymplecticForm h.isHamiltonianSymplecticLieGroup

local instance : LocallyPathConnectedSpace (Circle × Circle) :=
  ((𝓡 1).prod (𝓡 1)).locallyPathConnectedSpace_of_chartedSpace (Circle × Circle)

local instance : SemilocallySimplyConnectedSpace (Circle × Circle) :=
  ((𝓡 1).prod (𝓡 1)).semilocallySimplyConnectedSpace (Circle × Circle)

/-- The compact symplectic 2-torus has nontrivial universal-cover holonomy. -/
theorem exists_holonomyRep_ne_one_torusSymplecticForm :
    ∃ γ : (UniversalCover.projHom :
        UniversalCover (1 : Circle × Circle) →ₜ* Circle × Circle).ker,
      holonomyRep isSymplecticLieGroup_torusSymplecticForm γ ≠ 1 := by
  by_contra h; push Not at h
  exact not_isHamiltonianSymplecticLieGroup_torusSymplecticForm
    ((isHamiltonianSymplecticLieGroup_iff_holonomyRep_eq_one
      isSymplecticLieGroup_torusSymplecticForm).mpr h)

/-- Positive witness: the universal covering Lie group of the symplectic 2-torus (isomorphic to
`ℝ²`) with the pulled-back left-invariant symplectic form IS Hamiltonian. -/
theorem isHamiltonianSymplecticLieGroup_universalCover_torusSymplecticForm :
    IsHamiltonianSymplecticLieGroup (universalCoverPullback twoTorusSymplecticForm) :=
  have : T2Space (UniversalCover (1 : Circle × Circle)) :=
    (UniversalCover.isCoveringMap (1 : Circle × Circle)).t2Space
  isSymplecticLieGroup_torusSymplecticForm.universalCoverPullback
    |>.isHamiltonianSymplecticLieGroup_of_simplyConnectedSpace

end CompactObstructionAndWitnesses

end TauCeti
