module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.WarpedBilinear
public import TauCeti.Geometry.Manifold.VectorField.Prod

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lorentzian Metrics and Semi-Riemannian Warped Products

This module develops smooth Lorentzian metrics (signature $(-, +, \dots, +)$), causal character,
Sylvester orthogonal positive-definiteness on the complement of a timelike vector, constant and
negated nondegenerate metrics, and general semi-Riemannian warped products $M_1 \times_f M_2$
together with signature additivity and their Koszul and O'Neill horizontal Levi-Civita connection
formulas.

## Main declarations

- `TauCeti.Manifold.signature_eq_of_isLocalIsometry`,
  `TauCeti.Manifold.IsLorentzianMetric.restrictOpen`,
  `TauCeti.Manifold.IsLorentzianMetric.of_isLocalIsometry`,
  `TauCeti.Manifold.IsLorentzianMetric.iff_of_isLocalIsometry`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsTimelikeAt.ne_zero`,
  `TauCeti.Manifold.IsTimelikeVectorField`.
- `TauCeti.Manifold.signature_constNondegenerateMetric`,
  `TauCeti.Manifold.negNondegenerateMetric`,
  `TauCeti.Manifold.warpedNondegenerateMetric`,
  `TauCeti.Manifold.signature_warpedNondegenerateMetric`,
  `TauCeti.Manifold.koszul_warpedNondegenerateMetric_prodVectorField`,
  `TauCeti.Manifold.leviCivitaConnection_warpedNondegenerateMetric_horizontal`.
- `TauCeti.Manifold.exists_nontrivial_isLorentzianMetric`,
  `TauCeti.Manifold.exists_nontrivial_not_isLorentzianMetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module QuadraticMap Set
  TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

/-! ### 1. Lorentzian Metrics, Causal Character, and Orthogonal Positive-Definiteness -/

section LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local isometries preserve metric signature at every point. -/
theorem signature_eq_of_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ) (x : M) :
    g.signature x = g'.signature (φ x) := by
  obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv x
  have heq : QuadraticMap.Equivalent
      ((g x).toBilinForm.toQuadraticMap)
      ((g' (φ x)).toBilinForm.toQuadraticMap) :=
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' v := by
         have hev : e v = mfderiv I I' φ x v := DFunLike.congr_fun he v
         change g' (φ x) (e v) (e v) = g x v v
         rw [hev, hφ.apply_mfderiv] }⟩
  refine Prod.ext ?_ ?_
  · rw [g.signature_fst, g'.signature_fst]
    exact heq.sigPos_eq
  · rw [g.signature_snd, g'.signature_snd]
    exact heq.sigNeg_eq

/-- Restricting a Lorentzian metric of spatial dimension `n` to an open submanifold `U : Opens M`
yields a Lorentzian metric of spatial dimension `n` on `U`. -/
theorem IsLorentzianMetric.restrictOpen
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (U : Opens M) :
    IsLorentzianMetric n (g.restrictOpenTangentSpace U) :=
  (isLorentzianMetric_iff n _).mpr fun x ↦
    (signature_eq_of_isLocalIsometry (g.isLocalIsometry_subtype_val U) x).trans
      ((isLorentzianMetric_iff n g).mp hg x.val)

/-- If `φ : M → M'` is a local isometry from `(M, g)` to `(M', g')`, then `g` is Lorentzian of
spatial dimension `n` whenever `g'` is. -/
theorem IsLorentzianMetric.of_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ) (hg' : IsLorentzianMetric n g') :
    IsLorentzianMetric n g :=
  (isLorentzianMetric_iff n g).mpr fun x ↦
    (signature_eq_of_isLocalIsometry hφ x).trans
      ((isLorentzianMetric_iff n g').mp hg' (φ x))

/-- Equivalence of `IsLorentzianMetric n` across a surjective local isometry. -/
theorem IsLorentzianMetric.iff_of_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ) (hsurj : Surjective φ) :
    IsLorentzianMetric n g ↔ IsLorentzianMetric n g' := by
  refine ⟨fun hg ↦ (isLorentzianMetric_iff n g').mpr fun y ↦ ?_,
    fun hg' ↦ hg'.of_isLocalIsometry hφ⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact (signature_eq_of_isLocalIsometry hφ x).symm.trans
    ((isLorentzianMetric_iff n g).mp hg x)

/-- Every timelike tangent vector is nonzero. -/
lemma ContMDiffNondegenerateMetric.IsTimelikeAt.ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {u : TangentSpace I x} (hu : g.IsTimelikeAt x u) : u ≠ 0 := by
  rintro rfl
  rw [ContMDiffNondegenerateMetric.isTimelikeAt_iff] at hu
  simp at hu

/-- A vector field `v` on `M` is a **smooth timelike vector field** with respect to `g` if `v` is
smooth (`C^∞`) as a section of the tangent bundle and `g.IsTimelikeAt x (v x)` at every `x : M`. -/
def IsTimelikeVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
    ∀ x : M, g.IsTimelikeAt x (v x)

/-- Propositional unfolding of `IsTimelikeVectorField`. -/
lemma IsTimelikeVectorField_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) :
    IsTimelikeVectorField g v =
      (ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
        ∀ x : M, g.IsTimelikeAt x (v x)) := by rfl

/-- Characterization of `IsTimelikeVectorField`. -/
@[simp, grind =]
lemma isTimelikeVectorField_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : Π x : M, TangentSpace I x) :
    IsTimelikeVectorField g v ↔
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
        ∀ x : M, g x (v x) (v x) < 0 := by simp [IsTimelikeVectorField_def]

/-- Pulling back a smooth timelike vector field along a local isometry yields a smooth timelike
vector field. -/
theorem IsTimelikeVectorField.mpullback_of_isLocalIsometry [CompleteSpace E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    {φ : M → M'} (hφ : g.IsLocalIsometry g' φ)
    {v : Π y : M', TangentSpace I' y} (hv : IsTimelikeVectorField g' v) :
    IsTimelikeVectorField g (VectorField.mpullback I I' φ v) := by
  refine ⟨hv.1.mpullback_vectorField hφ.contMDiff hφ.isInvertible_mfderiv le_rfl, fun x ↦ ?_⟩
  rw [ContMDiffNondegenerateMetric.isTimelikeAt_iff, hφ.apply_mpullback,
    ← ContMDiffNondegenerateMetric.isTimelikeAt_iff]
  exact hv.2 (φ x)

end LorentzianMetric

/-! ### 2. Constant Metrics, Negated Metrics, and Semi-Riemannian Warped Products -/

section WarpedProduct

/-- Signature of `constNondegenerateMetric` at any point `x : V`. -/
@[simp, grind =]
lemma signature_constNondegenerateMetric {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (x : V) :
    (constNondegenerateMetric B hsymm hnd).signature x =
      (_root_.sigPos B.toBilinForm.toQuadraticMap,
        _root_.sigNeg B.toBilinForm.toQuadraticMap) :=
  Prod.ext (ContMDiffNondegenerateMetric.signature_fst _ x)
    (ContMDiffNondegenerateMetric.signature_snd _ x)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- Negation `-g` of a smooth nondegenerate metric `g`, reversing positive and negative inertia
indices while preserving smoothness, symmetry, and nondegeneracy. -/
def negNondegenerateMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁) where
  toContMDiffSection := -g.toContMDiffSection
  symm x := ⟨fun v w ↦ by
    change -g x v w = -g x w v
    rw [g.apply_comm x v w]⟩
  nondegenerate x := by
    refine ⟨fun v hv ↦ (g.nondegenerate x).1 v fun w ↦ ?_,
      fun w hw ↦ (g.nondegenerate x).2 w fun v ↦ ?_⟩
    · exact neg_eq_zero.mp (hv w)
    · exact neg_eq_zero.mp (hw v)

/-- Pointwise evaluation of `negNondegenerateMetric`. -/
@[simp, grind =]
lemma negNondegenerateMetric_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (x : M₁) (v w : TangentSpace I₁ x) :
    negNondegenerateMetric g x v w = -g x v w := by rfl

/-- Signature of `negNondegenerateMetric`: positive and negative inertia indices swap. -/
@[simp, grind =]
lemma signature_negNondegenerateMetric
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁)) (x : M₁) :
    (negNondegenerateMetric g).signature x = ((g.signature x).2, (g.signature x).1) := by
  have hq : (negNondegenerateMetric g x).toBilinForm.toQuadraticMap =
      (-1 : ℝ) • (g x).toBilinForm.toQuadraticMap := by
    ext v; simp [LinearMap.BilinMap.toQuadraticMap_apply]
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, g.signature_snd, hq,
      QuadraticForm.sigPos_smul_of_neg _ neg_one_lt_zero]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, g.signature_fst, hq,
      QuadraticForm.sigNeg_smul_of_neg _ neg_one_lt_zero]

/-- **Semi-Riemannian warped product metric** $M_1 \times_f M_2$ of smooth nondegenerate metrics
`g₁` on `M₁` and `g₂` on `M₂` with smooth nowhere-vanishing warping function `f : M₁ → ℝ`. -/
def warpedNondegenerateMetric
    (g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (f : M₁ → ℝ) (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁.prod I₂) (M := M₁ × M₂) where
  toContMDiffSection :=
    ⟨TauCeti.Manifold.warpedProdTangentSpaceBilinear (fun x ↦ g₁ x) f (fun y ↦ g₂ y),
      TauCeti.Manifold.contMDiff_warpedProdTangentSpaceBilinear g₁.contMDiff hf g₂.contMDiff⟩
  symm p := TauCeti.Manifold.isSymm_warpedProdTangentSpaceBilinear (g₁.symm p.1) (g₂.symm p.2)
  nondegenerate p :=
    TauCeti.Manifold.nondegenerate_warpedProdTangentSpaceBilinear (hf₀ p.1)
      (g₁.nondegenerate p.1) (g₂.nondegenerate p.2)

/-- Pointwise evaluation of `warpedNondegenerateMetric`. -/
@[simp, grind =]
lemma warpedNondegenerateMetric_apply
    (g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (f : M₁ → ℝ) (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    (p : M₁ × M₂) (v w : TangentSpace (I₁.prod I₂) p) :
    warpedNondegenerateMetric g₁ f hf hf₀ g₂ p v w =
      g₁ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        f p.1 ^ 2 * g₂ p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 :=
  TauCeti.Manifold.warpedProdTangentSpaceBilinear_apply p v w

/-- Signature additivity for `warpedNondegenerateMetric`: both positive and negative inertia
indices add across the base and fiber factors. -/
@[simp, grind =]
theorem signature_warpedNondegenerateMetric
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (f : M₁ → ℝ) (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    (p : M₁ × M₂) :
    (warpedNondegenerateMetric g₁ f hf hf₀ g₂).signature p =
      ((g₁.signature p.1).1 + (g₂.signature p.2).1,
       (g₁.signature p.1).2 + (g₂.signature p.2).2) := by
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, g₁.signature_fst,
      g₂.signature_fst]
    exact TauCeti.Manifold.sigPos_warpedProdTangentSpaceBilinear (hf₀ p.1)
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, g₁.signature_snd,
      g₂.signature_snd]
    exact TauCeti.Manifold.sigNeg_warpedProdTangentSpaceBilinear (hf₀ p.1)

private lemma mvfderiv_warpedNondegenerateMetric_prodVectorField
    (g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    {f : M₁ → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {X₁ Y₁ Z₁ : Π x : M₁, TangentSpace I₁ x} {X₂ Y₂ Z₂ : Π y : M₂, TangentSpace I₂ y}
    {p : M₁ × M₂}
    (hY₁ : MDiffAt (T% Y₁) p.1) (hZ₁ : MDiffAt (T% Z₁) p.1)
    (hY₂ : MDiffAt (T% Y₂) p.2) (hZ₂ : MDiffAt (T% Z₂) p.2) :
    mvfderiv (I₁.prod I₂)
        (fun q : M₁ × M₂ ↦ warpedNondegenerateMetric g₁ f hf hf₀ g₂ q
          (TauCeti.Manifold.prodVectorField Y₁ Y₂ q)
          (TauCeti.Manifold.prodVectorField Z₁ Z₂ q)) p
        (TauCeti.Manifold.prodVectorField X₁ X₂ p) =
      mvfderiv I₁ (fun x ↦ g₁ x (Y₁ x) (Z₁ x)) p.1 (X₁ p.1) +
        2 * f p.1 * mvfderiv I₁ f p.1 (X₁ p.1) * g₂ p.2 (Y₂ p.2) (Z₂ p.2) +
        f p.1 ^ 2 * mvfderiv I₂ (fun y ↦ g₂ y (Y₂ y) (Z₂ y)) p.2 (X₂ p.2) := by
  have hpair :
      (fun q : M₁ × M₂ ↦ warpedNondegenerateMetric g₁ f hf hf₀ g₂ q
        (TauCeti.Manifold.prodVectorField Y₁ Y₂ q)
        (TauCeti.Manifold.prodVectorField Z₁ Z₂ q)) =
      (fun x ↦ g₁ x (Y₁ x) (Z₁ x)) ∘ Prod.fst +
        ((fun x ↦ f x ^ 2) ∘ Prod.fst) * ((fun y ↦ g₂ y (Y₂ y) (Z₂ y)) ∘ Prod.snd) :=
    funext fun q ↦ by
      rw [warpedNondegenerateMetric_apply,
        TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
        TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, Pi.add_apply, Pi.mul_apply,
        Function.comp_apply, Function.comp_apply, Function.comp_apply]
  have hf_diff : MDiffAt f p.1 := (hf p.1).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ)
      ((fun x ↦ g₁ x (Y₁ x) (Z₁ x)) ∘ Prod.fst) p :=
    (g₁.mdifferentiableAt_apply (by simp) hY₁ hZ₁).comp p mdifferentiableAt_fst
  have hf₂ : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) ((fun x ↦ f x ^ 2) ∘ Prod.fst) p :=
    (hf_diff.pow 2).comp p mdifferentiableAt_fst
  have h₂ : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ)
      ((fun y ↦ g₂ y (Y₂ y) (Z₂ y)) ∘ Prod.snd) p :=
    (g₂.mdifferentiableAt_apply (by simp) hY₂ hZ₂).comp p mdifferentiableAt_snd
  have hsq : mvfderiv I₁ (fun x ↦ f x ^ 2) p.1 (X₁ p.1) =
      2 * f p.1 * mvfderiv I₁ f p.1 (X₁ p.1) := by
    simp only [pow_two, mvfderiv_fun_mul hf_diff hf_diff, add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpair, mvfderiv_add h₁ (hf₂.mul h₂), mvfderiv_mul hf₂ h₂]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply,
    TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Function.comp_apply, hsq]
  ring

/-- **Koszul formula on product fields of a semi-Riemannian warped product**:
`K = K₁ + f² K₂ + 2 f (df(X₁) g₂(Y₂, Z₂) + df(Y₁) g₂(Z₂, X₂) - df(Z₁) g₂(X₂, Y₂))`. -/
theorem koszul_warpedNondegenerateMetric_prodVectorField
    [CompleteSpace E₁] [CompleteSpace E₂]
    (g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    {f : M₁ → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {X₁ Y₁ Z₁ : Π x : M₁, TangentSpace I₁ x} {X₂ Y₂ Z₂ : Π y : M₂, TangentSpace I₂ y}
    {p : M₁ × M₂}
    (hX₁ : MDiffAt (T% X₁) p.1) (hY₁ : MDiffAt (T% Y₁) p.1) (hZ₁ : MDiffAt (T% Z₁) p.1)
    (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2) (hZ₂ : MDiffAt (T% Z₂) p.2) :
    (warpedNondegenerateMetric g₁ f hf hf₀ g₂).koszul
        (TauCeti.Manifold.prodVectorField X₁ X₂)
        (TauCeti.Manifold.prodVectorField Y₁ Y₂)
        (TauCeti.Manifold.prodVectorField Z₁ Z₂) p =
      g₁.koszul X₁ Y₁ Z₁ p.1 + f p.1 ^ 2 * g₂.koszul X₂ Y₂ Z₂ p.2 +
        2 * f p.1 * (mvfderiv I₁ f p.1 (X₁ p.1) * g₂ p.2 (Y₂ p.2) (Z₂ p.2) +
          mvfderiv I₁ f p.1 (Y₁ p.1) * g₂ p.2 (Z₂ p.2) (X₂ p.2) -
          mvfderiv I₁ f p.1 (Z₁ p.1) * g₂ p.2 (X₂ p.2) (Y₂ p.2)) := by
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply,
    mvfderiv_warpedNondegenerateMetric_prodVectorField g₁ hf hf₀ g₂ hY₁ hZ₁ hY₂ hZ₂,
    mvfderiv_warpedNondegenerateMetric_prodVectorField g₁ hf hf₀ g₂ hZ₁ hX₁ hZ₂ hX₂,
    mvfderiv_warpedNondegenerateMetric_prodVectorField g₁ hf hf₀ g₂ hX₁ hY₁ hX₂ hY₂,
    TauCeti.Manifold.mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂,
    TauCeti.Manifold.mlieBracket_prodVectorField hX₁ hZ₁ hX₂ hZ₂,
    TauCeti.Manifold.mlieBracket_prodVectorField hY₁ hZ₁ hY₂ hZ₂]
  simp only [warpedNondegenerateMetric_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  ring

/-- **O'Neill horizontal Levi-Civita formula for semi-Riemannian warped products**: for a
horizontal vector field `(W, 0)` on `M₁ ×_f M₂` differentiable at `p.1`,
`∇_u (W, 0) = (∇¹_{u₁} W, (df(W) / f) • u₂)`. -/
theorem leviCivitaConnection_warpedNondegenerateMetric_horizontal
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (g₁ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    {f : M₁ → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {W : Π x : M₁, TangentSpace I₁ x} {p : M₁ × M₂}
    (hW : MDiffAt (T% W) p.1) (u : TangentSpace (I₁.prod I₂) p) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        ((warpedNondegenerateMetric g₁ f hf hf₀ g₂).leviCivitaConnection
          (TauCeti.Manifold.prodVectorField W 0) p u) =
      (g₁.leviCivitaConnection W p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p u).1,
        (mvfderiv I₁ f p.1 (W p.1) / f p.1) •
          (TauCeti.Manifold.tangentSpaceProdEquiv p u).2) := by
  set gw := warpedNondegenerateMetric g₁ f hf hf₀ g₂
  set e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  have h0₂ : MDiffAt (T% (0 : Π y : M₂, TangentSpace I₂ y)) p.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₂)).mdifferentiableAt one_ne_zero
  have hX₁ := mdifferentiableAt_extend I₁ E₁ (V := TangentSpace I₁) (e u).1
  have hX₂ := mdifferentiableAt_extend I₂ E₂ (V := TangentSpace I₂) (e u).2
  have hXp : TauCeti.Manifold.prodVectorField
      (extend E₁ (e u).1 : Π x : M₁, TangentSpace I₁ x)
      (extend E₂ (e u).2 : Π y : M₂, TangentSpace I₂ y) p = u := by
    apply e.injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self,
      extend_apply_self]
  apply e.symm.injective
  apply gw.injective_apply_mdifferentiableAt_vectorField p
  ext Z hZ
  have hZ₁ := mdifferentiableAt_extend I₁ E₁ (V := TangentSpace I₁) (e (Z p)).1
  have hZ₂ := mdifferentiableAt_extend I₂ E₂ (V := TangentSpace I₂) (e (Z p)).2
  have hZp : TauCeti.Manifold.prodVectorField
      (extend E₁ (e (Z p)).1 : Π x : M₁, TangentSpace I₁ x)
      (extend E₂ (e (Z p)).2 : Π y : M₂, TangentSpace I₂ y) p = Z p := by
    apply e.injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField, extend_apply_self,
      extend_apply_self]
  have hkoszul := gw.two_apply_leviCivitaConnection_eq_koszul
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField hX₁ hX₂)
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField hW h0₂)
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  have hkos₂ : g₂.koszul (extend E₂ (e u).2) 0 (extend E₂ (e (Z p)).2) p.2 = 0 := by
    rw [← g₂.two_apply_leviCivitaConnection_eq_koszul hX₂ h0₂ hZ₂,
      g₂.leviCivitaConnection.isCovariantDerivativeOnUniv.zero]
    simp
  rw [koszul_warpedNondegenerateMetric_prodVectorField g₁ hf hf₀ g₂ hX₁ hW hZ₁ hX₂ h0₂ hZ₂,
    ← g₁.two_apply_leviCivitaConnection_eq_koszul hX₁ hW hZ₁, hkos₂,
    hXp, hZp, extend_apply_self, extend_apply_self, extend_apply_self, extend_apply_self] at hkoszul
  rw [e.symm_apply_apply]
  change warpedNondegenerateMetric g₁ f hf hf₀ g₂ p
      (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u) (Z p) =
    warpedNondegenerateMetric g₁ f hf hf₀ g₂ p (e.symm _) (Z p)
  rw [warpedNondegenerateMetric_apply, warpedNondegenerateMetric_apply, e.apply_symm_apply]
  simp only [Pi.zero_apply, map_zero, zero_apply, mul_zero, zero_add, sub_zero,
    map_smul, smul_apply, smul_eq_mul] at hkoszul ⊢
  have hdiv : f p.1 ^ 2 * (mvfderiv I₁ f p.1 (W p.1) / f p.1 *
      g₂ p.2 (e u).2 (TauCeti.Manifold.tangentSpaceProdEquiv p (Z p)).2) =
      f p.1 * (mvfderiv I₁ f p.1 (W p.1) * g₂ p.2 (e (Z p)).2 (e u).2) := by
    change f p.1 ^ 2 * (mvfderiv I₁ f p.1 (W p.1) / f p.1 * g₂ p.2 (e u).2 (e (Z p)).2) = _
    rw [g₂.apply_comm]
    have h0 := hf₀ p.1
    field_simp [h0]
  rw [hdiv]
  change g₁ p.1 (e (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u)).1
      (e (Z p)).1 +
    f p.1 ^ 2 * g₂ p.2 (e (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u)).2
      (e (Z p)).2 = _
  have hgw_eval : gw p (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u) (Z p) =
      g₁ p.1 (e (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u)).1
        (e (Z p)).1 +
        f p.1 ^ 2 * g₂ p.2
          (e (gw.leviCivitaConnection (TauCeti.Manifold.prodVectorField W 0) p u)).2 (e (Z p)).2 :=
    warpedNondegenerateMetric_apply g₁ f hf hf₀ g₂ p _ _
  linarith

end WarpedProduct

/-! ### 3. Domain-Authentic `[Nontrivial]` Witnesses for `IsLorentzianMetric` -/

section Witnesses

/-- Positive `[Nontrivial]` existential witness: 3-dimensional Minkowski spacetime
`ℝ × EuclideanSpace ℝ (Fin 2)` carries a smooth Lorentzian metric of signature `(2, 1)`. -/
theorem exists_nontrivial_isLorentzianMetric :
    ∃ g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := ℝ × EuclideanSpace ℝ (Fin 2)), IsLorentzianMetric 2 g := by
  let B₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -ContinuousLinearMap.mul ℝ ℝ
  have hsym₁ : B₁.toBilinForm.IsSymm := ⟨fun u w ↦ by simp [B₁, mul_comm]⟩
  have hnd₁ : B₁.toBilinForm.Nondegenerate := by
    refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [B₁] using hu 1
    · simpa [B₁] using hw 1
  let g₁ := constNondegenerateMetric B₁ hsym₁ hnd₁
  let B₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))
  have hsym₂ : B₂.toBilinForm.IsSymm := ⟨fun u w ↦ real_inner_comm w u⟩
  have hnd₂ : B₂.toBilinForm.Nondegenerate := by
    constructor <;>
    · intro u hu
      by_contra hu0
      exact (real_inner_self_pos.mpr hu0).ne' (hu u)
  let g₂ := constNondegenerateMetric B₂ hsym₂ hnd₂
  refine ⟨warpedNondegenerateMetric g₁ (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) g₂, ?_⟩
  rw [isLorentzianMetric_iff]
  intro p
  rw [signature_warpedNondegenerateMetric]
  have hpos₂ : B₂.toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ real_inner_self_pos.mpr hv
  have hneg₂ : _root_.sigNeg B₂.toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos₂ |>.1
  have hsum₂ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (hnd₂.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hsym₂))
  have hpos₂_eq : _root_.sigPos B₂.toBilinForm.toQuadraticMap = 2 := by
    rw [finrank_euclideanSpace_fin] at hsum₂
    omega
  have hq₁ : B₁.toBilinForm.toQuadraticMap =
      (-1 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap := by
    ext v; simp [B₁, LinearMap.BilinMap.toQuadraticMap_apply]
  have hpos_mul : (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap.PosDef := by
    intro v hv
    change 0 < v * v
    exact mul_self_pos.mpr hv
  have hneg_mul : _root_.sigNeg (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos_mul |>.1
  have hnd_mul : (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap.Nondegenerate :=
    (show (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.Nondegenerate from
      ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun u w ↦ mul_comm u w⟩)
  have hsum_mul := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd_mul
  have hpos1 : _root_.sigPos (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap = 1 := by
    rw [Module.finrank_self] at hsum_mul
    omega
  have hpos₁ : _root_.sigPos B₁.toBilinForm.toQuadraticMap = 0 := by
    rw [hq₁, QuadraticForm.sigPos_smul_of_neg _ neg_one_lt_zero, hneg_mul]
  have hneg₁ : _root_.sigNeg B₁.toBilinForm.toQuadraticMap = 1 := by
    rw [hq₁, QuadraticForm.sigNeg_smul_of_neg _ neg_one_lt_zero, hpos1]
  simp [g₁, g₂, hpos₁, hneg₁, hpos₂_eq, hneg₂]

/-- Negative `[Nontrivial]` existential witness: Euclidean 3-space `EuclideanSpace ℝ (Fin 3)` with
its positive-definite inner product has signature `(3, 0)` and is not Lorentzian for any `n`. -/
theorem exists_nontrivial_not_isLorentzianMetric :
    ∃ g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)),
      ∀ n : ℕ, ¬ IsLorentzianMetric n g := by
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hsym : B.toBilinForm.IsSymm := ⟨fun u w ↦ real_inner_comm w u⟩
  have hnd : B.toBilinForm.Nondegenerate := by
    constructor <;>
    · intro u hu
      by_contra hu0
      exact (real_inner_self_pos.mpr hu0).ne' (hu u)
  refine ⟨constNondegenerateMetric B hsym hnd, fun n hL ↦ ?_⟩
  have hpos : B.toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ real_inner_self_pos.mpr hv
  have hneg0 : _root_.sigNeg B.toBilinForm.toQuadraticMap = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos |>.1
  have h1 := congr_arg Prod.snd ((isLorentzianMetric_iff n _).mp hL 0)
  simp [hneg0] at h1

end Witnesses

end TauCeti.Manifold
