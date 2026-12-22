module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Orientation.Cover.Descent

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# De Rham Twisted Smooth Differential Forms and Orientation-Free Integration

On any finite-dimensional `C^∞` real manifold `M` (orientable or non-orientable), the orientation
double cover `OrientationCover I M` is a canonical smooth two-sheeted covering manifold equipped
with an orientation-reversing smooth deck involution `VectorBundleOrientationCover.deck` and a
canonical orientation `OrientationCover.canonicalOrientation`. Following de Rham, a *twisted* (or
*odd*) smooth differential `k`-form on `M` is a smooth `k`-form on `OrientationCover I M` that is
anti-invariant (`deck^* η = -η`) under the deck involution:

1. **Module and degree-transport structure**: `Manifold.TwistedForm I M F k` forms an `ℝ`-module
   and a `C^∞⟮I, M; ℝ⟯`-module via pullback of smooth base functions along the covering projection,
   with degree-transport equivalences `Manifold.TwistedForm.cast`.
2. **Exterior derivative and interior product**: `Manifold.TwistedForm.extDeriv` satisfies
   `d ∘ d = 0` (`Manifold.TwistedForm.extDeriv_comp_extDeriv`); smooth base vector fields lift
   canonically along the local diffeomorphism `VectorBundleOrientationCover.proj` to deck-related
   smooth vector fields (`Manifold.TwistedForm.liftVectorField`), inducing the interior product
   `Manifold.TwistedForm.interior` with nilpotency and anticommutativity.
3. **Mixed exterior algebra**: bilinear wedge pairings between untwisted and twisted forms
   (`Manifold.TwistedForm.wedgeWithLeft`, `Manifold.TwistedForm.wedgeWithRight`,
   `Manifold.TwistedForm.wedgeLeft`, `Manifold.TwistedForm.wedgeRight`) and descent of the wedge of
   two twisted forms to an untwisted base form (`Manifold.TwistedForm.wedgeTwisted`), together with
   graded commutativity, exterior-derivative Leibniz rules, and interior-product antiderivation
   identities.
4. **Orientation-free integration and Stokes' theorem**: `Manifold.TwistedForm.integral` integrates
   compactly supported twisted top-forms without choosing an orientation on `M`, obeys
   orientation-free Stokes' theorem (`Manifold.TwistedForm.integral_extDeriv_eq_zero`), and
   satisfies the fundamental lemma of the calculus of variations
   (`Manifold.TwistedForm.eq_zero_of_forall_integral_smul_eq_zero`).

## Main declarations

- `Manifold.TwistedForm`, `Manifold.TwistedForm.cast`,
  `Manifold.TwistedForm.instModuleContMDiffMap`.
- `Manifold.TwistedForm.extDeriv`, `Manifold.TwistedForm.extDeriv_comp_extDeriv`.
- `Manifold.TwistedForm.liftVectorField`, `Manifold.TwistedForm.interior`,
  `Manifold.TwistedForm.interior_self`, `Manifold.TwistedForm.interior_swap`.
- `Manifold.TwistedForm.wedgeWithLeft`, `Manifold.TwistedForm.wedgeWithRight`,
  `Manifold.TwistedForm.wedgeLeft`, `Manifold.TwistedForm.wedgeRight`,
  `Manifold.TwistedForm.wedgeTwisted`.
- `Manifold.TwistedForm.HasCompactSupport`, `Manifold.TwistedForm.integral`,
  `Manifold.TwistedForm.integral_extDeriv_eq_zero`,
  `Manifold.TwistedForm.eq_zero_of_forall_integral_smul_eq_zero`.

## References

* Yakov Itin, *Hilbert's energy-momentum tensor extended*, arXiv:2211.03092 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Manifold

/-- A smooth *twisted* (or *odd*, in the sense of de Rham) differential `k`-form with values in `F`
on a finite-dimensional smooth manifold `M`: a smooth `k`-form on `OrientationCover I M` that is
negated under pullback along the orientation-reversing deck involution. -/
@[ext]
structure TwistedForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) where
  /-- Underlying smooth differential `k`-form on the orientation double cover. -/
  toCoverForm : SmoothForm I (OrientationCover I M) F k
  /-- Oddness under the orientation-reversing deck involution. -/
  mpullback_deck :
    SmoothForm.mpullback VectorBundleOrientationCover.deck OrientationCover.contMDiff_deck
      toCoverForm = -toCoverForm

namespace TwistedForm

section LiftFunction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pullback of a smooth real function on `M` to `OrientationCover I M`. -/
def liftSmoothFun (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, OrientationCover I M; ℝ⟯ :=
  ⟨f ∘ VectorBundleOrientationCover.proj, f.contMDiff.comp OrientationCover.contMDiff_proj⟩

@[simp]
theorem liftSmoothFun_apply (f : C^∞⟮I, M; ℝ⟯) (p : OrientationCover I M) :
    liftSmoothFun f p = f p.proj := by
  rfl

end LiftFunction

section AlgebraicStructure

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

/-- Zero twisted differential `k`-form. -/
instance instZero : Zero (TwistedForm I M F k) :=
  ⟨⟨0, by simp⟩⟩

@[simp]
theorem toCoverForm_zero : (0 : TwistedForm I M F k).toCoverForm = 0 := by
  rfl

/-- Pointwise addition of twisted differential `k`-forms. -/
instance instAdd : Add (TwistedForm I M F k) :=
  ⟨fun η₁ η₂ ↦ ⟨η₁.toCoverForm + η₂.toCoverForm, by
    rw [map_add, η₁.mpullback_deck, η₂.mpullback_deck, neg_add]⟩⟩

@[simp]
theorem toCoverForm_add (η₁ η₂ : TwistedForm I M F k) :
    (η₁ + η₂).toCoverForm = η₁.toCoverForm + η₂.toCoverForm := by
  rfl

/-- Negation of a twisted differential `k`-form. -/
instance instNeg : Neg (TwistedForm I M F k) :=
  ⟨fun η ↦ ⟨-η.toCoverForm, by rw [map_neg, η.mpullback_deck, neg_neg]⟩⟩

@[simp]
theorem toCoverForm_neg (η : TwistedForm I M F k) :
    (-η).toCoverForm = -η.toCoverForm := by
  rfl

/-- Subtraction of twisted differential `k`-forms. -/
instance instSub : Sub (TwistedForm I M F k) :=
  ⟨fun η₁ η₂ ↦ ⟨η₁.toCoverForm - η₂.toCoverForm, by
    rw [map_sub, η₁.mpullback_deck, η₂.mpullback_deck]
    abel⟩⟩

@[simp]
theorem toCoverForm_sub (η₁ η₂ : TwistedForm I M F k) :
    (η₁ - η₂).toCoverForm = η₁.toCoverForm - η₂.toCoverForm := by
  rfl

/-- Real scalar multiplication on twisted differential `k`-forms. -/
instance instSMulReal : SMul ℝ (TwistedForm I M F k) :=
  ⟨fun c η ↦ ⟨c • η.toCoverForm, by rw [map_smul, η.mpullback_deck, smul_neg]⟩⟩

@[simp]
theorem toCoverForm_smul_real (c : ℝ) (η : TwistedForm I M F k) :
    (c • η).toCoverForm = c • η.toCoverForm := by
  rfl

/-- Additive commutative group structure on twisted differential `k`-forms. -/
instance instAddCommGroup : AddCommGroup (TwistedForm I M F k) where
  add := (· + ·)
  add_assoc a b c := by ext1; exact add_assoc _ _ _
  zero := 0
  zero_add a := by ext1; exact zero_add _
  add_zero a := by ext1; exact add_zero _
  nsmul n a := ⟨n • a.toCoverForm, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul, a.mpullback_deck, smul_neg,
      Nat.cast_smul_eq_nsmul]⟩
  nsmul_zero a := by ext1; exact zero_nsmul _
  nsmul_succ n a := by ext1; exact succ_nsmul _ _
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext1; exact sub_eq_add_neg _ _
  zsmul z a := ⟨z • a.toCoverForm, by
    rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, a.mpullback_deck, smul_neg,
      Int.cast_smul_eq_zsmul]⟩
  zsmul_zero' a := by ext1; exact zero_zsmul _
  zsmul_succ' n a := by ext1; exact SubNegMonoid.zsmul_succ' n a.toCoverForm
  zsmul_neg' n a := by ext1; exact SubNegMonoid.zsmul_neg' n a.toCoverForm
  neg_add_cancel a := by ext1; exact neg_add_cancel _
  add_comm a b := by ext1; exact add_comm _ _

/-- Real vector space structure on twisted differential `k`-forms. -/
instance instModuleReal : Module ℝ (TwistedForm I M F k) where
  one_smul a := by ext1; exact one_smul ℝ _
  mul_smul c d a := by ext1; exact mul_smul c d _
  smul_zero c := by ext1; exact smul_zero c
  smul_add c a b := by ext1; exact smul_add c _ _
  add_smul c d a := by ext1; exact add_smul c d _
  zero_smul a := by ext1; exact zero_smul ℝ _

@[simp]
theorem toCoverForm_sum {ι : Type*} (s : Finset ι) (f : ι → TwistedForm I M F k) :
    (∑ i ∈ s, f i).toCoverForm = ∑ i ∈ s, (f i).toCoverForm :=
  map_sum (AddMonoidHom.mk ⟨toCoverForm, toCoverForm_zero⟩ toCoverForm_add) f s

omit [FiniteDimensional ℝ E] in
private theorem mpullback_deck_smul_liftSmoothFun (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I (OrientationCover I M) F k) :
    SmoothForm.mpullback VectorBundleOrientationCover.deck OrientationCover.contMDiff_deck
        (liftSmoothFun f • φ) =
      liftSmoothFun f •
        SmoothForm.mpullback VectorBundleOrientationCover.deck
          OrientationCover.contMDiff_deck φ := by
  apply Subtype.ext
  funext p
  ext v
  simp [VectorBundleOrientationCover.proj_deck]

/-- Pointwise multiplication of a twisted differential form by a smooth real function on `M`. -/
instance instSMulContMDiffMap : SMul C^∞⟮I, M; ℝ⟯ (TwistedForm I M F k) :=
  ⟨fun f η ↦ ⟨liftSmoothFun f • η.toCoverForm, by
    rw [mpullback_deck_smul_liftSmoothFun, η.mpullback_deck, smul_neg]⟩⟩

@[simp]
theorem toCoverForm_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M F k) :
    (f • η).toCoverForm = liftSmoothFun f • η.toCoverForm := by
  rfl

/-- `C^∞(M, ℝ)`-module structure on twisted differential `k`-forms. -/
instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ (TwistedForm I M F k) where
  one_smul η := by
    ext1
    have h1 : liftSmoothFun (1 : C^∞⟮I, M; ℝ⟯) = 1 := by ext p; rfl
    rw [toCoverForm_smul_contMDiffMap, h1, one_smul]
  mul_smul f g η := by
    ext1
    have hfg : liftSmoothFun (f * g) = liftSmoothFun f * liftSmoothFun g := by ext p; rfl
    rw [toCoverForm_smul_contMDiffMap, hfg, mul_smul, toCoverForm_smul_contMDiffMap,
      toCoverForm_smul_contMDiffMap]
  smul_zero f := by ext1; simp
  smul_add f η₁ η₂ := by ext1; simp [smul_add]
  add_smul f g η := by
    ext1
    have hfg : liftSmoothFun (f + g) = liftSmoothFun f + liftSmoothFun g := by ext p; rfl
    rw [toCoverForm_smul_contMDiffMap, hfg, add_smul, toCoverForm_add,
      toCoverForm_smul_contMDiffMap, toCoverForm_smul_contMDiffMap]
  zero_smul η := by
    ext1
    have h0 : liftSmoothFun (0 : C^∞⟮I, M; ℝ⟯) = 0 := by ext p; rfl
    rw [toCoverForm_smul_contMDiffMap, h0, zero_smul, toCoverForm_zero]

/-- Compatibility of real and `C^∞(M, ℝ)` scalar actions on twisted differential forms. -/
instance instIsScalarTowerContMDiffMap :
    IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (TwistedForm I M F k) where
  smul_assoc c f η := by
    ext1
    have hcf : liftSmoothFun (c • f) = c • liftSmoothFun f := by ext p; rfl
    rw [toCoverForm_smul_contMDiffMap, hcf, smul_assoc, toCoverForm_smul_real,
      toCoverForm_smul_contMDiffMap]

/-- Commutativity of real and `C^∞(M, ℝ)` scalar actions on twisted differential forms. -/
instance instSMulCommClassContMDiffMap :
    SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ (TwistedForm I M F k) where
  smul_comm c f η := by
    ext1
    rw [toCoverForm_smul_real, toCoverForm_smul_contMDiffMap, toCoverForm_smul_contMDiffMap,
      toCoverForm_smul_real, smul_comm]

/-- Linear equivalence transporting the degree of a twisted differential form across `h : k = l`. -/
def cast (h : k = l) : TwistedForm I M F k ≃ₗ[ℝ] TwistedForm I M F l where
  toFun η := ⟨LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I (OrientationCover I M) F q)
    h η.toCoverForm, by
      cases h
      simpa using η.mpullback_deck⟩
  map_add' η₁ η₂ := by cases h; rfl
  map_smul' c η := by cases h; rfl
  invFun η := ⟨LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I (OrientationCover I M) F q)
    h.symm η.toCoverForm, by
      cases h
      simpa using η.mpullback_deck⟩
  left_inv η := by cases h; rfl
  right_inv η := by cases h; rfl

@[simp]
theorem toCoverForm_cast (h : k = l) (η : TwistedForm I M F k) :
    (cast h η).toCoverForm =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I (OrientationCover I M) F q)
        h η.toCoverForm := by
  rfl

@[simp]
theorem cast_rfl (η : TwistedForm I M F k) : cast rfl η = η := by
  rfl

theorem cast_cast {m : ℕ} (h₁ : k = l) (h₂ : l = m) (η : TwistedForm I M F k) :
    cast h₂ (cast h₁ η) = cast (h₁.trans h₂) η := by
  cases h₁; cases h₂; rfl

@[simp]
theorem cast_smul_contMDiffMap (h : k = l) (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M F k) :
    cast h (f • η) = f • cast h η := by
  cases h; rfl

theorem cast_symm (h : k = l) : (cast (I := I) (M := M) (F := F) h).symm = cast h.symm := by
  cases h; rfl

end AlgebraicStructure

section LiftVectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Canonical lift of a smooth vector field on `M` along `OrientationCover I M → M`. -/
def liftVectorField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : OrientationCover I M → Type _)⟯ :=
  ⟨VectorField.mpullback I I VectorBundleOrientationCover.proj X,
    X.contMDiff.mpullback_vectorField (OrientationCover.contMDiff_proj (n := ∞))
      (fun p ↦ (OrientationCover.isLocalDiffeomorph_proj (n := ∞)).isInvertible_mfderiv
        (by simp) p) (by simp)⟩

private theorem mfderiv_proj_liftVectorField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (p : OrientationCover I M) :
    mfderiv I I (VectorBundleOrientationCover.proj : OrientationCover I M → M) p
        (liftVectorField X p) = X p.proj := by
  have hinv := (OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M)
    (n := 1)).isInvertible_mfderiv one_ne_zero p
  exact hinv.self_apply_inverse (X p.proj)

private theorem mfderiv_deck_liftVectorField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (p : OrientationCover I M) :
    mfderiv I I (VectorBundleOrientationCover.deck : OrientationCover I M → OrientationCover I M) p
        (liftVectorField X p) =
      liftVectorField X (VectorBundleOrientationCover.deck p) := by
  have hcomp := mfderiv_comp p
    ((OrientationCover.contMDiff_proj (I := I) (M := M) (n := 1)).mdifferentiableAt one_ne_zero)
    ((OrientationCover.contMDiff_deck (I := I) (M := M) (n := 1)).mdifferentiableAt one_ne_zero)
  have hproj_deck : (VectorBundleOrientationCover.proj : OrientationCover I M → M) ∘
      VectorBundleOrientationCover.deck = VectorBundleOrientationCover.proj :=
    funext VectorBundleOrientationCover.proj_deck
  have hinvq := (OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M)
    (n := 1)).isInvertible_mfderiv one_ne_zero (VectorBundleOrientationCover.deck p)
  obtain ⟨Dq, hDq⟩ := hinvq
  apply Dq.injective
  have hcongr (f g : OrientationCover I M → M) (h : f = g) :
      (mfderiv I I f p (liftVectorField X p) : E) =
        (mfderiv I I g p (liftVectorField X p) : E) := by
    subst h
    rfl
  have hXcongr (x y : M) (h : x = y) : (X x : E) = (X y : E) := by
    subst h
    rfl
  have h1 :
      (Dq (mfderiv I I VectorBundleOrientationCover.deck p (liftVectorField X p)) : E) =
        (mfderiv I I (VectorBundleOrientationCover.proj ∘ VectorBundleOrientationCover.deck) p
          (liftVectorField X p) : E) := by
    rw [← Dq.coe_coe, hDq, ← ContinuousLinearMap.comp_apply, ← hcomp]
  have h2 :
      (mfderiv I I (VectorBundleOrientationCover.proj ∘ VectorBundleOrientationCover.deck) p
          (liftVectorField X p) : E) =
        (mfderiv I I VectorBundleOrientationCover.proj p (liftVectorField X p) : E) :=
    hcongr _ _ hproj_deck
  have h3 : (mfderiv I I VectorBundleOrientationCover.proj p (liftVectorField X p) : E) =
      (X p.proj : E) :=
    mfderiv_proj_liftVectorField X p
  have h4 : (X p.proj : E) = (X (VectorBundleOrientationCover.deck p).proj : E) :=
    hXcongr _ _ (VectorBundleOrientationCover.proj_deck p).symm
  have h5 : (Dq (liftVectorField X (VectorBundleOrientationCover.deck p)) : E) =
      (X (VectorBundleOrientationCover.deck p).proj : E) := by
    rw [← Dq.coe_coe, hDq, mfderiv_proj_liftVectorField]
  exact ((h1.trans h2).trans h3).trans (h4.trans h5.symm)

@[simp]
theorem liftVectorField_zero :
    liftVectorField (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = 0 := by
  ext p
  change (mfderiv I I VectorBundleOrientationCover.proj p).inverse 0 = 0
  simp

@[simp]
theorem liftVectorField_add (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    liftVectorField (X + Y) = liftVectorField X + liftVectorField Y := by
  ext p
  change (mfderiv I I VectorBundleOrientationCover.proj p).inverse (X p.proj + Y p.proj) = _
  exact map_add _ _ _

@[simp]
theorem liftVectorField_smul (c : ℝ) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    liftVectorField (c • X) = c • liftVectorField X := by
  ext p
  change (mfderiv I I VectorBundleOrientationCover.proj p).inverse (c • X p.proj) = _
  exact map_smul _ _ _

@[simp]
theorem liftVectorField_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    liftVectorField (f • X) = liftSmoothFun f • liftVectorField X := by
  ext p
  change (mfderiv I I VectorBundleOrientationCover.proj p).inverse ((f • X) p.proj) =
    (liftSmoothFun f • liftVectorField X) p
  simp only [ContMDiffSection.smul_apply, liftSmoothFun_apply]
  exact map_smul _ _ _

end LiftVectorField

section CartanOperations

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

/-- Exterior derivative `d : Ω^k_tw(M, F) →ₗ[ℝ] Ω^{k+1}_tw(M, F)` on twisted smooth forms. -/
def extDeriv (k : ℕ) : TwistedForm I M F k →ₗ[ℝ] TwistedForm I M F (k + 1) where
  toFun η := ⟨mextDerivₗ I k η.toCoverForm, by
    rw [← SmoothForm.mextDerivₗ_mpullback VectorBundleOrientationCover.deck
      OrientationCover.contMDiff_deck k η.toCoverForm, η.mpullback_deck, map_neg]⟩
  map_add' η₁ η₂ := by ext1; simp
  map_smul' c η := by ext1; simp

@[simp]
theorem toCoverForm_extDeriv (η : TwistedForm I M F k) :
    (extDeriv k η).toCoverForm = mextDerivₗ I k η.toCoverForm := by
  rfl

theorem extDeriv_cast (h : k = l) (η : TwistedForm I M F k) :
    extDeriv l (cast h η) = cast (by omega) (extDeriv k η) := by
  cases h; rfl

/-- Nilpotency `d ∘ d = 0` of the exterior derivative on twisted smooth forms. -/
@[simp]
theorem extDeriv_extDeriv (η : TwistedForm I M F k) :
    extDeriv (k + 1) (extDeriv k η) = 0 := by
  ext1
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I)
    (M := OrientationCover I M) (F := F) k) η.toCoverForm

/-- Linear-map formulation `d ∘ₗ d = 0` of exterior derivative nilpotency on twisted forms. -/
@[simp]
theorem extDeriv_comp_extDeriv (k : ℕ) :
    (extDeriv (I := I) (M := M) (F := F) (k + 1)).comp (extDeriv k) = 0 := by
  ext η : 1
  exact extDeriv_extDeriv η

private theorem mpullback_deck_interior_liftVectorField
    (φ : SmoothForm I (OrientationCover I M) F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.mpullback VectorBundleOrientationCover.deck OrientationCover.contMDiff_deck
        (φ.interior (liftVectorField X)) =
      (SmoothForm.mpullback VectorBundleOrientationCover.deck OrientationCover.contMDiff_deck
        φ).interior (liftVectorField X) := by
  apply Subtype.ext
  funext p
  ext v
  simp only [SmoothForm.mpullback_apply, SmoothForm.interior_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using (mfderiv_deck_liftVectorField X p).symm
  · simp

/-- Interior product (contraction) of a twisted `(k + 1)`-form with a smooth vector field on `M`. -/
def interior (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : TwistedForm I M F k :=
  ⟨η.toCoverForm.interior (liftVectorField X), by
    rw [mpullback_deck_interior_liftVectorField, η.mpullback_deck, SmoothForm.interior_neg]⟩

@[simp]
theorem toCoverForm_interior (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (η.interior X).toCoverForm = η.toCoverForm.interior (liftVectorField X) := by
  rfl

theorem interior_cast (h : k + 1 = l + 1) (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (cast h η).interior X = cast (by omega) (η.interior X) := by
  have hk : k = l := Nat.succ.inj h
  subst hk
  rfl

@[simp]
theorem interior_zero_field (η : TwistedForm I M F (k + 1)) : η.interior 0 = 0 := by
  ext1; simp

@[simp]
theorem interior_zero (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (0 : TwistedForm I M F (k + 1)).interior X = 0 := by
  ext1; simp

@[simp]
theorem interior_add_field (η : TwistedForm I M F (k + 1))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    η.interior (X + Y) = η.interior X + η.interior Y := by
  ext1; simp [SmoothForm.interior_add_field]

@[simp]
theorem interior_smul_field (c : ℝ) (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    η.interior (c • X) = c • η.interior X := by
  ext1; simp [SmoothForm.interior_smul_field]

@[simp]
theorem interior_neg_field (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    η.interior (-X) = -η.interior X := by
  rw [← neg_one_smul ℝ X, interior_smul_field, neg_one_smul]

@[simp]
theorem interior_sub_field (η : TwistedForm I M F (k + 1))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    η.interior (X - Y) = η.interior X - η.interior Y := by
  rw [sub_eq_add_neg, interior_add_field, interior_neg_field, sub_eq_add_neg]

@[simp]
theorem interior_smul_contMDiffMap_field (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    η.interior (f • X) = f • η.interior X := by
  ext1; simp [SmoothForm.interior_smul_contMDiffMap_field]

@[simp]
theorem interior_add (η₁ η₂ : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (η₁ + η₂).interior X = η₁.interior X + η₂.interior X := by
  ext1; simp [SmoothForm.interior_add]

@[simp]
theorem interior_sub (η₁ η₂ : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (η₁ - η₂).interior X = η₁.interior X - η₂.interior X := by
  ext1; simp [SmoothForm.interior_sub]

@[simp]
theorem interior_neg (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (-η).interior X = -η.interior X := by
  ext1; simp [SmoothForm.interior_neg]

@[simp]
theorem interior_smul (c : ℝ) (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (c • η).interior X = c • η.interior X := by
  ext1; simp [SmoothForm.interior_smul]

@[simp]
theorem interior_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (f • η).interior X = f • η.interior X := by
  ext1; simp [SmoothForm.interior_smul_contMDiffMap]

/-- Repeated contraction of a twisted form with the same vector field vanishes. -/
@[simp]
theorem interior_self (η : TwistedForm I M F (k + 2))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (η.interior X).interior X = 0 := by
  ext1; simp [SmoothForm.interior_self]

/-- Contraction of a twisted form with two vector fields anticommutes:
`X ⌋ (Y ⌋ η) = - Y ⌋ (X ⌋ η)`. -/
theorem interior_swap (η : TwistedForm I M F (k + 2))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (η.interior Y).interior X = -(η.interior X).interior Y := by
  ext1
  rw [toCoverForm_interior, toCoverForm_interior, toCoverForm_neg, toCoverForm_interior,
    toCoverForm_interior, SmoothForm.interior_swap]

end CartanOperations

section LiftUntwisted

variable {E H M F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {k : ℕ}

/-- Pullback of an untwisted smooth form on `M` to `OrientationCover I M`. -/
def liftUntwisted : SmoothForm I M F₁ k →ₗ[ℝ] SmoothForm I (OrientationCover I M) F₁ k :=
  SmoothForm.mpullback VectorBundleOrientationCover.proj OrientationCover.contMDiff_proj

@[simp]
theorem liftUntwisted_apply (φ : SmoothForm I M F₁ k) (p : OrientationCover I M)
    (v : Fin k → TangentSpace I p) :
    (liftUntwisted φ).val p v =
      φ.val p.proj (fun i ↦ mfderiv I I VectorBundleOrientationCover.proj p (v i)) := by
  simp [liftUntwisted]

@[simp]
theorem mpullback_deck_liftUntwisted [FiniteDimensional ℝ E] (φ : SmoothForm I M F₁ k) :
    SmoothForm.mpullback VectorBundleOrientationCover.deck OrientationCover.contMDiff_deck
        (liftUntwisted φ) = liftUntwisted φ :=
  OrientationCover.exists_smoothForm_mpullback_proj_eq_iff.mp ⟨φ, rfl⟩

@[simp]
theorem liftUntwisted_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M F₁ k) :
    liftUntwisted (f • φ) = liftSmoothFun f • liftUntwisted φ := by
  apply Subtype.ext
  funext p
  ext v
  simp [liftUntwisted]

@[simp]
theorem liftUntwisted_ofFunction (f : C^∞⟮I, M; ℝ⟯) :
    liftUntwisted (SmoothForm.ofFunction f) = SmoothForm.ofFunction (liftSmoothFun f) := by
  apply Subtype.ext
  funext p
  ext v
  simp [liftUntwisted, SmoothForm.coe_ofFunction]

@[simp]
theorem mextDerivₗ_liftUntwisted (φ : SmoothForm I M F₁ k) :
    mextDerivₗ I k (liftUntwisted φ) = liftUntwisted (mextDerivₗ I k φ) :=
  SmoothForm.mextDerivₗ_mpullback VectorBundleOrientationCover.proj
    OrientationCover.contMDiff_proj k φ

@[simp]
theorem interior_liftUntwisted [FiniteDimensional ℝ E] (φ : SmoothForm I M F₁ (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (liftUntwisted φ).interior (liftVectorField X) = liftUntwisted (φ.interior X) := by
  apply Subtype.ext
  funext p
  ext v
  simp only [liftUntwisted, SmoothForm.interior_apply, SmoothForm.mpullback_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using mfderiv_proj_liftVectorField X p
  · simp

end LiftUntwisted

section MixedWedgePaired

variable {E H M F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l : ℕ}

/-- Paired exterior product `(untwisted k-form) ∧_μ (twisted l-form) → twisted (k + l)-form`. -/
def wedgeWithLeft (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    SmoothForm I M F₁ k →ₗ[ℝ] TwistedForm I M F₂ l →ₗ[ℝ] TwistedForm I M F₃ (k + l) where
  toFun φ :=
    { toFun := fun η ↦
        ⟨SmoothForm.wedgeWith μ (liftUntwisted φ) η.toCoverForm, by
          rw [SmoothForm.mpullback_wedgeWith, mpullback_deck_liftUntwisted, η.mpullback_deck,
            map_neg]⟩
      map_add' := fun η₁ η₂ ↦ by ext1; simp
      map_smul' := fun c η ↦ by ext1; simp }
  map_add' φ₁ φ₂ := by ext η : 2; simp
  map_smul' c φ := by ext η : 2; simp

@[simp]
theorem toCoverForm_wedgeWithLeft (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (η : TwistedForm I M F₂ l) :
    (wedgeWithLeft μ φ η).toCoverForm =
      SmoothForm.wedgeWith μ (liftUntwisted φ) η.toCoverForm := by
  rfl

/-- Paired exterior product `(twisted k-form) ∧_μ (untwisted l-form) → twisted (k + l)-form`. -/
def wedgeWithRight (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    TwistedForm I M F₁ k →ₗ[ℝ] SmoothForm I M F₂ l →ₗ[ℝ] TwistedForm I M F₃ (k + l) where
  toFun η :=
    { toFun := fun ψ ↦
        ⟨SmoothForm.wedgeWith μ η.toCoverForm (liftUntwisted ψ), by
          rw [SmoothForm.mpullback_wedgeWith, η.mpullback_deck, mpullback_deck_liftUntwisted,
            map_neg, LinearMap.neg_apply]⟩
      map_add' := fun ψ₁ ψ₂ ↦ by ext1; simp
      map_smul' := fun c ψ ↦ by ext1; simp }
  map_add' η₁ η₂ := by ext ψ : 2; simp
  map_smul' c η := by ext ψ : 2; simp

@[simp]
theorem toCoverForm_wedgeWithRight (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (η : TwistedForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    (wedgeWithRight μ η ψ).toCoverForm =
      SmoothForm.wedgeWith μ η.toCoverForm (liftUntwisted ψ) := by
  rfl

/-- Graded Leibniz rule for the paired exterior derivative of `φ ∧_μ η`. -/
theorem extDeriv_wedgeWithLeft (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ k)
    (η : TwistedForm I M F₂ l) :
    extDeriv (k + l) (wedgeWithLeft μ φ η) =
      cast (show k + 1 + l = k + l + 1 by omega) (wedgeWithLeft μ (mextDerivₗ I k φ) η) +
        (-1 : ℝ) ^ k • wedgeWithLeft μ φ (extDeriv l η) := by
  ext1
  rw [toCoverForm_extDeriv, toCoverForm_wedgeWithLeft, SmoothForm.mextDerivₗ_wedgeWith,
    mextDerivₗ_liftUntwisted, toCoverForm_add, toCoverForm_cast, toCoverForm_wedgeWithLeft,
    toCoverForm_smul_real, toCoverForm_wedgeWithLeft, toCoverForm_extDeriv]
  rfl

/-- Graded Leibniz rule for the paired exterior derivative of `η ∧_μ ψ`. -/
theorem extDeriv_wedgeWithRight (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (η : TwistedForm I M F₁ k)
    (ψ : SmoothForm I M F₂ l) :
    extDeriv (k + l) (wedgeWithRight μ η ψ) =
      cast (show k + 1 + l = k + l + 1 by omega) (wedgeWithRight μ (extDeriv k η) ψ) +
        (-1 : ℝ) ^ k • wedgeWithRight μ η (mextDerivₗ I l ψ) := by
  ext1
  rw [toCoverForm_extDeriv, toCoverForm_wedgeWithRight, SmoothForm.mextDerivₗ_wedgeWith,
    mextDerivₗ_liftUntwisted, toCoverForm_add, toCoverForm_cast, toCoverForm_wedgeWithRight,
    toCoverForm_smul_real, toCoverForm_wedgeWithRight, toCoverForm_extDeriv]
  rfl

end MixedWedgePaired

section MixedWedgeReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k l : ℕ}

/-- Real exterior product `(untwisted k-form) ∧ (twisted l-form) → twisted (k + l)-form`. -/
def wedgeLeft :
    SmoothForm I M ℝ k →ₗ[ℝ] TwistedForm I M ℝ l →ₗ[ℝ] TwistedForm I M ℝ (k + l) :=
  wedgeWithLeft (ContinuousLinearMap.mul ℝ ℝ)

@[simp]
theorem toCoverForm_wedgeLeft (φ : SmoothForm I M ℝ k) (η : TwistedForm I M ℝ l) :
    (wedgeLeft φ η).toCoverForm = SmoothForm.wedge (liftUntwisted φ) η.toCoverForm := by
  simp [wedgeLeft, SmoothForm.wedge_def]

/-- Real exterior product `(twisted k-form) ∧ (untwisted l-form) → twisted (k + l)-form`. -/
def wedgeRight :
    TwistedForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l →ₗ[ℝ] TwistedForm I M ℝ (k + l) :=
  wedgeWithRight (ContinuousLinearMap.mul ℝ ℝ)

@[simp]
theorem toCoverForm_wedgeRight (η : TwistedForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    (wedgeRight η ψ).toCoverForm = SmoothForm.wedge η.toCoverForm (liftUntwisted ψ) := by
  simp [wedgeRight, SmoothForm.wedge_def]

private theorem exists_untwisted_of_wedge_twisted (η₁ : TwistedForm I M ℝ k)
    (η₂ : TwistedForm I M ℝ l) :
    ∃ ψ : SmoothForm I M ℝ (k + l),
      SmoothForm.mpullback VectorBundleOrientationCover.proj OrientationCover.contMDiff_proj ψ =
        SmoothForm.wedge η₁.toCoverForm η₂.toCoverForm := by
  apply OrientationCover.exists_smoothForm_mpullback_proj_eq_iff.mpr
  rw [SmoothForm.mpullback_wedge, η₁.mpullback_deck, η₂.mpullback_deck, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg]

private def wedgeTwistedFun (η₁ : TwistedForm I M ℝ k) (η₂ : TwistedForm I M ℝ l) :
    SmoothForm I M ℝ (k + l) :=
  (exists_untwisted_of_wedge_twisted η₁ η₂).choose

private theorem liftUntwisted_wedgeTwistedFun (η₁ : TwistedForm I M ℝ k)
    (η₂ : TwistedForm I M ℝ l) :
    liftUntwisted (wedgeTwistedFun η₁ η₂) = SmoothForm.wedge η₁.toCoverForm η₂.toCoverForm :=
  (exists_untwisted_of_wedge_twisted η₁ η₂).choose_spec

/-- Exterior product of two real twisted forms, descending uniquely to an untwisted `(k + l)`-form
on `M`. -/
def wedgeTwisted :
    TwistedForm I M ℝ k →ₗ[ℝ] TwistedForm I M ℝ l →ₗ[ℝ] SmoothForm I M ℝ (k + l) :=
  LinearMap.mk₂ ℝ wedgeTwistedFun
    (fun η₁ η₂ b ↦ OrientationCover.smoothForm_mpullback_proj_injective <| by
      change liftUntwisted _ = liftUntwisted _
      rw [map_add, liftUntwisted_wedgeTwistedFun, liftUntwisted_wedgeTwistedFun,
        liftUntwisted_wedgeTwistedFun, toCoverForm_add, map_add, LinearMap.add_apply])
    (fun c η₁ b ↦ OrientationCover.smoothForm_mpullback_proj_injective <| by
      change liftUntwisted _ = liftUntwisted _
      rw [map_smul, liftUntwisted_wedgeTwistedFun, liftUntwisted_wedgeTwistedFun,
        toCoverForm_smul_real, map_smul, LinearMap.smul_apply])
    (fun η₁ a b ↦ OrientationCover.smoothForm_mpullback_proj_injective <| by
      change liftUntwisted _ = liftUntwisted _
      rw [map_add, liftUntwisted_wedgeTwistedFun, liftUntwisted_wedgeTwistedFun,
        liftUntwisted_wedgeTwistedFun, toCoverForm_add, map_add])
    (fun c η₁ a ↦ OrientationCover.smoothForm_mpullback_proj_injective <| by
      change liftUntwisted _ = liftUntwisted _
      rw [map_smul, liftUntwisted_wedgeTwistedFun, liftUntwisted_wedgeTwistedFun,
        toCoverForm_smul_real, map_smul])

@[simp]
theorem liftUntwisted_wedgeTwisted (η₁ : TwistedForm I M ℝ k) (η₂ : TwistedForm I M ℝ l) :
    liftUntwisted (wedgeTwisted η₁ η₂) = SmoothForm.wedge η₁.toCoverForm η₂.toCoverForm :=
  liftUntwisted_wedgeTwistedFun η₁ η₂

/-- Graded commutativity between `wedgeLeft` and `wedgeRight`:
`φ ∧ η = (-1)^(k * l) (η ∧ φ)` up to `Nat.add_comm`. -/
theorem wedgeLeft_comm (φ : SmoothForm I M ℝ k) (η : TwistedForm I M ℝ l) :
    wedgeLeft φ η = (-1 : ℝ) ^ (k * l) • cast (Nat.add_comm l k) (wedgeRight η φ) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_wedgeLeft, toCoverForm_smul_real, toCoverForm_cast]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply,
    SmoothForm.cast_apply, toCoverForm_wedgeRight]
  exact SmoothForm.wedge_comm (liftUntwisted φ) η.toCoverForm p v

/-- Graded commutativity between `wedgeRight` and `wedgeLeft`:
`η ∧ φ = (-1)^(k * l) (φ ∧ η)` up to `Nat.add_comm`. -/
theorem wedgeRight_comm (η : TwistedForm I M ℝ k) (φ : SmoothForm I M ℝ l) :
    wedgeRight η φ = (-1 : ℝ) ^ (k * l) • cast (Nat.add_comm l k) (wedgeLeft φ η) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_wedgeRight, toCoverForm_smul_real, toCoverForm_cast]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply,
    SmoothForm.cast_apply, toCoverForm_wedgeLeft]
  exact SmoothForm.wedge_comm η.toCoverForm (liftUntwisted φ) p v

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_wedge_smul_left (g : C^∞⟮I, OrientationCover I M; ℝ⟯)
    (α : SmoothForm I (OrientationCover I M) ℝ k)
    (β : SmoothForm I (OrientationCover I M) ℝ l) :
    SmoothForm.wedge (g • α) β = g • SmoothForm.wedge α β := by
  apply Subtype.ext
  funext p
  ext v
  rw [SmoothForm.wedge_apply, SmoothForm.smul_contMDiffMap_apply, SmoothForm.wedge_apply]
  simp only [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, Finset.mul_sum,
    Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_wedge_smul_right (g : C^∞⟮I, OrientationCover I M; ℝ⟯)
    (α : SmoothForm I (OrientationCover I M) ℝ k)
    (β : SmoothForm I (OrientationCover I M) ℝ l) :
    SmoothForm.wedge α (g • β) = g • SmoothForm.wedge α β := by
  apply Subtype.ext; funext p; ext v
  rw [SmoothForm.wedge_comm, smoothForm_wedge_smul_left, SmoothForm.smul_contMDiffMap_apply,
    smul_comm ((-1 : ℝ) ^ (k * l)) (g p), ← SmoothForm.wedge_comm,
    ← SmoothForm.smul_contMDiffMap_apply]

/-- `C^∞(M, ℝ)`-linearity of `wedgeLeft` in its left argument. -/
@[simp]
theorem wedgeLeft_smul_contMDiffMap_left (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k)
    (η : TwistedForm I M ℝ l) :
    wedgeLeft (f • φ) η = f • wedgeLeft φ η := by
  ext1
  rw [toCoverForm_wedgeLeft, toCoverForm_smul_contMDiffMap, liftUntwisted_smul_contMDiffMap,
    toCoverForm_wedgeLeft, smoothForm_wedge_smul_left]

/-- `C^∞(M, ℝ)`-linearity of `wedgeLeft` in its right argument. -/
@[simp]
theorem wedgeLeft_smul_contMDiffMap_right (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k)
    (η : TwistedForm I M ℝ l) :
    wedgeLeft φ (f • η) = f • wedgeLeft φ η := by
  ext1
  rw [toCoverForm_wedgeLeft, toCoverForm_smul_contMDiffMap, toCoverForm_smul_contMDiffMap,
    toCoverForm_wedgeLeft, smoothForm_wedge_smul_right]

/-- `C^∞(M, ℝ)`-linearity of `wedgeRight` in its left argument. -/
@[simp]
theorem wedgeRight_smul_contMDiffMap_left (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    wedgeRight (f • η) ψ = f • wedgeRight η ψ := by
  ext1
  rw [toCoverForm_wedgeRight, toCoverForm_smul_contMDiffMap, toCoverForm_smul_contMDiffMap,
    toCoverForm_wedgeRight, smoothForm_wedge_smul_left]

/-- `C^∞(M, ℝ)`-linearity of `wedgeRight` in its right argument. -/
@[simp]
theorem wedgeRight_smul_contMDiffMap_right (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    wedgeRight η (f • ψ) = f • wedgeRight η ψ := by
  ext1
  rw [toCoverForm_wedgeRight, toCoverForm_smul_contMDiffMap, liftUntwisted_smul_contMDiffMap,
    toCoverForm_wedgeRight, smoothForm_wedge_smul_right]

/-- Associativity `(φ ∧ ψ) ∧ η = φ ∧ (ψ ∧ η)` for two untwisted forms and one twisted form. -/
theorem wedgeLeft_wedge (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) {m : ℕ}
    (η : TwistedForm I M ℝ m) :
    wedgeLeft (SmoothForm.wedge φ ψ) η =
      cast (Nat.add_assoc k l m).symm (wedgeLeft φ (wedgeLeft ψ η)) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_wedgeLeft, toCoverForm_cast, SmoothForm.cast_apply, toCoverForm_wedgeLeft,
    toCoverForm_wedgeLeft]
  have hpull : liftUntwisted (SmoothForm.wedge φ ψ) =
      SmoothForm.wedge (liftUntwisted φ) (liftUntwisted ψ) :=
    SmoothForm.mpullback_wedge _ OrientationCover.contMDiff_proj φ ψ
  rw [hpull]
  exact SmoothForm.wedge_assoc_apply (liftUntwisted φ) (liftUntwisted ψ) η.toCoverForm p v

/-- Associativity `(η ∧ φ) ∧ ψ = η ∧ (φ ∧ ψ)` for one twisted form and two untwisted forms. -/
theorem wedgeRight_wedge (η : TwistedForm I M ℝ k) (φ : SmoothForm I M ℝ l) {m : ℕ}
    (ψ : SmoothForm I M ℝ m) :
    wedgeRight (wedgeRight η φ) ψ =
      cast (Nat.add_assoc k l m).symm (wedgeRight η (SmoothForm.wedge φ ψ)) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_wedgeRight, toCoverForm_cast, SmoothForm.cast_apply, toCoverForm_wedgeRight,
    toCoverForm_wedgeRight]
  have hpull : liftUntwisted (SmoothForm.wedge φ ψ) =
      SmoothForm.wedge (liftUntwisted φ) (liftUntwisted ψ) :=
    SmoothForm.mpullback_wedge _ OrientationCover.contMDiff_proj φ ψ
  rw [hpull]
  exact SmoothForm.wedge_assoc_apply η.toCoverForm (liftUntwisted φ) (liftUntwisted ψ) p v

/-- Associativity `(φ ∧ η) ∧ ψ = φ ∧ (η ∧ ψ)` for untwisted `φ, ψ` and twisted `η`. -/
theorem wedgeRight_wedgeLeft (φ : SmoothForm I M ℝ k) (η : TwistedForm I M ℝ l) {m : ℕ}
    (ψ : SmoothForm I M ℝ m) :
    wedgeRight (wedgeLeft φ η) ψ =
      cast (Nat.add_assoc k l m).symm (wedgeLeft φ (wedgeRight η ψ)) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_wedgeRight, toCoverForm_cast, SmoothForm.cast_apply, toCoverForm_wedgeLeft,
    toCoverForm_wedgeLeft, toCoverForm_wedgeRight]
  exact SmoothForm.wedge_assoc_apply (liftUntwisted φ) η.toCoverForm (liftUntwisted ψ) p v

/-- Graded Leibniz rule for the exterior derivative of `φ ∧ η`:
`d(φ ∧ η) = dφ ∧ η + (-1)^k φ ∧ dη`. -/
theorem extDeriv_wedgeLeft (φ : SmoothForm I M ℝ k) (η : TwistedForm I M ℝ l) :
    extDeriv (k + l) (wedgeLeft φ η) =
      cast (show k + 1 + l = k + l + 1 by omega) (wedgeLeft (mextDerivₗ I k φ) η) +
        (-1 : ℝ) ^ k • wedgeLeft φ (extDeriv l η) :=
  extDeriv_wedgeWithLeft (ContinuousLinearMap.mul ℝ ℝ) φ η

/-- Graded Leibniz rule for the exterior derivative of `η ∧ ψ`:
`d(η ∧ ψ) = dη ∧ ψ + (-1)^k η ∧ dψ`. -/
theorem extDeriv_wedgeRight (η : TwistedForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    extDeriv (k + l) (wedgeRight η ψ) =
      cast (show k + 1 + l = k + l + 1 by omega) (wedgeRight (extDeriv k η) ψ) +
        (-1 : ℝ) ^ k • wedgeRight η (mextDerivₗ I l ψ) :=
  extDeriv_wedgeWithRight (ContinuousLinearMap.mul ℝ ℝ) η ψ

/-- Antiderivation rule for interior product of `φ ∧ η` (`deg φ = k + 1`, `deg η = l + 1`):
`X ⌋ (φ ∧ η) = (X ⌋ φ) ∧ η + (-1)^(k + 1) φ ∧ (X ⌋ η)`. -/
theorem interior_wedgeLeft_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (k + 1)) (η : TwistedForm I M ℝ (l + 1)) :
    (wedgeLeft φ η).interior X =
      cast (show k + (l + 1) = k + 1 + l by omega) (wedgeLeft (φ.interior X) η) +
        (-1 : ℝ) ^ (k + 1) • wedgeLeft φ (η.interior X) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_interior, toCoverForm_wedgeLeft, SmoothForm.coe_interior, SmoothForm.coe_wedge,
    RoughForm.interior_wedge_apply, toCoverForm_add, toCoverForm_cast, toCoverForm_smul_real,
    SmoothForm.add_toRoughForm, Pi.add_apply, add_apply,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, smul_apply,
    SmoothForm.cast_apply, toCoverForm_wedgeLeft, toCoverForm_wedgeLeft, SmoothForm.coe_wedge,
    SmoothForm.coe_wedge, ← SmoothForm.coe_interior (liftUntwisted φ) (liftVectorField X),
    interior_liftUntwisted, ← SmoothForm.coe_interior η.toCoverForm (liftVectorField X),
    ← toCoverForm_interior]

/-- Antiderivation rule for interior product of `η ∧ ψ` (`deg η = k + 1`, `deg ψ = l + 1`):
`X ⌋ (η ∧ ψ) = (X ⌋ η) ∧ ψ + (-1)^(k + 1) η ∧ (X ⌋ ψ)`. -/
theorem interior_wedgeRight_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (η : TwistedForm I M ℝ (k + 1)) (ψ : SmoothForm I M ℝ (l + 1)) :
    (wedgeRight η ψ).interior X =
      cast (show k + (l + 1) = k + 1 + l by omega) (wedgeRight (η.interior X) ψ) +
        (-1 : ℝ) ^ (k + 1) • wedgeRight η (ψ.interior X) := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_interior, toCoverForm_wedgeRight, SmoothForm.coe_interior, SmoothForm.coe_wedge,
    RoughForm.interior_wedge_apply, toCoverForm_add, toCoverForm_cast, toCoverForm_smul_real,
    SmoothForm.add_toRoughForm, Pi.add_apply, add_apply,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, smul_apply,
    SmoothForm.cast_apply, toCoverForm_wedgeRight, toCoverForm_wedgeRight, SmoothForm.coe_wedge,
    SmoothForm.coe_wedge, ← SmoothForm.coe_interior η.toCoverForm (liftVectorField X),
    ← toCoverForm_interior, ← SmoothForm.coe_interior (liftUntwisted ψ) (liftVectorField X),
    interior_liftUntwisted]

/-- Interior product of `η ∧ ψ` when `ψ` is an untwisted `0`-form (`X ⌋ (η ∧ ψ) = (X ⌋ η) ∧ ψ`). -/
theorem interior_wedgeRight_zero_right (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (η : TwistedForm I M ℝ (k + 1)) (ψ : SmoothForm I M ℝ 0) :
    (wedgeRight η ψ).interior X = wedgeRight (η.interior X) ψ := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_interior, SmoothForm.interior_apply, toCoverForm_wedgeRight,
    SmoothForm.wedge_apply_zero_right, toCoverForm_wedgeRight, SmoothForm.wedge_apply_zero_right,
    toCoverForm_interior, SmoothForm.interior_apply]

/-- Interior product of `φ ∧ η` when `η` is a twisted `0`-form (`X ⌋ (φ ∧ η) = (X ⌋ φ) ∧ η`). -/
theorem interior_wedgeLeft_zero_right (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (k + 1)) (η : TwistedForm I M ℝ 0) :
    (wedgeLeft φ η).interior X = wedgeLeft (φ.interior X) η := by
  ext1
  apply Subtype.ext
  funext p
  ext v
  rw [toCoverForm_interior, SmoothForm.interior_apply, toCoverForm_wedgeLeft,
    SmoothForm.wedge_apply_zero_right, toCoverForm_wedgeLeft, SmoothForm.wedge_apply_zero_right,
    ← SmoothForm.interior_apply, interior_liftUntwisted]

/-- Interior product of `φ ∧ η` when `φ` is an untwisted `0`-form (`X ⌋ (φ ∧ η) = φ ∧ (X ⌋ η)`). -/
theorem interior_wedgeLeft_zero_left (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ 0) (η : TwistedForm I M ℝ (l + 1)) :
    (cast (Nat.zero_add (l + 1)) (wedgeLeft φ η)).interior X =
      cast (Nat.zero_add l) (wedgeLeft φ (η.interior X)) := by
  have h1 : cast (Nat.zero_add (l + 1)) (wedgeLeft φ η) = wedgeRight η φ := by
    rw [wedgeLeft_comm, zero_mul, pow_zero, one_smul, cast_cast, cast_rfl]
  have h2 : cast (Nat.zero_add l) (wedgeLeft φ (η.interior X)) = wedgeRight (η.interior X) φ := by
    rw [wedgeLeft_comm, zero_mul, pow_zero, one_smul, cast_cast, cast_rfl]
  rw [h1, h2, interior_wedgeRight_zero_right]

/-- Interior product of `η ∧ ψ` when `η` is a twisted `0`-form (`X ⌋ (η ∧ ψ) = η ∧ (X ⌋ ψ)`). -/
theorem interior_wedgeRight_zero_left (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (η : TwistedForm I M ℝ 0) (ψ : SmoothForm I M ℝ (l + 1)) :
    (cast (Nat.zero_add (l + 1)) (wedgeRight η ψ)).interior X =
      cast (Nat.zero_add l) (wedgeRight η (ψ.interior X)) := by
  have h1 : cast (Nat.zero_add (l + 1)) (wedgeRight η ψ) = wedgeLeft ψ η := by
    rw [wedgeRight_comm, zero_mul, pow_zero, one_smul, cast_cast, cast_rfl]
  have h2 : cast (Nat.zero_add l) (wedgeRight η (ψ.interior X)) = wedgeLeft (ψ.interior X) η := by
    rw [wedgeRight_comm, zero_mul, pow_zero, one_smul, cast_cast, cast_rfl]
  rw [h1, h2, interior_wedgeLeft_zero_right]

end MixedWedgeReal

section Integration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A twisted `k`-form has compact support when its cover representation has compact topological
support (equivalently, its support projects into a compact subset of `M`, since `proj` is proper).
-/
def HasCompactSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (η : TwistedForm I M F k) : Prop :=
  IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) η.toCoverForm.val)

theorem hasCompactSupport_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (η : TwistedForm I M F k) :
    η.HasCompactSupport ↔ IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) η.toCoverForm.val) :=
  Iff.rfl

theorem hasCompactSupport_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} :
    (0 : TwistedForm I M F k).HasCompactSupport := by
  rw [hasCompactSupport_iff]
  change IsCompact (_root_.tsupport (0 : OrientationCover I M → E [⋀^Fin k]→L[ℝ] F))
  rw [tsupport_zero]
  exact isCompact_empty

theorem HasCompactSupport.add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {η₁ η₂ : TwistedForm I M F k} (h₁ : η₁.HasCompactSupport) (h₂ : η₂.HasCompactSupport) :
    (η₁ + η₂).HasCompactSupport := by
  have hadd : ((η₁ + η₂).toCoverForm.val : OrientationCover I M → E [⋀^Fin k]→L[ℝ] F) =
      (η₁.toCoverForm.val : OrientationCover I M → E [⋀^Fin k]→L[ℝ] F) + η₂.toCoverForm.val := rfl
  rw [hasCompactSupport_iff, hadd]
  exact (h₁.union h₂).of_isClosed_subset (isClosed_tsupport _) (tsupport_add _ _)

theorem HasCompactSupport.neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {η : TwistedForm I M F k} (h : η.HasCompactSupport) : (-η).HasCompactSupport := by
  rw [hasCompactSupport_iff]
  have heq : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (-η).toCoverForm.val =
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) η.toCoverForm.val := by
    simp only [tsupport, Function.support]
    congr 1; ext p
    change (-η).toCoverForm.val p ≠ 0 ↔ η.toCoverForm.val p ≠ 0
    simp [toCoverForm_neg]
  rwa [heq]

theorem HasCompactSupport.sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {η₁ η₂ : TwistedForm I M F k} (h₁ : η₁.HasCompactSupport) (h₂ : η₂.HasCompactSupport) :
    (η₁ - η₂).HasCompactSupport := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem HasCompactSupport.smul_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {η : TwistedForm I M F k} (h : η.HasCompactSupport) (c : ℝ) :
    (c • η).HasCompactSupport := by
  rw [hasCompactSupport_iff]
  refine h.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun p hp ↦ ?_)
  intro h0
  apply hp
  have h0' : (η.toCoverForm.val p : E [⋀^Fin k]→L[ℝ] F) = 0 := h0
  change c • (η.toCoverForm.val p : E [⋀^Fin k]→L[ℝ] F) = 0
  rw [h0', smul_zero]

/-- Multiplying any twisted form by a compactly supported smooth function on `M` yields a compactly
supported twisted form (because `OrientationCover.proj` is proper). -/
theorem hasCompactSupport_smul_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {f : C^∞⟮I, M; ℝ⟯} (hf : _root_.HasCompactSupport f)
    (η : TwistedForm I M F k) : (f • η).HasCompactSupport := by
  have hpre : IsCompact ((VectorBundleOrientationCover.proj : OrientationCover I M → M) ⁻¹'
      _root_.tsupport f) :=
    (OrientationCover.isProperMap_proj I M).isCompact_preimage hf
  refine hpre.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ ((isClosed_tsupport f).preimage
    (OrientationCover.isCoveringMap_proj I M).continuous)
  intro p hp
  by_contra hnp
  apply hp
  have hf0 : f p.proj = 0 := image_eq_zero_of_notMem_tsupport hnp
  change ((f • η).toCoverForm.val p : TangentSpace I p [⋀^Fin k]→L[ℝ] F) = 0
  simp only [toCoverForm_smul_contMDiffMap, SmoothForm.coe_smul_contMDiffMap, liftSmoothFun_apply,
    hf0, zero_smul]

omit [FiniteDimensional ℝ E] in
private theorem isCompact_tsupport_liftUntwisted {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (liftUntwisted φ).val) := by
  have hpre : IsCompact ((VectorBundleOrientationCover.proj : OrientationCover I M → M) ⁻¹'
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val) :=
    (OrientationCover.isProperMap_proj I M).isCompact_preimage hφ
  refine hpre.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage
    (OrientationCover.isCoveringMap_proj I M).continuous)
  intro p hp
  by_contra hnp
  apply hp
  have h0 : φ.val p.proj = 0 := image_eq_zero_of_notMem_tsupport hnp
  change ((liftUntwisted φ).val p : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) = 0
  ext v
  simp [liftUntwisted, h0]

/-- Wedge of a compactly supported untwisted form with any twisted form has compact support. -/
theorem hasCompactSupport_wedgeLeft_of_left {k l : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val))
    (η : TwistedForm I M ℝ l) : (wedgeLeft φ η).HasCompactSupport := by
  refine (isCompact_tsupport_liftUntwisted hφ).of_isClosed_subset (isClosed_tsupport _) ?_
  rw [toCoverForm_wedgeLeft, SmoothForm.wedge_def, SmoothForm.coe_wedgeWith]
  exact RoughForm.tsupport_wedgeWith_subset_left _ _ _

/-- Wedge of any untwisted form with a compactly supported twisted form has compact support. -/
theorem hasCompactSupport_wedgeLeft_of_right {k l : ℕ} (φ : SmoothForm I M ℝ k)
    {η : TwistedForm I M ℝ l} (hη : η.HasCompactSupport) : (wedgeLeft φ η).HasCompactSupport := by
  refine hη.of_isClosed_subset (isClosed_tsupport _) ?_
  rw [toCoverForm_wedgeLeft, SmoothForm.wedge_def, SmoothForm.coe_wedgeWith]
  exact RoughForm.tsupport_wedgeWith_subset_right _ _ _

/-- Wedge of a compactly supported twisted form with any untwisted form has compact support. -/
theorem hasCompactSupport_wedgeRight_of_left {k l : ℕ} {η : TwistedForm I M ℝ k}
    (hη : η.HasCompactSupport) (ψ : SmoothForm I M ℝ l) : (wedgeRight η ψ).HasCompactSupport := by
  refine hη.of_isClosed_subset (isClosed_tsupport _) ?_
  rw [toCoverForm_wedgeRight, SmoothForm.wedge_def, SmoothForm.coe_wedgeWith]
  exact RoughForm.tsupport_wedgeWith_subset_left _ _ _

/-- Wedge of any twisted form with a compactly supported untwisted form has compact support. -/
theorem hasCompactSupport_wedgeRight_of_right {k l : ℕ} (η : TwistedForm I M ℝ k)
    {ψ : SmoothForm I M ℝ l} (hψ : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) ψ.val)) :
    (wedgeRight η ψ).HasCompactSupport := by
  refine (isCompact_tsupport_liftUntwisted hψ).of_isClosed_subset (isClosed_tsupport _) ?_
  rw [toCoverForm_wedgeRight, SmoothForm.wedge_def, SmoothForm.coe_wedgeWith]
  exact RoughForm.tsupport_wedgeWith_subset_right _ _ _

/-- Every compactly supported twisted top-form has an integrable cover representation. -/
theorem HasCompactSupport.integrableTopForm {n : ℕ} (hn : Module.finrank ℝ E = n)
    {η : TwistedForm I M ℝ n} (hη : η.HasCompactSupport) :
    TauCeti.IntegrableTopForm η.toCoverForm.val :=
  (η.toCoverForm.isSmoothForm.of_le bot_le).integrableTopForm hη
    (Module.finBasisOfFinrankEq ℝ E hn)

/-- Orientation-free de Rham integral of a real twisted top-form on an `n`-dimensional smooth
manifold `M`, normalized by `(2 : ℝ)⁻¹` over the two sheets of `OrientationCover I M`. -/
def integral {n : ℕ} (hn : Module.finrank ℝ E = n) (η : TwistedForm I M ℝ n) : ℝ :=
  (2 : ℝ)⁻¹ *
    TauCeti.integralTopForm
      ((OrientationCover.canonicalOrientation (I := I) (M := M)).reindex (finCongr hn))
      η.toCoverForm.val

theorem integral_def {n : ℕ} (hn : Module.finrank ℝ E = n) (η : TwistedForm I M ℝ n) :
    integral hn η =
      (2 : ℝ)⁻¹ *
        TauCeti.integralTopForm
          ((OrientationCover.canonicalOrientation (I := I) (M := M)).reindex (finCongr hn))
          η.toCoverForm.val := by
  rfl

@[simp]
theorem integral_zero {n : ℕ} (hn : Module.finrank ℝ E = n) :
    integral hn (0 : TwistedForm I M ℝ n) = 0 := by
  simp [integral]

@[simp]
theorem integral_smul {n : ℕ} (hn : Module.finrank ℝ E = n) (c : ℝ)
    (η : TwistedForm I M ℝ n) :
    integral hn (c • η) = c * integral hn η := by
  rw [integral, integral, toCoverForm_smul_real, SetLike.val_smul, TauCeti.integralTopForm_smul]
  ring

@[simp]
theorem integral_neg {n : ℕ} (hn : Module.finrank ℝ E = n) (η : TwistedForm I M ℝ n) :
    integral hn (-η) = -integral hn η := by
  have h := integral_smul hn (-1 : ℝ) η
  simpa using h

theorem integral_add {n : ℕ} (hn : Module.finrank ℝ E = n)
    {η₁ η₂ : TwistedForm I M ℝ n} (h₁ : η₁.HasCompactSupport) (h₂ : η₂.HasCompactSupport) :
    integral hn (η₁ + η₂) = integral hn η₁ + integral hn η₂ := by
  rw [integral, toCoverForm_add, Submodule.coe_add,
    TauCeti.integralTopForm_add_of_integrable _ (h₁.integrableTopForm hn)
      (h₂.integrableTopForm hn), mul_add, ← integral, ← integral]

theorem integral_sub {n : ℕ} (hn : Module.finrank ℝ E = n)
    {η₁ η₂ : TwistedForm I M ℝ n} (h₁ : η₁.HasCompactSupport) (h₂ : η₂.HasCompactSupport) :
    integral hn (η₁ - η₂) = integral hn η₁ - integral hn η₂ := by
  rw [sub_eq_add_neg, integral_add hn h₁ h₂.neg, integral_neg, sub_eq_add_neg]

/-- **Orientation-free Stokes' theorem for twisted forms.** On a boundaryless Hausdorff
`σ`-compact smooth manifold `M`, the exterior derivative of any compactly supported twisted
`(n - 1)`-form integrates to zero. -/
theorem integral_extDeriv_eq_zero [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {η : TwistedForm I M ℝ m} (hη : η.HasCompactSupport) :
    integral hm (extDeriv m η) = 0 := by
  rw [integral, toCoverForm_extDeriv, mextDerivₗ_apply,
    TauCeti.integralTopForm_mextDeriv_eq_zero _
      (η.toCoverForm.isSmoothForm.of_le (by simp)) hη,
    mul_zero]

private theorem deck_pos_on_oriented_basis {n : ℕ} [NeZero n] (hn : Module.finrank ℝ E = n)
    (η : TwistedForm I M ℝ n) {p : OrientationCover I M}
    (hpos : ∀ c : Module.Basis (Fin n) ℝ (TangentSpace I p),
      c.orientation =
        ((OrientationCover.canonicalOrientation (I := I) (M := M)).reindex
          (finCongr hn)).orientationAt p →
      0 < η.toCoverForm.val p c)
    (c' : Module.Basis (Fin n) ℝ (TangentSpace I (VectorBundleOrientationCover.deck p)))
    (hc' : c'.orientation =
      ((OrientationCover.canonicalOrientation (I := I) (M := M)).reindex
        (finCongr hn)).orientationAt (VectorBundleOrientationCover.deck p)) :
    0 < η.toCoverForm.val (VectorBundleOrientationCover.deck p) c' := by
  let oCov := (OrientationCover.canonicalOrientation (I := I) (M := M)).reindex (finCongr hn)
  let c₀ : Module.Basis (Fin n) ℝ (TangentSpace I p) :=
    (Module.finBasisOfFinrankEq ℝ E hn).adjustToOrientation (oCov.orientationAt p)
  have hc₀ : c₀.orientation = oCov.orientationAt p :=
    (Module.finBasisOfFinrankEq ℝ E hn).orientation_adjustToOrientation _
  have hpos_p : 0 < η.toCoverForm.val p c₀ := hpos c₀ hc₀
  have hrev := OrientationCover.isOrientationReversingAt_deck (I := I) (M := M) p
  rw [Manifold.Orientation.isOrientationReversingAt_iff] at hrev
  obtain ⟨A, hA, hAo⟩ := hrev
  let c_img : Module.Basis (Fin n) ℝ (TangentSpace I (VectorBundleOrientationCover.deck p)) :=
    c₀.map A.toLinearEquiv
  have hA_apply (v : TangentSpace I p) :
      mfderiv I I VectorBundleOrientationCover.deck p v = A v := by
    rw [← A.coe_coe, hA]
  have hcm : (⇑c_img : Fin n → TangentSpace I (VectorBundleOrientationCover.deck p)) =
      fun i ↦ A (c₀ i) :=
    funext fun i ↦ c₀.map_apply A.toLinearEquiv i
  have hpull : η.toCoverForm.val (VectorBundleOrientationCover.deck p) c_img =
      -η.toCoverForm.val p c₀ := by
    have hmq := congrArg (fun ξ : SmoothForm I (OrientationCover I M) ℝ n ↦ ξ.val p c₀)
      η.mpullback_deck
    simp only [SmoothForm.mpullback_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
      neg_apply, hA_apply] at hmq
    rw [hcm]
    exact hmq
  have hc_img_orient : c_img.orientation = -c'.orientation := by
    rw [hc', Module.Basis.orientation_map, hc₀]
    simp only [oCov, Manifold.Orientation.orientationAt_reindex]
    rw [_root_.Orientation.map_reindex, hAo, _root_.Orientation.reindex_neg]
  have hsign : Orientation.signBasis c'.orientation c_img = -1 := by
    rw [Orientation.signBasis_eq_neg_of_orientation_eq_neg c'.orientation c' c_img hc_img_orient,
      Orientation.signBasis_orientation]
  have key := (η.toCoverForm.val (VectorBundleOrientationCover.deck p)).toAlternatingMap
    |>.signBasis_mul_apply_eq_abs_det_mul c' c_img
  rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at key
  change -1 * η.toCoverForm.val (VectorBundleOrientationCover.deck p) c_img =
    |c'.det c_img| * η.toCoverForm.val (VectorBundleOrientationCover.deck p) c' at key
  rw [hpull] at key
  have hprod : 0 < |c'.det c_img| * η.toCoverForm.val (VectorBundleOrientationCover.deck p) c' := by
    linarith
  exact pos_of_mul_pos_right hprod (abs_pos.mpr (c'.isUnit_det c_img).ne_zero).le

/-- **Fundamental lemma of the calculus of variations for twisted top-forms.** On a Hausdorff
smooth manifold of positive dimension `n`, if a twisted `n`-form `η` satisfies
`∫_M (f • η) = 0` for every compactly supported smooth function `f : C^∞(M, ℝ)`, then `η = 0`. -/
theorem eq_zero_of_forall_integral_smul_eq_zero [T2Space M] {n : ℕ} [NeZero n]
    (hn : Module.finrank ℝ E = n) (η : TwistedForm I M ℝ n)
    (hint : ∀ f : C^∞⟮I, M; ℝ⟯, _root_.HasCompactSupport f → integral hn (f • η) = 0) :
    η = 0 := by
  by_contra hne
  have hex : ∃ p₀ : OrientationCover I M, η.toCoverForm.val p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext1
    apply Subtype.ext
    funext p
    exact hall p
  obtain ⟨p₀, hp₀⟩ := hex
  let oCov := (OrientationCover.canonicalOrientation (I := I) (M := M)).reindex (finCongr hn)
  obtain ⟨lCov, hlCov⟩ := oCov.exists_lift
  let bE : Module.Basis (Fin n) ℝ E := Module.finBasisOfFinrankEq ℝ E hn
  let c₀ : Module.Basis (Fin n) ℝ (TangentSpace I p₀) :=
    bE.adjustToOrientation (oCov.orientationAt p₀)
  have hc₀ : c₀.orientation = oCov.orientationAt p₀ := bE.orientation_adjustToOrientation _
  have hval_ne : η.toCoverForm.val p₀ c₀ ≠ 0 := by
    intro h0
    apply hp₀
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    have heq := (η.toCoverForm.val p₀).toAlternatingMap.eq_smul_basis_det c₀
    change (η.toCoverForm.val p₀).toAlternatingMap = (η.toCoverForm.val p₀ c₀) • c₀.det at heq
    rw [h0, zero_smul] at heq
    exact heq
  wlog hval_pos : 0 < η.toCoverForm.val p₀ c₀ generalizing η with H
  · have hneg_pos : 0 < (-η).toCoverForm.val p₀ c₀ := by
      simp only [toCoverForm_neg, SmoothForm.neg_toRoughForm, Pi.neg_apply,
        neg_apply, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.mp hval_pos) hval_ne
    exact H (-η) (fun f hf ↦ by
      have hsmul : f • (-η) = -(f • η) := smul_neg f η
      rw [hsmul, integral_neg, hint f hf, neg_zero]) (by simpa using hne)
      (by simpa using hp₀) (by simpa using hval_ne) hneg_pos
  let hcov := (OrientationCover.isCoveringMap_proj I M).isLocalHomeomorph
  let L := hcov.localInverseAt p₀
  have hx₀_mem_source : p₀.proj ∈ L.source := hcov.apply_self_mem_localInverseAt_source
  have hL_left : L p₀.proj = p₀ := hcov.localInverseAt_apply_self
  let φCov : RoughForm I (OrientationCover I M) ℝ n := η.toCoverForm.val
  let gChart : E → ℝ := fun z ↦
    (Orientation.signBasis lCov.modelOrientation bE : ℝ) *
      φCov.signedInChartAt bE p₀ (fun q ↦ lCov.signAt p₀ q) z
  have hσ₀ : Continuous (fun q : {q : OrientationCover I M // q ∈ (extChartAt I p₀).source} ↦
      lCov.signAt p₀ q) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    simpa only [extChartAt_source] using lCov.continuousOn_signAt p₀
  have hcont_g : ContinuousWithinAt gChart (extChartAt I p₀).target (extChartAt I p₀ p₀) :=
    (continuousOn_const.mul (φCov.continuousOn_signedInChartAt bE p₀ _ hσ₀
      ((η.toCoverForm.isSmoothForm.of_le bot_le).continuousOn_inChartAt p₀))).continuousWithinAt
      (mem_extChartAt_target p₀)
  have hg_pos_p₀ : 0 < gChart (extChartAt I p₀ p₀) := by
    have hmem : p₀ ∈ (extChartAt I p₀).source := mem_extChartAt_source p₀
    have hsign_bE : (Orientation.signBasis (lCov.orientationAt p₀) bE : ℝ) *
        φCov p₀ bE = |c₀.det bE| * φCov p₀ c₀ := by
      have h := (φCov p₀).toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul c₀ bE
      have ho : oCov.orientationAt p₀ = lCov.orientationAt p₀ := by
        rw [← hlCov, Manifold.Orientation.orientationAt_mk]
      rw [hc₀, ho] at h
      exact h
    rw [lCov.signBasis_orientationAt bE p₀, Units.val_mul, Int.cast_mul] at hsign_bE
    have hval_chart : φCov.signedInChartAt bE p₀ (fun q ↦ lCov.signAt p₀ q)
        (extChartAt I p₀ p₀) = (lCov.signAt p₀ p₀ : ℝ) * φCov p₀ bE := by
      rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hmem,
        RoughForm.inChartAt_extChartAt_self φCov p₀]
      rfl
    have hmul : gChart (extChartAt I p₀ p₀) = |c₀.det bE| * φCov p₀ c₀ := by
      simp only [gChart, hval_chart, ← mul_assoc, hsign_bE]
    rw [hmul]
    exact mul_pos (abs_pos.mpr (c₀.isUnit_det bE).ne_zero) hval_pos
  have hpre_pos : {q : OrientationCover I M | q ∈ (extChartAt I p₀).source ∧
      0 < gChart (extChartAt I p₀ q)} ∈ 𝓝 p₀ := by
    have h1 : (extChartAt I p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    have h2 : (extChartAt I p₀) ⁻¹' (gChart ⁻¹' Ioi 0) ∈ 𝓝 p₀ := by
      have ht := continuousAt_extChartAt (I := I) p₀
      have hg_nhds : gChart ⁻¹' Ioi 0 ∈ 𝓝[(extChartAt I p₀).target] (extChartAt I p₀ p₀) :=
        hcont_g.eventually (lt_mem_nhds hg_pos_p₀)
      obtain ⟨V, hVo, hpV, hVg⟩ := mem_nhdsWithin.mp hg_nhds
      filter_upwards [h1, ht.preimage_mem_nhds (hVo.mem_nhds hpV)] with q hq1 hq2
      exact hVg ⟨hq2, (extChartAt I p₀).map_source hq1⟩
    exact Filter.inter_mem h1 h2
  have hbase_nhds : L.source ∩ L ⁻¹' {q | q ∈ (extChartAt I p₀).source ∧
      0 < gChart (extChartAt I p₀ q)} ∈ 𝓝 p₀.proj := by
    refine Filter.inter_mem (L.open_source.mem_nhds hx₀_mem_source) ?_
    exact (L.continuousOn.continuousAt (L.open_source.mem_nhds hx₀_mem_source)).preimage_mem_nhds
      (by rwa [hL_left])
  have hrange_nhds : ((extChartAt I p₀.proj).symm ⁻¹'
      (L.source ∩ L ⁻¹' {q | q ∈ (extChartAt I p₀).source ∧
        0 < gChart (extChartAt I p₀ q)})) ∩ range I ∈
      𝓝[range I] (extChartAt I p₀.proj p₀.proj) := by
    refine Filter.inter_mem ?_ self_mem_nhdsWithin
    have hcont_symm := (continuousOn_extChartAt_symm (I := I) p₀.proj).continuousWithinAt
      (mem_extChartAt_target p₀.proj)
    have hwithin : (extChartAt I p₀.proj).symm ⁻¹'
        (L.source ∩ L ⁻¹' {q | q ∈ (extChartAt I p₀).source ∧
          0 < gChart (extChartAt I p₀ q)}) ∈
        𝓝[(extChartAt I p₀.proj).target] (extChartAt I p₀.proj p₀.proj) :=
      hcont_symm.tendsto (by rwa [extChartAt_to_inv (I := I) p₀.proj])
    obtain ⟨W, hWo, hzW, hWsub⟩ := mem_nhdsWithin.mp hwithin
    obtain ⟨W', hW'o, hzW', hW'sub⟩ :=
      mem_nhdsWithin.mp (extChartAt_target_mem_nhdsWithin (I := I) p₀.proj)
    exact mem_nhdsWithin.mpr ⟨W ∩ W', hWo.inter hW'o, ⟨hzW, hzW'⟩, fun z ⟨⟨hz1, hz2⟩, hzr⟩ ↦
      hWsub ⟨hz1, hW'sub ⟨hz2, hzr⟩⟩⟩
  obtain ⟨χ, -, hχ_sub⟩ := (SmoothBumpFunction.nhdsWithin_range_basis (I := I)
    (c := p₀.proj)).mem_iff.mp hrange_nhds
  let f : C^∞⟮I, M; ℝ⟯ := ⟨χ, χ.contMDiff⟩
  have hf_comp : _root_.HasCompactSupport f := χ.hasCompactSupport
  have hpoint_pos : ∀ q : OrientationCover I M, q.proj ∈ Function.support χ →
      ∀ c : Module.Basis (Fin n) ℝ (TangentSpace I q),
        c.orientation = oCov.orientationAt q → 0 < η.toCoverForm.val q c := by
    intro q hq_supp
    have hq_tsupp : q.proj ∈ tsupport χ := subset_tsupport _ hq_supp
    have hq_img := χ.tsupport_subset_symm_image_closedBall hq_tsupp
    obtain ⟨z, hz_ball, hqz⟩ := hq_img
    have hz_in := hχ_sub hz_ball
    obtain ⟨hxL, hp_src, hp_gpos⟩ := hz_in.1
    set p := L ((extChartAt I p₀.proj).symm z)
    have hp_proj : p.proj = q.proj :=
      (hcov.apply_localInverseAt_of_mem hxL).trans hqz
    have hp_pos : ∀ cp : Module.Basis (Fin n) ℝ (TangentSpace I p),
        cp.orientation = oCov.orientationAt p → 0 < η.toCoverForm.val p cp := by
      intro cp hcp
      have hcp' : cp.orientation = lCov.orientationAt p := by
        rwa [← hlCov, Manifold.Orientation.orientationAt_mk] at hcp
      have hp_chart : p ∈ (chartAt H p₀).source := by rwa [extChartAt_source] at hp_src
      have hpp : p ∈ (chartAt H p).source := mem_chart_source H p
      let D := fderivWithin ℝ (extChartAt I p ∘ (extChartAt I p₀).symm) (range I)
        (extChartAt I p₀ p)
      have hD : 0 < (lCov.signAt p₀ p : ℝ) * (lCov.signAt p p : ℝ) * D.toLinearMap.det := by
        rw [lCov.signAt_of_mem hp_chart, lCov.signAt_of_mem hpp]
        exact lCov.compatible p₀ p p hp_chart hpp
      have hcoef := φCov.inChartAt_apply_basis_eq_det_mul bE
        ((extChartAt I p₀).map_source hp_src) (x := p)
        (by rw [(extChartAt I p₀).left_inv hp_src]; exact mem_extChartAt_source p)
      rw [(extChartAt I p₀).left_inv hp_src, RoughForm.inChartAt_extChartAt_self φCov p] at hcoef
      have key : (Orientation.signBasis (lCov.orientationAt p) bE : ℝ) *
          φCov p bE = |cp.det bE| * φCov p cp := by
        have h := (φCov p).toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul cp bE
        rw [hcp'] at h
        exact h
      rw [lCov.signBasis_orientationAt bE p, Units.val_mul, Int.cast_mul] at key
      have hsq : (lCov.signAt p p : ℝ) * lCov.signAt p p = 1 := by
        exact_mod_cast Int.isUnit_mul_self (lCov.signAt p p).isUnit
      have hg_eq : gChart (extChartAt I p₀ p) =
          ((lCov.signAt p₀ p : ℝ) * (lCov.signAt p p : ℝ) * D.toLinearMap.det * |cp.det bE|) *
            φCov p cp := by
        have hg0 : gChart (extChartAt I p₀ p) =
            (Orientation.signBasis lCov.modelOrientation bE : ℝ) *
              ((lCov.signAt p₀ p : ℝ) * (D.toLinearMap.det * φCov p bE)) := by
          simp only [gChart]
          rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hp_src, hcoef]
          rfl
        calc gChart (extChartAt I p₀ p)
            = (Orientation.signBasis lCov.modelOrientation bE : ℝ) *
                ((lCov.signAt p₀ p : ℝ) * (D.toLinearMap.det * φCov p bE)) := hg0
          _ = (lCov.signAt p₀ p : ℝ) * (lCov.signAt p p : ℝ) * D.toLinearMap.det *
                ((Orientation.signBasis lCov.modelOrientation bE : ℝ) *
                  (lCov.signAt p p : ℝ) * φCov p bE) := by
              calc _ = ((lCov.signAt p₀ p : ℝ) * D.toLinearMap.det) *
                      ((Orientation.signBasis lCov.modelOrientation bE : ℝ) * φCov p bE) * 1 := by
                    ring
                _ = ((lCov.signAt p₀ p : ℝ) * D.toLinearMap.det) *
                      ((Orientation.signBasis lCov.modelOrientation bE : ℝ) * φCov p bE) *
                      ((lCov.signAt p p : ℝ) * (lCov.signAt p p : ℝ)) := by rw [hsq]
                _ = _ := by ring
          _ = ((lCov.signAt p₀ p : ℝ) * (lCov.signAt p p : ℝ) *
                D.toLinearMap.det * |cp.det bE|) * φCov p cp := by
              rw [key]; ring
      have hfac_pos : 0 < (lCov.signAt p₀ p : ℝ) * (lCov.signAt p p : ℝ) *
          D.toLinearMap.det * |cp.det bE| :=
        mul_pos hD (abs_pos.mpr (cp.isUnit_det bE).ne_zero)
      rw [hg_eq] at hp_gpos
      exact pos_of_mul_pos_right hp_gpos hfac_pos.le
    rcases VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) hp_proj.symm with
      hq_eq | hq_deck
    · subst hq_eq
      exact hp_pos
    · subst hq_deck
      exact deck_pos_on_oriented_basis hn η hp_pos
  have hint_pos : 0 < TauCeti.integralTopForm oCov (f • η).toCoverForm.val := by
    refine TauCeti.integralTopForm_pos oCov
      ((f • η).toCoverForm.isSmoothForm.of_le bot_le)
      (hasCompactSupport_smul_of_hasCompactSupport hf_comp η) ?_ ?_
    · intro q c hc
      simp only [toCoverForm_smul_contMDiffMap, SmoothForm.coe_smul_contMDiffMap,
        smul_apply, liftSmoothFun_apply, smul_eq_mul]
      by_cases hq : q.proj ∈ Function.support χ
      · exact mul_nonneg χ.nonneg (hpoint_pos q hq c hc).le
      · change 0 ≤ χ q.proj * (η.toCoverForm.val q c)
        rw [Function.notMem_support.mp hq, zero_mul]
    · refine ⟨p₀, c₀, hc₀, ?_⟩
      have hf1 : f p₀.proj = 1 := χ.eq_one
      rw [toCoverForm_smul_contMDiffMap, SmoothForm.smul_contMDiffMap_apply,
        liftSmoothFun_apply, hf1, one_smul]
      exact hval_pos
  have hzero := hint f hf_comp
  rw [integral_def] at hzero
  linarith

end Integration

end TwistedForm

end Manifold
