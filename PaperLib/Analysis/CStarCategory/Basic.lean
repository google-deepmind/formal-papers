module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Algebra.Order.Star.Unitization
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Foundations of $C^*$-Categories

This module develops the foundational theory of (possibly non-unital) universe-polymorphic complex
$C^*$-categories, unitality, opposite and single-object $C^*$-categories, $C^*$-functors (with
automatic contractivity, isometric faithfulness, and uniqueness of the $C^*$-norm), isometries,
unitaries, projections, polar modification of invertible morphisms to unitaries, Cohen–Hewitt-style
factorization of morphisms, and convergence along endomorphism approximate units.

## Main declarations

* `BanachStarCategory`, `BanachStarCategory.op`, `CStarCategory`, `CStarCategory.ofSpectrumNonneg`
* `CStarCategory.HasIdentities`, `CStarCategory.IsUnital`, `CStarCategory.op`,
  `CStarCategory.ofCStarAlgebra`
* `CStarFunctor`, `CStarFunctor.IsUnitalFunctor`, `CStarFunctor.IsFaithful`, `CStarFunctor.IsFull`,
  `CStarFunctor.norm_map_le`, `CStarFunctor.norm_map_eq_of_faithful`,
  `CStarFunctor.isometry_map_of_faithful`, `CStarCategory.norm_unique`
* `CStarCategory.IsIsometry`, `CStarCategory.IsUnitary`, `CStarCategory.IsStarProjection`,
  `CStarCategory.IsIso`, `CStarCategory.UnitaryIso`, `CStarCategory.UnitaryEquivalence`,
  `CStarCategory.iso_polar_isUnitary`
* `CStarCategory.exists_comp_right_eq`, `CStarCategory.exists_comp_left_eq`,
  `CStarCategory.tendsto_comp_approxUnit_right`, `CStarCategory.tendsto_comp_approxUnit_left`

## References

* Arthur Pander Maat, *An Eilenberg-Watts Theorem and Morita localization for Hilbert modules
  over $C^*$-categories*, arXiv:2305.10859 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- A (possibly non-unital) complex Banach $*$-category consists of a type of objects `Obj`,
complex Banach spaces `Hom x y` of morphisms, contractive $\mathbb{C}$-bilinear associative
composition `comp`, and a conjugate-linear contravariant involution `starHom`. -/
structure BanachStarCategory.{u', v'} where
  /-- The type of objects. -/
  Obj : Type u'
  /-- The Banach space of morphisms from `x` to `y`. -/
  Hom : Obj → Obj → Type v'
  /-- Each morphism space is a normed additive commutative group. -/
  [instNormedAddCommGroup : ∀ x y, NormedAddCommGroup (Hom x y)]
  /-- Each morphism space is a complex normed vector space. -/
  [instNormedSpace : ∀ x y, NormedSpace ℂ (Hom x y)]
  /-- Each morphism space is complete. -/
  [instCompleteSpace : ∀ x y, CompleteSpace (Hom x y)]
  /-- Composition of composable morphisms. -/
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  /-- Composition is associative. -/
  comp_assoc : ∀ {w x y z : Obj} (f : Hom y z) (g : Hom x y) (h : Hom w x),
    comp (comp f g) h = comp f (comp g h)
  /-- Composition distributes over addition on the left. -/
  add_comp : ∀ {x y z : Obj} (f₁ f₂ : Hom y z) (g : Hom x y),
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g
  /-- Composition distributes over addition on the right. -/
  comp_add : ∀ {x y z : Obj} (f : Hom y z) (g₁ g₂ : Hom x y),
    comp f (g₁ + g₂) = comp f g₁ + comp f g₂
  /-- Composition is linear in the left argument. -/
  smul_comp : ∀ {x y z : Obj} (c : ℂ) (f : Hom y z) (g : Hom x y),
    comp (c • f) g = c • comp f g
  /-- Composition is linear in the right argument. -/
  comp_smul : ∀ {x y z : Obj} (c : ℂ) (f : Hom y z) (g : Hom x y),
    comp f (c • g) = c • comp f g
  /-- Composition is contractive (submultiplicative in norm). -/
  norm_comp_le : ∀ {x y z : Obj} (f : Hom y z) (g : Hom x y),
    ‖comp f g‖ ≤ ‖f‖ * ‖g‖
  /-- The contravariant involution on morphisms. -/
  starHom : ∀ {x y : Obj}, Hom x y → Hom y x
  /-- The involution squares to the identity. -/
  starHom_involutive : ∀ {x y : Obj} (f : Hom x y), starHom (starHom f) = f
  /-- The involution is additive. -/
  starHom_add : ∀ {x y : Obj} (f g : Hom x y), starHom (f + g) = starHom f + starHom g
  /-- The involution is conjugate-linear over `ℂ`. -/
  starHom_smul : ∀ {x y : Obj} (c : ℂ) (f : Hom x y), starHom (c • f) = star c • starHom f
  /-- The involution reverses composition. -/
  starHom_comp : ∀ {x y z : Obj} (f : Hom y z) (g : Hom x y),
    starHom (comp f g) = comp (starHom g) (starHom f)

attribute [instance]
  BanachStarCategory.instNormedAddCommGroup
  BanachStarCategory.instNormedSpace
  BanachStarCategory.instCompleteSpace

namespace BanachStarCategory

section Basic

variable (A : BanachStarCategory.{u, v})

@[simp, grind =]
lemma comp_zero {x y z : A.Obj} (f : A.Hom y z) : A.comp f (0 : A.Hom x y) = 0 := by
  simpa using A.comp_smul 0 f 0

@[simp, grind =]
lemma zero_comp {x y z : A.Obj} (g : A.Hom x y) : A.comp (0 : A.Hom y z) g = 0 := by
  simpa using A.smul_comp 0 0 g

@[simp, grind =]
lemma neg_comp {x y z : A.Obj} (f : A.Hom y z) (g : A.Hom x y) :
    A.comp (-f) g = -A.comp f g := by
  simpa using A.smul_comp (-1 : ℂ) f g

@[simp, grind =]
lemma comp_neg {x y z : A.Obj} (f : A.Hom y z) (g : A.Hom x y) :
    A.comp f (-g) = -A.comp f g := by
  simpa using A.comp_smul (-1 : ℂ) f g

@[simp, grind =]
lemma sub_comp {x y z : A.Obj} (f₁ f₂ : A.Hom y z) (g : A.Hom x y) :
    A.comp (f₁ - f₂) g = A.comp f₁ g - A.comp f₂ g := by
  rw [sub_eq_add_neg, A.add_comp, A.neg_comp, ← sub_eq_add_neg]

@[simp, grind =]
lemma comp_sub {x y z : A.Obj} (f : A.Hom y z) (g₁ g₂ : A.Hom x y) :
    A.comp f (g₁ - g₂) = A.comp f g₁ - A.comp f g₂ := by
  rw [sub_eq_add_neg, A.comp_add, A.comp_neg, ← sub_eq_add_neg]

@[simp, grind =]
lemma starHom_zero {x y : A.Obj} : A.starHom (0 : A.Hom x y) = 0 := by
  simpa using A.starHom_smul 0 (0 : A.Hom x y)

@[simp, grind =]
lemma starHom_neg {x y : A.Obj} (f : A.Hom x y) : A.starHom (-f) = -A.starHom f := by
  simpa using A.starHom_smul (-1 : ℂ) f

@[simp, grind =]
lemma starHom_sub {x y : A.Obj} (f g : A.Hom x y) :
    A.starHom (f - g) = A.starHom f - A.starHom g := by
  rw [sub_eq_add_neg, A.starHom_add, A.starHom_neg, ← sub_eq_add_neg]

attribute [simp, grind =] BanachStarCategory.starHom_involutive BanachStarCategory.starHom_add
  BanachStarCategory.starHom_smul BanachStarCategory.starHom_comp

@[simp, grind =]
lemma starHom_eq_zero {x y : A.Obj} {f : A.Hom x y} : A.starHom f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by simpa using congrArg A.starHom h, fun h ↦ by simp [h]⟩

lemma starHom_injective {x y : A.Obj} : Function.Injective (@A.starHom x y) :=
  Function.LeftInverse.injective A.starHom_involutive

/-- Bundled continuous bilinear composition map `(f, g) ↦ A.comp f g`. -/
noncomputable def compCLM {x y z : A.Obj} : A.Hom y z →L[ℂ] A.Hom x y →L[ℂ] A.Hom x z :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ A.comp f g
          map_add' := A.comp_add f
          map_smul' := fun c g ↦ A.comp_smul c f g }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ A.add_comp f₁ f₂ g
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ A.smul_comp c f g }
    1 (fun f g ↦ by simpa using A.norm_comp_le f g)

@[simp, grind =]
lemma compCLM_apply {x y z : A.Obj} (f : A.Hom y z) (g : A.Hom x y) :
    A.compCLM f g = A.comp f g := rfl

/-- Every endomorphism space `A.Hom x x` of a Banach $*$-category is a non-unital normed ring. -/
noncomputable instance instNonUnitalNormedRingEnd (x : A.Obj) :
    NonUnitalNormedRing (A.Hom x x) :=
  { A.instNormedAddCommGroup x x with
    mul := fun f g ↦ A.comp f g
    left_distrib := A.comp_add
    right_distrib := A.add_comp
    zero_mul := A.zero_comp
    mul_zero := A.comp_zero
    mul_assoc := fun f g h ↦ A.comp_assoc f g h
    norm_mul_le := A.norm_comp_le }

/-- Every endomorphism space `A.Hom x x` of a Banach $*$-category is a $*$-ring. -/
instance instStarRingEnd (x : A.Obj) : StarRing (A.Hom x x) where
  star := A.starHom
  star_involutive := A.starHom_involutive
  star_mul := A.starHom_comp
  star_add := A.starHom_add

/-- Scalar multiplication on `A.Hom x x` forms a scalar tower with composition. -/
instance instIsScalarTowerEnd (x : A.Obj) : IsScalarTower ℂ (A.Hom x x) (A.Hom x x) where
  smul_assoc c f g := A.smul_comp c f g

/-- Scalar multiplication on `A.Hom x x` commutes with composition on the left. -/
instance instSMulCommClassEnd (x : A.Obj) : SMulCommClass ℂ (A.Hom x x) (A.Hom x x) where
  smul_comm c f g := (A.comp_smul c f g).symm

/-- `A.Hom x x` is a complex $*$-module. -/
instance instStarModuleEnd (x : A.Obj) : StarModule ℂ (A.Hom x x) where
  star_smul := A.starHom_smul

lemma end_mul_def {x : A.Obj} (f g : A.Hom x x) : f * g = A.comp f g := rfl

lemma end_star_def {x : A.Obj} (f : A.Hom x x) : star f = A.starHom f := rfl

end Basic

end BanachStarCategory

/-- A (possibly non-unital) complex $C^*$-category is a complex Banach $*$-category satisfying the
$C^*$-identity `‖a^* ∘ a‖ = ‖a‖ ^ 2` and positivity of `a^* ∘ a` in the endomorphism algebra
`Hom x x` (expressed algebraically as `a^* ∘ a = b^* ∘ b` for some endomorphism `b : Hom x x`,
which is equivalent to nonnegativity of the spectrum in the minimal unitization). -/
structure CStarCategory.{u', v'} extends BanachStarCategory.{u', v'} where
  /-- The $C^*$-identity on every morphism space. -/
  norm_star_comp_self : ∀ {x y : Obj} (a : Hom x y), ‖comp (starHom a) a‖ = ‖a‖ ^ 2
  /-- Positivity of `a^* ∘ a` in the endomorphism algebra `Hom x x`. -/
  exists_star_comp_self : ∀ {x y : Obj} (a : Hom x y),
    ∃ b : Hom x x, comp (starHom a) a = comp (starHom b) b

namespace CStarCategory

section Basic

variable (A : CStarCategory.{u, v})

/-- The involution on a $C^*$-category is isometric. -/
@[simp, grind =]
theorem norm_starHom {x y : A.Obj} (a : A.Hom x y) : ‖A.starHom a‖ = ‖a‖ := by
  have hle : ∀ {u' v' : A.Obj} (f : A.Hom u' v'), ‖f‖ ≤ ‖A.starHom f‖ := by
    intro u' v' f
    by_cases hf : ‖f‖ = 0
    · simp [hf]
    · have hpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
      have hsq : ‖f‖ * ‖f‖ ≤ ‖A.starHom f‖ * ‖f‖ := by
        calc ‖f‖ * ‖f‖ = ‖f‖ ^ 2 := (sq ‖f‖).symm
          _ = ‖A.comp (A.starHom f) f‖ := (A.norm_star_comp_self f).symm
          _ ≤ ‖A.starHom f‖ * ‖f‖ := A.norm_comp_le (A.starHom f) f
      exact le_of_mul_le_mul_right hsq hpos
  exact le_antisymm (by simpa using hle (A.starHom a)) (hle a)

/-- Dual $C^*$-identity `‖a ∘ a^*‖ = ‖a‖ ^ 2`. -/
theorem norm_comp_star_self {x y : A.Obj} (a : A.Hom x y) :
    ‖A.comp a (A.starHom a)‖ = ‖a‖ ^ 2 := by
  calc ‖A.comp a (A.starHom a)‖
      = ‖A.comp (A.starHom (A.starHom a)) (A.starHom a)‖ := by rw [A.starHom_involutive]
    _ = ‖A.starHom a‖ ^ 2 := A.norm_star_comp_self (A.starHom a)
    _ = ‖a‖ ^ 2 := by rw [A.norm_starHom]

@[simp, grind =]
theorem star_comp_self_eq_zero_iff {x y : A.Obj} {a : A.Hom x y} :
    A.comp (A.starHom a) a = 0 ↔ a = 0 := by
  rw [← norm_eq_zero, A.norm_star_comp_self, sq_eq_zero_iff, norm_eq_zero]

@[simp, grind =]
theorem comp_star_self_eq_zero_iff {x y : A.Obj} {a : A.Hom x y} :
    A.comp a (A.starHom a) = 0 ↔ a = 0 := by
  rw [← norm_eq_zero, A.norm_comp_star_self, sq_eq_zero_iff, norm_eq_zero]

/-- Left cancellation against all composable morphisms. -/
theorem eq_zero_of_forall_comp_eq_zero {x y : A.Obj} {a : A.Hom x y}
    (h : ∀ {z : A.Obj} (b : A.Hom y z), A.comp b a = 0) : a = 0 :=
  A.star_comp_self_eq_zero_iff.mp (h (A.starHom a))

/-- Right cancellation against all composable morphisms. -/
theorem eq_zero_of_forall_comp_right_eq_zero {x y : A.Obj} {a : A.Hom x y}
    (h : ∀ {w : A.Obj} (b : A.Hom w x), A.comp a b = 0) : a = 0 :=
  A.comp_star_self_eq_zero_iff.mp (h (A.starHom a))

/-- Every endomorphism space `A.Hom x x` of a $C^*$-category is a $C^*$-ring. -/
instance instCStarRingEnd (x : A.Obj) : CStarRing (A.Hom x x) where
  norm_mul_self_le f := by
    change ‖f‖ * ‖f‖ ≤ ‖A.comp (A.starHom f) f‖
    rw [A.norm_star_comp_self, sq]

/-- Every endomorphism space `A.Hom x x` of a $C^*$-category is a non-unital $C^*$-algebra. -/
noncomputable instance instNonUnitalCStarAlgebraEnd (x : A.Obj) :
    NonUnitalCStarAlgebra (A.Hom x x) where

/-- Spectral partial order on the endomorphism $C^*$-algebra `A.Hom x x`. -/
noncomputable instance instPartialOrderEnd (x : A.Obj) : PartialOrder (A.Hom x x) :=
  CStarAlgebra.spectralOrder (A.Hom x x)

/-- Star-ordered ring structure on the endomorphism $C^*$-algebra `A.Hom x x`. -/
noncomputable instance instStarOrderedRingEnd (x : A.Obj) : StarOrderedRing (A.Hom x x) :=
  CStarAlgebra.spectralOrderedRing (A.Hom x x)

/-- For any morphism `a : A.Hom x y`, `a^* ∘ a` is nonnegative in `A.Hom x x`. -/
theorem star_comp_self_nonneg {x y : A.Obj} (a : A.Hom x y) :
    0 ≤ A.comp (A.starHom a) a := by
  obtain ⟨b, hb⟩ := A.exists_star_comp_self a
  rw [hb]
  exact star_mul_self_nonneg b

/-- For any morphism `a : A.Hom x y`, `a ∘ a^*` is nonnegative in `A.Hom y y`. -/
theorem comp_star_self_nonneg {x y : A.Obj} (a : A.Hom x y) :
    0 ≤ A.comp a (A.starHom a) := by
  simpa using A.star_comp_self_nonneg (A.starHom a)

open scoped ComplexOrder in
/-- The spectrum of `a^* ∘ a` in the minimal unitization `Unitization ℂ (A.Hom x x)` is contained
in the nonnegative reals. -/
theorem spectrum_unitization_star_comp_self_subset_nonneg {x y : A.Obj} (a : A.Hom x y) :
    spectrum ℂ ((A.comp (A.starHom a) a : A.Hom x x) : Unitization ℂ (A.Hom x x)) ⊆
      ((↑) : ℝ → ℂ) '' Set.Ici 0 := by
  intro z hz
  have hpos : 0 ≤ ((A.comp (A.starHom a) a : A.Hom x x) : Unitization ℂ (A.Hom x x)) :=
    (Unitization.inr_nonneg_iff ℂ).mpr (A.star_comp_self_nonneg a)
  have hre : z = (z.re : ℂ) := (IsSelfAdjoint.of_nonneg hpos).mem_spectrum_eq_re hz
  have hspec_re : z.re ∈ spectrum ℝ
      ((A.comp (A.starHom a) a : A.Hom x x) : Unitization ℂ (A.Hom x x)) := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    exact hre ▸ hz
  exact ⟨z.re, spectrum_nonneg_of_nonneg hpos hspec_re, hre.symm⟩

/-- Construct a `CStarCategory` from a `BanachStarCategory` satisfying the $C^*$-identity and the
spectral positivity condition in the minimal unitization of each endomorphism algebra. -/
noncomputable def ofSpectrumNonneg (B : BanachStarCategory.{u, v})
    (h_norm : ∀ {x y : B.Obj} (a : B.Hom x y), ‖B.comp (B.starHom a) a‖ = ‖a‖ ^ 2)
    (h_spec : ∀ {x y : B.Obj} (a : B.Hom x y),
      let _ : CStarRing (B.Hom x x) :=
        { norm_mul_self_le := fun f ↦ by
            change ‖f‖ * ‖f‖ ≤ ‖B.comp (B.starHom f) f‖
            rw [h_norm, sq] }
      let _ : NonUnitalCStarAlgebra (B.Hom x x) := {}
      spectrum ℂ ((B.comp (B.starHom a) a : B.Hom x x) : Unitization ℂ (B.Hom x x)) ⊆
        ((↑) : ℝ → ℂ) '' Set.Ici 0) :
    CStarCategory.{u, v} where
  toBanachStarCategory := B
  norm_star_comp_self := h_norm
  exists_star_comp_self {x y} a := by
    let _ : CStarRing (B.Hom x x) :=
      { norm_mul_self_le := fun f ↦ by
          change ‖f‖ * ‖f‖ ≤ ‖B.comp (B.starHom f) f‖
          rw [h_norm, sq] }
    let _ : NonUnitalCStarAlgebra (B.Hom x x) := {}
    let s : B.Hom x x := B.comp (B.starHom a) a
    have hsa : IsSelfAdjoint s := by
      change B.starHom (B.comp (B.starHom a) a) = B.comp (B.starHom a) a
      rw [B.starHom_comp, B.starHom_involutive]
    have hq : QuasispectrumRestricts s ContinuousMap.realToNNReal := by
      rw [quasispectrumRestricts_iff_spectrumRestricts_inr' ℂ, SpectrumRestricts.nnreal_iff]
      intro r hr
      have hmem : (r : ℂ) ∈ spectrum ℂ (s : Unitization ℂ (B.Hom x x)) :=
        spectrum.algebraMap_mem ℂ hr
      obtain ⟨t, ht, hrt⟩ := h_spec a hmem
      exact Complex.ofReal_injective hrt ▸ ht
    obtain ⟨b, hb_sa, -, hb_sq⟩ :=
      CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hsa hq
    refine ⟨b, ?_⟩
    have hb_star : B.starHom b = b := hb_sa
    rw [hb_star]
    exact hb_sq.symm

/-- Conjugation `a^* ∘ b ∘ a` of a nonnegative endomorphism `b : A.Hom y y` by `a : A.Hom x y`
is nonnegative in `A.Hom x x`. -/
theorem star_comp_mul_comp_nonneg {x y : A.Obj} (a : A.Hom x y) {b : A.Hom y y}
    (hb : 0 ≤ b) : 0 ≤ A.comp (A.starHom a) (A.comp b a) := by
  have hsq : A.comp (CFC.sqrt b) (CFC.sqrt b) = b := CFC.sqrt_mul_sqrt_self b hb
  have hst : A.starHom (CFC.sqrt b) = CFC.sqrt b :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)).star_eq
  have h_eq : A.comp (A.starHom a) (A.comp b a) =
      A.comp (A.starHom (A.comp (CFC.sqrt b) a)) (A.comp (CFC.sqrt b) a) := by
    calc A.comp (A.starHom a) (A.comp b a)
        = A.comp (A.starHom a) (A.comp (A.comp (CFC.sqrt b) (CFC.sqrt b)) a) := by rw [hsq]
      _ = A.comp (A.comp (A.starHom a) (A.starHom (CFC.sqrt b))) (A.comp (CFC.sqrt b) a) := by
          rw [hst, A.comp_assoc, A.comp_assoc]
      _ = A.comp (A.starHom (A.comp (CFC.sqrt b) a)) (A.comp (CFC.sqrt b) a) := by
          rw [A.starHom_comp]
  rw [h_eq]
  exact A.star_comp_self_nonneg _

open scoped ComplexOrder in
/-- Operator inequality `a^* ∘ b ∘ a ≤ ‖b‖ • (a^* ∘ a)` for any morphism `a : A.Hom x y` and
nonnegative endomorphism `b : A.Hom y y`. -/
theorem star_comp_mul_comp_le_norm_smul {x y : A.Obj} (a : A.Hom x y) {b : A.Hom y y}
    (hb : 0 ≤ b) :
    A.comp (A.starHom a) (A.comp b a) ≤ ‖b‖ • A.comp (A.starHom a) a := by
  let u : Unitization ℂ (A.Hom y y) := algebraMap ℝ (Unitization ℂ (A.Hom y y)) ‖b‖ - b
  have hu_nonneg : 0 ≤ u := by
    rw [sub_nonneg]
    simpa [Unitization.norm_inr] using
      (IsSelfAdjoint.of_nonneg ((Unitization.inr_nonneg_iff ℂ).mpr hb)).le_algebraMap_norm_self
  let d : Unitization ℂ (A.Hom y y) := CFC.sqrt u
  have hd_sa : star d = d := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg u)).star_eq
  have hd_sq : star d * d = u := by
    rw [hd_sa]
    exact CFC.sqrt_mul_sqrt_self u hu_nonneg
  let c : ℂ := d.fst
  let d₀ : A.Hom y y := d.snd
  have hu_fst : u.fst = (‖b‖ : ℂ) := by
    simp [u, Algebra.algebraMap_eq_smul_one]
  have hu_snd : u.snd = -b := by
    simp [u, Algebra.algebraMap_eq_smul_one]
  have hf_eq : star c * c = (‖b‖ : ℂ) := by
    have h1 := congrArg (fun x : Unitization ℂ (A.Hom y y) ↦ x.fst) hd_sq
    simpa [c, hu_fst] using h1
  have hs_eq : star c • d₀ + c • A.starHom d₀ + A.comp (A.starHom d₀) d₀ = -b := by
    have h2 := congrArg (fun x : Unitization ℂ (A.Hom y y) ↦ x.snd) hd_sq
    simp only [Unitization.snd_mul, Unitization.fst_star, Unitization.snd_star, hu_snd] at h2
    simpa [c, d₀, BanachStarCategory.end_mul_def, BanachStarCategory.end_star_def, add_assoc]
      using h2
  let w : A.Hom x y := c • a + A.comp d₀ a
  have hw_expand : A.comp (A.starHom w) w =
      ‖b‖ • A.comp (A.starHom a) a - A.comp (A.starHom a) (A.comp b a) := by
    have hstep : A.comp (A.starHom w) w =
        (star c * c) • A.comp (A.starHom a) a +
          A.comp (A.starHom a) (A.comp
            (star c • d₀ + c • A.starHom d₀ + A.comp (A.starHom d₀) d₀) a) := by
      simp only [w, A.starHom_add, A.starHom_smul, A.starHom_comp, A.add_comp, A.comp_add,
        A.smul_comp, A.comp_smul, A.comp_assoc, smul_smul]
      abel
    rw [hstep, hf_eq, hs_eq, Complex.coe_smul, A.neg_comp, A.comp_neg, ← sub_eq_add_neg]
  rw [← sub_nonneg, ← hw_expand]
  exact A.star_comp_self_nonneg w

end Basic

/-! ### Identities, unitality, opposite, and single-object $C^*$-categories -/

/-- Typeclass equipping a $C^*$-category `A` with identity morphisms at every object. -/
@[ext]
class HasIdentities (A : CStarCategory.{u, v}) where
  /-- The identity morphism on `x`. -/
  idObj : ∀ x : A.Obj, A.Hom x x
  /-- Left identity law. -/
  idObj_comp : ∀ {x y : A.Obj} (f : A.Hom x y), A.comp (idObj y) f = f
  /-- Right identity law. -/
  comp_idObj : ∀ {x y : A.Obj} (f : A.Hom x y), A.comp f (idObj x) = f

section Unitality

variable (A : CStarCategory.{u, v})

instance instSubsingletonHasIdentities : Subsingleton (HasIdentities A) :=
  ⟨fun h₁ h₂ ↦ HasIdentities.ext <| funext fun x ↦ by
    rw [← @HasIdentities.comp_idObj A h₂ x x (h₁.idObj x),
      @HasIdentities.idObj_comp A h₁ x x (h₂.idObj x)]⟩

/-- Identity morphism on `x` when `[A.HasIdentities]`. -/
def idObj [A.HasIdentities] (x : A.Obj) : A.Hom x x := HasIdentities.idObj x

lemma idObj_def [A.HasIdentities] (x : A.Obj) : A.idObj x = HasIdentities.idObj x := rfl

@[simp, grind =] lemma idObj_comp [A.HasIdentities] {x y : A.Obj} (f : A.Hom x y) :
    A.comp (A.idObj y) f = f := HasIdentities.idObj_comp f

@[simp, grind =] lemma comp_idObj [A.HasIdentities] {x y : A.Obj} (f : A.Hom x y) :
    A.comp f (A.idObj x) = f := HasIdentities.comp_idObj f

/-- Every identity morphism in a unital $C^*$-category is self-adjoint. -/
@[simp, grind =]
theorem starHom_idObj [A.HasIdentities] (x : A.Obj) : A.starHom (A.idObj x) = A.idObj x := by
  calc A.starHom (A.idObj x)
      = A.comp (A.starHom (A.idObj x)) (A.starHom (A.starHom (A.idObj x))) := by
        rw [A.starHom_involutive, A.comp_idObj]
    _ = A.idObj x := by rw [← A.starHom_comp, A.comp_idObj, A.starHom_involutive]

/-- Unital normed ring structure on `A.Hom x x` when `[A.HasIdentities]`. -/
noncomputable instance instNormedRingEnd [A.HasIdentities] (x : A.Obj) :
    NormedRing (A.Hom x x) :=
  { A.instNonUnitalNormedRingEnd x with
    one := A.idObj x, one_mul := A.idObj_comp, mul_one := A.comp_idObj
    natCast := fun n ↦ (n : ℂ) • A.idObj x, natCast_zero := by simp
    natCast_succ := fun n ↦ by simp [add_smul]; rfl
    intCast := fun n ↦ (n : ℂ) • A.idObj x, intCast_ofNat := fun n ↦ by simp; rfl
    intCast_negSucc := fun n ↦ by
      change (Int.negSucc n : ℂ) • A.idObj x = -(((n + 1 : ℕ) : ℂ) • A.idObj x)
      rw [Int.cast_negSucc, neg_smul] }

/-- Unital ring structure on `A.Hom x x` when `[A.HasIdentities]`. -/
noncomputable abbrev instRingEnd [A.HasIdentities] (x : A.Obj) : Ring (A.Hom x x) := inferInstance

lemma end_one_def [A.HasIdentities] (x : A.Obj) : (1 : A.Hom x x) = A.idObj x := rfl

/-- Unital normed complex algebra structure on `A.Hom x x` when `[A.HasIdentities]`. -/
noncomputable instance instNormedAlgebraEnd [A.HasIdentities] (x : A.Obj) :
    NormedAlgebra ℂ (A.Hom x x) :=
  { Algebra.ofModule (fun c f g ↦ A.smul_comp c f g) (fun c f g ↦ A.comp_smul c f g) with
    norm_smul_le := norm_smul_le }

/-- Complex algebra structure on `A.Hom x x` when `[A.HasIdentities]`. -/
noncomputable abbrev instAlgebraEnd [A.HasIdentities] (x : A.Obj) : Algebra ℂ (A.Hom x x) :=
  inferInstance

/-- Every endomorphism space `A.Hom x x` of a unital $C^*$-category is a unital $C^*$-algebra. -/
noncomputable instance instCStarAlgebraEnd [A.HasIdentities] (x : A.Obj) :
    CStarAlgebra (A.Hom x x) where

/-- Predicate asserting that a $C^*$-category admits identity morphisms at every object. -/
def IsUnital (A : CStarCategory.{u, v}) : Prop := Nonempty (HasIdentities A)

lemma isUnital_def : A.IsUnital = Nonempty (HasIdentities A) := rfl

@[simp, grind =] lemma isUnital_iff : A.IsUnital ↔ Nonempty (HasIdentities A) := Iff.rfl

/-- Characterization of `IsUnital` in terms of explicit identity morphisms. -/
theorem isUnital_iff_exists :
    A.IsUnital ↔ ∃ idf : ∀ x : A.Obj, A.Hom x x,
      (∀ {x y : A.Obj} (f : A.Hom x y), A.comp (idf y) f = f) ∧
      (∀ {x y : A.Obj} (f : A.Hom x y), A.comp f (idf x) = f) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.idObj, h.idObj_comp, h.comp_idObj⟩, fun ⟨idf, hl, hr⟩ ↦ ⟨⟨idf, hl, hr⟩⟩⟩

theorem isUnital_of_hasIdentities [A.HasIdentities] : A.IsUnital := ⟨inferInstance⟩

end Unitality

section OppositeAndSingleObject

/-- Opposite Banach $*$-category: same objects, reversed morphisms `Hom x y = A.Hom y x`,
reversed composition, and the same involution. -/
def _root_.BanachStarCategory.op (A : BanachStarCategory.{u, v}) : BanachStarCategory.{u, v} where
  Obj := A.Obj
  Hom x y := A.Hom y x
  instNormedAddCommGroup x y := A.instNormedAddCommGroup y x
  instNormedSpace x y := A.instNormedSpace y x
  instCompleteSpace x y := A.instCompleteSpace y x
  comp f g := A.comp g f
  comp_assoc f g h := (A.comp_assoc h g f).symm
  add_comp f₁ f₂ g := A.comp_add g f₁ f₂
  comp_add f g₁ g₂ := A.add_comp g₁ g₂ f
  smul_comp c f g := A.comp_smul c g f
  comp_smul c f g := A.smul_comp c g f
  norm_comp_le f g := (A.norm_comp_le g f).trans_eq (mul_comm _ _)
  starHom f := A.starHom f
  starHom_involutive := A.starHom_involutive
  starHom_add := A.starHom_add
  starHom_smul := A.starHom_smul
  starHom_comp f g := A.starHom_comp g f

@[simp, grind =] lemma _root_.BanachStarCategory.op_obj (A : BanachStarCategory.{u, v}) :
    A.op.Obj = A.Obj := rfl

@[simp, grind =] lemma _root_.BanachStarCategory.op_hom (A : BanachStarCategory.{u, v})
    (x y : A.Obj) : A.op.Hom x y = A.Hom y x := rfl

@[simp, grind =] lemma _root_.BanachStarCategory.op_comp (A : BanachStarCategory.{u, v})
    {x y z : A.Obj} (f : A.Hom z y) (g : A.Hom y x) : A.op.comp f g = A.comp g f := rfl

@[simp, grind =] lemma _root_.BanachStarCategory.op_starHom (A : BanachStarCategory.{u, v})
    {x y : A.Obj} (f : A.Hom y x) : A.op.starHom f = A.starHom f := rfl

/-- Opposite $C^*$-category `A.op`, built from `A.toBanachStarCategory.op`. -/
def op (A : CStarCategory.{u, v}) : CStarCategory.{u, v} where
  toBanachStarCategory := A.toBanachStarCategory.op
  norm_star_comp_self a := A.norm_comp_star_self a
  exists_star_comp_self {x y} a := by
    let a' : A.Hom y x := a
    obtain ⟨b, hb⟩ := A.exists_star_comp_self (A.starHom a')
    refine ⟨A.starHom b, ?_⟩
    change A.comp a' (A.starHom a') = A.comp (A.starHom b) (A.starHom (A.starHom b))
    rw [A.starHom_involutive a'] at hb
    rw [A.starHom_involutive b]
    exact hb

@[simp, grind =] lemma op_obj (A : CStarCategory.{u, v}) : A.op.Obj = A.Obj := rfl

@[simp, grind =] lemma op_hom (A : CStarCategory.{u, v}) (x y : A.Obj) :
    A.op.Hom x y = A.Hom y x := rfl

@[simp, grind =] lemma op_comp (A : CStarCategory.{u, v}) {x y z : A.Obj}
    (f : A.Hom z y) (g : A.Hom y x) : A.op.comp f g = A.comp g f := rfl

@[simp, grind =] lemma op_starHom (A : CStarCategory.{u, v}) {x y : A.Obj} (f : A.Hom y x) :
    A.op.starHom f = A.starHom f := rfl

instance instHasIdentitiesOp (A : CStarCategory.{u, v}) [A.HasIdentities] :
    A.op.HasIdentities := ⟨A.idObj, A.comp_idObj, A.idObj_comp⟩

/-- Single-object $C^*$-category attached to any non-unital $C^*$-algebra `R`, with object type
`PUnit.{u + 1}` and morphism space `R`. -/
noncomputable def ofCStarAlgebra (R : Type v) [NonUnitalCStarAlgebra R] :
    CStarCategory.{u, v} where
  Obj := PUnit.{u + 1}
  Hom _ _ := R
  comp f g := f * g
  comp_assoc := mul_assoc
  add_comp := add_mul
  comp_add := mul_add
  smul_comp := smul_mul_assoc
  comp_smul := mul_smul_comm
  norm_comp_le := norm_mul_le
  starHom := star
  starHom_involutive := star_star
  starHom_add := star_add
  starHom_smul := star_smul
  starHom_comp := star_mul
  norm_star_comp_self a := by rw [CStarRing.norm_star_mul_self, sq]
  exists_star_comp_self a := ⟨a, rfl⟩

@[simp, grind =] lemma ofCStarAlgebra_obj (R : Type v) [NonUnitalCStarAlgebra R] :
    (ofCStarAlgebra.{u, v} R).Obj = PUnit.{u + 1} := rfl

@[simp, grind =] lemma ofCStarAlgebra_hom (R : Type v) [NonUnitalCStarAlgebra R]
    (x y : PUnit.{u + 1}) : (ofCStarAlgebra.{u, v} R).Hom x y = R := rfl

@[simp, grind =] lemma ofCStarAlgebra_comp (R : Type v) [NonUnitalCStarAlgebra R]
    {x y z : (ofCStarAlgebra.{u, v} R).Obj} (f g : R) :
    (ofCStarAlgebra.{u, v} R).comp (x := x) (y := y) (z := z) f g = f * g := rfl

@[simp, grind =] lemma ofCStarAlgebra_starHom (R : Type v) [NonUnitalCStarAlgebra R]
    {x y : (ofCStarAlgebra.{u, v} R).Obj} (f : R) :
    (ofCStarAlgebra.{u, v} R).starHom (x := x) (y := y) f = star f := rfl

/-- Canonical `HasIdentities` instance on `ofCStarAlgebra R` when `R` is a unital $C^*$-algebra. -/
noncomputable instance instHasIdentitiesOfCStarAlgebra (R : Type v) [CStarAlgebra R] :
    (ofCStarAlgebra.{u, v} R).HasIdentities where
  idObj _ := (1 : R)
  idObj_comp f := @one_mul R _ f
  comp_idObj f := @mul_one R _ f

@[simp, grind =] lemma ofCStarAlgebra_idObj (R : Type v) [CStarAlgebra R]
    (x : (ofCStarAlgebra.{u, v} R).Obj) : ((ofCStarAlgebra.{u, v} R).idObj x : R) = 1 := rfl

end OppositeAndSingleObject

end CStarCategory

/-! ### $C^*$-functors, automatic boundedness, faithfulness, and uniqueness of the norm -/

/-- A (not necessarily unital) $C^*$-functor between $C^*$-categories `A` and `B` consists of an
object map `obj` and $\mathbb{C}$-linear morphism maps `map` preserving composition and the
involution `starHom`. Continuity and contractivity follow automatically. -/
@[ext]
structure CStarFunctor (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) where
  /-- Action of the functor on objects. -/
  obj : A.Obj → B.Obj
  /-- Action of the functor on morphisms. -/
  map : ∀ {x y : A.Obj}, A.Hom x y → B.Hom (obj x) (obj y)
  /-- Additivity on morphisms. -/
  map_add : ∀ {x y : A.Obj} (f g : A.Hom x y), map (f + g) = map f + map g
  /-- Complex linearity on morphisms. -/
  map_smul : ∀ {x y : A.Obj} (c : ℂ) (f : A.Hom x y), map (c • f) = c • map f
  /-- Preservation of composition. -/
  map_comp : ∀ {x y z : A.Obj} (f : A.Hom y z) (g : A.Hom x y),
    map (A.comp f g) = B.comp (map f) (map g)
  /-- Intertwining of the involutions. -/
  map_starHom : ∀ {x y : A.Obj} (f : A.Hom x y), map (A.starHom f) = B.starHom (map f)

namespace CStarFunctor

variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}} {C : CStarCategory.{u₃, v₃}}

attribute [simp, grind =] CStarFunctor.map_add CStarFunctor.map_smul
  CStarFunctor.map_comp CStarFunctor.map_starHom

@[simp, grind =] lemma map_zero (F : CStarFunctor A B) {x y : A.Obj} :
    F.map (0 : A.Hom x y) = 0 := by simpa using F.map_smul 0 (0 : A.Hom x y)

@[simp, grind =] lemma map_neg (F : CStarFunctor A B) {x y : A.Obj} (f : A.Hom x y) :
    F.map (-f) = -F.map f := by simpa using F.map_smul (-1 : ℂ) f

@[simp, grind =] lemma map_sub (F : CStarFunctor A B) {x y : A.Obj} (f g : A.Hom x y) :
    F.map (f - g) = F.map f - F.map g := by
  rw [sub_eq_add_neg, F.map_add, F.map_neg, ← sub_eq_add_neg]

/-- Identity $C^*$-functor on `A`. -/
def id (A : CStarCategory.{u₁, v₁}) : CStarFunctor A A :=
  ⟨fun x ↦ x, fun f ↦ f, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma id_obj (x : A.Obj) : (CStarFunctor.id A).obj x = x := rfl

@[simp, grind =] lemma id_map {x y : A.Obj} (f : A.Hom x y) : (CStarFunctor.id A).map f = f := rfl

/-- Composition of $C^*$-functors. -/
def comp (G : CStarFunctor B C) (F : CStarFunctor A B) : CStarFunctor A C :=
  ⟨fun x ↦ G.obj (F.obj x), fun f ↦ G.map (F.map f), fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp⟩

@[simp, grind =] lemma comp_obj (G : CStarFunctor B C) (F : CStarFunctor A B) (x : A.Obj) :
    (G.comp F).obj x = G.obj (F.obj x) := rfl

@[simp, grind =] lemma comp_map (G : CStarFunctor B C) (F : CStarFunctor A B) {x y : A.Obj}
    (f : A.Hom x y) : (G.comp F).map f = G.map (F.map f) := rfl

@[simp, grind =] lemma id_comp (F : CStarFunctor A B) : (CStarFunctor.id B).comp F = F := by
  ext <;> rfl

@[simp, grind =] lemma comp_id (F : CStarFunctor A B) : F.comp (CStarFunctor.id A) = F := by
  ext <;> rfl

/-- Opposite $C^*$-functor `F.op : A.op → B.op`. -/
noncomputable def op (F : CStarFunctor A B) : CStarFunctor A.op B.op :=
  ⟨F.obj, F.map, F.map_add, F.map_smul, fun f g ↦ F.map_comp g f, F.map_starHom⟩

@[simp, grind =] lemma op_obj (F : CStarFunctor A B) (x : A.Obj) : F.op.obj x = F.obj x := rfl

@[simp, grind =] lemma op_map (F : CStarFunctor A B) {x y : A.Obj} (f : A.Hom y x) :
    F.op.map f = F.map f := rfl

/-- Non-unital $*$-algebra homomorphism induced by `F` on `A.Hom x x`. -/
def endNonUnitalStarAlgHom (F : CStarFunctor A B) (x : A.Obj) :
    A.Hom x x →⋆ₙₐ[ℂ] B.Hom (F.obj x) (F.obj x) where
  toFun := F.map
  map_smul' := F.map_smul
  map_zero' := F.map_zero
  map_add' := F.map_add
  map_mul' := F.map_comp
  map_star' := F.map_starHom

@[simp, grind =] lemma endNonUnitalStarAlgHom_apply (F : CStarFunctor A B) (x : A.Obj)
    (f : A.Hom x x) : F.endNonUnitalStarAlgHom x f = F.map f := rfl

/-- Every $C^*$-functor is automatically norm-decreasing (contractive) on every morphism space. -/
theorem norm_map_le (F : CStarFunctor A B) {x y : A.Obj} (a : A.Hom x y) :
    ‖F.map a‖ ≤ ‖a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← B.norm_star_comp_self,
    ← A.norm_star_comp_self, ← F.map_starHom, ← F.map_comp]
  exact NonUnitalStarAlgHom.norm_apply_le (F.endNonUnitalStarAlgHom x) (A.comp (A.starHom a) a)

/-- Bundled continuous linear map induced by `F` on `A.Hom x y`. -/
noncomputable def mapCLM (F : CStarFunctor A B) (x y : A.Obj) :
    A.Hom x y →L[ℂ] B.Hom (F.obj x) (F.obj y) :=
  LinearMap.mkContinuous { toFun := F.map, map_add' := F.map_add, map_smul' := F.map_smul }
    1 (fun a ↦ by simpa using F.norm_map_le a)

@[simp, grind =] lemma mapCLM_apply (F : CStarFunctor A B) (x y : A.Obj) (a : A.Hom x y) :
    F.mapCLM x y a = F.map a := rfl

theorem continuous_map (F : CStarFunctor A B) (x y : A.Obj) : Continuous (@F.map x y) :=
  (F.mapCLM x y).continuous

/-- Predicate asserting that a $C^*$-functor between unital $C^*$-categories preserves identity
morphisms. -/
def IsUnitalFunctor [A.HasIdentities] [B.HasIdentities] (F : CStarFunctor A B) : Prop :=
  ∀ x : A.Obj, F.map (A.idObj x) = B.idObj (F.obj x)

lemma isUnitalFunctor_def [A.HasIdentities] [B.HasIdentities] (F : CStarFunctor A B) :
    F.IsUnitalFunctor = ∀ x : A.Obj, F.map (A.idObj x) = B.idObj (F.obj x) := rfl

@[simp, grind =] lemma isUnitalFunctor_iff [A.HasIdentities] [B.HasIdentities]
    (F : CStarFunctor A B) :
    F.IsUnitalFunctor ↔ ∀ x : A.Obj, F.map (A.idObj x) = B.idObj (F.obj x) := Iff.rfl

/-- Predicate asserting that a $C^*$-functor is injective on every morphism space. -/
def IsFaithful (F : CStarFunctor A B) : Prop := ∀ ⦃x y : A.Obj⦄, Function.Injective (@F.map x y)

lemma isFaithful_def (F : CStarFunctor A B) :
    F.IsFaithful = ∀ ⦃x y : A.Obj⦄, Function.Injective (@F.map x y) := rfl

@[simp, grind =] lemma isFaithful_iff (F : CStarFunctor A B) :
    F.IsFaithful ↔ ∀ ⦃x y : A.Obj⦄, Function.Injective (@F.map x y) := Iff.rfl

/-- Predicate asserting that a $C^*$-functor is surjective on every morphism space. -/
def IsFull (F : CStarFunctor A B) : Prop := ∀ ⦃x y : A.Obj⦄, Function.Surjective (@F.map x y)

lemma isFull_def (F : CStarFunctor A B) :
    F.IsFull = ∀ ⦃x y : A.Obj⦄, Function.Surjective (@F.map x y) := rfl

@[simp, grind =] lemma isFull_iff (F : CStarFunctor A B) :
    F.IsFull ↔ ∀ ⦃x y : A.Obj⦄, Function.Surjective (@F.map x y) := Iff.rfl

/-- Every faithful $C^*$-functor preserves norms on every morphism space. -/
theorem norm_map_eq_of_faithful {F : CStarFunctor A B} (hF : F.IsFaithful)
    {x y : A.Obj} (a : A.Hom x y) : ‖F.map a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← B.norm_star_comp_self,
    ← A.norm_star_comp_self, ← F.map_starHom, ← F.map_comp]
  exact NonUnitalStarAlgHom.norm_map (F.endNonUnitalStarAlgHom x) (@hF x x)
    (A.comp (A.starHom a) a)

/-- Every faithful $C^*$-functor is an isometry on every morphism space. -/
theorem isometry_map_of_faithful {F : CStarFunctor A B} (hF : F.IsFaithful) (x y : A.Obj) :
    Isometry (@F.map x y) :=
  AddMonoidHomClass.isometry_of_norm (F.mapCLM x y) (fun a ↦ F.norm_map_eq_of_faithful hF a)

end CStarFunctor

namespace CStarCategory

/-- Uniqueness of the norm on a $C^*$-category: any two $C^*$-category structures sharing the same
objects, underlying $\mathbb{C}$-linear morphism spaces, composition, and involution have identical
norms on all morphisms. -/
theorem norm_unique (A₁ A₂ : CStarCategory.{u, v}) (hObj : A₁.Obj = A₂.Obj)
    (e : ∀ x y : A₁.Obj, A₁.Hom x y ≃ₗ[ℂ] A₂.Hom (cast hObj x) (cast hObj y))
    (hcomp : ∀ {x y z : A₁.Obj} (f : A₁.Hom y z) (g : A₁.Hom x y),
      e x z (A₁.comp f g) = A₂.comp (e y z f) (e x y g))
    (hstar : ∀ {x y : A₁.Obj} (f : A₁.Hom x y), e y x (A₁.starHom f) = A₂.starHom (e x y f))
    {x y : A₁.Obj} (a : A₁.Hom x y) : ‖e x y a‖ = ‖a‖ := by
  let F : CStarFunctor A₁ A₂ :=
    ⟨cast hObj, fun {u' v'} f ↦ e u' v' f, fun f g ↦ (e _ _).map_add f g,
      fun c f ↦ (e _ _).map_smul c f, fun f g ↦ hcomp f g, fun f ↦ hstar f⟩
  exact F.norm_map_eq_of_faithful (fun _ _ ↦ (e _ _).injective) a

/-! ### Isometries, unitaries, projections, and polar modification -/

section Morphisms

variable (A : CStarCategory.{u, v})

/-- A morphism `u : A.Hom x y` in a unital $C^*$-category is an *isometry* if
`u^* ∘ u = idObj x`. -/
def IsIsometry [A.HasIdentities] {x y : A.Obj} (u : A.Hom x y) : Prop :=
  A.comp (A.starHom u) u = A.idObj x

lemma isIsometry_def [A.HasIdentities] {x y : A.Obj} (u : A.Hom x y) :
    A.IsIsometry u = (A.comp (A.starHom u) u = A.idObj x) := rfl

@[simp, grind =] lemma isIsometry_iff [A.HasIdentities] {x y : A.Obj} (u : A.Hom x y) :
    A.IsIsometry u ↔ A.comp (A.starHom u) u = A.idObj x := Iff.rfl

/-- A morphism `u : A.Hom x y` in a unital $C^*$-category is *unitary* if `u^* ∘ u = idObj x` and
`u ∘ u^* = idObj y`. -/
def IsUnitary [A.HasIdentities] {x y : A.Obj} (u : A.Hom x y) : Prop :=
  A.comp (A.starHom u) u = A.idObj x ∧ A.comp u (A.starHom u) = A.idObj y

lemma isUnitary_def [A.HasIdentities] {x y : A.Obj} (u : A.Hom x y) :
    A.IsUnitary u = (A.comp (A.starHom u) u = A.idObj x ∧ A.comp u (A.starHom u) = A.idObj y) :=
  rfl

@[simp, grind =] lemma isUnitary_iff [A.HasIdentities] {x y : A.Obj} (u : A.Hom x y) :
    A.IsUnitary u ↔ A.comp (A.starHom u) u = A.idObj x ∧ A.comp u (A.starHom u) = A.idObj y :=
  Iff.rfl

/-- An endomorphism `p : A.Hom x x` is a *$*$-projection* if `p ∘ p = p` and `p^* = p`. -/
def IsStarProjection {x : A.Obj} (p : A.Hom x x) : Prop := A.comp p p = p ∧ A.starHom p = p

lemma isStarProjection_def {x : A.Obj} (p : A.Hom x x) :
    A.IsStarProjection p = (A.comp p p = p ∧ A.starHom p = p) := rfl

@[simp, grind =] lemma isStarProjection_iff {x : A.Obj} (p : A.Hom x x) :
    A.IsStarProjection p ↔ A.comp p p = p ∧ A.starHom p = p := Iff.rfl

theorem isStarProjection_iff_end {x : A.Obj} (p : A.Hom x x) :
    A.IsStarProjection p ↔ _root_.IsStarProjection p := isStarProjection_iff'.symm

/-- A morphism `a : A.Hom x y` in a unital $C^*$-category is an *isomorphism* (invertible) if it
admits a two-sided inverse `b : A.Hom y x`. -/
def IsIso [A.HasIdentities] {x y : A.Obj} (a : A.Hom x y) : Prop :=
  ∃ b : A.Hom y x, A.comp b a = A.idObj x ∧ A.comp a b = A.idObj y

lemma isIso_def [A.HasIdentities] {x y : A.Obj} (a : A.Hom x y) :
    A.IsIso a = ∃ b : A.Hom y x, A.comp b a = A.idObj x ∧ A.comp a b = A.idObj y := rfl

@[simp, grind =] lemma isIso_iff [A.HasIdentities] {x y : A.Obj} (a : A.Hom x y) :
    A.IsIso a ↔ ∃ b : A.Hom y x, A.comp b a = A.idObj x ∧ A.comp a b = A.idObj y := Iff.rfl

theorem IsUnitary.isIso [A.HasIdentities] {x y : A.Obj} {u : A.Hom x y} (hu : A.IsUnitary u) :
    A.IsIso u := ⟨A.starHom u, hu.1, hu.2⟩

/-- Bundled unitary isomorphism between two objects `x` and `y` in a unital $C^*$-category. -/
@[ext]
structure UnitaryIso [A.HasIdentities] (x y : A.Obj) where
  /-- Forward morphism from `x` to `y`. -/
  hom : A.Hom x y
  /-- Left inverse property `hom^* ∘ hom = idObj x`. -/
  starHom_comp_hom : A.comp (A.starHom hom) hom = A.idObj x
  /-- Right inverse property `hom ∘ hom^* = idObj y`. -/
  hom_comp_starHom : A.comp hom (A.starHom hom) = A.idObj y

/-- Inverse morphism `hom^* : A.Hom y x` of a `UnitaryIso`. -/
def UnitaryIso.inv {A : CStarCategory.{u, v}} [A.HasIdentities] {x y : A.Obj}
    (e : A.UnitaryIso x y) : A.Hom y x := A.starHom e.hom

@[simp, grind =] lemma UnitaryIso.inv_def {A : CStarCategory.{u, v}} [A.HasIdentities] {x y : A.Obj}
    (e : A.UnitaryIso x y) : e.inv = A.starHom e.hom := rfl

theorem UnitaryIso.isUnitary {A : CStarCategory.{u, v}} [A.HasIdentities] {x y : A.Obj}
    (e : A.UnitaryIso x y) : A.IsUnitary e.hom := ⟨e.starHom_comp_hom, e.hom_comp_starHom⟩

/-- Identity unitary isomorphism on `x`. -/
def UnitaryIso.refl [A.HasIdentities] (x : A.Obj) : A.UnitaryIso x x :=
  ⟨A.idObj x, by simp, by simp⟩

/-- Symmetry of unitary isomorphisms via `starHom`. -/
def UnitaryIso.symm {A : CStarCategory.{u, v}} [A.HasIdentities] {x y : A.Obj}
    (e : A.UnitaryIso x y) : A.UnitaryIso y x :=
  ⟨A.starHom e.hom, by simpa using e.hom_comp_starHom, by simpa using e.starHom_comp_hom⟩

/-- Composition of unitary isomorphisms. -/
def UnitaryIso.trans {A : CStarCategory.{u, v}} [A.HasIdentities] {x y z : A.Obj}
    (e₁ : A.UnitaryIso x y) (e₂ : A.UnitaryIso y z) : A.UnitaryIso x z :=
  ⟨A.comp e₂.hom e₁.hom,
    by rw [A.starHom_comp, A.comp_assoc, ← A.comp_assoc (A.starHom e₂.hom), e₂.starHom_comp_hom,
      A.idObj_comp, e₁.starHom_comp_hom],
    by rw [A.starHom_comp, A.comp_assoc, ← A.comp_assoc e₁.hom, e₁.hom_comp_starHom,
      A.idObj_comp, e₂.hom_comp_starHom]⟩

/-- Data of a unitary equivalence between two unital $C^*$-categories `A` and `B`. -/
structure UnitaryEquivalence (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂})
    [A.HasIdentities] [B.HasIdentities] where
  /-- Forward $C^*$-functor `A → B`. -/
  functor : CStarFunctor A B
  /-- Backward $C^*$-functor `B → A`. -/
  inverse : CStarFunctor B A
  /-- Unitality of `functor`. -/
  isUnital_functor : functor.IsUnitalFunctor
  /-- Unitality of `inverse`. -/
  isUnital_inverse : inverse.IsUnitalFunctor
  /-- Unit family of unitary isomorphisms `x → inverse.obj (functor.obj x)`. -/
  unitIso : ∀ x : A.Obj, A.UnitaryIso x (inverse.obj (functor.obj x))
  /-- Naturality of `unitIso`. -/
  unitIso_naturality : ∀ {x y : A.Obj} (f : A.Hom x y),
    A.comp (unitIso y).hom f = A.comp (inverse.map (functor.map f)) (unitIso x).hom
  /-- Counit family of unitary isomorphisms `functor.obj (inverse.obj y) → y`. -/
  counitIso : ∀ y : B.Obj, B.UnitaryIso (functor.obj (inverse.obj y)) y
  /-- Naturality of `counitIso`. -/
  counitIso_naturality : ∀ {x y : B.Obj} (g : B.Hom x y),
    B.comp (counitIso y).hom (functor.map (inverse.map g)) = B.comp g (counitIso x).hom

/-- If `a : A.Hom x y` is an isomorphism in a unital $C^*$-category, then `a^* ∘ a` is a unit in
the unital $C^*$-algebra `A.Hom x x`. -/
theorem isUnit_star_comp_self_of_isIso [A.HasIdentities] {x y : A.Obj} {a : A.Hom x y}
    (ha : A.IsIso a) : IsUnit (A.comp (A.starHom a) a : A.Hom x x) := by
  obtain ⟨b, hba, hab⟩ := ha
  refine ⟨⟨A.comp (A.starHom a) a, A.comp b (A.starHom b), ?_, ?_⟩, rfl⟩
  · change A.comp (A.comp (A.starHom a) a) (A.comp b (A.starHom b)) = A.idObj x
    rw [A.comp_assoc, ← A.comp_assoc a b, hab, A.idObj_comp, ← A.starHom_comp, hba,
      A.starHom_idObj]
  · change A.comp (A.comp b (A.starHom b)) (A.comp (A.starHom a) a) = A.idObj x
    rw [A.comp_assoc, ← A.comp_assoc (A.starHom b) (A.starHom a), ← A.starHom_comp, hab,
      A.starHom_idObj, A.idObj_comp, hba]

/-- Polar modification of an invertible morphism to a unitary: for any isomorphism `a : A.Hom x y`
in a unital $C^*$-category, `a ∘ (a^* ∘ a)^{-1/2}` is a unitary isomorphism from `x` to `y`. -/
theorem iso_polar_isUnitary [A.HasIdentities] {x y : A.Obj} {a : A.Hom x y} (ha : A.IsIso a) :
    A.IsUnitary (A.comp a (CFC.rpow (A.comp (A.starHom a) a) (-(1 / 2 : ℝ)))) := by
  obtain ⟨b, hba, hab⟩ := ha
  let s : A.Hom x x := A.comp (A.starHom a) a
  have hs_pos : IsStrictlyPositive s :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨A.star_comp_self_nonneg a,
      A.isUnit_star_comp_self_of_isIso ⟨b, hba, hab⟩⟩
  let r : A.Hom x x := CFC.rpow s (-(1 / 2 : ℝ))
  let q : A.Hom x x := CFC.rpow s (1 / 2 : ℝ)
  have hr_sa : A.starHom r = r := (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := s))).star_eq
  have h_conj : A.comp (A.comp r s) r = A.idObj x := CFC.conjugate_rpow_neg_one_half s hs_pos
  have hrq : A.comp r q = A.idObj x := by
    simpa [r, q, BanachStarCategory.end_mul_def, end_one_def] using
      CFC.rpow_neg_mul_rpow (a := s) (1 / 2 : ℝ) hs_pos
  let u : A.Hom x y := A.comp a r
  have hu_left : A.comp (A.starHom u) u = A.idObj x := by
    rw [A.starHom_comp, hr_sa, A.comp_assoc, ← A.comp_assoc (A.starHom a) a r, ← A.comp_assoc]
    exact h_conj
  have huv : A.comp u (A.comp q b) = A.idObj y := by
    rw [A.comp_assoc, ← A.comp_assoc r q b, hrq, A.idObj_comp, hab]
  have h_star : A.starHom u = A.comp q b := by
    rw [← A.comp_idObj (A.starHom u), ← huv, ← A.comp_assoc, hu_left, A.idObj_comp]
  exact ⟨hu_left, h_star ▸ huv⟩

/-- Bundled `UnitaryIso` obtained from an invertible morphism via polar modification. -/
noncomputable def UnitaryIso.ofIsIso [A.HasIdentities] {x y : A.Obj} (a : A.Hom x y)
    (ha : A.IsIso a) : A.UnitaryIso x y :=
  ⟨_, (A.iso_polar_isUnitary ha).1, (A.iso_polar_isUnitary ha).2⟩

end Morphisms

/-! ### Cohen–Hewitt-style factorization and action of endomorphism approximate units -/

section Factorization

open Filter Topology
open scoped NNReal

variable (A : CStarCategory.{u, v})

private lemma approx_inv_sub_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t * (1 - t / (t + 1 / ((n : ℝ) + 1))) ^ 2 ≤ 1 / (4 * ((n : ℝ) + 1)) := by
  set d : ℝ := 1 / ((n : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have htd : 0 < t + d := by positivity
  have h1 : 1 - t / (t + d) = d / (t + d) := by field_simp; ring
  rw [h1, div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos htd)]
  have h_td : t * d ≤ (t + d) ^ 2 / 4 := by linarith [sq_nonneg (t - d)]
  have hd_eq : (t + d) ^ 2 / 4 * d = 1 / (4 * ((n : ℝ) + 1)) * (t + d) ^ 2 := by
    simp only [d]; field_simp
  calc t * d ^ 2 = (t * d) * d := by ring
    _ ≤ ((t + d) ^ 2 / 4) * d := mul_le_mul_of_nonneg_right h_td hd
    _ = 1 / (4 * ((n : ℝ) + 1)) * (t + d) ^ 2 := hd_eq

private lemma rpow_quarter_diff_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ t ^ (1 / 4 : ℝ) - t ^ (5 / 4 : ℝ) / (t + 1 / ((n : ℝ) + 1)) ∧
      t ^ (1 / 4 : ℝ) - t ^ (5 / 4 : ℝ) / (t + 1 / ((n : ℝ) + 1)) ≤
        ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
  set m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by positivity
  set d : ℝ := 1 / m
  have hd : 0 < d := by positivity
  have htd : 0 < t + d := by linarith
  have ht54 : t ^ (5 / 4 : ℝ) = t ^ (1 / 4 : ℝ) * t := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add' ht (by norm_num), Real.rpow_one]
  refine ⟨by rw [ht54, sub_nonneg, div_le_iff₀ htd]; gcongr; linarith, ?_⟩
  have h_eq : t ^ (1 / 4 : ℝ) - t ^ (5 / 4 : ℝ) / (t + d) = t ^ (1 / 4 : ℝ) * d / (t + d) := by
    rw [ht54]; field_simp; ring
  have hd_rpow : d ^ (1 / 4 : ℝ) = m ^ (-(1 / 4 : ℝ)) := by
    simp only [d, one_div]; rw [Real.inv_rpow hm.le, Real.rpow_neg hm.le]
  rw [h_eq, ← hd_rpow]
  by_cases hle : t ≤ d
  · calc t ^ (1 / 4 : ℝ) * d / (t + d) = t ^ (1 / 4 : ℝ) * (d / (t + d)) := by ring
      _ ≤ d ^ (1 / 4 : ℝ) * 1 := mul_le_mul (Real.rpow_le_rpow ht hle (by norm_num))
          ((div_le_one htd).mpr (by linarith)) (by positivity) (by positivity)
      _ = d ^ (1 / 4 : ℝ) := mul_one _
  · push Not at hle
    have hpos_t : 0 < t := lt_trans hd hle
    have h_num : t ^ (1 / 4 : ℝ) * d = d ^ (1 / 4 : ℝ) * (t * (d / t) ^ (3 / 4 : ℝ)) := by
      rw [Real.div_rpow hd.le hpos_t.le]
      calc t ^ (1 / 4 : ℝ) * d
          = t ^ (1 / 4 : ℝ) * (d ^ (1 / 4 : ℝ) * d ^ (3 / 4 : ℝ)) := by
              rw [← Real.rpow_add hd]; norm_num
        _ = d ^ (1 / 4 : ℝ) * ((t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) *
              (d ^ (3 / 4 : ℝ) / t ^ (3 / 4 : ℝ))) := by field_simp
        _ = d ^ (1 / 4 : ℝ) * (t * (d ^ (3 / 4 : ℝ) / t ^ (3 / 4 : ℝ))) := by
              rw [← Real.rpow_add hpos_t]; norm_num
    have h1 : (d / t) ^ (3 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hpos_t).mpr hle.le) (by norm_num)
    have h2 : t / (t + d) ≤ 1 := (div_le_one htd).mpr (by linarith)
    calc t ^ (1 / 4 : ℝ) * d / (t + d)
        = d ^ (1 / 4 : ℝ) * ((d / t) ^ (3 / 4 : ℝ) * (t / (t + d))) := by rw [h_num]; ring
      _ ≤ d ^ (1 / 4 : ℝ) * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) zero_le_one) (by positivity)
      _ = d ^ (1 / 4 : ℝ) := by ring

private lemma cfcₙ_conj_self {x : A.Obj} {s : A.Hom x x} (hs : IsSelfAdjoint s) (f : ℝ → ℝ)
    (hf : Continuous f) (hf0 : f 0 = 0) :
    cfcₙ f s * s * cfcₙ f s = cfcₙ (fun t : ℝ ↦ t * (f t) ^ 2) s := by
  have hc : ContinuousOn f (quasispectrum ℝ s) := hf.continuousOn
  have h1 : cfcₙ (fun t : ℝ ↦ f t * t * f t) s = cfcₙ f s * s * cfcₙ f s := by
    rw [cfcₙ_mul (fun t ↦ f t * t) f s (hc.mul continuousOn_id) (by simp [hf0]) hc hf0,
      cfcₙ_mul f (fun t : ℝ ↦ t) s hc hf0 continuousOn_id rfl, cfcₙ_id' ℝ s hs]
  rw [← h1]
  exact cfcₙ_congr fun t _ ↦ by ring

private lemma exists_comp_right_eq_cauchy {x y : A.Obj} (u : A.Hom x y) :
    CauchySeq (fun n : ℕ ↦ A.comp u
      (cfcₙ (fun t : ℝ ↦ max t 0 ^ (3 / 4 : ℝ) / (max t 0 + 1 / ((n : ℝ) + 1)))
        (A.comp (A.starHom u) u))) := by
  let s : A.Hom x x := A.comp (A.starHom u) u
  have hs : 0 ≤ s := A.star_comp_self_nonneg u
  have hssa : IsSelfAdjoint s := .of_nonneg hs
  let fn : ℕ → ℝ → ℝ := fun n t ↦ max t 0 ^ (3 / 4 : ℝ) / (max t 0 + 1 / ((n : ℝ) + 1))
  have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).div
      ((continuous_id.max continuous_const).add continuous_const) fun _ ↦ by positivity
  have hfn0 : ∀ n, fn n 0 = 0 := fun n ↦ by simp [fn]
  let vn : ℕ → A.Hom x y := fun n ↦ A.comp u (cfcₙ (fn n) s)
  have hfn_sa : ∀ n, A.starHom (cfcₙ (fn n) s) = cfcₙ (fn n) s := fun n ↦ by
    change star (cfcₙ (fn n) s) = cfcₙ (fn n) s; rw [← cfcₙ_star]; rfl
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h_tend : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.const_mul 2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_tend ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h_bound : ∀ k ≥ N, 2 * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) < ε := fun k hk ↦ by
    have hk' := hN k hk; rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hk'
  rw [dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  have hdiff_eq : ‖vn m - vn n‖ ^ 2 =
      ‖cfcₙ (fun t : ℝ ↦ t * (fn m t - fn n t) ^ 2) s‖ := by
    rw [← A.norm_star_comp_self]
    have h1 : A.comp (A.starHom (vn m - vn n)) (vn m - vn n) =
        cfcₙ (fun t ↦ fn m t - fn n t) s * s * cfcₙ (fun t ↦ fn m t - fn n t) s := by
      rw [cfcₙ_sub (fn m) (fn n) s (hfn_cont m).continuousOn (hfn0 m)
        (hfn_cont n).continuousOn (hfn0 n)]
      simp only [vn, ← A.comp_sub, A.starHom_comp, A.starHom_sub, hfn_sa,
        BanachStarCategory.end_mul_def]
      rw [A.comp_assoc, ← A.comp_assoc (A.starHom u) u, ← A.comp_assoc]
    rw [h1, A.cfcₙ_conj_self hssa (fun t ↦ fn m t - fn n t)
      ((hfn_cont m).sub (hfn_cont n)) (by simp [hfn0])]
  rw [hdiff_eq]
  set B : ℝ := ((m : ℝ) + 1) ^ (-(1 / 4 : ℝ)) + ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  have hB0 : 0 ≤ B := by positivity
  refine lt_of_le_of_lt (norm_cfcₙ_le fun t ht ↦ ?_)
    ((sq_lt_sq₀ hB0 hε.le).mpr (by linarith [h_bound m hm, h_bound n hn]))
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg s hs t ht
  have h_gk : ∀ k : ℕ, t ^ (1 / 2 : ℝ) * fn k t =
      t ^ (5 / 4 : ℝ) / (t + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    simp only [fn, max_eq_left ht0, ← mul_div_assoc]
    rw [← Real.rpow_add' ht0 (show (1 / 2 : ℝ) + 3 / 4 ≠ 0 by norm_num)]
    norm_num
  have h_eq_t : t * (fn m t - fn n t) ^ 2 =
      (t ^ (1 / 2 : ℝ) * fn m t - t ^ (1 / 2 : ℝ) * fn n t) ^ 2 := by
    have htsq : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ht0]
    calc t * (fn m t - fn n t) ^ 2
        = (t ^ (1 / 2 : ℝ)) ^ 2 * (fn m t - fn n t) ^ 2 := by rw [htsq]
      _ = (t ^ (1 / 2 : ℝ) * fn m t - t ^ (1 / 2 : ℝ) * fn n t) ^ 2 := by ring
  rw [Real.norm_eq_abs, h_eq_t, abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hB0,
    h_gk m, h_gk n, abs_le]
  obtain ⟨hm1, hm2⟩ := rpow_quarter_diff_bounds ht0 m
  obtain ⟨hn1, hn2⟩ := rpow_quarter_diff_bounds ht0 n
  exact ⟨by linarith, by linarith⟩

/-- Cohen–Hewitt-style right factorization in a $C^*$-category: every morphism `u : A.Hom x y`
factors as `u = A.comp v w` with `w = (u^* ∘ u)^{1/4} ≥ 0` in `A.Hom x x` and `‖v‖ ^ 2 ≤ ‖u‖`. -/
theorem exists_comp_right_eq {x y : A.Obj} (u : A.Hom x y) :
    ∃ (v : A.Hom x y) (w : A.Hom x x),
      0 ≤ w ∧ w = CFC.nnrpow (A.comp (A.starHom u) u) (1 / 4 : ℝ≥0) ∧
        u = A.comp v w ∧ ‖v‖ ^ 2 ≤ ‖u‖ := by
  let s : A.Hom x x := A.comp (A.starHom u) u
  have hs : 0 ≤ s := A.star_comp_self_nonneg u
  have hssa : IsSelfAdjoint s := .of_nonneg hs
  let w : A.Hom x x := CFC.nnrpow s (1 / 4 : ℝ≥0)
  let fn : ℕ → ℝ → ℝ := fun n t ↦ max t 0 ^ (3 / 4 : ℝ) / (max t 0 + 1 / ((n : ℝ) + 1))
  have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).div
      ((continuous_id.max continuous_const).add continuous_const) fun _ ↦ by positivity
  have hfn0 : ∀ n, fn n 0 = 0 := fun n ↦ by simp [fn]
  let vn : ℕ → A.Hom x y := fun n ↦ A.comp u (cfcₙ (fn n) s)
  have hfn_sa : ∀ n, A.starHom (cfcₙ (fn n) s) = cfcₙ (fn n) s := fun n ↦ by
    change star (cfcₙ (fn n) s) = cfcₙ (fn n) s; rw [← cfcₙ_star]; rfl
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (A.exists_comp_right_eq_cauchy u)
  refine ⟨v, w, CFC.nnrpow_nonneg, rfl, ?_, ?_⟩
  · have h_comp_lim : Tendsto (fun n ↦ A.comp (vn n) w) atTop (𝓝 (A.comp v w)) :=
      ((A.compCLM.flip w).continuous.tendsto v).comp hv
    have h_comp_u : Tendsto (fun n ↦ A.comp (vn n) w) atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_sq_zero : Tendsto (fun n : ℕ ↦ ‖A.comp (vn n) w - u‖ ^ 2) atTop (𝓝 0) := by
        have h_bound_lim : Tendsto (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using
            (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)).congr fun _ ↦ by ring
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) h_bound_lim
        let kn : ℝ → ℝ := fun t ↦ max t 0 / (max t 0 + 1 / ((n : ℝ) + 1))
        have hkn_cont : Continuous kn :=
          (continuous_id.max continuous_const).div
            ((continuous_id.max continuous_const).add continuous_const) fun _ ↦ by positivity
        have hkn0 : kn 0 = 0 := by simp [kn]
        have h_prod : cfcₙ (fn n) s * w = cfcₙ kn s := by
          have hw_r : w = cfcₙ (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) s := by
            simpa [w] using CFC.nnrpow_eq_cfcₙ_real s (1 / 4 : ℝ≥0) hs
          rw [hw_r, ← cfcₙ_mul (fn n) (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) s
            (hfn_cont n).continuousOn (hfn0 n)
            (Real.continuous_rpow_const (by positivity)).continuousOn (by simp)]
          refine cfcₙ_congr fun t ht ↦ ?_
          have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg s hs t ht
          simp only [fn, kn, max_eq_left ht0, div_mul_eq_mul_div]
          rw [← Real.rpow_add' ht0 (show (3 / 4 : ℝ) + 1 / 4 ≠ 0 by norm_num)]
          norm_num
        have h_vnw : A.comp (vn n) w - u = A.comp u (cfcₙ kn s) - u := by
          simp only [vn, A.comp_assoc, ← BanachStarCategory.end_mul_def, h_prod]
        have hkn_sa : A.starHom (cfcₙ kn s) = cfcₙ kn s := by
          change star (cfcₙ kn s) = cfcₙ kn s; rw [← cfcₙ_star]; rfl
        have h_poly : cfcₙ (fun t : ℝ ↦ t * (1 - kn t) ^ 2) s =
            cfcₙ kn s * s * cfcₙ kn s - cfcₙ kn s * s - s * cfcₙ kn s + s := by
          have hc : ContinuousOn kn (quasispectrum ℝ s) := hkn_cont.continuousOn
          have h_eq_fn : (fun t : ℝ ↦ t * (1 - kn t) ^ 2) =
              fun t ↦ ((kn t * t * kn t - kn t * t) - t * kn t) + t := by ext t; ring
          rw [h_eq_fn,
            cfcₙ_add (fun t ↦ (kn t * t * kn t - kn t * t) - t * kn t) (fun t : ℝ ↦ t) s
              (((hc.mul continuousOn_id).mul hc |>.sub (hc.mul continuousOn_id)).sub
                (continuousOn_id.mul hc)) (by simp [hkn0]) continuousOn_id rfl,
            cfcₙ_sub (fun t ↦ kn t * t * kn t - kn t * t) (fun t ↦ t * kn t) s
              ((hc.mul continuousOn_id).mul hc |>.sub (hc.mul continuousOn_id))
              (by simp [hkn0]) (continuousOn_id.mul hc) (by simp [hkn0]),
            cfcₙ_sub (fun t ↦ kn t * t * kn t) (fun t ↦ kn t * t) s
              ((hc.mul continuousOn_id).mul hc) (by simp [hkn0])
              (hc.mul continuousOn_id) (by simp [hkn0]),
            cfcₙ_mul (fun t ↦ kn t * t) kn s (hc.mul continuousOn_id) (by simp [hkn0]) hc hkn0,
            cfcₙ_mul kn (fun t : ℝ ↦ t) s hc hkn0 continuousOn_id rfl,
            cfcₙ_mul (fun t : ℝ ↦ t) kn s continuousOn_id rfl hc hkn0, cfcₙ_id' ℝ s hssa]
        have hexp : A.comp (A.starHom (A.comp u (cfcₙ kn s) - u)) (A.comp u (cfcₙ kn s) - u) =
            cfcₙ kn s * s * cfcₙ kn s - cfcₙ kn s * s - s * cfcₙ kn s + s := by
          simp only [A.starHom_sub, A.starHom_comp, hkn_sa, A.sub_comp, A.comp_sub,
            BanachStarCategory.end_mul_def]
          rw [A.comp_assoc (cfcₙ kn s) (A.starHom u), ← A.comp_assoc (A.starHom u) u (cfcₙ kn s),
            ← A.comp_assoc (cfcₙ kn s) s (cfcₙ kn s), A.comp_assoc (cfcₙ kn s) (A.starHom u) u]
          abel
        rw [h_vnw, ← A.norm_star_comp_self, hexp, ← h_poly]
        refine norm_cfcₙ_le fun t ht ↦ ?_
        have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg s hs t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
        simpa [kn, max_eq_left ht0] using approx_inv_sub_le ht0 n
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h_sq_zero).congr fun _ ↦
        Real.sqrt_sq (norm_nonneg _)
    exact tendsto_nhds_unique h_comp_u h_comp_lim
  · refine le_of_tendsto ((((continuous_pow 2).comp continuous_norm).tendsto v).comp hv)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    change ‖vn n‖ ^ 2 ≤ ‖u‖
    have h_vnsq : ‖vn n‖ ^ 2 = ‖cfcₙ (fun t : ℝ ↦ t * (fn n t) ^ 2) s‖ := by
      rw [← A.norm_star_comp_self]
      have h1 : A.comp (A.starHom (vn n)) (vn n) = cfcₙ (fn n) s * s * cfcₙ (fn n) s := by
        simp only [vn, A.starHom_comp, hfn_sa, BanachStarCategory.end_mul_def]
        rw [A.comp_assoc, ← A.comp_assoc (A.starHom u) u, ← A.comp_assoc]
      rw [h1, A.cfcₙ_conj_self hssa (fn n) (hfn_cont n) (hfn0 n)]
    have h_u : ‖s‖ ^ (1 / 2 : ℝ) = ‖u‖ := by
      rw [A.norm_star_comp_self, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
    rw [h_vnsq, ← h_u]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg s hs t ht
    have ht_le : t ≤ ‖s‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using
        NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le s ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
    have h_t_fn : t * (fn n t) ^ 2 ≤ t ^ (1 / 2 : ℝ) := by
      simp only [fn, max_eq_left ht0, div_pow]
      by_cases htz : t = 0
      · subst htz; simp
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
        have h_num : t * (t ^ (3 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) * t ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0,
            ← Real.rpow_one_add' ht0 (by norm_num), ← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]
          norm_num
        have hd_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        rw [← mul_div_assoc, h_num, mul_div_assoc]
        exact mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ ht0 (by linarith) 2))
    exact h_t_fn.trans (Real.rpow_le_rpow ht0 ht_le (by positivity))

/-- Cohen–Hewitt-style left factorization in a $C^*$-category: every morphism `u : A.Hom x y`
factors as `u = A.comp s t` with `s = (u ∘ u^*)^{1/4} ≥ 0` in `A.Hom y y` and `‖t‖ ^ 2 ≤ ‖u‖`. -/
theorem exists_comp_left_eq {x y : A.Obj} (u : A.Hom x y) :
    ∃ (s : A.Hom y y) (t : A.Hom x y),
      0 ≤ s ∧ s = CFC.nnrpow (A.comp u (A.starHom u)) (1 / 4 : ℝ≥0) ∧
        u = A.comp s t ∧ ‖t‖ ^ 2 ≤ ‖u‖ := by
  obtain ⟨v, s, hs_nonneg, hs_eq, hv_eq, hv_norm⟩ := A.exists_comp_right_eq (A.starHom u)
  have hs_sa : A.starHom s = s := (IsSelfAdjoint.of_nonneg hs_nonneg).star_eq
  refine ⟨s, A.starHom v, hs_nonneg, by simpa [A.starHom_involutive] using hs_eq, ?_,
    by simpa [A.norm_starHom] using hv_norm⟩
  calc u = A.starHom (A.comp v s) := by rw [← hv_eq, A.starHom_involutive]
    _ = A.comp s (A.starHom v) := by rw [A.starHom_comp, hs_sa]

/-- Right action of an approximate unit of `A.Hom x x` on any morphism `a : A.Hom x y`:
`a ∘ e → a` along any approximate unit filter `l` of `A.Hom x x`. -/
theorem tendsto_comp_approxUnit_right {x y : A.Obj} (a : A.Hom x y)
    {l : Filter (A.Hom x x)} (hl : l.IsApproximateUnit) :
    Tendsto (fun e : A.Hom x x ↦ A.comp a e) l (𝓝 a) := by
  obtain ⟨v, w, -, -, rfl, -⟩ := A.exists_comp_right_eq a
  have hw : Tendsto (fun e : A.Hom x x ↦ A.comp w e) l (𝓝 w) := hl.tendsto_mul_left w
  exact (((A.compCLM (x := x) v).continuous.tendsto w).comp hw).congr fun e ↦
    (A.comp_assoc v w e).symm

/-- Left action of an approximate unit of `A.Hom x x` on any morphism `b : A.Hom w x`:
`e ∘ b → b` along any approximate unit filter `l` of `A.Hom x x`. -/
theorem tendsto_comp_approxUnit_left {w x : A.Obj} (b : A.Hom w x)
    {l : Filter (A.Hom x x)} (hl : l.IsApproximateUnit) :
    Tendsto (fun e : A.Hom x x ↦ A.comp e b) l (𝓝 b) := by
  obtain ⟨s, t, -, -, rfl, -⟩ := A.exists_comp_left_eq b
  have hs : Tendsto (fun e : A.Hom x x ↦ A.comp e s) l (𝓝 s) := hl.tendsto_mul_right s
  exact ((((A.compCLM (x := w) (y := x) (z := x)).flip t).continuous.tendsto s).comp hs).congr
    fun e ↦ A.comp_assoc e s t

end Factorization

/-! ### Non-vacuity witnesses -/

section Witnesses

open scoped ZeroAtInfty

/-- Positive non-vacuity witness: `ofCStarAlgebra ℂ` has nontrivial morphism spaces and is
unital. -/
theorem isUnital_ofCStarAlgebra_complex :
    Nontrivial ((ofCStarAlgebra.{0, 0} ℂ).Hom PUnit.unit PUnit.unit) ∧
      (ofCStarAlgebra.{0, 0} ℂ).IsUnital :=
  ⟨inferInstanceAs (Nontrivial ℂ), isUnital_of_hasIdentities (ofCStarAlgebra.{0, 0} ℂ)⟩

/-- Negative non-vacuity witness: `ofCStarAlgebra C₀(ℕ, ℂ)` has nontrivial morphism spaces and is
not unital. -/
theorem not_isUnital_ofCStarAlgebra_zeroAtInfty_nat :
    Nontrivial ((ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).Hom PUnit.unit PUnit.unit) ∧
      ¬ (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)).IsUnital := by
  let δ : ℕ → C₀(ℕ, ℂ) := fun n ↦
    { toFun := fun k ↦ if k = n then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [Filter.eventually_gt_atTop n] with k hk
        simp [hk.ne'] }
  have hδ0 : δ 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun g : C₀(ℕ, ℂ) ↦ g 0) h
    simp [δ] at h0
  have h_nt : Nontrivial C₀(ℕ, ℂ) := ⟨⟨δ 0, 0, hδ0⟩⟩
  refine ⟨h_nt, ?_⟩
  rintro ⟨hId⟩
  let e : C₀(ℕ, ℂ) := hId.idObj PUnit.unit
  have he_one : ∀ n : ℕ, e n = 1 := fun n ↦ by
    have hmul : e * δ n = δ n :=
      @HasIdentities.idObj_comp (ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)) hId PUnit.unit PUnit.unit (δ n)
    have heval := congrArg (fun g : C₀(ℕ, ℂ) ↦ g n) hmul
    simpa [δ] using heval
  have hlim0 : Filter.Tendsto (e : ℕ → ℂ) Filter.atTop (nhds 0) := by
    simpa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
      ZeroAtInftyContinuousMapClass.zero_at_infty e
  have hlim1 : Filter.Tendsto (e : ℕ → ℂ) Filter.atTop (nhds 1) :=
    (tendsto_const_nhds (x := (1 : ℂ)) (f := Filter.atTop)).congr fun n ↦ (he_one n).symm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end Witnesses

end CStarCategory
