module

public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# VB-Groupoids, Core Complexes, and Multiplicative Sections

This module develops the algebraic theory of vector bundle groupoids (VB-groupoids) modeled
directly on dependent families of `R`-modules over a `CategoryTheory.Groupoid M`.

## Main declarations

* `VBGroupoid.fiberCast`: `R`-linear equivalence transporting fibers along an equality of arrows.
* `VBGroupoid`: dependent-fiber VB-groupoid structure over a groupoid `M`, together with derived
  target surjectivity (`VBGroupoid.tgt_surjective`), unit injectivity
  (`VBGroupoid.unit_injective`), cancellation (`VBGroupoid.comp_left_cancel`,
  `VBGroupoid.comp_right_cancel`), and inversion laws (`VBGroupoid.inv_inv`,
  `VBGroupoid.inv_unit`, `VBGroupoid.inv_comp`).
* `VBGroupoid.core`, `VBGroupoid.coreAnchor`, `VBGroupoid.inv_core`: the core submodule
  `ker (src (𝟙 x))`, the core-anchor map `∂_x : core x →ₗ[R] E x`, and the derived core inversion
  formula.
* `VBGroupoid.rCoreTrans`, `VBGroupoid.lCoreTrans`, `VBGroupoid.coreEquivKerSrc`,
  `VBGroupoid.coreEquivKerTgt`: right and left core translations identifying the core with
  `ker (src g)` and `ker (tgt g)`.
* `VBGroupoid.MultSection`, `VBGroupoid.coreDiff`: the `R`-module of multiplicative sections and
  the core differential `δ : (∀ x, core x) →ₗ[R] MultSection`.
* `VBGroupoid.invariantSections`, `VBGroupoid.action`, `PairGroupoid`, `VBGroupoid.pair`,
  `VBGroupoid.prod`, `VBGroupoid.ofCore`: action, pair, direct-sum, and totally-core VB-groupoid
  constructors, together with nontrivial witnesses for injective and non-injective core-anchors.

## References

* Antonio Maglio, Fabricio Valencia, *Basic sections of LA-groupoids*, arXiv:2511.04289 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory

universe u v w

/-! ### Dependent-fiber transport along arrow equalities -/

namespace VBGroupoid

section FiberCast

variable (R : Type*) [Semiring R] {M : Type u} [CategoryStruct.{v} M]
  {V : ∀ {x y : M}, (x ⟶ y) → Type w}
  [∀ {x y : M} (g : x ⟶ y), AddCommMonoid (V g)]
  [∀ {x y : M} (g : x ⟶ y), Module R (V g)]

/-- Transport along an equality of groupoid arrows `g₁ = g₂` as an `R`-linear equivalence
`V g₁ ≃ₗ[R] V g₂`. -/
def fiberCast {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) : V g₁ ≃ₗ[R] V g₂ := by
  subst h; exact LinearEquiv.refl R (V g₁)

@[simp] theorem fiberCast_rfl {x y : M} (g : x ⟶ y) :
    fiberCast R (V := V) (rfl : g = g) = LinearEquiv.refl R (V g) := rfl

@[simp] theorem fiberCast_trans {x y : M} {g₁ g₂ g₃ : x ⟶ y} (h₁ : g₁ = g₂) (h₂ : g₂ = g₃) :
    (fiberCast R (V := V) h₁).trans (fiberCast R (V := V) h₂) =
      fiberCast R (V := V) (h₁.trans h₂) := by subst h₁; subst h₂; rfl

@[simp] theorem fiberCast_fiberCast {x y : M} {g₁ g₂ g₃ : x ⟶ y} (h₁ : g₁ = g₂) (h₂ : g₂ = g₃)
    (v : V g₁) : fiberCast R h₂ (fiberCast R h₁ v) = fiberCast R (h₁.trans h₂) v := by
  subst h₁; subst h₂; rfl

@[simp] theorem fiberCast_symm {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) :
    (fiberCast R (V := V) h).symm = fiberCast R (V := V) h.symm := by subst h; rfl

theorem fiberCast_eq_iff {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : V g₁) (w : V g₂) :
    fiberCast R h v = w ↔ v = fiberCast R h.symm w := by subst h; simp

theorem eq_fiberCast_iff {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : V g₂) (w : V g₁) :
    v = fiberCast R h w ↔ fiberCast R h.symm v = w := by subst h; simp

/-- Fiber transport on a source-dependent constant family is the identity. -/
theorem fiberCast_const {E : M → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : E x) :
    fiberCast R (V := fun {a _} (_ : a ⟶ _) ↦ E a) h v = v := by subst h; rfl

/-- Fiber transport on a fiberwise product distributes componentwise. -/
theorem fiberCast_prod {V₁ V₂ : ∀ {x y : M}, (x ⟶ y) → Type*}
    [∀ {x y} (g : x ⟶ y), AddCommMonoid (V₁ g)] [∀ {x y} (g : x ⟶ y), Module R (V₁ g)]
    [∀ {x y} (g : x ⟶ y), AddCommMonoid (V₂ g)] [∀ {x y} (g : x ⟶ y), Module R (V₂ g)]
    {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : V₁ g₁ × V₂ g₁) :
    fiberCast R (V := fun {a b} (k : a ⟶ b) ↦ V₁ k × V₂ k) h v =
      (fiberCast R h v.1, fiberCast R h v.2) := by subst h; rfl

end FiberCast

end VBGroupoid

/-! ### VB-groupoid structure -/

/-- A vector bundle groupoid (VB-groupoid) over a commutative ring `R` and base groupoid `M`,
consisting of dependent families of `R`-modules `E` over objects and `V` over arrows with linear
groupoid structure maps covering the groupoid operations of `M` and fiberwise surjective source. -/
structure VBGroupoid (R : Type*) [CommRing R] (M : Type u) [Groupoid.{v} M]
    (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
    (V : ∀ {x y : M}, (x ⟶ y) → Type*) [∀ {x y} (g : x ⟶ y), AddCommGroup (V g)]
    [∀ {x y} (g : x ⟶ y), Module R (V g)] where
  /-- Source linear map `s̃_g : V g →ₗ[R] E x` for `g : x ⟶ y`. -/
  src : ∀ {x y : M} (g : x ⟶ y), V g →ₗ[R] E x
  /-- Target linear map `t̃_g : V g →ₗ[R] E y` for `g : x ⟶ y`. -/
  tgt : ∀ {x y : M} (g : x ⟶ y), V g →ₗ[R] E y
  /-- Fiberwise surjectivity of the source map. -/
  src_surjective : ∀ {x y : M} (g : x ⟶ y), Function.Surjective (src g)
  /-- Unit linear map `ũ_x : E x →ₗ[R] V (𝟙 x)`. -/
  unit : ∀ x : M, E x →ₗ[R] V (𝟙 x)
  /-- Inversion linear map `ĩ_g : V g →ₗ[R] V (Groupoid.inv g)`. -/
  inv : ∀ {x y : M} (g : x ⟶ y), V g →ₗ[R] V (Groupoid.inv g)
  /-- Composition of composable arrow vectors `v ∈ V g`, `w ∈ V h` with `tgt g v = src h w`. -/
  comp : ∀ {x y z : M} {g : x ⟶ y} {h : y ⟶ z} (v : V g) (w : V h),
    tgt g v = src h w → V (g ≫ h)
  /-- Additivity of composition on composable pairs. -/
  comp_add : ∀ {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v₁ v₂ : V g} {w₁ w₂ : V h}
    (h₁ : tgt g v₁ = src h w₁) (h₂ : tgt g v₂ = src h w₂),
    comp (v₁ + v₂) (w₁ + w₂) (by simp [h₁, h₂]) = comp v₁ w₁ h₁ + comp v₂ w₂ h₂
  /-- Scalar homogeneity of composition on composable pairs. -/
  comp_smul : ∀ {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v : V g} {w : V h} (r : R)
    (hvw : tgt g v = src h w),
    comp (r • v) (r • w) (by simp [hvw]) = r • comp v w hvw
  /-- Source of a unit vector: `s̃(ũ(e)) = e`. -/
  src_unit : ∀ (x : M) (e : E x), src (𝟙 x) (unit x e) = e
  /-- Target of a unit vector: `t̃(ũ(e)) = e`. -/
  tgt_unit : ∀ (x : M) (e : E x), tgt (𝟙 x) (unit x e) = e
  /-- Source of a composite vector: `s̃(v ≫ w) = s̃(v)`. -/
  src_comp : ∀ {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v : V g} {w : V h}
    (hvw : tgt g v = src h w), src (g ≫ h) (comp v w hvw) = src g v
  /-- Target of a composite vector: `t̃(v ≫ w) = t̃(w)`. -/
  tgt_comp : ∀ {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v : V g} {w : V h}
    (hvw : tgt g v = src h w), tgt (g ≫ h) (comp v w hvw) = tgt h w
  /-- Left unit law: `ũ(s̃(v)) ≫ v = v` transported along `𝟙 x ≫ g = g`. -/
  comp_unit_left : ∀ {x y : M} {g : x ⟶ y} (v : V g),
    VBGroupoid.fiberCast R (Category.id_comp g)
      (comp (unit x (src g v)) v (by simp [tgt_unit])) = v
  /-- Right unit law: `v ≫ ũ(t̃(v)) = v` transported along `g ≫ 𝟙 y = g`. -/
  comp_unit_right : ∀ {x y : M} {g : x ⟶ y} (v : V g),
    VBGroupoid.fiberCast R (Category.comp_id g)
      (comp v (unit y (tgt g v)) (by simp [src_unit])) = v
  /-- Associativity of composition transported along `(g ≫ h) ≫ k = g ≫ (h ≫ k)`. -/
  comp_assoc : ∀ {w x y z : M} {g : w ⟶ x} {h : x ⟶ y} {k : y ⟶ z}
    {u : V g} {v : V h} {t : V k} (huv : tgt g u = src h v) (hvt : tgt h v = src k t),
    VBGroupoid.fiberCast R (Category.assoc g h k)
      (comp (comp u v huv) t (by rw [tgt_comp, hvt])) =
      comp u (comp v t hvt) (by rw [src_comp, huv])
  /-- Source of an inverse vector: `s̃(ĩ(v)) = t̃(v)`. -/
  src_inv : ∀ {x y : M} (g : x ⟶ y) (v : V g), src (Groupoid.inv g) (inv g v) = tgt g v
  /-- Target of an inverse vector: `t̃(ĩ(v)) = s̃(v)`. -/
  tgt_inv : ∀ {x y : M} (g : x ⟶ y) (v : V g), tgt (Groupoid.inv g) (inv g v) = src g v
  /-- Right inverse law: `v ≫ ĩ(v) = ũ(s̃(v))` transported along `g ≫ g⁻¹ = 𝟙 x`. -/
  comp_inv_right : ∀ {x y : M} {g : x ⟶ y} (v : V g),
    VBGroupoid.fiberCast R (Groupoid.comp_inv g)
      (comp v (inv g v) (by rw [src_inv])) = unit x (src g v)
  /-- Left inverse law: `ĩ(v) ≫ v = ũ(t̃(v))` transported along `g⁻¹ ≫ g = 𝟙 y`. -/
  comp_inv_left : ∀ {x y : M} {g : x ⟶ y} (v : V g),
    VBGroupoid.fiberCast R (Groupoid.inv_comp g)
      (comp (inv g v) v (by rw [tgt_inv])) = unit y (tgt g v)

attribute [simp] VBGroupoid.src_unit VBGroupoid.tgt_unit VBGroupoid.src_comp
  VBGroupoid.tgt_comp VBGroupoid.src_inv VBGroupoid.tgt_inv

namespace VBGroupoid

section BasicTheory

variable {R : Type*} [CommRing R] {M : Type u} [Groupoid.{v} M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  {V : ∀ {x y : M}, (x ⟶ y) → Type*} [∀ {x y} (g : x ⟶ y), AddCommGroup (V g)]
  [∀ {x y} (g : x ⟶ y), Module R (V g)]
  (VBG : VBGroupoid R M E V)

/-! ### Derived algebraic laws and fiberCast interaction -/

@[simp] theorem src_fiberCast {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : V g₁) :
    VBG.src g₂ (fiberCast R h v) = VBG.src g₁ v := by subst h; rfl

@[simp] theorem tgt_fiberCast {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : V g₁) :
    VBG.tgt g₂ (fiberCast R h v) = VBG.tgt g₁ v := by subst h; rfl

theorem inv_fiberCast {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) (v : V g₁) :
    VBG.inv g₂ (fiberCast R h v) = fiberCast R (by rw [h]) (VBG.inv g₁ v) := by subst h; rfl

theorem comp_congr {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v₁ v₂ : V g} {w₁ w₂ : V h}
    (hv : v₁ = v₂) (hw : w₁ = w₂) (h₁ : VBG.tgt g v₁ = VBG.src h w₁) :
    VBG.comp v₁ w₁ h₁ = VBG.comp v₂ w₂ (by rw [← hv, ← hw]; exact h₁) := by subst hv; subst hw; rfl

theorem comp_fiberCast_left {x y z : M} {g₁ g₂ : x ⟶ y} {h : y ⟶ z} (hg : g₁ = g₂)
    (v : V g₁) (w : V h) (hvw : VBG.tgt g₂ (fiberCast R hg v) = VBG.src h w) :
    VBG.comp (fiberCast R hg v) w hvw =
      fiberCast R (by rw [hg]) (VBG.comp v w (by simpa using hvw)) := by subst hg; rfl

theorem comp_fiberCast_right {x y z : M} {g : x ⟶ y} {h₁ h₂ : y ⟶ z} (hh : h₁ = h₂)
    (v : V g) (w : V h₁) (hvw : VBG.tgt g v = VBG.src h₂ (fiberCast R hh w)) :
    VBG.comp v (fiberCast R hh w) hvw =
      fiberCast R (by rw [hh]) (VBG.comp v w (by simpa using hvw)) := by subst hh; rfl

/-- Composition of zero vectors is zero (derived from scalar homogeneity). -/
@[simp] theorem comp_zero {x y z : M} (g : x ⟶ y) (h : y ⟶ z) :
    VBG.comp (0 : V g) (0 : V h) (by simp) = 0 := by
  simpa using VBG.comp_smul (v := (0 : V g)) (w := (0 : V h)) (0 : R) (by simp)

/-- Negation distributes over composition of composable pairs. -/
theorem comp_neg {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v : V g} {w : V h}
    (hvw : VBG.tgt g v = VBG.src h w) :
    VBG.comp (-v) (-w) (by simp [hvw]) = -VBG.comp v w hvw := by
  simpa using VBG.comp_smul (v := v) (w := w) (-1 : R) hvw

/-- Subtraction distributes over composition of composable pairs. -/
theorem comp_sub {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v₁ v₂ : V g} {w₁ w₂ : V h}
    (h₁ : VBG.tgt g v₁ = VBG.src h w₁) (h₂ : VBG.tgt g v₂ = VBG.src h w₂) :
    VBG.comp (v₁ - v₂) (w₁ - w₂) (by simp [h₁, h₂]) = VBG.comp v₁ w₁ h₁ - VBG.comp v₂ w₂ h₂ := by
  simpa [sub_eq_add_neg, VBG.comp_neg h₂] using
    VBG.comp_add h₁ (by simp [h₂] : VBG.tgt g (-v₂) = VBG.src h (-w₂))

/-- Fiberwise surjectivity of the target map (derived from source surjectivity and inversion). -/
theorem tgt_surjective {x y : M} (g : x ⟶ y) : Function.Surjective (VBG.tgt g) := fun e ↦ by
  obtain ⟨w, hw⟩ := VBG.src_surjective (Groupoid.inv g) e
  exact ⟨fiberCast R (by simp) (VBG.inv (Groupoid.inv g) w), by simp [hw]⟩

/-- Fiberwise injectivity of the unit map (derived from `src_unit`). -/
theorem unit_injective (x : M) : Function.Injective (VBG.unit x) := fun _ _ h ↦ by
  simpa using congrArg (VBG.src (𝟙 x)) h

/-- Left cancellation for composition of arrow vectors. -/
theorem comp_left_cancel {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {u : V g} {v₁ v₂ : V h}
    {h₁ : VBG.tgt g u = VBG.src h v₁} {h₂ : VBG.tgt g u = VBG.src h v₂}
    (heq : VBG.comp u v₁ h₁ = VBG.comp u v₂ h₂) : v₁ = v₂ := by
  have hcancel : ∀ {v : V h} (hv : VBG.tgt g u = VBG.src h v),
      fiberCast R (by simp)
        (VBG.comp (VBG.inv g u) (VBG.comp u v hv) (by simp)) = v := fun {v} hv ↦ by
    rw [← VBG.comp_assoc (by rw [VBG.tgt_inv]) hv]
    have hinv : VBG.comp (VBG.inv g u) u (by rw [VBG.tgt_inv]) =
        fiberCast R (Groupoid.inv_comp g).symm (VBG.unit y (VBG.src h v)) := by
      rw [← hv]; exact (fiberCast_eq_iff R (Groupoid.inv_comp g) _ _).mp (VBG.comp_inv_left u)
    rw [fiberCast_fiberCast, VBG.comp_congr hinv rfl, VBG.comp_fiberCast_left, fiberCast_fiberCast]
    exact VBG.comp_unit_left v
  rw [← hcancel h₁, ← hcancel h₂, VBG.comp_congr rfl heq]

/-- Right cancellation for composition of arrow vectors. -/
theorem comp_right_cancel {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v₁ v₂ : V g} {w : V h}
    {h₁ : VBG.tgt g v₁ = VBG.src h w} {h₂ : VBG.tgt g v₂ = VBG.src h w}
    (heq : VBG.comp v₁ w h₁ = VBG.comp v₂ w h₂) : v₁ = v₂ := by
  have hcancel : ∀ {v : V g} (hv : VBG.tgt g v = VBG.src h w),
      fiberCast R (by simp)
        (VBG.comp (VBG.comp v w hv) (VBG.inv h w) (by simp)) = v := fun {v} hv ↦ by
    have hassoc := (fiberCast_eq_iff R (Category.assoc g h (Groupoid.inv h)) _ _).mp
      (VBG.comp_assoc hv (by simp : VBG.tgt h w = VBG.src (Groupoid.inv h) (VBG.inv h w)))
    have hinv : VBG.comp w (VBG.inv h w) (by simp) =
        fiberCast R (Groupoid.comp_inv h).symm (VBG.unit y (VBG.tgt g v)) := by
      rw [hv]; exact (fiberCast_eq_iff R (Groupoid.comp_inv h) _ _).mp (VBG.comp_inv_right w)
    rw [hassoc, fiberCast_fiberCast, VBG.comp_congr rfl hinv, VBG.comp_fiberCast_right,
      fiberCast_fiberCast]
    exact VBG.comp_unit_right v
  rw [← hcancel h₁, ← hcancel h₂, VBG.comp_congr heq rfl]

/-- Uniqueness of right inverses in a VB-groupoid. -/
theorem eq_inv_of_comp_eq_unit_right {x y : M} {g : x ⟶ y} {v : V g} {w : V (Groupoid.inv g)}
    (hvw : VBG.tgt g v = VBG.src (Groupoid.inv g) w)
    (hcomp : fiberCast R (Groupoid.comp_inv g) (VBG.comp v w hvw) = VBG.unit x (VBG.src g v)) :
    w = VBG.inv g v :=
  VBG.comp_left_cancel (u := v) (h₁ := hvw) (h₂ := by rw [VBG.src_inv])
    ((fiberCast R (Groupoid.comp_inv g)).injective (by rw [hcomp, VBG.comp_inv_right]))

/-- Uniqueness of left inverses in a VB-groupoid. -/
theorem eq_inv_of_comp_eq_unit_left {x y : M} {g : x ⟶ y} {v : V g} {w : V (Groupoid.inv g)}
    (hwv : VBG.tgt (Groupoid.inv g) w = VBG.src g v)
    (hcomp : fiberCast R (Groupoid.inv_comp g) (VBG.comp w v hwv) = VBG.unit y (VBG.tgt g v)) :
    w = VBG.inv g v :=
  VBG.comp_right_cancel (w := v) (h₁ := hwv) (h₂ := by rw [VBG.tgt_inv])
    ((fiberCast R (Groupoid.inv_comp g)).injective (by rw [hcomp, VBG.comp_inv_left]))

/-- Inversion is involutive (derived from uniqueness of inverses). -/
@[simp] theorem inv_inv {x y : M} (g : x ⟶ y) (v : V g) :
    fiberCast R (by simp) (VBG.inv (Groupoid.inv g) (VBG.inv g v)) = v := by
  have heq : fiberCast R (by simp : g = Groupoid.inv (Groupoid.inv g)) v =
      VBG.inv (Groupoid.inv g) (VBG.inv g v) := by
    apply VBG.eq_inv_of_comp_eq_unit_right (v := VBG.inv g v) (hvw := by simp)
    rw [VBG.comp_fiberCast_right, fiberCast_fiberCast, VBG.src_inv]
    exact VBG.comp_inv_left v
  exact (eq_fiberCast_iff R (by simp) _ _).mp heq.symm

/-- Inversion is fiberwise injective. -/
theorem inv_injective {x y : M} (g : x ⟶ y) : Function.Injective (VBG.inv g) := fun _ _ h ↦ by
  have := congrArg (fiberCast R (by simp : Groupoid.inv (Groupoid.inv g) = g))
    (congrArg (VBG.inv (Groupoid.inv g)) h)
  simpa using this

/-- Inversion fixes unit vectors (derived from uniqueness of inverses). -/
@[simp] theorem inv_unit (x : M) (e : E x) :
    fiberCast R (by simp) (VBG.inv (𝟙 x) (VBG.unit x e)) = VBG.unit x e := by
  have heq : fiberCast R (by simp : 𝟙 x = Groupoid.inv (𝟙 x)) (VBG.unit x e) =
      VBG.inv (𝟙 x) (VBG.unit x e) := by
    apply VBG.eq_inv_of_comp_eq_unit_right (v := VBG.unit x e) (hvw := by simp)
    rw [VBG.comp_fiberCast_right, fiberCast_fiberCast]
    simpa using VBG.comp_unit_right (VBG.unit x e)
  exact (eq_fiberCast_iff R (by simp) _ _).mp heq.symm

/-- Inversion reverses composition (derived from uniqueness of inverses). -/
theorem inv_comp {x y z : M} {g : x ⟶ y} {h : y ⟶ z} {v : V g} {w : V h}
    (hvw : VBG.tgt g v = VBG.src h w) :
    fiberCast R (by simp) (VBG.inv (g ≫ h) (VBG.comp v w hvw)) =
      VBG.comp (VBG.inv h w) (VBG.inv g v) (by simp [hvw]) := by
  have heq :
      fiberCast R (by simp : Groupoid.inv h ≫ Groupoid.inv g = Groupoid.inv (g ≫ h))
        (VBG.comp (VBG.inv h w) (VBG.inv g v) (by simp [hvw])) =
      VBG.inv (g ≫ h) (VBG.comp v w hvw) := by
    apply VBG.eq_inv_of_comp_eq_unit_right (v := VBG.comp v w hvw) (hvw := by simp)
    rw [VBG.comp_fiberCast_right, fiberCast_fiberCast]
    have hmid : VBG.comp (VBG.comp v w hvw) (VBG.inv h w) (by simp) =
        fiberCast R (by simp) v := by
      have ha := VBG.comp_assoc (u := v) (v := w) (t := VBG.inv h w) hvw (by simp)
      have hinv : VBG.comp w (VBG.inv h w) (by simp) =
          fiberCast R (Groupoid.comp_inv h).symm (VBG.unit y (VBG.tgt g v)) := by
        rw [hvw]; exact (fiberCast_eq_iff R (Groupoid.comp_inv h) _ _).mp (VBG.comp_inv_right w)
      rw [eq_fiberCast_iff, ← fiberCast_fiberCast R (Category.assoc g h (Groupoid.inv h)) (by simp),
        ha, VBG.comp_congr rfl hinv, VBG.comp_fiberCast_right, fiberCast_fiberCast]
      exact VBG.comp_unit_right v
    rw [← VBG.comp_assoc (by simp) (by simp [hvw]), fiberCast_fiberCast,
      VBG.comp_congr hmid rfl, VBG.comp_fiberCast_left, fiberCast_fiberCast, VBG.src_comp]
    exact VBG.comp_inv_right v
  exact (eq_fiberCast_iff R (by simp) _ _).mp heq.symm

/-! ### Core, core-anchor, and core inversion -/

/-- The core fiber of a VB-groupoid at `x : M`, defined as `ker (src (𝟙 x))`. -/
def core (x : M) : Submodule R (V (𝟙 x)) := LinearMap.ker (VBG.src (𝟙 x))

@[simp] theorem mem_core_iff {x : M} {v : V (𝟙 x)} : v ∈ VBG.core x ↔ VBG.src (𝟙 x) v = 0 := Iff.rfl

@[simp] theorem coe_core_src {x : M} (c : VBG.core x) : VBG.src (𝟙 x) c.val = 0 := c.property

/-- The core-anchor map `∂_x : core x →ₗ[R] E x`, given by restricting `tgt (𝟙 x)` to the core. -/
def coreAnchor (x : M) : VBG.core x →ₗ[R] E x := (VBG.tgt (𝟙 x)).comp (VBG.core x).subtype

@[simp] theorem coreAnchor_apply (x : M) (c : VBG.core x) :
    VBG.coreAnchor x c = VBG.tgt (𝟙 x) c.val := rfl

/-- Inversion formula on core elements: `ĩ(c) = ũ(∂ c) - c` (derived from linearity of `comp`). -/
theorem inv_core {x : M} (c : VBG.core x) :
    fiberCast R (by simp) (VBG.inv (𝟙 x) c.val) = VBG.unit x (VBG.coreAnchor x c) - c.val := by
  have heq : fiberCast R (by simp : 𝟙 x = Groupoid.inv (𝟙 x))
      (VBG.unit x (VBG.coreAnchor x c) - c.val) = VBG.inv (𝟙 x) c.val := by
    apply VBG.eq_inv_of_comp_eq_unit_right (v := c.val) (hvw := by simp)
    rw [VBG.comp_fiberCast_right, fiberCast_fiberCast]
    have hsplit : VBG.comp c.val (VBG.unit x (VBG.coreAnchor x c) - c.val) (by simp) =
        VBG.comp c.val (VBG.unit x (VBG.coreAnchor x c)) (by simp) +
          VBG.comp (0 : V (𝟙 x)) (-c.val) (by simp) := by
      simpa [sub_eq_add_neg] using VBG.comp_add (g := 𝟙 x) (h := 𝟙 x)
        (v₁ := c.val) (v₂ := 0) (w₁ := VBG.unit x (VBG.coreAnchor x c)) (w₂ := -c.val)
        (by simp) (by simp)
    rw [hsplit, map_add]
    have h1 : fiberCast R (Category.comp_id (𝟙 x))
        (VBG.comp c.val (VBG.unit x (VBG.coreAnchor x c)) (by simp)) = c.val :=
      VBG.comp_unit_right c.val
    have h2 : fiberCast R (Category.id_comp (𝟙 x))
        (VBG.comp (0 : V (𝟙 x)) (-c.val) (by simp)) = -c.val := by
      simpa using VBG.comp_unit_left (-c.val)
    rw [show fiberCast R _ (VBG.comp c.val (VBG.unit x (VBG.coreAnchor x c)) _) = c.val from h1,
      show fiberCast R _ (VBG.comp (0 : V (𝟙 x)) (-c.val) _) = -c.val from h2, add_neg_cancel]
    simp
  exact (eq_fiberCast_iff R (by simp) _ _).mp heq.symm

/-! ### Right and left core translations and kernel equivalences -/

/-- Right core translation `rCoreTrans g : core y →ₗ[R] V g`, sending `c ↦ 0_g ≫ c`. -/
def rCoreTrans {x y : M} (g : x ⟶ y) : VBG.core y →ₗ[R] V g where
  toFun c := fiberCast R (Category.comp_id g) (VBG.comp (0 : V g) c.val (by simp))
  map_add' c₁ c₂ := by
    rw [← map_add]; congr 1
    simpa using VBG.comp_add (g := g) (h := 𝟙 y) (v₁ := 0) (v₂ := 0)
      (w₁ := c₁.val) (w₂ := c₂.val) (by simp) (by simp)
  map_smul' r c := by
    simp only [RingHom.id_apply, ← map_smul]; congr 1
    simpa using VBG.comp_smul (g := g) (h := 𝟙 y) (v := 0) (w := c.val) r (by simp)

theorem rCoreTrans_def {x y : M} (g : x ⟶ y) (c : VBG.core y) :
    VBG.rCoreTrans g c =
      fiberCast R (Category.comp_id g) (VBG.comp (0 : V g) c.val (by simp)) := rfl

@[simp] theorem src_rCoreTrans {x y : M} (g : x ⟶ y) (c : VBG.core y) :
    VBG.src g (VBG.rCoreTrans g c) = 0 := by simp [rCoreTrans_def]

@[simp] theorem tgt_rCoreTrans {x y : M} (g : x ⟶ y) (c : VBG.core y) :
    VBG.tgt g (VBG.rCoreTrans g c) = VBG.coreAnchor y c := by simp [rCoreTrans_def]

@[simp] theorem rCoreTrans_id {x : M} (c : VBG.core x) : VBG.rCoreTrans (𝟙 x) c = c.val := by
  simpa [rCoreTrans_def] using VBG.comp_unit_left c.val

/-- Left core translation `lCoreTrans g : core x →ₗ[R] V g`, sending `c ↦ - (ĩ(c) ≫ 0_g)`. -/
def lCoreTrans {x y : M} (g : x ⟶ y) : VBG.core x →ₗ[R] V g where
  toFun c := -fiberCast R (by simp) (VBG.comp (VBG.inv (𝟙 x) c.val) (0 : V g) (by simp))
  map_add' c₁ c₂ := by
    rw [← neg_add, ← map_add]; congr 2
    simpa [map_add] using VBG.comp_add (g := Groupoid.inv (𝟙 x)) (h := g)
      (v₁ := VBG.inv (𝟙 x) c₁.val) (v₂ := VBG.inv (𝟙 x) c₂.val) (w₁ := 0) (w₂ := 0)
      (by simp) (by simp)
  map_smul' r c := by
    change -fiberCast R _ _ = r • (-fiberCast R _ _)
    rw [smul_neg, ← map_smul]; congr 2
    simpa [map_smul] using VBG.comp_smul (g := Groupoid.inv (𝟙 x)) (h := g)
      (v := VBG.inv (𝟙 x) c.val) (w := 0) r (by simp)

theorem lCoreTrans_def {x y : M} (g : x ⟶ y) (c : VBG.core x) :
    VBG.lCoreTrans g c =
      -fiberCast R (by simp) (VBG.comp (VBG.inv (𝟙 x) c.val) (0 : V g) (by simp)) := rfl

@[simp] theorem src_lCoreTrans {x y : M} (g : x ⟶ y) (c : VBG.core x) :
    VBG.src g (VBG.lCoreTrans g c) = -VBG.coreAnchor x c := by simp [lCoreTrans_def]

@[simp] theorem tgt_lCoreTrans {x y : M} (g : x ⟶ y) (c : VBG.core x) :
    VBG.tgt g (VBG.lCoreTrans g c) = 0 := by simp [lCoreTrans_def]

theorem fiberCast_lCoreTrans {x y : M} {g₁ g₂ : x ⟶ y} (hg : g₁ = g₂) (c : VBG.core x) :
    fiberCast R hg (VBG.lCoreTrans g₁ c) = VBG.lCoreTrans g₂ c := by subst hg; rfl

@[simp] theorem lCoreTrans_id {x : M} (c : VBG.core x) :
    VBG.lCoreTrans (𝟙 x) c = c.val - VBG.unit x (VBG.coreAnchor x c) := by
  rw [lCoreTrans_def]
  have hu : fiberCast R (Category.comp_id (Groupoid.inv (𝟙 x)))
      (VBG.comp (VBG.inv (𝟙 x) c.val) (0 : V (𝟙 x)) (by simp)) = VBG.inv (𝟙 x) c.val := by
    simpa using VBG.comp_unit_right (VBG.inv (𝟙 x) c.val)
  have hcast : fiberCast R (by simp : Groupoid.inv (𝟙 x) ≫ 𝟙 x = 𝟙 x)
      (VBG.comp (VBG.inv (𝟙 x) c.val) (0 : V (𝟙 x)) (by simp)) =
      fiberCast R (by simp : Groupoid.inv (𝟙 x) = 𝟙 x) (VBG.inv (𝟙 x) c.val) := by
    rw [← fiberCast_fiberCast R (Category.comp_id (Groupoid.inv (𝟙 x))) (by simp), hu]
  rw [hcast, VBG.inv_core c, neg_sub]

/-- Inversion sends right core translation to negated left core translation. -/
@[simp] theorem inv_rCoreTrans {x y : M} (g : x ⟶ y) (c : VBG.core y) :
    VBG.inv g (VBG.rCoreTrans g c) = -VBG.lCoreTrans (Groupoid.inv g) c := by
  rw [rCoreTrans_def, lCoreTrans_def, neg_neg, VBG.inv_fiberCast]
  have hinv : VBG.inv (g ≫ 𝟙 y) (VBG.comp (0 : V g) c.val (by simp)) =
      fiberCast R (by simp)
        (VBG.comp (VBG.inv (𝟙 y) c.val) (0 : V (Groupoid.inv g)) (by simp)) := by
    simpa using (eq_fiberCast_iff R (by simp) _ _).mpr
      (VBG.inv_comp (g := g) (h := 𝟙 y) (v := (0 : V g)) (w := c.val) (by simp))
  rw [hinv, fiberCast_fiberCast]

/-- Inversion sends left core translation to negated right core translation. -/
@[simp] theorem inv_lCoreTrans {x y : M} (g : x ⟶ y) (c : VBG.core x) :
    VBG.inv g (VBG.lCoreTrans g c) = -VBG.rCoreTrans (Groupoid.inv g) c := by
  apply VBG.inv_injective (Groupoid.inv g)
  apply (fiberCast R (by simp : Groupoid.inv (Groupoid.inv g) = g)).injective
  rw [VBG.inv_inv, map_neg, VBG.inv_rCoreTrans, neg_neg, VBG.fiberCast_lCoreTrans]

/-- Zero-arrow cancellation on source-kernel vectors: `0_{g₁} ≫ (0_{g₂} ≫ v) = v` when
`g₁ ≫ g₂ = 𝟙 _` and `src h v = 0`. -/
theorem comp_zero_comp_of_src_eq_zero {x y z : M} {g₁ : x ⟶ y} {g₂ : y ⟶ x} {h : x ⟶ z}
    (hg : g₁ ≫ g₂ = 𝟙 x) {v : V h} (hv : VBG.src h v = 0) :
    fiberCast R (by rw [← Category.assoc, hg, Category.id_comp])
      (VBG.comp (0 : V g₁) (VBG.comp (0 : V g₂) v (by simp [hv])) (by simp)) = v := by
  rw [← VBG.comp_assoc (by simp) (by simp [hv]), VBG.comp_congr (VBG.comp_zero g₁ g₂) rfl,
    fiberCast_fiberCast]
  have h0 : (0 : V (g₁ ≫ g₂)) = fiberCast R hg.symm (VBG.unit x (VBG.src h v)) := by simp [hv]
  rw [VBG.comp_congr h0 rfl, VBG.comp_fiberCast_left, fiberCast_fiberCast]
  exact VBG.comp_unit_left v

/-- Linear equivalence `core y ≃ₗ[R] ker (src g)` induced by right core translation. -/
def coreEquivKerSrc {x y : M} (g : x ⟶ y) : VBG.core y ≃ₗ[R] LinearMap.ker (VBG.src g) where
  toFun c := ⟨VBG.rCoreTrans g c, VBG.src_rCoreTrans g c⟩
  map_add' c₁ c₂ := by ext; exact (VBG.rCoreTrans g).map_add c₁ c₂
  map_smul' r c := by ext; exact (VBG.rCoreTrans g).map_smul r c
  invFun v :=
    ⟨fiberCast R (Groupoid.inv_comp g) (VBG.comp (0 : V (Groupoid.inv g)) v.val (by simp)), by simp⟩
  left_inv c := by
    ext; simp only [rCoreTrans_def]
    rw [VBG.comp_fiberCast_right, fiberCast_fiberCast]
    exact VBG.comp_zero_comp_of_src_eq_zero (Groupoid.inv_comp g) c.property
  right_inv v := by
    ext; simp only [rCoreTrans_def]
    rw [VBG.comp_fiberCast_right, fiberCast_fiberCast]
    exact VBG.comp_zero_comp_of_src_eq_zero (Groupoid.comp_inv g) v.property

@[simp] theorem coreEquivKerSrc_apply {x y : M} (g : x ⟶ y) (c : VBG.core y) :
    (VBG.coreEquivKerSrc g c : V g) = VBG.rCoreTrans g c := rfl

@[simp] theorem coreEquivKerSrc_symm_apply {x y : M} (g : x ⟶ y) (v : LinearMap.ker (VBG.src g)) :
    ((VBG.coreEquivKerSrc g).symm v : V (𝟙 y)) =
      fiberCast R (Groupoid.inv_comp g) (VBG.comp (0 : V (Groupoid.inv g)) v.val (by simp)) := rfl

/-- Linear equivalence `core x ≃ₗ[R] ker (tgt g)` induced by left core translation. -/
def coreEquivKerTgt {x y : M} (g : x ⟶ y) : VBG.core x ≃ₗ[R] LinearMap.ker (VBG.tgt g) where
  toFun c := ⟨VBG.lCoreTrans g c, VBG.tgt_lCoreTrans g c⟩
  map_add' c₁ c₂ := by ext; exact (VBG.lCoreTrans g).map_add c₁ c₂
  map_smul' r c := by ext; exact (VBG.lCoreTrans g).map_smul r c
  invFun v := -(VBG.coreEquivKerSrc (Groupoid.inv g)).symm ⟨VBG.inv g v.val, by simp⟩
  left_inv c := by
    have hinv : (⟨VBG.inv g (VBG.lCoreTrans g c), by simp⟩ :
        LinearMap.ker (VBG.src (Groupoid.inv g))) = -(VBG.coreEquivKerSrc (Groupoid.inv g) c) :=
      Subtype.ext (by simp)
    change -(VBG.coreEquivKerSrc (Groupoid.inv g)).symm
      ⟨VBG.inv g (VBG.lCoreTrans g c), by simp⟩ = c
    rw [hinv, map_neg, LinearEquiv.symm_apply_apply, neg_neg]
  right_inv v := by
    ext
    set c := (VBG.coreEquivKerSrc (Groupoid.inv g)).symm ⟨VBG.inv g v.val, by simp⟩
    have hc : VBG.rCoreTrans (Groupoid.inv g) c = VBG.inv g v.val :=
      congrArg Subtype.val
        ((VBG.coreEquivKerSrc (Groupoid.inv g)).apply_symm_apply ⟨VBG.inv g v.val, by simp⟩)
    apply VBG.inv_injective g
    change VBG.inv g (VBG.lCoreTrans g (-c)) = VBG.inv g v.val
    rw [map_neg, map_neg, VBG.inv_lCoreTrans, neg_neg, hc]

@[simp] theorem coreEquivKerTgt_apply {x y : M} (g : x ⟶ y) (c : VBG.core x) :
    (VBG.coreEquivKerTgt g c : V g) = VBG.lCoreTrans g c := rfl

/-! ### Multiplicative sections and the core differential -/

/-- A multiplicative section of a VB-groupoid `VBG`: a section of the arrow bundle covering a base
section `base` and commuting with source, target, and composition. -/
structure MultSection where
  /-- Arrow-bundle component `g ↦ λ(g) ∈ V g`. -/
  toFun : ∀ {x y : M} (g : x ⟶ y), V g
  /-- Base-bundle component `x ↦ e(x) ∈ E x`. -/
  base : ∀ x : M, E x
  /-- Source compatibility: `src g (λ(g)) = e(x)`. -/
  src_eq : ∀ {x y : M} (g : x ⟶ y), VBG.src g (toFun g) = base x
  /-- Target compatibility: `tgt g (λ(g)) = e(y)`. -/
  tgt_eq : ∀ {x y : M} (g : x ⟶ y), VBG.tgt g (toFun g) = base y
  /-- Multiplicativity: `λ(g) ≫ λ(h) = λ(g ≫ h)`. -/
  comp_eq : ∀ {x y z : M} (g : x ⟶ y) (h : y ⟶ z),
    VBG.comp (toFun g) (toFun h) (by rw [tgt_eq, src_eq]) = toFun (g ≫ h)

namespace MultSection

variable {VBG}

/-- Two multiplicative sections are equal if their arrow components agree. -/
@[ext] theorem ext {s₁ s₂ : VBG.MultSection}
    (h : ∀ {x y : M} (g : x ⟶ y), s₁.toFun g = s₂.toFun g) : s₁ = s₂ := by
  have hbase : s₁.base = s₂.base := by
    funext x; rw [← s₁.src_eq (𝟙 x), h (𝟙 x), s₂.src_eq (𝟙 x)]
  cases s₁; cases s₂
  simp only [mk.injEq]
  exact ⟨by funext x y g; exact h g, hbase⟩

/-- Fiber transport of a multiplicative section along an arrow equality `g₁ = g₂`. -/
@[simp] theorem fiberCast_toFun (s : VBG.MultSection) {x y : M} {g₁ g₂ : x ⟶ y} (h : g₁ = g₂) :
    fiberCast R h (s.toFun g₁) = s.toFun g₂ := by subst h; rfl

/-- Unit compatibility of a multiplicative section (derived from multiplicativity). -/
@[simp] theorem unit_eq (s : VBG.MultSection) (x : M) : s.toFun (𝟙 x) = VBG.unit x (s.base x) := by
  apply VBG.comp_right_cancel (w := s.toFun (𝟙 x))
    (h₁ := by rw [s.tgt_eq, s.src_eq]) (h₂ := by rw [VBG.tgt_unit, s.src_eq])
  rw [s.comp_eq]
  have hu : VBG.comp (VBG.unit x (VBG.src (𝟙 x) (s.toFun (𝟙 x)))) (s.toFun (𝟙 x)) (by simp) =
      fiberCast R (Category.id_comp (𝟙 x)).symm (s.toFun (𝟙 x)) :=
    (fiberCast_eq_iff R (Category.id_comp (𝟙 x)) _ _).mp (VBG.comp_unit_left (s.toFun (𝟙 x)))
  rw [VBG.comp_congr (congrArg (VBG.unit x) (s.src_eq (𝟙 x)).symm) rfl, hu, s.fiberCast_toFun]

/-- Inversion compatibility of a multiplicative section (derived from multiplicativity). -/
@[simp] theorem inv_eq (s : VBG.MultSection) {x y : M} (g : x ⟶ y) :
    VBG.inv g (s.toFun g) = s.toFun (Groupoid.inv g) := by
  symm
  apply VBG.eq_inv_of_comp_eq_unit_right (v := s.toFun g) (hvw := by rw [s.tgt_eq, s.src_eq])
  rw [s.comp_eq, s.fiberCast_toFun, s.src_eq, s.unit_eq]

/-- Pointwise zero multiplicative section. -/
instance : Zero VBG.MultSection :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ map_zero _, fun _ ↦ map_zero _, fun g h ↦ VBG.comp_zero g h⟩⟩

/-- Pointwise addition of multiplicative sections. -/
instance : Add VBG.MultSection :=
  ⟨fun s₁ s₂ ↦ ⟨fun g ↦ s₁.toFun g + s₂.toFun g, fun x ↦ s₁.base x + s₂.base x,
    fun g ↦ by simp [s₁.src_eq, s₂.src_eq], fun g ↦ by simp [s₁.tgt_eq, s₂.tgt_eq], fun g h ↦ by
      rw [VBG.comp_add (by rw [s₁.tgt_eq, s₁.src_eq]) (by rw [s₂.tgt_eq, s₂.src_eq]),
        s₁.comp_eq, s₂.comp_eq]⟩⟩

/-- Pointwise negation of multiplicative sections. -/
instance : Neg VBG.MultSection :=
  ⟨fun s ↦ ⟨fun g ↦ -s.toFun g, fun x ↦ -s.base x, fun g ↦ by simp [s.src_eq],
    fun g ↦ by simp [s.tgt_eq],
    fun g h ↦ by rw [VBG.comp_neg (by rw [s.tgt_eq, s.src_eq]), s.comp_eq]⟩⟩

/-- Pointwise subtraction of multiplicative sections. -/
instance : Sub VBG.MultSection :=
  ⟨fun s₁ s₂ ↦ ⟨fun g ↦ s₁.toFun g - s₂.toFun g, fun x ↦ s₁.base x - s₂.base x,
    fun g ↦ by simp [s₁.src_eq, s₂.src_eq], fun g ↦ by simp [s₁.tgt_eq, s₂.tgt_eq], fun g h ↦ by
      rw [VBG.comp_sub (by rw [s₁.tgt_eq, s₁.src_eq]) (by rw [s₂.tgt_eq, s₂.src_eq]),
        s₁.comp_eq, s₂.comp_eq]⟩⟩

/-- Pointwise scalar multiplication of multiplicative sections. -/
instance : SMul R VBG.MultSection :=
  ⟨fun r s ↦ ⟨fun g ↦ r • s.toFun g, fun x ↦ r • s.base x, fun g ↦ by simp [s.src_eq],
    fun g ↦ by simp [s.tgt_eq],
    fun g h ↦ by rw [VBG.comp_smul r (by rw [s.tgt_eq, s.src_eq]), s.comp_eq]⟩⟩

@[simp] theorem zero_toFun {x y : M} (g : x ⟶ y) : (0 : VBG.MultSection).toFun g = 0 := rfl

@[simp] theorem zero_base (x : M) : (0 : VBG.MultSection).base x = 0 := rfl

@[simp] theorem add_toFun (s₁ s₂ : VBG.MultSection) {x y : M} (g : x ⟶ y) :
    (s₁ + s₂).toFun g = s₁.toFun g + s₂.toFun g := rfl

@[simp] theorem add_base (s₁ s₂ : VBG.MultSection) (x : M) :
    (s₁ + s₂).base x = s₁.base x + s₂.base x := rfl

@[simp] theorem neg_toFun (s : VBG.MultSection) {x y : M} (g : x ⟶ y) :
    (-s).toFun g = -s.toFun g := rfl

@[simp] theorem neg_base (s : VBG.MultSection) (x : M) : (-s).base x = -s.base x := rfl

@[simp] theorem sub_toFun (s₁ s₂ : VBG.MultSection) {x y : M} (g : x ⟶ y) :
    (s₁ - s₂).toFun g = s₁.toFun g - s₂.toFun g := rfl

@[simp] theorem sub_base (s₁ s₂ : VBG.MultSection) (x : M) :
    (s₁ - s₂).base x = s₁.base x - s₂.base x := rfl

@[simp] theorem smul_toFun (r : R) (s : VBG.MultSection) {x y : M} (g : x ⟶ y) :
    (r • s).toFun g = r • s.toFun g := rfl

@[simp] theorem smul_base (r : R) (s : VBG.MultSection) (x : M) :
    (r • s).base x = r • s.base x := rfl

/-- Pointwise abelian group structure on multiplicative sections. -/
instance : AddCommGroup VBG.MultSection where
  add_assoc _ _ _ := by ext g; exact add_assoc _ _ _
  zero_add _ := by ext g; exact zero_add _
  add_zero _ := by ext g; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext g; exact neg_add_cancel _
  add_comm _ _ := by ext g; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext g; exact sub_eq_add_neg _ _

/-- Pointwise `R`-module structure on multiplicative sections. -/
instance : Module R VBG.MultSection where
  one_smul _ := by ext g; exact one_smul R _
  mul_smul _ _ _ := by ext g; exact mul_smul _ _ _
  smul_zero _ := by ext g; exact smul_zero _
  smul_add _ _ _ := by ext g; exact smul_add _ _ _
  add_smul _ _ _ := by ext g; exact add_smul _ _ _
  zero_smul _ := by ext g; exact zero_smul R _

end MultSection

/-- The core differential `δ : (∀ x, core x) →ₗ[R] MultSection`, sending a core section `c` to
the multiplicative section `g ↦ c^r(g) - c^l(g)` covering `x ↦ ∂_x(c x)`. -/
def coreDiff : (∀ x : M, VBG.core x) →ₗ[R] VBG.MultSection where
  toFun c :=
    { toFun := fun {x y} g ↦ VBG.rCoreTrans g (c y) - VBG.lCoreTrans g (c x)
      base := fun x ↦ VBG.coreAnchor x (c x)
      src_eq := fun _ ↦ by simp
      tgt_eq := fun _ ↦ by simp
      comp_eq := fun {x y z} g h ↦ by
        set a := VBG.rCoreTrans g (c y); set b := -VBG.lCoreTrans g (c x)
        set a' := VBG.rCoreTrans h (c z); set b' := -VBG.lCoreTrans h (c y)
        have hab' : VBG.comp a b' (by simp [a, b']) = 0 := by
          have ha_eq : a = fiberCast R (Category.comp_id g) (VBG.comp 0 (c y).val (by simp)) := rfl
          have hb' : b' = fiberCast R (by simp)
              (VBG.comp (VBG.inv (𝟙 y) (c y).val) (0 : V h) (by simp)) := by
                simp [b', lCoreTrans_def]
          rw [VBG.comp_congr ha_eq hb', VBG.comp_fiberCast_left, VBG.comp_fiberCast_right,
            fiberCast_fiberCast]
          have hinv : VBG.comp (c y).val (VBG.inv (𝟙 y) (c y).val) (by simp) = 0 := by
            have hci := VBG.comp_inv_right (c y).val; rw [(c y).property, map_zero] at hci
            exact (fiberCast R (Groupoid.comp_inv (𝟙 y))).injective (by simpa using hci)
          have hmid : VBG.comp (c y).val
              (VBG.comp (VBG.inv (𝟙 y) (c y).val) (0 : V h) (by simp)) (by simp) = 0 := by
            rw [← VBG.comp_assoc (by simp) (by simp), VBG.comp_congr hinv rfl,
              VBG.comp_zero, map_zero]
          have hzero : VBG.comp (VBG.comp (0 : V g) (c y).val (by simp))
              (VBG.comp (VBG.inv (𝟙 y) (c y).val) (0 : V h) (by simp)) (by simp) = 0 := by
            apply (fiberCast R (Category.assoc g (𝟙 y) (Groupoid.inv (𝟙 y) ≫ h))).injective
            rw [VBG.comp_assoc (by simp) (by simp), VBG.comp_congr rfl hmid,
              VBG.comp_zero, map_zero]
          rw [hzero, map_zero]
        have hr : VBG.rCoreTrans (g ≫ h) (c z) = VBG.comp (0 : V g) a' (by simp [a']) := by
          have ha'_eq : a' = fiberCast R (Category.comp_id h) (VBG.comp 0 (c z).val (by simp)) :=
            rfl
          rw [rCoreTrans_def, VBG.comp_congr rfl ha'_eq, VBG.comp_fiberCast_right,
            ← VBG.comp_assoc (by simp) (by simp), VBG.comp_congr (VBG.comp_zero g h) rfl,
            fiberCast_fiberCast]
        have hl : -VBG.lCoreTrans (g ≫ h) (c x) = VBG.comp b (0 : V h) (by simp [b]) := by
          have hb : b = fiberCast R (by simp)
              (VBG.comp (VBG.inv (𝟙 x) (c x).val) (0 : V g) (by simp)) := by
                simp [b, lCoreTrans_def]
          rw [lCoreTrans_def, neg_neg, VBG.comp_congr hb rfl, VBG.comp_fiberCast_left]
          have ha := VBG.comp_assoc (u := VBG.inv (𝟙 x) (c x).val) (v := (0 : V g)) (t := (0 : V h))
            (by simp) (by simp)
          rw [VBG.comp_congr rfl (VBG.comp_zero g h)] at ha
          rw [(fiberCast_eq_iff R (Category.assoc (Groupoid.inv (𝟙 x)) g h) _ _).mp ha,
            fiberCast_fiberCast]
        have hba' : VBG.comp b a' (by simp [b, a']) =
            VBG.rCoreTrans (g ≫ h) (c z) - VBG.lCoreTrans (g ≫ h) (c x) := by
          rw [sub_eq_add_neg, hr, hl]
          simpa using VBG.comp_add (v₁ := (0 : V g)) (v₂ := b) (w₁ := a') (w₂ := (0 : V h))
            (by simp [a']) (by simp [b])
        have hsplit := VBG.comp_add (v₁ := a) (v₂ := b) (w₁ := b') (w₂ := a')
          (by simp [a, b']) (by simp [b, a'])
        rw [hab', zero_add, hba'] at hsplit
        simpa [a, b, a', b', sub_eq_add_neg, add_comm b' a'] using hsplit }
  map_add' _ _ := by ext x y g; simp [add_sub_add_comm]
  map_smul' _ _ := by ext x y g; simp [smul_sub]

@[simp] theorem coreDiff_toFun (c : ∀ x : M, VBG.core x) {x y : M} (g : x ⟶ y) :
    (VBG.coreDiff c).toFun g = VBG.rCoreTrans g (c y) - VBG.lCoreTrans g (c x) := rfl

@[simp] theorem coreDiff_base (c : ∀ x : M, VBG.core x) (x : M) :
    (VBG.coreDiff c).base x = VBG.coreAnchor x (c x) := rfl

/-- If the core-anchor map is fiberwise injective, then the core differential `δ` is injective. -/
theorem coreDiff_injective_of_coreAnchor_injective
    (h : ∀ x : M, Function.Injective (VBG.coreAnchor x)) :
    Function.Injective VBG.coreDiff := fun _ _ heq ↦ by
  funext x; exact h x (by simpa using congrArg (fun s : VBG.MultSection ↦ s.base x) heq)

end BasicTheory

/-! ### Canonical VB-groupoid constructors -/

section Action
variable {R : Type*} [CommRing R] {M : Type u} [Groupoid.{v} M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]

/-- The `R`-submodule of `G`-invariant sections for a groupoid representation `ρ`. -/
def invariantSections (ρ : ∀ {x y : M}, (x ⟶ y) → E x ≃ₗ[R] E y) :
    Submodule R (∀ x : M, E x) where
  carrier := { e | ∀ {x y : M} (g : x ⟶ y), ρ g (e x) = e y }
  add_mem' {_ _} ha hb {_ _} g := by simp [ha g, hb g]
  zero_mem' {_ _} g := map_zero (ρ g)
  smul_mem' _ _ ha {_ _} g := by simp [ha g]

@[simp] theorem mem_invariantSections_iff (ρ : ∀ {x y : M}, (x ⟶ y) → E x ≃ₗ[R] E y)
    (e : ∀ x : M, E x) :
    e ∈ invariantSections ρ ↔ ∀ {x y : M} (g : x ⟶ y), ρ g (e x) = e y := Iff.rfl

section ActionDefs
variable (ρ : ∀ {x y : M}, (x ⟶ y) → E x ≃ₗ[R] E y)
  (ρ_id : ∀ x : M, ρ (𝟙 x) = LinearEquiv.refl R (E x))
  (ρ_comp : ∀ {x y z : M} (g : x ⟶ y) (h : y ⟶ z) (e : E x), ρ (g ≫ h) e = ρ h (ρ g e))

/-- The action VB-groupoid `G ⋉ E ⇉ E` associated with a groupoid representation `ρ`. -/
def action : VBGroupoid R M E (fun {x _} _ ↦ E x) where
  src _ := LinearMap.id; tgt g := (ρ g).toLinearMap; src_surjective _ := Function.surjective_id
  unit _ := LinearMap.id; inv g := (ρ g).toLinearMap; comp v _ _ := v
  comp_add _ _ := rfl; comp_smul _ _ := rfl; src_unit _ _ := rfl
  tgt_unit x e := by simp [ρ_id x]
  src_comp _ := rfl
  tgt_comp {x y z} {g h} {v w} hvw := by
    have hw : ρ g v = w := hvw; change ρ (g ≫ h) v = ρ h w; rw [ρ_comp, hw]
  comp_unit_left v := fiberCast_const R (Category.id_comp _) v
  comp_unit_right v := fiberCast_const R (Category.comp_id _) v
  comp_assoc _ _ := fiberCast_const R (Category.assoc _ _ _) _
  src_inv _ _ := rfl
  tgt_inv g v := by change ρ (Groupoid.inv g) (ρ g v) = v; simp [← ρ_comp, ρ_id]
  comp_inv_right v := fiberCast_const R (Groupoid.comp_inv _) v
  comp_inv_left v := fiberCast_const R (Groupoid.inv_comp _) _

/-- Every action VB-groupoid has trivial core. -/
@[simp] theorem action_core_eq_bot (x : M) : (VBGroupoid.action ρ ρ_id ρ_comp).core x = ⊥ := by
  ext _; rfl

/-- Every action VB-groupoid has injective core-anchor map. -/
theorem action_coreAnchor_injective (x : M) :
    Function.Injective ((VBGroupoid.action ρ ρ_id ρ_comp).coreAnchor x) := fun c₁ c₂ _ ↦ by
  ext; exact c₁.property.trans c₂.property.symm

/-- Multiplicative sections of an action VB-groupoid are linearly equivalent to `G`-invariant
sections of the representation `ρ`. -/
def actionMultSectionEquiv :
    (VBGroupoid.action ρ ρ_id ρ_comp).MultSection ≃ₗ[R] invariantSections ρ where
  toFun s :=
    ⟨s.base, fun g ↦ by
      have hsrc : s.toFun g = s.base _ := s.src_eq g
      have htgt : ρ g (s.toFun g) = s.base _ := s.tgt_eq g
      rw [← hsrc, htgt]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun e := ⟨fun {x _} _ ↦ e.val x, e.val, fun _ ↦ rfl, fun g ↦ e.property g, fun _ _ ↦ rfl⟩
  left_inv s := by ext x y g; exact (s.src_eq g).symm
  right_inv _ := rfl

end ActionDefs
end Action
end VBGroupoid

/-! ### Pair groupoid and pair VB-groupoid -/

/-- The pair (indiscrete) groupoid on a type `M`, having a unique morphism between any two
objects. -/
structure PairGroupoid (M : Type u) where
  /-- The underlying point of `M`. -/
  val : M

/-- Canonical groupoid structure on `PairGroupoid M` with a unique arrow between any two objects. -/
instance PairGroupoid.instGroupoid (M : Type u) : Groupoid.{0} (PairGroupoid M) where
  Hom _ _ := PUnit; id _ := PUnit.unit; comp _ _ := PUnit.unit; inv _ := PUnit.unit

namespace VBGroupoid

section Pair
variable (R : Type*) [CommRing R] {M : Type u}
  (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]

/-- The pair VB-groupoid `(E × E ⇉ E; PairGroupoid M)` with fiber `E x × E y` over the unique
arrow `x ⟶ y`. -/
def pair :
    VBGroupoid R (PairGroupoid M) (fun x ↦ E x.val) (fun {x y} _ ↦ E x.val × E y.val) where
  src _ := LinearMap.fst R _ _; tgt _ := LinearMap.snd R _ _
  src_surjective _ e := ⟨(e, 0), rfl⟩
  unit _ := LinearMap.prod LinearMap.id LinearMap.id
  inv _ := LinearMap.prod (LinearMap.snd R _ _) (LinearMap.fst R _ _)
  comp v w _ := (v.1, w.2)
  comp_add _ _ := rfl; comp_smul _ _ := rfl; src_unit _ _ := rfl; tgt_unit _ _ := rfl
  src_comp _ := rfl; tgt_comp _ := rfl; comp_unit_left _ := rfl; comp_unit_right _ := rfl
  comp_assoc _ _ := rfl; src_inv _ _ := rfl; tgt_inv _ _ := rfl
  comp_inv_right _ := rfl; comp_inv_left _ := rfl

/-- The core of the pair VB-groupoid at `x` is canonically linearly equivalent to `E x.val`. -/
def pairCoreEquiv (x : PairGroupoid M) : (VBGroupoid.pair R E).core x ≃ₗ[R] E x.val where
  toFun c := c.val.2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun e :=
    ⟨(0, e), rfl⟩; left_inv c := Subtype.ext (Prod.ext c.property.symm rfl); right_inv _ :=
    rfl

@[simp] theorem pairCoreEquiv_apply (x : PairGroupoid M) (c : (VBGroupoid.pair R E).core x) :
    VBGroupoid.pairCoreEquiv R E x c = c.val.2 := rfl

@[simp] theorem pairCoreEquiv_symm_apply (x : PairGroupoid M) (e : E x.val) :
    ((VBGroupoid.pairCoreEquiv R E x).symm e : E x.val × E x.val) = (0, e) := rfl

/-- The core-anchor of the pair VB-groupoid is fiberwise bijective. -/
theorem pair_coreAnchor_bijective (x : PairGroupoid M) :
    Function.Bijective ((VBGroupoid.pair R E).coreAnchor x) :=
  (VBGroupoid.pairCoreEquiv R E x).bijective

end Pair

/-! ### Direct sum (product) VB-groupoid -/

section Prod
variable {R : Type*} [CommRing R] {M : Type u} [Groupoid.{v} M]
  {E₁ E₂ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module R (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module R (E₂ x)]
  {V₁ V₂ : ∀ {x y : M}, (x ⟶ y) → Type*}
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₁ g)] [∀ {x y} (g : x ⟶ y), Module R (V₁ g)]
  [∀ {x y} (g : x ⟶ y), AddCommGroup (V₂ g)] [∀ {x y} (g : x ⟶ y), Module R (V₂ g)]

/-- Direct sum (fiberwise product) of two VB-groupoids over the same base groupoid `M`. -/
def prod (VBG₁ : VBGroupoid R M E₁ V₁) (VBG₂ : VBGroupoid R M E₂ V₂) :
    VBGroupoid R M (fun x ↦ E₁ x × E₂ x) (fun g ↦ V₁ g × V₂ g) where
  src g := LinearMap.prodMap (VBG₁.src g) (VBG₂.src g)
  tgt g := LinearMap.prodMap (VBG₁.tgt g) (VBG₂.tgt g)
  src_surjective g e := by
    obtain ⟨v₁, hv₁⟩ := VBG₁.src_surjective g e.1; obtain ⟨v₂, hv₂⟩ := VBG₂.src_surjective g e.2
    exact ⟨(v₁, v₂), Prod.ext hv₁ hv₂⟩
  unit x := LinearMap.prodMap (VBG₁.unit x) (VBG₂.unit x)
  inv g := LinearMap.prodMap (VBG₁.inv g) (VBG₂.inv g)
  comp v w hvw :=
    (VBG₁.comp v.1 w.1 (congrArg Prod.fst hvw), VBG₂.comp v.2 w.2 (congrArg Prod.snd hvw))
  comp_add _ _ := Prod.ext (VBG₁.comp_add _ _) (VBG₂.comp_add _ _)
  comp_smul r _ := Prod.ext (VBG₁.comp_smul r _) (VBG₂.comp_smul r _)
  src_unit x e := Prod.ext (VBG₁.src_unit x e.1) (VBG₂.src_unit x e.2)
  tgt_unit x e := Prod.ext (VBG₁.tgt_unit x e.1) (VBG₂.tgt_unit x e.2)
  src_comp _ := Prod.ext (VBG₁.src_comp _) (VBG₂.src_comp _)
  tgt_comp _ := Prod.ext (VBG₁.tgt_comp _) (VBG₂.tgt_comp _)
  comp_unit_left v := by simp [fiberCast_prod, VBG₁.comp_unit_left, VBG₂.comp_unit_left]
  comp_unit_right v := by simp [fiberCast_prod, VBG₁.comp_unit_right, VBG₂.comp_unit_right]
  comp_assoc _ _ := by
    rw [fiberCast_prod]; exact Prod.ext (VBG₁.comp_assoc _ _) (VBG₂.comp_assoc _ _)
  src_inv g v := Prod.ext (VBG₁.src_inv g v.1) (VBG₂.src_inv g v.2)
  tgt_inv g v := Prod.ext (VBG₁.tgt_inv g v.1) (VBG₂.tgt_inv g v.2)
  comp_inv_right v := by simp [fiberCast_prod, VBG₁.comp_inv_right, VBG₂.comp_inv_right]
  comp_inv_left v := by simp [fiberCast_prod, VBG₁.comp_inv_left, VBG₂.comp_inv_left]

/-- The core of a direct-sum VB-groupoid is canonically equivalent to the product of the cores. -/
def prodCoreEquiv (VBG₁ : VBGroupoid R M E₁ V₁) (VBG₂ : VBGroupoid R M E₂ V₂) (x : M) :
    (VBG₁.prod VBG₂).core x ≃ₗ[R] VBG₁.core x × VBG₂.core x where
  toFun c := (⟨c.val.1, (Prod.ext_iff.mp c.property).1⟩, ⟨c.val.2, (Prod.ext_iff.mp c.property).2⟩)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun p := ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
  left_inv _ := rfl; right_inv _ := rfl

end Prod

/-! ### Totally-core VB-groupoid and non-vacuity witnesses -/

section TotallyCore

/-- A totally-core VB-groupoid over `PairGroupoid M` with zero base bundle `PUnit` and constant
arrow fiber `K`, where composition is addition and inversion is negation. -/
def ofCore (R : Type*) [CommRing R] (M : Type u) (K : Type*) [AddCommGroup K] [Module R K] :
    VBGroupoid R (PairGroupoid M) (fun _ ↦ PUnit) (fun _ ↦ K) where
  src _ := 0; tgt _ := 0; src_surjective _ _ := ⟨0, Subsingleton.elim _ _⟩
  unit _ := 0; inv _ := -LinearMap.id; comp v w _ := v + w
  comp_add _ _ := add_add_add_comm _ _ _ _; comp_smul r _ := (smul_add r _ _).symm
  src_unit _ _ := Subsingleton.elim _ _; tgt_unit _ _ := Subsingleton.elim _ _
  src_comp _ := Subsingleton.elim _ _; tgt_comp _ := Subsingleton.elim _ _
  comp_unit_left v := by change (0 : K) + v = v; exact zero_add v
  comp_unit_right v := by change v + (0 : K) = v; exact add_zero v
  comp_assoc _ _ := add_assoc _ _ _
  src_inv _ _ := Subsingleton.elim _ _; tgt_inv _ _ := Subsingleton.elim _ _
  comp_inv_right v := add_neg_cancel v; comp_inv_left v := neg_add_cancel v

/-- Non-vacuity witness: there exists a VB-groupoid over a nontrivial base groupoid with
nontrivial fibers whose core-anchor map is everywhere injective. -/
theorem exists_coreAnchor_injective_witness :
    ∃ VBG : VBGroupoid ℤ (PairGroupoid Bool) (fun _ ↦ ℤ) (fun _ ↦ ℤ × ℤ),
      ∀ x : PairGroupoid Bool, Function.Injective (VBG.coreAnchor x) :=
  ⟨VBGroupoid.pair ℤ (fun (_ : Bool) ↦ ℤ),
    fun x ↦ (VBGroupoid.pair_coreAnchor_bijective ℤ (fun (_ : Bool) ↦ ℤ) x).1⟩

/-- Non-tautology witness: there exists a VB-groupoid over a nontrivial base groupoid with
nontrivial arrow fibers whose core-anchor map fails to be injective. -/
theorem exists_not_coreAnchor_injective_witness :
    ∃ VBG : VBGroupoid ℤ (PairGroupoid Bool) (fun _ ↦ PUnit) (fun _ ↦ ℤ),
      ¬∀ x : PairGroupoid Bool, Function.Injective (VBG.coreAnchor x) := by
  refine ⟨VBGroupoid.ofCore ℤ Bool ℤ, fun h ↦ ?_⟩
  have h01 := h ⟨true⟩ (a₁ := ⟨(0 : ℤ), rfl⟩) (a₂ := ⟨(1 : ℤ), rfl⟩) (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg Subtype.val h01)

end TotallyCore

end VBGroupoid
