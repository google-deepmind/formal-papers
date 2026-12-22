module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Degree-One Generalized Weyl Algebras

Bavula's degree-one generalized Weyl algebra $D(\sigma, a)$ over any commutative $R$-algebra $D$
with $\sigma : D \simeq_R D$ and $a \in D$: universal presentation, faithful $\mathbb{Z}$-graded
representation, normal-form $D$-bases, homogeneous multiplication, domain theorem, $a = 0$
sharpness, and first Weyl algebra realization over $R[X]$.

## Main declarations

- `PaperLib.RingTheory.IsGWATriple`, `PaperLib.RingTheory.GeneralizedWeylAlgebra`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.ι`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.x`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.y`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.lift`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.liftEquiv`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.adjoin_ι_x_y_eq_top`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.mapAlgEquiv`.
- `PaperLib.RingTheory.GeneralizedWeylAlgebra.genPow`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.faithfulRep`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.faithfulRep_injective`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.ι_injective`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.leftBasis`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.rightRepr`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.gradedPiece`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.isInternal_gradedPiece`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.mulFactor`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.genPow_mul_genPow`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.instGradedAlgebra`.
- `PaperLib.RingTheory.GeneralizedWeylAlgebra.isDomain`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.not_isDomain_zero`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.polynomialShiftSubOne`,
  `PaperLib.RingTheory.GeneralizedWeylAlgebra.y_mul_x_sub_x_mul_y_polynomialShiftSubOne`.

## References

- V. V. Bavula, *Filter dimension of algebras and modules, a simplicity criterion of generalized
  Weyl algebras*, Communications in Algebra (1996), DOI `10.1080/00927879608825683`.
- V. V. Bavula and D. A. Jordan, *Isomorphism problems and groups of automorphisms for
  generalized Weyl algebras*, Trans. Amer. Math. Soc. (2000), DOI `10.1090/s0002-9947-00-02678-7`.
- Y. A. Drozd, B. L. Guzner, and S. A. Ovsienko, *Weight Modules over Generalized Weyl
  Algebras*, Journal of Algebra (1996), DOI `10.1006/jabr.1996.0270`.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, AMS (2001),
  DOI `10.1090/gsm/030`.
- T. Y. Lam, *A First Course in Noncommutative Rings*, Springer (2001),
  DOI `10.1007/978-1-4419-8616-0`.
* Stéphane Launois, Isaac Oppong, *Is $A_1$ of type $B_2$*, arXiv:2411.15946 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open DirectSum

namespace PaperLib

namespace RingTheory

section GWATriple
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]

/-- Over `[CommRing R] [CommRing D] [Algebra R D]`, a *GWA triple* for `(σ, a)` in `A`
(`[Ring A] [Algebra R A]`) consists of `f : D →ₐ[R] A` and `u, v : A` satisfying $v u = f(a)$,
$u v = f(\sigma(a))$, $u f(d) = f(\sigma(d)) u$, and $v f(d) = f(\sigma^{-1}(d)) v$. -/
@[expose] def IsGWATriple (σ : D ≃ₐ[R] D) (a : D) {A : Type*} [Ring A] [Algebra R A]
    (f : D →ₐ[R] A) (u v : A) : Prop :=
  v * u = f a ∧ u * v = f (σ a) ∧
    (∀ d : D, u * f d = f (σ d) * u) ∧ (∀ d : D, v * f d = f (σ.symm d) * v)

/-- Definitional equality for `PaperLib.RingTheory.IsGWATriple`. -/
theorem isGWATriple_def (σ : D ≃ₐ[R] D) (a : D) {A : Type*} [Ring A] [Algebra R A]
    (f : D →ₐ[R] A) (u v : A) :
    IsGWATriple σ a f u v = (v * u = f a ∧ u * v = f (σ a) ∧
      (∀ d : D, u * f d = f (σ d) * u) ∧ (∀ d : D, v * f d = f (σ.symm d) * v)) := rfl

@[grind =] theorem isGWATriple_iff {σ : D ≃ₐ[R] D} {a : D} {A : Type*} [Ring A] [Algebra R A]
    {f : D →ₐ[R] A} {u v : A} :
    IsGWATriple σ a f u v ↔ v * u = f a ∧ u * v = f (σ a) ∧
      (∀ d : D, u * f d = f (σ d) * u) ∧ (∀ d : D, v * f d = f (σ.symm d) * v) := Iff.rfl

namespace IsGWATriple
variable {σ : D ≃ₐ[R] D} {a : D} {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {f : D →ₐ[R] A} {u v : A}

/-- First cross-relation $v u = f(a)$ of `(f, u, v)`. -/
theorem v_mul_u (h : IsGWATriple σ a f u v) : v * u = f a := h.1

/-- Second cross-relation $u v = f(\sigma(a))$ of `(f, u, v)`. -/
theorem u_mul_v (h : IsGWATriple σ a f u v) : u * v = f (σ a) := h.2.1

/-- Positive twist relation $u f(d) = f(\sigma(d)) u$ of `(f, u, v)`. -/
theorem u_mul_apply (h : IsGWATriple σ a f u v) (d : D) : u * f d = f (σ d) * u := h.2.2.1 d

/-- Negative twist relation $v f(d) = f(\sigma^{-1}(d)) v$ of `(f, u, v)`. -/
theorem v_mul_apply (h : IsGWATriple σ a f u v) (d : D) : v * f d = f (σ.symm d) * v := h.2.2.2 d

/-- Swapping `(u, v)` turns a GWA triple for `(σ, a)` into one for `(σ.symm, σ a)`. -/
theorem symm (h : IsGWATriple σ a f u v) : IsGWATriple σ.symm (σ a) f v u :=
  ⟨h.u_mul_v, by rw [AlgEquiv.symm_apply_apply]; exact h.v_mul_u, h.v_mul_apply, h.u_mul_apply⟩

/-- Power commutation $u^n f(d) = f(\sigma^n(d)) u^n$ ($n \in \mathbb{N}$). -/
theorem u_pow_mul_apply (h : IsGWATriple σ a f u v) (n : ℕ) (d : D) :
    u ^ n * f d = f ((σ ^ n) d) * u ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, h.u_mul_apply, mul_assoc, pow_succ' σ k,
      AlgEquiv.mul_apply, ← pow_succ' u k]

/-- Power commutation $v^n f(d) = f(\sigma^{-n}(d)) v^n$ ($n \in \mathbb{N}$). -/
theorem v_pow_mul_apply (h : IsGWATriple σ a f u v) (n : ℕ) (d : D) :
    v ^ n * f d = f ((σ ^ (-(n : ℤ))) d) * v ^ n := by
  have hpow : σ.symm ^ n = σ ^ (-(n : ℤ)) := by
    rw [← AlgEquiv.aut_inv, inv_pow, zpow_neg, zpow_natCast]
  simpa only [hpow] using h.symm.u_pow_mul_apply n d

/-- Any `R`-algebra homomorphism `g : A →ₐ[R] B` pushes a GWA triple forward to a GWA triple. -/
theorem comp (g : A →ₐ[R] B) (h : IsGWATriple σ a f u v) :
    IsGWATriple σ a (g.comp f) (g u) (g v) :=
  ⟨by simpa only [AlgHom.comp_apply, ← map_mul] using congrArg g h.v_mul_u,
    by simpa only [AlgHom.comp_apply, ← map_mul] using congrArg g h.u_mul_v,
    fun d ↦ by simpa only [AlgHom.comp_apply, ← map_mul] using congrArg g (h.u_mul_apply d),
    fun d ↦ by simpa only [AlgHom.comp_apply, ← map_mul] using congrArg g (h.v_mul_apply d)⟩

/-- Along an injective `g : A →ₐ[R] B`, `g` preserves and reflects GWA triples. -/
theorem comp_iff {g : A →ₐ[R] B} (hg : Function.Injective g) :
    IsGWATriple σ a (g.comp f) (g u) (g v) ↔ IsGWATriple σ a f u v :=
  ⟨fun h ↦ ⟨hg (by simpa only [map_mul, AlgHom.comp_apply] using h.v_mul_u),
      hg (by simpa only [map_mul, AlgHom.comp_apply] using h.u_mul_v),
      fun d ↦ hg (by simpa only [map_mul, AlgHom.comp_apply] using h.u_mul_apply d),
      fun d ↦ hg (by simpa only [map_mul, AlgHom.comp_apply] using h.v_mul_apply d)⟩,
    fun h ↦ h.comp g⟩
end IsGWATriple
end GWATriple
end RingTheory

section AlgEquivGWATriple
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]

@[grind =] theorem AlgEquiv.isGWATriple_comp_iff {σ : D ≃ₐ[R] D} {a : D} {A B : Type*}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) {f : D →ₐ[R] A} {u v : A} :
    RingTheory.IsGWATriple σ a (e.toAlgHom.comp f) (e u) (e v) ↔ RingTheory.IsGWATriple σ a f u v :=
  RingTheory.IsGWATriple.comp_iff e.injective
end AlgEquivGWATriple

namespace RingTheory

namespace GeneralizedWeylAlgebra
/-- Defining binary relation on `FreeAlgebra R (D ⊕ Bool)` presenting $D(\sigma, a)$. -/
inductive Rel (R : Type*) {D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    (σ : D ≃ₐ[R] D) (a : D) : FreeAlgebra R (D ⊕ Bool) → FreeAlgebra R (D ⊕ Bool) → Prop
  /-- Unitality $\widetilde{1_D} = 1$. -/
  | ι_one : Rel R σ a (FreeAlgebra.ι R (Sum.inl 1)) 1
  /-- Additivity $\widetilde{d_1 + d_2} = \widetilde{d_1} + \widetilde{d_2}$. -/
  | ι_add (d₁ d₂ : D) : Rel R σ a (FreeAlgebra.ι R (Sum.inl (d₁ + d₂)))
      (FreeAlgebra.ι R (Sum.inl d₁) + FreeAlgebra.ι R (Sum.inl d₂))
  /-- Multiplicativity $\widetilde{d_1 d_2} = \widetilde{d_1}\widetilde{d_2}$. -/
  | ι_mul (d₁ d₂ : D) : Rel R σ a (FreeAlgebra.ι R (Sum.inl (d₁ * d₂)))
      (FreeAlgebra.ι R (Sum.inl d₁) * FreeAlgebra.ι R (Sum.inl d₂))
  /-- $R$-linearity $\widetilde{\eta_D(r)} = \eta(r)$. -/
  | ι_algebraMap (r : R) : Rel R σ a (FreeAlgebra.ι R (Sum.inl (algebraMap R D r)))
      (algebraMap R (FreeAlgebra R (D ⊕ Bool)) r)
  /-- First Bavula cross-relation $\widetilde{y}\widetilde{x} = \widetilde{a}$. -/
  | y_mul_x : Rel R σ a (FreeAlgebra.ι R (Sum.inr true) * FreeAlgebra.ι R (Sum.inr false))
      (FreeAlgebra.ι R (Sum.inl a))
  /-- Second Bavula cross-relation $\widetilde{x}\widetilde{y} = \widetilde{\sigma(a)}$. -/
  | x_mul_y : Rel R σ a (FreeAlgebra.ι R (Sum.inr false) * FreeAlgebra.ι R (Sum.inr true))
      (FreeAlgebra.ι R (Sum.inl (σ a)))
  /-- Positive Bavula twist $\widetilde{x}\widetilde{d} = \widetilde{\sigma(d)}\widetilde{x}$. -/
  | x_mul_ι (d : D) : Rel R σ a (FreeAlgebra.ι R (Sum.inr false) * FreeAlgebra.ι R (Sum.inl d))
      (FreeAlgebra.ι R (Sum.inl (σ d)) * FreeAlgebra.ι R (Sum.inr false))
  /-- Negative Bavula twist $\widetilde{y}\widetilde{d} =
  \widetilde{\sigma^{-1}(d)}\widetilde{y}$. -/
  | y_mul_ι (d : D) : Rel R σ a (FreeAlgebra.ι R (Sum.inr true) * FreeAlgebra.ι R (Sum.inl d))
      (FreeAlgebra.ι R (Sum.inl (σ.symm d)) * FreeAlgebra.ι R (Sum.inr true))
end GeneralizedWeylAlgebra

/-- Bavula's degree-one generalized Weyl algebra $D(\sigma, a)$ over `[CommRing R] [CommRing D]
[Algebra R D]` associated to `σ : D ≃ₐ[R] D` and `a : D`, presented via `RingQuot`. -/
@[expose] def GeneralizedWeylAlgebra (R : Type*) {D : Type*} [CommRing R] [CommRing D] [Algebra R D]
    (σ : D ≃ₐ[R] D) (a : D) : Type _ :=
  RingQuot (GeneralizedWeylAlgebra.Rel R σ a)

namespace GeneralizedWeylAlgebra

section Presentation
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]

variable (R) in
/-- Associative unital ring structure on `GeneralizedWeylAlgebra R σ a` from `RingQuot`. -/
instance instRing (σ : D ≃ₐ[R] D) (a : D) : Ring (GeneralizedWeylAlgebra R σ a) :=
  inferInstanceAs (Ring (RingQuot (Rel R σ a)))

variable (R) in
/-- Default `0` inhabitant on `GeneralizedWeylAlgebra R σ a` from `RingQuot`. -/
instance instInhabited (σ : D ≃ₐ[R] D) (a : D) : Inhabited (GeneralizedWeylAlgebra R σ a) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R σ a)))

variable (R) in
/-- Canonical central `R`-algebra structure on `GeneralizedWeylAlgebra R σ a` from `RingQuot`. -/
instance instAlgebra (σ : D ≃ₐ[R] D) (a : D) : Algebra R (GeneralizedWeylAlgebra R σ a) :=
  inferInstanceAs (Algebra R (RingQuot (Rel R σ a)))

/-- Canonical `R`-algebra homomorphism $\iota_D : D \to D(\sigma, a)$ embedding `D`. -/
@[expose] def ι (σ : D ≃ₐ[R] D) (a : D) : D →ₐ[R] GeneralizedWeylAlgebra R σ a where
  toFun d := RingQuot.mkAlgHom R (Rel R σ a) (FreeAlgebra.ι R (Sum.inl d))
  map_one' := (RingQuot.mkAlgHom_rel R Rel.ι_one).trans (map_one (RingQuot.mkAlgHom R (Rel R σ a)))
  map_mul' d₁ d₂ := (RingQuot.mkAlgHom_rel R (Rel.ι_mul d₁ d₂)).trans
    (map_mul (RingQuot.mkAlgHom R (Rel R σ a)) _ _)
  map_zero' := by
    let z0 : GeneralizedWeylAlgebra R σ a :=
      RingQuot.mkAlgHom R (Rel R σ a) (FreeAlgebra.ι R (Sum.inl 0))
    have hadd : z0 = z0 + z0 := by
      have h := (RingQuot.mkAlgHom_rel R (Rel.ι_add (σ := σ) (a := a) 0 0)).trans
        (map_add (RingQuot.mkAlgHom R (Rel R σ a)) _ _)
      rwa [zero_add] at h
    exact add_left_cancel (hadd.symm.trans (add_zero z0).symm)
  map_add' d₁ d₂ := (RingQuot.mkAlgHom_rel R (Rel.ι_add d₁ d₂)).trans
    (map_add (RingQuot.mkAlgHom R (Rel R σ a)) _ _)
  commutes' r := (RingQuot.mkAlgHom_rel R (Rel.ι_algebraMap r)).trans
    ((RingQuot.mkAlgHom R (Rel R σ a)).commutes r)

variable (R) in
/-- Left `D`-module structure on `GeneralizedWeylAlgebra R σ a` via $d \cdot z := \iota_D(d) z$. -/
instance (priority := 900) instModule (σ : D ≃ₐ[R] D) (a : D) :
    Module D (GeneralizedWeylAlgebra R σ a) where
  smul d z := ι σ a d * z
  one_smul z := show ι σ a 1 * z = z by rw [map_one, one_mul]
  mul_smul d₁ d₂ z := show ι σ a (d₁ * d₂) * z = ι σ a d₁ * (ι σ a d₂ * z) by
    rw [map_mul, mul_assoc]
  smul_zero d := mul_zero (ι σ a d)
  smul_add d z₁ z₂ := mul_add (ι σ a d) z₁ z₂
  add_smul d₁ d₂ z := show ι σ a (d₁ + d₂) * z = ι σ a d₁ * z + ι σ a d₂ * z by
    rw [map_add, add_mul]
  zero_smul z := show ι σ a 0 * z = 0 by rw [map_zero, zero_mul]

@[grind =]
theorem smul_def {σ : D ≃ₐ[R] D} {a : D} (d : D) (z : GeneralizedWeylAlgebra R σ a) :
    d • z = ι σ a d * z := rfl

variable (R) in
/-- Scalar tower compatibility between `R`, `D`, and `GeneralizedWeylAlgebra R σ a`. -/
instance instIsScalarTowerLeft (σ : D ≃ₐ[R] D) (a : D) :
    IsScalarTower R D (GeneralizedWeylAlgebra R σ a) where
  smul_assoc r d z := by
    rw [smul_def, smul_def, Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc,
      ← Algebra.smul_def]

variable (R) in
/-- Left `D`-scalar multiplication associates with multiplication in `D(σ, a)`. -/
instance instIsScalarTowerSelf (σ : D ≃ₐ[R] D) (a : D) :
    IsScalarTower D (GeneralizedWeylAlgebra R σ a) (GeneralizedWeylAlgebra R σ a) where
  smul_assoc d z w := mul_assoc (ι σ a d) z w

variable (R) in
/-- Central `R`-scalars commute with left `D`-scalars on `GeneralizedWeylAlgebra R σ a`. -/
instance instSMulCommClassRD (σ : D ≃ₐ[R] D) (a : D) :
    SMulCommClass R D (GeneralizedWeylAlgebra R σ a) where
  smul_comm r d z := by
    rw [smul_def, smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
      Algebra.commutes r (ι σ a d), mul_assoc]

variable (R) in
/-- Left `D`-scalars commute with central `R`-scalars on `GeneralizedWeylAlgebra R σ a`. -/
instance instSMulCommClassDR (σ : D ≃ₐ[R] D) (a : D) :
    SMulCommClass D R (GeneralizedWeylAlgebra R σ a) :=
  SMulCommClass.symm R D (GeneralizedWeylAlgebra R σ a)

/-- Canonical positive degree-$1$ generator $x \in D(\sigma, a)$. -/
@[expose] def x (σ : D ≃ₐ[R] D) (a : D) : GeneralizedWeylAlgebra R σ a :=
  RingQuot.mkAlgHom R (Rel R σ a) (FreeAlgebra.ι R (Sum.inr false))

/-- Canonical negative degree-$(-1)$ generator $y \in D(\sigma, a)$. -/
@[expose] def y (σ : D ≃ₐ[R] D) (a : D) : GeneralizedWeylAlgebra R σ a :=
  RingQuot.mkAlgHom R (Rel R σ a) (FreeAlgebra.ι R (Sum.inr true))

section Relations
variable {σ : D ≃ₐ[R] D} {a : D}

@[simp, grind =] theorem y_mul_x : y σ a * x σ a = ι σ a a := by
  have h := RingQuot.mkAlgHom_rel R (Rel.y_mul_x (R := R) (σ := σ) (a := a))
  rw [map_mul] at h; exact h

@[simp, grind =] theorem x_mul_y : x σ a * y σ a = ι σ a (σ a) := by
  have h := RingQuot.mkAlgHom_rel R (Rel.x_mul_y (R := R) (σ := σ) (a := a))
  rw [map_mul] at h; exact h

@[simp, grind =] theorem x_mul_ι (d : D) : x σ a * ι σ a d = ι σ a (σ d) * x σ a := by
  have h := RingQuot.mkAlgHom_rel R (Rel.x_mul_ι (R := R) (σ := σ) (a := a) d)
  rw [map_mul, map_mul] at h; exact h

@[simp, grind =] theorem y_mul_ι (d : D) : y σ a * ι σ a d = ι σ a (σ.symm d) * y σ a := by
  have h := RingQuot.mkAlgHom_rel R (Rel.y_mul_ι (R := R) (σ := σ) (a := a) d)
  rw [map_mul, map_mul] at h; exact h

/-- Right-to-left positive twist relation $\iota_D(d) x = x \iota_D(\sigma^{-1}(d))$. -/
theorem ι_mul_x (d : D) : ι σ a d * x σ a = x σ a * ι σ a (σ.symm d) := by
  have h := (x_mul_ι (σ := σ) (a := a) (σ.symm d)).symm; rwa [AlgEquiv.apply_symm_apply] at h

/-- Right-to-left negative twist relation $\iota_D(d) y = y \iota_D(\sigma(d))$. -/
theorem ι_mul_y (d : D) : ι σ a d * y σ a = y σ a * ι σ a (σ d) := by
  have h := (y_mul_ι (σ := σ) (a := a) (σ d)).symm; rwa [AlgEquiv.symm_apply_apply] at h

/-- The canonical generators `(ι σ a, x σ a, y σ a)` form a GWA triple in `D(σ, a)`. -/
theorem isGWATriple_ι_x_y : IsGWATriple σ a (ι σ a) (x σ a) (y σ a) :=
  ⟨y_mul_x, x_mul_y, x_mul_ι, y_mul_ι⟩

/-- Positive power commutation $x^n \iota_D(d) = \iota_D(\sigma^n(d)) x^n$ ($n \in \mathbb{N}$). -/
theorem x_pow_mul_ι (n : ℕ) (d : D) : x σ a ^ n * ι σ a d = ι σ a ((σ ^ n) d) * x σ a ^ n :=
  isGWATriple_ι_x_y.u_pow_mul_apply n d

/-- Negative power commutation $y^n \iota_D(d) = \iota_D(\sigma^{-n}(d)) y^n$
($n \in \mathbb{N}$). -/
theorem y_pow_mul_ι (n : ℕ) (d : D) :
    y σ a ^ n * ι σ a d = ι σ a ((σ ^ (-(n : ℤ))) d) * y σ a ^ n :=
  isGWATriple_ι_x_y.v_pow_mul_apply n d
end Relations

section UniversalProperty
variable {σ : D ≃ₐ[R] D} {a : D} {A : Type*} [Ring A] [Algebra R A] {f : D →ₐ[R] A} {u v : A}

private lemma lift_freeAlgebra_rel (h : IsGWATriple σ a f u v)
    {w₁ w₂ : FreeAlgebra R (D ⊕ Bool)} (hrel : Rel R σ a w₁ w₂) :
    FreeAlgebra.lift R (Sum.elim f (fun b ↦ cond b v u)) w₁ =
      FreeAlgebra.lift R (Sum.elim f (fun b ↦ cond b v u)) w₂ := by
  rcases hrel with _ | ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩ | ⟨r⟩ | _ | _ | ⟨d⟩ | ⟨d⟩ <;>
    simp [map_add, map_mul, AlgHom.commutes, h.v_mul_u, h.u_mul_v, h.u_mul_apply, h.v_mul_apply]

/-- Universal mapping property of $D(\sigma, a)$: any GWA triple `(f, u, v)` lifts to
`GeneralizedWeylAlgebra R σ a →ₐ[R] A`. -/
def lift (h : IsGWATriple σ a f u v) : GeneralizedWeylAlgebra R σ a →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim f (fun b ↦ cond b v u)),
    fun _ _ hrel ↦ lift_freeAlgebra_rel h hrel⟩

@[simp, grind =] theorem lift_ι (h : IsGWATriple σ a f u v) (d : D) : lift h (ι σ a d) = f d :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R σ a)
    (FreeAlgebra.lift R (Sum.elim f (fun b ↦ cond b v u)))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel h hrel) (FreeAlgebra.ι R (Sum.inl d))).trans (by simp)

@[simp, grind =] theorem lift_comp_ι (h : IsGWATriple σ a f u v) : (lift h).comp (ι σ a) = f :=
  AlgHom.ext (lift_ι h)

@[simp, grind =] theorem lift_x (h : IsGWATriple σ a f u v) : lift h (x σ a) = u :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R σ a)
    (FreeAlgebra.lift R (Sum.elim f (fun b ↦ cond b v u)))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel h hrel) (FreeAlgebra.ι R (Sum.inr false))).trans (by simp)

@[simp, grind =] theorem lift_y (h : IsGWATriple σ a f u v) : lift h (y σ a) = v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) (s := Rel R σ a)
    (FreeAlgebra.lift R (Sum.elim f (fun b ↦ cond b v u)))
    (fun _ _ hrel ↦ lift_freeAlgebra_rel h hrel) (FreeAlgebra.ι R (Sum.inr true))).trans (by simp)

/-- Extensionality of `R`-algebra homomorphisms out of `GeneralizedWeylAlgebra R σ a`. -/
@[ext] theorem algHom_ext {φ ψ : GeneralizedWeylAlgebra R σ a →ₐ[R] A}
    (hι : ∀ d : D, φ (ι σ a d) = ψ (ι σ a d)) (hx : φ (x σ a) = ψ (x σ a))
    (hy : φ (y σ a) = ψ (y σ a)) : φ = ψ := by
  apply RingQuot.ringQuot_ext' R; apply FreeAlgebra.hom_ext
  ext (d | b); · exact hι d
  cases b; · exact hx
  exact hy

/-- Uniqueness in the universal mapping property of `GeneralizedWeylAlgebra R σ a`. -/
theorem lift_unique (h : IsGWATriple σ a f u v) {g : GeneralizedWeylAlgebra R σ a →ₐ[R] A}
    (hι : g.comp (ι σ a) = f) (hx : g (x σ a) = u) (hy : g (y σ a) = v) : g = lift h := by
  ext d
  · exact (DFunLike.congr_fun hι d).trans (lift_ι h d).symm
  · exact hx.trans (lift_x h).symm
  · exact hy.trans (lift_y h).symm

variable (σ a) in
/-- Bundled universal-property bijection between GWA triples `(f, u, v)` in `A` and `R`-algebra
homomorphisms `GeneralizedWeylAlgebra R σ a →ₐ[R] A`. -/
@[expose] def liftEquiv :
    {t : (D →ₐ[R] A) × A × A // IsGWATriple σ a t.1 t.2.1 t.2.2} ≃
      (GeneralizedWeylAlgebra R σ a →ₐ[R] A) where
  toFun t := lift t.property
  invFun Φ := ⟨(Φ.comp (ι σ a), Φ (x σ a), Φ (y σ a)), isGWATriple_ι_x_y.comp Φ⟩
  left_inv t := by ext d <;> simp
  right_inv Φ := (lift_unique (isGWATriple_ι_x_y.comp Φ) rfl rfl rfl).symm

@[simp, grind =]
theorem liftEquiv_apply (t : {t : (D →ₐ[R] A) × A × A // IsGWATriple σ a t.1 t.2.1 t.2.2}) :
    liftEquiv σ a t = lift t.property := rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (Φ : GeneralizedWeylAlgebra R σ a →ₐ[R] A) :
    ((liftEquiv σ a).symm Φ : (D →ₐ[R] A) × A × A) = (Φ.comp (ι σ a), Φ (x σ a), Φ (y σ a)) := rfl

/-- Structural induction on `GeneralizedWeylAlgebra R σ a`. -/
@[elab_as_elim] theorem induction_on {motive : GeneralizedWeylAlgebra R σ a → Prop}
    (z : GeneralizedWeylAlgebra R σ a) (hι : ∀ d : D, motive (ι σ a d)) (hx : motive (x σ a))
    (hy : motive (y σ a)) (hadd : ∀ w₁ w₂, motive w₁ → motive w₂ → motive (w₁ + w₂))
    (hmul : ∀ w₁ w₂, motive w₁ → motive w₂ → motive (w₁ * w₂)) : motive z := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R σ a) z
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    have hr : RingQuot.mkAlgHom R (Rel R σ a) (algebraMap R _ r) = ι σ a (algebraMap R D r) :=
      ((RingQuot.mkAlgHom R (Rel R σ a)).commutes r).trans ((ι σ a).commutes r).symm
    rw [hr]; exact hι (algebraMap R D r)
  | grade1 g =>
    rcases g with d | b; · exact hι d
    cases b; · exact hx
    exact hy
  | add _ _ ih₁ ih₂ => rw [map_add]; exact hadd _ _ ih₁ ih₂
  | mul _ _ ih₁ ih₂ => rw [map_mul]; exact hmul _ _ ih₁ ih₂

/-- `GeneralizedWeylAlgebra R σ a` is generated as an `R`-algebra by
`Set.range (ι σ a) ∪ {x σ a, y σ a}`. -/
theorem adjoin_ι_x_y_eq_top :
    Algebra.adjoin R (Set.range (ι σ a) ∪ {x σ a, y σ a}) = ⊤ := by
  suffices h : ∀ z : GeneralizedWeylAlgebra R σ a,
      z ∈ Algebra.adjoin R (Set.range (ι σ a) ∪ {x σ a, y σ a}) from
    eq_top_iff.mpr fun z _ ↦ h z
  intro z; induction z using induction_on with
  | hι d => exact Algebra.subset_adjoin (Or.inl ⟨d, rfl⟩)
  | hx => exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  | hy => exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  | hadd _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
  | hmul _ _ ih₁ ih₂ => exact mul_mem ih₁ ih₂
end UniversalProperty

section Functoriality
variable {D' : Type*} [CommRing D'] [Algebra R D']
  {σ : D ≃ₐ[R] D} {a : D} {σ' : D' ≃ₐ[R] D'} {a' : D'}

private lemma isGWATriple_of_equivariant (e : D →ₐ[R] D')
    (hσ : ∀ d : D, e (σ d) = σ' (e d)) (ha : e a = a') :
    IsGWATriple σ a ((ι σ' a').comp e) (x σ' a') (y σ' a') := by
  refine ⟨by simp [ha], by simp [hσ a, ha], fun d ↦ by simp [hσ d], fun d ↦ ?_⟩
  have hsymm : σ'.symm (e d) = e (σ.symm d) :=
    σ'.injective (by rw [AlgEquiv.apply_symm_apply, ← hσ (σ.symm d), AlgEquiv.apply_symm_apply])
  simp [hsymm]

/-- Functorial `R`-algebra isomorphism $D(\sigma, a) \simeq_R D'(\sigma', a')$ induced by an
equivariant `R`-algebra isomorphism `e : D ≃ₐ[R] D'`. -/
def mapAlgEquiv (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d)) (ha : e a = a') :
    GeneralizedWeylAlgebra R σ a ≃ₐ[R] GeneralizedWeylAlgebra R σ' a' :=
  have hσ' : ∀ d' : D', e.symm (σ' d') = σ (e.symm d') := fun d' ↦
    e.injective (by rw [AlgEquiv.apply_symm_apply, hσ (e.symm d'), AlgEquiv.apply_symm_apply])
  have ha' : e.symm a' = a := by rw [← ha, AlgEquiv.symm_apply_apply]
  AlgEquiv.ofAlgHom (lift (isGWATriple_of_equivariant e.toAlgHom hσ ha))
    (lift (isGWATriple_of_equivariant e.symm.toAlgHom hσ' ha'))
    (by ext d' <;> simp) (by ext d <;> simp)

@[simp, grind =] theorem mapAlgEquiv_ι (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d))
    (ha : e a = a') (d : D) : mapAlgEquiv e hσ ha (ι σ a d) = ι σ' a' (e d) := lift_ι _ d

@[simp, grind =] theorem mapAlgEquiv_x (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d))
    (ha : e a = a') : mapAlgEquiv e hσ ha (x σ a) = x σ' a' := lift_x _

@[simp, grind =] theorem mapAlgEquiv_y (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d))
    (ha : e a = a') : mapAlgEquiv e hσ ha (y σ a) = y σ' a' := lift_y _

@[simp, grind =] theorem mapAlgEquiv_symm_ι (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d))
    (ha : e a = a') (d' : D') : (mapAlgEquiv e hσ ha).symm (ι σ' a' d') = ι σ a (e.symm d') :=
  lift_ι _ d'

@[simp, grind =] theorem mapAlgEquiv_symm_x (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d))
    (ha : e a = a') : (mapAlgEquiv e hσ ha).symm (x σ' a') = x σ a := lift_x _

@[simp, grind =] theorem mapAlgEquiv_symm_y (e : D ≃ₐ[R] D') (hσ : ∀ d : D, e (σ d) = σ' (e d))
    (ha : e a = a') : (mapAlgEquiv e hσ ha).symm (y σ' a') = y σ a := lift_y _
end Functoriality
end Presentation

section GradedBasis
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]

/-- Signed generator powers $v_n \in D(\sigma, a)$ ($n \in \mathbb{Z}$), defined by $v_n := x^n$
for $n \ge 0$ and $v_n := y^{-n}$ for $n < 0$. -/
@[expose] def genPow (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) : GeneralizedWeylAlgebra R σ a :=
  if 0 ≤ n then x σ a ^ n.toNat else y σ a ^ (-n).toNat

/-- Definitional formula for `GeneralizedWeylAlgebra.genPow`. -/
theorem genPow_def (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    genPow σ a n = if 0 ≤ n then x σ a ^ n.toNat else y σ a ^ (-n).toNat := rfl

section GenPowLemmas
variable {σ : D ≃ₐ[R] D} {a : D}

@[simp, grind =] theorem genPow_zero : genPow σ a 0 = 1 := by simp [genPow]

@[simp, grind =] theorem genPow_one : genPow σ a 1 = x σ a := by simp [genPow]

@[simp, grind =] theorem genPow_neg_one : genPow σ a (-1) = y σ a := by simp [genPow]

@[simp, grind =] theorem genPow_natCast (n : ℕ) : genPow σ a (n : ℤ) = x σ a ^ n := by simp [genPow]

@[simp, grind =] theorem genPow_neg_natCast (n : ℕ) : genPow σ a (-(n : ℤ)) = y σ a ^ n := by
  rcases n with _ | k; · simp
  rw [genPow]; split_ifs with h; · omega
  simp

/-- Commutation relation $v_n \iota_D(d) = \iota_D(\sigma^n(d)) v_n$ ($n \in \mathbb{Z}$). -/
theorem genPow_mul_ι (n : ℤ) (d : D) :
    genPow σ a n * ι σ a d = ι σ a ((σ ^ n) d) * genPow σ a n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa only [genPow_natCast, zpow_natCast] using x_pow_mul_ι k d
  · simpa only [genPow_neg_natCast] using y_pow_mul_ι k d

/-- Right-to-left commutation relation $\iota_D(d) v_n = v_n \iota_D(\sigma^{-n}(d))$. -/
theorem ι_mul_genPow (n : ℤ) (d : D) :
    ι σ a d * genPow σ a n = genPow σ a n * ι σ a ((σ ^ (-n)) d) := by
  have h := genPow_mul_ι (σ := σ) (a := a) n ((σ ^ (-n)) d)
  have hcancel : (σ ^ n) ((σ ^ (-n)) d) = d := by
    rw [← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply]
  rw [hcancel] at h; exact h.symm
end GenPowLemmas

private noncomputable def repBaseHom (σ : D ≃ₐ[R] D) : D →ₐ[R] Module.End R (ℤ →₀ D) where
  toFun d := Finsupp.lsum R fun n ↦
    (Finsupp.lsingle n).comp (LinearMap.mulLeft R ((σ ^ (-n)) d))
  map_one' := by ext n r : 2; simp
  map_mul' d₁ d₂ := by ext n r : 2; simp
  map_zero' := by ext n r : 2; simp
  map_add' d₁ d₂ := by ext n r : 2; simp [add_mul]
  commutes' c := by ext n r : 2; simp [Algebra.smul_def]

private noncomputable def repXOp (σ : D ≃ₐ[R] D) (a : D) : Module.End R (ℤ →₀ D) :=
  Finsupp.lsum R fun n ↦
    (Finsupp.lsingle (n + 1)).comp (LinearMap.mulLeft R (if 0 ≤ n then 1 else (σ ^ (-n)) a))

private noncomputable def repYOp (σ : D ≃ₐ[R] D) (a : D) : Module.End R (ℤ →₀ D) :=
  Finsupp.lsum R fun n ↦ (Finsupp.lsingle (n - 1)).comp
    (LinearMap.mulLeft R (if 0 < n then (σ ^ (-(n - 1))) a else 1))

private lemma repBaseHom_single (σ : D ≃ₐ[R] D) (d r : D) (n : ℤ) :
    repBaseHom σ d (Finsupp.single n r) = Finsupp.single n (((σ ^ (-n)) d) * r) := by
  simp [repBaseHom]

private lemma repXOp_single (σ : D ≃ₐ[R] D) (a r : D) (n : ℤ) :
    repXOp σ a (Finsupp.single n r) =
      Finsupp.single (n + 1) ((if 0 ≤ n then 1 else (σ ^ (-n)) a) * r) := by simp [repXOp]

private lemma repYOp_single (σ : D ≃ₐ[R] D) (a r : D) (n : ℤ) :
    repYOp σ a (Finsupp.single n r) =
      Finsupp.single (n - 1) ((if 0 < n then (σ ^ (-(n - 1))) a else 1) * r) := by simp [repYOp]

private lemma rep_coeff_mul (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    (if 0 < n + 1 then (σ ^ (-n)) a else 1) * (if 0 ≤ n then 1 else (σ ^ (-n)) a) =
      (σ ^ (-n)) a := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 < n + 1 := by omega
    simp [hn, hn1]
  · have hn1 : ¬ (0 < n + 1) := by omega
    simp [hn, hn1]

private lemma isGWATriple_rep (σ : D ≃ₐ[R] D) (a : D) :
    IsGWATriple σ a (repBaseHom σ) (repXOp σ a) (repYOp σ a) := by
  refine ⟨Finsupp.lhom_ext fun n r ↦ ?_, Finsupp.lhom_ext fun n r ↦ ?_,
    fun d ↦ Finsupp.lhom_ext fun n r ↦ ?_, fun d ↦ Finsupp.lhom_ext fun n r ↦ ?_⟩
  · rw [mul_apply_eq_comp, repXOp_single, repYOp_single, repBaseHom_single, add_sub_cancel_right,
      ← mul_assoc, rep_coeff_mul]
  · have hmul := rep_coeff_mul σ a (n - 1); rw [sub_add_cancel, mul_comm] at hmul
    have hpow : σ ^ (-(n - 1)) = σ ^ (-n) * σ := by
      have heq : -(n - 1) = -n + 1 := by omega
      rw [heq, zpow_add, zpow_one]
    rw [mul_apply_eq_comp, repYOp_single, repXOp_single, repBaseHom_single, sub_add_cancel,
      ← mul_assoc, hmul, hpow, AlgEquiv.mul_apply]
  · have hpow : (σ ^ (-(n + 1))) (σ d) = (σ ^ (-n)) d := by
      have heq : -(n + 1) = -n + (-1 : ℤ) := by omega
      rw [heq, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, AlgEquiv.coe_inv,
        AlgEquiv.symm_apply_apply]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, repBaseHom_single, repXOp_single, repXOp_single,
      repBaseHom_single, hpow, mul_left_comm]
  · have hpow : (σ ^ (-(n - 1))) (σ.symm d) = (σ ^ (-n)) d := by
      have heq : -(n - 1) = -n + 1 := by omega
      rw [heq, zpow_add, zpow_one, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, repBaseHom_single, repYOp_single, repYOp_single,
      repBaseHom_single, hpow, mul_left_comm]

/-- Canonical faithful `R`-algebra representation $\rho : D(\sigma, a) \to \mathrm{End}_R(\mathbb{Z}
\to_0 D)$. -/
noncomputable def faithfulRep (σ : D ≃ₐ[R] D) (a : D) :
    GeneralizedWeylAlgebra R σ a →ₐ[R] Module.End R (ℤ →₀ D) :=
  lift (isGWATriple_rep σ a)

section FaithfulRepLemmas
variable {σ : D ≃ₐ[R] D} {a : D}

@[simp, grind =] theorem faithfulRep_ι_single (d r : D) (n : ℤ) :
    faithfulRep σ a (ι σ a d) (Finsupp.single n r) = Finsupp.single n (((σ ^ (-n)) d) * r) := by
  simp [faithfulRep, repBaseHom_single]

@[simp, grind =] theorem faithfulRep_x_single (r : D) (n : ℤ) :
    faithfulRep σ a (x σ a) (Finsupp.single n r) =
      Finsupp.single (n + 1) ((if 0 ≤ n then 1 else (σ ^ (-n)) a) * r) := by
  simp [faithfulRep, repXOp_single]

@[simp, grind =] theorem faithfulRep_y_single (r : D) (n : ℤ) :
    faithfulRep σ a (y σ a) (Finsupp.single n r) =
      Finsupp.single (n - 1) ((if 0 < n then (σ ^ (-(n - 1))) a else 1) * r) := by
  simp [faithfulRep, repYOp_single]

@[simp, grind =] theorem faithfulRep_genPow_single_zero (n : ℤ) :
    faithfulRep σ a (genPow σ a n) (Finsupp.single 0 1) = Finsupp.single n 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [genPow_natCast, map_pow]
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, faithfulRep_x_single]
      have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      simp [hm, Nat.cast_add, Nat.cast_one]
  · rw [genPow_neg_natCast, map_pow]
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, faithfulRep_y_single]
      split_ifs with hm; · omega
      have hsub : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
      rw [one_mul, hsub]

@[grind =] theorem faithfulRep_ι_mul_genPow_single_zero (d : D) (n : ℤ) :
    faithfulRep σ a (ι σ a d * genPow σ a n) (Finsupp.single 0 1) =
      Finsupp.single n ((σ ^ (-n)) d) := by
  rw [map_mul, mul_apply_eq_comp, faithfulRep_genPow_single_zero, faithfulRep_ι_single, mul_one]

/-- Evaluating `faithfulRep σ a` of a finite left normal-form combination at `Finsupp.single 0 1`
produces $\sum_n \sigma^{-n}(d_n) e_n$. -/
theorem faithfulRep_sum_ι_mul_genPow_single_zero (c : ℤ →₀ D) :
    faithfulRep σ a (c.sum fun n d ↦ ι σ a d * genPow σ a n) (Finsupp.single 0 1) =
      c.sum fun n d ↦ Finsupp.single n ((σ ^ (-n)) d) := by
  unfold Finsupp.sum; rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ faithfulRep_ι_mul_genPow_single_zero (c n) n
end FaithfulRepLemmas

/-- Explicit homogeneous multiplication factor $\kappa_{m, n} \in D$ satisfying
$v_m v_n = \iota_D(\kappa_{m, n}) v_{m + n}$. -/
@[expose] def mulFactor (σ : D ≃ₐ[R] D) (a : D) (m n : ℤ) : D :=
  if 0 ≤ m ∧ n < 0 then ∏ j ∈ Finset.Icc (max 1 (m + n + 1)) m, (σ ^ j) a
  else if m < 0 ∧ 0 ≤ n then ∏ j ∈ Finset.Icc (m + 1) (min 0 (m + n)), (σ ^ j) a
  else 1

/-- Definitional formula for `GeneralizedWeylAlgebra.mulFactor`. -/
theorem mulFactor_def (σ : D ≃ₐ[R] D) (a : D) (m n : ℤ) :
    mulFactor σ a m n =
      if 0 ≤ m ∧ n < 0 then ∏ j ∈ Finset.Icc (max 1 (m + n + 1)) m, (σ ^ j) a
      else if m < 0 ∧ 0 ≤ n then ∏ j ∈ Finset.Icc (m + 1) (min 0 (m + n)), (σ ^ j) a
      else 1 := rfl

section MulFactorLemmas
variable {σ : D ≃ₐ[R] D} {a : D}

@[simp, grind =] theorem mulFactor_zero_left (n : ℤ) : mulFactor σ a 0 n = 1 := by
  by_cases hn : n < 0 <;> simp [mulFactor, hn]

@[simp, grind =] theorem mulFactor_zero_right (m : ℤ) : mulFactor σ a m 0 = 1 := by
  by_cases hm : m < 0 <;> simp [mulFactor, hm]

@[simp, grind =] theorem mulFactor_one_neg_one : mulFactor σ a 1 (-1) = σ a := by simp [mulFactor]

@[simp, grind =] theorem mulFactor_neg_one_one : mulFactor σ a (-1) 1 = a := by simp [mulFactor]

@[simp, grind =] theorem mulFactor_one_a (m n : ℤ) : mulFactor σ 1 m n = 1 := by simp [mulFactor]

/-- Whenever $m n \ge 0$, the homogeneous multiplication factor $\kappa_{m, n}$ equals $1$. -/
theorem mulFactor_of_nonneg_mul {m n : ℤ} (h : 0 ≤ m * n) : mulFactor σ a m n = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0; · exact mulFactor_zero_left n
  rcases eq_or_ne n 0 with rfl | hn0; · exact mulFactor_zero_right m
  have h1 : ¬ (0 ≤ m ∧ n < 0) := fun ⟨hm, hn⟩ ↦
    not_lt_of_ge h (mul_neg_of_pos_of_neg (lt_of_le_of_ne hm hm0.symm) hn)
  have h2 : ¬ (m < 0 ∧ 0 ≤ n) := fun ⟨hm, hn⟩ ↦
    not_lt_of_ge h (mul_neg_of_neg_of_pos hm (lt_of_le_of_ne hn hn0.symm))
  simp [mulFactor, h1, h2]

/-- Over `[IsDomain D]`, `a ≠ 0` implies `mulFactor σ a m n ≠ 0` for all `m, n : ℤ`. -/
theorem mulFactor_ne_zero [IsDomain D] (ha : a ≠ 0) (m n : ℤ) : mulFactor σ a m n ≠ 0 := by
  have hterm : ∀ j : ℤ, (σ ^ j) a ≠ 0 := fun j h0 ↦
    ha ((σ ^ j).injective (h0.trans (map_zero _).symm))
  by_cases h1 : 0 ≤ m ∧ n < 0
  · simp [mulFactor, h1, Finset.prod_ne_zero_iff, hterm]
  · by_cases h2 : m < 0 ∧ 0 ≤ n <;> simp [mulFactor, h1, h2, Finset.prod_ne_zero_iff, hterm]

private lemma x_pow_mul_y (k : ℕ) :
    x σ a ^ (k + 1) * y σ a = ι σ a ((σ ^ ((k + 1 : ℕ) : ℤ)) a) * x σ a ^ k := by
  rw [pow_succ, mul_assoc, x_mul_y, x_pow_mul_ι, Nat.cast_add, Nat.cast_one, zpow_add,
    zpow_natCast, zpow_one, AlgEquiv.mul_apply]

private lemma x_pow_mul_y_pow (p q : ℕ) :
    x σ a ^ p * y σ a ^ (q + 1) =
      ι σ a (∏ j ∈ Finset.Icc (max 1 ((p : ℤ) - (q + 1 : ℕ) + 1)) (p : ℤ), (σ ^ j) a) *
        genPow σ a ((p : ℤ) - (q + 1 : ℕ)) := by
  induction q with
  | zero =>
    rcases p with _ | k; · simp
    have hmax : max 1 (((k + 1 : ℕ) : ℤ) - (1 : ℕ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    have hsub : ((k + 1 : ℕ) : ℤ) - (1 : ℕ) = (k : ℤ) := by omega
    rw [pow_one, x_pow_mul_y, hmax, Finset.Icc_self, Finset.prod_singleton, hsub, genPow_natCast]
  | succ q ih =>
    rw [pow_succ (y σ a) (q + 1), ← mul_assoc, ih, mul_assoc]
    by_cases hle : (p : ℤ) - (q + 1 : ℕ) ≤ 0
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (p : ℤ) - (q + 1 : ℕ) = -(r : ℤ) :=
        ⟨(-((p : ℤ) - (q + 1 : ℕ))).toNat, by omega⟩
      have hsub2 : (p : ℤ) - (q + 2 : ℕ) = -((r + 1 : ℕ) : ℤ) := by omega
      have hmax1 : max 1 ((p : ℤ) - (q + 1 : ℕ) + 1) = 1 := by omega
      have hmax2 : max 1 ((p : ℤ) - (q + 2 : ℕ) + 1) = 1 := by omega
      rw [hmax1, hmax2, hr, hsub2, genPow_neg_natCast, genPow_neg_natCast, ← pow_succ]
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (p : ℤ) - (q + 1 : ℕ) = ((r + 1 : ℕ) : ℤ) :=
        ⟨((p : ℤ) - (q + 1 : ℕ) - 1).toNat, by omega⟩
      have hsub2 : (p : ℤ) - (q + 2 : ℕ) = (r : ℤ) := by omega
      have hmax1 : max 1 ((p : ℤ) - (q + 1 : ℕ) + 1) = ((r + 2 : ℕ) : ℤ) := by omega
      have hmax2 : max 1 ((p : ℤ) - (q + 2 : ℕ) + 1) = ((r + 1 : ℕ) : ℤ) := by omega
      have hins : Finset.Icc (((r + 1 : ℕ) : ℤ)) (p : ℤ) =
          insert (((r + 1 : ℕ) : ℤ)) (Finset.Icc (((r + 2 : ℕ) : ℤ)) (p : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (((r + 1 : ℕ) : ℤ)) ∉ Finset.Icc (((r + 2 : ℕ) : ℤ)) (p : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hmax1, hmax2, hr, hsub2, genPow_natCast, genPow_natCast, x_pow_mul_y, ← mul_assoc,
        ← map_mul, hins, Finset.prod_insert hnotmem, mul_comm]
end MulFactorLemmas

private def swapGenHom (σ : D ≃ₐ[R] D) (a : D) :
    GeneralizedWeylAlgebra R σ.symm (σ a) →ₐ[R] GeneralizedWeylAlgebra R σ a :=
  lift (isGWATriple_ι_x_y (σ := σ) (a := a)).symm

private lemma swapGenHom_genPow (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    swapGenHom σ a (genPow σ.symm (σ a) n) = genPow σ a (-n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩ <;> simp [swapGenHom]

private lemma y_pow_mul_x_pow {σ : D ≃ₐ[R] D} {a : D} (p q : ℕ) :
    y σ a ^ (p + 1) * x σ a ^ (q + 1) =
      ι σ a (∏ j ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ) + 1)
          (min 0 (-((p + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ))), (σ ^ j) a) *
        genPow σ a (-((p + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ)) := by
  have h := congrArg (swapGenHom σ a) (x_pow_mul_y_pow (σ := σ.symm) (a := σ a) (p + 1) q)
  rw [map_mul, map_mul, map_pow, map_pow, swapGenHom_genPow] at h
  simp only [swapGenHom, lift_x, lift_y, lift_ι] at h
  have hdeg : -(((p + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ)) =
      -((p + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ) := by omega
  have hprod :
      (∏ j ∈ Finset.Icc (max 1 (((p + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) + 1)) ((p + 1 : ℕ) : ℤ),
          (σ.symm ^ j) (σ a)) =
        ∏ j ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ) + 1)
            (min 0 (-((p + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) : ℤ))), (σ ^ j) a := by
    refine Finset.prod_bij (fun j _ ↦ -j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ heq; omega
    · intro k hk; refine ⟨-k + 1, ?_, by omega⟩; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro j _
      have hj : σ.symm ^ j * σ = σ ^ (-j + 1) := by
        rw [← AlgEquiv.aut_inv, inv_zpow, ← zpow_neg, zpow_add, zpow_one]
      exact congrArg (· a) hj
  rwa [hdeg, hprod] at h

/-- Homogeneous basis multiplication law $v_m v_n = \iota_D(\kappa_{m, n}) v_{m + n}$. -/
theorem genPow_mul_genPow {σ : D ≃ₐ[R] D} {a : D} (m n : ℤ) :
    genPow σ a m * genPow σ a n = ι σ a (mulFactor σ a m n) * genPow σ a (m + n) := by
  rcases Int.eq_nat_or_neg m with ⟨p, rfl | rfl⟩
  · rcases Int.eq_nat_or_neg n with ⟨q, rfl | rfl⟩
    · have hmn : 0 ≤ (p : ℤ) * (q : ℤ) := by positivity
      rw [mulFactor_of_nonneg_mul hmn, map_one, one_mul, genPow_natCast, genPow_natCast, ← pow_add,
        ← Nat.cast_add, genPow_natCast]
    · rcases q with _ | q; · simp
      have hcond : 0 ≤ (p : ℤ) ∧ -((q + 1 : ℕ) : ℤ) < 0 := ⟨Nat.cast_nonneg p, by omega⟩
      have hsub : (p : ℤ) + -((q + 1 : ℕ) : ℤ) = (p : ℤ) - (q + 1 : ℕ) := by omega
      rw [genPow_natCast, genPow_neg_natCast, mulFactor_def]; split_ifs
      rw [hsub, x_pow_mul_y_pow]
  · rcases p with _ | p; · simp
    rcases Int.eq_nat_or_neg n with ⟨q, rfl | rfl⟩
    · rcases q with _ | q; · simp
      have hcond1 : ¬ (0 ≤ -((p + 1 : ℕ) : ℤ) ∧ ((q + 1 : ℕ) : ℤ) < 0) := by omega
      have hcond2 : -((p + 1 : ℕ) : ℤ) < 0 ∧ 0 ≤ ((q + 1 : ℕ) : ℤ) := ⟨by omega, by omega⟩
      rw [genPow_neg_natCast, genPow_natCast, mulFactor_def]; split_ifs
      exact y_pow_mul_x_pow p q
    · have hmn : 0 ≤ (-((p + 1 : ℕ) : ℤ)) * (-(q : ℤ)) := by rw [neg_mul_neg]; positivity
      have hadd : -((p + 1 : ℕ) : ℤ) + -(q : ℤ) = -((p + 1 + q : ℕ) : ℤ) := by omega
      rw [mulFactor_of_nonneg_mul hmn, map_one, one_mul, genPow_neg_natCast, genPow_neg_natCast,
        ← pow_add, hadd, genPow_neg_natCast]

/-- Explicit multiplication rule $(\iota_D(c) v_m)(\iota_D(d) v_n) =
\iota_D(c\,\sigma^m(d)\,\kappa_{m, n}) v_{m + n}$. -/
theorem ι_mul_genPow_mul_ι_mul_genPow {σ : D ≃ₐ[R] D} {a : D} (c d : D) (m n : ℤ) :
    (ι σ a c * genPow σ a m) * (ι σ a d * genPow σ a n) =
      ι σ a (c * (σ ^ m) d * mulFactor σ a m n) * genPow σ a (m + n) := by
  rw [mul_assoc, ← mul_assoc (genPow σ a m), genPow_mul_ι, mul_assoc (ι σ a ((σ ^ m) d)),
    ← mul_assoc (ι σ a c), ← map_mul, genPow_mul_genPow, ← mul_assoc, ← map_mul]

private lemma mem_span_genPow (σ : D ≃ₐ[R] D) (a : D) (z : GeneralizedWeylAlgebra R σ a) :
    z ∈ Submodule.span D (Set.range (genPow σ a)) := by
  let M : Submodule D (GeneralizedWeylAlgebra R σ a) := Submodule.span D (Set.range (genPow σ a))
  have hone : (1 : GeneralizedWeylAlgebra R σ a) ∈ M := by
    rw [← genPow_zero (σ := σ) (a := a)]; exact Submodule.subset_span ⟨0, rfl⟩
  have hmem : ∀ m : ℤ, ∀ w ∈ M, genPow σ a m * w ∈ M := fun m w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨n, rfl⟩; rw [genPow_mul_genPow, ← smul_def]
      exact M.smul_mem _ (Submodule.subset_span ⟨m + n, rfl⟩)
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact M.add_mem ih₁ ih₂
    | smul d _ _ ih =>
      rw [smul_def, ← mul_assoc, genPow_mul_ι, mul_assoc, ← smul_def]
      exact M.smul_mem ((σ ^ m) d) ih
  suffices htrans : ∀ z₀ : GeneralizedWeylAlgebra R σ a, ∀ w ∈ M, z₀ * w ∈ M by
    simpa only [mul_one] using htrans z 1 hone
  intro z₀; induction z₀ using induction_on with
  | hι d => intro w hw; rw [← smul_def]; exact M.smul_mem d hw
  | hx => intro w hw; rw [← genPow_one]; exact hmem 1 w hw
  | hy => intro w hw; rw [← genPow_neg_one]; exact hmem (-1) w hw
  | hadd _ _ ih₁ ih₂ => intro w hw; rw [add_mul]; exact M.add_mem (ih₁ w hw) (ih₂ w hw)
  | hmul _ w₂ ih₁ ih₂ => intro w hw; rw [mul_assoc]; exact ih₁ (w₂ * w) (ih₂ w hw)

private noncomputable def twistFinsuppEquiv (σ : D ≃ₐ[R] D) : (ℤ →₀ D) ≃ₗ[R] (ℤ →₀ D) :=
  LinearEquiv.ofLinearMap
    (Finsupp.lsum R fun n ↦ (Finsupp.lsingle n).comp (σ ^ (-n)).toLinearMap)
    (Finsupp.lsum R fun n ↦ (Finsupp.lsingle n).comp (σ ^ n).toLinearMap)
    (by
      ext n d : 2
      have h : (σ ^ (-n)) ((σ ^ n) d) = d := by
        rw [← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]
      simp only [LinearMap.comp_apply, Finsupp.lsum_single, Finsupp.lsingle_apply,
        AlgEquiv.toLinearMap_apply, h, LinearMap.id_apply])
    (by
      ext n d : 2
      have h : (σ ^ n) ((σ ^ (-n)) d) = d := by
        rw [← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply]
      simp only [LinearMap.comp_apply, Finsupp.lsum_single, Finsupp.lsingle_apply,
        AlgEquiv.toLinearMap_apply, h, LinearMap.id_apply])

private lemma twistFinsuppEquiv_single (σ : D ≃ₐ[R] D) (n : ℤ) (d : D) :
    twistFinsuppEquiv σ (Finsupp.single n d) = Finsupp.single n ((σ ^ (-n)) d) := by
  simp [twistFinsuppEquiv]

private lemma twistFinsuppEquiv_symm_single (σ : D ≃ₐ[R] D) (n : ℤ) (d : D) :
    (twistFinsuppEquiv σ).symm (Finsupp.single n d) = Finsupp.single n ((σ ^ n) d) := by
  simp [twistFinsuppEquiv]

private noncomputable def leftReprLinearMap (σ : D ≃ₐ[R] D) (a : D) :
    GeneralizedWeylAlgebra R σ a →ₗ[D] (ℤ →₀ D) where
  toFun z := (twistFinsuppEquiv σ).symm (faithfulRep σ a z (Finsupp.single 0 1))
  map_add' z₁ z₂ := by simp [map_add]
  map_smul' d z := by
    rw [RingHom.id_apply, smul_def, map_mul, mul_apply_eq_comp]
    set f : ℤ →₀ D := faithfulRep σ a z (Finsupp.single 0 1)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, smul_add]
    | single n r => simp [twistFinsuppEquiv_symm_single, map_mul, Finsupp.smul_single]

private lemma leftReprLinearMap_linearCombination (σ : D ≃ₐ[R] D) (a : D) (c : ℤ →₀ D) :
    leftReprLinearMap σ a (Finsupp.linearCombination D (genPow σ a) c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | single n d =>
    rw [Finsupp.linearCombination_single, map_smul]
    simp [leftReprLinearMap, twistFinsuppEquiv_symm_single, Finsupp.smul_single]

private noncomputable def leftReprEquiv (σ : D ≃ₐ[R] D) (a : D) :
    GeneralizedWeylAlgebra R σ a ≃ₗ[D] (ℤ →₀ D) :=
  LinearEquiv.ofLinearMap (leftReprLinearMap σ a) (Finsupp.linearCombination D (genPow σ a))
    (LinearMap.ext (leftReprLinearMap_linearCombination σ a))
    (LinearMap.ext fun z ↦ by
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_genPow σ a z)
      have hc : (c.sum fun n d ↦ d • genPow σ a n) =
          Finsupp.linearCombination D (genPow σ a) c := by rw [Finsupp.linearCombination_apply]
      rw [hc, LinearMap.comp_apply, leftReprLinearMap_linearCombination, LinearMap.id_apply])

/-- Left `D`-module normal-form basis $\{v_n \mid n \in \mathbb{Z}\}$ of `D(σ, a)`. -/
noncomputable def leftBasis (σ : D ≃ₐ[R] D) (a : D) :
    Module.Basis ℤ D (GeneralizedWeylAlgebra R σ a) :=
  Module.Basis.ofRepr (leftReprEquiv σ a)

private lemma leftBasis_repr_eq_twist_symm (σ : D ≃ₐ[R] D) (a : D)
    (z : GeneralizedWeylAlgebra R σ a) :
    (leftBasis σ a).repr z =
      (twistFinsuppEquiv σ).symm (faithfulRep σ a z (Finsupp.single 0 1)) := rfl

section BasisAndGrading
variable {σ : D ≃ₐ[R] D} {a : D}

@[simp, grind =] theorem leftBasis_apply (n : ℤ) : leftBasis σ a n = genPow σ a n := by
  have h : leftBasis σ a n = Finsupp.linearCombination D (genPow σ a) (Finsupp.single n 1) := rfl
  rw [h, Finsupp.linearCombination_single, one_smul]

@[simp, grind =] theorem leftBasis_repr_ι_mul_genPow (d : D) (n : ℤ) :
    (leftBasis σ a).repr (ι σ a d * genPow σ a n) = Finsupp.single n d := by
  rw [← smul_def, ← leftBasis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]

@[simp, grind =] theorem leftBasis_repr_ι (d : D) :
    (leftBasis σ a).repr (ι σ a d) = Finsupp.single 0 d := by
  simpa using leftBasis_repr_ι_mul_genPow (σ := σ) (a := a) d 0

@[simp, grind =] theorem leftBasis_repr_genPow (n : ℤ) :
    (leftBasis σ a).repr (genPow σ a n) = Finsupp.single n 1 := by
  simpa using leftBasis_repr_ι_mul_genPow (σ := σ) (a := a) 1 n

/-- Left normal-form expansion $z = \sum_{n \in \mathrm{supp}} \iota_D(c_n) v_n$. -/
theorem sum_leftBasis_repr (z : GeneralizedWeylAlgebra R σ a) :
    ∑ n ∈ ((leftBasis σ a).repr z).support,
      ι σ a ((leftBasis σ a).repr z n) * genPow σ a n = z := by
  have h := (leftBasis σ a).linearCombination_repr z
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [leftBasis_apply, smul_def] using h

/-- The canonical representation `faithfulRep σ a` of `D(σ, a)` on `ℤ →₀ D` is injective. -/
theorem faithfulRep_injective : Function.Injective (faithfulRep σ a) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  apply (leftBasis σ a).repr.injective
  rw [leftBasis_repr_eq_twist_symm, hz, LinearMap.zero_apply, map_zero, map_zero]

/-- The base-ring homomorphism `ι σ a : D →ₐ[R] GeneralizedWeylAlgebra R σ a` is injective. -/
theorem ι_injective : Function.Injective (ι σ a) := fun _ _ h ↦ by
  simpa using congrArg (fun z ↦ (leftBasis σ a).repr z 0) h

@[simp, grind =] theorem ι_eq_zero_iff {d : D} : ι σ a d = 0 ↔ d = 0 :=
  map_eq_zero_iff (ι σ a) ι_injective

@[simp, grind =] theorem ι_inj {d₁ d₂ : D} : ι σ a d₁ = ι σ a d₂ ↔ d₁ = d₂ := ι_injective.eq_iff
end BasisAndGrading

/-- Right `D`-basis coordinate equivalence `GeneralizedWeylAlgebra R σ a ≃ₗ[R] (ℤ →₀ D)`, expressing
every element uniquely as $\sum_{n \in \mathbb{Z}} v_n \iota_D(c_n)$. -/
noncomputable def rightRepr (σ : D ≃ₐ[R] D) (a : D) :
    GeneralizedWeylAlgebra R σ a ≃ₗ[R] (ℤ →₀ D) :=
  ((leftBasis σ a).repr.restrictScalars R).trans (twistFinsuppEquiv σ)

section RightReprLemmas
variable {σ : D ≃ₐ[R] D} {a : D}

@[simp, grind =] theorem rightRepr_genPow_mul_ι (n : ℤ) (d : D) :
    rightRepr σ a (genPow σ a n * ι σ a d) = Finsupp.single n d := by
  have hcancel : (σ ^ (-n)) ((σ ^ n) d) = d := by
    rw [← AlgEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]
  rw [genPow_mul_ι, rightRepr, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    leftBasis_repr_ι_mul_genPow, twistFinsuppEquiv_single, hcancel]

@[simp, grind =] theorem rightRepr_ι (d : D) : rightRepr σ a (ι σ a d) = Finsupp.single 0 d := by
  simpa using rightRepr_genPow_mul_ι (σ := σ) (a := a) 0 d

@[simp, grind =] theorem rightRepr_genPow (n : ℤ) :
    rightRepr σ a (genPow σ a n) = Finsupp.single n 1 := by
  simpa using rightRepr_genPow_mul_ι (σ := σ) (a := a) n 1

@[simp, grind =] theorem rightRepr_symm_single (n : ℤ) (d : D) :
    (rightRepr σ a).symm (Finsupp.single n d) = genPow σ a n * ι σ a d :=
  (rightRepr σ a).injective (by rw [LinearEquiv.apply_symm_apply, rightRepr_genPow_mul_ι])

/-- Explicit formula `(rightRepr σ a).symm c = ∑ n ∈ c.support, genPow σ a n * ι σ a (c n)`. -/
theorem rightRepr_symm_apply (c : ℤ →₀ D) :
    (rightRepr σ a).symm c = ∑ n ∈ c.support, genPow σ a n * ι σ a (c n) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  unfold Finsupp.sum; rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ rightRepr_symm_single n (c n)

/-- Right normal-form expansion $z = \sum_{n \in \mathrm{supp}} v_n \iota_D(c_n)$. -/
theorem sum_rightRepr (z : GeneralizedWeylAlgebra R σ a) :
    ∑ n ∈ (rightRepr σ a z).support, genPow σ a n * ι σ a (rightRepr σ a z n) = z := by
  rw [← rightRepr_symm_apply, LinearEquiv.symm_apply_apply]
end RightReprLemmas

/-- `R`-linear map $d \mapsto \iota_D(d) v_n$ parameterizing degree-`n` homogeneous elements. -/
@[expose] def gradedPieceMap (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    D →ₗ[R] GeneralizedWeylAlgebra R σ a where
  toFun d := ι σ a d * genPow σ a n
  map_add' d₁ d₂ := by rw [map_add, add_mul]
  map_smul' r d := by
    rw [RingHom.id_apply, AlgHom.map_smul_of_tower, Algebra.smul_def, Algebra.smul_def, mul_assoc]

@[simp] theorem gradedPieceMap_apply {σ : D ≃ₐ[R] D} {a : D} (n : ℤ) (d : D) :
    gradedPieceMap σ a n d = ι σ a d * genPow σ a n := rfl

/-- Homogeneous degree-`n` `R`-submodule $A_n := \iota_D(D) v_n \subseteq D(\sigma, a)$. -/
@[expose] def gradedPiece (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    Submodule R (GeneralizedWeylAlgebra R σ a) :=
  LinearMap.range (gradedPieceMap σ a n)

section GradedPieceLemmas
variable {σ : D ≃ₐ[R] D} {a : D}

@[grind =] theorem mem_gradedPiece_iff {n : ℤ} {z : GeneralizedWeylAlgebra R σ a} :
    z ∈ gradedPiece σ a n ↔ ∃ d : D, ι σ a d * genPow σ a n = z := Iff.rfl

@[simp] theorem ι_mul_genPow_mem_gradedPiece (d : D) (n : ℤ) :
    ι σ a d * genPow σ a n ∈ gradedPiece σ a n := ⟨d, rfl⟩

@[simp] theorem genPow_mul_ι_mem_gradedPiece (n : ℤ) (d : D) :
    genPow σ a n * ι σ a d ∈ gradedPiece σ a n := ⟨(σ ^ n) d, (genPow_mul_ι n d).symm⟩

/-- Right normal-form membership characterization $A_n = v_n \iota_D(D)$ for `gradedPiece`. -/
theorem mem_gradedPiece_iff_right {n : ℤ} {z : GeneralizedWeylAlgebra R σ a} :
    z ∈ gradedPiece σ a n ↔ ∃ d : D, genPow σ a n * ι σ a d = z := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨(σ ^ (-n)) d, ?_⟩, fun ⟨d, hd⟩ ↦ hd ▸ genPow_mul_ι_mem_gradedPiece n d⟩
  rw [← ι_mul_genPow]; exact hd

@[simp] theorem genPow_mem_gradedPiece (n : ℤ) : genPow σ a n ∈ gradedPiece σ a n :=
  ⟨1, by rw [gradedPieceMap_apply, map_one, one_mul]⟩

@[simp] theorem ι_mem_gradedPiece_zero (d : D) : ι σ a d ∈ gradedPiece σ a 0 :=
  ⟨d, by rw [gradedPieceMap_apply, genPow_zero, mul_one]⟩

@[simp] theorem x_mem_gradedPiece_one : x σ a ∈ gradedPiece σ a 1 :=
  ⟨1, by rw [gradedPieceMap_apply, map_one, one_mul, genPow_one]⟩

@[simp] theorem y_mem_gradedPiece_neg_one : y σ a ∈ gradedPiece σ a (-1) :=
  ⟨1, by rw [gradedPieceMap_apply, map_one, one_mul, genPow_neg_one]⟩
end GradedPieceLemmas

private lemma gradedPieceMap_injective (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    Function.Injective (gradedPieceMap σ a n) := fun d₁ d₂ h ↦ by
  simpa [gradedPieceMap_apply] using congrArg (fun z ↦ (leftBasis σ a).repr z n) h

/-- Canonical `R`-linear isomorphism $D \simeq_R A_n$ sending $d \mapsto \iota_D(d) v_n$. -/
noncomputable def gradedPieceEquiv (σ : D ≃ₐ[R] D) (a : D) (n : ℤ) :
    D ≃ₗ[R] gradedPiece σ a n :=
  LinearEquiv.ofInjective (gradedPieceMap σ a n) (gradedPieceMap_injective σ a n)

@[simp] theorem coe_gradedPieceEquiv_apply {σ : D ≃ₐ[R] D} {a : D} (n : ℤ) (d : D) :
    (gradedPieceEquiv σ a n d : GeneralizedWeylAlgebra R σ a) = ι σ a d * genPow σ a n :=
  (LinearEquiv.ofInjective_apply (gradedPieceMap σ a n) d).trans (gradedPieceMap_apply n d)

variable (R) in
/-- Constructive `DirectSum.Decomposition` of `GeneralizedWeylAlgebra R σ a` into `gradedPiece`. -/
noncomputable instance instDecompositionGradedPiece (σ : D ≃ₐ[R] D) (a : D) :
    DirectSum.Decomposition (gradedPiece σ a) :=
  let decomp : GeneralizedWeylAlgebra R σ a →ₗ[R] ⨁ n : ℤ, gradedPiece σ a n :=
    (Finsupp.lsum R fun n ↦ (DirectSum.lof R ℤ (fun i ↦ gradedPiece σ a i) n).comp
      (gradedPieceEquiv σ a n).toLinearMap).comp
      ((leftBasis σ a).repr.restrictScalars R).toLinearMap
  { decompose' := decomp
    left_inv z := by
      change DirectSum.coeLinearMap (gradedPiece σ a) (decomp z) = z
      conv_rhs => rw [← sum_leftBasis_repr z]
      simp only [decomp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.restrictScalars_apply]
      conv_lhs => rw [← Finsupp.sum_single ((leftBasis σ a).repr z)]
      unfold Finsupp.sum; rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp
    right_inv x := by
      change decomp (DirectSum.coeAddMonoidHom (gradedPiece σ a) x) = x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of n z =>
        rcases z with ⟨_, d, rfl⟩
        have heq : gradedPieceEquiv σ a n d = ⟨gradedPieceMap σ a n d, ⟨d, rfl⟩⟩ :=
          Subtype.ext (by simp)
        simp [decomp, heq, DirectSum.lof_eq_of]
      | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂] }

/-- `GeneralizedWeylAlgebra R σ a` is the internal direct sum $\bigoplus_{n \in \mathbb{Z}} A_n$ of
`gradedPiece σ a`. -/
theorem isInternal_gradedPiece {σ : D ≃ₐ[R] D} {a : D} :
    DirectSum.IsInternal (gradedPiece σ a) :=
  DirectSum.Decomposition.isInternal (gradedPiece σ a)

variable (R) in
/-- Multiplicative `SetLike.GradedMonoid` structure on `gradedPiece σ a`. -/
instance instGradedMonoid (σ : D ≃ₐ[R] D) (a : D) : SetLike.GradedMonoid (gradedPiece σ a) where
  one_mem := ⟨1, by rw [gradedPieceMap_apply, map_one, one_mul, genPow_zero]⟩
  mul_mem m n {z₁ z₂} hz₁ hz₂ := by
    rcases hz₁ with ⟨c, rfl⟩; rcases hz₂ with ⟨d, rfl⟩
    rw [gradedPieceMap_apply, gradedPieceMap_apply, ι_mul_genPow_mul_ι_mul_genPow]
    exact ι_mul_genPow_mem_gradedPiece _ _

variable (R) in
/-- Internal $\mathbb{Z}$-graded `R`-algebra structure (`GradedAlgebra`) on `D(σ, a)`. -/
noncomputable instance instGradedAlgebra (σ : D ≃ₐ[R] D) (a : D) :
    GradedAlgebra (gradedPiece σ a) := {}
end GradedBasis

section DomainAndSharpness
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D] {σ : D ≃ₐ[R] D} {a : D}

/-- Over `[Nontrivial D]`, `GeneralizedWeylAlgebra R σ a` is nontrivial (`1 ≠ 0`). -/
instance nontrivial [Nontrivial D] : Nontrivial (GeneralizedWeylAlgebra R σ a) :=
  ι_injective.nontrivial

/-- Over `[Nontrivial D]`, every generator power `genPow σ a n` is nonzero. -/
theorem genPow_ne_zero [Nontrivial D] (n : ℤ) : genPow σ a n ≠ 0 := fun h ↦ by
  have hrepr := congrArg (fun z ↦ (leftBasis σ a).repr z n) h; simp at hrepr

/-- Over `[Nontrivial D]`, `x σ a ≠ 0` in `GeneralizedWeylAlgebra R σ a` (even at `a = 0`). -/
theorem x_ne_zero [Nontrivial D] : x σ a ≠ 0 := by rw [← genPow_one]; exact genPow_ne_zero 1

/-- Over `[Nontrivial D]`, `y σ a ≠ 0` in `GeneralizedWeylAlgebra R σ a` (even at `a = 0`). -/
theorem y_ne_zero [Nontrivial D] : y σ a ≠ 0 := by rw [← genPow_neg_one]; exact genPow_ne_zero (-1)

/-- At `a = 0`, the generators satisfy $y x = 0$ in `GeneralizedWeylAlgebra R σ 0`. -/
theorem y_mul_x_eq_zero : y σ (0 : D) * x σ (0 : D) = 0 := by simp

/-- At `a = 0`, the generators satisfy $x y = 0$ in `GeneralizedWeylAlgebra R σ 0`. -/
theorem x_mul_y_eq_zero : x σ (0 : D) * y σ (0 : D) = 0 := by simp

/-- Sharpness at `a = 0`: `GeneralizedWeylAlgebra R σ 0` is never a domain. -/
theorem not_isDomain_zero : ¬ IsDomain (GeneralizedWeylAlgebra R σ 0) := by
  intro _
  have : Nontrivial D := ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := GeneralizedWeylAlgebra R σ 0) <| by
    rw [← map_one (ι σ (0 : D)), h10, map_zero]⟩⟩
  rcases mul_eq_zero.mp (y_mul_x_eq_zero (R := R) (σ := σ)) with hy | hx
  · exact y_ne_zero hy
  · exact x_ne_zero hx

/-- Bavula's domain theorem: when `D` is an integral domain (`[IsDomain D]`) and `a ≠ 0`,
`GeneralizedWeylAlgebra R σ a` is a domain (`IsDomain`). -/
theorem isDomain [IsDomain D] (ha : a ≠ 0) : IsDomain (GeneralizedWeylAlgebra R σ a) := by
  have : NoZeroDivisors (GeneralizedWeylAlgebra R σ a) := by
    refine ⟨fun {u w} huw ↦ ?_⟩
    by_contra! hne; rcases hne with ⟨hu, hw⟩
    let cu : ℤ →₀ D := (leftBasis σ a).repr u
    let cw : ℤ →₀ D := (leftBasis σ a).repr w
    have hcu : cu.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc ↦
      hu ((leftBasis σ a).repr.injective (hc.trans (map_zero _).symm))
    have hcw : cw.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc ↦
      hw ((leftBasis σ a).repr.injective (hc.trans (map_zero _).symm))
    let m₀ : ℤ := cu.support.max' hcu; let n₀ : ℤ := cw.support.max' hcw
    have hm₀_mem : m₀ ∈ cu.support := Finset.max'_mem cu.support hcu
    have hn₀_mem : n₀ ∈ cw.support := Finset.max'_mem cw.support hcw
    have hcu_ne : cu m₀ ≠ 0 := Finsupp.mem_support_iff.mp hm₀_mem
    have hcw_ne : cw n₀ ≠ 0 := Finsupp.mem_support_iff.mp hn₀_mem
    have hexpand : u * w = ∑ m ∈ cu.support, ∑ n ∈ cw.support,
        ι σ a (cu m * (σ ^ m) (cw n) * mulFactor σ a m n) * genPow σ a (m + n) := by
      conv_lhs => rw [← sum_leftBasis_repr u, ← sum_leftBasis_repr w]
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
        ι_mul_genPow_mul_ι_mul_genPow (cu m) (cw n) m n
    let proj : GeneralizedWeylAlgebra R σ a →ₗ[D] D :=
      (FunLike.evalLinearMap D (ℤ →₀ D) (m₀ + n₀)).comp (leftBasis σ a).repr.toLinearMap
    have htop := congrArg proj (huw.symm.trans hexpand)
    rw [map_zero, map_sum] at htop
    have houter : (∑ m ∈ cu.support, proj (∑ n ∈ cw.support,
        ι σ a (cu m * (σ ^ m) (cw n) * mulFactor σ a m n) * genPow σ a (m + n))) =
        cu m₀ * (σ ^ m₀) (cw n₀) * mulFactor σ a m₀ n₀ := by
      rw [Finset.sum_eq_single m₀]
      · rw [map_sum, Finset.sum_eq_single n₀]
        · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
            leftBasis_repr_ι_mul_genPow, Finsupp.single_eq_same]
        · intro n hn hne_n
          have hlt : m₀ + n ≠ m₀ + n₀ := by have := Finset.le_max' cw.support n hn; omega
          rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
            leftBasis_repr_ι_mul_genPow, Finsupp.single_eq_of_ne hlt.symm]
        · intro habs; exact absurd hn₀_mem habs
      · intro m hm hne_m; rw [map_sum]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hlt : m + n ≠ m₀ + n₀ := by
          have := Finset.le_max' cu.support m hm; have := Finset.le_max' cw.support n hn; omega
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
          leftBasis_repr_ι_mul_genPow, Finsupp.single_eq_of_ne hlt.symm]
      · intro habs; exact absurd hm₀_mem habs
    rw [houter] at htop
    have hσ_ne : (σ ^ m₀) (cw n₀) ≠ 0 := fun h0 ↦
      hcw_ne ((σ ^ m₀).injective (h0.trans (map_zero _).symm))
    exact mul_ne_zero (mul_ne_zero hcu_ne hσ_ne) (mulFactor_ne_zero ha m₀ n₀) htop.symm
  exact NoZeroDivisors.to_isDomain (GeneralizedWeylAlgebra R σ a)

variable (R σ a) in
/-- Typeclass wrapper around `GeneralizedWeylAlgebra.isDomain` when `[NeZero a]` is available. -/
instance instIsDomainOfNeZero [IsDomain D] [NeZero a] :
    IsDomain (GeneralizedWeylAlgebra R σ a) :=
  isDomain (NeZero.ne a)
end DomainAndSharpness

section WeylBenchmark
variable {R : Type*} [CommRing R]

variable (R) in
/-- Canonical shift automorphism $\sigma(X) = X - 1$ of `Polynomial R` over `[CommRing R]`. -/
@[expose] noncomputable def polynomialShiftSubOne : Polynomial R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial R))
    (Polynomial.aeval (Polynomial.X + 1 : Polynomial R)) (by ext; simp) (by ext; simp)

@[simp, grind =] theorem polynomialShiftSubOne_X :
    polynomialShiftSubOne R Polynomial.X = Polynomial.X - 1 := by simp [polynomialShiftSubOne]

@[simp, grind =] theorem polynomialShiftSubOne_symm_X :
    (polynomialShiftSubOne R).symm Polynomial.X = Polynomial.X + 1 := by
  simp [polynomialShiftSubOne]

@[simp, grind =] theorem polynomialShiftSubOne_C (r : R) :
    polynomialShiftSubOne R (Polynomial.C r) = Polynomial.C r := by simp [polynomialShiftSubOne]

variable (R) in
/-- Benchmark Weyl-algebra realization: in $R[X](\sigma, X)$ with $\sigma(X) = X - 1$ over any
`[CommRing R]`, the canonical generators satisfy $y x - x y = 1$. -/
theorem y_mul_x_sub_x_mul_y_polynomialShiftSubOne :
    y (polynomialShiftSubOne R) (Polynomial.X : Polynomial R) *
        x (polynomialShiftSubOne R) (Polynomial.X : Polynomial R) -
      x (polynomialShiftSubOne R) (Polynomial.X : Polynomial R) *
        y (polynomialShiftSubOne R) (Polynomial.X : Polynomial R) = 1 := by
  rw [y_mul_x, x_mul_y, polynomialShiftSubOne_X, ← map_sub, sub_sub_cancel, map_one]

variable (R) in
/-- Over `[CommRing R] [Nontrivial R]`, `x` and `y` in $R[X](\sigma, X)$ do not commute. -/
theorem not_commute_x_y_polynomialShiftSubOne [Nontrivial R] :
    ¬ Commute (x (polynomialShiftSubOne R) (Polynomial.X : Polynomial R))
        (y (polynomialShiftSubOne R) (Polynomial.X : Polynomial R)) := fun hcomm ↦
  one_ne_zero (α := GeneralizedWeylAlgebra R (polynomialShiftSubOne R) Polynomial.X) <| by
    rw [← y_mul_x_sub_x_mul_y_polynomialShiftSubOne R, hcomm.eq, sub_self]

variable (R) in
/-- Over any integral domain `R` (`[CommRing R] [IsDomain R]`), $R[X](\sigma, X)$ is a domain. -/
theorem isDomain_polynomialShiftSubOne [IsDomain R] :
    IsDomain (GeneralizedWeylAlgebra R (polynomialShiftSubOne R) Polynomial.X) :=
  isDomain Polynomial.X_ne_zero
end WeylBenchmark

end GeneralizedWeylAlgebra

end RingTheory

end PaperLib
