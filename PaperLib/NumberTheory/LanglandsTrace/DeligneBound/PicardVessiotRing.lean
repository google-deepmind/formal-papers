module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.Derivation.Determinant
import TauCeti.RingTheory.Derivation.Nilpotent
import TauCeti.RingTheory.Derivation.Quotient

/-!
# Picard–Vessiot Ring Construction and Differential Modules

This file develops the differential-module and Picard–Vessiot ring foundations for linear
differential systems `D(Y) = A * Y` over a differential field `(L, D)` whose field of constants
`K` is algebraically closed of characteristic zero:
1. Differential modules (`Dwork.DiffMod`, `Dwork.DiffSubmodule`, `Dwork.IsDiffSemisimple`,
   `Dwork.IsDiffIrreducible`), operations, horizontal sections, and nondegeneracy of the
   horizontal pairing on semisimple modules.
2. Derivation tools (`Dwork.IsDiffIdeal`, `Dwork.IsSimpleDiffRing`,
   `Dwork.isDomain_of_isSimpleDiffRing`, `Dwork.wronskian_linearIndep`).
3. Picard–Vessiot ring and field construction (`Dwork.PVRing`, `Dwork.pvDeriv`,
   `Dwork.pvFundMat`, `Dwork.pvFundMatInv`, `Dwork.PVFrac`, `Dwork.pvFracDeriv`), simplicity,
   integrity, and no new constants (`Dwork.const_eq_K_pvRing`, `Dwork.const_eq_K_pvFrac`).
-/

public section

open scoped TensorProduct Matrix

namespace Dwork

/-! ### Section 1: Differential fields and differential modules -/

section DiffModSection

/-- A `K`-derivation `D` on a field `L` has constant field `K` if every `x : L` with `D x = 0`
lies in the image of `algebraMap K L`. -/
@[expose] def IsConstField (K L : Type*) [Field K] [Field L] [Algebra K L]
    (D : Derivation K L L) : Prop :=
  ∀ x : L, D x = 0 → x ∈ Set.range (algebraMap K L)

/-- A differential module over `(L, D)` is an `L`-module `M` equipped with an additive operator
`nabla : M →+ M` satisfying `nabla (f • m) = D f • m + f • nabla m`. -/
structure DiffMod (K L : Type*) [Field K] [Field L] [Algebra K L]
    (D : Derivation K L L) (M : Type*) [AddCommGroup M] [Module L M] where
  /-- The connection / differential operator on `M`. -/
  nabla : M →+ M
  /-- The Leibniz rule over `(L, D)`. -/
  leibniz : ∀ (f : L) (m : M), nabla (f • m) = D f • m + f • nabla m

namespace DiffMod

variable {K L M M₁ M₂ : Type*} [Field K] [Field L] [Algebra K L] {D : Derivation K L L}
variable [AddCommGroup M] [Module L M]
variable [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]

@[simp]
lemma nabla_smul (dM : DiffMod K L D M) (f : L) (m : M) :
    dM.nabla (f • m) = D f • m + f • dM.nabla m := dM.leibniz f m

lemma nabla_smul_const (dM : DiffMod K L D M) (c : K) (m : M) :
    dM.nabla ((algebraMap K L c) • m) = (algebraMap K L c) • dM.nabla m := by
  rw [dM.leibniz, D.map_algebraMap, zero_smul, zero_add]

/-- The differential module on `Fin n → L` for `D(v) = A *ᵥ v`:
`(nabla v) i = D (v i) - ∑ j, A i j * v j`. -/
@[expose] def ofMatrix {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    DiffMod K L D (Fin n → L) where
  nabla :=
    { toFun := fun v i => D (v i) - ∑ j, A i j * v j
      map_zero' := by ext i; simp
      map_add' := fun u v => by
        ext i; simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring }
  leibniz := fun f v => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      D.leibniz, smul_eq_mul]
    have hsum : ∑ j, A i j * (f * v j) = f * ∑ j, A i j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring

@[simp]
lemma ofMatrix_nabla {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (v : Fin n → L) (i : Fin n) :
    (ofMatrix D A).nabla v i = D (v i) - ∑ j, A i j * v j := rfl

/-- Connection matrix of a finite-dimensional differential module relative to a basis `b`,
characterized by `dM.nabla (b j) = - ∑ i, toMatrix dM b i j • b i`. -/
noncomputable def toMatrix {n : ℕ} (dM : DiffMod K L D M) (b : Module.Basis (Fin n) L M) :
    Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j => -(b.repr (dM.nabla (b j)) i)

lemma toMatrix_apply {n : ℕ} (dM : DiffMod K L D M) (b : Module.Basis (Fin n) L M) (i j : Fin n) :
    dM.toMatrix b i j = -(b.repr (dM.nabla (b j)) i) := by rfl

lemma repr_nabla_eq_ofMatrix {n : ℕ} (dM : DiffMod K L D M) (b : Module.Basis (Fin n) L M)
    (m : M) (i : Fin n) :
    b.repr (dM.nabla m) i = (ofMatrix D (dM.toMatrix b)).nabla (b.repr m) i := by
  have hm : b.repr (dM.nabla m) =
      ∑ j : Fin n, (D (b.repr m j) • Finsupp.single j (1 : L) +
        b.repr m j • b.repr (dM.nabla (b j))) := by
    conv_lhs => rw [← b.sum_repr m, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dM.nabla_smul, map_add, map_smul, map_smul, b.repr_self]
  rw [hm]
  have happ : (∑ j : Fin n, (D (b.repr m j) • Finsupp.single j (1 : L) +
      b.repr m j • b.repr (dM.nabla (b j)))) i =
      ∑ j : Fin n, ((D (b.repr m j) • Finsupp.single j (1 : L) +
        b.repr m j • b.repr (dM.nabla (b j))) i) :=
    map_sum (FunLike.evalAddMonoidHom (Fin n →₀ L) i) _ _
  rw [happ]
  simp only [add_apply, smul_apply, smul_eq_mul, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ofMatrix_nabla, toMatrix_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Tensor product of two differential modules over `(L, D)`. -/
noncomputable def tensorProduct (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂) :
    DiffMod K L D (M₁ ⊗[L] M₂) where
  nabla := TensorProduct.liftAddHom
    { toFun := fun m₁ =>
        { toFun := fun m₂ => dM₁.nabla m₁ ⊗ₜ[L] m₂ + m₁ ⊗ₜ[L] dM₂.nabla m₂
          map_zero' := by simp
          map_add' := fun x y => by simp only [map_add, TensorProduct.tmul_add]; abel }
      map_zero' := by ext m₂; simp
      map_add' := fun x y => by
        ext m₂
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          map_add, TensorProduct.add_tmul]
        abel }
    (fun r m₁ m₂ => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, nabla_smul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul]
      abel)
  leibniz := fun f t => by
    induction t using TensorProduct.inductionOn with
    | tmul m₁ m₂ =>
      change TensorProduct.liftAddHom _ _ (f • (m₁ ⊗ₜ[L] m₂)) = _
      rw [TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, nabla_smul, TensorProduct.add_tmul,
        ← TensorProduct.smul_tmul']
      abel
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

@[simp]
lemma tensorProduct_nabla_tmul (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (m₁ : M₁) (m₂ : M₂) :
    (dM₁.tensorProduct dM₂).nabla (m₁ ⊗ₜ[L] m₂) =
      dM₁.nabla m₁ ⊗ₜ[L] m₂ + m₁ ⊗ₜ[L] dM₂.nabla m₂ := by rfl

/-- Dual differential module on `Module.Dual L M` with `(nabla φ) m = D (φ m) - φ (nabla m)`. -/
@[expose] def dual (dM : DiffMod K L D M) : DiffMod K L D (Module.Dual L M) where
  nabla :=
    { toFun := fun φ =>
        { toFun := fun m => D (φ m) - φ (dM.nabla m)
          map_add' := fun x y => by simp only [map_add]; ring
          map_smul' := fun f m => by
            simp only [map_smul, RingHom.id_apply, D.leibniz, nabla_smul, map_add, smul_eq_mul]
            ring }
      map_zero' := by ext m; simp
      map_add' := fun φ ψ => by
        ext m; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]; ring }
  leibniz := fun f φ => by
    ext m
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, LinearMap.add_apply, D.leibniz, smul_eq_mul]
    ring

@[simp]
lemma dual_nabla_apply (dM : DiffMod K L D M) (φ : Module.Dual L M) (m : M) :
    dM.dual.nabla φ m = D (φ m) - φ (dM.nabla m) := rfl

/-- Direct product of two differential modules over `(L, D)`. -/
@[expose] def prod (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂) :
    DiffMod K L D (M₁ × M₂) where
  nabla := dM₁.nabla.prodMap dM₂.nabla
  leibniz := fun f m => by
    ext
    · exact dM₁.leibniz f m.1
    · exact dM₂.leibniz f m.2

@[simp]
lemma prod_nabla (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂) (m : M₁ × M₂) :
    (dM₁.prod dM₂).nabla m = (dM₁.nabla m.1, dM₂.nabla m.2) := rfl

/-- The `K`-vector space of horizontal sections `{m : M | dM.nabla m = 0}`. -/
@[expose] def horizontal [Module K M] [IsScalarTower K L M] (dM : DiffMod K L D M) :
    Submodule K M where
  carrier := {m : M | dM.nabla m = 0}
  zero_mem' := dM.nabla.map_zero
  add_mem' := fun {a b} ha hb => by
    change dM.nabla a = 0 at ha; change dM.nabla b = 0 at hb
    change dM.nabla (a + b) = 0; rw [map_add, ha, hb, add_zero]
  smul_mem' := fun c {a} ha => by
    change dM.nabla a = 0 at ha
    change dM.nabla (c • a) = 0
    rw [← algebraMap_smul L c a, dM.nabla_smul_const, ha, smul_zero]

@[simp]
lemma mem_horizontal [Module K M] [IsScalarTower K L M] (dM : DiffMod K L D M) {m : M} :
    m ∈ dM.horizontal ↔ dM.nabla m = 0 := Iff.rfl

end DiffMod

/-- A differential submodule of `(M, dM)` is an `L`-submodule stable under `dM.nabla`. -/
@[ext]
structure DiffSubmodule {K L M : Type*} [Field K] [Field L] [Algebra K L] {D : Derivation K L L}
    [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) where
  /-- The underlying `L`-submodule. -/
  toSubmodule : Submodule L M
  /-- Closure under `dM.nabla`. -/
  nabla_mem' : ∀ ⦃m : M⦄, m ∈ toSubmodule → dM.nabla m ∈ toSubmodule

namespace DiffSubmodule

variable {K L M : Type*} [Field K] [Field L] [Algebra K L] {D : Derivation K L L}
variable [AddCommGroup M] [Module L M] {dM : DiffMod K L D M}

instance : SetLike (DiffSubmodule dM) M where
  coe N := N.toSubmodule
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr; exact SetLike.coe_injective h

@[simp]
lemma mem_toSubmodule (N : DiffSubmodule dM) {m : M} : m ∈ N.toSubmodule ↔ m ∈ N := Iff.rfl

lemma nabla_mem (N : DiffSubmodule dM) {m : M} (hm : m ∈ N) : dM.nabla m ∈ N := N.nabla_mem' hm

instance : Lattice (DiffSubmodule dM) where
  le N₁ N₂ := N₁.toSubmodule ≤ N₂.toSubmodule
  le_refl _ := le_refl _
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := DiffSubmodule.ext (le_antisymm h₁ h₂)
  inf N₁ N₂ := ⟨N₁.toSubmodule ⊓ N₂.toSubmodule,
    fun _ hm => ⟨N₁.nabla_mem hm.1, N₂.nabla_mem hm.2⟩⟩
  sup N₁ N₂ := ⟨N₁.toSubmodule ⊔ N₂.toSubmodule, fun m hm => by
    rw [Submodule.mem_sup] at hm ⊢
    rcases hm with ⟨x, hx, y, hy, rfl⟩
    exact ⟨dM.nabla x, N₁.nabla_mem hx, dM.nabla y, N₂.nabla_mem hy, (map_add _ x y).symm⟩⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂

instance : BoundedOrder (DiffSubmodule dM) where
  bot := ⟨⊥, fun m hm => by rw [Submodule.mem_bot] at hm ⊢; rw [hm, map_zero]⟩
  top := ⟨⊤, fun _ _ => trivial⟩
  bot_le N := @bot_le (Submodule L M) _ _ N.toSubmodule
  le_top N := @le_top (Submodule L M) _ _ N.toSubmodule

@[simp] lemma toSubmodule_bot : (⊥ : DiffSubmodule dM).toSubmodule = ⊥ := by rfl

@[simp] lemma toSubmodule_top : (⊤ : DiffSubmodule dM).toSubmodule = ⊤ := by rfl

@[simp] lemma toSubmodule_inf (N₁ N₂ : DiffSubmodule dM) :
    (N₁ ⊓ N₂).toSubmodule = N₁.toSubmodule ⊓ N₂.toSubmodule := by rfl

@[simp] lemma toSubmodule_sup (N₁ N₂ : DiffSubmodule dM) :
    (N₁ ⊔ N₂).toSubmodule = N₁.toSubmodule ⊔ N₂.toSubmodule := by rfl

lemma isCompl_iff_toSubmodule (N₁ N₂ : DiffSubmodule dM) :
    IsCompl N₁ N₂ ↔ IsCompl N₁.toSubmodule N₂.toSubmodule := by
  have hinj : Function.Injective (DiffSubmodule.toSubmodule (dM := dM)) := fun _ _ h =>
    DiffSubmodule.ext h
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← hinj.eq_iff,
    toSubmodule_inf, toSubmodule_sup, toSubmodule_bot, toSubmodule_top]

/-- Restrict a differential module structure to a differential submodule. -/
@[expose] def restrict (N : DiffSubmodule dM) : DiffMod K L D N.toSubmodule where
  nabla :=
    { toFun := fun x => ⟨dM.nabla x.val, N.nabla_mem x.property⟩
      map_zero' := Subtype.ext dM.nabla.map_zero
      map_add' := fun x y => Subtype.ext (dM.nabla.map_add x.val y.val) }
  leibniz := fun f x => Subtype.ext (dM.leibniz f x.val)

end DiffSubmodule

/-- A differential module is semisimple if every differential submodule has a complementary
differential submodule. -/
@[expose] def IsDiffSemisimple {K L M : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) : Prop :=
  ∀ N : DiffSubmodule dM, ∃ N' : DiffSubmodule dM, N ⊓ N' = ⊥ ∧ N ⊔ N' = ⊤

/-- A differential module is irreducible if it is nontrivial and has only trivial differential
submodules. -/
@[expose] def IsDiffIrreducible {K L M : Type*} [Field K] [Field L] [Algebra K L]
    {D : Derivation K L L} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) : Prop :=
  Nontrivial M ∧ ∀ N : DiffSubmodule dM, N = ⊥ ∨ N = ⊤

/-- On a semisimple differential module, every nonzero horizontal section pairs nontrivially with
some horizontal section of the dual differential module. -/
theorem horizontal_pairing_nondegenerate_of_isDiffSemisimple {K L M : Type*}
    [Field K] [Field L] [Algebra K L] {D : Derivation K L L}
    [AddCommGroup M] [Module L M] [Module K M] [IsScalarTower K L M]
    {dM : DiffMod K L D M} (hss : IsDiffSemisimple dM)
    {v : M} (hv : v ∈ dM.horizontal) (hv0 : v ≠ 0) :
    ∃ φ ∈ dM.dual.horizontal, φ v ≠ 0 := by
  let N : DiffSubmodule dM :=
    { toSubmodule := Submodule.span L {v}
      nabla_mem' := fun m hm => by
        rcases Submodule.mem_span_singleton.mp hm with ⟨f, rfl⟩
        rw [dM.nabla_smul, hv, smul_zero, add_zero]
        exact Submodule.mem_span_singleton.mpr ⟨D f, rfl⟩ }
  obtain ⟨W, hinf, hsup⟩ := hss N
  have hcompl : IsCompl N.toSubmodule W.toSubmodule :=
    (DiffSubmodule.isCompl_iff_toSubmodule N W).mp
      (isCompl_iff.mpr ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩)
  let proj : M →ₗ[L] N.toSubmodule := N.toSubmodule.projectionOnto W.toSubmodule hcompl
  let coord : N.toSubmodule →ₗ[L] L :=
    (LinearEquiv.toSpanNonzeroSingleton L M v hv0).symm.toLinearMap
  let φ : Module.Dual L M := coord.comp proj
  have hφv : φ v = 1 := by
    have hvN : v ∈ N.toSubmodule := Submodule.subset_span (Set.mem_singleton v)
    change coord (N.toSubmodule.projectionOnto W.toSubmodule hcompl
      (⟨v, hvN⟩ : N.toSubmodule)) = 1
    rw [Submodule.projectionOnto_apply_left hcompl ⟨v, hvN⟩]
    exact (LinearEquiv.symm_apply_eq _).mpr (by ext; simp [LinearEquiv.toSpanNonzeroSingleton])
  have hφW : ∀ w ∈ W, φ w = 0 := fun w hw => by
    change coord (N.toSubmodule.projectionOnto W.toSubmodule hcompl
      (⟨w, hw⟩ : W.toSubmodule)) = 0
    rw [Submodule.projectionOnto_apply_right hcompl ⟨w, hw⟩, map_zero]
  refine ⟨φ, ?_, by rw [hφv]; exact one_ne_zero⟩
  rw [DiffMod.mem_horizontal]
  ext m
  have hm : m ∈ N.toSubmodule ⊔ W.toSubmodule := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hm with ⟨x, hxN, w, hwW, rfl⟩
  rcases Submodule.mem_span_singleton.mp hxN with ⟨f, rfl⟩
  have hdv : dM.nabla v = 0 := hv
  simp [DiffMod.dual_nabla_apply, hφv, hdv, hφW w hwW, hφW (dM.nabla w) (W.nabla_mem hwW)]

end DiffModSection

/-! ### Section 2: Derivation tools, simple differential rings, and Wronskian independence -/

section DerivationTools

private lemma deriv_det_of_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (D : Derivation R S S) (A M : Matrix (Fin n) (Fin n) S)
    (hDM : ∀ i j, D (M i j) = ∑ k, A i k * M k j) :
    D M.det = A.trace * M.det := by
  have hmap : M.map D = A * M := by ext i j; exact hDM i j
  rw [Derivation.leibniz_det, hmap, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    mul_comm]

/-- An ideal `I` of `S` is a differential ideal for `D` if `D` maps `I` into `I`. -/
@[expose] def IsDiffIdeal {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (I : Ideal S) : Prop :=
  ∀ ⦃x : S⦄, x ∈ I → D x ∈ I

/-- A differential ring `(S, D)` is simple if `S` is nontrivial and its only differential ideals
are `⊥` and `⊤`. -/
@[expose] def IsSimpleDiffRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) : Prop :=
  Nontrivial S ∧ ∀ I : Ideal S, IsDiffIdeal D I → I = ⊥ ∨ I = ⊤

private lemma isDiffIdeal_nilradical {K S : Type*} [Field K] [CharZero K] [CommRing S]
    [Algebra K S] (D : Derivation K S S) : IsDiffIdeal D (nilradical S) := by
  let : Algebra ℚ S := ((algebraMap K S).comp (algebraMap ℚ K)).toAlgebra
  exact fun _ hx => Derivation.isNilpotent_apply_of_isNilpotent D hx

/-- Every simple Noetherian differential ring of characteristic zero is an integral domain. -/
theorem isDomain_of_isSimpleDiffRing {K S : Type*} [Field K] [CharZero K] [CommRing S]
    [Algebra K S] [IsNoetherianRing S] (D : Derivation K S S) (hS : IsSimpleDiffRing D) :
    IsDomain S := by
  classical
  have : Nontrivial S := hS.1
  have hnil_bot : nilradical S = ⊥ :=
    (hS.2 (nilradical S) (isDiffIdeal_nilradical D)).resolve_right fun htop => by
      rcases (htop ▸ Submodule.mem_top : (1 : S) ∈ nilradical S) with ⟨k, hk⟩
      rw [one_pow] at hk; exact one_ne_zero hk
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal S
  have : M.IsPrime := hMmax.isPrime
  obtain ⟨p, hpmin, _⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := M) bot_le
  have hp_prime : p.IsPrime := hpmin.1.1
  have hfin : (minimalPrimes S).Finite := minimalPrimes.finite_of_isNoetherianRing S
  have hpick : ∀ q : hfin.toFinset.erase p, ∃ s ∈ q.val, s ∉ p := fun ⟨q, hq⟩ => by
    have hqne : q ≠ p := Finset.ne_of_mem_erase hq
    have hqmin : q ∈ minimalPrimes S := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hq)
    by_contra h; push Not at h
    have hle : q ≤ p := h
    exact hqne (le_antisymm hle (hpmin.2 ⟨hqmin.1.1, bot_le⟩ hle))
  choose s hs_mem hs_notmem using hpick
  let prod_s : S := ∏ q : hfin.toFinset.erase p, s q
  have hprod_notmem : prod_s ∉ p := fun hmem => by
    obtain ⟨q, -, hqm⟩ := hp_prime.prod_mem_iff.mp hmem
    exact hs_notmem q hqm
  have hprod_mul : ∀ x ∈ p, prod_s * x = 0 := fun x hx => by
    have hmem : prod_s * x ∈ sInf (minimalPrimes S) := by
      rw [Submodule.mem_sInf]
      intro q hq
      by_cases hqp : q = p
      · exact hqp ▸ Ideal.mul_mem_left p prod_s hx
      · have hqer : q ∈ hfin.toFinset.erase p :=
          Finset.mem_erase.mpr ⟨hqp, hfin.mem_toFinset.mpr hq⟩
        rcases Finset.dvd_prod_of_mem s (Finset.mem_univ (⟨q, hqer⟩ : hfin.toFinset.erase p)) with
          ⟨t, ht⟩
        dsimp only [prod_s]
        rw [ht, mul_assoc]; exact Ideal.mul_mem_right _ q (hs_mem ⟨q, hqer⟩)
    have hsInf : sInf (minimalPrimes S) = nilradical S := by
      change sInf (⊥ : Ideal S).minimalPrimes = nilradical S
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_eq_sInf, nilradical_eq_sInf]
      exact congrArg sInf (by ext q; simp)
    rw [hsInf, hnil_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hp_diff : IsDiffIdeal D p := fun x hx => by
    have h0 : D (prod_s * x) = 0 := by rw [hprod_mul x hx, map_zero]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have hmem : prod_s * D x ∈ p := by
      rw [eq_neg_of_add_eq_zero_left h0]
      exact p.neg_mem (Ideal.mul_mem_right _ p hx)
    exact (hp_prime.mem_or_mem hmem).resolve_left hprod_notmem
  have hp_bot : p = ⊥ := (hS.2 p hp_diff).resolve_right hp_prime.ne_top
  rw [hp_bot] at hp_prime
  exact IsDomain.of_bot_isPrime S

/-- **Wronskian linear independence**: over a simple differential ring `(S, D_S)` whose constants
are `K`, any `K`-linearly independent family of horizontal elements in a differential `S`-module
`M` is `S`-linearly independent. -/
theorem wronskian_linearIndep {K S M ι : Type*} [Field K] [CommRing S] [Algebra K S]
    (D_S : Derivation K S S) (hS : IsSimpleDiffRing D_S)
    (hconstS : ∀ r : S, D_S r = 0 → r ∈ Set.range (algebraMap K S))
    [AddCommGroup M] [Module S M] [Module K M] [IsScalarTower K S M]
    (D_M : M →+ M) (hleib : ∀ (r : S) (m : M), D_M (r • m) = D_S r • m + r • D_M m)
    {a : ι → M} (ha_hor : ∀ i, D_M (a i) = 0) (ha_indep : LinearIndependent K a) :
    LinearIndependent S a := by
  classical
  have : Nontrivial S := hS.1
  have hmain : ∀ m : ℕ, ∀ (s : Finset ι) (f : ι → S),
      s.card = m → ∑ i ∈ s, f i • a i = 0 → ∀ i ∈ s, f i = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s f hcard hsum i₀ hi₀
      by_contra hfi0
      let I : Ideal S :=
        { carrier := {r : S | ∃ g : ι → S, g i₀ = r ∧ ∑ i ∈ s, g i • a i = 0}
          zero_mem' := ⟨0, rfl, by simp⟩
          add_mem' := by
            rintro r₁ r₂ ⟨g₁, rfl, hg₁⟩ ⟨g₂, rfl, hg₂⟩
            exact ⟨g₁ + g₂, rfl, by simp [add_smul, Finset.sum_add_distrib, hg₁, hg₂]⟩
          smul_mem' := by
            rintro c r ⟨g, rfl, hg⟩
            exact ⟨fun i => c * g i, rfl, by simp [mul_smul, ← Finset.smul_sum, hg]⟩ }
      have hIdiff : IsDiffIdeal D_S I := by
        rintro r ⟨g, rfl, hg⟩
        refine ⟨fun i => D_S (g i), rfl, ?_⟩
        have h0 : D_M (∑ i ∈ s, g i • a i) = 0 := by rw [hg, map_zero]
        rw [map_sum] at h0
        simpa [hleib, ha_hor] using h0
      have hIne : I ≠ ⊥ := fun hbot => by
        have hmem : f i₀ ∈ (⊥ : Ideal S) := hbot ▸ ⟨f, rfl, hsum⟩
        rw [Submodule.mem_bot] at hmem
        exact hfi0 hmem
      have hItop : I = ⊤ := (hS.2 I hIdiff).resolve_left hIne
      rcases (hItop ▸ Submodule.mem_top : (1 : S) ∈ I) with ⟨g, hgi0, hgsum⟩
      have hderiv : ∑ i ∈ s.erase i₀, D_S (g i) • a i = 0 := by
        have h0 : D_M (∑ i ∈ s, g i • a i) = 0 := by rw [hgsum, map_zero]
        rw [map_sum] at h0
        have h1 : ∑ i ∈ s, D_S (g i) • a i = 0 := by simpa [hleib, ha_hor] using h0
        rw [← Finset.add_sum_erase s (fun i => D_S (g i) • a i) hi₀, hgi0,
          D_S.map_one_eq_zero, zero_smul, zero_add] at h1
        exact h1
      have hcard_lt : (s.erase i₀).card < m := by
        rw [Finset.card_erase_of_mem hi₀, ← hcard]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨i₀, hi₀⟩) zero_lt_one
      have hDg_zero : ∀ i ∈ s, D_S (g i) = 0 := fun i hi => by
        by_cases hieq : i = i₀
        · rw [hieq, hgi0, D_S.map_one_eq_zero]
        · exact ih _ hcard_lt (s.erase i₀) (fun j => D_S (g j)) rfl hderiv i
            (Finset.mem_erase.mpr ⟨hieq, hi⟩)
      choose c hc using fun (i : s) => hconstS (g i.val) (hDg_zero i.val i.property)
      let c_ext : ι → K := fun i => if h : i ∈ s then c ⟨i, h⟩ else 0
      have hKsum : ∑ i ∈ s, c_ext i • a i = 0 := by
        rw [← hgsum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hce : c_ext i = c ⟨i, hi⟩ := by simp [c_ext, hi]
        rw [hce, ← algebraMap_smul S, hc ⟨i, hi⟩]
      have hci0 : c_ext i₀ = 0 := (linearIndependent_iff'.mp ha_indep) s c_ext hKsum i₀ hi₀
      have hc0 : c ⟨i₀, hi₀⟩ = 0 := by simpa [c_ext, hi₀] using hci0
      exact one_ne_zero (α := S) (by rw [← hgi0, ← hc ⟨i₀, hi₀⟩, hc0, map_zero])
  rw [linearIndependent_iff']
  exact fun s f hsum i hi => hmain s.card s f rfl hsum i hi

end DerivationTools

/-! ### Section 3: Picard–Vessiot ring construction and constant field -/

section PVRingConstruction

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private noncomputable def mvPolyCoeffDeriv {σ : Type*} (D : Derivation K L L) :
    Derivation K (MvPolynomial σ L) (MvPolynomial σ L) where
  toLinearMap :=
    { toFun := fun p =>
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero (AddMonoidAlgebra.coeff p))
      map_add' := fun p q => by
        ext d
        change D ((p + q).coeff d) = D (p.coeff d) + D (q.coeff d)
        rw [AddMonoidAlgebra.coeff_add, add_apply, map_add]
      map_smul' := fun c p => by
        ext d
        change D ((c • p).coeff d) = c • D (p.coeff d)
        change D ((c • p.coeff) d) = c • D (p.coeff d)
        rw [smul_apply, D.map_smul] }
  map_one_eq_zero' := by
    classical
    ext d
    change D ((1 : MvPolynomial σ L).coeff d) = 0
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  leibniz' := fun p q => by
    classical
    have hmon : ∀ (d : σ →₀ ℕ) (a : L),
        (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero
          (AddMonoidAlgebra.coeff (MvPolynomial.monomial d a))) : MvPolynomial σ L) =
          MvPolynomial.monomial d (D a) := fun d a => by
      ext e
      change D ((MvPolynomial.monomial d a).coeff e) = (MvPolynomial.monomial d (D a)).coeff e
      simp only [MvPolynomial.coeff_monomial]; split_ifs <;> simp
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [add_mul, map_add, smul_add, add_smul, hp₁, hp₂]; abel
    | monomial d₁ a₁ =>
      induction q using MvPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        simp only [mul_add, map_add, smul_add, add_smul, hq₁, hq₂]; abel
      | monomial d₂ a₂ =>
        change AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero
          (AddMonoidAlgebra.coeff (MvPolynomial.monomial d₁ a₁ * MvPolynomial.monomial d₂ a₂))) =
          MvPolynomial.monomial d₁ a₁ • AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero
              (AddMonoidAlgebra.coeff (MvPolynomial.monomial d₂ a₂))) +
            MvPolynomial.monomial d₂ a₂ • AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero
              (AddMonoidAlgebra.coeff (MvPolynomial.monomial d₁ a₁)))
        rw [MvPolynomial.monomial_mul_monomial, hmon, hmon, hmon, D.leibniz, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, add_comm d₂ d₁, map_add]

private lemma mvPolyCoeffDeriv_C {σ : Type*} (D : Derivation K L L) (l : L) :
    mvPolyCoeffDeriv (σ := σ) D (MvPolynomial.C l) = MvPolynomial.C (D l) := by
  classical
  ext d
  change D ((MvPolynomial.C l).coeff d) = (MvPolynomial.C (D l)).coeff d
  simp only [MvPolynomial.coeff_C]; split_ifs <;> simp

private lemma mvPolyCoeffDeriv_X {σ : Type*} (D : Derivation K L L) (s : σ) :
    mvPolyCoeffDeriv (σ := σ) D (MvPolynomial.X s) = 0 := by
  classical
  ext d
  change D ((MvPolynomial.X s).coeff d) = (0 : MvPolynomial σ L).coeff d
  simp only [MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs <;> simp

/-- Universal `K`-derivation on `MvPolynomial (Option (Fin n × Fin n)) L` extending `D` on `L`. -/
noncomputable def pvPolyDeriv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Derivation K (MvPolynomial (Option (Fin n × Fin n)) L)
      (MvPolynomial (Option (Fin n × Fin n)) L) :=
  let f : Option (Fin n × Fin n) → MvPolynomial (Option (Fin n × Fin n)) L := fun s =>
    match s with
    | some (i, j) => ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X (some (k, j))
    | none => -MvPolynomial.C A.trace * MvPolynomial.X none
  mvPolyCoeffDeriv D + (∑ s : Option (Fin n × Fin n), f s • MvPolynomial.pderiv s).restrictScalars K

private lemma pvPolyDeriv_apply {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (p : MvPolynomial (Option (Fin n × Fin n)) L) :
    pvPolyDeriv D A p = mvPolyCoeffDeriv D p +
      ∑ s : Option (Fin n × Fin n),
        (match s with
          | some (i, j) => ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X (some (k, j))
          | none => -MvPolynomial.C A.trace * MvPolynomial.X none) *
        MvPolynomial.pderiv s p := by
  let f : Option (Fin n × Fin n) → MvPolynomial (Option (Fin n × Fin n)) L := fun s =>
    match s with
    | some (i, j) => ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X (some (k, j))
    | none => -MvPolynomial.C A.trace * MvPolynomial.X none
  change mvPolyCoeffDeriv D p + (∑ s : Option (Fin n × Fin n), f s • MvPolynomial.pderiv s) p = _
  congr 1
  have hsum : ∀ (t : Finset (Option (Fin n × Fin n)))
      (g : Option (Fin n × Fin n) → Derivation L (MvPolynomial (Option (Fin n × Fin n)) L)
        (MvPolynomial (Option (Fin n × Fin n)) L)),
      (∑ s ∈ t, g s) p = ∑ s ∈ t, g s p := fun t g => by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  rw [hsum]; rfl

private lemma pvPolyDeriv_C {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (l : L) :
    pvPolyDeriv D A (MvPolynomial.C l) = MvPolynomial.C (D l) := by
  rw [pvPolyDeriv_apply, mvPolyCoeffDeriv_C]; simp

private lemma pvPolyDeriv_X_some {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvPolyDeriv D A (MvPolynomial.X (some (i, j))) =
      ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X (some (k, j)) := by
  classical
  rw [pvPolyDeriv_apply, mvPolyCoeffDeriv_X, zero_add]
  simp [MvPolynomial.pderiv_X, Pi.single_apply]

private lemma pvPolyDeriv_X_none {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    pvPolyDeriv D A (MvPolynomial.X none) = -MvPolynomial.C A.trace * MvPolynomial.X none := by
  classical
  rw [pvPolyDeriv_apply, mvPolyCoeffDeriv_X, zero_add]
  simp [MvPolynomial.pderiv_X, Pi.single_apply]

/-- The determinant-invertibility polynomial `det(X) * Y - 1`. -/
noncomputable def pvDetPoly {n : ℕ} : MvPolynomial (Option (Fin n × Fin n)) L :=
  (Matrix.of fun i j => MvPolynomial.X (some (i, j))).det * MvPolynomial.X none - 1

private lemma pvPolyDeriv_pvDetPoly {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    pvPolyDeriv D A (pvDetPoly (L := L) (n := n)) = 0 := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) L) :=
    Matrix.of fun i j => MvPolynomial.X (some (i, j))
  let AC : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) L) := A.map MvPolynomial.C
  have hdet : pvPolyDeriv D A M.det = AC.trace * M.det :=
    deriv_det_of_mul (pvPolyDeriv D A) AC M (fun i j => pvPolyDeriv_X_some D A i j)
  have htr : AC.trace = MvPolynomial.C A.trace := by simp [AC, Matrix.trace, Matrix.diag]
  change pvPolyDeriv D A (M.det * MvPolynomial.X none - 1) = 0
  rw [map_sub, (pvPolyDeriv D A).map_one_eq_zero, sub_zero, (pvPolyDeriv D A).leibniz,
    smul_eq_mul, smul_eq_mul, hdet, htr, pvPolyDeriv_X_none]
  ring

private lemma exists_maximal_pvIdeal {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    ∃ 𝔪 : Ideal (MvPolynomial (Option (Fin n × Fin n)) L),
      Ideal.span {pvDetPoly (L := L) (n := n)} ≤ 𝔪 ∧
      𝔪 ≠ ⊤ ∧
      IsDiffIdeal (pvPolyDeriv D A) 𝔪 ∧
      ∀ I : Ideal (MvPolynomial (Option (Fin n × Fin n)) L),
        𝔪 ≤ I → I ≠ ⊤ → IsDiffIdeal (pvPolyDeriv D A) I → I = 𝔪 := by
  let P := MvPolynomial (Option (Fin n × Fin n)) L
  let I₀ : Ideal P := Ideal.span {pvDetPoly (L := L) (n := n)}
  have hI₀_ne : I₀ ≠ ⊤ := fun htop => by
    rcases Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : P) ∈ I₀) with ⟨q, hq⟩
    let ev : P →ₐ[L] L := MvPolynomial.aeval fun s =>
      match s with | some (i, j) => (1 : Matrix (Fin n) (Fin n) L) i j | none => 1
    have hev_det : ev (pvDetPoly (L := L) (n := n)) = 0 := by
      have hmat : ev.toRingHom ((Matrix.of fun i j => MvPolynomial.X (some (i, j))).det) =
          (1 : Matrix (Fin n) (Fin n) L).det := by
        rw [RingHom.map_det]; congr 1; ext i j
        change ev (MvPolynomial.X (some (i, j))) = (1 : Matrix (Fin n) (Fin n) L) i j
        dsimp only [ev]; rw [MvPolynomial.aeval_X]
      change ev ((Matrix.of fun i j => MvPolynomial.X (some (i, j))).det *
        MvPolynomial.X none - 1) = 0
      rw [map_sub, map_mul, map_one, show ev _ = _ from hmat, Matrix.det_one, one_mul]
      dsimp only [ev]; rw [MvPolynomial.aeval_X, sub_self]
    exact one_ne_zero (α := L) (by simpa [hev_det] using congrArg ev hq)
  have hI₀_diff : IsDiffIdeal (pvPolyDeriv D A) I₀ := fun x hx => by
    rcases Ideal.mem_span_singleton.mp hx with ⟨q, rfl⟩
    rw [(pvPolyDeriv D A).leibniz, pvPolyDeriv_pvDetPoly]
    simp only [smul_eq_mul, mul_zero, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨pvPolyDeriv D A q, rfl⟩
  let S : Set (Ideal P) := {I | I₀ ≤ I ∧ I ≠ ⊤ ∧ IsDiffIdeal (pvPolyDeriv D A) I}
  obtain ⟨𝔪, hle₀, hmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hy => by
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨(hcS hy).1.trans (le_sSup hy), ?_, ?_⟩, fun I hIc => le_sSup hIc⟩
    · intro htop
      have h1 : (1 : P) ∈ sSup c := htop ▸ Submodule.mem_top
      rw [Submodule.mem_sSup_of_directed hne hchain.directedOn] at h1
      rcases h1 with ⟨I, hIc, h1I⟩
      exact (hcS hIc).2.1 (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)
    · intro x hx
      rw [Submodule.mem_sSup_of_directed hne hchain.directedOn] at hx ⊢
      rcases hx with ⟨I, hIc, hxI⟩
      exact ⟨I, hIc, (hcS hIc).2.2 hxI⟩) I₀ ⟨le_rfl, hI₀_ne, hI₀_diff⟩
  have h𝔪S : 𝔪 ∈ S := hmax.prop
  exact ⟨𝔪, hle₀, h𝔪S.2.1, h𝔪S.2.2, fun I hle hne hdiff =>
    (hmax.eq_of_le ⟨hle₀.trans hle, hne, hdiff⟩ hle).symm⟩

/-- A maximal differential ideal above `(det X * Y - 1)` in the universal PV polynomial ring. -/
noncomputable def pvIdeal {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Ideal (MvPolynomial (Option (Fin n × Fin n)) L) :=
  (exists_maximal_pvIdeal D A).choose

private lemma pvIdeal_spec {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Ideal.span {pvDetPoly (L := L) (n := n)} ≤ pvIdeal D A ∧
    pvIdeal D A ≠ ⊤ ∧
    IsDiffIdeal (pvPolyDeriv D A) (pvIdeal D A) ∧
    ∀ I : Ideal (MvPolynomial (Option (Fin n × Fin n)) L),
      pvIdeal D A ≤ I → I ≠ ⊤ → IsDiffIdeal (pvPolyDeriv D A) I → I = pvIdeal D A :=
  (exists_maximal_pvIdeal D A).choose_spec

/-- The Picard–Vessiot ring of the linear differential system `D(Y) = A * Y`. -/
abbrev PVRing {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :=
  MvPolynomial (Option (Fin n × Fin n)) L ⧸ pvIdeal D A

/-- Canonical quotient `L`-algebra map into `PVRing D A`. -/
noncomputable def pvMk {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    MvPolynomial (Option (Fin n × Fin n)) L →ₐ[L] PVRing D A :=
  Ideal.Quotient.mkₐ L (pvIdeal D A)

lemma pvMk_surjective {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Function.Surjective (pvMk D A) := Ideal.Quotient.mk_surjective

/-- The `K`-derivation on `PVRing D A` extending `D`. -/
noncomputable def pvDeriv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Derivation K (PVRing D A) (PVRing D A) :=
  Derivation.liftQuotient (pvIdeal D A)
    ((pvIdeal D A).mkQ.compDer (pvPolyDeriv D A))
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr ((pvIdeal_spec D A).2.2.1 hx))

@[simp]
lemma pvDeriv_mk {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (p : MvPolynomial (Option (Fin n × Fin n)) L) :
    pvDeriv D A (pvMk D A p) = pvMk D A (pvPolyDeriv D A p) :=
  Derivation.liftQuotient_mk _ _ _ p

@[simp]
lemma pvDeriv_algebraMap {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (l : L) :
    pvDeriv D A (algebraMap L (PVRing D A) l) = algebraMap L (PVRing D A) (D l) := by
  change pvDeriv D A (pvMk D A (MvPolynomial.C l)) = pvMk D A (MvPolynomial.C (D l))
  rw [pvDeriv_mk, pvPolyDeriv_C]

/-- The fundamental solution matrix `Φ` in `Matrix (Fin n) (Fin n) (PVRing D A)`. -/
noncomputable def pvFundMat {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Matrix (Fin n) (Fin n) (PVRing D A) :=
  Matrix.of fun i j => pvMk D A (MvPolynomial.X (some (i, j)))

/-- The inverse of `det(Φ)` in `PVRing D A`. -/
noncomputable def pvDetInv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    PVRing D A :=
  pvMk D A (MvPolynomial.X none)

lemma pvFundMat_det_mul {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    (pvFundMat D A).det * pvDetInv D A = 1 := by
  have h0 : pvMk D A (pvDetPoly (L := L) (n := n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((pvIdeal_spec D A).1 (Ideal.subset_span (Set.mem_singleton _)))
  have hmat : (pvMk D A).toRingHom ((Matrix.of fun i j => MvPolynomial.X (some (i, j))).det) =
      (pvFundMat D A).det := by
    rw [RingHom.map_det]; rfl
  change pvMk D A ((Matrix.of fun i j => MvPolynomial.X (some (i, j))).det *
    MvPolynomial.X none - 1) = 0 at h0
  rw [map_sub, map_mul, map_one, show pvMk D A _ = _ from hmat] at h0
  exact sub_eq_zero.mp h0

lemma pvFundMat_isUnit_det {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    IsUnit (pvFundMat D A).det :=
  IsUnit.of_mul_eq_one (pvDetInv D A) (pvFundMat_det_mul D A)

/-- The inverse fundamental solution matrix `Φ⁻¹` over `PVRing D A`. -/
noncomputable def pvFundMatInv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Matrix (Fin n) (Fin n) (PVRing D A) :=
  (Matrix.nonsingInvUnit (pvFundMat D A) (pvFundMat_isUnit_det D A))⁻¹

@[simp]
lemma pvFundMat_mul_inv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    pvFundMat D A * pvFundMatInv D A = 1 :=
  (Matrix.nonsingInvUnit (pvFundMat D A) (pvFundMat_isUnit_det D A)).mul_inv

@[simp]
lemma pvFundMatInv_mul {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    pvFundMatInv D A * pvFundMat D A = 1 :=
  (Matrix.nonsingInvUnit (pvFundMat D A) (pvFundMat_isUnit_det D A)).inv_mul

@[simp]
lemma pvFundMat_deriv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    pvDeriv D A (pvFundMat D A i j) =
      ∑ k : Fin n, algebraMap L (PVRing D A) (A i k) * pvFundMat D A k j := by
  change pvDeriv D A (pvMk D A (MvPolynomial.X (some (i, j)))) = _
  rw [pvDeriv_mk, pvPolyDeriv_X_some, map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_mul]; rfl

lemma pvFundMatInv_deriv {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    pvDeriv D A (pvFundMatInv D A i j) =
      -∑ k : Fin n, pvFundMatInv D A i k * algebraMap L (PVRing D A) (A k j) := by
  let Φ := pvFundMat D A
  let Φi := pvFundMatInv D A
  let dΦi : Matrix (Fin n) (Fin n) (PVRing D A) := Matrix.of fun a b => pvDeriv D A (Φi a b)
  let AL : Matrix (Fin n) (Fin n) (PVRing D A) := A.map (algebraMap L (PVRing D A))
  have h0 : dΦi * Φ + Φi * (AL * Φ) = 0 := by
    ext a b
    have hD : pvDeriv D A ((Φi * Φ) a b) = 0 := by
      rw [pvFundMatInv_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    simp only [Matrix.mul_apply, map_sum, (pvDeriv D A).leibniz, smul_eq_mul, Φ,
      pvFundMat_deriv] at hD
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, dΦi, AL,
      Matrix.of_apply, Matrix.map_apply]
    have h1 : ∑ c : Fin n, pvDeriv D A (Φi a c) * Φ c b =
        ∑ c : Fin n, Φ c b * pvDeriv D A (Φi a c) :=
      Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [h1, add_comm, ← Finset.sum_add_distrib]
    exact hD
  have h1 : dΦi = -(Φi * AL) := by
    have hm := congrArg (· * Φi) h0
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc] at hm
    have hmul : Φ * Φi = 1 := pvFundMat_mul_inv D A
    rw [hmul, Matrix.mul_one, Matrix.mul_one] at hm
    exact eq_neg_of_add_eq_zero_left hm
  simpa [dΦi, AL, Matrix.mul_apply] using congrFun (congrFun h1 i) j

/-- `PVRing D A` is a simple differential ring. -/
theorem isSimpleDiffRing_pvRing {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    IsSimpleDiffRing (pvDeriv D A) := by
  have hspec := pvIdeal_spec D A
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr hspec.2.1, fun I hIdiff => ?_⟩
  let J : Ideal (MvPolynomial (Option (Fin n × Fin n)) L) :=
    I.comap (Ideal.Quotient.mk (pvIdeal D A))
  have hle : pvIdeal D A ≤ J := fun x hx => by
    change Ideal.Quotient.mk (pvIdeal D A) x ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact I.zero_mem
  by_cases hJtop : J = ⊤
  · right; rw [Ideal.eq_top_iff_one]
    simpa [J] using (hJtop ▸ Submodule.mem_top : (1 : MvPolynomial _ L) ∈ J)
  · left
    have hJeq : J = pvIdeal D A := hspec.2.2.2 J hle hJtop (fun x hx => by
      have hx' := hIdiff hx
      change pvDeriv D A (pvMk D A x) ∈ I at hx'
      rw [pvDeriv_mk] at hx'
      exact hx')
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ pvIdeal D A := hJeq ▸ hy
    rw [Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

instance isNoetherianRing_pvRing {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    IsNoetherianRing (PVRing D A) := Ideal.Quotient.isNoetherianRing (pvIdeal D A)

instance isDomain_pvRing [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) :
    IsDomain (PVRing D A) :=
  isDomain_of_isSimpleDiffRing (pvDeriv D A) (isSimpleDiffRing_pvRing D A)

instance finiteType_pvRing {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Algebra.FiniteType L (PVRing D A) :=
  Algebra.FiniteType.of_surjective (pvMk D A) Ideal.Quotient.mk_surjective

lemma pvRing_adjoin_generators {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :
    Algebra.adjoin L (Set.range (fun p : Fin n × Fin n => pvFundMat D A p.1 p.2) ∪
      {pvDetInv D A}) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨p, rfl⟩ := pvMk_surjective D A y
  have hmem : ∀ q : MvPolynomial (Option (Fin n × Fin n)) L,
      pvMk D A q ∈ Algebra.adjoin L
        (Set.range (fun p : Fin n × Fin n => pvFundMat D A p.1 p.2) ∪ {pvDetInv D A}) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C l =>
      have : pvMk D A (MvPolynomial.C l) = algebraMap L (PVRing D A) l := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ l
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p s hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
      cases s with
      | none => exact Or.inr rfl
      | some ij => exact Or.inl ⟨ij, rfl⟩
  exact hmem p

private lemma isUnit_of_deriv_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (hS : IsSimpleDiffRing D) {c : S} (hc : D c = 0) (hc0 : c ≠ 0) :
    IsUnit c := by
  have hdiff : IsDiffIdeal D (Ideal.span {c}) := fun x hx => by
    rcases Ideal.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [D.leibniz, hc]
    simp only [smul_eq_mul, mul_zero, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨D r, rfl⟩
  have hne : Ideal.span {c} ≠ ⊥ := fun hbot => by
    have hmem : c ∈ (⊥ : Ideal S) := hbot ▸ Ideal.subset_span (Set.mem_singleton c)
    rw [Submodule.mem_bot] at hmem; exact hc0 hmem
  rcases Ideal.mem_span_singleton.mp ((hS.2 _ hdiff).resolve_left hne ▸ Submodule.mem_top) with
    ⟨r, hr⟩
  exact IsUnit.of_mul_eq_one r hr.symm

/-- If `c` in a finitely generated `L`-algebra domain `R` satisfies `IsUnit (c - λ)` for all
`λ : K` (where `CharZero K`), then `c` is algebraic over `L`. -/
private lemma isAlgebraic_of_forall_sub_isUnit [CharZero K] {R : Type*} [CommRing R] [IsDomain R]
    [Algebra L R] [Algebra K R] [IsScalarTower K L R] [Algebra.FiniteType L R]
    {c : R} (hunit : ∀ lam : K, IsUnit (c - algebraMap K R lam)) :
    IsAlgebraic L c := by
  classical
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg L R
  let B := MvPolynomial (Fin s) L
  let : Algebra B R := g.toRingHom.toAlgebra
  have : Module.IsTorsionFree B R := .of_smul_eq_zero fun {b r} hbr => by
    have hmul : g b * r = 0 := hbr
    rcases mul_eq_zero.mp hmul with hb | hr
    · exact Or.inl (hg_inj (hb.trans (map_zero g).symm))
    · exact Or.inr hr
  have : IsIntegrallyClosed B := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hc_int : IsIntegral B c := hg_int c
  let P : Polynomial B := minpoly B c
  have hP_unit : ∀ lam : K, IsUnit (P.eval (MvPolynomial.C (algebraMap K L lam))) := fun lam => by
    obtain ⟨u, hu⟩ := hunit lam
    obtain ⟨Q, hQ_mon, hQ_eval⟩ := hg_int (↑(u⁻¹) : R)
    let d := Q.natDegree
    let Qrev : Polynomial B :=
      ∑ k ∈ Finset.range (d + 1), Polynomial.monomial (d - k) (Q.coeff k)
    have hQrev0 : Qrev.eval 0 = 1 := by
      change Polynomial.evalRingHom 0 Qrev = 1
      rw [map_sum, Finset.sum_eq_single d]
      · change Polynomial.eval 0 (Polynomial.monomial (d - d) (Q.coeff d)) = 1
        rw [Nat.sub_self, Polynomial.eval_monomial, pow_zero, mul_one]
        exact hQ_mon.leadingCoeff
      · intro k hk hkd
        have hpos : 0 < d - k := Nat.sub_pos_of_lt (lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd)
        change Polynomial.eval 0 (Polynomial.monomial (d - k) (Q.coeff k)) = 0
        rw [Polynomial.eval_monomial, zero_pow hpos.ne', mul_zero]
      · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
    have hQrev_eval : Polynomial.aeval (↑u : R) Qrev = 0 := by
      have hsum : Polynomial.aeval (↑u : R) Qrev =
          (↑u : R) ^ d * Polynomial.aeval (↑(u⁻¹) : R) Q := by
        rw [map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : (↑u : R) ^ d * (↑(u⁻¹) : R) ^ k = (↑u : R) ^ (d - k) := by
          conv_lhs => rw [← Nat.sub_add_cancel hkd]
          rw [pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
        rw [Polynomial.aeval_monomial, Algebra.smul_def]
        calc algebraMap B R (Q.coeff k) * (↑u : R) ^ (d - k)
            = algebraMap B R (Q.coeff k) * ((↑u : R) ^ d * (↑(u⁻¹) : R) ^ k) := by rw [hpow]
          _ = (↑u : R) ^ d * (algebraMap B R (Q.coeff k) * (↑(u⁻¹) : R) ^ k) := by ring
      have hQ0 : Polynomial.aeval (↑(u⁻¹) : R) Q = 0 := hQ_eval
      rw [hsum, hQ0, mul_zero]
    let cLam : B := MvPolynomial.C (algebraMap K L lam)
    let Qshift : Polynomial B := Qrev.comp (Polynomial.X - Polynomial.C cLam)
    have hQshift_eval : Polynomial.aeval c Qshift = 0 := by
      rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have hcl : algebraMap B R cLam = algebraMap K R lam := by
        change g (MvPolynomial.C (algebraMap K L lam)) = algebraMap K R lam
        rw [← MvPolynomial.algebraMap_eq, g.commutes, IsScalarTower.algebraMap_apply K L R]
      rw [hcl, ← hu, hQrev_eval]
    obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hc_int hQshift_eval
    have hev := congrArg (Polynomial.eval cLam) hH
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, hQrev0, Polynomial.eval_mul] at hev
    exact IsUnit.of_mul_eq_one _ hev.symm
  have hP_const : ∀ k : ℕ, ∃ a : L, P.coeff k = MvPolynomial.C a := by
    have hzero : ∀ (m : Fin s →₀ ℕ), m ≠ 0 → ∀ k : ℕ, (P.coeff k).coeff m = 0 := fun m hm => by
      let hmPoly : Polynomial L :=
        ∑ k ∈ P.support, Polynomial.monomial k ((P.coeff k).coeff m)
      have hmPoly_eval : ∀ lam : K, hmPoly.eval (algebraMap K L lam) = 0 := fun lam => by
        obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hP_unit lam)
        have h1 : (P.eval (MvPolynomial.C (algebraMap K L lam))).coeff m = 0 := by
          rw [hr, MvPolynomial.coeff_C, ite_eq_right hm]
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, MvPolynomial.coeff_sum] at h1
        change Polynomial.evalRingHom (algebraMap K L lam) hmPoly = 0
        rw [map_sum, ← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        change Polynomial.eval (algebraMap K L lam)
          (Polynomial.monomial k ((P.coeff k).coeff m)) = _
        rw [Polynomial.eval_monomial, ← (MvPolynomial.C (σ := Fin s)).map_pow,
          mul_comm (P.coeff k), MvPolynomial.coeff_C_mul, mul_comm]
      have hmPoly_zero : hmPoly = 0 := by
        by_contra hne
        have hinf : (Set.range (algebraMap K L)).Infinite :=
          Set.infinite_range_of_injective (RingHom.injective (algebraMap K L))
        have hsub : Set.range (algebraMap K L) ⊆ (hmPoly.roots.toFinset : Set L) := by
          rintro _ ⟨lam, rfl⟩
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hmPoly_eval lam
        exact hinf (hmPoly.roots.toFinset.finite_toSet.subset hsub)
      intro k
      have hck : Polynomial.lcoeff L k hmPoly = 0 := by rw [hmPoly_zero, map_zero]
      rw [map_sum] at hck
      by_cases hk : k ∈ P.support
      · rw [Finset.sum_eq_single k (fun b _ hbk => by
          change (Polynomial.monomial b _).coeff k = 0
          exact Polynomial.coeff_monomial_of_ne _ hbk.symm) (fun h => absurd hk h)] at hck
        simpa using hck
      · rw [Polynomial.notMem_support_iff.mp hk, AddMonoidAlgebra.coeff_zero]; rfl
    intro k
    refine ⟨(P.coeff k).coeff 0, ?_⟩
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · exact hzero m hm k
  choose a ha using hP_const
  let P₀ : Polynomial L := ∑ k ∈ P.support, Polynomial.monomial k (a k)
  have hP₀_coeff : ∀ k, P₀.coeff k = if k ∈ P.support then a k else 0 := fun k => by
    have hsum : P₀.coeff k = ∑ b ∈ P.support, (Polynomial.monomial b (a b)).coeff k :=
      map_sum (Polynomial.lcoeff L k) _ _
    rw [hsum]
    by_cases hk : k ∈ P.support
    · rw [ite_eq_left_iff.mpr fun h => absurd hk h, Finset.sum_eq_single k
        (fun b _ hbk => Polynomial.coeff_monomial_of_ne _ hbk.symm) (fun h => absurd hk h),
        Polynomial.coeff_monomial_same]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hk, Finset.sum_eq_zero fun b hb =>
        Polynomial.coeff_monomial_of_ne _ fun h => hk (by rwa [← h] at hb)]
  have hP₀_map : P₀.map MvPolynomial.C = P := by
    ext k
    rw [Polynomial.coeff_map, hP₀_coeff k]
    by_cases hk : k ∈ P.support
    · rw [ite_eq_left_iff.mpr fun h => absurd hk h, ha k]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hk, map_zero, Polynomial.notMem_support_iff.mp hk]
  have hP₀_ne : P₀ ≠ 0 := fun h0 => by
    have hP0 : minpoly B c = 0 := by
      change P = 0; rw [← hP₀_map, h0, Polynomial.map_zero]
    exact minpoly.ne_zero hc_int hP0
  refine ⟨P₀, hP₀_ne, ?_⟩
  have heval : Polynomial.aeval c P₀ = Polynomial.aeval c P := by
    rw [← hP₀_map, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1; ext l
    change algebraMap L R l = g (MvPolynomial.C l)
    rw [← MvPolynomial.algebraMap_eq, g.commutes]
  rw [heval]; exact minpoly.aeval B c

/-- Every constant of `PVRing D A` lies in `K`. -/
theorem const_eq_K_pvRing [CharZero K] [IsAlgClosed K] {n : ℕ} (D : Derivation K L L)
    (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {c : PVRing D A} (hc : pvDeriv D A c = 0) :
    c ∈ Set.range (algebraMap K (PVRing D A)) := by
  classical
  by_cases hmem : c ∈ Set.range (algebraMap K (PVRing D A))
  · exact hmem
  exfalso
  have hunit : ∀ lam : K, IsUnit (c - algebraMap K (PVRing D A) lam) := fun lam =>
    isUnit_of_deriv_eq_zero (pvDeriv D A) (isSimpleDiffRing_pvRing D A)
      (by rw [map_sub, hc, (pvDeriv D A).map_algebraMap, sub_self])
      (fun h0 => hmem ⟨lam, (sub_eq_zero.mp h0).symm⟩)
  have hint : IsIntegral L c := (isAlgebraic_of_forall_sub_isUnit hunit).isIntegral
  set p : Polynomial L := minpoly L c
  have hp_mon : p.Monic := minpoly.monic hint
  have hp_aeval : Polynomial.aeval c p = 0 := minpoly.aeval L c
  have hcoeff_const : ∀ i : ℕ, D (p.coeff i) = 0 := by
    let dp : Polynomial L := ∑ i ∈ p.support, Polynomial.monomial i (D (p.coeff i))
    have hdp_coeff : ∀ i, dp.coeff i = D (p.coeff i) := fun i => by
      have hsum : dp.coeff i = ∑ b ∈ p.support, (Polynomial.monomial b (D (p.coeff b))).coeff i :=
        map_sum (Polynomial.lcoeff L i) _ _
      rw [hsum]
      by_cases hi : i ∈ p.support
      · rw [Finset.sum_eq_single i (fun b _ hbi => Polynomial.coeff_monomial_of_ne _ hbi.symm)
          (fun h => absurd hi h), Polynomial.coeff_monomial_same]
      · rw [Finset.sum_eq_zero fun b hb =>
          Polynomial.coeff_monomial_of_ne _ fun h => hi (by rwa [← h] at hb)]
        rw [Polynomial.notMem_support_iff.mp hi, map_zero]
    have hdp_aeval : Polynomial.aeval c dp = 0 := by
      have h1 : pvDeriv D A (Polynomial.aeval c p) = 0 := by rw [hp_aeval, map_zero]
      have hsum_p : Polynomial.aeval c p =
          ∑ i ∈ p.support, algebraMap L (PVRing D A) (p.coeff i) * c ^ i := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have hsum_dp : Polynomial.aeval c dp =
          ∑ i ∈ p.support, algebraMap L (PVRing D A) (D (p.coeff i)) * c ^ i := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        refine (Finset.sum_subset (s₁ := dp.support) (s₂ := p.support)
          (f := fun i => algebraMap L (PVRing D A) (dp.coeff i) * c ^ i)
          (fun i hi => by
            rw [Polynomial.mem_support_iff] at hi ⊢; rw [hdp_coeff i] at hi
            exact fun h0 => hi (by rw [h0, map_zero]))
          (fun i _ hi => by
            rw [Polynomial.notMem_support_iff.mp hi, map_zero, zero_mul])).trans ?_
        exact Finset.sum_congr rfl fun i _ => by rw [hdp_coeff i]
      rw [hsum_dp, ← h1, hsum_p, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(pvDeriv D A).leibniz, (pvDeriv D A).leibniz_pow, hc]
      simp only [smul_eq_mul, mul_zero, nsmul_zero, zero_mul, zero_add, pvDeriv_algebraMap,
        mul_comm]
    have hdp_zero : dp = 0 := by
      by_contra hne
      have hlt : dp.degree < p.degree := by
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp_mon.ne_zero]
        have hle : dp.natDegree ≤ p.natDegree :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
            rw [hdp_coeff i, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]
        have hne_deg : dp.natDegree ≠ p.natDegree := fun heq => by
          have hlc : dp.coeff dp.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
          rw [heq, hdp_coeff, ← Polynomial.leadingCoeff, hp_mon.leadingCoeff,
            D.map_one_eq_zero] at hlc
          exact hlc rfl
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hne_deg)
      exact not_le_of_gt hlt (minpoly.degree_le_of_ne_zero L c hne hdp_aeval)
    intro i; rw [← hdp_coeff i, hdp_zero, Polynomial.coeff_zero]
  choose a ha using fun i => hconst (p.coeff i) (hcoeff_const i)
  let q : Polynomial K := ∑ i ∈ p.support, Polynomial.monomial i (a i)
  have hq_coeff : ∀ i, q.coeff i = if i ∈ p.support then a i else 0 := fun i => by
    have hsum : q.coeff i = ∑ b ∈ p.support, (Polynomial.monomial b (a b)).coeff i :=
      map_sum (Polynomial.lcoeff K i) _ _
    rw [hsum]
    by_cases hi : i ∈ p.support
    · rw [ite_eq_left_iff.mpr fun h => absurd hi h, Finset.sum_eq_single i
        (fun b _ hbi => Polynomial.coeff_monomial_of_ne _ hbi.symm) (fun h => absurd hi h),
        Polynomial.coeff_monomial_same]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hi, Finset.sum_eq_zero fun b hb =>
        Polynomial.coeff_monomial_of_ne _ fun h => hi (by rwa [← h] at hb)]
  have hq_map : q.map (algebraMap K L) = p := by
    ext i
    rw [Polynomial.coeff_map, hq_coeff i]
    by_cases hi : i ∈ p.support
    · rw [ite_eq_left_iff.mpr fun h => absurd hi h, ha i]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hi, map_zero, Polynomial.notMem_support_iff.mp hi]
  have hq_mon : q.Monic := by
    have hinj := RingHom.injective (algebraMap K L)
    rw [Polynomial.Monic, ← hinj.eq_iff, map_one, ← Polynomial.leadingCoeff_map_of_injective hinj,
      hq_map, hp_mon.leadingCoeff]
  have hq_eval : Polynomial.aeval c q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap L, hq_map, hp_aeval]
  have hroots : Multiset.card q.roots = q.natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm
  have hprod : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_mon hroots).symm
  rw [hprod, map_multiset_prod] at hq_eval
  have h0mem : (0 : PVRing D A) ∈
      (q.roots.map fun r => Polynomial.X - Polynomial.C r).map (Polynomial.aeval c) :=
    Multiset.prod_eq_zero_iff.mp hq_eval
  rcases Multiset.mem_map.mp h0mem with ⟨f, hf, hfeq⟩
  rcases Multiset.mem_map.mp hf with ⟨lam, -, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hfeq
  exact hmem ⟨lam, (sub_eq_zero.mp hfeq).symm⟩

/-- The Picard–Vessiot field `Frac(PVRing D A)`. -/
abbrev PVFrac {n : ℕ} (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) :=
  FractionRing (PVRing D A)

private lemma fractionRingDeriv_wd {R₀ R : Type*} [CommRing R₀] [CommRing R] [IsDomain R]
    [Algebra R₀ R] (D : Derivation R₀ R R) {a₁ a₂ : R} {b₁ b₂ : nonZeroDivisors R}
    (h : Localization.r (nonZeroDivisors R) (a₁, b₁) (a₂, b₂)) :
    let ι := algebraMap R (FractionRing R)
    (ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) / (ι b₁) ^ 2 =
    (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) / (ι b₂) ^ 2 := by
  intro ι
  have hι0 : ∀ b : nonZeroDivisors R, ι b ≠ 0 := fun b =>
    (map_ne_zero_iff ι (IsFractionRing.injective R _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  rw [Localization.r_iff_exists] at h
  rcases h with ⟨c, hc⟩
  have hc0 : (c : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have hab : a₁ * (b₂ : R) = a₂ * (b₁ : R) := by
    have h1 := mul_left_cancel₀ hc0 (by simpa [mul_assoc] using hc :
      (c : R) * ((b₂ : R) * a₁) = (c : R) * ((b₁ : R) * a₂))
    rw [mul_comm (b₂ : R) a₁, mul_comm (b₁ : R) a₂] at h1; exact h1
  have hD : D a₁ * b₂ + a₁ * D b₂ = D a₂ * b₁ + a₂ * D b₁ := by
    have hcon := congrArg D hab
    simp only [D.leibniz, smul_eq_mul] at hcon
    calc D a₁ * b₂ + a₁ * D b₂ = a₁ * D b₂ + b₂ * D a₁ := by ring
      _ = a₂ * D b₁ + b₁ * D a₂ := hcon
      _ = D a₂ * b₁ + a₂ * D b₁ := by ring
  rw [div_eq_div_iff (pow_ne_zero 2 (hι0 b₁)) (pow_ne_zero 2 (hι0 b₂))]
  have hD' : ι (D a₁) * ι b₂ + ι a₁ * ι (D b₂) = ι (D a₂) * ι b₁ + ι a₂ * ι (D b₁) := by
    simpa [map_add, map_mul] using congrArg ι hD
  have hab' : ι a₁ * ι b₂ = ι a₂ * ι b₁ := by simpa [map_mul] using congrArg ι hab
  calc (ι (D a₁) * ι b₁ - ι a₁ * ι (D b₁)) * (ι b₂) ^ 2
      = (ι (D a₁) * ι b₂) * (ι b₁ * ι b₂) - (ι a₁ * ι b₂) * (ι (D b₁) * ι b₂) := by ring
    _ = (ι (D a₂) * ι b₁ + ι a₂ * ι (D b₁) - ι a₁ * ι (D b₂)) * (ι b₁ * ι b₂) -
          (ι a₂ * ι b₁) * (ι (D b₁) * ι b₂) := by rw [← hab', eq_sub_of_add_eq hD']
    _ = (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (ι b₁) ^ 2 +
          (ι a₂ * ι b₁ - ι a₁ * ι b₂) * (ι (D b₂) * ι b₁) := by ring
    _ = (ι (D a₂) * ι b₂ - ι a₂ * ι (D b₂)) * (ι b₁) ^ 2 := by
          rw [hab', sub_self, zero_mul, add_zero]

private noncomputable def fractionRingDerivFun {R₀ R : Type*} [CommRing R₀] [CommRing R]
    [IsDomain R] [Algebra R₀ R] (D : Derivation R₀ R R) (x : FractionRing R) : FractionRing R :=
  Localization.liftOn x
    (fun a b => (algebraMap R (FractionRing R) (D a) * algebraMap R (FractionRing R) b -
      algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (D b)) /
      (algebraMap R (FractionRing R) b) ^ 2)
    (fun h => fractionRingDeriv_wd D h)

/-- Extension of a derivation on an integral domain `R` to `FractionRing R` by the quotient rule. -/
noncomputable def fractionRingDeriv {R₀ R : Type*} [CommRing R₀] [CommRing R] [IsDomain R]
    [Algebra R₀ R] (D : Derivation R₀ R R) :
    Derivation R₀ (FractionRing R) (FractionRing R) :=
  let ι := algebraMap R (FractionRing R)
  have hι0 : ∀ b : nonZeroDivisors R, ι b ≠ 0 := fun b =>
    (map_ne_zero_iff ι (IsFractionRing.injective R _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have hraw_mk : ∀ (a : R) (b : nonZeroDivisors R),
      fractionRingDerivFun D (Localization.mk a b) =
        (ι (D a) * ι b - ι a * ι (D b)) / (ι b) ^ 2 :=
    fun a b => Localization.liftOn_mk _ _ a b
  have hmk_val : ∀ (a : R) (b : nonZeroDivisors R), Localization.mk a b = ι a / ι b := fun a b => by
    rw [eq_div_iff (hι0 b), Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec']
  Derivation.mk'
    { toFun := fractionRingDerivFun D
      map_add' := fun x y => by
        induction x using Localization.induction_on with | H x' =>
        induction y using Localization.induction_on with | H y' =>
        rcases x' with ⟨a₁, b₁⟩; rcases y' with ⟨a₂, b₂⟩
        rw [Localization.add_mk, hraw_mk, hraw_mk, hraw_mk]
        have := hι0 b₁; have := hι0 b₂
        simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
        field_simp; ring
      map_smul' := fun r x => by
        induction x using Localization.induction_on with | H x' =>
        rcases x' with ⟨a, b⟩
        have hsmul : r • Localization.mk a b = Localization.mk (r • a) b := by
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_apply R₀ R (FractionRing R),
            ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
        rw [hsmul, hraw_mk, hraw_mk, RingHom.id_apply, D.map_smul, Algebra.smul_def,
          Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
          IsScalarTower.algebraMap_apply R₀ R (FractionRing R)]
        ring }
    (fun x y => by
      induction x using Localization.induction_on with | H x' =>
      induction y using Localization.induction_on with | H y' =>
      rcases x' with ⟨a₁, b₁⟩; rcases y' with ⟨a₂, b₂⟩
      change fractionRingDerivFun D (Localization.mk a₁ b₁ * Localization.mk a₂ b₂) =
        Localization.mk a₁ b₁ • fractionRingDerivFun D (Localization.mk a₂ b₂) +
          Localization.mk a₂ b₂ • fractionRingDerivFun D (Localization.mk a₁ b₁)
      rw [Localization.mk_mul, hraw_mk, hraw_mk, hraw_mk, hmk_val, hmk_val]
      have := hι0 b₁; have := hι0 b₂
      simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
      field_simp; ring)

@[simp]
lemma fractionRingDeriv_algebraMap {R₀ R : Type*} [CommRing R₀] [CommRing R] [IsDomain R]
    [Algebra R₀ R] (D : Derivation R₀ R R) (a : R) :
    fractionRingDeriv D (algebraMap R (FractionRing R) a) =
      algebraMap R (FractionRing R) (D a) := by
  change fractionRingDerivFun D (algebraMap R (FractionRing R) a) = _
  rw [← Localization.mk_one_eq_algebraMap, fractionRingDerivFun, Localization.liftOn_mk]
  simp

/-- The canonical `K`-derivation on the Picard–Vessiot field `PVFrac D A`. -/
noncomputable def pvFracDeriv [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) :
    Derivation K (PVFrac D A) (PVFrac D A) := fractionRingDeriv (pvDeriv D A)

@[simp]
lemma pvFracDeriv_algebraMap_ring [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (r : PVRing D A) :
    pvFracDeriv D A (algebraMap (PVRing D A) (PVFrac D A) r) =
      algebraMap (PVRing D A) (PVFrac D A) (pvDeriv D A r) :=
  fractionRingDeriv_algebraMap (pvDeriv D A) r

@[simp]
lemma pvFracDeriv_algebraMap_field [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (l : L) :
    pvFracDeriv D A (algebraMap L (PVFrac D A) l) = algebraMap L (PVFrac D A) (D l) := by
  rw [IsScalarTower.algebraMap_apply L (PVRing D A) (PVFrac D A),
    pvFracDeriv_algebraMap_ring, pvDeriv_algebraMap,
    ← IsScalarTower.algebraMap_apply L (PVRing D A) (PVFrac D A)]

/-- Every constant of the Picard–Vessiot field `PVFrac D A` lies in `K`. -/
theorem const_eq_K_pvFrac [CharZero K] [IsAlgClosed K] {n : ℕ} (D : Derivation K L L)
    (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {x : PVFrac D A} (hx : pvFracDeriv D A x = 0) :
    x ∈ Set.range (algebraMap K (PVFrac D A)) := by
  let R := PVRing D A; let F := PVFrac D A
  let I : Ideal R :=
    { carrier := {f : R | ∃ r : R, algebraMap R F r = algebraMap R F f * x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
        exact ⟨r₁ + r₂, by rw [map_add, map_add, add_mul, hr₁, hr₂]⟩
      smul_mem' := by
        rintro a f ⟨r, hr⟩
        exact ⟨a * r, by rw [smul_eq_mul, map_mul, map_mul, hr, mul_assoc]⟩ }
  have hIdiff : IsDiffIdeal (pvDeriv D A) I := by
    rintro f ⟨r, hr⟩
    refine ⟨pvDeriv D A r, ?_⟩
    have hD := congrArg (pvFracDeriv D A) hr
    rw [pvFracDeriv_algebraMap_ring, (pvFracDeriv D A).leibniz, hx, smul_zero, zero_add,
      smul_eq_mul, pvFracDeriv_algebraMap_ring, mul_comm] at hD
    exact hD
  have hIne : I ≠ ⊥ := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) x
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbF : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb0
    have hbI : b ∈ I := ⟨a, by rw [← hab, mul_div_cancel₀ _ hbF]⟩
    intro hbot; rw [hbot, Submodule.mem_bot] at hbI; exact hb0 hbI
  rcases (((isSimpleDiffRing_pvRing D A).2 I hIdiff).resolve_left hIne ▸ Submodule.mem_top :
      (1 : R) ∈ I) with ⟨r, hr⟩
  rw [map_one, one_mul] at hr
  have hrD : pvDeriv D A r = 0 := IsFractionRing.injective R F (by
    rw [← pvFracDeriv_algebraMap_ring, hr, hx, map_zero])
  obtain ⟨c, hc⟩ := const_eq_K_pvRing D hconst A hrD
  exact ⟨c, by rw [IsScalarTower.algebraMap_apply K R F, hc, hr]⟩

end PVRingConstruction

end Dwork
