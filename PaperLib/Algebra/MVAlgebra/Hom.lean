module

public import PaperLib.Algebra.MVAlgebra.Defs.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.UnitInterval

/-!
# MV-Algebra Morphisms, Subalgebras, Products, Boolean Skeleton, and Interval Decomposition

This module develops morphisms (`MVHom`, `MVEquiv`), subalgebras (`MVSubalgebra`), products,
continuous unit-interval function algebras `C(X, unitInterval)`, the Boolean skeleton, and
principal lower interval decomposition for Chang's MV-algebras (`MVAlgebra`).

## Main declarations

- `MVHom.map_mvNSMul`, `MVHom.map_mvPow`, `MVHom.map_mvDist`, `MVHom.injective_iff_eq_zero`,
  `MVHom.toPseudoMVHom`, `PseudoMVHom.toMVHom`, `MVHom.equivPseudoMVHom`.
- `MVEquiv`, `MVEquiv.refl`, `MVEquiv.symm`, `MVEquiv.trans`, `MVEquiv.toMVHom`,
  `MVEquiv.ofBijective`, `MVEquiv.toOrderIso`, `MVEquiv.equivPseudoMVEquiv`.
- `MVSubalgebra`, `MVSubalgebra.instCompleteLattice`, `MVSubalgebra.span`, `MVSubalgebra.gi`,
  `MVSubalgebra.instMVAlgebra`, `MVSubalgebra.subtype`, `MVSubalgebra.map`, `MVSubalgebra.comap`,
  `MVSubalgebra.gc_map_comap`, `MVHom.range`, `MVHom.rangeRestrict`, `MVEquiv.ofInjective`,
  `MVSubalgebra.orderIsoPseudoMVSubalgebra`.
- `MVAlgebra.instMVAlgebraProd`, `MVHom.fst`, `MVHom.snd`, `MVHom.prod`, `MVHom.prodEquiv`,
  `MVAlgebra.instMVAlgebraPi`, `MVHom.eval`, `MVHom.pi`, `MVHom.piEquiv`,
  `MVAlgebra.instMVAlgebraContinuousMap`, `ContinuousMap.mvEvalHom`, `ContinuousMap.compMVHom`.
- `MVAlgebra.IsBoolean`, `MVAlgebra.isBoolean_tfae`, `MVAlgebra.BooleanSkeleton`,
  `MVAlgebra.booleanSkeletonSubalgebra`, `MVAlgebra.BooleanSkeleton.instBooleanAlgebra`,
  `MVAlgebra.isBoolean_eq_zero_or_one_of_isMVChain`, `MVHom.mapBooleanSkeleton`,
  `MVAlgebra.ofBooleanAlgebra`.
- `MVAlgebra.Interval`, `MVAlgebra.Interval.instMVAlgebra`, `MVHom.intervalProj`,
  `MVEquiv.booleanDecomp`.
- `MVAlgebra.isBoolean_one_icc_two_int`, `MVAlgebra.not_isBoolean_mid_icc_two_int`,
  `MVAlgebra.isBoolean_bool`.
-/

@[expose] public section

/-! ### Section 1: Extended `MVHom` Calculus and `PseudoMVHom` Bridge -/

namespace MVHom
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
/-- Every `MVHom` preserves iterated additive multiples `MVAlgebra.mvNSMul`. -/
@[simp, grind =] theorem map_mvNSMul (f : MVHom A B) (n : ℕ) (x : A) :
    f (MVAlgebra.mvNSMul n x) = MVAlgebra.mvNSMul n (f x) := by
  induction n with
  | zero => exact map_mvZero f
  | succ n ih => rw [MVAlgebra.mvNSMul_succ, map_mvAdd, ih, MVAlgebra.mvNSMul_succ]

/-- Every `MVHom` preserves iterated multiplicative powers `MVAlgebra.mvPow`. -/
@[simp, grind =] theorem map_mvPow (f : MVHom A B) (x : A) (n : ℕ) :
    f (MVAlgebra.mvPow x n) = MVAlgebra.mvPow (f x) n := by
  induction n with
  | zero => exact map_mvOne f
  | succ n ih => rw [MVAlgebra.mvPow_succ, map_mvMul, ih, MVAlgebra.mvPow_succ]

/-- Every `MVHom` preserves Chang's symmetric distance `MVAlgebra.mvDist`. -/
@[simp, grind =] theorem map_mvDist (f : MVHom A B) (x y : A) :
    f (MVAlgebra.mvDist x y) = MVAlgebra.mvDist (f x) (f y) := by
  rw [MVAlgebra.mvDist_def, map_mvAdd, map_mvSub, map_mvSub, MVAlgebra.mvDist_def]

/-- An `MVHom` is injective if and only if its zero preimage is `{mvZero}`. -/
theorem injective_iff_eq_zero (f : MVHom A B) :
    Function.Injective f ↔ ∀ x : A, f x = MVAlgebra.mvZero → x = MVAlgebra.mvZero :=
  ⟨fun hf _ hx ↦ hf (hx.trans (map_mvZero f).symm), fun h _ _ hxy ↦
    MVAlgebra.mvDist_eq_zero_iff.mp (h _ (by rw [map_mvDist, hxy, MVAlgebra.mvDist_self]))⟩

/-- View an `MVHom A B` as a `PseudoMVHom` between the induced commutative pseudo MV-algebras. -/
def toPseudoMVHom (f : MVHom A B) :
    @PseudoMVHom A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
  ⟨⟨⟨f, map_mvZero f⟩, map_mvAdd f⟩, map_mvNeg f, map_mvNeg f⟩

theorem toPseudoMVHom_def (f : MVHom A B) : ⇑f.toPseudoMVHom = ⇑f := rfl

@[simp, grind =] theorem toPseudoMVHom_apply (f : MVHom A B) (x : A) :
    f.toPseudoMVHom x = f x := rfl
end MVHom

namespace PseudoMVHom
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
/-- View a `PseudoMVHom` between `MVAlgebra.toPseudoMVAlgebra` instances as an `MVHom A B`. -/
def toMVHom
    (f : @PseudoMVHom A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B)) :
    MVHom A B :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
  ⟨f, f.map_zero', f.map_pNegL', f.map_add'⟩

theorem toMVHom_def
    (f : @PseudoMVHom A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B)) :
    ⇑f.toMVHom = ⇑f := rfl

@[simp, grind =] theorem toMVHom_apply
    (f : @PseudoMVHom A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B))
    (x : A) : f.toMVHom x = f x := rfl
end PseudoMVHom

namespace MVHom
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
/-- Canonical bijection between `MVHom A B` and `PseudoMVHom` on `MVAlgebra.toPseudoMVAlgebra`. -/
def equivPseudoMVHom :
    MVHom A B ≃ @PseudoMVHom A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B) :=
  ⟨toPseudoMVHom, PseudoMVHom.toMVHom, fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ by
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
    exact PseudoMVHom.ext fun _ ↦ rfl⟩

theorem equivPseudoMVHom_def : ⇑(equivPseudoMVHom (A := A) (B := B)) = toPseudoMVHom := rfl

@[simp, grind =] theorem equivPseudoMVHom_apply (f : MVHom A B) :
    equivPseudoMVHom f = f.toPseudoMVHom := rfl

@[simp, grind =] theorem equivPseudoMVHom_symm_apply
    (f : @PseudoMVHom A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B)) :
    equivPseudoMVHom.symm f = f.toMVHom := rfl
end MVHom

/-! ### Section 2: Bundled MV-Algebra Isomorphisms `MVEquiv` -/

/-- Bundled MV-algebra isomorphism `e : MVEquiv A B`, a bijective map preserving `mvZero`, `mvNeg`,
and `mvAdd`. -/
structure MVEquiv (A B : Type*) [MVAlgebra A] [MVAlgebra B] extends A ≃ B where
  /-- Preservation of `mvZero`. -/
  map_mvZero' : toFun MVAlgebra.mvZero = MVAlgebra.mvZero
  /-- Preservation of `mvNeg`. -/
  map_mvNeg' (x : A) : toFun (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (toFun x)
  /-- Preservation of `mvAdd`. -/
  map_mvAdd' (x y : A) : toFun (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (toFun x) (toFun y)

namespace MVEquiv
variable {A B C : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]
/-- `EquivLike` instance for bundled MV-algebra isomorphisms. -/
instance instEquivLike : EquivLike (MVEquiv A B) A B :=
  ⟨fun e ↦ e.toFun, fun e ↦ e.invFun, fun e ↦ e.left_inv, fun e ↦ e.right_inv,
    fun e₁ e₂ h _ ↦ by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h⟩

/-- Extensionality for `MVEquiv A B`. -/
@[ext] theorem ext {e₁ e₂ : MVEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toEquiv_apply (e : MVEquiv A B) (x : A) : e.toEquiv x = e x := rfl

@[simp, grind =] theorem map_mvZero (e : MVEquiv A B) : e MVAlgebra.mvZero = MVAlgebra.mvZero :=
  e.map_mvZero'

@[simp, grind =] theorem map_mvNeg (e : MVEquiv A B) (x : A) :
    e (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (e x) := e.map_mvNeg' x

@[simp, grind =] theorem map_mvAdd (e : MVEquiv A B) (x y : A) :
    e (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (e x) (e y) := e.map_mvAdd' x y

/-- Underlying `MVHom A B` of an `MVEquiv A B`. -/
def toMVHom (e : MVEquiv A B) : MVHom A B := ⟨e, e.map_mvZero', e.map_mvNeg', e.map_mvAdd'⟩

theorem toMVHom_def (e : MVEquiv A B) : ⇑e.toMVHom = ⇑e := rfl

@[simp, grind =] theorem toMVHom_apply (e : MVEquiv A B) (x : A) : e.toMVHom x = e x := rfl

@[simp, grind =] theorem map_mvOne (e : MVEquiv A B) : e MVAlgebra.mvOne = MVAlgebra.mvOne :=
  e.toMVHom.map_mvOne

@[simp, grind =] theorem map_mvMul (e : MVEquiv A B) (x y : A) :
    e (MVAlgebra.mvMul x y) = MVAlgebra.mvMul (e x) (e y) := e.toMVHom.map_mvMul x y

@[simp, grind =] theorem map_mvSub (e : MVEquiv A B) (x y : A) :
    e (MVAlgebra.mvSub x y) = MVAlgebra.mvSub (e x) (e y) := e.toMVHom.map_mvSub x y

@[simp, grind =] theorem map_mvSup (e : MVEquiv A B) (x y : A) :
    e (MVAlgebra.mvSup x y) = MVAlgebra.mvSup (e x) (e y) := e.toMVHom.map_mvSup x y

@[simp, grind =] theorem map_mvInf (e : MVEquiv A B) (x y : A) :
    e (MVAlgebra.mvInf x y) = MVAlgebra.mvInf (e x) (e y) := e.toMVHom.map_mvInf x y

variable (A) in
/-- Identity MV-algebra isomorphism on `A`. -/
@[refl] def refl : MVEquiv A A := ⟨Equiv.refl A, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem refl_def : ⇑(MVEquiv.refl A) = _root_.id := rfl

@[simp, grind =] theorem refl_apply (x : A) : MVEquiv.refl A x = x := rfl

/-- Inverse of an MV-algebra isomorphism `e : MVEquiv A B`. -/
@[symm] def symm (e : MVEquiv A B) : MVEquiv B A where
  toEquiv := e.toEquiv.symm
  map_mvZero' := e.toEquiv.injective <| (e.right_inv MVAlgebra.mvZero).trans e.map_mvZero'.symm
  map_mvNeg' y := e.toEquiv.injective <| (e.right_inv (MVAlgebra.mvNeg y)).trans
    ((congrArg MVAlgebra.mvNeg (e.right_inv y).symm).trans (e.map_mvNeg' _).symm)
  map_mvAdd' y₁ y₂ := e.toEquiv.injective <| (e.right_inv (MVAlgebra.mvAdd y₁ y₂)).trans
    ((congrArg₂ MVAlgebra.mvAdd (e.right_inv y₁).symm (e.right_inv y₂).symm).trans
      (e.map_mvAdd' _ _).symm)

theorem symm_def (e : MVEquiv A B) : ⇑e.symm = e.invFun := rfl

@[simp, grind =] theorem symm_apply_apply (e : MVEquiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : MVEquiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_symm (e : MVEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of MV-algebra isomorphisms. -/
@[trans] def trans (e₁ : MVEquiv A B) (e₂ : MVEquiv B C) : MVEquiv A C :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, (congrArg e₂.toFun e₁.map_mvZero').trans e₂.map_mvZero',
    fun x ↦ (congrArg e₂.toFun (e₁.map_mvNeg' x)).trans (e₂.map_mvNeg' (e₁.toFun x)),
    fun x y ↦ (congrArg e₂.toFun (e₁.map_mvAdd' x y)).trans (e₂.map_mvAdd' _ _)⟩

theorem trans_def (e₁ : MVEquiv A B) (e₂ : MVEquiv B C) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] theorem trans_apply (e₁ : MVEquiv A B) (e₂ : MVEquiv B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct an `MVEquiv A B` from a bijective `MVHom A B`. -/
noncomputable def ofBijective (f : MVHom A B) (hf : Function.Bijective f) : MVEquiv A B :=
  ⟨Equiv.ofBijective f hf, f.map_mvZero, f.map_mvNeg, f.map_mvAdd⟩

theorem ofBijective_def (f : MVHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := rfl

@[simp, grind =] theorem ofBijective_apply (f : MVHom A B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

/-- Every `MVEquiv` preserves and reflects `MVAlgebra.mvLe`. -/
theorem map_mvLe_iff (e : MVEquiv A B) {x y : A} :
    MVAlgebra.mvLe (e x) (e y) ↔ MVAlgebra.mvLe x y :=
  ⟨fun h ↦ by
    have h' := e.symm.toMVHom.map_mvLe h
    rwa [toMVHom_apply, toMVHom_apply, symm_apply_apply, symm_apply_apply] at h',
    fun h ↦ e.toMVHom.map_mvLe h⟩

/-- Canonical order isomorphism between the residuated-lattice orderings of `A` and `B` induced by
`e : MVEquiv A B`. -/
def toOrderIso (e : MVEquiv A B) :
    MVAlgebra.AsResiduatedLattice A ≃o MVAlgebra.AsResiduatedLattice B :=
  ⟨MVAlgebra.ofAsResiduatedLattice.trans (e.toEquiv.trans MVAlgebra.toAsResiduatedLattice),
    e.map_mvLe_iff⟩

theorem toOrderIso_def (e : MVEquiv A B) (x : MVAlgebra.AsResiduatedLattice A) :
    e.toOrderIso x = MVAlgebra.toAsResiduatedLattice (e (MVAlgebra.ofAsResiduatedLattice x)) := rfl

@[simp, grind =] theorem toOrderIso_apply (e : MVEquiv A B) (x : A) :
    e.toOrderIso (MVAlgebra.toAsResiduatedLattice x) = MVAlgebra.toAsResiduatedLattice (e x) := rfl

@[simp, grind =] theorem toOrderIso_symm_apply (e : MVEquiv A B) (y : B) :
    e.toOrderIso.symm (MVAlgebra.toAsResiduatedLattice y) =
      MVAlgebra.toAsResiduatedLattice (e.symm y) := rfl

/-- Canonical bijection between `MVEquiv A B` and `PseudoMVEquiv` on
`MVAlgebra.toPseudoMVAlgebra`. -/
def equivPseudoMVEquiv :
    MVEquiv A B ≃
      @PseudoMVEquiv A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B) :=
  ⟨fun e ↦ let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
    ⟨⟨e.toEquiv, e.map_mvAdd'⟩, e.map_mvNeg', e.map_mvNeg'⟩,
   fun e ↦ let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
    ⟨e.toEquiv, map_zero e, e.map_pNegL', e.map_add'⟩,
   fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ by
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
    exact PseudoMVEquiv.ext fun _ ↦ rfl⟩

theorem equivPseudoMVEquiv_apply_val (e : MVEquiv A B) (x : A) :
    (equivPseudoMVEquiv e) x = e x := rfl

@[simp, grind =] theorem equivPseudoMVEquiv_symm_apply_val
    (e : @PseudoMVEquiv A B (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B))
    (x : A) : (equivPseudoMVEquiv.symm e) x = e x := rfl
end MVEquiv

/-! ### Section 3: Bundled MV-Subalgebras `MVSubalgebra` -/

/-- A bundled MV-subalgebra of an MV-algebra `A`: a subset containing `mvZero` and closed under
`mvNeg` and `mvAdd`. -/
structure MVSubalgebra (A : Type*) [MVAlgebra A] where
  /-- Underlying carrier subset of `A`. -/
  carrier : Set A
  /-- Closure under `mvZero`. -/
  mvZero_mem' : MVAlgebra.mvZero ∈ carrier
  /-- Closure under `mvNeg`. -/
  mvNeg_mem' : ∀ {x : A}, x ∈ carrier → MVAlgebra.mvNeg x ∈ carrier
  /-- Closure under `mvAdd`. -/
  mvAdd_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → MVAlgebra.mvAdd x y ∈ carrier

namespace MVSubalgebra
section Basic
variable {A : Type*} [MVAlgebra A]
/-- `SetLike` instance for `MVSubalgebra A`. -/
instance instSetLike : SetLike (MVSubalgebra A) A :=
  ⟨MVSubalgebra.carrier, fun S₁ S₂ h ↦ by cases S₁; cases S₂; congr⟩

/-- Inclusion partial order on `MVSubalgebra A`. -/
instance instPartialOrder : PartialOrder (MVSubalgebra A) :=
  PartialOrder.ofSetLike (MVSubalgebra A)

/-- Extensionality for `MVSubalgebra A`. -/
@[ext] theorem ext {S₁ S₂ : MVSubalgebra A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

@[simp] theorem mvZero_mem (S : MVSubalgebra A) : MVAlgebra.mvZero ∈ S := S.mvZero_mem'

theorem mvNeg_mem (S : MVSubalgebra A) {x : A} (hx : x ∈ S) : MVAlgebra.mvNeg x ∈ S :=
  S.mvNeg_mem' hx

theorem mvAdd_mem (S : MVSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    MVAlgebra.mvAdd x y ∈ S := S.mvAdd_mem' hx hy

@[simp] theorem mvOne_mem (S : MVSubalgebra A) : MVAlgebra.mvOne ∈ S := S.mvNeg_mem S.mvZero_mem

theorem mvMul_mem (S : MVSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    MVAlgebra.mvMul x y ∈ S := S.mvNeg_mem (S.mvAdd_mem (S.mvNeg_mem hx) (S.mvNeg_mem hy))

theorem mvSup_mem (S : MVSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    MVAlgebra.mvSup x y ∈ S := S.mvAdd_mem (S.mvNeg_mem (S.mvAdd_mem (S.mvNeg_mem hx) hy)) hy

theorem mvInf_mem (S : MVSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    MVAlgebra.mvInf x y ∈ S := S.mvNeg_mem (S.mvSup_mem (S.mvNeg_mem hx) (S.mvNeg_mem hy))

/-- Arbitrary infimum of a set of MV-subalgebras (given by carrier intersection). -/
instance instInfSet : InfSet (MVSubalgebra A) :=
  ⟨fun s ↦ ⟨⋂ S ∈ s, (S : Set A), Set.mem_iInter₂.mpr fun S _ ↦ S.mvZero_mem,
    fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦ S.mvNeg_mem (Set.mem_iInter₂.mp hx S hS),
    fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
      S.mvAdd_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)⟩⟩

@[simp] theorem mem_sInf {s : Set (MVSubalgebra A)} {x : A} : x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S :=
  Set.mem_iInter₂

@[simp, norm_cast] theorem coe_sInf (s : Set (MVSubalgebra A)) :
    ((sInf s : MVSubalgebra A) : Set A) = ⋂ S ∈ s, (S : Set A) := rfl

/-- Arbitrary supremum of a set of MV-subalgebras. -/
instance instSupSet : SupSet (MVSubalgebra A) := ⟨fun s ↦ sInf {T | ∀ S ∈ s, S ≤ T}⟩

/-- Complete lattice structure on `MVSubalgebra A` ordered by inclusion, with `⊥ = {0, 1}`. -/
instance instCompleteLattice : CompleteLattice (MVSubalgebra A) where
  sup S₁ S₂ := sInf {T | S₁ ≤ T ∧ S₂ ≤ T}
  inf S₁ S₂ := ⟨(S₁ : Set A) ∩ (S₂ : Set A), ⟨S₁.mvZero_mem, S₂.mvZero_mem⟩,
    fun hx ↦ ⟨S₁.mvNeg_mem hx.1, S₂.mvNeg_mem hx.2⟩,
    fun hx hy ↦ ⟨S₁.mvAdd_mem hx.1 hy.1, S₂.mvAdd_mem hx.2 hy.2⟩⟩
  sSup := sSup
  sInf := sInf
  top := ⟨Set.univ, trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  bot := ⟨{MVAlgebra.mvZero, MVAlgebra.mvOne}, Or.inl rfl,
    by rintro x (rfl | rfl)
       · exact Or.inr rfl
       · exact Or.inl MVAlgebra.mvNeg_one,
    by rintro x y (rfl | rfl) (rfl | rfl)
       · exact Or.inl (MVAlgebra.mvAdd_zero _)
       · exact Or.inr (MVAlgebra.zero_mvAdd _)
       · exact Or.inr (MVAlgebra.mvAdd_zero _)
       · exact Or.inr (MVAlgebra.mvAdd_one _)⟩
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hT ↦ hT.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hT ↦ hT.2 hx
  sup_le _ _ T h₁ h₂ _ hx := mem_sInf.mp hx T ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le S _ hx := hx.elim (fun h ↦ h ▸ S.mvZero_mem) (fun h ↦ h ▸ S.mvOne_mem)
  isLUB_sSup _ := ⟨fun S hS _ hx ↦ mem_sInf.mpr fun _ hT ↦ hT S hS hx,
    fun T hT _ hx ↦ mem_sInf.mp hx T hT⟩
  isGLB_sInf _ := ⟨fun S hS _ hx ↦ mem_sInf.mp hx S hS,
    fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : MVSubalgebra A) := trivial

@[simp, norm_cast] theorem coe_top : ((⊤ : MVSubalgebra A) : Set A) = Set.univ := rfl

/-- Membership characterization for the bottom MV-subalgebra: `x ∈ ⊥ ↔ x = 0 ∨ x = 1`. -/
@[simp, grind =] theorem mem_bot_iff {x : A} :
    x ∈ (⊥ : MVSubalgebra A) ↔ x = MVAlgebra.mvZero ∨ x = MVAlgebra.mvOne := Iff.rfl

@[simp, norm_cast] theorem coe_bot :
    ((⊥ : MVSubalgebra A) : Set A) = {MVAlgebra.mvZero, MVAlgebra.mvOne} := rfl

@[simp] theorem mem_inf {S₁ S₂ : MVSubalgebra A} {x : A} : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ :=
  Iff.rfl

@[simp, norm_cast] theorem coe_inf (S₁ S₂ : MVSubalgebra A) :
    ((S₁ ⊓ S₂ : MVSubalgebra A) : Set A) = (S₁ : Set A) ∩ (S₂ : Set A) := rfl

/-- The MV-subalgebra `MVSubalgebra.span s` generated by a subset `s : Set A`. -/
def span (s : Set A) : MVSubalgebra A := sInf {S : MVSubalgebra A | s ⊆ S}

theorem span_def (s : Set A) : span s = sInf {S : MVSubalgebra A | s ⊆ S} := rfl

theorem mem_span_iff {s : Set A} {x : A} :
    x ∈ span s ↔ ∀ S : MVSubalgebra A, s ⊆ S → x ∈ S := mem_sInf

theorem subset_span (s : Set A) : s ⊆ span s := fun _ hx ↦ mem_span_iff.mpr fun _ hS ↦ hS hx

@[simp, grind =] theorem span_le {s : Set A} {S : MVSubalgebra A} : span s ≤ S ↔ s ⊆ S :=
  ⟨fun h _ hx ↦ h (subset_span s hx), fun h _ hx ↦ mem_span_iff.mp hx S h⟩

/-- Galois insertion between `MVSubalgebra.span` and carrier coercion `SetLike.coe`. -/
def gi : GaloisInsertion (span : Set A → MVSubalgebra A) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h)
    (fun _ _ h ↦ span_le.mpr (h.trans (subset_span _))) subset_span
    fun S ↦ le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (S : Set A))

@[simp] theorem span_empty : span (∅ : Set A) = ⊥ := gi.gc.l_bot

@[simp] theorem span_eq_self (S : MVSubalgebra A) : span (S : Set A) = S := gi.l_u_eq S

/-- Induced `MVAlgebra` instance on the subtype of an `MVSubalgebra A`. -/
instance instMVAlgebra (S : MVSubalgebra A) : MVAlgebra S :=
  ⟨fun x y ↦ ⟨MVAlgebra.mvAdd x.val y.val, S.mvAdd_mem x.property y.property⟩,
   fun x ↦ ⟨MVAlgebra.mvNeg x.val, S.mvNeg_mem x.property⟩, ⟨MVAlgebra.mvZero, S.mvZero_mem⟩,
   fun x y z ↦ Subtype.ext (MVAlgebra.mvAdd_assoc x.val y.val z.val),
   fun x y ↦ Subtype.ext (MVAlgebra.mvAdd_comm x.val y.val),
   fun x ↦ Subtype.ext (MVAlgebra.mvAdd_zero x.val),
   fun x ↦ Subtype.ext (MVAlgebra.mvNeg_neg x.val),
   fun x ↦ Subtype.ext (MVAlgebra.mvAdd_neg_zero x.val),
   fun x y ↦ Subtype.ext (MVAlgebra.lukasiewicz x.val y.val)⟩

@[simp, norm_cast] theorem coe_mvZero (S : MVSubalgebra A) :
    ((MVAlgebra.mvZero : S) : A) = MVAlgebra.mvZero := rfl

@[simp, norm_cast] theorem coe_mvOne (S : MVSubalgebra A) :
    ((MVAlgebra.mvOne : S) : A) = MVAlgebra.mvOne := rfl

@[simp, norm_cast] theorem coe_mvNeg (S : MVSubalgebra A) (x : S) :
    ((MVAlgebra.mvNeg x : S) : A) = MVAlgebra.mvNeg (x : A) := rfl

@[simp, norm_cast] theorem coe_mvAdd (S : MVSubalgebra A) (x y : S) :
    ((MVAlgebra.mvAdd x y : S) : A) = MVAlgebra.mvAdd (x : A) (y : A) := rfl

/-- Canonical subtype inclusion `S → A` as a bundled `MVHom`. -/
def subtype (S : MVSubalgebra A) : MVHom S A := ⟨Subtype.val, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem subtype_def (S : MVSubalgebra A) : ⇑S.subtype = Subtype.val := rfl

@[simp, grind =] theorem subtype_apply (S : MVSubalgebra A) (x : S) : S.subtype x = (x : A) := rfl

/-- The canonical inclusion homomorphism `S.subtype : MVHom S A` is injective. -/
theorem subtype_injective (S : MVSubalgebra A) : Function.Injective S.subtype :=
  Subtype.val_injective

/-- Order isomorphism between `MVSubalgebra A` and `PseudoMVSubalgebra` on
`MVAlgebra.toPseudoMVAlgebra A`. -/
def orderIsoPseudoMVSubalgebra :
    MVSubalgebra A ≃o @PseudoMVSubalgebra A (MVAlgebra.toPseudoMVAlgebra A) :=
  ⟨⟨fun S ↦ let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
      { carrier := S.carrier, zero_mem' := S.mvZero_mem', add_mem' := S.mvAdd_mem',
        pNegL_mem' := S.mvNeg_mem', pNegR_mem' := S.mvNeg_mem' },
    fun S ↦ let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
      ⟨S.carrier, S.zero_mem', S.pNegL_mem', S.add_mem'⟩,
    fun _ ↦ ext fun _ ↦ Iff.rfl, fun _ ↦ by
      let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
      exact PseudoMVSubalgebra.ext fun _ ↦ Iff.rfl⟩, Iff.rfl⟩

@[simp, grind =] theorem mem_orderIsoPseudoMVSubalgebra {S : MVSubalgebra A} {x : A} :
    @Membership.mem A (@PseudoMVSubalgebra A (MVAlgebra.toPseudoMVAlgebra A))
      (@SetLike.instMembership _ A
        (@PseudoMVSubalgebra.instSetLike A (MVAlgebra.toPseudoMVAlgebra A)))
      (orderIsoPseudoMVSubalgebra S) x ↔ x ∈ S := Iff.rfl
end Basic

section Functorial
variable {A B C : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]
/-- Preimage of an `MVSubalgebra B` along an `MVHom A B`. -/
def comap (f : MVHom A B) (T : MVSubalgebra B) : MVSubalgebra A :=
  ⟨f ⁻¹' T, by rw [Set.mem_preimage, f.map_mvZero]; exact T.mvZero_mem,
    fun hx ↦ by rw [Set.mem_preimage, f.map_mvNeg]; exact T.mvNeg_mem hx,
    fun hx hy ↦ by rw [Set.mem_preimage, f.map_mvAdd]; exact T.mvAdd_mem hx hy⟩

theorem comap_def (f : MVHom A B) (T : MVSubalgebra B) : (T.comap f : Set A) = f ⁻¹' T := rfl

@[simp, grind =] theorem mem_comap {f : MVHom A B} {T : MVSubalgebra B} {x : A} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

@[simp] theorem comap_id (S : MVSubalgebra A) : S.comap (MVHom.id A) = S := rfl

theorem comap_comp (g : MVHom B C) (f : MVHom A B) (T : MVSubalgebra C) :
    T.comap (g.comp f) = (T.comap g).comap f := rfl

/-- Direct image of an `MVSubalgebra A` along an `MVHom A B`. -/
def map (f : MVHom A B) (S : MVSubalgebra A) : MVSubalgebra B :=
  ⟨f '' S, ⟨MVAlgebra.mvZero, S.mvZero_mem, f.map_mvZero⟩,
    fun ⟨x, hx, ha⟩ ↦ ⟨MVAlgebra.mvNeg x, S.mvNeg_mem hx, ha ▸ f.map_mvNeg x⟩,
    fun ⟨x, hx, ha⟩ ⟨y, hy, hb⟩ ↦
      ⟨MVAlgebra.mvAdd x y, S.mvAdd_mem hx hy, ha ▸ hb ▸ f.map_mvAdd x y⟩⟩

theorem map_def (f : MVHom A B) (S : MVSubalgebra A) : (S.map f : Set B) = f '' S := rfl

@[simp, grind =] theorem mem_map {f : MVHom A B} {S : MVSubalgebra A} {y : B} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

/-- Direct image `MVSubalgebra.map f` and preimage `MVSubalgebra.comap f` form a Galois
connection between the subalgebra lattices of `A` and `B`. -/
theorem gc_map_comap (f : MVHom A B) :
    GaloisConnection (MVSubalgebra.map f) (MVSubalgebra.comap f) := fun _ _ ↦ Set.image_subset_iff

@[simp] theorem map_id (S : MVSubalgebra A) : S.map (MVHom.id A) = S :=
  SetLike.coe_injective (Set.image_id _)

theorem map_comp (g : MVHom B C) (f : MVHom A B) (S : MVSubalgebra A) :
    S.map (g.comp f) = (S.map f).map g := SetLike.coe_injective (Set.image_comp g f S)
end Functorial
end MVSubalgebra

namespace MVHom
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
/-- Range MV-subalgebra of an `MVHom A B`. -/
def range (f : MVHom A B) : MVSubalgebra B :=
  ⟨Set.range f, ⟨MVAlgebra.mvZero, f.map_mvZero⟩,
    fun ⟨x, hx⟩ ↦ ⟨MVAlgebra.mvNeg x, hx ▸ f.map_mvNeg x⟩,
    fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨MVAlgebra.mvAdd x y, hx ▸ hy ▸ f.map_mvAdd x y⟩⟩

theorem range_def (f : MVHom A B) : (f.range : Set B) = Set.range f := rfl

@[simp, grind =] theorem mem_range {f : MVHom A B} {y : B} : y ∈ f.range ↔ ∃ x : A, f x = y :=
  Iff.rfl

/-- Codomain restriction of `f : MVHom A B` onto its range subalgebra `f.range`. -/
def rangeRestrict (f : MVHom A B) : MVHom A f.range :=
  ⟨fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, Subtype.ext f.map_mvZero, fun x ↦ Subtype.ext (f.map_mvNeg x),
    fun x y ↦ Subtype.ext (f.map_mvAdd x y)⟩

theorem rangeRestrict_def (f : MVHom A B) (x : A) : f.rangeRestrict x = ⟨f x, ⟨x, rfl⟩⟩ := rfl

@[simp, grind =] theorem coe_rangeRestrict (f : MVHom A B) (x : A) :
    (f.rangeRestrict x : B) = f x := rfl

/-- The codomain restriction `f.rangeRestrict : MVHom A f.range` is surjective. -/
theorem rangeRestrict_surjective (f : MVHom A B) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
end MVHom

namespace MVEquiv
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
/-- An injective `MVHom A B` induces an MV-algebra isomorphism `A ≃_MV f.range`. -/
noncomputable def ofInjective (f : MVHom A B) (hf : Function.Injective f) : MVEquiv A f.range :=
  ofBijective f.rangeRestrict ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

theorem ofInjective_def (f : MVHom A B) (hf : Function.Injective f) (x : A) :
    ofInjective f hf x = ⟨f x, ⟨x, rfl⟩⟩ := rfl

@[simp, grind =] theorem coe_ofInjective_apply (f : MVHom A B) (hf : Function.Injective f)
    (x : A) : (ofInjective f hf x : B) = f x := rfl
end MVEquiv

/-! ### Section 4: Products, Indexed Products, and Continuous Function MV-Algebras -/

namespace MVAlgebra
section Prod
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
/-- Coordinatewise `MVAlgebra` structure on the binary product `A × B`. -/
instance instMVAlgebraProd : MVAlgebra (A × B) :=
  ⟨fun p q ↦ (mvAdd p.1 q.1, mvAdd p.2 q.2), fun p ↦ (mvNeg p.1, mvNeg p.2), (mvZero, mvZero),
   fun p q r ↦ Prod.ext (mvAdd_assoc p.1 q.1 r.1) (mvAdd_assoc p.2 q.2 r.2),
   fun p q ↦ Prod.ext (mvAdd_comm p.1 q.1) (mvAdd_comm p.2 q.2),
   fun p ↦ Prod.ext (mvAdd_zero p.1) (mvAdd_zero p.2),
   fun p ↦ Prod.ext (mvNeg_neg p.1) (mvNeg_neg p.2),
   fun p ↦ Prod.ext (mvAdd_neg_zero p.1) (mvAdd_neg_zero p.2),
   fun p q ↦ Prod.ext (lukasiewicz p.1 q.1) (lukasiewicz p.2 q.2)⟩

@[simp, grind =] theorem fst_mvZero : (mvZero : A × B).1 = mvZero := rfl

@[simp, grind =] theorem snd_mvZero : (mvZero : A × B).2 = mvZero := rfl

@[simp, grind =] theorem fst_mvOne : (mvOne : A × B).1 = mvOne := rfl

@[simp, grind =] theorem snd_mvOne : (mvOne : A × B).2 = mvOne := rfl

@[simp, grind =] theorem fst_mvNeg (p : A × B) : (mvNeg p).1 = mvNeg p.1 := rfl

@[simp, grind =] theorem snd_mvNeg (p : A × B) : (mvNeg p).2 = mvNeg p.2 := rfl

@[simp, grind =] theorem fst_mvAdd (p q : A × B) : (mvAdd p q).1 = mvAdd p.1 q.1 := rfl

@[simp, grind =] theorem snd_mvAdd (p q : A × B) : (mvAdd p q).2 = mvAdd p.2 q.2 := rfl

@[simp, grind =] theorem mvLe_prod_iff {p q : A × B} : mvLe p q ↔ mvLe p.1 q.1 ∧ mvLe p.2 q.2 := by
  rw [mvLe_def, mvLe_def, mvLe_def, Prod.ext_iff]; rfl
end Prod

section Pi
variable {ι : Type*} {F : ι → Type*} [∀ i : ι, MVAlgebra (F i)]
/-- Coordinatewise `MVAlgebra` structure on the dependent product `∀ i : ι, F i`. -/
instance instMVAlgebraPi : MVAlgebra (∀ i : ι, F i) :=
  ⟨fun f g i ↦ mvAdd (f i) (g i), fun f i ↦ mvNeg (f i), fun _ ↦ mvZero,
   fun f g h ↦ funext fun i ↦ mvAdd_assoc (f i) (g i) (h i),
   fun f g ↦ funext fun i ↦ mvAdd_comm (f i) (g i),
   fun f ↦ funext fun i ↦ mvAdd_zero (f i),
   fun f ↦ funext fun i ↦ mvNeg_neg (f i),
   fun f ↦ funext fun i ↦ mvAdd_neg_zero (f i),
   fun f g ↦ funext fun i ↦ lukasiewicz (f i) (g i)⟩

@[simp] theorem mvZero_pi_apply (i : ι) : (mvZero : ∀ j : ι, F j) i = mvZero := rfl

@[simp] theorem mvOne_pi_apply (i : ι) : (mvOne : ∀ j : ι, F j) i = mvOne := rfl

@[simp, grind =] theorem mvNeg_pi_apply (f : ∀ j : ι, F j) (i : ι) : (mvNeg f) i = mvNeg (f i) :=
  rfl

@[simp, grind =] theorem mvAdd_pi_apply (f g : ∀ j : ι, F j) (i : ι) :
    (mvAdd f g) i = mvAdd (f i) (g i) := rfl

@[simp, grind =] theorem mvLe_pi_iff {f g : ∀ i : ι, F i} :
    mvLe f g ↔ ∀ i : ι, mvLe (f i) (g i) := by rw [mvLe_def, funext_iff]; rfl
end Pi

section ContinuousMapUnitInterval
variable {X : Type*} [TopologicalSpace X]
/-- Pointwise `MVAlgebra` structure on continuous unit-interval functions `C(X, unitInterval)`. -/
noncomputable instance instMVAlgebraContinuousMap : MVAlgebra C(X, unitInterval) :=
  ⟨fun f g ↦ ⟨fun x ↦ mvAdd (f x) (g x), Continuous.subtype_mk
    ((continuous_subtypeVal.comp f.continuous |>.add
      (continuous_subtypeVal.comp g.continuous)).min continuous_const) _⟩,
   fun f ↦ ⟨fun x ↦ mvNeg (f x),
    Continuous.subtype_mk (continuous_const.sub (continuous_subtypeVal.comp f.continuous)) _⟩,
   ⟨fun _ ↦ mvZero, continuous_const⟩,
   fun f g h ↦ ContinuousMap.ext fun x ↦ mvAdd_assoc (f x) (g x) (h x),
   fun f g ↦ ContinuousMap.ext fun x ↦ mvAdd_comm (f x) (g x),
   fun f ↦ ContinuousMap.ext fun x ↦ mvAdd_zero (f x),
   fun f ↦ ContinuousMap.ext fun x ↦ mvNeg_neg (f x),
   fun f ↦ ContinuousMap.ext fun x ↦ mvAdd_neg_zero (f x),
   fun f g ↦ ContinuousMap.ext fun x ↦ lukasiewicz (f x) (g x)⟩

@[simp, grind =] theorem mvZero_continuousMap_apply (x : X) :
    (mvZero : C(X, unitInterval)) x = mvZero := rfl

@[simp, grind =] theorem mvOne_continuousMap_apply (x : X) :
    (mvOne : C(X, unitInterval)) x = mvOne := rfl

@[simp, grind =] theorem mvNeg_continuousMap_apply (f : C(X, unitInterval)) (x : X) :
    (mvNeg f) x = mvNeg (f x) := rfl

@[simp, grind =] theorem mvAdd_continuousMap_apply (f g : C(X, unitInterval)) (x : X) :
    (mvAdd f g) x = mvAdd (f x) (g x) := rfl

@[simp, grind =] theorem mvLe_continuousMap_iff {f g : C(X, unitInterval)} :
    mvLe f g ↔ ∀ x : X, f x ≤ g x := by
  rw [mvLe_def, ContinuousMap.ext_iff]; exact forall_congr' fun _ ↦ mvLe_icc_iff
end ContinuousMapUnitInterval
end MVAlgebra

namespace MVHom
section ProdUniversal
variable {A B C : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]
variable (A B) in
/-- First coordinate projection `A × B → A` as a bundled `MVHom`. -/
def fst : MVHom (A × B) A := ⟨Prod.fst, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem fst_def : ⇑(fst A B) = Prod.fst := rfl

@[simp, grind =] theorem fst_apply (p : A × B) : fst A B p = p.1 := rfl

variable (A B) in
/-- Second coordinate projection `A × B → B` as a bundled `MVHom`. -/
def snd : MVHom (A × B) B := ⟨Prod.snd, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem snd_def : ⇑(snd A B) = Prod.snd := rfl

@[simp, grind =] theorem snd_apply (p : A × B) : snd A B p = p.2 := rfl

/-- Universal pairing homomorphism `C → A × B` induced by `f : MVHom C A` and `g : MVHom C B`. -/
def prod (f : MVHom C A) (g : MVHom C B) : MVHom C (A × B) :=
  ⟨fun c ↦ (f c, g c), Prod.ext f.map_mvZero g.map_mvZero,
    fun x ↦ Prod.ext (f.map_mvNeg x) (g.map_mvNeg x),
    fun x y ↦ Prod.ext (f.map_mvAdd x y) (g.map_mvAdd x y)⟩

theorem prod_def (f : MVHom C A) (g : MVHom C B) : ⇑(prod f g) = fun c ↦ (f c, g c) := rfl

@[simp, grind =] theorem prod_apply (f : MVHom C A) (g : MVHom C B) (c : C) :
    prod f g c = (f c, g c) := rfl

@[simp] theorem fst_comp_prod (f : MVHom C A) (g : MVHom C B) :
    (fst A B).comp (prod f g) = f := ext fun _ ↦ rfl

@[simp] theorem snd_comp_prod (f : MVHom C A) (g : MVHom C B) :
    (snd A B).comp (prod f g) = g := ext fun _ ↦ rfl

/-- Universal property of binary products: `MVHom C (A × B) ≃ MVHom C A × MVHom C B`. -/
def prodEquiv : MVHom C (A × B) ≃ MVHom C A × MVHom C B :=
  ⟨fun h ↦ ((fst A B).comp h, (snd A B).comp h), fun p ↦ prod p.1 p.2,
    fun _ ↦ ext fun _ ↦ rfl, fun p ↦ Prod.ext (fst_comp_prod p.1 p.2) (snd_comp_prod p.1 p.2)⟩

theorem prodEquiv_def (h : MVHom C (A × B)) :
    prodEquiv h = ((fst A B).comp h, (snd A B).comp h) := rfl

@[simp, grind =] theorem prodEquiv_apply (h : MVHom C (A × B)) :
    prodEquiv h = ((fst A B).comp h, (snd A B).comp h) := rfl

@[simp, grind =] theorem prodEquiv_symm_apply (p : MVHom C A × MVHom C B) :
    prodEquiv.symm p = prod p.1 p.2 := rfl
end ProdUniversal

section PiUniversal
variable {ι : Type*} {F : ι → Type*} [∀ i : ι, MVAlgebra (F i)] {C : Type*} [MVAlgebra C]
variable (F) in
/-- Coordinate evaluation `(∀ i : ι, F i) → F j` as a bundled `MVHom`. -/
def eval (j : ι) : MVHom (∀ i : ι, F i) (F j) := ⟨fun f ↦ f j, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem eval_def (j : ι) : ⇑(eval F j) = Function.eval j := rfl

@[simp, grind =] theorem eval_apply (f : ∀ i : ι, F i) (j : ι) : eval F j f = f j := rfl

/-- Universal pairing homomorphism `C → ∀ i : ι, F i`. -/
def pi (f : ∀ i : ι, MVHom C (F i)) : MVHom C (∀ i : ι, F i) :=
  ⟨fun c i ↦ f i c, funext fun i ↦ (f i).map_mvZero,
    fun x ↦ funext fun i ↦ (f i).map_mvNeg x, fun x y ↦ funext fun i ↦ (f i).map_mvAdd x y⟩

theorem pi_def (f : ∀ i : ι, MVHom C (F i)) : ⇑(pi f) = fun c i ↦ f i c := rfl

@[simp, grind =] theorem pi_apply (f : ∀ i : ι, MVHom C (F i)) (c : C) (i : ι) :
    pi f c i = f i c := rfl

@[simp] theorem eval_comp_pi (f : ∀ i : ι, MVHom C (F i)) (j : ι) :
    (eval F j).comp (pi f) = f j := ext fun _ ↦ rfl

/-- Universal property of indexed products: `MVHom C (∀ i, F i) ≃ ∀ i, MVHom C (F i)`. -/
def piEquiv : MVHom C (∀ i : ι, F i) ≃ ∀ i : ι, MVHom C (F i) :=
  ⟨fun h i ↦ (eval F i).comp h, pi, fun _ ↦ ext fun _ ↦ rfl,
    fun f ↦ funext fun i ↦ eval_comp_pi f i⟩

theorem piEquiv_def (h : MVHom C (∀ i : ι, F i)) : piEquiv h = fun i ↦ (eval F i).comp h := rfl

@[simp, grind =] theorem piEquiv_apply (h : MVHom C (∀ i : ι, F i)) (i : ι) :
    piEquiv h i = (eval F i).comp h := rfl

@[simp, grind =] theorem piEquiv_symm_apply (f : ∀ i : ι, MVHom C (F i)) :
    piEquiv.symm f = pi f := rfl
end PiUniversal
end MVHom

namespace ContinuousMap
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
/-- Point evaluation `f ↦ f x` as a bundled `MVHom C(X, unitInterval) unitInterval`. -/
noncomputable def mvEvalHom (x : X) : MVHom C(X, unitInterval) unitInterval :=
  ⟨fun f ↦ f x, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem mvEvalHom_def (x : X) (f : C(X, unitInterval)) : mvEvalHom x f = f x := rfl

@[simp, grind =] theorem mvEvalHom_apply (x : X) (f : C(X, unitInterval)) : mvEvalHom x f = f x :=
  rfl

/-- Pullback `g ↦ g ∘ f` along a continuous map `f : C(Y, X)` as a bundled `MVHom`. -/
noncomputable def compMVHom (f : C(Y, X)) : MVHom C(X, unitInterval) C(Y, unitInterval) :=
  ⟨fun g ↦ g.comp f, ContinuousMap.ext fun _ ↦ rfl,
    fun _ ↦ ContinuousMap.ext fun _ ↦ rfl, fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl⟩

theorem compMVHom_def (f : C(Y, X)) (g : C(X, unitInterval)) : compMVHom f g = g.comp f := rfl

@[simp, grind =] theorem compMVHom_apply (f : C(Y, X)) (g : C(X, unitInterval)) (y : Y) :
    compMVHom f g y = g (f y) := rfl

@[simp] theorem compMVHom_id : compMVHom (ContinuousMap.id X) = MVHom.id C(X, unitInterval) :=
  MVHom.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl

theorem compMVHom_comp (f : C(Y, X)) (g : C(Z, Y)) :
    compMVHom (f.comp g) = (compMVHom g).comp (compMVHom f) :=
  MVHom.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
end ContinuousMap

/-! ### Section 5: Boolean Skeleton `MVAlgebra.IsBoolean` and `MVAlgebra.BooleanSkeleton` -/

namespace MVAlgebra
section BooleanSkeleton
variable {A : Type*} [MVAlgebra A]
/-- An element `e : A` of an MV-algebra is *Boolean* (or *idempotent*) if `e ⊕ e = e`. -/
def IsBoolean (e : A) : Prop := mvAdd e e = e

theorem isBoolean_def (e : A) : IsBoolean e = (mvAdd e e = e) := rfl

@[simp, grind =] theorem isBoolean_iff {e : A} : IsBoolean e ↔ mvAdd e e = e := Iff.rfl

theorem isBoolean_zero : IsBoolean (mvZero : A) := mvAdd_zero mvZero

theorem isBoolean_one : IsBoolean (mvOne : A) := mvAdd_one mvOne

private lemma mvSup_mvNeg_of_mvAdd_self {a : A} (h : mvAdd a a = a) :
    mvSup a (mvNeg a) = mvOne := by
  have hmul : mvMul (mvNeg a) (mvNeg a) = mvNeg a := by rw [mvMul_def, mvNeg_neg, h]
  rw [mvSup_eq_mvAdd_mvSub, mvSub_def, hmul, mvAdd_mvNeg_self]

private lemma mvSup_mvNeg_iff_mvInf_mvNeg (a : A) :
    mvSup a (mvNeg a) = mvOne ↔ mvInf a (mvNeg a) = mvZero :=
  ⟨fun h ↦ by
    have h' := congrArg mvNeg h; rwa [mvNeg_mvSup, mvNeg_neg, mvInf_comm, mvNeg_one] at h',
   fun h ↦ by
    have h' := congrArg mvNeg h; rwa [mvNeg_mvInf, mvNeg_neg, mvSup_comm, ← mvOne_def] at h'⟩

private lemma mvAdd_eq_mvSup_of_mvInf_mvNeg {a : A} (h : mvInf a (mvNeg a) = mvZero) (x : A) :
    mvAdd a x = mvSup a x := by
  refine mvLe_antisymm ?_ (mvSup_le_mvAdd a x)
  rw [mvLe_iff_mvSub_eq_zero, ← mvLe_zero_iff, ← h]
  have h1 := le_mvInf (mvSub_mono (mvLe_refl (mvAdd a x)) (mvLe_mvSup_left a x))
    (mvSub_mono (mvLe_refl (mvAdd a x)) (mvLe_mvSup_right a x))
  have h2 : mvLe (mvSub (mvAdd a x) a) (mvNeg a) := by rw [mvSub_def]; exact mvMul_le_right _ _
  have h3 : mvLe (mvSub (mvAdd a x) x) a := by rw [mvAdd_comm]; exact mvSub_mvAdd_le_right x a
  exact mvLe_trans h1 (le_mvInf (mvLe_trans (mvInf_le_right _ _) h3)
    (mvLe_trans (mvInf_le_left _ _) h2))

/-- Six-way `List.TFAE` characterization of Boolean elements in an MV-algebra:
`e ⊕ e = e`, `e ⊙ e = e`, `e ∨ ¬e = 1`, `e ∧ ¬e = 0`, `∀ x, e ⊕ x = e ∨ x`, and
`∀ x, e ⊙ x = e ∧ x`. -/
theorem isBoolean_tfae (e : A) :
    List.TFAE [mvAdd e e = e, mvMul e e = e, mvSup e (mvNeg e) = mvOne,
      mvInf e (mvNeg e) = mvZero, ∀ x : A, mvAdd e x = mvSup e x,
      ∀ x : A, mvMul e x = mvInf e x] := by
  have h51 : (∀ x : A, mvAdd e x = mvSup e x) → mvAdd e e = e := fun h ↦ by rw [h e, mvSup_self]
  have h24 : mvMul e e = e → mvInf e (mvNeg e) = mvZero := fun h ↦ by
    have hn : mvAdd (mvNeg e) (mvNeg e) = mvNeg e := by
      have h' := congrArg mvNeg h; rwa [mvNeg_mvMul] at h'
    have h4' := (mvSup_mvNeg_iff_mvInf_mvNeg (mvNeg e)).mp (mvSup_mvNeg_of_mvAdd_self hn)
    rwa [mvNeg_neg, mvInf_comm] at h4'
  have h56 : (∀ x : A, mvAdd e x = mvSup e x) ↔ (∀ x : A, mvMul e x = mvInf e x) :=
    ⟨fun h x ↦ by
      have h4 : mvInf (mvNeg e) (mvNeg (mvNeg e)) = mvZero := by
        rw [mvNeg_neg, mvInf_comm]
        exact (mvSup_mvNeg_iff_mvInf_mvNeg e).mp (mvSup_mvNeg_of_mvAdd_self (h51 h))
      simpa only [mvNeg_mvAdd, mvNeg_mvSup, mvNeg_neg] using
        congrArg mvNeg (mvAdd_eq_mvSup_of_mvInf_mvNeg h4 (mvNeg x)),
     fun h x ↦ mvAdd_eq_mvSup_of_mvInf_mvNeg (h24 (by rw [h e, mvInf_self])) x⟩
  tfae_have 1 → 3 := mvSup_mvNeg_of_mvAdd_self
  tfae_have 3 ↔ 4 := mvSup_mvNeg_iff_mvInf_mvNeg e
  tfae_have 4 → 5 := mvAdd_eq_mvSup_of_mvInf_mvNeg
  tfae_have 5 → 1 := h51
  tfae_have 5 ↔ 6 := h56
  tfae_have 1 → 2 := fun h ↦
    (h56.mp (mvAdd_eq_mvSup_of_mvInf_mvNeg
      ((mvSup_mvNeg_iff_mvInf_mvNeg e).mp (mvSup_mvNeg_of_mvAdd_self h))) e).trans (mvInf_self e)
  tfae_have 2 → 4 := h24
  tfae_finish

theorem IsBoolean.mvSup_mvNeg {e : A} (he : IsBoolean e) : mvSup e (mvNeg e) = mvOne :=
  mvSup_mvNeg_of_mvAdd_self he

theorem IsBoolean.mvInf_mvNeg {e : A} (he : IsBoolean e) : mvInf e (mvNeg e) = mvZero :=
  (mvSup_mvNeg_iff_mvInf_mvNeg e).mp he.mvSup_mvNeg

theorem IsBoolean.mvAdd_eq_mvSup {e : A} (he : IsBoolean e) (x : A) : mvAdd e x = mvSup e x :=
  mvAdd_eq_mvSup_of_mvInf_mvNeg he.mvInf_mvNeg x

/-- Negation preserves `MVAlgebra.IsBoolean`. -/
theorem IsBoolean.mvNeg {e : A} (he : IsBoolean e) : IsBoolean (MVAlgebra.mvNeg e) := by
  have h : mvInf (MVAlgebra.mvNeg e) (MVAlgebra.mvNeg (MVAlgebra.mvNeg e)) = mvZero := by
    rw [mvNeg_neg, mvInf_comm]; exact he.mvInf_mvNeg
  rw [isBoolean_iff, mvAdd_eq_mvSup_of_mvInf_mvNeg h, mvSup_self]

theorem IsBoolean.mvMul_eq_mvInf {e : A} (he : IsBoolean e) (x : A) : mvMul e x = mvInf e x := by
  simpa only [mvNeg_mvAdd, mvNeg_mvSup, mvNeg_neg] using
    congrArg MVAlgebra.mvNeg (he.mvNeg.mvAdd_eq_mvSup (MVAlgebra.mvNeg x))

theorem IsBoolean.mvMul_self {e : A} (he : IsBoolean e) : mvMul e e = e := by
  rw [he.mvMul_eq_mvInf, mvInf_self]

/-- Addition `mvAdd` preserves `MVAlgebra.IsBoolean`. -/
theorem IsBoolean.mvAdd {e₁ e₂ : A} (h₁ : IsBoolean e₁) (h₂ : IsBoolean e₂) :
    IsBoolean (MVAlgebra.mvAdd e₁ e₂) := by
  rw [isBoolean_iff, mvAdd_assoc, ← mvAdd_assoc e₂ e₁ e₂, mvAdd_comm e₂ e₁,
    mvAdd_assoc, h₂, ← mvAdd_assoc, h₁]

/-- Join `mvSup` preserves `MVAlgebra.IsBoolean`. -/
theorem IsBoolean.mvSup {e₁ e₂ : A} (h₁ : IsBoolean e₁) (h₂ : IsBoolean e₂) :
    IsBoolean (MVAlgebra.mvSup e₁ e₂) := by rw [← h₁.mvAdd_eq_mvSup]; exact h₁.mvAdd h₂

/-- Meet `mvInf` preserves `MVAlgebra.IsBoolean`. -/
theorem IsBoolean.mvInf {e₁ e₂ : A} (h₁ : IsBoolean e₁) (h₂ : IsBoolean e₂) :
    IsBoolean (MVAlgebra.mvInf e₁ e₂) := by rw [mvInf_def]; exact (h₁.mvNeg.mvSup h₂.mvNeg).mvNeg

/-- Every `MVHom` preserves `MVAlgebra.IsBoolean`. -/
theorem IsBoolean.map {B : Type*} [MVAlgebra B] {e : A} (he : IsBoolean e) (f : MVHom A B) :
    IsBoolean (f e) := by rw [isBoolean_iff, ← f.map_mvAdd, he]

/-- In any MV-chain, every Boolean element is either `mvZero` or `mvOne`. -/
theorem isBoolean_eq_zero_or_one_of_isMVChain (hchain : IsMVChain A) {e : A} (he : IsBoolean e) :
    e = mvZero ∨ e = mvOne := by
  rcases hchain.2 e (mvNeg e) with hle | hle
  · exact Or.inl ((mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl e) hle)).symm.trans
      he.mvInf_mvNeg)
  · right
    have hinf := mvLe_antisymm (mvInf_le_right e (mvNeg e)) (le_mvInf hle (mvLe_refl _))
    have hnn := congrArg mvNeg (hinf.symm.trans he.mvInf_mvNeg)
    rwa [mvNeg_neg, ← mvOne_def] at hnn

variable (A) in
/-- The Boolean skeleton `{e : A // mvAdd e e = e}` of an MV-algebra `A`. -/
abbrev BooleanSkeleton : Type _ := {e : A // mvAdd e e = e}

variable (A) in
/-- The Boolean skeleton of `A` as a bundled `MVSubalgebra A`. -/
def booleanSkeletonSubalgebra : MVSubalgebra A :=
  ⟨{e : A | IsBoolean e}, isBoolean_zero, fun hx ↦ hx.mvNeg, fun hx hy ↦ hx.mvAdd hy⟩

theorem booleanSkeletonSubalgebra_def :
    (booleanSkeletonSubalgebra A : Set A) = {e : A | IsBoolean e} := rfl

@[simp, grind =] theorem mem_booleanSkeletonSubalgebra {e : A} :
    e ∈ booleanSkeletonSubalgebra A ↔ IsBoolean e := Iff.rfl

namespace BooleanSkeleton
/-- The Boolean skeleton `MVAlgebra.BooleanSkeleton A` carries a canonical `BooleanAlgebra`
structure under the restricted MV-order, lattice operations, and negation. -/
instance instBooleanAlgebra : BooleanAlgebra (BooleanSkeleton A) where
  le x y := mvLe x.val y.val
  le_refl x := mvLe_refl x.val
  le_trans _ _ _ := mvLe_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (mvLe_antisymm h1 h2)
  sup x y := ⟨mvSup x.val y.val, IsBoolean.mvSup x.property y.property⟩
  le_sup_left x y := mvLe_mvSup_left x.val y.val
  le_sup_right x y := mvLe_mvSup_right x.val y.val
  sup_le _ _ _ := mvSup_le
  inf x y := ⟨mvInf x.val y.val, IsBoolean.mvInf x.property y.property⟩
  inf_le_left x y := mvInf_le_left x.val y.val
  inf_le_right x y := mvInf_le_right x.val y.val
  le_inf _ _ _ := le_mvInf
  le_sup_inf x y z := by
    change mvLe (mvInf (mvSup x.val y.val) (mvSup x.val z.val)) (mvSup x.val (mvInf y.val z.val))
    rw [← mvSup_mvInf_left]; exact mvLe_refl _
  top := ⟨mvOne, isBoolean_one⟩
  bot := ⟨mvZero, isBoolean_zero⟩
  le_top x := mvLe_one x.val
  bot_le x := zero_mvLe x.val
  compl x := ⟨mvNeg x.val, IsBoolean.mvNeg x.property⟩
  sdiff x y := ⟨mvInf x.val (mvNeg y.val), IsBoolean.mvInf x.property (IsBoolean.mvNeg y.property)⟩
  himp x y := ⟨mvSup (mvNeg x.val) y.val, IsBoolean.mvSup (IsBoolean.mvNeg x.property) y.property⟩
  inf_compl_le_bot x := by
    change mvLe (mvInf x.val
        (mvNeg x.val)) mvZero; rw [IsBoolean.mvInf_mvNeg x.property]; exact mvLe_refl _
  top_le_sup_compl x := by
    change mvLe mvOne (mvSup x.val
        (mvNeg x.val)); rw [IsBoolean.mvSup_mvNeg x.property]; exact mvLe_refl _
  sdiff_eq _ _ := rfl
  himp_eq _ _ := Subtype.ext (mvSup_comm _ _)

@[simp, grind =] theorem le_iff {x y : BooleanSkeleton A} : x ≤ y ↔ mvLe x.val y.val := Iff.rfl

@[simp, grind =] theorem coe_bot : ((⊥ : BooleanSkeleton A) : A) = mvZero := rfl

@[simp, grind =] theorem coe_top : ((⊤ : BooleanSkeleton A) : A) = mvOne := rfl

@[simp, grind =] theorem coe_sup (x y : BooleanSkeleton A) :
    ((x ⊔ y : BooleanSkeleton A) : A) = mvSup x.val y.val := rfl

@[simp, grind =] theorem coe_inf (x y : BooleanSkeleton A) :
    ((x ⊓ y : BooleanSkeleton A) : A) = mvInf x.val y.val := rfl

@[simp, grind =] theorem coe_compl (x : BooleanSkeleton A) :
    ((xᶜ : BooleanSkeleton A) : A) = mvNeg x.val := rfl
end BooleanSkeleton
end BooleanSkeleton

section FromBooleanAlgebra
/-- Every `BooleanAlgebra B` induces an `MVAlgebra B` with `mvAdd := (· ⊔ ·)`,
`mvNeg := compl`, and `mvZero := ⊥`. -/
@[instance_reducible]
def ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] : MVAlgebra B := BooleanAlgebra.toMVAlgebra B

theorem ofBooleanAlgebra_mvAdd {B : Type*} [BooleanAlgebra B] (x y : B) :
    @mvAdd B (ofBooleanAlgebra B) x y = x ⊔ y := rfl

theorem ofBooleanAlgebra_mvNeg {B : Type*} [BooleanAlgebra B] (x : B) :
    @mvNeg B (ofBooleanAlgebra B) x = xᶜ := rfl

theorem ofBooleanAlgebra_mvZero {B : Type*} [BooleanAlgebra B] :
    @mvZero B (ofBooleanAlgebra B) = ⊥ := rfl

/-- Every element of `MVAlgebra.ofBooleanAlgebra B` is Boolean (`x ⊕ x = x`). -/
theorem isBoolean_ofBooleanAlgebra {B : Type*} [BooleanAlgebra B] (x : B) :
    @IsBoolean B (ofBooleanAlgebra B) x := sup_idem x
end FromBooleanAlgebra
end MVAlgebra

namespace MVHom
variable {A B C : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]
/-- Functorial action of `f : MVHom A B` on Boolean skeletons as a `BoundedLatticeHom`. -/
def mapBooleanSkeleton (f : MVHom A B) :
    BoundedLatticeHom (MVAlgebra.BooleanSkeleton A) (MVAlgebra.BooleanSkeleton B) :=
  ⟨⟨⟨fun x ↦ ⟨f x.val, MVAlgebra.IsBoolean.map x.property f⟩, fun x y ↦ Subtype.ext
      (f.map_mvSup x.val y.val)⟩,
      fun x y ↦ Subtype.ext (f.map_mvInf x.val y.val)⟩,
    Subtype.ext f.map_mvOne, Subtype.ext f.map_mvZero⟩

theorem mapBooleanSkeleton_def (f : MVHom A B) (x : MVAlgebra.BooleanSkeleton A) :
    f.mapBooleanSkeleton x = ⟨f x.val, MVAlgebra.IsBoolean.map x.property f⟩ := rfl

@[simp, grind =] theorem coe_mapBooleanSkeleton (f : MVHom A B)
    (x : MVAlgebra.BooleanSkeleton A) : (f.mapBooleanSkeleton x : B) = f x.val := rfl

@[simp] theorem mapBooleanSkeleton_id :
    (MVHom.id A).mapBooleanSkeleton = BoundedLatticeHom.id (MVAlgebra.BooleanSkeleton A) :=
  BoundedLatticeHom.ext fun _ ↦ Subtype.ext rfl

theorem mapBooleanSkeleton_comp (g : MVHom B C) (f : MVHom A B) :
    (g.comp f).mapBooleanSkeleton = g.mapBooleanSkeleton.comp f.mapBooleanSkeleton :=
  BoundedLatticeHom.ext fun _ ↦ Subtype.ext rfl
end MVHom

/-! ### Section 6: Principal Lower Interval `MVAlgebra.Interval` and Boolean Decomposition -/

namespace MVAlgebra
section Interval
variable {A : Type*} [MVAlgebra A]
variable (A) in
/-- Principal lower interval `[0, a] = {x : A // mvLe x a}` of an MV-algebra `A`. -/
abbrev Interval (a : A) : Type _ := {x : A // mvLe x a}

namespace Interval
variable {a : A}
/-- Double interval negation recovers `x` for `x ≤ a`: `a ⊖ (a ⊖ x) = x`. -/
theorem mvSub_mvSub_of_mvLe {x : A} (hx : mvLe x a) : mvSub a (mvSub a x) = x := by
  rw [mvSub_def, mvSub_def, mvNeg_mvMul, mvNeg_neg, ← mvImp_def, ← mvInf_eq_mvMul_mvImp, mvInf_comm]
  exact mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl x) hx)

private lemma mvSub_inf_mvAdd_mvSub {x y : A} (hx : mvLe x a) :
    mvSub a (mvInf (mvAdd (mvSub a x) y) a) = mvSub x y := by
  rw [mvSub_def, mvNeg_mvInf, mvMul_mvSup, mvMul_mvNeg_self, mvSup_comm,
    mvSup_eq_right_of_mvLe (zero_mvLe _), mvNeg_mvAdd, ← mvMul_assoc,
    ← mvSub_def a (mvSub a x), mvSub_mvSub_of_mvLe hx, mvSub_def]

private lemma mvSup_interval_aux {x y : A} (hx : mvLe x a) (hy : mvLe y a) :
    mvInf (mvAdd (mvSub a (mvInf (mvAdd (mvSub a x) y) a)) y) a = mvSup x y := by
  rw [mvSub_inf_mvAdd_mvSub hx, ← mvSup_eq_mvSub_mvAdd]
  exact mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl _) (mvSup_le hx hy))

private lemma mvInf_mvAdd_absorb_left (u v : A) :
    mvInf (mvAdd (mvInf u a) v) a = mvInf (mvAdd u v) a := by
  rw [mvInf_mvAdd]
  exact mvLe_antisymm
    (le_mvInf (mvLe_trans (mvInf_le_left _ _) (mvInf_le_left _ _)) (mvInf_le_right _ _))
    (le_mvInf (le_mvInf (mvInf_le_left _ _)
      (mvLe_trans (mvInf_le_right _ _) (mvLe_mvAdd_left a v))) (mvInf_le_right _ _))

/-- Induced `MVAlgebra` structure `(0, a ⊖ x, (x ⊕ y) ∧ a)` on the principal lower interval
`MVAlgebra.Interval A a`. -/
instance instMVAlgebra : MVAlgebra (Interval A a) where
  mvAdd x y := ⟨mvInf (mvAdd x.val y.val) a, mvInf_le_right _ _⟩
  mvNeg x := ⟨mvSub a x.val, mvSub_le_self a x.val⟩
  mvZero := ⟨mvZero, zero_mvLe a⟩
  mvAdd_assoc x y z := Subtype.ext <| by
    change mvInf (mvAdd (mvInf (mvAdd x.val y.val) a) z.val) a =
      mvInf (mvAdd x.val (mvInf (mvAdd y.val z.val) a)) a
    rw [mvInf_mvAdd_absorb_left, mvAdd_comm x.val (mvInf _ a), mvInf_mvAdd_absorb_left,
      mvAdd_comm _ x.val, mvAdd_assoc]
  mvAdd_comm x y := Subtype.ext <| by
    change mvInf (mvAdd x.val y.val) a = mvInf (mvAdd y.val x.val) a; rw [mvAdd_comm]
  mvAdd_zero x := Subtype.ext <| by
    change mvInf (mvAdd x.val mvZero) a = x.val; rw [mvAdd_zero]
    exact mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl _) x.property)
  mvNeg_neg x := Subtype.ext (mvSub_mvSub_of_mvLe x.property)
  mvAdd_neg_zero x := Subtype.ext <| by
    change mvInf (mvAdd x.val (mvSub a mvZero)) a = mvSub a mvZero; rw [mvSub_zero]
    exact mvLe_antisymm (mvInf_le_right _ _) (le_mvInf (mvLe_mvAdd_right x.val a) (mvLe_refl a))
  lukasiewicz x y := Subtype.ext <| by
    change mvInf (mvAdd (mvSub a (mvInf (mvAdd (mvSub a x.val) y.val) a)) y.val) a =
      mvInf (mvAdd (mvSub a (mvInf (mvAdd (mvSub a y.val) x.val) a)) x.val) a
    rw [mvSup_interval_aux x.property y.property, mvSup_interval_aux y.property x.property,
        mvSup_comm]

@[simp] theorem coe_mvZero : ((mvZero : Interval A a) : A) = mvZero := rfl

@[simp] theorem coe_mvOne : ((mvOne : Interval A a) : A) = a := mvSub_zero a

@[simp, grind =] theorem coe_mvNeg (x : Interval A a) :
    ((mvNeg x : Interval A a) : A) = mvSub a x.val := rfl

@[simp, grind =] theorem coe_mvAdd (x y : Interval A a) :
    ((mvAdd x y : Interval A a) : A) = mvInf (mvAdd x.val y.val) a := rfl

@[simp, grind =] theorem coe_mvSup (x y : Interval A a) :
    ((mvSup x y : Interval A a) : A) = mvSup x.val y.val := mvSup_interval_aux x.property y.property

@[simp, grind =] theorem coe_mvInf (x y : Interval A a) :
    ((mvInf x y : Interval A a) : A) = mvInf x.val y.val := by
  rw [mvInf_def, coe_mvNeg, coe_mvSup, coe_mvNeg, coe_mvNeg, mvSub_def, mvNeg_mvSup,
    mvMul_mvInf_left, ← mvSub_def, ← mvSub_def, mvSub_mvSub_of_mvLe x.property,
        mvSub_mvSub_of_mvLe y.property]

@[simp, grind =] theorem mvLe_iff {x y : Interval A a} : mvLe x y ↔ mvLe x.val y.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs := congrArg Subtype.val (mvSup_eq_right_of_mvLe h)
    rw [coe_mvSup] at hs; rw [← hs]; exact mvLe_mvSup_left x.val y.val
  · rw [mvLe_def, Subtype.ext_iff, coe_mvAdd, coe_mvNeg, coe_mvOne]
    refine mvLe_antisymm (mvInf_le_right _ _) (le_mvInf ?_ (mvLe_refl a))
    have hinf := mvLe_antisymm (mvInf_le_right a y.val) (le_mvInf y.property (mvLe_refl _))
    have hdecomp : mvAdd (mvSub a y.val) y.val = a := by
      have hd := mvSub_mvAdd_mvInf a y.val; rwa [hinf] at hd
    have hmono := mvAdd_mono (mvSub_mono (mvLe_refl a) h) (mvLe_refl y.val)
    rwa [hdecomp] at hmono

/-- On `[0, a]`, strong conjunction satisfies `x ⊙_a y = x ⊙ (¬a ⊕ y)`. -/
theorem coe_mvMul (x y : Interval A a) :
    ((mvMul x y : Interval A a) : A) = mvMul x.val (mvAdd (mvNeg a) y.val) := by
  rw [mvMul_def, coe_mvNeg, coe_mvAdd, coe_mvNeg, coe_mvNeg, mvSub_inf_mvAdd_mvSub x.property,
    mvSub_def, mvSub_def, mvNeg_mvMul, mvNeg_neg]

/-- When `e` is Boolean, `mvAdd` on `Interval A e` agrees with ambient `mvAdd`. -/
theorem coe_mvAdd_of_isBoolean {e : A} (he : IsBoolean e) (x y : Interval A e) :
    ((mvAdd x y : Interval A e) : A) = mvAdd x.val y.val := by
  rw [coe_mvAdd]
  have hle : mvLe (mvAdd x.val y.val) e := by
      have h := mvAdd_mono x.property y.property; rwa [he] at h
  exact mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl _) hle)

/-- When `e` is Boolean, `mvMul` on `Interval A e` agrees with ambient `mvMul`. -/
theorem coe_mvMul_of_isBoolean {e : A} (he : IsBoolean e) (x y : Interval A e) :
    ((mvMul x y : Interval A e) : A) = mvMul x.val y.val := by
  rw [coe_mvMul, he.mvNeg.mvAdd_eq_mvSup, mvMul_mvSup]
  have hzero : mvMul x.val (mvNeg e) = mvZero :=
    mvLe_zero_iff.mp (by rw [← mvMul_mvNeg_self e]; exact mvMul_mono x.property (mvLe_refl _))
  rw [hzero, mvSup_eq_right_of_mvLe (zero_mvLe _)]
end Interval
end Interval
end MVAlgebra

section BooleanProjectionAndDecomposition
variable {A : Type*} [MVAlgebra A]

private lemma mvInf_eq_zero_of_mvLe_boolean {e u v : A} (he : MVAlgebra.IsBoolean e)
    (hu : MVAlgebra.mvLe u e) (hv : MVAlgebra.mvLe v (MVAlgebra.mvNeg e)) :
    MVAlgebra.mvInf u v = MVAlgebra.mvZero :=
  MVAlgebra.mvLe_zero_iff.mp <| by
    rw [← he.mvInf_mvNeg]
    exact MVAlgebra.le_mvInf (MVAlgebra.mvLe_trans (MVAlgebra.mvInf_le_left _ _) hu)
      (MVAlgebra.mvLe_trans (MVAlgebra.mvInf_le_right _ _) hv)

/-- Boolean orthogonal splitting `(x ∧ e) ⊕ (x ∧ ¬e) = x` for any Boolean element `e : A`. -/
theorem MVAlgebra.IsBoolean.mvAdd_mvInf_self {e : A} (he : MVAlgebra.IsBoolean e) (x : A) :
    MVAlgebra.mvAdd (MVAlgebra.mvInf x e) (MVAlgebra.mvInf x (MVAlgebra.mvNeg e)) = x := by
  have hdisj := mvInf_eq_zero_of_mvLe_boolean he (MVAlgebra.mvInf_le_right x e)
    (MVAlgebra.mvInf_le_right x (MVAlgebra.mvNeg e))
  rw [MVAlgebra.mvAdd_eq_mvSup_of_mvInf_eq_zero hdisj, ← MVAlgebra.mvInf_mvSup_left,
    he.mvSup_mvNeg]
  exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvInf_le_left _ _)
    (MVAlgebra.le_mvInf (MVAlgebra.mvLe_refl x) (MVAlgebra.mvLe_one x))

/-- Recovering `u ≤ e` from `u ⊕ v` when `e` is Boolean and `v ≤ ¬e`: `(u ⊕ v) ∧ e = u`. -/
theorem MVAlgebra.IsBoolean.mvInf_mvAdd_eq_left {e u v : A} (he : MVAlgebra.IsBoolean e)
    (hu : MVAlgebra.mvLe u e) (hv : MVAlgebra.mvLe v (MVAlgebra.mvNeg e)) :
    MVAlgebra.mvInf (MVAlgebra.mvAdd u v) e = u := by
  have hve : MVAlgebra.mvInf v e = MVAlgebra.mvZero := by
    rw [MVAlgebra.mvInf_comm]; exact mvInf_eq_zero_of_mvLe_boolean he (MVAlgebra.mvLe_refl e) hv
  rw [MVAlgebra.mvAdd_eq_mvSup_of_mvInf_eq_zero (mvInf_eq_zero_of_mvLe_boolean he hu hv),
    MVAlgebra.mvInf_comm, MVAlgebra.mvInf_mvSup_left, MVAlgebra.mvInf_comm e u,
    MVAlgebra.mvInf_comm e v, hve, MVAlgebra.mvSup_comm,
    MVAlgebra.mvSup_eq_right_of_mvLe (MVAlgebra.zero_mvLe _)]
  exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvInf_le_left _ _)
    (MVAlgebra.le_mvInf (MVAlgebra.mvLe_refl u) hu)

private lemma mvInf_mvAdd_of_isBoolean {e : A} (he : MVAlgebra.IsBoolean e) (x y : A) :
    MVAlgebra.mvInf (MVAlgebra.mvAdd x y) e =
      MVAlgebra.mvAdd (MVAlgebra.mvInf x e) (MVAlgebra.mvInf y e) := by
  let ne := MVAlgebra.mvNeg e
  let u := MVAlgebra.mvAdd (MVAlgebra.mvInf x e) (MVAlgebra.mvInf y e)
  let v := MVAlgebra.mvAdd (MVAlgebra.mvInf x ne) (MVAlgebra.mvInf y ne)
  have hu : MVAlgebra.mvLe u e := by
    have h := MVAlgebra.mvAdd_mono (MVAlgebra.mvInf_le_right x e) (MVAlgebra.mvInf_le_right y e)
    rwa [he] at h
  have hv : MVAlgebra.mvLe v ne := by
    have h := MVAlgebra.mvAdd_mono (MVAlgebra.mvInf_le_right x ne) (MVAlgebra.mvInf_le_right y ne)
    rwa [he.mvNeg] at h
  have hxy : MVAlgebra.mvAdd x y = MVAlgebra.mvAdd u v := by
    calc MVAlgebra.mvAdd x y
        = MVAlgebra.mvAdd (MVAlgebra.mvAdd (MVAlgebra.mvInf x e) (MVAlgebra.mvInf x ne))
            (MVAlgebra.mvAdd (MVAlgebra.mvInf y e) (MVAlgebra.mvInf y ne)) := by
          rw [he.mvAdd_mvInf_self x, he.mvAdd_mvInf_self y]
      _ = MVAlgebra.mvAdd u v := by
          dsimp only [u, v]
          rw [MVAlgebra.mvAdd_assoc, ← MVAlgebra.mvAdd_assoc (MVAlgebra.mvInf x ne),
            MVAlgebra.mvAdd_comm (MVAlgebra.mvInf x ne), MVAlgebra.mvAdd_assoc,
            ← MVAlgebra.mvAdd_assoc]
  rw [hxy, he.mvInf_mvAdd_eq_left hu hv]

namespace MVHom
/-- For any Boolean element `e : A`, the projection `x ↦ x ∧ e` is a bundled `MVHom` from `A` onto
the principal lower interval `MVAlgebra.Interval A e`. -/
def intervalProj {e : A} (he : MVAlgebra.IsBoolean e) : MVHom A (MVAlgebra.Interval A e) where
  toFun x := ⟨MVAlgebra.mvInf x e, MVAlgebra.mvInf_le_right x e⟩
  map_mvZero' := Subtype.ext (MVAlgebra.mvLe_zero_iff.mp (MVAlgebra.mvInf_le_left _ _))
  map_mvNeg' x := Subtype.ext <| by
    change MVAlgebra.mvInf (MVAlgebra.mvNeg x) e = MVAlgebra.mvSub e (MVAlgebra.mvInf x e)
    rw [MVAlgebra.mvSub_def, MVAlgebra.mvNeg_mvInf, MVAlgebra.mvMul_mvSup,
      MVAlgebra.mvMul_mvNeg_self, MVAlgebra.mvSup_comm,
      MVAlgebra.mvSup_eq_right_of_mvLe (MVAlgebra.zero_mvLe _), he.mvMul_eq_mvInf,
      MVAlgebra.mvInf_comm]
  map_mvAdd' x y := Subtype.ext <| by
    rw [MVAlgebra.Interval.coe_mvAdd_of_isBoolean he]; exact mvInf_mvAdd_of_isBoolean he x y

theorem intervalProj_def {e : A} (he : MVAlgebra.IsBoolean e) (x : A) :
    intervalProj he x = ⟨MVAlgebra.mvInf x e, MVAlgebra.mvInf_le_right x e⟩ := rfl

@[simp, grind =] theorem coe_intervalProj {e : A} (he : MVAlgebra.IsBoolean e) (x : A) :
    (intervalProj he x : A) = MVAlgebra.mvInf x e := rfl

/-- The Boolean interval projection `MVHom.intervalProj he` is surjective. -/
theorem intervalProj_surjective {e : A} (he : MVAlgebra.IsBoolean e) :
    Function.Surjective (intervalProj he) := fun y ↦
  ⟨y.val, Subtype.ext (MVAlgebra.mvLe_antisymm (MVAlgebra.mvInf_le_left _ _)
    (MVAlgebra.le_mvInf (MVAlgebra.mvLe_refl _) y.property))⟩
end MVHom

namespace MVEquiv
/-- Direct product decomposition `A ≃_MV [0, e] × [0, ¬e]` along any Boolean element `e : A`,
with forward map `x ↦ (x ∧ e, x ∧ ¬e)` and explicit inverse `(u, v) ↦ u ⊕ v`. -/
def booleanDecomp {e : A} (he : MVAlgebra.IsBoolean e) :
    MVEquiv A (MVAlgebra.Interval A e × MVAlgebra.Interval A (MVAlgebra.mvNeg e)) where
  toFun x := (MVHom.intervalProj he x, MVHom.intervalProj he.mvNeg x)
  invFun p := MVAlgebra.mvAdd p.1.val p.2.val
  left_inv x := he.mvAdd_mvInf_self x
  right_inv p := Prod.ext
    (Subtype.ext (he.mvInf_mvAdd_eq_left p.1.property p.2.property))
    (Subtype.ext <| by
      change MVAlgebra.mvInf (MVAlgebra.mvAdd p.1.val p.2.val) (MVAlgebra.mvNeg e) = p.2.val
      rw [MVAlgebra.mvAdd_comm]
      exact he.mvNeg.mvInf_mvAdd_eq_left p.2.property ((MVAlgebra.mvNeg_neg e).symm ▸ p.1.property))
  map_mvZero' :=
    Prod.ext (MVHom.intervalProj he).map_mvZero (MVHom.intervalProj he.mvNeg).map_mvZero
  map_mvNeg' x :=
    Prod.ext ((MVHom.intervalProj he).map_mvNeg x) ((MVHom.intervalProj he.mvNeg).map_mvNeg x)
  map_mvAdd' x y :=
    Prod.ext ((MVHom.intervalProj he).map_mvAdd x y) ((MVHom.intervalProj he.mvNeg).map_mvAdd x y)

theorem booleanDecomp_def {e : A} (he : MVAlgebra.IsBoolean e) (x : A) :
    booleanDecomp he x = (MVHom.intervalProj he x, MVHom.intervalProj he.mvNeg x) := rfl

@[simp, grind =] theorem booleanDecomp_apply {e : A} (he : MVAlgebra.IsBoolean e) (x : A) :
    booleanDecomp he x = (MVHom.intervalProj he x, MVHom.intervalProj he.mvNeg x) := rfl

@[simp, grind =] theorem booleanDecomp_symm_apply {e : A} (he : MVAlgebra.IsBoolean e)
    (p : MVAlgebra.Interval A e × MVAlgebra.Interval A (MVAlgebra.mvNeg e)) :
    (booleanDecomp he).symm p = MVAlgebra.mvAdd p.1.val p.2.val := rfl
end MVEquiv
end BooleanProjectionAndDecomposition

/-! ### Section 7: Nontrivial Witnesses -/

section Witnesses
/-- Positive witness: `mvOne` is Boolean in the nontrivial 3-element Łukasiewicz chain
`Set.Icc (0 : ℤ) 2`. -/
theorem MVAlgebra.isBoolean_one_icc_two_int :
    MVAlgebra.IsBoolean
      (MVAlgebra.mvOne : Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val) :=
  MVAlgebra.isBoolean_one

/-- Negative witness: the middle element `1` in `Set.Icc (0 : ℤ) 2` (`Ł₃`) is NOT Boolean. -/
theorem MVAlgebra.not_isBoolean_mid_icc_two_int :
    ¬ MVAlgebra.IsBoolean
        (⟨1, by decide, by decide⟩ : Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val) := by
  rw [MVAlgebra.isBoolean_iff, Subtype.ext_iff, coe_mvAdd_icc]; decide

/-- Positive witness: every element of `Bool` (equipped with `MVAlgebra.ofBooleanAlgebra Bool`)
is Boolean. -/
theorem MVAlgebra.isBoolean_bool (b : Bool) :
    @MVAlgebra.IsBoolean Bool (MVAlgebra.ofBooleanAlgebra Bool) b :=
  MVAlgebra.isBoolean_ofBooleanAlgebra b
end Witnesses
