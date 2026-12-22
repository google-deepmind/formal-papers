module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import PaperLib.Order.MobiusInversion.Radical

import Mathlib.RingTheory.TwoSidedIdeal.Instances

/-!
# Splitting Decomposition and Units of Incidence Algebras

This module develops the canonical Peirce/splitting decomposition $I(X, R) = L_1 \oplus M_1$ of
the incidence algebra of a locally finite partially ordered set $X$ over a commutative ring $R$,
the block decomposition of $L_1$ and $M_1$ into diagonal blocks $R_x = e_x I(X, R) e_x \cong R$
and off-diagonal bimodules $M_{x, y} = e_x I(X, R) e_y \cong R$ ($x < y$), the invertibility
criterion $f \in I(X, R)^\times \iff \forall x,\, \mathrm{IsUnit}(f(x, x))$, and invariance of
$M_1$ under $F$-algebra automorphisms over a field $F$.

## Main declarations

- `IncidenceAlgebra.diagUnit`, `IncidenceAlgebra.matrixUnit`: diagonal idempotents $e_x$ and
  matrix units $e_{x, y}$.
- `IncidenceAlgebra.strictNonUnitalSubalgebra`, `IncidenceAlgebra.strictTwoSidedIdeal`,
  `IncidenceAlgebra.isCompl_diagSubalgebra_strictNonUnitalSubalgebra`:
  the strict upper ideal $M_1$ and the direct-sum splitting $I(X, R) = L_1 \oplus M_1$
  (reusing `IncidenceAlgebra.diagSubalgebra` and `IncidenceAlgebra.diagPart`).
- `IncidenceAlgebra.diagBlock`, `IncidenceAlgebra.offDiagSubmodule`,
  `IncidenceAlgebra.diagSubalgebraEquivPiBlock`, `IncidenceAlgebra.strictSubmoduleEquivPi`:
  block components $R_x$ and $M_{x, y}$ and canonical product/bimodule decompositions.
- `IncidenceAlgebra.isUnit_iff_forall_diag_isUnit`,
  `IncidenceAlgebra.isUnit_iff_forall_diag_ne_zero`,
  `IncidenceAlgebra.map_mem_strictNonUnitalSubalgebra_iff`: invertibility criterion and
  automorphism-invariance of $M_1$ over a field.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace IncidenceAlgebra

/-! ### 1. Diagonal Idempotents, Matrix Units, and Splitting `A = L₁ ⊕ M₁` -/

section MatrixUnits

variable (R : Type*) {X : Type*}

/-- The diagonal idempotent `e_x ∈ I(X, R)` taking value `1` at `(x, x)` and `0` elsewhere. -/
def diagUnit [Zero R] [One R] [Preorder X] [DecidableEq X] (x : X) : IncidenceAlgebra R X where
  toFun a b := if a = x ∧ b = x then 1 else 0
  eq_zero_of_not_le' a b h := by
    split_ifs with hax
    · exfalso
      exact h (hax.1.trans_le hax.2.ge)
    · rfl

@[simp, grind =]
theorem diagUnit_apply [Zero R] [One R] [Preorder X] [DecidableEq X] (x a b : X) :
    diagUnit R x a b = if a = x ∧ b = x then 1 else 0 := rfl

/-- The matrix unit `e_{xy} ∈ I(X, R)` taking value `1` at `(x, y)` (when `x ≤ y`) and `0`
elsewhere. -/
def matrixUnit [Zero R] [One R] [Preorder X] [DecidableEq X] [DecidableLE X] (x y : X) :
    IncidenceAlgebra R X where
  toFun a b := if a = x ∧ b = y ∧ x ≤ y then 1 else 0
  eq_zero_of_not_le' a b h := by
    split_ifs with hxy
    · exfalso
      exact h (hxy.1 ▸ hxy.2.1 ▸ hxy.2.2)
    · rfl

@[simp, grind =]
theorem matrixUnit_apply [Zero R] [One R] [Preorder X] [DecidableEq X] [DecidableLE X]
    (x y a b : X) :
    matrixUnit R x y a b = if a = x ∧ b = y ∧ x ≤ y then 1 else 0 := rfl

@[simp]
theorem matrixUnit_self [Zero R] [One R] [Preorder X] [DecidableEq X] [DecidableLE X] (x : X) :
    matrixUnit R x x = diagUnit R x := by
  ext a b _
  simp

theorem matrixUnit_eq_zero_of_not_le [Zero R] [One R] [Preorder X] [DecidableEq X] [DecidableLE X]
    {x y : X} (h : ¬ x ≤ y) : matrixUnit R x y = 0 := by
  ext a b _
  simp [h]

variable {R}

theorem diagUnit_mul_apply [Semiring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    (x : X) (f : IncidenceAlgebra R X) (a b : X) :
    (diagUnit R x * f) a b = if a = x then f x b else 0 := by
  rw [mul_apply]
  rcases eq_or_ne a x with rfl | ha
  · by_cases hxb : a ≤ b
    · rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hzx
        simp [hzx]
      · intro hnot
        exact (hnot (mem_Icc.mpr ⟨le_rfl, hxb⟩)).elim
    · simp [apply_eq_zero_of_not_le hxb, Finset.Icc_eq_empty hxb]
  · simp only [ha, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by simp [ha]

theorem mul_diagUnit_apply [Semiring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    (f : IncidenceAlgebra R X) (y a b : X) :
    (f * diagUnit R y) a b = if b = y then f a y else 0 := by
  rw [mul_apply]
  rcases eq_or_ne b y with rfl | hb
  · by_cases hay : a ≤ b
    · rw [Finset.sum_eq_single b]
      · simp
      · intro z _ hzy
        simp [hzy]
      · intro hnot
        exact (hnot (mem_Icc.mpr ⟨hay, le_rfl⟩)).elim
    · simp [apply_eq_zero_of_not_le hay, Finset.Icc_eq_empty hay]
  · simp only [hb, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by simp [hb]

theorem diagUnit_mul_apply_mul_diagUnit [Semiring R] [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] (x y : X) (f : IncidenceAlgebra R X) (a b : X) :
    (diagUnit R x * f * diagUnit R y) a b = if a = x ∧ b = y then f x y else 0 := by
  rw [mul_diagUnit_apply, diagUnit_mul_apply]
  by_cases h1 : a = x <;> by_cases h2 : b = y <;> simp [h1, h2]

theorem diagUnit_mul_eq_smul_matrixUnit [CommSemiring R] [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] [DecidableLE X] (x y : X) (f : IncidenceAlgebra R X) :
    diagUnit R x * f * diagUnit R y = f x y • matrixUnit R x y := by
  ext a b hab
  rw [diagUnit_mul_apply_mul_diagUnit, constSMul_apply, matrixUnit_apply, smul_eq_mul]
  by_cases h1 : a = x <;> by_cases h2 : b = y
  · subst h1 h2
    simp [hab]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[simp]
theorem diagUnit_mul_diagUnit [Semiring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    (x y : X) :
    diagUnit R x * diagUnit R y = if x = y then diagUnit R x else 0 := by
  ext a b _
  rw [diagUnit_mul_apply, diagUnit_apply]
  split_ifs <;> simp_all

theorem matrixUnit_mul_matrixUnit_of_le [Semiring R] [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] [DecidableLE X] {x z y : X} (hxz : x ≤ z) (hzy : z ≤ y) :
    matrixUnit R x z * matrixUnit R z y = matrixUnit R x y := by
  ext a b _
  rw [mul_apply, matrixUnit_apply]
  by_cases hax : a = x
  · by_cases hby : b = y
    · subst hax hby
      have hmem : z ∈ Icc a b := mem_Icc.mpr ⟨hxz, hzy⟩
      rw [Finset.sum_eq_single z]
      · simp [hxz, hzy, hxz.trans hzy]
      · intro w _ hwz
        simp [hwz]
      · intro hnot
        exact (hnot hmem).elim
    · simp only [hax, hby, and_false, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun w _ ↦ by simp [hby]
  · simp only [hax, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun w _ ↦ by simp [hax]

end MatrixUnits

section Splitting

variable (R X : Type*) [CommSemiring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

theorem mem_diagSubalgebra {f : IncidenceAlgebra R X} :
    f ∈ diagSubalgebra R X ↔ ∀ x y, x ≠ y → f x y = 0 := Iff.rfl

theorem diagUnit_mem_diagSubalgebra (x : X) : diagUnit R x ∈ diagSubalgebra R X := by
  intro a b hab
  simp only [diagUnit_apply]
  split_ifs with h
  · exact (hab (h.1.trans h.2.symm)).elim
  · rfl

/-- The diagonal subalgebra `L₁` is canonically isomorphic as an `R`-algebra to `X → R`. -/
def diagSubalgebraEquivPi : diagSubalgebra R X ≃ₐ[R] (X → R) where
  toFun f x := f.val x x
  invFun g := ⟨⟨fun a b ↦ if a = b then g a else 0, fun a b hab ↦ by
      simp [show a ≠ b from fun h ↦ hab (le_of_eq h)]⟩,
    fun a b hab ↦ by simp [hab]⟩
  left_inv f := by
    ext a b
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, f.property a b hab]
  right_inv g := by
    ext x
    simp
  map_mul' f g := by
    ext x
    simp [mul_apply]
  map_add' f g := by
    ext x
    simp
  map_smul' r f := by
    ext x
    simp [constSMul_apply]

@[simp, grind =]
theorem diagSubalgebraEquivPi_apply (f : diagSubalgebra R X) (x : X) :
    diagSubalgebraEquivPi R X f x = f.val x x := rfl

@[simp, grind =]
theorem diagSubalgebraEquivPi_symm_apply (g : X → R) (a b : X) :
    ((diagSubalgebraEquivPi R X).symm g : IncidenceAlgebra R X) a b =
      if a = b then g a else 0 := rfl

/-- The strict upper ideal `M₁ = {f ∈ I(X, R) | ∀ x, f x x = 0}` as a non-unital subalgebra. -/
def strictNonUnitalSubalgebra : NonUnitalSubalgebra R (IncidenceAlgebra R X) where
  carrier := {f | ∀ x, f x x = 0}
  mul_mem' {f g} hf hg x := by simp [mul_apply, hf x, hg x]
  add_mem' {f g} hf hg x := by simp [hf x, hg x]
  zero_mem' x := rfl
  smul_mem' r {f} hf x := by simp [constSMul_apply, hf x]

omit [DecidableEq X] in
@[simp, grind =]
theorem mem_strictNonUnitalSubalgebra {f : IncidenceAlgebra R X} :
    f ∈ strictNonUnitalSubalgebra R X ↔ ∀ x, f x x = 0 := Iff.rfl

omit [DecidableEq X] in
theorem mul_mem_strictNonUnitalSubalgebra_left (a : IncidenceAlgebra R X)
    {m : IncidenceAlgebra R X} (hm : m ∈ strictNonUnitalSubalgebra R X) :
    a * m ∈ strictNonUnitalSubalgebra R X := by
  intro x
  simp [mul_apply, hm x]

omit [DecidableEq X] in
theorem mul_mem_strictNonUnitalSubalgebra_right {m : IncidenceAlgebra R X}
    (hm : m ∈ strictNonUnitalSubalgebra R X) (a : IncidenceAlgebra R X) :
    m * a ∈ strictNonUnitalSubalgebra R X := by
  intro x
  simp [mul_apply, hm x]

theorem matrixUnit_mem_strictNonUnitalSubalgebra [DecidableLE X] {x y : X} (hxy : x < y) :
    matrixUnit R x y ∈ strictNonUnitalSubalgebra R X := by
  intro z
  simp only [matrixUnit_apply]
  split_ifs with h
  · exact (hxy.ne (h.1.symm.trans h.2.1)).elim
  · rfl

theorem diagPart_mem_diagSubalgebra (f : IncidenceAlgebra R X) :
    diagPart f ∈ diagSubalgebra R X := fun _ _ h ↦ by simp [h]

end Splitting

section SplittingRing

variable {R X : Type*} [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

omit [LocallyFiniteOrder X] in
/-- The strict upper part of an element `f ∈ I(X, R)`. -/
def strictPart (f : IncidenceAlgebra R X) : IncidenceAlgebra R X where
  toFun a b := if a = b then 0 else f a b
  eq_zero_of_not_le' a b h := by
    split_ifs
    · rfl
    · exact apply_eq_zero_of_not_le h f

omit [LocallyFiniteOrder X] in
@[simp, grind =]
theorem strictPart_apply (f : IncidenceAlgebra R X) (a b : X) :
    strictPart f a b = if a = b then 0 else f a b := rfl

theorem strictPart_mem_strictNonUnitalSubalgebra (f : IncidenceAlgebra R X) :
    strictPart f ∈ strictNonUnitalSubalgebra R X := fun _ ↦ by simp

omit [LocallyFiniteOrder X] in
@[simp]
theorem diagPart_add_strictPart (f : IncidenceAlgebra R X) :
    diagPart f + strictPart f = f := by
  ext a b _
  by_cases hab : a = b <;> simp [hab]

/-- Direct-sum splitting `I(X, R) = L₁ ⊕ M₁` over any commutative ring `R`. -/
theorem isCompl_diagSubalgebra_strictNonUnitalSubalgebra :
    IsCompl (diagSubalgebra R X).toSubmodule (strictNonUnitalSubalgebra R X).toSubmodule := by
  constructor
  · rw [disjoint_iff]
    ext f
    simp only [Submodule.mem_inf, Subalgebra.mem_toSubmodule, mem_diagSubalgebra,
      NonUnitalSubalgebra.mem_toSubmodule, mem_strictNonUnitalSubalgebra, Submodule.mem_bot]
    refine ⟨fun ⟨hd, hs⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    ext a b _
    by_cases hab : a = b
    · subst hab; exact hs a
    · exact hd a b hab
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    rw [Submodule.mem_sup]
    refine ⟨diagPart f, diagPart_mem_diagSubalgebra R X f, strictPart f,
      strictPart_mem_strictNonUnitalSubalgebra f, ?_⟩
    ext a b _
    by_cases hab : a = b <;> simp [hab]

/-- Over a commutative ring `R`, `M₁` as a `TwoSidedIdeal` of `I(X, R)`. -/
def strictTwoSidedIdeal : TwoSidedIdeal (IncidenceAlgebra R X) :=
  TwoSidedIdeal.ker (diagSubalgebraEquivPi R X |>.toAlgHom.comp
    { toFun := fun f ↦ ⟨diagPart f, diagPart_mem_diagSubalgebra R X f⟩
      map_one' := by ext a b _; simp [one_apply]
      map_mul' := fun f g ↦ by ext a b _; by_cases h : a = b <;> simp [h, mul_apply]
      map_zero' := by ext a b _; simp
      map_add' := fun f g ↦ by ext a b _; by_cases h : a = b <;> simp [h]
      commutes' := fun r ↦ by
        ext a b _
        by_cases h : a = b <;> simp [h, Algebra.algebraMap_eq_smul_one, constSMul_apply] })

@[simp, grind =]
theorem mem_strictTwoSidedIdeal {f : IncidenceAlgebra R X} :
    f ∈ strictTwoSidedIdeal (R := R) (X := X) ↔ ∀ x, f x x = 0 := by
  rw [strictTwoSidedIdeal, TwoSidedIdeal.mem_ker, funext_iff]
  simp

end SplittingRing

section Splitting

variable (R X : Type*) [CommSemiring R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The diagonal block `R_x = {f ∈ I(X, R) | ∀ z y, (z, y) ≠ (x, x) → f z y = 0}`. -/
def diagBlock (x : X) : NonUnitalSubalgebra R (IncidenceAlgebra R X) where
  carrier := {f | ∀ z y, (z, y) ≠ (x, x) → f z y = 0}
  mul_mem' {f g} hf hg z y hne := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hzw : (z, w) = (x, x)
    · have hzx : z = x := (Prod.mk.inj hzw).1
      have hwy : (w, y) ≠ (x, x) := fun h ↦ hne (Prod.ext hzx (Prod.mk.inj h).2)
      rw [hg w y hwy, mul_zero]
    · rw [hf z w hzw, zero_mul]
  add_mem' {f g} hf hg z y hne := by simp [hf z y hne, hg z y hne]
  zero_mem' z y _ := rfl
  smul_mem' r {f} hf z y hne := by simp [constSMul_apply, hf z y hne]

@[simp, grind =]
theorem mem_diagBlock {x : X} {f : IncidenceAlgebra R X} :
    f ∈ diagBlock R X x ↔ ∀ z y, (z, y) ≠ (x, x) → f z y = 0 := Iff.rfl

theorem diagBlock_eq_diagUnit_mul (x : X) (f : IncidenceAlgebra R X) :
    f ∈ diagBlock R X x ↔ diagUnit R x * f * diagUnit R x = f := by
  constructor
  · intro hf
    ext a b _
    rw [diagUnit_mul_apply_mul_diagUnit]
    by_cases h : a = x ∧ b = x
    · simp [h]
    · have hne : (a, b) ≠ (x, x) := fun heq ↦ h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp [h, hf a b hne]
  · intro hf a b hne
    rw [← hf, diagUnit_mul_apply_mul_diagUnit]
    simp [show ¬(a = x ∧ b = x) from fun h ↦ hne (Prod.ext h.1 h.2)]

/-- The diagonal block `R_x` is isomorphic to `R` as an `R`-module and ring (`e_x` as identity). -/
def diagBlockEquiv (x : X) : (diagBlock R X x).toSubmodule ≃ₗ[R] R where
  toFun f := f.val x x
  invFun r := ⟨r • diagUnit R x, fun z y hne ↦ by
    simp only [constSMul_apply, diagUnit_apply, smul_eq_mul]
    split_ifs with h
    · exact (hne (Prod.ext h.1 h.2)).elim
    · simp⟩
  left_inv f := by
    ext a b
    by_cases h : a = x ∧ b = x
    · simp [h, constSMul_apply]
    · have hne : (a, b) ≠ (x, x) := fun heq ↦ h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp only [constSMul_apply, diagUnit_apply, h, ↓reduceIte, smul_eq_mul, mul_zero]
      exact (f.property a b hne).symm
  right_inv r := by simp [constSMul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagBlockEquiv_mul (x : X) (f g : diagBlock R X x) :
    diagBlockEquiv R X x (f * g) = diagBlockEquiv R X x f * diagBlockEquiv R X x g := by
  change (f.val * g.val) x x = f.val x x * g.val x x
  simp [mul_apply]

/-- The off-diagonal submodule `M_{xy} = {f ∈ I(X, R) | ∀ s t, (s, t) ≠ (x, y) → f s t = 0}`. -/
def offDiagSubmodule (x y : X) : Submodule R (IncidenceAlgebra R X) where
  carrier := {f | ∀ s t, (s, t) ≠ (x, y) → f s t = 0}
  add_mem' {f g} hf hg s t hne := by simp [hf s t hne, hg s t hne]
  zero_mem' _ _ _ := rfl
  smul_mem' r {f} hf s t hne := by simp [constSMul_apply, hf s t hne]

omit [LocallyFiniteOrder X] [DecidableEq X] in
@[simp, grind =]
theorem mem_offDiagSubmodule {x y : X} {f : IncidenceAlgebra R X} :
    f ∈ offDiagSubmodule R X x y ↔ ∀ s t, (s, t) ≠ (x, y) → f s t = 0 := Iff.rfl

theorem offDiagSubmodule_eq_diagUnit_mul (x y : X) (f : IncidenceAlgebra R X) :
    f ∈ offDiagSubmodule R X x y ↔ diagUnit R x * f * diagUnit R y = f := by
  constructor
  · intro hf
    ext a b _
    rw [diagUnit_mul_apply_mul_diagUnit]
    by_cases h : a = x ∧ b = y
    · simp [h]
    · have hne : (a, b) ≠ (x, y) := fun heq ↦ h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp [h, hf a b hne]
  · intro hf a b hne
    rw [← hf, diagUnit_mul_apply_mul_diagUnit]
    simp [show ¬(a = x ∧ b = y) from fun h ↦ hne (Prod.ext h.1 h.2)]

/-- For `x < y`, `M_{x, y}` is canonically isomorphic as an `R`-module to `R`. -/
def offDiagSubmoduleEquiv [DecidableLE X] {x y : X} (hxy : x < y) :
    offDiagSubmodule R X x y ≃ₗ[R] R where
  toFun f := f.val x y
  invFun r := ⟨r • matrixUnit R x y, fun s t hne ↦ by
    simp only [constSMul_apply, matrixUnit_apply, smul_eq_mul]
    split_ifs with h
    · exact (hne (Prod.ext h.1 h.2.1)).elim
    · simp⟩
  left_inv f := by
    ext a b
    by_cases h : a = x ∧ b = y
    · simp [h, constSMul_apply, hxy.le]
    · have hne : (a, b) ≠ (x, y) := fun heq ↦ h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp only [constSMul_apply, matrixUnit_apply, smul_eq_mul]
      split_ifs with h'
      · exact (h ⟨h'.1, h'.2.1⟩).elim
      · simp [f.property a b hne]
  right_inv r := by simp [constSMul_apply, hxy.le]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear and multiplicative isomorphism `L₁ ≃ₗ[R] ∀ x : X, R_x`. -/
def diagSubalgebraEquivPiBlock :
    (diagSubalgebra R X).toSubmodule ≃ₗ[R] (∀ x : X, (diagBlock R X x).toSubmodule) where
  toFun f x :=
    ⟨diagUnit R x * f.val * diagUnit R x, fun s t hne ↦ by
      rw [diagUnit_mul_apply_mul_diagUnit]
      simp [show ¬(s = x ∧ t = x) from fun h ↦ hne (Prod.ext h.1 h.2)]⟩
  invFun h :=
    ⟨⟨fun a b ↦ if a = b then (h a).val a a else 0, fun a b hab ↦ by
        simp [show a ≠ b from fun heq ↦ hab (le_of_eq heq)]⟩,
      fun a b hab ↦ by simp [hab]⟩
  left_inv f := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, f.property a b hab]
  right_inv h := by
    ext x a b
    rw [diagUnit_mul_apply_mul_diagUnit]
    by_cases hax : a = x ∧ b = x
    · simp [hax]
    · have hne : (a, b) ≠ (x, x) := fun heq ↦ hax ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp [hax, (h x).property a b hne]
  map_add' f g := by
    ext x a b
    change (diagUnit R x * (f.val + g.val) * diagUnit R x) a b =
      (diagUnit R x * f.val * diagUnit R x) a b + (diagUnit R x * g.val * diagUnit R x) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit,
      diagUnit_mul_apply_mul_diagUnit]
    split_ifs <;> simp
  map_smul' r f := by
    ext x a b
    change (diagUnit R x * (r • f.val) * diagUnit R x) a b =
      r • (diagUnit R x * f.val * diagUnit R x) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    split_ifs <;> simp

theorem diagSubalgebraEquivPiBlock_mul (f g : diagSubalgebra R X) (x : X) :
    (diagSubalgebraEquivPiBlock R X (f * g) x).val =
      (diagSubalgebraEquivPiBlock R X f x).val * (diagSubalgebraEquivPiBlock R X g x).val := by
  ext a b
  change (diagUnit R x * (f.val * g.val) * diagUnit R x) a b =
    ((diagUnit R x * f.val * diagUnit R x) * (diagUnit R x * g.val * diagUnit R x)) a b
  rw [diagUnit_mul_apply_mul_diagUnit]
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    rw [ha, hb, mul_apply, mul_apply, Icc_self, sum_singleton, sum_singleton,
      diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    simp
  · rw [mul_apply]
    refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    by_cases hax : a = x ∧ z = x
    · obtain ⟨ha, hz⟩ := hax
      have hne : b ≠ x := fun hb ↦ h ⟨ha, hb⟩
      simp [ha, hz, hne]
    · simp [hax]

/-- Canonical `R`-linear isomorphism `M₁ ≃ₗ[R] ∀ p : {p : X × X // p.1 < p.2}, M_{p.1, p.2}`,
compatible with the `L₁`-`L₁`-bimodule and multiplication structures. -/
noncomputable def strictSubmoduleEquivPi :
    (strictNonUnitalSubalgebra R X).toSubmodule ≃ₗ[R]
      (∀ p : {p : X × X // p.1 < p.2}, offDiagSubmodule R X p.val.1 p.val.2) where
  toFun g p :=
    ⟨diagUnit R p.val.1 * g.val * diagUnit R p.val.2, fun s t hne ↦ by
      rw [diagUnit_mul_apply_mul_diagUnit]
      simp [show ¬(s = p.val.1 ∧ t = p.val.2) from fun h ↦ hne (Prod.ext h.1 h.2)]⟩
  invFun h :=
    ⟨⟨fun a b ↦ @dite _ (a < b) (Classical.decRel (· < ·) a b)
        (fun hab ↦ (h ⟨(a, b), hab⟩).val a b) (fun _ ↦ 0), fun a b hab ↦ by
        have hnot : ¬ a < b := fun hlt ↦ hab hlt.le
        exact dite_eq_right_of_eq_false (eq_false hnot)⟩,
      fun x ↦ dite_eq_right_of_eq_false (eq_false (lt_irrefl x))⟩
  left_inv g := by
    ext a b
    change @dite _ (a < b) (Classical.decRel (· < ·) a b)
        (fun _ ↦ (diagUnit R a * g.val * diagUnit R b) a b) (fun _ ↦ 0) = g.val a b
    by_cases hab : a < b
    · rw [dite_eq_left_of_eq_true (eq_true hab), diagUnit_mul_apply_mul_diagUnit]
      simp
    · rw [dite_eq_right_of_eq_false (eq_false hab)]
      by_cases hle : a ≤ b
      · have heq : a = b := hle.eq_of_not_lt hab
        subst heq
        exact (g.property a).symm
      · exact (apply_eq_zero_of_not_le hle g.val).symm
  right_inv h := by
    ext p a b
    change (diagUnit R p.val.1 *
      ⟨fun u v ↦ @dite _ (u < v) (Classical.decRel (· < ·) u v)
        (fun huv ↦ (h ⟨(u, v), huv⟩).val u v) (fun _ ↦ 0), _⟩ * diagUnit R p.val.2) a b =
      (h p).val a b
    rw [diagUnit_mul_apply_mul_diagUnit]
    by_cases hp : a = p.val.1 ∧ b = p.val.2
    · obtain ⟨ha, hb⟩ := hp
      subst ha hb
      simp only [and_self, ↓reduceIte]
      exact dite_eq_left_of_eq_true (eq_true p.property)
    · have hne : (a, b) ≠ (p.val.1, p.val.2) :=
        fun heq ↦ hp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      simp [hp, (h p).property a b hne]
  map_add' g₁ g₂ := by
    ext p a b
    change (diagUnit R p.val.1 * (g₁.val + g₂.val) * diagUnit R p.val.2) a b =
      (diagUnit R p.val.1 * g₁.val * diagUnit R p.val.2) a b +
        (diagUnit R p.val.1 * g₂.val * diagUnit R p.val.2) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit,
      diagUnit_mul_apply_mul_diagUnit]
    split_ifs <;> simp
  map_smul' r g := by
    ext p a b
    change (diagUnit R p.val.1 * (r • g.val) * diagUnit R p.val.2) a b =
      r • (diagUnit R p.val.1 * g.val * diagUnit R p.val.2) a b
    rw [diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit]
    split_ifs <;> simp

@[simp]
theorem strictSubmoduleEquivPi_apply (g : (strictNonUnitalSubalgebra R X).toSubmodule)
    (p : {p : X × X // p.1 < p.2}) :
    (strictSubmoduleEquivPi R X g p).val = diagUnit R p.val.1 * g.val * diagUnit R p.val.2 := rfl

theorem strictSubmoduleEquivPi_mul_apply (g h : strictNonUnitalSubalgebra R X)
    (p : {p : X × X // p.1 < p.2}) :
    (strictSubmoduleEquivPi R X ⟨g.val * h.val, (strictNonUnitalSubalgebra R X).mul_mem g.property
      h.property⟩ p).val p.val.1 p.val.2 =
      ∑ z ∈ Icc p.val.1 p.val.2, g.val p.val.1 z * h.val z p.val.2 := by
  rw [strictSubmoduleEquivPi_apply, diagUnit_mul_apply_mul_diagUnit]
  simp [mul_apply]

theorem strictSubmoduleEquivPi_smul_left (a : diagSubalgebra R X)
    (g : strictNonUnitalSubalgebra R X) (p : {p : X × X // p.1 < p.2}) :
    (strictSubmoduleEquivPi R X
      ⟨a.val * g.val, mul_mem_strictNonUnitalSubalgebra_left R X a.val g.property⟩ p).val =
      a.val p.val.1 p.val.1 • (strictSubmoduleEquivPi R X g p).val := by
  ext s t
  rw [strictSubmoduleEquivPi_apply, constSMul_apply, strictSubmoduleEquivPi_apply,
    diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit, smul_eq_mul]
  split_ifs with h
  · obtain ⟨hs, ht⟩ := h
    subst hs ht
    rw [mul_apply, Finset.sum_eq_single p.val.1]
    · intro z _ hzs
      rw [a.property p.val.1 z hzs.symm, zero_mul]
    · intro hnot
      exact (hnot (mem_Icc.mpr ⟨le_rfl, p.property.le⟩)).elim
  · simp

theorem strictSubmoduleEquivPi_smul_right (g : strictNonUnitalSubalgebra R X)
    (a : diagSubalgebra R X) (p : {p : X × X // p.1 < p.2}) :
    (strictSubmoduleEquivPi R X
      ⟨g.val * a.val, mul_mem_strictNonUnitalSubalgebra_right R X g.property a.val⟩ p).val =
      a.val p.val.2 p.val.2 • (strictSubmoduleEquivPi R X g p).val := by
  ext s t
  rw [strictSubmoduleEquivPi_apply, constSMul_apply, strictSubmoduleEquivPi_apply,
    diagUnit_mul_apply_mul_diagUnit, diagUnit_mul_apply_mul_diagUnit, smul_eq_mul]
  split_ifs with h
  · obtain ⟨hs, ht⟩ := h
    subst hs ht
    rw [mul_apply, Finset.sum_eq_single p.val.2]
    · rw [mul_comm]
    · intro z _ hzt
      rw [a.property z p.val.2 hzt, mul_zero]
    · intro hnot
      exact (hnot (mem_Icc.mpr ⟨p.property.le, le_rfl⟩)).elim
  · simp

end Splitting

/-! ### 2. Units and Automorphism-Invariance of `M₁` -/

section Units

variable {R X : Type*} [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

private noncomputable def invRec (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x))
    (a : X) : X → R
  | b =>
    if a = b then (((hf a).unit⁻¹ : Rˣ) : R)
    else -(((hf a).unit⁻¹ : Rˣ) : R) * ∑ z ∈ (Ioc a b).attach,
      have : #(Icc z.val b) < #(Icc a b) :=
        card_lt_card (Icc_ssubset_Icc_left
          ((mem_Ioc.mp z.property).1.le.trans (mem_Ioc.mp z.property).2)
          (mem_Ioc.mp z.property).1 le_rfl)
      f a z.val * invRec f hf z.val b
termination_by b => #(Icc a b)

private lemma invRec_apply (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x)) (a b : X) :
    invRec f hf a b =
      if a = b then (((hf a).unit⁻¹ : Rˣ) : R)
      else -(((hf a).unit⁻¹ : Rˣ) : R) * ∑ z ∈ Ioc a b, f a z * invRec f hf z b := by
  rw [invRec, ← Finset.sum_attach (Ioc a b) fun z ↦ f a z * invRec f hf z b]

private noncomputable def invIncidence (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x)) :
    IncidenceAlgebra R X where
  toFun := invRec f hf
  eq_zero_of_not_le' a b := not_imp_comm.1 fun h ↦ by
    rw [invRec_apply] at h
    split_ifs at h with hab
    · exact hab.le
    · rw [neg_mul, neg_eq_zero, Units.mul_right_eq_zero] at h
      obtain ⟨z, hz, _⟩ := exists_ne_zero_of_sum_ne_zero h
      exact ((mem_Ioc.mp hz).1.le.trans (mem_Ioc.mp hz).2)

private lemma mul_invIncidence (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x)) :
    f * invIncidence f hf = 1 := by
  ext a b hab
  rw [mul_apply, one_apply]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, sum_singleton]
    change f a a * invRec f hf a a = if a = a then 1 else 0
    rw [invRec_apply]
    simp only [↓reduceIte]
    exact (hf a).mul_val_inv
  · simp only [hlt.ne, ↓reduceIte]
    rw [Icc_eq_cons_Ioc hab, sum_cons]
    have hrec : invIncidence f hf a b =
        -(((hf a).unit⁻¹ : Rˣ) : R) * ∑ z ∈ Ioc a b, f a z * invIncidence f hf z b := by
      change invRec f hf a b = _
      rw [invRec_apply]
      simp only [hlt.ne, ↓reduceIte]
      rfl
    rw [hrec]
    have hmul : f a a * -(((hf a).unit⁻¹ : Rˣ) : R) = -1 := by
      rw [mul_neg, (hf a).mul_val_inv]
    rw [← mul_assoc, hmul, neg_one_mul, neg_add_cancel]

private noncomputable def invRecLeft (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x))
    (a : X) : X → R
  | b =>
    if a = b then (((hf b).unit⁻¹ : Rˣ) : R)
    else -(∑ z ∈ (Ico a b).attach,
      have : #(Icc a z.val) < #(Icc a b) :=
        card_lt_card (Icc_ssubset_Icc_right
          ((mem_Ico.mp z.property).1.trans (mem_Ico.mp z.property).2.le)
          le_rfl (mem_Ico.mp z.property).2)
      invRecLeft f hf a z.val * f z.val b) * (((hf b).unit⁻¹ : Rˣ) : R)
termination_by b => #(Icc a b)

private lemma invRecLeft_apply (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x)) (a b : X) :
    invRecLeft f hf a b =
      if a = b then (((hf b).unit⁻¹ : Rˣ) : R)
      else -(∑ z ∈ Ico a b, invRecLeft f hf a z * f z b) * (((hf b).unit⁻¹ : Rˣ) : R) := by
  rw [invRecLeft, ← Finset.sum_attach (Ico a b) fun z ↦ invRecLeft f hf a z * f z b]

private noncomputable def invIncidenceLeft (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x)) :
    IncidenceAlgebra R X where
  toFun := invRecLeft f hf
  eq_zero_of_not_le' a b := not_imp_comm.1 fun h ↦ by
    rw [invRecLeft_apply] at h
    split_ifs at h with hab
    · exact hab.le
    · rw [neg_mul, neg_eq_zero, Units.mul_left_eq_zero] at h
      obtain ⟨z, hz, _⟩ := exists_ne_zero_of_sum_ne_zero h
      exact ((mem_Ico.mp hz).1.trans (mem_Ico.mp hz).2.le)

private lemma invIncidenceLeft_mul (f : IncidenceAlgebra R X) (hf : ∀ x, IsUnit (f x x)) :
    invIncidenceLeft f hf * f = 1 := by
  ext a b hab
  rw [mul_apply, one_apply]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, sum_singleton]
    change invRecLeft f hf a a * f a a = if a = a then 1 else 0
    rw [invRecLeft_apply]
    simp only [↓reduceIte]
    exact (hf a).val_inv_mul
  · simp only [hlt.ne, ↓reduceIte]
    rw [← insert_right_Ico hlt.le, sum_insert right_notMem_Ico]
    have hrec : invIncidenceLeft f hf a b =
        -(∑ z ∈ Ico a b, invIncidenceLeft f hf a z * f z b) * (((hf b).unit⁻¹ : Rˣ) : R) := by
      change invRecLeft f hf a b = _
      rw [invRecLeft_apply]
      simp only [hlt.ne, ↓reduceIte]
      rfl
    rw [hrec]
    have hmul : (((hf b).unit⁻¹ : Rˣ) : R) * f b b = 1 := (hf b).val_inv_mul
    rw [neg_mul, neg_mul, mul_assoc, hmul, mul_one, neg_add_cancel]

/-- **Invertibility criterion in `I(X, R)`**: `f` is a unit iff `f(x, x)` is a unit in `R` for
every `x ∈ X`. -/
theorem isUnit_iff_forall_diag_isUnit (f : IncidenceAlgebra R X) :
    IsUnit f ↔ ∀ x : X, IsUnit (f x x) := by
  constructor
  · rintro ⟨u, rfl⟩ x
    refine ⟨⟨(u : IncidenceAlgebra R X) x x,
      ((u⁻¹ : (IncidenceAlgebra R X)ˣ) : IncidenceAlgebra R X) x x, ?_, ?_⟩, rfl⟩
    · have h := congrArg (fun g : IncidenceAlgebra R X ↦ g x x) u.val_inv
      rw [mul_apply, Icc_self, sum_singleton, one_apply] at h
      simp
    · have h := congrArg (fun g : IncidenceAlgebra R X ↦ g x x) u.inv_val
      rw [mul_apply, Icc_self, sum_singleton, one_apply] at h
      simp
  · intro hf
    have heq : invIncidenceLeft f hf = invIncidence f hf :=
      left_inv_eq_right_inv (invIncidenceLeft_mul f hf) (mul_invIncidence f hf)
    refine ⟨⟨f, invIncidence f hf, mul_invIncidence f hf, ?_⟩, rfl⟩
    rw [← heq]
    exact invIncidenceLeft_mul f hf

theorem isUnit_one_add_of_mem_strictIdeal {g : IncidenceAlgebra R X}
    (hg : g ∈ strictNonUnitalSubalgebra R X) : IsUnit (1 + g) := by
  rw [isUnit_iff_forall_diag_isUnit]
  intro x
  simp [hg x]

theorem inv_mem_one_add_strictIdeal {u : (IncidenceAlgebra R X)ˣ}
    (hu : (u : IncidenceAlgebra R X) - 1 ∈ strictNonUnitalSubalgebra R X) :
    ((u⁻¹ : (IncidenceAlgebra R X)ˣ) : IncidenceAlgebra R X) - 1 ∈
      strictNonUnitalSubalgebra R X := by
  intro x
  have h1 := congrArg (fun g : IncidenceAlgebra R X ↦ g x x) u.inv_val
  simp only [mul_apply, Icc_self, sum_singleton, one_apply, ↓reduceIte] at h1
  have hux : (u : IncidenceAlgebra R X) x x = 1 := by
    have := hu x
    simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this
    exact this
  rw [hux, mul_one] at h1
  rw [sub_apply, one_apply]
  simp only [↓reduceIte]
  have hinv : ((u⁻¹ : (IncidenceAlgebra R X)ˣ) : IncidenceAlgebra R X) x x = u.inv x x := rfl
  rw [hinv, h1, sub_self]

end Units

section FieldInvariance

variable {F X : Type*} [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

theorem isUnit_iff_forall_diag_ne_zero (f : IncidenceAlgebra F X) :
    IsUnit f ↔ ∀ x : X, f x x ≠ 0 := by
  simp [isUnit_iff_forall_diag_isUnit]

/-- Characterization of `M₁` over a field `F`: `m ∈ M₁` iff `1 + a * m` is a unit for all
`a ∈ I(X, F)`. -/
theorem mem_strictNonUnitalSubalgebra_iff_forall_isUnit (m : IncidenceAlgebra F X) :
    m ∈ strictNonUnitalSubalgebra F X ↔ ∀ a : IncidenceAlgebra F X, IsUnit (1 + a * m) := by
  constructor
  · intro hm a
    rw [isUnit_iff_forall_diag_ne_zero]
    intro x
    have hmul := mul_mem_strictNonUnitalSubalgebra_left F X a hm x
    simp [hmul]
  · intro h x
    by_contra hx
    have hu := h (-(m x x)⁻¹ • diagUnit F x)
    rw [isUnit_iff_forall_diag_ne_zero] at hu
    have hx0 := hu x
    simp only [add_apply, one_apply, ↓reduceIte, mul_apply, Icc_self, sum_singleton,
      constSMul_apply, diagUnit_apply, and_self, smul_eq_mul, mul_one,
      neg_mul, inv_mul_cancel₀ hx, add_neg_cancel, ne_eq, not_true_eq_false] at hx0

/-- Every `F`-algebra automorphism of `I(X, F)` preserves `M₁`. -/
theorem map_mem_strictNonUnitalSubalgebra_iff
    (φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) (m : IncidenceAlgebra F X) :
    φ m ∈ strictNonUnitalSubalgebra F X ↔ m ∈ strictNonUnitalSubalgebra F X := by
  rw [mem_strictNonUnitalSubalgebra_iff_forall_isUnit,
    mem_strictNonUnitalSubalgebra_iff_forall_isUnit]
  constructor
  · intro h a
    have h' := h (φ a)
    rw [← map_mul, ← map_one φ, ← map_add] at h'
    exact (MulEquiv.isUnit_map φ.toRingEquiv.toMulEquiv).mp h'
  · intro h a
    have h' := h (φ.symm a)
    have hmap : IsUnit (φ (1 + φ.symm a * m)) :=
      (MulEquiv.isUnit_map φ.toRingEquiv.toMulEquiv).mpr h'
    simpa [map_add, map_mul] using hmap

theorem strictIdeal_invariant_of_algEquiv
    (φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) (m : IncidenceAlgebra F X) :
    φ m ∈ strictIdeal F X ↔ m ∈ strictIdeal F X := by
  simpa [mem_strictIdeal_iff, mem_strictNonUnitalSubalgebra] using
    map_mem_strictNonUnitalSubalgebra_iff φ m

theorem strictTwoSidedIdeal_invariant_of_algEquiv
    (φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) (m : IncidenceAlgebra F X) :
    φ m ∈ strictTwoSidedIdeal (R := F) (X := X) ↔
      m ∈ strictTwoSidedIdeal (R := F) (X := X) := by
  simpa [mem_strictTwoSidedIdeal, mem_strictNonUnitalSubalgebra] using
    map_mem_strictNonUnitalSubalgebra_iff φ m

end FieldInvariance

end IncidenceAlgebra
