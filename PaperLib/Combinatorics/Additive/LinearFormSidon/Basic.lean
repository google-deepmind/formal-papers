module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Form Sidon Sets and Nathanson's Property N

Foundational definitions, structural properties, cardinality characterizations, and subset-sum
obstruction theory for Sidon sets associated to linear forms $\varphi(x) = \sum_{i \in \iota}
c_i x_i$ over modules, following Nathanson (*Sidon sets for linear forms*, 2021).

Given a finite index type `ι`, a coefficient family `c : ι → R`, and an `R`-module `V`, a subset
`A : Set V` is a `c`-Sidon set (`PaperLib.Set.IsLinearFormSidon c A`) when the linear-form
evaluation map `PaperLib.Finset.linearFormEval c : (ι → V) → V` is injective on the Cartesian
power `A^ι`. Over rings and modules with subtraction, equal sums of `c` over disjoint subsets (not
both empty) obstruct the Sidon property on every set of cardinality at least `2`; Nathanson's
property $N$ (`PaperLib.Finset.HasPropertyN c`) rules out all such subset-sum collisions.

## Main declarations

* `PaperLib.Finset.linearFormEval`, `PaperLib.Finset.linearFormLinearMap`: evaluation
  `∑ i : ι, c i • x i` of a linear form on tuples `x : ι → V`, together with its bundled `R`-linear
  map over commutative semirings.
* `PaperLib.Set.linearFormImage`, `PaperLib.Finset.linearFormImage`: image of `A^ι` under
  `PaperLib.Finset.linearFormEval c` for `Set V` and `Finset V`, with the pointwise dilate sum
  identity `PaperLib.Set.linearFormImage_eq_sum_smul` and cardinality bound
  `PaperLib.Finset.card_linearFormImage_le`.
* `PaperLib.Set.IsLinearFormSidon`: Sidon property for a linear form `c` on `A : Set V`, with
  monotonicity, subsingleton/empty/singleton instances, translation invariance
  `PaperLib.Set.isLinearFormSidon_image_add_right`, injective linear map transfer
  `PaperLib.LinearMap.isLinearFormSidon_image_iff`, and finite cardinality characterization
  `PaperLib.Finset.card_linearFormImage_eq_pow_iff_isLinearFormSidon`.
* `PaperLib.Finset.HasPropertyN`: Nathanson's property $N$ prohibiting equal subset sums on disjoint
  subsets not both empty, with its decomposition
  `PaperLib.Finset.hasPropertyN_iff_disjoint_nonempty_and_ne_zero`, subset-sum injectivity
  equivalence `PaperLib.Finset.hasPropertyN_iff_injective_sum`, nonvanishing consequences
  (`PaperLib.Finset.HasPropertyN.coeff_ne_zero`,
  `PaperLib.Finset.HasPropertyN.sum_compl_sub_ne_zero`,
  `PaperLib.Finset.HasPropertyN.sum_abs_pos`), and the Sidon obstruction
  `PaperLib.Set.not_isLinearFormSidon_of_disjoint_sum_eq`.
* `PaperLib.Finset.hasPropertyN_two_pow`, `PaperLib.Finset.not_hasPropertyN_pair_one_neg_one`,
  `PaperLib.Finset.disjoint_nonempty_sum_ne_pair_one_neg_one`: positive binary-power benchmark
  `(2^i)` and sharpness witness `![1, -1]` separating full property $N$ from disjoint nonempty
  subset-sum distinctness.

## References

* M. B. Nathanson, *Sidon sets for linear forms*, J. Number Theory (2021),
  `doi:10.1016/j.jnt.2021.11.011`.
* Csaba Sándor, Quan-Hui Yang, Jun-Yu Zhou, *Note on a problem of Nathanson related to the
  $\varphi$-Sidon set*, arXiv:2111.15485 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### Linear-form evaluation and bundled linear maps -/

namespace PaperLib.Finset

open _root_.Finset

section EvalSemiring

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [Module R V]

/-- Evaluate the linear form with coefficients `c : ι → R` at a tuple `x : ι → V` in an `R`-module
`V`, namely `∑ i : ι, c i • x i`. -/
@[expose] def linearFormEval (c : ι → R) (x : ι → V) : V :=
  ∑ i : ι, c i • x i

/-- Unfolding formula for `PaperLib.Finset.linearFormEval`. -/
@[grind =]
theorem linearFormEval_def (c : ι → R) (x : ι → V) :
    linearFormEval c x = ∑ i : ι, c i • x i :=
  rfl

/-- Evaluating `PaperLib.Finset.linearFormEval c` at the zero tuple gives `0`. -/
@[simp]
theorem linearFormEval_zero (c : ι → R) :
    linearFormEval c (0 : ι → V) = 0 := by
  simp [linearFormEval_def]

/-- `PaperLib.Finset.linearFormEval c` distributes over tuple addition. -/
@[simp]
theorem linearFormEval_add (c : ι → R) (x y : ι → V) :
    linearFormEval c (x + y) = linearFormEval c x + linearFormEval c y := by
  simp [linearFormEval_def, smul_add, sum_add_distrib]

/-- Evaluating `PaperLib.Finset.linearFormEval c` on a constant tuple `fun _ ↦ v` yields
`(∑ i : ι, c i) • v`. -/
@[simp]
theorem linearFormEval_const (c : ι → R) (v : V) :
    linearFormEval c (fun _ ↦ v) = (∑ i : ι, c i) • v := by
  rw [linearFormEval_def, ← sum_smul]

/-- Over an empty index type `ι`, `PaperLib.Finset.linearFormEval c x` vanishes. -/
@[simp]
theorem linearFormEval_isEmpty [IsEmpty ι] (c : ι → R) (x : ι → V) :
    linearFormEval c x = 0 := by
  simp [linearFormEval_def]

/-- Evaluating the zero coefficient tuple `0 : ι → R` at any `x : ι → V` yields `0`. -/
@[simp]
theorem linearFormEval_zero_left (x : ι → V) :
    linearFormEval (0 : ι → R) x = 0 := by
  simp [linearFormEval_def]

/-- `PaperLib.Finset.linearFormEval` is additive in the coefficient tuple `c : ι → R`. -/
theorem linearFormEval_add_left (c c' : ι → R) (x : ι → V) :
    linearFormEval (c + c') x = linearFormEval c x + linearFormEval c' x := by
  simp [linearFormEval_def, add_smul, sum_add_distrib]

end EvalSemiring

section EvalRing

variable {ι R V : Type*} [Fintype ι] [Ring R] [AddCommGroup V] [Module R V]

/-- `PaperLib.Finset.linearFormEval c` preserves subtraction of tuples. -/
theorem linearFormEval_sub (c : ι → R) (x y : ι → V) :
    linearFormEval c (x - y) = linearFormEval c x - linearFormEval c y := by
  simp [linearFormEval_def, smul_sub, sum_sub_distrib]

end EvalRing

section EvalCommSemiring

variable {ι R V : Type*} [Fintype ι] [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Over a commutative semiring `R`, `PaperLib.Finset.linearFormEval c` commutes with scalar
multiplication. -/
theorem linearFormEval_smul (c : ι → R) (r : R) (x : ι → V) :
    linearFormEval c (r • x) = r • linearFormEval c x := by
  rw [linearFormEval_def, linearFormEval_def, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_comm]

end EvalCommSemiring

section LinearMap

/-- `PaperLib.Finset.linearFormEval c` bundled as an `R`-linear map `(ι → V) →ₗ[R] V` over a
commutative semiring `R`. -/
@[expose] def linearFormLinearMap (R : Type*) {ι V : Type*} [Fintype ι] [CommSemiring R]
    [AddCommMonoid V] [Module R V] (c : ι → R) : (ι → V) →ₗ[R] V where
  toFun := linearFormEval c
  map_add' := linearFormEval_add c
  map_smul' r x := linearFormEval_smul c r x

/-- Applying `PaperLib.Finset.linearFormLinearMap R c` evaluates
`PaperLib.Finset.linearFormEval c`. -/
@[simp, grind =]
theorem linearFormLinearMap_apply (R : Type*) {ι V : Type*} [Fintype ι] [CommSemiring R]
    [AddCommMonoid V] [Module R V] (c : ι → R) (x : ι → V) :
    linearFormLinearMap R c x = linearFormEval c x :=
  rfl

end LinearMap

end PaperLib.Finset

/-! ### Linear-form images of sets and finite sets -/

namespace PaperLib.Set

open _root_.Set

section Image

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [Module R V]

/-- The image of `A^ι` under `PaperLib.Finset.linearFormEval c`, consisting of all linear
combinations `∑ i : ι, c i • x i` with `x i ∈ A` for every `i : ι`. -/
@[expose] def linearFormImage (c : ι → R) (A : Set V) : Set V :=
  PaperLib.Finset.linearFormEval c '' (univ.pi fun _ ↦ A)

/-- Unfolding formula for `PaperLib.Set.linearFormImage`. -/
@[grind =]
theorem linearFormImage_def (c : ι → R) (A : Set V) :
    linearFormImage c A = PaperLib.Finset.linearFormEval c '' (univ.pi fun _ ↦ A) :=
  rfl

/-- Membership characterization for `PaperLib.Set.linearFormImage c A`. -/
@[grind =]
theorem mem_linearFormImage_iff {c : ι → R} {A : Set V} {v : V} :
    v ∈ linearFormImage c A ↔
      ∃ x : ι → V, (∀ i, x i ∈ A) ∧ PaperLib.Finset.linearFormEval c x = v := by
  simp [linearFormImage_def]

/-- `PaperLib.Set.linearFormImage c` is monotone with respect to set inclusion. -/
theorem linearFormImage_mono {c : ι → R} {A B : Set V} (hAB : A ⊆ B) :
    linearFormImage c A ⊆ linearFormImage c B :=
  image_mono (pi_mono fun _ _ ↦ hAB)

/-- The linear-form image of a singleton `{a}` is the singleton `{(∑ i : ι, c i) • a}`. -/
@[simp]
theorem linearFormImage_singleton (c : ι → R) (a : V) :
    linearFormImage c ({a} : Set V) = {(∑ i : ι, c i) • a} := by
  ext v
  simp only [mem_linearFormImage_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = fun _ ↦ a := funext hx
    rw [hx', PaperLib.Finset.linearFormEval_const]
  · rintro rfl
    exact ⟨fun _ ↦ a, fun _ ↦ rfl, PaperLib.Finset.linearFormEval_const c a⟩

/-- Pointwise Minkowski sum representation: `PaperLib.Set.linearFormImage c A` equals the sum of
dilates `∑ i : ι, c i • A`. -/
theorem linearFormImage_eq_sum_smul (c : ι → R) (A : Set V) :
    linearFormImage c A = ∑ i : ι, c i • A := by
  ext v
  rw [mem_linearFormImage_iff, mem_fintype_sum]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ c i • x i, fun i ↦ smul_mem_smul_set (hx i), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose x hx hcx using hg
    exact ⟨x, hx, by simp [PaperLib.Finset.linearFormEval_def, hcx]⟩

end Image

end PaperLib.Set

namespace PaperLib.Finset

open _root_.Finset

section Image

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [Module R V] [DecidableEq V]

/-- Finite-set version of the linear-form image: the `Finset` of values
`PaperLib.Finset.linearFormEval c x` as `x` ranges over the Cartesian power `A^ι`. -/
@[expose] noncomputable def linearFormImage (c : ι → R) (A : Finset V) : Finset V := by
  classical exact (Fintype.piFinset fun _ : ι ↦ A).image (linearFormEval c)

/-- Unfolding formula for `PaperLib.Finset.linearFormImage`. -/
@[grind =]
theorem linearFormImage_def [DecidableEq ι] (c : ι → R) (A : Finset V) :
    linearFormImage c A = (Fintype.piFinset fun _ : ι ↦ A).image (linearFormEval c) := by
  ext v
  simp [linearFormImage]

/-- Membership characterization for `PaperLib.Finset.linearFormImage c A`. -/
@[grind =]
theorem mem_linearFormImage_iff {c : ι → R} {A : Finset V} {v : V} :
    v ∈ linearFormImage c A ↔
      ∃ x : ι → V, (∀ i, x i ∈ A) ∧ linearFormEval c x = v := by
  classical
  simp [linearFormImage_def]

/-- Coercing `PaperLib.Finset.linearFormImage c A` to `Set V` agrees with
`PaperLib.Set.linearFormImage c ↑A`. -/
@[simp]
theorem coe_linearFormImage (c : ι → R) (A : Finset V) :
    ((linearFormImage c A : Finset V) : Set V) = PaperLib.Set.linearFormImage c (A : Set V) := by
  ext v
  simp only [mem_coe, mem_linearFormImage_iff, PaperLib.Set.mem_linearFormImage_iff]

/-- The cardinality of `PaperLib.Finset.linearFormImage c A` is at most
`A.card ^ Fintype.card ι`. -/
theorem card_linearFormImage_le (c : ι → R) (A : Finset V) :
    (linearFormImage c A).card ≤ A.card ^ Fintype.card ι := by
  classical
  rw [linearFormImage_def]
  exact card_image_le.trans (by simp [Fintype.card_piFinset])

/-- Pointwise Minkowski sum representation for finite sets: `PaperLib.Finset.linearFormImage c A`
equals `∑ i : ι, c i • A`. -/
theorem linearFormImage_eq_sum_smul (c : ι → R) (A : Finset V) :
    linearFormImage c A = ∑ i : ι, c i • A := by
  rw [← coe_inj, coe_linearFormImage, PaperLib.Set.linearFormImage_eq_sum_smul]
  push_cast
  rfl

end Image

end PaperLib.Finset

/-! ### Sidon sets for linear forms -/

namespace PaperLib.Set

open _root_.Set

section SidonSemiring

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [Module R V]

/-- A set `A : Set V` is a Sidon set for the linear form with coefficients `c : ι → R` when
`PaperLib.Finset.linearFormEval c` takes distinct values on distinct tuples in `A^ι`. -/
@[expose] def IsLinearFormSidon (c : ι → R) (A : Set V) : Prop :=
  ∀ ⦃x y : ι → V⦄, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) →
    PaperLib.Finset.linearFormEval c x = PaperLib.Finset.linearFormEval c y → x = y

/-- Definitional unfolding of `PaperLib.Set.IsLinearFormSidon`. -/
theorem isLinearFormSidon_def (c : ι → R) (A : Set V) :
    IsLinearFormSidon c A =
      (∀ ⦃x y : ι → V⦄, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) →
        PaperLib.Finset.linearFormEval c x = PaperLib.Finset.linearFormEval c y → x = y) :=
  rfl

/-- Logical unfolding characterization of `PaperLib.Set.IsLinearFormSidon`. -/
@[grind =]
theorem isLinearFormSidon_iff {c : ι → R} {A : Set V} :
    IsLinearFormSidon c A ↔
      ∀ ⦃x y : ι → V⦄, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) →
        PaperLib.Finset.linearFormEval c x = PaperLib.Finset.linearFormEval c y → x = y :=
  Iff.rfl

/-- `PaperLib.Set.IsLinearFormSidon c A` holds if and only if `PaperLib.Finset.linearFormEval c` is
injective on the Cartesian power `Set.univ.pi (fun _ ↦ A)`. -/
theorem isLinearFormSidon_iff_injOn {c : ι → R} {A : Set V} :
    IsLinearFormSidon c A ↔
      InjOn (PaperLib.Finset.linearFormEval c) (univ.pi fun _ ↦ A) := by
  simp only [isLinearFormSidon_iff, InjOn, mem_univ_pi]
  exact ⟨fun h _ hx _ hy ↦ h hx hy, fun h _ _ hx hy ↦ h hx hy⟩

/-- Any subset of a `c`-Sidon set is again a `c`-Sidon set. -/
theorem IsLinearFormSidon.mono {c : ι → R} {A B : Set V} (hB : IsLinearFormSidon c B)
    (hAB : A ⊆ B) : IsLinearFormSidon c A :=
  fun _ _ hx hy heq ↦ hB (fun i ↦ hAB (hx i)) (fun i ↦ hAB (hy i)) heq

/-- Every subsingleton subset of `V` is a Sidon set for any linear form `c`. -/
theorem Subsingleton.isLinearFormSidon {A : Set V} (hA : A.Subsingleton) (c : ι → R) :
    IsLinearFormSidon c A :=
  fun _ _ hx hy _ ↦ funext fun i ↦ hA (hx i) (hy i)

/-- The empty set is a Sidon set for every linear form `c`. -/
@[simp]
theorem isLinearFormSidon_empty (c : ι → R) :
    IsLinearFormSidon c (∅ : Set V) :=
  Subsingleton.isLinearFormSidon _root_.Set.subsingleton_empty c

/-- Every singleton `{a}` is a Sidon set for every linear form `c`. -/
@[simp]
theorem isLinearFormSidon_singleton (c : ι → R) (a : V) :
    IsLinearFormSidon c ({a} : Set V) :=
  Subsingleton.isLinearFormSidon _root_.Set.subsingleton_singleton c

/-- Over an empty index type `ι`, every subset `A : Set V` is a `c`-Sidon set. -/
theorem isLinearFormSidon_of_isEmpty [IsEmpty ι] (c : ι → R) (A : Set V) :
    IsLinearFormSidon c A :=
  fun _ _ _ _ _ ↦ funext isEmptyElim

end SidonSemiring

section SidonTranslate

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [IsCancelAdd V] [Module R V]

/-- Translation invariance of `PaperLib.Set.IsLinearFormSidon` in cancellative additive monoids:
`(· + v) '' A` is `c`-Sidon if and only if `A` is `c`-Sidon. -/
theorem isLinearFormSidon_image_add_right {c : ι → R} {A : Set V} (v : V) :
    IsLinearFormSidon c ((· + v) '' A) ↔ IsLinearFormSidon c A := by
  constructor
  · intro hAv x y hx hy heq
    have hEq' : PaperLib.Finset.linearFormEval c (x + fun _ ↦ v) =
        PaperLib.Finset.linearFormEval c (y + fun _ ↦ v) := by
      rw [PaperLib.Finset.linearFormEval_add, PaperLib.Finset.linearFormEval_add, heq]
    have hxy := hAv (fun i ↦ mem_image_of_mem (· + v) (hx i))
      (fun i ↦ mem_image_of_mem (· + v) (hy i)) hEq'
    funext i
    exact add_right_cancel (congr_fun hxy i)
  · intro hA x' y' hx' hy' heq
    choose x hx hxv using hx'
    choose y hy hyv using hy'
    have hx_eq : x' = x + fun _ ↦ v := funext fun i ↦ (hxv i).symm
    have hy_eq : y' = y + fun _ ↦ v := funext fun i ↦ (hyv i).symm
    rw [hx_eq, hy_eq, PaperLib.Finset.linearFormEval_add,
      PaperLib.Finset.linearFormEval_add] at heq
    have hxy : x = y := hA hx hy (add_right_cancel heq)
    rw [hx_eq, hy_eq, hxy]

end SidonTranslate

end PaperLib.Set

namespace PaperLib.LinearMap

section SidonTransfer

variable {ι R V W : Type*} [Fintype ι] [Semiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

private theorem map_linearFormEval (f : V →ₗ[R] W) (c : ι → R) (x : ι → V) :
    f (PaperLib.Finset.linearFormEval c x) = PaperLib.Finset.linearFormEval c (f ∘ x) := by
  simp [PaperLib.Finset.linearFormEval_def, map_sum]

/-- Any `R`-linear map `f : V →ₗ[R] W` commutes with `PaperLib.Set.linearFormImage c`:
`f '' PaperLib.Set.linearFormImage c A = PaperLib.Set.linearFormImage c (f '' A)`. -/
theorem image_linearFormImage (f : V →ₗ[R] W) (c : ι → R) (A : Set V) :
    f '' PaperLib.Set.linearFormImage c A = PaperLib.Set.linearFormImage c (f '' A) := by
  ext w
  simp only [_root_.Set.mem_image, PaperLib.Set.mem_linearFormImage_iff]
  constructor
  · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f ∘ x, fun i ↦ ⟨x i, hx i, rfl⟩, (map_linearFormEval f c x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    choose x hx hfx using hy
    have hy_eq : y = f ∘ x := funext fun i ↦ (hfx i).symm
    exact ⟨PaperLib.Finset.linearFormEval c x, ⟨x, hx, rfl⟩,
      hy_eq ▸ map_linearFormEval f c x⟩

/-- Injective linear maps preserve and reflect `PaperLib.Set.IsLinearFormSidon`. -/
theorem isLinearFormSidon_image_iff {f : V →ₗ[R] W} (hf : Function.Injective f)
    {c : ι → R} {A : Set V} :
    PaperLib.Set.IsLinearFormSidon c (f '' A) ↔ PaperLib.Set.IsLinearFormSidon c A := by
  constructor
  · intro hfA x y hx hy heq
    have hEq' : PaperLib.Finset.linearFormEval c (f ∘ x) =
        PaperLib.Finset.linearFormEval c (f ∘ y) := by
      rw [← map_linearFormEval, ← map_linearFormEval, heq]
    have hfx := hfA (fun i ↦ _root_.Set.mem_image_of_mem f (hx i))
      (fun i ↦ _root_.Set.mem_image_of_mem f (hy i)) hEq'
    funext i
    exact hf (congr_fun hfx i)
  · intro hA x' y' hx' hy' heq
    choose x hx hfx using hx'
    choose y hy hfy using hy'
    have hx_eq : x' = f ∘ x := funext fun i ↦ (hfx i).symm
    have hy_eq : y' = f ∘ y := funext fun i ↦ (hfy i).symm
    rw [hx_eq, hy_eq, ← map_linearFormEval, ← map_linearFormEval] at heq
    have hxy : x = y := hA hx hy (hf heq)
    rw [hx_eq, hy_eq, hxy]

end SidonTransfer

end PaperLib.LinearMap

namespace PaperLib.Set

open _root_.Set

section SidonUnits

/-- Over a commutative semiring `R`, scaling `A : Set V` by a unit `u : Rˣ` preserves and reflects
`PaperLib.Set.IsLinearFormSidon c`. -/
theorem isLinearFormSidon_units_smul_iff {ι R V : Type*} [Fintype ι] [CommSemiring R]
    [AddCommMonoid V] [Module R V] (u : Rˣ) {c : ι → R} {A : Set V} :
    IsLinearFormSidon c ((u : R) • A) ↔ IsLinearFormSidon c A := by
  let f : V →ₗ[R] V :=
    { toFun := fun v ↦ (u : R) • v
      map_add' := smul_add (u : R)
      map_smul' := fun r v ↦ smul_comm (u : R) r v }
  have hf : Function.Injective f := fun v₁ v₂ h ↦ by
    simpa [f, smul_smul] using congr_arg (fun w ↦ ((u⁻¹ : Rˣ) : R) • w) h
  rw [← image_smul]
  exact PaperLib.LinearMap.isLinearFormSidon_image_iff hf

end SidonUnits

end PaperLib.Set

namespace PaperLib.Finset

open _root_.Finset

section SidonCard

variable {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V] [Module R V] [DecidableEq V]

/-- A finite set `A : Finset V` is a `c`-Sidon set if and only if its linear-form image achieves
the maximum possible cardinality `A.card ^ Fintype.card ι`. -/
theorem card_linearFormImage_eq_pow_iff_isLinearFormSidon {c : ι → R} {A : Finset V} :
    (linearFormImage c A).card = A.card ^ Fintype.card ι ↔
      PaperLib.Set.IsLinearFormSidon c (A : Set V) := by
  classical
  have hcard : A.card ^ Fintype.card ι = (Fintype.piFinset fun _ : ι ↦ A).card := by
    simp [Fintype.card_piFinset]
  rw [linearFormImage_def, hcard, card_image_iff, Fintype.coe_piFinset,
    PaperLib.Set.isLinearFormSidon_iff_injOn]

end SidonCard

end PaperLib.Finset

/-! ### Nathanson's property N, subset-sum obstruction, and benchmark witnesses -/

namespace PaperLib.Finset

open _root_.Finset

section PropertyNSemiring

variable {ι R : Type*} [Semiring R]

/-- A coefficient family `c : ι → R` has Nathanson's property $N$ if no two disjoint finite subsets
`I₁, I₂ : Finset ι`, not both empty, have equal subset sums
`∑ i ∈ I₁, c i = ∑ i ∈ I₂, c i`. -/
@[expose] def HasPropertyN (c : ι → R) : Prop :=
  ∀ ⦃I₁ I₂ : Finset ι⦄, Disjoint I₁ I₂ → (I₁.Nonempty ∨ I₂.Nonempty) →
    ∑ i ∈ I₁, c i ≠ ∑ i ∈ I₂, c i

/-- Definitional unfolding of `PaperLib.Finset.HasPropertyN`. -/
theorem hasPropertyN_def (c : ι → R) :
    HasPropertyN c =
      (∀ ⦃I₁ I₂ : Finset ι⦄, Disjoint I₁ I₂ → (I₁.Nonempty ∨ I₂.Nonempty) →
        ∑ i ∈ I₁, c i ≠ ∑ i ∈ I₂, c i) :=
  rfl

/-- Logical unfolding characterization of `PaperLib.Finset.HasPropertyN`. -/
@[grind =]
theorem hasPropertyN_iff {c : ι → R} :
    HasPropertyN c ↔
      ∀ ⦃I₁ I₂ : Finset ι⦄, Disjoint I₁ I₂ → (I₁.Nonempty ∨ I₂.Nonempty) →
        ∑ i ∈ I₁, c i ≠ ∑ i ∈ I₂, c i :=
  Iff.rfl

/-- `PaperLib.Finset.HasPropertyN c` splits into distinctness of sums over disjoint nonempty subsets
and nonvanishing of all nonempty subset sums. -/
theorem hasPropertyN_iff_disjoint_nonempty_and_ne_zero {c : ι → R} :
    HasPropertyN c ↔
      (∀ ⦃I₁ I₂ : Finset ι⦄, Disjoint I₁ I₂ → I₁.Nonempty → I₂.Nonempty →
        ∑ i ∈ I₁, c i ≠ ∑ i ∈ I₂, c i) ∧
      (∀ ⦃I : Finset ι⦄, I.Nonempty → ∑ i ∈ I, c i ≠ 0) := by
  constructor
  · intro hc
    refine ⟨fun I₁ I₂ hdisj h₁ _ ↦ hc hdisj (Or.inl h₁), fun I hI ↦ ?_⟩
    simpa using hc (disjoint_empty_right I) (Or.inl hI)
  · rintro ⟨hdisj_ne, hne_zero⟩ I₁ I₂ hdisj hne
    rcases I₁.eq_empty_or_nonempty with rfl | h₁
    · rcases hne with h₁ | h₂
      · exact (not_nonempty_empty h₁).elim
      · simpa [eq_comm] using hne_zero h₂
    · rcases I₂.eq_empty_or_nonempty with rfl | h₂
      · simpa using hne_zero h₁
      · exact hdisj_ne hdisj h₁ h₂

/-- Every individual coefficient of a family satisfying `PaperLib.Finset.HasPropertyN` is
nonzero. -/
theorem HasPropertyN.coeff_ne_zero {c : ι → R} (hc : HasPropertyN c) (i : ι) :
    c i ≠ 0 := by
  simpa using hc (disjoint_empty_right {i}) (Or.inl (singleton_nonempty i))

end PropertyNSemiring

section PropertyNRing

variable {ι R : Type*} [Ring R]

/-- Over a ring `R`, `PaperLib.Finset.HasPropertyN c` holds if and only if the subset-sum map
`I ↦ ∑ i ∈ I, c i` is injective on `Finset ι`. -/
theorem hasPropertyN_iff_injective_sum {c : ι → R} :
    HasPropertyN c ↔ Function.Injective (fun I : Finset ι ↦ ∑ i ∈ I, c i) := by
  classical
  constructor
  · intro hc I₁ I₂ hsum
    by_contra hne_set
    have hdisj : Disjoint (I₁ \ I₂) (I₂ \ I₁) := disjoint_sdiff_sdiff
    have hne : (I₁ \ I₂).Nonempty ∨ (I₂ \ I₁).Nonempty := by
      by_contra hboth
      push Not at hboth
      apply hne_set
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hboth.1)
        (sdiff_eq_empty_iff_subset.mp hboth.2)
    have h₁ : ∑ i ∈ I₁, c i = ∑ i ∈ I₁ \ I₂, c i + ∑ i ∈ I₁ ∩ I₂, c i := by
      rw [← sum_union (disjoint_sdiff_inter I₁ I₂), sdiff_union_inter]
    have h₂ : ∑ i ∈ I₂, c i = ∑ i ∈ I₂ \ I₁, c i + ∑ i ∈ I₁ ∩ I₂, c i := by
      rw [inter_comm, ← sum_union (disjoint_sdiff_inter I₂ I₁), sdiff_union_inter]
    dsimp only at hsum
    rw [h₁, h₂] at hsum
    exact hc hdisj hne (add_right_cancel hsum)
  · intro hinj I₁ I₂ hdisj hne hsum
    have hEq : I₁ = I₂ := hinj hsum
    subst hEq
    have hempty : I₁ = ∅ := disjoint_self.mp hdisj
    subst hempty
    rcases hne with h | h <;> exact not_nonempty_empty h

end PropertyNRing

section PropertyNCompl

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- Identity relating differences of complement subset sums to differences over symmetric-difference
halves: `∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j = ∑ j ∈ J₁ \ J₂, c j - ∑ j ∈ J₂ \ J₁, c j`. -/
theorem sum_compl_sub_sum_compl_eq (c : ι → R) (J₁ J₂ : Finset ι) :
    ∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j = ∑ j ∈ J₁ \ J₂, c j - ∑ j ∈ J₂ \ J₁, c j := by
  have hc₁ : ∑ j ∈ J₁ᶜ, c j = (∑ j : ι, c j) - ∑ j ∈ J₁, c j :=
    eq_sub_of_add_eq' (sum_add_sum_compl J₁ c)
  have hc₂ : ∑ j ∈ J₂ᶜ, c j = (∑ j : ι, c j) - ∑ j ∈ J₂, c j :=
    eq_sub_of_add_eq' (sum_add_sum_compl J₂ c)
  have hs₁ : ∑ j ∈ J₁, c j = ∑ j ∈ J₁ \ J₂, c j + ∑ j ∈ J₁ ∩ J₂, c j := by
    rw [← sum_union (disjoint_sdiff_inter J₁ J₂), sdiff_union_inter]
  have hs₂ : ∑ j ∈ J₂, c j = ∑ j ∈ J₂ \ J₁, c j + ∑ j ∈ J₁ ∩ J₂, c j := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter J₂ J₁), sdiff_union_inter]
  rw [hc₂, hc₁, sub_sub_sub_cancel_left, hs₁, hs₂, add_sub_add_right_eq_sub]

/-- Under `PaperLib.Finset.HasPropertyN c`, distinct subsets `J₁ ≠ J₂` have distinct complement
sums, so `∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j ≠ 0`. -/
theorem HasPropertyN.sum_compl_sub_ne_zero {c : ι → R} (hc : HasPropertyN c)
    {J₁ J₂ : Finset ι} (hJ : J₁ ≠ J₂) :
    ∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j ≠ 0 := by
  intro hsub
  have hEq : J₂ᶜ = J₁ᶜ := hasPropertyN_iff_injective_sum.mp hc (sub_eq_zero.mp hsub)
  exact hJ (compl_inj_iff.mp hEq).symm

end PropertyNCompl

section PropertyNIntCard

variable {ι : Type*} [Fintype ι]

/-- Under `PaperLib.Finset.HasPropertyN c`, every integer linear form `c : ι → ℤ` satisfies
`(Fintype.card ι : ℤ) ≤ ∑ i : ι, |c i|`. -/
theorem HasPropertyN.card_le_sum_abs {c : ι → ℤ} (hc : HasPropertyN c) :
    (Fintype.card ι : ℤ) ≤ ∑ i : ι, |c i| := by
  calc
    (Fintype.card ι : ℤ) = ∑ _i : ι, (1 : ℤ) := by simp
    _ ≤ ∑ i : ι, |c i| := sum_le_sum fun i _ ↦ Int.one_le_abs (hc.coeff_ne_zero i)

end PropertyNIntCard

section PropertyNInt

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Over a nonempty finite index type `ι`, any integer linear form satisfying
`PaperLib.Finset.HasPropertyN` has strictly positive `ℓ¹` coefficient sum
`0 < ∑ i : ι, |c i|`. -/
theorem HasPropertyN.sum_abs_pos {c : ι → ℤ} (hc : HasPropertyN c) :
    0 < ∑ i : ι, |c i| := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact sum_pos' (fun i _ ↦ abs_nonneg (c i))
    ⟨i₀, mem_univ i₀, abs_pos.mpr (hc.coeff_ne_zero i₀)⟩

end PropertyNInt

end PaperLib.Finset

namespace PaperLib.Set

open _root_.Set

section Obstruction

variable {ι R V : Type*} [Fintype ι] [Ring R] [AddCommGroup V] [Module R V]

/-- Subset-sum obstruction to the Sidon property: if disjoint subsets `I₁, I₂ : Finset ι` (not both
empty) have equal `c`-sums, then no subset `A : Set V` containing two distinct elements `u ≠ v`
can be `c`-Sidon. -/
theorem not_isLinearFormSidon_of_disjoint_sum_eq {c : ι → R} {A : Set V}
    {I₁ I₂ : Finset ι} {u v : V}
    (hdisj : Disjoint I₁ I₂) (hne : I₁.Nonempty ∨ I₂.Nonempty)
    (hsum : ∑ i ∈ I₁, c i = ∑ i ∈ I₂, c i)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    ¬ IsLinearFormSidon c A := by
  classical
  intro hSidon
  let x : ι → V := fun i ↦ if i ∈ I₁ then u else v
  let y : ι → V := fun i ↦ if i ∈ I₂ then u else v
  have hx : ∀ i, x i ∈ A := fun i ↦ by
    dsimp [x]; split_ifs <;> assumption
  have hy : ∀ i, y i ∈ A := fun i ↦ by
    dsimp [y]; split_ifs <;> assumption
  have eval_indicator : ∀ I : Finset ι,
      PaperLib.Finset.linearFormEval c (fun i ↦ if i ∈ I then u else v) =
        (∑ i : ι, c i • v) + (∑ i ∈ I, c i) • (u - v) := by
    intro I
    have hpoint : ∀ i : ι,
        c i • (if i ∈ I then u else v) = c i • v + if i ∈ I then c i • (u - v) else 0 := by
      intro i
      split_ifs
      · rw [smul_sub, add_sub_cancel]
      · rw [add_zero]
    simp_rw [PaperLib.Finset.linearFormEval_def, hpoint, _root_.Finset.sum_add_distrib,
      ← _root_.Finset.sum_filter, _root_.Finset.filter_mem_eq_inter, _root_.Finset.univ_inter,
      ← _root_.Finset.sum_smul]
  have heval : PaperLib.Finset.linearFormEval c x = PaperLib.Finset.linearFormEval c y := by
    dsimp [x, y]
    rw [eval_indicator I₁, eval_indicator I₂, hsum]
  have hxy : x = y := hSidon hx hy heval
  rcases hne with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
  · have hi₀' : i₀ ∉ I₂ := _root_.Finset.disjoint_left.mp hdisj hi₀
    exact huv (by simpa [x, y, hi₀, hi₀'] using congr_fun hxy i₀)
  · have hi₀' : i₀ ∉ I₁ := _root_.Finset.disjoint_right.mp hdisj hi₀
    exact huv (by simpa [x, y, hi₀, hi₀'] using (congr_fun hxy i₀).symm)

end Obstruction

end PaperLib.Set

namespace PaperLib.Finset

open _root_.Finset

section Benchmarks

private theorem sum_range_two_pow (n : ℕ) :
    ∑ k ∈ range n, (2 : ℤ) ^ k = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

private theorem sum_two_pow_lt_of_max_mem {h : ℕ} {I₁ I₂ : Finset (Fin h)}
    (hdisj : Disjoint I₁ I₂) {m : Fin h} (hm₁ : m ∈ I₁) (hmax : ∀ j ∈ I₁ ∪ I₂, j ≤ m) :
    ∑ i ∈ I₂, (2 : ℤ) ^ (i : ℕ) < ∑ i ∈ I₁, (2 : ℤ) ^ (i : ℕ) := by
  have hsub : I₂.map Fin.valEmbedding ⊆ range (m : ℕ) := by
    intro k hk
    rcases mem_map.mp hk with ⟨j, hj, rfl⟩
    rw [mem_range]
    have hjm_le : j ≤ m := hmax j (mem_union_right I₁ hj)
    have hjm_ne : j ≠ m := fun hEq ↦ disjoint_left.mp hdisj hm₁ (hEq ▸ hj)
    exact lt_of_le_of_ne hjm_le (Fin.val_ne_of_ne hjm_ne)
  have hle₂ : ∑ i ∈ I₂, (2 : ℤ) ^ (i : ℕ) ≤ (2 : ℤ) ^ (m : ℕ) - 1 := by
    have hmap : ∑ i ∈ I₂, (2 : ℤ) ^ (i : ℕ) =
        ∑ k ∈ I₂.map Fin.valEmbedding, (2 : ℤ) ^ k :=
      (sum_map I₂ Fin.valEmbedding (fun k ↦ (2 : ℤ) ^ k)).symm
    rw [hmap, ← sum_range_two_pow (m : ℕ)]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hle₁ : (2 : ℤ) ^ (m : ℕ) ≤ ∑ i ∈ I₁, (2 : ℤ) ^ (i : ℕ) :=
    single_le_sum (f := fun i : Fin h ↦ (2 : ℤ) ^ (i : ℕ)) (fun _ _ ↦ by positivity) hm₁
  omega

/-- Positive benchmark: the binary-power linear form `i ↦ 2^i` on `Fin h` satisfies Nathanson's
property $N$ for every `h : ℕ`. -/
theorem hasPropertyN_two_pow {h : ℕ} :
    HasPropertyN (fun i : Fin h ↦ (2 : ℤ) ^ (i : ℕ)) := by
  intro I₁ I₂ hdisj hne
  have hU : (I₁ ∪ I₂).Nonempty :=
    hne.elim (fun h₁ ↦ h₁.mono subset_union_left) (fun h₂ ↦ h₂.mono subset_union_right)
  let m : Fin h := (I₁ ∪ I₂).max' hU
  have hmax : ∀ j ∈ I₁ ∪ I₂, j ≤ m := fun j hj ↦ le_max' (I₁ ∪ I₂) j hj
  rcases mem_union.mp (max'_mem (I₁ ∪ I₂) hU) with hm₁ | hm₂
  · exact (sum_two_pow_lt_of_max_mem hdisj hm₁ hmax).ne'
  · exact (sum_two_pow_lt_of_max_mem hdisj.symm hm₂
      (fun j hj ↦ hmax j (union_comm I₂ I₁ ▸ hj))).ne

/-- Negative benchmark: the coefficient pair `![1, -1] : Fin 2 → ℤ` fails
`PaperLib.Finset.HasPropertyN` because the full subset `univ` has zero sum. -/
theorem not_hasPropertyN_pair_one_neg_one :
    ¬ HasPropertyN (![(1 : ℤ), -1] : Fin 2 → ℤ) := by
  intro hc
  have hne : (univ : Finset (Fin 2)).Nonempty ∨ (∅ : Finset (Fin 2)).Nonempty :=
    Or.inl ⟨0, mem_univ 0⟩
  have hsum : ∑ i ∈ (univ : Finset (Fin 2)), (![(1 : ℤ), -1] : Fin 2 → ℤ) i =
      ∑ i ∈ (∅ : Finset (Fin 2)), (![(1 : ℤ), -1] : Fin 2 → ℤ) i := by
    decide
  exact hc (disjoint_empty_right univ) hne hsum

/-- Sharpness companion to `PaperLib.Finset.not_hasPropertyN_pair_one_neg_one`: every pair of
disjoint *nonempty* subsets of `Fin 2` has distinct sums under `![1, -1]`, showing that the nonempty
zero-sum exclusion in `PaperLib.Finset.HasPropertyN` is genuinely stronger than disjoint nonempty
subset-sum distinctness alone. -/
theorem disjoint_nonempty_sum_ne_pair_one_neg_one ⦃I₁ I₂ : Finset (Fin 2)⦄
    (hdisj : Disjoint I₁ I₂) (h₁ : I₁.Nonempty) (h₂ : I₂.Nonempty) :
    ∑ i ∈ I₁, (![(1 : ℤ), -1] : Fin 2 → ℤ) i ≠
      ∑ i ∈ I₂, (![(1 : ℤ), -1] : Fin 2 → ℤ) i := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  fin_cases a <;> fin_cases b <;> dsimp at ha hb
  · exact (disjoint_left.mp hdisj ha hb).elim
  · have hI₁ : I₁ = {0} := by
      ext x; fin_cases x
      · simpa using ha
      · simpa using disjoint_right.mp hdisj hb
    have hI₂ : I₂ = {1} := by
      ext x; fin_cases x
      · simpa using disjoint_left.mp hdisj ha
      · simpa using hb
    rw [hI₁, hI₂]
    simp
  · have hI₁ : I₁ = {1} := by
      ext x; fin_cases x
      · simpa using disjoint_right.mp hdisj hb
      · simpa using ha
    have hI₂ : I₂ = {0} := by
      ext x; fin_cases x
      · simpa using hb
      · simpa using disjoint_left.mp hdisj ha
    rw [hI₁, hI₂]
    simp
  · exact (disjoint_left.mp hdisj ha hb).elim

end Benchmarks

end PaperLib.Finset

namespace PaperLib.Set

open _root_.Set

section BinaryPowersAndSignedPair

private theorem eval_two_pow_filter_eq_one {h : ℕ} {x : Fin h → ℤ}
    (hx : ∀ i : Fin h, x i ∈ ({0, 1} : Set ℤ)) :
    PaperLib.Finset.linearFormEval (fun i : Fin h ↦ (2 : ℤ) ^ (i : ℕ)) x =
      ∑ i ∈ _root_.Finset.univ.filter (fun i : Fin h ↦ x i = 1), (2 : ℤ) ^ (i : ℕ) := by
  rw [PaperLib.Finset.linearFormEval_def, _root_.Finset.sum_filter]
  refine _root_.Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h0 | h1
  · rw [mem_singleton_iff.mp h0]
    simp
  · rw [mem_singleton_iff.mp h1]
    simp

/-- For every `h : ℕ`, the binary digit set `{0, 1} : Set ℤ` is a Sidon set for the binary-power
linear form `i ↦ (2 : ℤ) ^ (i : ℕ)` on `Fin h`. -/
theorem isLinearFormSidon_zero_one_two_pow {h : ℕ} :
    IsLinearFormSidon (fun i : Fin h ↦ (2 : ℤ) ^ (i : ℕ)) ({0, 1} : Set ℤ) := by
  intro x y hx hy heq
  rw [eval_two_pow_filter_eq_one hx, eval_two_pow_filter_eq_one hy] at heq
  have hJ : _root_.Finset.univ.filter (fun i : Fin h ↦ x i = 1) =
      _root_.Finset.univ.filter (fun i : Fin h ↦ y i = 1) :=
    PaperLib.Finset.hasPropertyN_iff_injective_sum.mp PaperLib.Finset.hasPropertyN_two_pow heq
  funext i
  have hiff : x i = 1 ↔ y i = 1 := by
    simpa [_root_.Finset.ext_iff] using congr_arg (i ∈ ·) hJ
  rcases hx i with hx0 | hx1 <;> rcases hy i with hy0 | hy1
  · rw [hx0, mem_singleton_iff.mp hy0]
  · exfalso
    have hy1' : y i = 1 := mem_singleton_iff.mp hy1
    rw [hx0] at hiff
    exact zero_ne_one (hiff.mpr hy1')
  · exfalso
    have hx1' : x i = 1 := mem_singleton_iff.mp hx1
    rw [mem_singleton_iff.mp hy0] at hiff
    exact zero_ne_one (hiff.mp hx1')
  · rw [mem_singleton_iff.mp hx1, mem_singleton_iff.mp hy1]

/-- Binary expansion image identity: for every `h : ℕ`, the linear-form image of `{0, 1} : Set ℤ`
under `i ↦ (2 : ℤ) ^ (i : ℕ)` on `Fin h` equals `(Finset.Ico 0 (2 ^ h) : Set ℤ)`. -/
theorem linearFormImage_zero_one_two_pow {h : ℕ} :
    linearFormImage (fun i : Fin h ↦ (2 : ℤ) ^ (i : ℕ)) ({0, 1} : Set ℤ) =
      (_root_.Finset.Ico (0 : ℤ) ((2 : ℤ) ^ h) : Set ℤ) := by
  let c : Fin h → ℤ := fun i ↦ (2 : ℤ) ^ (i : ℕ)
  let B : Finset ℤ := {0, 1}
  have hB_coe : (B : Set ℤ) = ({0, 1} : Set ℤ) := by simp [B]
  rw [← hB_coe, ← PaperLib.Finset.coe_linearFormImage]
  congr 1
  have hrange : ∀ m : ℕ, ∑ k ∈ _root_.Finset.range m, (2 : ℤ) ^ k = (2 : ℤ) ^ m - 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih => rw [_root_.Finset.sum_range_succ, ih]; ring
  have hsub : PaperLib.Finset.linearFormImage c B ⊆ _root_.Finset.Ico (0 : ℤ) ((2 : ℤ) ^ h) := by
    intro v hv
    rcases PaperLib.Finset.mem_linearFormImage_iff.mp hv with ⟨x, hxB, rfl⟩
    have hx_set : ∀ i : Fin h, x i ∈ ({0, 1} : Set ℤ) := fun i ↦ by
      rw [← hB_coe]; exact hxB i
    rw [_root_.Finset.mem_Ico, eval_two_pow_filter_eq_one hx_set]
    refine ⟨_root_.Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
    have hmap_sub :
        (_root_.Finset.univ.filter (fun i : Fin h ↦ x i = 1)).map Fin.valEmbedding ⊆
          _root_.Finset.range h := by
      intro k hk
      rcases _root_.Finset.mem_map.mp hk with ⟨i, _, rfl⟩
      exact _root_.Finset.mem_range.mpr i.isLt
    have hle_univ :
        ∑ i ∈ _root_.Finset.univ.filter (fun i : Fin h ↦ x i = 1), (2 : ℤ) ^ (i : ℕ) ≤
          (2 : ℤ) ^ h - 1 := by
      have hmap :
          ∑ i ∈ _root_.Finset.univ.filter (fun i : Fin h ↦ x i = 1), (2 : ℤ) ^ (i : ℕ) =
            ∑ k ∈ (_root_.Finset.univ.filter (fun i : Fin h ↦ x i = 1)).map Fin.valEmbedding,
              (2 : ℤ) ^ k :=
        (_root_.Finset.sum_map _ Fin.valEmbedding (fun k ↦ (2 : ℤ) ^ k)).symm
      rw [hmap, ← hrange h]
      exact _root_.Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ by positivity
    omega
  have hcard_img : (PaperLib.Finset.linearFormImage c B).card = 2 ^ h := by
    have hSidonB : IsLinearFormSidon c (B : Set ℤ) := by
      rw [hB_coe]; exact isLinearFormSidon_zero_one_two_pow
    have hB_card : B.card = 2 := by decide
    simpa [hB_card] using
      (PaperLib.Finset.card_linearFormImage_eq_pow_iff_isLinearFormSidon
        (c := c) (A := B)).mpr hSidonB
  have hcard_Ico : (_root_.Finset.Ico (0 : ℤ) ((2 : ℤ) ^ h)).card = 2 ^ h := by
    rw [Int.card_Ico, sub_zero]
    rw [← Nat.cast_ofNat, ← Nat.cast_pow]
    exact Int.toNat_natCast (2 ^ h)
  exact _root_.Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_Ico])

/-- In any additive commutative group `V`, no subset `A : Set V` containing two distinct elements
`u ≠ v` is a Sidon set for `![1, -1] : Fin 2 → ℤ`. -/
theorem not_isLinearFormSidon_pair_one_neg_one {V : Type*} [AddCommGroup V]
    {A : Set V} {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    ¬ IsLinearFormSidon (![(1 : ℤ), -1] : Fin 2 → ℤ) A :=
  not_isLinearFormSidon_of_disjoint_sum_eq
    (_root_.Finset.disjoint_empty_right _root_.Finset.univ)
    (Or.inl ⟨0, _root_.Finset.mem_univ 0⟩) (by decide) hu hv huv

end BinaryPowersAndSignedPair

end PaperLib.Set
