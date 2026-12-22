module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Schur Rings: Operations on Group Algebras and Core Definitions

This module develops the foundational operations on monoid and group algebras `MonoidAlgebra F G`
and defines Schur rings (`SchurRing F G`) over an arbitrary group `G` and commutative ring `F`.

A Schur ring over `G` is a subalgebra of `F[G]` spanned by the simple quantities
`\underline{D} = \sum_{g \in D} g` of a partition `basicSets` of `G` into finite nonempty subsets
containing `{1}` and closed under pointwise inversion (`dual`). Every operation on `MonoidAlgebra`
is formulated under minimal typeclass assumptions, and all Schur ring constructions apply to
arbitrary (possibly infinite) groups `G` and commutative rings `F` (assuming `Nontrivial F` where
injectivity or set-like membership is used).

## Main declarations

* `SchurRing.simpleQuantity`, `SchurRing.simpleQuantity_def`, `SchurRing.coeff_simpleQuantity`,
  `SchurRing.coeff_simpleQuantity_of_mem`, `SchurRing.coeff_simpleQuantity_of_notMem`,
  `SchurRing.support_simpleQuantity`, `SchurRing.simpleQuantity_union_of_disjoint`,
  `SchurRing.simpleQuantity_sdiff`, `SchurRing.simpleQuantity_mul_coeff`,
  `SchurRing.simpleQuantity_injective`: simple quantities `\underline{D} \in F[G]`.
* `SchurRing.dual`, `SchurRing.dual_def`, `SchurRing.mem_dual`, `SchurRing.dual_dual`,
  `SchurRing.card_dual`: pointwise inversion on `Finset G`.
* `SchurRing.invMap`, `SchurRing.invMap_def`, `SchurRing.coeff_invMap`,
  `SchurRing.invMap_simpleQuantity`, `SchurRing.invMap_mul`, `SchurRing.support_invMap`: the
  involution `\alpha^*` on `F[G]` induced by `g ↦ g⁻¹`.
* `SchurRing.hadamard`, `SchurRing.hadamard_def`, `SchurRing.coeff_hadamard`,
  `SchurRing.hadamard_simpleQuantity`, `SchurRing.support_hadamard`: the Hadamard product on
  `F[G]`.
* `SchurRing.applyFun`, `SchurRing.applyFun_def`, `SchurRing.coeff_applyFun`,
  `SchurRing.applyFun_simpleQuantity`: entrywise application of functions `f : F → F` with
  `f 0 = 0`.
* `SchurRing.frobeniusMap`, `SchurRing.frobeniusMap_def`, `SchurRing.frobeniusMap_zero`,
  `SchurRing.frobeniusMap_comp`, `SchurRing.frobeniusMap_neg`,
  `SchurRing.frobeniusMap_simpleQuantity_of_injective`: the Frobenius power map `\alpha^{(n)}`.
* `SchurRing`, `SchurRing.ext`, `SchurRing.basicSet`, `SchurRing.toSubmodule`,
  `SchurRing.toSubalgebra`, `SchurRing.instSetLike`, `SchurRing.toSubalgebra_injective`,
  `SchurRing.mem_iff_const_on_basicSets`, `SchurRing.mem_iff_coeff_eq_basicSet`: Schur ring
  structure, basic sets, subalgebra embedding, and membership characterization.
* `SchurRing.structConst`, `SchurRing.structConst_eq_coeff`,
  `SchurRing.simpleQuantity_mul_eq_sum`: structure constants of a Schur ring.
* `SchurRing.IsASet`, `SchurRing.isASet_iff_exists_biUnion`,
  `SchurRing.isASet_finset_iff_simpleQuantity_mem`, `SchurRing.basicSet_eq_of_isASet_of_subset`,
  `SchurRing.singleton_mem_basicSets_of_isASet`: `A`-sets and Boolean/inversion closure.
* `SchurRing.IsASubgroup`, `SchurRing.isASubgroup_iff_forall_mem_basicSets`, `SchurRing.restrict`,
  `SchurRing.mem_restrict_basicSets`, `SchurRing.restrict_basicSet`,
  `SchurRing.mem_restrict_iff`: `A`-subgroups and restriction to an `A`-subgroup.

## References

* Gang Chen, Jiawei He, Zhiman Wu, *Schur rings over free Abelian group of rank two*,
  arXiv:2402.00383 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Algebra

namespace SchurRing

/-! ### Simple quantities -/

section SimpleQuantity

variable {F G : Type*} [Semiring F]

variable (F) in
/-- The simple quantity `\underline{D} = \sum_{g \in D} g` in `MonoidAlgebra F G` associated to a
finite subset `D : Finset G`. -/
@[expose]
noncomputable def simpleQuantity (D : Finset G) : MonoidAlgebra F G :=
  ∑ g ∈ D, MonoidAlgebra.single g (1 : F)

/-- Definitional unfolding of `SchurRing.simpleQuantity`. -/
theorem simpleQuantity_def (D : Finset G) :
    simpleQuantity F D = ∑ g ∈ D, MonoidAlgebra.single g (1 : F) := rfl

/-- The coefficient of `g` in `simpleQuantity F D` is `1` when `g ∈ D`. -/
theorem coeff_simpleQuantity_of_mem {D : Finset G} {g : G} (hg : g ∈ D) :
    (simpleQuantity F D).coeff g = 1 := by
  classical simp [simpleQuantity, Finsupp.single_apply, hg]

/-- The coefficient of `g` in `simpleQuantity F D` is `0` when `g ∉ D`. -/
theorem coeff_simpleQuantity_of_notMem {D : Finset G} {g : G} (hg : g ∉ D) :
    (simpleQuantity F D).coeff g = 0 := by
  classical simp [simpleQuantity, Finsupp.single_apply, hg]

@[simp] theorem coeff_simpleQuantity [DecidableEq G] (D : Finset G) (g : G) :
    (simpleQuantity F D).coeff g = if g ∈ D then 1 else 0 := by
  split_ifs with hg
  · exact coeff_simpleQuantity_of_mem hg
  · exact coeff_simpleQuantity_of_notMem hg

@[simp] theorem support_simpleQuantity [Nontrivial F] (D : Finset G) :
    (simpleQuantity F D).coeff.support = D := by
  classical ext g; simp [Finsupp.mem_support_iff]

@[simp] theorem simpleQuantity_empty : simpleQuantity F (∅ : Finset G) = 0 := by
  simp [simpleQuantity]

@[simp] theorem simpleQuantity_singleton (g : G) :
    simpleQuantity F ({g} : Finset G) = MonoidAlgebra.single g 1 := by simp [simpleQuantity]

/-- The simple quantity of `{1}` is the multiplicative identity `1` of `MonoidAlgebra F G`. -/
theorem simpleQuantity_one [One G] : simpleQuantity F ({1} : Finset G) = 1 := by
  simp [MonoidAlgebra.one_def]

/-- The simple quantity of a disjoint union is the sum of the simple quantities. -/
theorem simpleQuantity_union_of_disjoint [DecidableEq G] {D₁ D₂ : Finset G}
    (h : Disjoint D₁ D₂) :
    simpleQuantity F (D₁ ∪ D₂) = simpleQuantity F D₁ + simpleQuantity F D₂ :=
  Finset.sum_union h

/-- The coefficient of `g` in the product of two simple quantities counts the pairs
`(a, b) ∈ D₁ × D₂` with `a * b = g`, cast to `F`. -/
theorem simpleQuantity_mul_coeff [Mul G] [DecidableEq G] (D₁ D₂ : Finset G) (g : G) :
    (simpleQuantity F D₁ * simpleQuantity F D₂).coeff g =
      (((D₁ ×ˢ D₂).filter fun p ↦ p.1 * p.2 = g).card : F) := by
  rw [simpleQuantity_def, simpleQuantity_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum, sum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product', Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1 * p.2 = g
  · simp [h]
  · simp [h, Ne.symm h]

/-- Over a nontrivial semiring `F`, the map `D ↦ simpleQuantity F D` is injective. -/
theorem simpleQuantity_injective [Nontrivial F] :
    Function.Injective (simpleQuantity F (G := G)) := fun D₁ D₂ h ↦ by
  rw [← support_simpleQuantity (F := F) D₁, ← support_simpleQuantity (F := F) D₂, h]

@[simp] theorem simpleQuantity_inj [Nontrivial F] {D₁ D₂ : Finset G} :
    simpleQuantity F D₁ = simpleQuantity F D₂ ↔ D₁ = D₂ := simpleQuantity_injective.eq_iff

end SimpleQuantity

/-- The simple quantity of `D₁ \ D₂` (when `D₂ ⊆ D₁`) is the difference of simple quantities. -/
theorem simpleQuantity_sdiff {F G : Type*} [Ring F] [DecidableEq G] {D₁ D₂ : Finset G}
    (h : D₂ ⊆ D₁) :
    simpleQuantity F (D₁ \ D₂) = simpleQuantity F D₁ - simpleQuantity F D₂ := by
  apply eq_sub_of_add_eq
  rw [← simpleQuantity_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

/-! ### Dual (pointwise inverse) of finite subsets -/

section Dual

variable {G : Type*} [InvolutiveInv G]

/-- The dual (pointwise inverse) of `D : Finset G`, defined as the image of `D` under `g ↦ g⁻¹`. -/
@[expose]
def dual (D : Finset G) : Finset G := D.map (Equiv.inv G).toEmbedding

/-- Definitional unfolding of `SchurRing.dual`. -/
theorem dual_def (D : Finset G) : dual D = D.map (Equiv.inv G).toEmbedding := rfl

@[simp]
theorem mem_dual {D : Finset G} {g : G} : g ∈ dual D ↔ g⁻¹ ∈ D := by
  simp only [dual, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.inv_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by simpa [← h] using ha, fun hg ↦ ⟨g⁻¹, hg, inv_inv g⟩⟩

@[simp] theorem dual_dual (D : Finset G) : dual (dual D) = D := by ext g; simp

@[simp] theorem card_dual (D : Finset G) : (dual D).card = D.card := Finset.card_map _

@[simp] theorem dual_empty : dual (∅ : Finset G) = ∅ := Finset.map_empty _

@[simp] theorem dual_singleton (g : G) : dual ({g} : Finset G) = {g⁻¹} := by simp [dual]

@[simp] theorem dual_nonempty {D : Finset G} : (dual D).Nonempty ↔ D.Nonempty := Finset.map_nonempty

end Dual

/-! ### Involution map on `MonoidAlgebra` -/

section InvMap

variable {F G : Type*} [Semiring F] [InvolutiveInv G]

/-- The canonical involution `\alpha^*` on `MonoidAlgebra F G` induced by `g ↦ g⁻¹`. -/
@[expose]
noncomputable def invMap (α : MonoidAlgebra F G) : MonoidAlgebra F G :=
  MonoidAlgebra.mapDomain (·⁻¹) α

/-- Definitional unfolding of `SchurRing.invMap`. -/
theorem invMap_def (α : MonoidAlgebra F G) : invMap α = MonoidAlgebra.mapDomain (·⁻¹) α := rfl

@[simp]
theorem coeff_invMap (α : MonoidAlgebra F G) (g : G) : (invMap α).coeff g = α.coeff g⁻¹ := by
  rw [invMap, MonoidAlgebra.coeff_mapDomain]
  simpa using Finsupp.mapDomain_apply_of_injective inv_injective α.coeff g⁻¹

@[simp] theorem invMap_invMap (α : MonoidAlgebra F G) : invMap (invMap α) = α := by ext g; simp

@[simp] theorem invMap_zero : invMap (0 : MonoidAlgebra F G) = 0 := by ext g; simp

@[simp] theorem invMap_add (α β : MonoidAlgebra F G) : invMap (α + β) = invMap α + invMap β := by
  ext g; simp

@[simp] theorem invMap_smul (c : F) (α : MonoidAlgebra F G) : invMap (c • α) = c • invMap α := by
  ext g; simp

@[simp] theorem invMap_single (g : G) (c : F) :
    invMap (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := MonoidAlgebra.mapDomain_single

@[simp] theorem invMap_simpleQuantity (D : Finset G) :
    invMap (simpleQuantity F D) = simpleQuantity F (dual D) := by classical ext g; simp

@[simp] theorem support_invMap (α : MonoidAlgebra F G) :
    (invMap α).coeff.support = dual α.coeff.support := by ext g; simp [Finsupp.mem_support_iff]

end InvMap

@[simp]
theorem invMap_one {F G : Type*} [Semiring F] [DivisionMonoid G] :
    invMap (1 : MonoidAlgebra F G) = 1 := by simp [MonoidAlgebra.one_def]

/-- Over a commutative semiring `F`, `invMap` is an anti-multiplicative involution on
`MonoidAlgebra F G`. -/
theorem invMap_mul {F G : Type*} [CommSemiring F] [DivisionMonoid G]
    (α β : MonoidAlgebra F G) : invMap (α * β) = invMap β * invMap α := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, mul_add, hx, hy]
  | single a r =>
    induction β using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [add_mul, mul_add, hx, hy]
    | single b s => simp [mul_inv_rev, mul_comm]

/-! ### Hadamard (entrywise) product -/

section Hadamard

variable {F G : Type*} [Semiring F]

/-- The Hadamard (entrywise) product `\alpha \circ \beta` of elements of `MonoidAlgebra F G`. -/
@[expose]
noncomputable def hadamard (α β : MonoidAlgebra F G) : MonoidAlgebra F G :=
  MonoidAlgebra.ofCoeff (α.coeff.zipWith (· * ·) (mul_zero _) β.coeff)

/-- Definitional unfolding of `SchurRing.hadamard`. -/
theorem hadamard_def (α β : MonoidAlgebra F G) :
    hadamard α β = MonoidAlgebra.ofCoeff (α.coeff.zipWith (· * ·) (mul_zero _) β.coeff) := rfl

@[simp] theorem coeff_hadamard (α β : MonoidAlgebra F G) (g : G) :
    (hadamard α β).coeff g = α.coeff g * β.coeff g := Finsupp.zipWith_apply (hf := mul_zero _)

@[simp] theorem hadamard_zero_left (α : MonoidAlgebra F G) : hadamard 0 α = 0 := by ext g; simp

@[simp] theorem hadamard_zero_right (α : MonoidAlgebra F G) : hadamard α 0 = 0 := by ext g; simp

/-- Left additivity of the Hadamard product. -/
theorem hadamard_add_left (α β γ : MonoidAlgebra F G) :
    hadamard (α + β) γ = hadamard α γ + hadamard β γ := by ext g; simp [add_mul]

/-- Right additivity of the Hadamard product. -/
theorem hadamard_add_right (α β γ : MonoidAlgebra F G) :
    hadamard α (β + γ) = hadamard α β + hadamard α γ := by ext g; simp [mul_add]

/-- Left scalar linearity of the Hadamard product. -/
theorem hadamard_smul_left (c : F) (α β : MonoidAlgebra F G) :
    hadamard (c • α) β = c • hadamard α β := by ext g; simp [mul_assoc]

/-- Associativity of the Hadamard product. -/
theorem hadamard_assoc (α β γ : MonoidAlgebra F G) :
    hadamard (hadamard α β) γ = hadamard α (hadamard β γ) := by ext g; simp [mul_assoc]

/-- The Hadamard product of two simple quantities is the simple quantity of their intersection. -/
theorem hadamard_simpleQuantity [DecidableEq G] (D₁ D₂ : Finset G) :
    hadamard (simpleQuantity F D₁) (simpleQuantity F D₂) = simpleQuantity F (D₁ ∩ D₂) := by
  ext g; simp only [coeff_hadamard, coeff_simpleQuantity, Finset.mem_inter]; split_ifs <;> simp_all

/-- Over a semiring without zero divisors, the support of the Hadamard product is the intersection
of the supports. -/
theorem support_hadamard [NoZeroDivisors F] [DecidableEq G] (α β : MonoidAlgebra F G) :
    (hadamard α β).coeff.support = α.coeff.support ∩ β.coeff.support := by
  ext g; simp [Finsupp.mem_support_iff, mul_eq_zero, not_or]

end Hadamard

section HadamardComm

variable {F G : Type*} [CommSemiring F]

/-- Right scalar linearity of the Hadamard product over a commutative semiring. -/
theorem hadamard_smul_right (c : F) (α β : MonoidAlgebra F G) :
    hadamard α (c • β) = c • hadamard α β := by ext g; simp [mul_left_comm]

/-- Commutativity of the Hadamard product over a commutative semiring. -/
theorem hadamard_comm (α β : MonoidAlgebra F G) : hadamard α β = hadamard β α := by
  ext g; simp [mul_comm]

end HadamardComm

/-! ### Entrywise function application -/

section ApplyFun

variable {F G : Type*} [Semiring F]

/-- Entrywise application of a function `f : F → F` with `f 0 = 0` to `MonoidAlgebra F G`. -/
@[expose]
noncomputable def applyFun (f : F → F) (hf : f 0 = 0) (α : MonoidAlgebra F G) :
    MonoidAlgebra F G :=
  MonoidAlgebra.ofCoeff (α.coeff.mapRange f hf)

/-- Definitional unfolding of `SchurRing.applyFun`. -/
theorem applyFun_def (f : F → F) (hf : f 0 = 0) (α : MonoidAlgebra F G) :
    applyFun f hf α = MonoidAlgebra.ofCoeff (α.coeff.mapRange f hf) := rfl

@[simp] theorem coeff_applyFun (f : F → F) (hf : f 0 = 0) (α : MonoidAlgebra F G) (g : G) :
    (applyFun f hf α).coeff g = f (α.coeff g) := Finsupp.mapRange_apply (hf := hf)

@[simp] theorem applyFun_zero (f : F → F) (hf : f 0 = 0) :
    applyFun f hf (0 : MonoidAlgebra F G) = 0 := by ext g; simp [hf]

/-- Applying `f` entrywise to a simple quantity scales it by `f 1`. -/
theorem applyFun_simpleQuantity (f : F → F) (hf : f 0 = 0) (D : Finset G) :
    applyFun f hf (simpleQuantity F D) = f 1 • simpleQuantity F D := by
  classical ext g; simp [apply_ite f, hf]

end ApplyFun

/-! ### Frobenius (power) maps -/

section FrobeniusMap

variable {F G : Type*} [Semiring F] [Group G]

/-- The `n`-th Frobenius (power) map `\alpha^{(n)}` on `MonoidAlgebra F G`, induced by
`g ↦ g ^ n` for `n : ℤ`. -/
@[expose]
noncomputable def frobeniusMap (n : ℤ) (α : MonoidAlgebra F G) : MonoidAlgebra F G :=
  MonoidAlgebra.mapDomain (· ^ n) α

/-- Definitional unfolding of `SchurRing.frobeniusMap`. -/
theorem frobeniusMap_def (n : ℤ) (α : MonoidAlgebra F G) :
    frobeniusMap n α = MonoidAlgebra.mapDomain (· ^ n) α := rfl

@[simp] theorem frobeniusMap_zero_arg (n : ℤ) : frobeniusMap n (0 : MonoidAlgebra F G) = 0 :=
  MonoidAlgebra.mapDomain_zero _

/-- Additivity of `frobeniusMap`. -/
theorem frobeniusMap_add (n : ℤ) (α β : MonoidAlgebra F G) :
    frobeniusMap n (α + β) = frobeniusMap n α + frobeniusMap n β :=
  MonoidAlgebra.mapDomain_add _ α β

/-- Scalar linearity of `frobeniusMap`. -/
theorem frobeniusMap_smul (n : ℤ) (c : F) (α : MonoidAlgebra F G) :
    frobeniusMap n (c • α) = c • frobeniusMap n α :=
  MonoidAlgebra.mapDomain_smul _ c α

@[simp] theorem frobeniusMap_single (n : ℤ) (g : G) (c : F) :
    frobeniusMap n (MonoidAlgebra.single g c) = MonoidAlgebra.single (g ^ n) c :=
  MonoidAlgebra.mapDomain_single

/-- The `0`-th Frobenius map sends `\alpha` to the sum of its coefficients times `1`. -/
theorem frobeniusMap_zero (α : MonoidAlgebra F G) :
    frobeniusMap 0 α = MonoidAlgebra.single 1 (α.coeff.sum fun _ c ↦ c) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [frobeniusMap_add, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), MonoidAlgebra.single_add]
  | single g c => simp

@[simp] theorem frobeniusMap_one (α : MonoidAlgebra F G) : frobeniusMap 1 α = α := by
  ext g; simp [frobeniusMap]

/-- The `(-1)`-st Frobenius map coincides with `invMap`. -/
theorem frobeniusMap_neg_one (α : MonoidAlgebra F G) : frobeniusMap (-1) α = invMap α := by
  simp [frobeniusMap, invMap]

/-- Composition law for Frobenius maps: `(\alpha^{(n)})^{(m)} = \alpha^{(m * n)}`. -/
theorem frobeniusMap_comp (m n : ℤ) (α : MonoidAlgebra F G) :
    frobeniusMap m (frobeniusMap n α) = frobeniusMap (m * n) α := by
  simp only [frobeniusMap, MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff,
    ← Finsupp.mapDomain_comp]
  congr 2; funext g; simp [zpow_mul']

/-- Negating the exponent of a Frobenius map composes with `invMap`. -/
theorem frobeniusMap_neg (n : ℤ) (α : MonoidAlgebra F G) :
    frobeniusMap (-n) α = invMap (frobeniusMap n α) := by
  rw [← frobeniusMap_neg_one, frobeniusMap_comp, neg_one_mul]

/-- When `g ↦ g ^ n` is injective, `frobeniusMap n` maps `simpleQuantity F D` to the simple
quantity of the image of `D` under `g ↦ g ^ n`. -/
theorem frobeniusMap_simpleQuantity_of_injective (n : ℤ) (D : Finset G)
    (hinj : Function.Injective (fun g : G ↦ g ^ n)) :
    frobeniusMap n (simpleQuantity F D) = simpleQuantity F (D.map ⟨(· ^ n), hinj⟩) := by
  classical
  rw [simpleQuantity_def, simpleQuantity_def, Finset.sum_map]
  exact Finset.induction_on D (by simp) fun a s has ih ↦ by
    rw [Finset.sum_insert has, Finset.sum_insert has, frobeniusMap_add, frobeniusMap_single, ih]
    rfl

end FrobeniusMap

end SchurRing

/-! ### Schur rings -/

/-- A **Schur ring** over a group `G` and a commutative ring `F` is determined by a partition
`basicSets` of `G` into finite nonempty subsets containing `{1}`, closed under pointwise inversion,
such that the `F`-span of the simple quantities of the basic sets is closed under multiplication in
`MonoidAlgebra F G`. -/
structure SchurRing (F G : Type*) [CommRing F] [Group G] where
  /-- The family of basic sets partitioning `G`. -/
  basicSets : Set (Finset G)
  /-- Every basic set is nonempty. -/
  nonempty_of_mem : ∀ D ∈ basicSets, D.Nonempty
  /-- Distinct basic sets are disjoint. -/
  pairwiseDisjoint : basicSets.PairwiseDisjoint (fun D ↦ (D : Set G))
  /-- Every group element belongs to some basic set. -/
  exists_mem_basicSets : ∀ g : G, ∃ D ∈ basicSets, g ∈ D
  /-- The identity singleton `{1}` is a basic set. -/
  one_mem_basicSets : ({1} : Finset G) ∈ basicSets
  /-- The dual (pointwise inverse) of every basic set is a basic set. -/
  dual_mem_basicSets : ∀ D ∈ basicSets, SchurRing.dual D ∈ basicSets
  /-- The product of simple quantities of two basic sets lies in the `F`-span of the simple
  quantities of basic sets. -/
  mul_mem_span : ∀ D₁ ∈ basicSets, ∀ D₂ ∈ basicSets,
    SchurRing.simpleQuantity F D₁ * SchurRing.simpleQuantity F D₂ ∈
      Submodule.span F (SchurRing.simpleQuantity F '' basicSets)

namespace SchurRing

section Basic

variable {F G : Type*} [CommRing F] [Group G]

@[ext]
theorem ext {A B : SchurRing F G} (h : A.basicSets = B.basicSets) : A = B := by
  cases A; cases B; cases h; rfl

/-- The unique basic set of `A` containing `g : G`. -/
noncomputable def basicSet (A : SchurRing F G) (g : G) : Finset G :=
  (A.exists_mem_basicSets g).choose

/-- `A.basicSet g` belongs to `A.basicSets`. -/
theorem basicSet_mem (A : SchurRing F G) (g : G) : A.basicSet g ∈ A.basicSets :=
  (A.exists_mem_basicSets g).choose_spec.1

/-- Every element `g` belongs to its own basic set `A.basicSet g`. -/
theorem mem_basicSet_self (A : SchurRing F G) (g : G) : g ∈ A.basicSet g :=
  (A.exists_mem_basicSets g).choose_spec.2

/-- Every basic set `A.basicSet g` is nonempty. -/
theorem basicSet_nonempty (A : SchurRing F G) (g : G) : (A.basicSet g).Nonempty :=
  ⟨g, A.mem_basicSet_self g⟩

/-- If `D` is a basic set of `A` containing `g`, then `A.basicSet g = D`. -/
theorem basicSet_eq_of_mem (A : SchurRing F G) {D : Finset G} (hD : D ∈ A.basicSets)
    {g : G} (hg : g ∈ D) : A.basicSet g = D := by
  by_contra hne
  exact Set.disjoint_left.mp (A.pairwiseDisjoint (A.basicSet_mem g) hD hne)
    (A.mem_basicSet_self g) hg

/-- Two group elements have the same basic set iff the first lies in the basic set of the second. -/
theorem basicSet_eq_iff (A : SchurRing F G) (g h : G) :
    A.basicSet g = A.basicSet h ↔ g ∈ A.basicSet h :=
  ⟨fun heq ↦ heq ▸ A.mem_basicSet_self g, fun hg ↦ A.basicSet_eq_of_mem (A.basicSet_mem h) hg⟩

/-- Membership in basic sets is symmetric: `g ∈ A.basicSet h ↔ h ∈ A.basicSet g`. -/
theorem mem_basicSet_comm (A : SchurRing F G) {g h : G} :
    g ∈ A.basicSet h ↔ h ∈ A.basicSet g := by
  rw [← A.basicSet_eq_iff, eq_comm, A.basicSet_eq_iff]

@[simp] theorem basicSet_one (A : SchurRing F G) : A.basicSet 1 = {1} :=
  A.basicSet_eq_of_mem A.one_mem_basicSets (Finset.mem_singleton_self 1)

/-- The basic set of `g⁻¹` is the dual of the basic set of `g`. -/
theorem basicSet_inv (A : SchurRing F G) (g : G) : A.basicSet g⁻¹ = dual (A.basicSet g) :=
  A.basicSet_eq_of_mem (A.dual_mem_basicSets _ (A.basicSet_mem g))
    (by simpa using A.mem_basicSet_self g)

/-- Distinct basic sets `A.basicSet g ≠ A.basicSet h` are disjoint. -/
theorem basicSet_disjoint_of_ne (A : SchurRing F G) {g h : G}
    (hne : A.basicSet g ≠ A.basicSet h) : Disjoint (A.basicSet g) (A.basicSet h) :=
  Finset.disjoint_coe.mp (A.pairwiseDisjoint (A.basicSet_mem g) (A.basicSet_mem h) hne)

/-! ### Submodule, subalgebra, and membership characterization -/

/-- An element of `MonoidAlgebra K X` lies in the `K`-span of simple quantities of a partition
`P` of `X` into finite nonempty sets iff its coefficients are constant on every block of `P`. -/
theorem mem_span_simpleQuantity_iff_const {K X : Type*} [Semiring K]
    (P : Set (Finset X)) (hnonempty : ∀ D ∈ P, D.Nonempty)
    (hdisj : P.PairwiseDisjoint (fun D ↦ (D : Set X)))
    (hcover : ∀ x : X, ∃ D ∈ P, x ∈ D) (α : MonoidAlgebra K X) :
    α ∈ Submodule.span K (simpleQuantity K '' P) ↔
      ∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ D, α.coeff x = α.coeff y := by
  classical
  constructor
  · intro hα
    refine Submodule.span_induction ?_ (fun _ _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ha hb D hD x hx y hy ↦ by simp [ha D hD x hx y hy, hb D hD x hx y hy])
      (fun _ _ _ ha D hD x hx y hy ↦ by simp [ha D hD x hx y hy]) hα
    rintro _ ⟨D₀, hD₀, rfl⟩ D hD x hx y hy
    by_cases hEq : D = D₀
    · subst hEq; rw [coeff_simpleQuantity_of_mem hx, coeff_simpleQuantity_of_mem hy]
    · have hdd := hdisj hD hD₀ hEq
      rw [coeff_simpleQuantity_of_notMem (Set.disjoint_left.mp hdd hx),
        coeff_simpleQuantity_of_notMem (Set.disjoint_left.mp hdd hy)]
  · intro hconst
    let partOf (x : X) : Finset X := (hcover x).choose
    have hpart_mem : ∀ x, partOf x ∈ P := fun x ↦ (hcover x).choose_spec.1
    have hmem_part : ∀ x, x ∈ partOf x := fun x ↦ (hcover x).choose_spec.2
    have hpart_eq : ∀ {D} (_ : D ∈ P) {x} (_ : x ∈ D), partOf x = D := fun {D} hD {x} hx ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (hpart_mem x) hD hne) (hmem_part x) hx
    let S : Finset (Finset X) := α.coeff.support.image partOf
    let c (D : Finset X) : K := if h : D.Nonempty then α.coeff h.choose else 0
    have hα_eq : α = ∑ D ∈ S, c D • simpleQuantity K D := by
      ext x
      rw [MonoidAlgebra.coeff_sum, sum_apply]
      simp only [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, coeff_simpleQuantity,
        mul_ite, mul_one, mul_zero]
      by_cases hx : partOf x ∈ S
      · rw [Finset.sum_eq_single (partOf x)]
        · have hne : (partOf x).Nonempty := hnonempty _ (hpart_mem x)
          simp only [hmem_part x, ↓reduceIte, c, hne, ↓reduceDIte]
          exact hconst _ (hpart_mem x) x (hmem_part x) hne.choose hne.choose_spec
        · intro D hDS hDne
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hDS
          have hxD : x ∉ partOf y := fun h ↦ hDne (hpart_eq (hpart_mem y) h).symm
          simp only [hxD, ↓reduceIte]
        · exact fun hnot ↦ absurd hx hnot
      · rw [Finset.sum_eq_zero]
        · by_contra hne
          exact hx (Finset.mem_image.mpr ⟨x, Finsupp.mem_support_iff.mpr hne, rfl⟩)
        · intro D hDS
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hDS
          have hxD : x ∉ partOf y := fun h ↦ hx ((hpart_eq (hpart_mem y) h) ▸ hDS)
          simp only [hxD, ↓reduceIte]
    rw [hα_eq]
    refine Submodule.sum_mem _ fun D hDS ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hDS
    exact Submodule.subset_span ⟨partOf y, hpart_mem y, rfl⟩

/-- The `F`-submodule of `MonoidAlgebra F G` spanned by the simple quantities of basic sets. -/
@[expose]
noncomputable def toSubmodule (A : SchurRing F G) : Submodule F (MonoidAlgebra F G) :=
  Submodule.span F (simpleQuantity F '' A.basicSets)

/-- Definitional unfolding of `SchurRing.toSubmodule`. -/
theorem toSubmodule_def (A : SchurRing F G) :
    A.toSubmodule = Submodule.span F (simpleQuantity F '' A.basicSets) := rfl

/-- The underlying `F`-subalgebra of `MonoidAlgebra F G` associated to a Schur ring `A`. -/
@[expose]
noncomputable def toSubalgebra (A : SchurRing F G) : Subalgebra F (MonoidAlgebra F G) where
  carrier := A.toSubmodule
  mul_mem' {α β} hα hβ := by
    refine Submodule.span_induction (p := fun a _ ↦ a * β ∈ A.toSubmodule) ?_ (by simp)
      (fun _ _ _ _ ha₁ ha₂ ↦ by rw [add_mul]; exact A.toSubmodule.add_mem ha₁ ha₂)
      (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact A.toSubmodule.smul_mem c ha) hα
    rintro _ ⟨D₁, hD₁, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ ↦ simpleQuantity F D₁ * b ∈ A.toSubmodule) ?_ (by simp)
      (fun _ _ _ _ hb₁ hb₂ ↦ by rw [mul_add]; exact A.toSubmodule.add_mem hb₁ hb₂)
      (fun c _ _ hb ↦ by rw [mul_smul_comm]; exact A.toSubmodule.smul_mem c hb) hβ
    rintro _ ⟨D₂, hD₂, rfl⟩
    exact A.mul_mem_span D₁ hD₁ D₂ hD₂
  one_mem' := by
    rw [← simpleQuantity_one (F := F)]
    exact Submodule.subset_span ⟨{1}, A.one_mem_basicSets, rfl⟩
  add_mem' := A.toSubmodule.add_mem
  zero_mem' := A.toSubmodule.zero_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← simpleQuantity_one (F := F)]
    exact A.toSubmodule.smul_mem r (Submodule.subset_span ⟨{1}, A.one_mem_basicSets, rfl⟩)

/-- The submodule underlying `A.toSubalgebra` is `A.toSubmodule`. -/
theorem toSubalgebra_toSubmodule (A : SchurRing F G) :
    A.toSubalgebra.toSubmodule = A.toSubmodule := rfl

/-- Two Schur rings with the same underlying subalgebra are equal. -/
theorem toSubalgebra_injective [Nontrivial F] :
    Function.Injective (SchurRing.toSubalgebra (F := F) (G := G)) := by
  have hsub_of_mem : ∀ {Z : SchurRing F G} {E E' : Finset G} {g₀ : G},
      E ∈ Z.basicSets → g₀ ∈ E → g₀ ∈ E' → simpleQuantity F E' ∈ Z.toSubmodule → E ⊆ E' := by
    intro Z E E' g₀ hE hgE hgE' hmem x hx
    have hc := (mem_span_simpleQuantity_iff_const Z.basicSets Z.nonempty_of_mem
      Z.pairwiseDisjoint Z.exists_mem_basicSets _).mp hmem E hE x hx g₀ hgE
    rw [coeff_simpleQuantity_of_mem hgE'] at hc
    by_contra hxE'; rw [coeff_simpleQuantity_of_notMem hxE'] at hc; exact zero_ne_one hc
  have hsub : ∀ {X Y : SchurRing F G},
      X.toSubalgebra = Y.toSubalgebra → X.basicSets ⊆ Y.basicSets := by
    intro X Y hXY D hD
    obtain ⟨g, hg⟩ := X.nonempty_of_mem D hD
    have hD_Y : simpleQuantity F D ∈ Y.toSubalgebra :=
      hXY ▸ (Submodule.subset_span ⟨D, hD, rfl⟩ : simpleQuantity F D ∈ X.toSubalgebra)
    have hBg_X : simpleQuantity F (Y.basicSet g) ∈ X.toSubalgebra :=
      hXY.symm ▸ (Submodule.subset_span ⟨Y.basicSet g, Y.basicSet_mem g, rfl⟩ :
        simpleQuantity F (Y.basicSet g) ∈ Y.toSubalgebra)
    have hsub₁ : Y.basicSet g ⊆ D :=
      hsub_of_mem (Y.basicSet_mem g) (Y.mem_basicSet_self g) hg hD_Y
    have hsub₂ : D ⊆ Y.basicSet g :=
      hsub_of_mem hD hg (Y.mem_basicSet_self g) hBg_X
    rw [Finset.Subset.antisymm hsub₂ hsub₁]; exact Y.basicSet_mem g
  exact fun _ _ hAB ↦ ext (Set.Subset.antisymm (hsub hAB) (hsub hAB.symm))

/-- A Schur ring `A : SchurRing F G` is viewed as a set of elements of `MonoidAlgebra F G` via
its underlying subalgebra `A.toSubalgebra`. -/
noncomputable instance instSetLike [Nontrivial F] :
    SetLike (SchurRing F G) (MonoidAlgebra F G) where
  coe A := (A.toSubalgebra : Set (MonoidAlgebra F G))
  coe_injective _ _ h := toSubalgebra_injective (SetLike.coe_injective h)

@[simp] theorem mem_toSubalgebra [Nontrivial F] (A : SchurRing F G) {α : MonoidAlgebra F G} :
    α ∈ A.toSubalgebra ↔ α ∈ A := Iff.rfl

@[simp] theorem mem_toSubmodule [Nontrivial F] (A : SchurRing F G) {α : MonoidAlgebra F G} :
    α ∈ A.toSubmodule ↔ α ∈ A := Iff.rfl

/-- An element of `MonoidAlgebra F G` belongs to a Schur ring `A` if and only if its coefficients
are constant on every basic set of `A`. -/
theorem mem_iff_const_on_basicSets [Nontrivial F] (A : SchurRing F G) {α : MonoidAlgebra F G} :
    α ∈ A ↔ ∀ D ∈ A.basicSets, ∀ x ∈ D, ∀ y ∈ D, α.coeff x = α.coeff y :=
  mem_span_simpleQuantity_iff_const A.basicSets A.nonempty_of_mem A.pairwiseDisjoint
    A.exists_mem_basicSets α

/-- An element of `MonoidAlgebra F G` belongs to `A` if and only if `α.coeff h = α.coeff g`
whenever `h ∈ A.basicSet g`. -/
theorem mem_iff_coeff_eq_basicSet [Nontrivial F] (A : SchurRing F G) {α : MonoidAlgebra F G} :
    α ∈ A ↔ ∀ g h : G, h ∈ A.basicSet g → α.coeff h = α.coeff g := by
  rw [A.mem_iff_const_on_basicSets]
  exact ⟨fun hα g h hh ↦ hα (A.basicSet g) (A.basicSet_mem g) h hh g (A.mem_basicSet_self g),
    fun hα D hD x hx y hy ↦ hα y x ((A.basicSet_eq_of_mem hD hy).symm ▸ hx)⟩

/-- The simple quantity of every basic set belongs to `A`. -/
theorem simpleQuantity_mem_of_mem_basicSets [Nontrivial F] (A : SchurRing F G) {D : Finset G}
    (hD : D ∈ A.basicSets) : simpleQuantity F D ∈ A :=
  Submodule.subset_span ⟨D, hD, rfl⟩

/-- `0` belongs to every Schur ring `A`. -/
theorem zero_mem [Nontrivial F] (A : SchurRing F G) : (0 : MonoidAlgebra F G) ∈ A :=
  A.toSubalgebra.zero_mem

/-- `1` belongs to every Schur ring `A`. -/
theorem one_mem [Nontrivial F] (A : SchurRing F G) : (1 : MonoidAlgebra F G) ∈ A :=
  A.toSubalgebra.one_mem

/-- Every Schur ring is closed under addition. -/
theorem add_mem [Nontrivial F] (A : SchurRing F G) {α β : MonoidAlgebra F G}
    (hα : α ∈ A) (hβ : β ∈ A) : α + β ∈ A := A.toSubalgebra.add_mem hα hβ

/-- Every Schur ring is closed under negation. -/
theorem neg_mem [Nontrivial F] (A : SchurRing F G) {α : MonoidAlgebra F G} (hα : α ∈ A) :
    -α ∈ A := A.toSubalgebra.neg_mem hα

/-- Every Schur ring is closed under subtraction. -/
theorem sub_mem [Nontrivial F] (A : SchurRing F G) {α β : MonoidAlgebra F G}
    (hα : α ∈ A) (hβ : β ∈ A) : α - β ∈ A := A.toSubalgebra.sub_mem hα hβ

/-- Every Schur ring is closed under scalar multiplication by `F`. -/
theorem smul_mem [Nontrivial F] (A : SchurRing F G) (c : F) {α : MonoidAlgebra F G}
    (hα : α ∈ A) : c • α ∈ A := A.toSubalgebra.smul_mem hα c

/-- Every Schur ring is closed under multiplication. -/
theorem mul_mem [Nontrivial F] (A : SchurRing F G) {α β : MonoidAlgebra F G}
    (hα : α ∈ A) (hβ : β ∈ A) : α * β ∈ A := A.toSubalgebra.mul_mem hα hβ

/-- Every Schur ring is closed under the canonical involution `invMap`. -/
theorem invMap_mem [Nontrivial F] (A : SchurRing F G) {α : MonoidAlgebra F G} (hα : α ∈ A) :
    invMap α ∈ A := by
  rw [A.mem_iff_const_on_basicSets] at hα ⊢
  intro D hD x hx y hy
  simp only [coeff_invMap]
  exact hα (dual D) (A.dual_mem_basicSets D hD) x⁻¹ (by simpa using hx) y⁻¹ (by simpa using hy)

/-- Every Schur ring is closed under the Hadamard product. -/
theorem hadamard_mem [Nontrivial F] (A : SchurRing F G) {α β : MonoidAlgebra F G}
    (hα : α ∈ A) (hβ : β ∈ A) : hadamard α β ∈ A := by
  rw [A.mem_iff_const_on_basicSets] at hα hβ ⊢
  intro D hD x hx y hy
  simp only [coeff_hadamard, hα D hD x hx y hy, hβ D hD x hx y hy]

/-- Every Schur ring is closed under entrywise application of any `f : F → F` with `f 0 = 0`. -/
theorem applyFun_mem [Nontrivial F] (A : SchurRing F G) (f : F → F) (hf : f 0 = 0)
    {α : MonoidAlgebra F G} (hα : α ∈ A) : applyFun f hf α ∈ A := by
  rw [A.mem_iff_const_on_basicSets] at hα ⊢
  intro D hD x hx y hy
  simp only [coeff_applyFun, hα D hD x hx y hy]

/-! ### Structure constants -/

/-- The structure constant `\lambda_{D_1, D_2}^D \in F` of a Schur ring `A`, defined as the
common coefficient on `D` of `simpleQuantity F D₁ * simpleQuantity F D₂` when `D ∈ A.basicSets`,
and `0` otherwise. -/
@[expose]
noncomputable def structConst (A : SchurRing F G) (D₁ D₂ D : Finset G) : F :=
  @dite _ (D ∈ A.basicSets) (Classical.propDecidable _)
    (fun h ↦ (simpleQuantity F D₁ * simpleQuantity F D₂).coeff (A.nonempty_of_mem D h).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `SchurRing.structConst`. -/
theorem structConst_def (A : SchurRing F G) (D₁ D₂ D : Finset G) :
    A.structConst D₁ D₂ D =
      @dite _ (D ∈ A.basicSets) (Classical.propDecidable _)
        (fun h ↦ (simpleQuantity F D₁ * simpleQuantity F D₂).coeff (A.nonempty_of_mem D h).choose)
        (fun _ ↦ 0) := rfl

/-- Outside `A.basicSets`, `A.structConst D₁ D₂ D` is `0`. -/
theorem structConst_of_notMem (A : SchurRing F G) (D₁ D₂ : Finset G) {D : Finset G}
    (hD : D ∉ A.basicSets) : A.structConst D₁ D₂ D = 0 := by
  simp only [structConst, hD, ↓reduceDIte]

/-- For basic sets `D₁, D₂, D ∈ A.basicSets` and any `g ∈ D`, `A.structConst D₁ D₂ D` equals the
coefficient of `g` in `simpleQuantity F D₁ * simpleQuantity F D₂`. -/
theorem structConst_eq_coeff [Nontrivial F] (A : SchurRing F G) {D₁ D₂ D : Finset G}
    (hD₁ : D₁ ∈ A.basicSets) (hD₂ : D₂ ∈ A.basicSets) (hD : D ∈ A.basicSets)
    {g : G} (hg : g ∈ D) :
    A.structConst D₁ D₂ D = (simpleQuantity F D₁ * simpleQuantity F D₂).coeff g := by
  have hval : A.structConst D₁ D₂ D =
      (simpleQuantity F D₁ * simpleQuantity F D₂).coeff (A.nonempty_of_mem D hD).choose := by
    simp only [structConst, hD, ↓reduceDIte]
  rw [hval]
  have hprod : simpleQuantity F D₁ * simpleQuantity F D₂ ∈ A :=
    A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets hD₁)
      (A.simpleQuantity_mem_of_mem_basicSets hD₂)
  exact (A.mem_iff_const_on_basicSets.mp hprod) D hD _ (A.nonempty_of_mem D hD).choose_spec g hg

/-- Combinatorial formula for structure constants: for `D₁, D₂, D ∈ A.basicSets` and `g ∈ D`,
`A.structConst D₁ D₂ D` counts the pairs `(a, b) ∈ D₁ × D₂` with `a * b = g`, cast to `F`. -/
theorem structConst_eq_card [Nontrivial F] (A : SchurRing F G) [DecidableEq G] {D₁ D₂ D : Finset G}
    (hD₁ : D₁ ∈ A.basicSets) (hD₂ : D₂ ∈ A.basicSets) (hD : D ∈ A.basicSets)
    {g : G} (hg : g ∈ D) :
    A.structConst D₁ D₂ D = (((D₁ ×ˢ D₂).filter fun p ↦ p.1 * p.2 = g).card : F) := by
  rw [A.structConst_eq_coeff hD₁ hD₂ hD hg, simpleQuantity_mul_coeff]

/-- Expansion of the product of two basic simple quantities in terms of structure constants over
any finite set `S` of basic sets covering the support of the product. -/
theorem simpleQuantity_mul_eq_sum [Nontrivial F] (A : SchurRing F G) {D₁ D₂ : Finset G}
    (hD₁ : D₁ ∈ A.basicSets) (hD₂ : D₂ ∈ A.basicSets)
    {S : Finset (Finset G)} (hS : ∀ D ∈ S, D ∈ A.basicSets)
    (hsupp : ∀ g ∈ (simpleQuantity F D₁ * simpleQuantity F D₂).coeff.support,
      A.basicSet g ∈ S) :
    simpleQuantity F D₁ * simpleQuantity F D₂ =
      ∑ D ∈ S, A.structConst D₁ D₂ D • simpleQuantity F D := by
  classical
  ext g
  rw [MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, coeff_simpleQuantity,
    mul_ite, mul_one, mul_zero]
  by_cases hg : A.basicSet g ∈ S
  · rw [Finset.sum_eq_single (A.basicSet g)]
    · simp only [A.mem_basicSet_self g, ↓reduceIte]
      exact (A.structConst_eq_coeff hD₁ hD₂ (A.basicSet_mem g) (A.mem_basicSet_self g)).symm
    · intro D hDS hDne
      have hgD : g ∉ D := fun h ↦ hDne (A.basicSet_eq_of_mem (hS D hDS) h).symm
      simp only [hgD, ↓reduceIte]
    · exact fun hnot ↦ absurd hg hnot
  · rw [Finset.sum_eq_zero]
    · by_contra hne; exact hg (hsupp g (Finsupp.mem_support_iff.mpr hne))
    · intro D hDS
      have hgD : g ∉ D := fun h ↦ hg ((A.basicSet_eq_of_mem (hS D hDS) h) ▸ hDS)
      simp only [hgD, ↓reduceIte]

/-- Canonical finite-sum expansion of the product of two basic simple quantities over the basic
sets meeting its support. -/
theorem simpleQuantity_mul_eq_sum_support [Nontrivial F] (A : SchurRing F G) [DecidableEq G]
    {D₁ D₂ : Finset G} (hD₁ : D₁ ∈ A.basicSets) (hD₂ : D₂ ∈ A.basicSets) :
    simpleQuantity F D₁ * simpleQuantity F D₂ =
      ∑ D ∈ (simpleQuantity F D₁ * simpleQuantity F D₂).coeff.support.image A.basicSet,
        A.structConst D₁ D₂ D • simpleQuantity F D :=
  A.simpleQuantity_mul_eq_sum hD₁ hD₂
    (fun D hD ↦ by obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hD; exact A.basicSet_mem g)
    (fun g hg ↦ Finset.mem_image_of_mem A.basicSet hg)

/-- Expansion of the product of two basic simple quantities over all basic sets when
`A.basicSets` is finite. -/
theorem simpleQuantity_mul_eq_sum_basicSets [Nontrivial F] (A : SchurRing F G)
    (hfin : A.basicSets.Finite)
    {D₁ D₂ : Finset G} (hD₁ : D₁ ∈ A.basicSets) (hD₂ : D₂ ∈ A.basicSets) :
    simpleQuantity F D₁ * simpleQuantity F D₂ =
      ∑ D ∈ hfin.toFinset, A.structConst D₁ D₂ D • simpleQuantity F D :=
  A.simpleQuantity_mul_eq_sum hD₁ hD₂
    (fun _ hD ↦ hfin.mem_toFinset.mp hD) (fun g _ ↦ hfin.mem_toFinset.mpr (A.basicSet_mem g))

/-! ### `A`-sets -/

/-- A subset `S : Set G` is an **`A`-set** if it is a union of basic sets of `A`, equivalently
`A.basicSet g ⊆ S` for every `g ∈ S`. -/
@[expose]
def IsASet (A : SchurRing F G) (S : Set G) : Prop :=
  ∀ g ∈ S, (A.basicSet g : Set G) ⊆ S

/-- Definitional unfolding of `SchurRing.IsASet`. -/
theorem isASet_def (A : SchurRing F G) (S : Set G) :
    A.IsASet S = ∀ g ∈ S, (A.basicSet g : Set G) ⊆ S := rfl

/-- A subset `S : Set G` is an `A`-set iff it is the union of some subfamily of `A.basicSets`. -/
theorem isASet_iff_exists_biUnion (A : SchurRing F G) (S : Set G) :
    A.IsASet S ↔ ∃ T ⊆ A.basicSets, S = ⋃ D ∈ T, (D : Set G) := by
  constructor
  · intro hS
    refine ⟨{ D ∈ A.basicSets | (D : Set G) ⊆ S }, fun _ h ↦ h.1, ?_⟩
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, exists_prop]
    exact ⟨fun hg ↦ ⟨A.basicSet g, ⟨A.basicSet_mem g, hS g hg⟩, A.mem_basicSet_self g⟩,
      fun ⟨_, ⟨_, hsub⟩, hgD⟩ ↦ hsub hgD⟩
  · rintro ⟨T, hT, rfl⟩ g hg
    obtain ⟨D, hDT, hgD⟩ := Set.mem_iUnion₂.mp hg
    rw [A.basicSet_eq_of_mem (hT hDT) hgD]
    exact Set.subset_biUnion_of_mem hDT

/-- Every basic set `A.basicSet g` is an `A`-set. -/
theorem isASet_basicSet (A : SchurRing F G) (g : G) : A.IsASet (A.basicSet g : Set G) :=
  fun _ hh ↦ by rw [A.basicSet_eq_of_mem (A.basicSet_mem g) hh]

/-- Every basic set `D ∈ A.basicSets` is an `A`-set. -/
theorem isASet_of_mem_basicSets (A : SchurRing F G) {D : Finset G} (hD : D ∈ A.basicSets) :
    A.IsASet (D : Set G) := fun _ hg ↦ by rw [A.basicSet_eq_of_mem hD hg]

@[simp] theorem isASet_empty (A : SchurRing F G) : A.IsASet ∅ := fun _ h ↦ h.elim

@[simp] theorem isASet_univ (A : SchurRing F G) : A.IsASet Set.univ := fun _ _ _ _ ↦ trivial

/-- The union of two `A`-sets is an `A`-set. -/
theorem isASet_union (A : SchurRing F G) {S T : Set G} (hS : A.IsASet S) (hT : A.IsASet T) :
    A.IsASet (S ∪ T) := fun g hg ↦
  hg.elim (fun h ↦ (hS g h).trans Set.subset_union_left)
    (fun h ↦ (hT g h).trans Set.subset_union_right)

/-- An arbitrary union of `A`-sets is an `A`-set. -/
theorem isASet_iUnion (A : SchurRing F G) {ι : Sort*} {S : ι → Set G}
    (hS : ∀ i, A.IsASet (S i)) : A.IsASet (⋃ i, S i) := fun g hg ↦ by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
  exact (hS i g hi).trans (Set.subset_iUnion S i)

/-- The intersection of two `A`-sets is an `A`-set. -/
theorem isASet_inter (A : SchurRing F G) {S T : Set G} (hS : A.IsASet S) (hT : A.IsASet T) :
    A.IsASet (S ∩ T) := fun g ⟨hgS, hgT⟩ ↦ Set.subset_inter (hS g hgS) (hT g hgT)

/-- The complement of an `A`-set is an `A`-set. -/
theorem isASet_compl (A : SchurRing F G) {S : Set G} (hS : A.IsASet S) :
    A.IsASet Sᶜ := fun _ hg x hx hxS ↦ hg (hS x hxS (A.mem_basicSet_comm.mp hx))

/-- The set difference of two `A`-sets is an `A`-set. -/
theorem isASet_sdiff (A : SchurRing F G) {S T : Set G} (hS : A.IsASet S) (hT : A.IsASet T) :
    A.IsASet (S \ T) := A.isASet_inter hS (A.isASet_compl hT)

/-- The pointwise inverse `S⁻¹` of an `A`-set is an `A`-set. -/
theorem isASet_dual (A : SchurRing F G) {S : Set G} (hS : A.IsASet S) :
    A.IsASet S⁻¹ := fun g hg x hx ↦ by
  rw [Set.mem_inv] at hg ⊢
  exact hS g⁻¹ hg (by rw [A.basicSet_inv]; simpa using hx)

/-- A finite subset `D : Finset G` is an `A`-set iff its simple quantity belongs to `A`. -/
theorem isASet_finset_iff_simpleQuantity_mem [Nontrivial F] (A : SchurRing F G) (D : Finset G) :
    A.IsASet (D : Set G) ↔ simpleQuantity F D ∈ A := by
  classical
  rw [A.mem_iff_coeff_eq_basicSet]
  constructor
  · intro hD g h hh
    simp only [coeff_simpleQuantity]
    have hiff : h ∈ D ↔ g ∈ D :=
      ⟨fun hhD ↦ hD h hhD (A.mem_basicSet_comm.mp hh), fun hgD ↦ hD g hgD hh⟩
    simp [hiff]
  · intro hmem g hg x hx
    have hcoeff := hmem g x hx
    rw [coeff_simpleQuantity_of_mem hg] at hcoeff
    by_contra hxD; rw [coeff_simpleQuantity_of_notMem hxD] at hcoeff; exact zero_ne_one hcoeff

/-- Minimality of basic sets: any nonempty finite `A`-set contained in `A.basicSet g` equals
`A.basicSet g`. -/
theorem basicSet_eq_of_isASet_of_subset (A : SchurRing F G) {D : Finset G} {g : G}
    (hD : A.IsASet (D : Set G)) (hne : D.Nonempty) (hsub : D ⊆ A.basicSet g) :
    A.basicSet g = D := by
  obtain ⟨x, hx⟩ := hne
  have heq : A.basicSet x = A.basicSet g := A.basicSet_eq_of_mem (A.basicSet_mem g) (hsub hx)
  exact Finset.Subset.antisymm (heq ▸ Finset.coe_subset.mp (hD x hx)) hsub

/-- If the singleton `{g}` is an `A`-set, then `{g}` is a basic set of `A`. -/
theorem singleton_mem_basicSets_of_isASet (A : SchurRing F G) {g : G}
    (hg : A.IsASet ({g} : Set G)) : ({g} : Finset G) ∈ A.basicSets := by
  have h : A.basicSet g = {g} :=
    A.basicSet_eq_of_isASet_of_subset (by simpa using hg) (Finset.singleton_nonempty g)
      (Finset.singleton_subset_iff.mpr (A.mem_basicSet_self g))
  rw [← h]; exact A.basicSet_mem g

/-! ### `A`-subgroups and restriction -/

/-- A subgroup `H : Subgroup G` is an **`A`-subgroup** if its underlying set is an `A`-set. -/
@[expose]
def IsASubgroup (A : SchurRing F G) (H : Subgroup G) : Prop := A.IsASet (H : Set G)

/-- Definitional unfolding of `SchurRing.IsASubgroup`. -/
theorem isASubgroup_def (A : SchurRing F G) (H : Subgroup G) :
    A.IsASubgroup H = A.IsASet (H : Set G) := rfl

@[simp] theorem isASubgroup_bot (A : SchurRing F G) : A.IsASubgroup ⊥ := by
  intro g hg; have hg1 : g = 1 := Subgroup.mem_bot.mp hg; subst hg1; simp

@[simp] theorem isASubgroup_top (A : SchurRing F G) : A.IsASubgroup ⊤ := by
  rw [isASubgroup_def, Subgroup.coe_top]; exact A.isASet_univ

/-- The intersection of two `A`-subgroups is an `A`-subgroup. -/
theorem isASubgroup_inf (A : SchurRing F G) {H K : Subgroup G}
    (hH : A.IsASubgroup H) (hK : A.IsASubgroup K) : A.IsASubgroup (H ⊓ K) := by
  rw [isASubgroup_def, Subgroup.coe_inf]; exact A.isASet_inter hH hK

/-- A subgroup `H` is an `A`-subgroup iff every basic set meeting `H` is contained in `H`. -/
theorem isASubgroup_iff_forall_mem_basicSets (A : SchurRing F G) (H : Subgroup G) :
    A.IsASubgroup H ↔ ∀ D ∈ A.basicSets, (∃ g ∈ D, g ∈ H) → (D : Set G) ⊆ H :=
  ⟨fun hH D hD ⟨g, hgD, hgH⟩ ↦ by rw [← A.basicSet_eq_of_mem hD hgD]; exact hH g hgH,
    fun h g hg ↦ h (A.basicSet g) (A.basicSet_mem g) ⟨g, A.mem_basicSet_self g, hg⟩⟩

private lemma mapDomain_simpleQuantity {K X Y : Type*} [Semiring K]
    (e : X ↪ Y) (D : Finset X) :
    MonoidAlgebra.mapDomain e (simpleQuantity K D) = simpleQuantity K (D.map e) := by
  classical
  rw [simpleQuantity_def, simpleQuantity_def, Finset.sum_map]
  exact Finset.induction_on D (by simp) fun a s has ih ↦ by
    rw [Finset.sum_insert has, Finset.sum_insert has, MonoidAlgebra.mapDomain_add,
      MonoidAlgebra.mapDomain_single, ih]

private lemma restrict_basicSets_pairwiseDisjoint (A : SchurRing F G) (H : Subgroup G) :
    ({ D : Finset H | D.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ A.basicSets }).PairwiseDisjoint
      (fun D ↦ (D : Set H)) := fun D₁ h₁ D₂ h₂ hne ↦ by
  have hmap_ne : D₁.map ⟨Subtype.val, Subtype.val_injective⟩ ≠
      D₂.map ⟨Subtype.val, Subtype.val_injective⟩ := fun heq ↦ hne (Finset.map_injective _ heq)
  exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp (A.pairwiseDisjoint h₁ h₂ hmap_ne)
      (Finset.mem_map.mpr ⟨x, hx₁, rfl⟩) (Finset.mem_map.mpr ⟨x, hx₂, rfl⟩)

private lemma restrict_basicSets_exists (A : SchurRing F G) {H : Subgroup G}
    (hH : A.IsASubgroup H) (h : H) :
    ∃ D ∈ ({ D : Finset H | D.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ A.basicSets }),
      h ∈ D := by
  refine ⟨(A.basicSet h.val).preimage (Subtype.val : H → G) Subtype.val_injective.injOn, ?_,
    Finset.mem_preimage.mpr (A.mem_basicSet_self h.val)⟩
  have hmap : ((A.basicSet h.val).preimage (Subtype.val : H → G) Subtype.val_injective.injOn).map
      ⟨Subtype.val, Subtype.val_injective⟩ = A.basicSet h.val := by
    ext g
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hH h.val h.property hg⟩, hg, rfl⟩⟩
  simpa only [Set.mem_ofPred_eq, hmap] using A.basicSet_mem h.val

/-- The restriction of a Schur ring `A` to an `A`-subgroup `H`, whose basic sets are the finite
subsets of `H` whose image in `G` is a basic set of `A`. -/
def restrict [Nontrivial F] (A : SchurRing F G) {H : Subgroup G} (hH : A.IsASubgroup H) :
    SchurRing F H where
  basicSets := { D : Finset H | D.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ A.basicSets }
  nonempty_of_mem _ hD := Finset.map_nonempty.mp (A.nonempty_of_mem _ hD)
  pairwiseDisjoint := by exact restrict_basicSets_pairwiseDisjoint A H
  exists_mem_basicSets := by exact restrict_basicSets_exists A hH
  one_mem_basicSets := by simpa [Set.mem_ofPred_eq] using A.one_mem_basicSets
  dual_mem_basicSets D hD := by
    have hmap : (dual D).map ⟨Subtype.val, Subtype.val_injective⟩ =
        dual (D.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext g
      simp only [Finset.mem_map, mem_dual, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ ⟨x⁻¹, hx, by rw [Subgroup.coe_inv, hxg]⟩,
        fun ⟨x, hx, hxg⟩ ↦ ⟨x⁻¹, by simpa using hx, by rw [Subgroup.coe_inv, hxg, inv_inv]⟩⟩
    simpa only [Set.mem_ofPred_eq, hmap] using A.dual_mem_basicSets _ hD
  mul_mem_span D₁ hD₁ D₂ hD₂ := by
    rw [mem_span_simpleQuantity_iff_const _
      (fun _ hD ↦ Finset.map_nonempty.mp (A.nonempty_of_mem _ hD))
      (restrict_basicSets_pairwiseDisjoint A H) (restrict_basicSets_exists A hH)]
    intro D hD x hx y hy
    have hprod : MonoidAlgebra.mapDomain H.subtype (simpleQuantity F D₁ * simpleQuantity F D₂) ∈
        A := by
      rw [MonoidAlgebra.mapDomain_mul H.subtype]
      have h1 := mapDomain_simpleQuantity (K := F) ⟨Subtype.val, Subtype.val_injective⟩ D₁
      have h2 := mapDomain_simpleQuantity (K := F) ⟨Subtype.val, Subtype.val_injective⟩ D₂
      exact h1 ▸ h2 ▸ A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets hD₁)
        (A.simpleQuantity_mem_of_mem_basicSets hD₂)
    have hconst := A.mem_iff_const_on_basicSets.mp hprod _ hD
      x.val (Finset.mem_map.mpr ⟨x, hx, rfl⟩) y.val (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
    simpa only [MonoidAlgebra.coeff_mapDomain, Subgroup.coe_subtype,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using hconst

@[simp] theorem mem_restrict_basicSets [Nontrivial F] (A : SchurRing F G) {H : Subgroup G}
    (hH : A.IsASubgroup H) (D : Finset H) :
    D ∈ (A.restrict hH).basicSets ↔
      D.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ A.basicSets := Iff.rfl

/-- Mapping a basic set of `A.restrict hH` into `G` recovers the corresponding basic set of `A`. -/
theorem restrict_basicSet [Nontrivial F] (A : SchurRing F G) {H : Subgroup G}
    (hH : A.IsASubgroup H) (h : H) :
    ((A.restrict hH).basicSet h).map ⟨Subtype.val, Subtype.val_injective⟩ = A.basicSet h.val :=
  (A.basicSet_eq_of_mem ((A.mem_restrict_basicSets hH _).mp ((A.restrict hH).basicSet_mem h))
    (Finset.mem_map.mpr ⟨h, (A.restrict hH).mem_basicSet_self h, rfl⟩)).symm

/-- An element of `MonoidAlgebra F H` belongs to `A.restrict hH` if and only if its image in
`MonoidAlgebra F G` under `Subtype.val` belongs to `A`. -/
theorem mem_restrict_iff [Nontrivial F] (A : SchurRing F G) {H : Subgroup G} (hH : A.IsASubgroup H)
    (β : MonoidAlgebra F H) :
    β ∈ A.restrict hH ↔ MonoidAlgebra.mapDomain (Subtype.val : H → G) β ∈ A := by
  constructor
  · intro hβ; rw [A.mem_iff_const_on_basicSets]; intro D hD x hx y hy
    by_cases hxH : x ∈ H
    · have hyH : y ∈ H := hH x hxH ((A.basicSet_eq_of_mem hD hx).symm ▸ hy)
      let x' : H := ⟨x, hxH⟩; let y' : H := ⟨y, hyH⟩
      have hy'_mem : y' ∈ (A.restrict hH).basicSet x' := by
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (show y'.val ∈ ((A.restrict hH).basicSet x').map
            ⟨Subtype.val, Subtype.val_injective⟩ by
          rw [A.restrict_basicSet hH x', A.basicSet_eq_of_mem hD hx]; exact hy)
        rwa [← Subtype.ext hzy]
      have hcoeff := (A.restrict hH).mem_iff_coeff_eq_basicSet.mp hβ x' y' hy'_mem
      change (MonoidAlgebra.mapDomain (Subtype.val : H → G) β).coeff x'.val =
        (MonoidAlgebra.mapDomain (Subtype.val : H → G) β).coeff y'.val
      simpa only [MonoidAlgebra.coeff_mapDomain,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using hcoeff.symm
    · have hyH : y ∉ H := fun hyH ↦ hxH (hH y hyH ((A.basicSet_eq_of_mem hD hy).symm ▸ hx))
      have h0 : ∀ z ∉ H, (MonoidAlgebra.mapDomain (Subtype.val : H → G) β).coeff z = 0 :=
        fun z hz ↦ by
          rw [MonoidAlgebra.coeff_mapDomain]
          exact Finsupp.mapDomain_of_notMem_range β.coeff z (by simpa using hz)
      rw [h0 x hxH, h0 y hyH]
  · intro hβ; rw [(A.restrict hH).mem_iff_coeff_eq_basicSet]; intro x y hy
    have hy' : y.val ∈ A.basicSet x.val := by
      rw [← A.restrict_basicSet hH x]; exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
    have hcoeff := A.mem_iff_coeff_eq_basicSet.mp hβ x.val y.val hy'
    simpa only [MonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using hcoeff

end Basic

end SchurRing

end Algebra
