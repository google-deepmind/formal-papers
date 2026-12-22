module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Translational Tilings and the Periodic Tiling Conjecture

This module develops lattice-periodic subsets and functions on commutative groups, finite
translational multi-tilings and monotilings, canonical `Prop` formulations of the Periodic Tiling
Conjecture and its bounded integer convolution variant, finite-group base cases, isomorphism
invariance, and concrete positive and negative tiling witnesses on $\mathbb{Z}$ and
$\mathbb{Z}/3\mathbb{Z}$. All declarations in this module hold under standard Lean axioms.

## Main declarations

* `AddCommGroup.IsLatticePeriodicFun`, `AddCommGroup.IsLatticePeriodicSet`: invariance of functions
  and subsets on an additive commutative group $G$ under a finite-index subgroup
  $\Gamma \le G$, together with finite-range and uniform integer-bound lemmas and algebraic,
  Boolean, coset, and isomorphism closure properties.
* `AddCommGroup.IsTranslationalMultiTiling`, `AddCommGroup.IsTranslationalTiling`: level-$k$
  translational multi-tilings and level-$1$ monotilings of $G$ by a finite tile $F \subseteq G$
  and translation set $A \subseteq G$, with `Finset.filter`, indicator-convolution,
  unique-factorization, and `AddSubgroup.IsComplement` characterizations, plus Lagrange cardinality
  divisibility on finite groups.
* `AddCommGroup.PeriodicTilingConjectureFor`, `AddCommGroup.PeriodicTilingConjecture`,
  `AddCommGroup.IntegerPeriodicTilingConjectureFor`: canonical `Prop` definitions of the Periodic
  Tiling Conjecture for a group $G$, for all finitely generated abelian groups, and for bounded
  integer convolution equations $f * a = g$.
* `AddCommGroup.periodicTilingConjectureFor_of_finite`,
  `AddCommGroup.integerPeriodicTilingConjectureFor_of_finite`,
  `AddEquiv.periodicTilingConjectureFor_iff`, `AddEquiv.integerPeriodicTilingConjectureFor_iff`:
  unconditional truth on finite abelian groups and invariance under additive group isomorphisms.
* `AddCommGroup.isLatticePeriodicSet_and_isTranslationalTiling_pair_int`,
  `AddCommGroup.not_exists_isTranslationalTiling_pair_zmod_three`: periodic tiling of $\mathbb{Z}$
  by $\{0, 1\}$ along $2\mathbb{Z}$ and non-tilability of $\mathbb{Z}/3\mathbb{Z}$ by $\{0, 2\}$.

## Formalization notes

None.

## References

* Rachel Greenfeld, Terence Tao, *Some variants of the periodic tiling conjecture*,
  arXiv:2505.06757 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace AddCommGroup

/-- A function $g : G \to \alpha$ on an additive commutative group $G$ is *lattice-periodic* if it
is shift-invariant under some finite-index additive subgroup $\Gamma \le G$. -/
def IsLatticePeriodicFun (G : Type*) {α : Type*} [AddCommGroup G] (g : G → α) : Prop :=
  ∃ Γ : AddSubgroup G, Γ.FiniteIndex ∧ ∀ x : G, ∀ γ ∈ Γ, g (x + γ) = g x

lemma isLatticePeriodicFun_def (G : Type*) {α : Type*} [AddCommGroup G] (g : G → α) :
    IsLatticePeriodicFun G g =
      (∃ Γ : AddSubgroup G, Γ.FiniteIndex ∧ ∀ x : G, ∀ γ ∈ Γ, g (x + γ) = g x) := by
  rfl

/-- Every constant function on $G$ is lattice-periodic with period $\top$. -/
theorem isLatticePeriodicFun_const (G : Type*) {α : Type*} [AddCommGroup G] (c : α) :
    IsLatticePeriodicFun G (fun _ : G ↦ c) :=
  ⟨⊤, inferInstance, fun _ _ _ ↦ rfl⟩

/-- A subset $A \subseteq G$ of an additive commutative group is *lattice-periodic* if it is
invariant under translation by some finite-index additive subgroup $\Gamma \le G$. -/
def IsLatticePeriodicSet (G : Type*) [AddCommGroup G] (A : Set G) : Prop :=
  ∃ Γ : AddSubgroup G, Γ.FiniteIndex ∧ ∀ x : G, ∀ γ ∈ Γ, x + γ ∈ A ↔ x ∈ A

lemma isLatticePeriodicSet_def (G : Type*) [AddCommGroup G] (A : Set G) :
    IsLatticePeriodicSet G A =
      (∃ Γ : AddSubgroup G, Γ.FiniteIndex ∧ ∀ x : G, ∀ γ ∈ Γ, x + γ ∈ A ↔ x ∈ A) := by
  rfl

/-- The empty subset of $G$ is lattice-periodic. -/
theorem isLatticePeriodicSet_empty (G : Type*) [AddCommGroup G] :
    IsLatticePeriodicSet G (∅ : Set G) :=
  ⟨⊤, inferInstance, by simp⟩

/-- The whole group $G$ is lattice-periodic. -/
theorem isLatticePeriodicSet_univ (G : Type*) [AddCommGroup G] :
    IsLatticePeriodicSet G (Set.univ : Set G) :=
  ⟨⊤, inferInstance, by simp⟩

section PeriodicAPI

variable {G G' α β : Type*} [AddCommGroup G] [AddCommGroup G']

@[simp, grind =]
lemma isLatticePeriodicFun_iff {g : G → α} :
    IsLatticePeriodicFun G g ↔
      ∃ Γ : AddSubgroup G, Γ.FiniteIndex ∧ ∀ x : G, ∀ γ ∈ Γ, g (x + γ) = g x := by
  rfl

/-- Post-composition preserves lattice periodicity. -/
theorem IsLatticePeriodicFun.comp {g : G → α} (hg : IsLatticePeriodicFun G g) (φ : α → β) :
    IsLatticePeriodicFun G (φ ∘ g) := by
  rcases hg with ⟨Γ, hΓ, hper⟩
  exact ⟨Γ, hΓ, fun x γ hγ ↦ congrArg φ (hper x γ hγ)⟩

/-- On a finite additive commutative group, every function is lattice-periodic with period
$\bot$. -/
theorem isLatticePeriodicFun_of_finite [Finite G] (g : G → α) : IsLatticePeriodicFun G g :=
  ⟨⊥, AddSubgroup.finiteIndex_bot_iff.mpr ‹Finite G›, by simp⟩

/-- Precomposition with an additive equivalence preserves lattice periodicity. -/
theorem IsLatticePeriodicFun.comp_addEquiv {g : G' → α} (hg : IsLatticePeriodicFun G' g)
    (e : G ≃+ G') : IsLatticePeriodicFun G (g ∘ e) := by
  rcases hg with ⟨Γ', hΓ', hper⟩
  let Γ : AddSubgroup G := Γ'.comap e.toAddMonoidHom
  refine ⟨Γ, ?_, fun x γ hγ ↦ ?_⟩
  · have : Finite (G' ⧸ Γ') := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ'
    let φ : G ⧸ Γ →+ G' ⧸ Γ' :=
      QuotientAddGroup.lift Γ ((QuotientAddGroup.mk' Γ').comp e.toAddMonoidHom)
        (fun x hx ↦ (QuotientAddGroup.eq_zero_iff (e x)).mpr hx)
    have hφ : Function.Injective φ := by
      intro q₁ q₂ hq
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      rw [QuotientAddGroup.eq]
      have hxy : QuotientAddGroup.mk' Γ' (e x) = QuotientAddGroup.mk' Γ' (e y) := hq
      have hmem : -(e x) + e y ∈ Γ' := QuotientAddGroup.eq.mp hxy
      change e (-x + y) ∈ Γ'
      simpa [map_add, map_neg] using hmem
    have : Finite (G ⧸ Γ) := Finite.of_injective φ hφ
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · simpa [map_add] using hper (e x) (e γ) hγ

/-- Every lattice-periodic function on an additive commutative group has finite range. -/
theorem IsLatticePeriodicFun.finite_range {g : G → α} (hg : IsLatticePeriodicFun G g) :
    (Set.range g).Finite := by
  rcases hg with ⟨Γ, hΓ, hper⟩
  have : Finite (G ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ
  let gbar : G ⧸ Γ → α :=
    Quotient.lift g fun a b hab ↦ by
      have hmem : -a + b ∈ Γ := QuotientAddGroup.leftRel_apply.mp hab
      have hba : a + (-a + b) = b := by abel
      calc
        g a = g (a + (-a + b)) := (hper a (-a + b) hmem).symm
        _ = g b := by rw [hba]
  refine (Set.finite_range gbar).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨QuotientAddGroup.mk x, rfl⟩

/-- Every lattice-periodic integer-valued function is uniformly bounded in absolute value. -/
theorem IsLatticePeriodicFun.exists_natAbs_bound {g : G → ℤ} (hg : IsLatticePeriodicFun G g) :
    ∃ M : ℕ, ∀ x : G, (g x).natAbs ≤ M := by
  obtain ⟨M, hM⟩ := (hg.comp Int.natAbs).finite_range.bddAbove
  exact ⟨M, fun x ↦ hM ⟨x, rfl⟩⟩

private lemma IsLatticePeriodicFun.map₂ {γ : Type*} (op : α → β → γ)
    {g₁ : G → α} {g₂ : G → β} (h₁ : IsLatticePeriodicFun G g₁)
    (h₂ : IsLatticePeriodicFun G g₂) :
    IsLatticePeriodicFun G (fun x ↦ op (g₁ x) (g₂ x)) := by
  rcases h₁ with ⟨Γ₁, hΓ₁, hper₁⟩
  rcases h₂ with ⟨Γ₂, hΓ₂, hper₂⟩
  refine ⟨Γ₁ ⊓ Γ₂, inferInstance, fun x v hv ↦ ?_⟩
  dsimp only
  rw [hper₁ x v hv.1, hper₂ x v hv.2]

/-- Pointwise sum of lattice-periodic functions is lattice-periodic. -/
theorem IsLatticePeriodicFun.add [Add α] {g₁ g₂ : G → α}
    (h₁ : IsLatticePeriodicFun G g₁) (h₂ : IsLatticePeriodicFun G g₂) :
    IsLatticePeriodicFun G (g₁ + g₂) :=
  h₁.map₂ (· + ·) h₂

/-- Pointwise negation of a lattice-periodic function is lattice-periodic. -/
theorem IsLatticePeriodicFun.neg [Neg α] {g : G → α} (hg : IsLatticePeriodicFun G g) :
    IsLatticePeriodicFun G (-g) :=
  hg.comp Neg.neg

/-- Pointwise difference of lattice-periodic functions is lattice-periodic. -/
theorem IsLatticePeriodicFun.sub [Sub α] {g₁ g₂ : G → α}
    (h₁ : IsLatticePeriodicFun G g₁) (h₂ : IsLatticePeriodicFun G g₂) :
    IsLatticePeriodicFun G (g₁ - g₂) :=
  h₁.map₂ (· - ·) h₂

/-- Pointwise product of lattice-periodic functions is lattice-periodic. -/
theorem IsLatticePeriodicFun.mul [Mul α] {g₁ g₂ : G → α}
    (h₁ : IsLatticePeriodicFun G g₁) (h₂ : IsLatticePeriodicFun G g₂) :
    IsLatticePeriodicFun G (g₁ * g₂) :=
  h₁.map₂ (· * ·) h₂

/-- Translating the argument of a lattice-periodic function preserves lattice periodicity. -/
theorem IsLatticePeriodicFun.shift {g : G → α} (hg : IsLatticePeriodicFun G g) (h : G) :
    IsLatticePeriodicFun G (fun x ↦ g (x + h)) := by
  rcases hg with ⟨Γ, hΓ, hper⟩
  refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
  dsimp only
  have hcomm : x + γ + h = x + h + γ := by abel
  rw [hcomm, hper (x + h) γ hγ]

@[simp, grind =]
lemma isLatticePeriodicSet_iff {A : Set G} :
    IsLatticePeriodicSet G A ↔
      ∃ Γ : AddSubgroup G, Γ.FiniteIndex ∧ ∀ x : G, ∀ γ ∈ Γ, x + γ ∈ A ↔ x ∈ A := by
  rfl

/-- A subset $A \subseteq G$ is lattice-periodic if and only if its membership predicate is a
lattice-periodic `Prop`-valued function. -/
theorem isLatticePeriodicSet_iff_isLatticePeriodicFun_prop {A : Set G} :
    IsLatticePeriodicSet G A ↔ IsLatticePeriodicFun G (fun x ↦ x ∈ A) := by
  simp only [isLatticePeriodicSet_iff, isLatticePeriodicFun_iff, eq_iff_iff]

/-- A subset $A \subseteq G$ is lattice-periodic if and only if its integer $\{0, 1\}$-indicator
function is lattice-periodic. -/
theorem isLatticePeriodicSet_iff_isLatticePeriodicFun_indicator {A : Set G} :
    IsLatticePeriodicSet G A ↔
      IsLatticePeriodicFun G (Set.indicator A fun _ ↦ (1 : ℤ)) := by
  classical
  constructor
  · rintro ⟨Γ, hΓ, hper⟩
    refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
    by_cases hx : x ∈ A
    · have hxγ : x + γ ∈ A := (hper x γ hγ).mpr hx
      simp [hx, hxγ]
    · have hxγ : x + γ ∉ A := mt (hper x γ hγ).mp hx
      simp [hx, hxγ]
  · rintro ⟨Γ, hΓ, hper⟩
    refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
    have hval := hper x γ hγ
    by_cases hx : x ∈ A <;> by_cases hxγ : x + γ ∈ A <;> simp_all

/-- Complements preserve lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.compl {A : Set G} (hA : IsLatticePeriodicSet G A) :
    IsLatticePeriodicSet G Aᶜ := by
  rw [isLatticePeriodicSet_iff_isLatticePeriodicFun_prop] at hA ⊢
  exact hA.comp Not

/-- Binary intersections preserve lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.inter {A B : Set G}
    (hA : IsLatticePeriodicSet G A) (hB : IsLatticePeriodicSet G B) :
    IsLatticePeriodicSet G (A ∩ B) := by
  rw [isLatticePeriodicSet_iff_isLatticePeriodicFun_prop] at hA hB ⊢
  exact hA.map₂ And hB

/-- Binary unions preserve lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.union {A B : Set G}
    (hA : IsLatticePeriodicSet G A) (hB : IsLatticePeriodicSet G B) :
    IsLatticePeriodicSet G (A ∪ B) := by
  rw [isLatticePeriodicSet_iff_isLatticePeriodicFun_prop] at hA hB ⊢
  exact hA.map₂ Or hB

/-- Finite indexed intersections preserve lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.biInter {ι : Type*} {s : Finset ι} {A : ι → Set G}
    (hA : ∀ i ∈ s, IsLatticePeriodicSet G (A i)) :
    IsLatticePeriodicSet G (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLatticePeriodicSet_univ G
  | insert a s _ ih =>
      have hins : (⋂ i ∈ insert a s, A i) = A a ∩ ⋂ i ∈ s, A i := by ext; simp
      rw [hins]
      exact (hA a (Finset.mem_insert_self a s)).inter
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Finite indexed unions preserve lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.biUnion {ι : Type*} {s : Finset ι} {A : ι → Set G}
    (hA : ∀ i ∈ s, IsLatticePeriodicSet G (A i)) :
    IsLatticePeriodicSet G (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLatticePeriodicSet_empty G
  | insert a s _ ih =>
      have hins : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext; simp
      rw [hins]
      exact (hA a (Finset.mem_insert_self a s)).union
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Translating a lattice-periodic subset by a group element preserves lattice periodicity. -/
theorem IsLatticePeriodicSet.vadd {A : Set G} (hA : IsLatticePeriodicSet G A) (t : G) :
    IsLatticePeriodicSet G (t +ᵥ A) := by
  rcases hA with ⟨Γ, hΓ, hper⟩
  refine ⟨Γ, hΓ, fun x γ hγ ↦ ?_⟩
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have hcomm : -t + (x + γ) = -t + x + γ := by abel
  rw [hcomm, hper (-t + x) γ hγ]

/-- Preimage under an additive equivalence preserves lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.preimage_addEquiv {B : Set G'}
    (hB : IsLatticePeriodicSet G' B) (e : G ≃+ G') :
    IsLatticePeriodicSet G (e ⁻¹' B) := by
  rw [isLatticePeriodicSet_iff_isLatticePeriodicFun_prop] at hB ⊢
  exact hB.comp_addEquiv e

/-- Direct image under an additive equivalence preserves lattice periodicity of subsets. -/
theorem IsLatticePeriodicSet.image_addEquiv {A : Set G}
    (hA : IsLatticePeriodicSet G A) (e : G ≃+ G') :
    IsLatticePeriodicSet G' (e '' A) := by
  have heq : e '' A = e.symm ⁻¹' A := e.toEquiv.image_eq_preimage_symm A
  rw [heq]
  exact hA.preimage_addEquiv e.symm

/-- Every subset of a finite additive commutative group is lattice-periodic. -/
theorem isLatticePeriodicSet_of_finite [Finite G] (A : Set G) : IsLatticePeriodicSet G A := by
  rw [isLatticePeriodicSet_iff_isLatticePeriodicFun_prop]
  exact isLatticePeriodicFun_of_finite _

end PeriodicAPI

/-- A finite subset $F \subseteq G$ and translation set $A \subseteq G$ form a *level-$k$
translational multi-tiling* of $G$ if every $x \in G$ lies in $y + A$ for exactly $k$ elements
$y \in F$. -/
def IsTranslationalMultiTiling (G : Type*) [AddCommGroup G]
    (k : ℕ) (F : Finset G) (A : Set G) : Prop :=
  ∀ x : G, ({y ∈ (F : Set G) | x - y ∈ A}).ncard = k

lemma isTranslationalMultiTiling_def (G : Type*) [AddCommGroup G]
    (k : ℕ) (F : Finset G) (A : Set G) :
    IsTranslationalMultiTiling G k F A =
      (∀ x : G, ({y ∈ (F : Set G) | x - y ∈ A}).ncard = k) := by
  rfl

/-- A finite subset $F \subseteq G$ and translation set $A \subseteq G$ form a *translational
tiling* (monotiling, level $1$) of $G$ if every $x \in G$ lies in $y + A$ for a unique
$y \in F$. -/
def IsTranslationalTiling (G : Type*) [AddCommGroup G] (F : Finset G) (A : Set G) : Prop :=
  IsTranslationalMultiTiling G 1 F A

lemma isTranslationalTiling_def (G : Type*) [AddCommGroup G] (F : Finset G) (A : Set G) :
    IsTranslationalTiling G F A = IsTranslationalMultiTiling G 1 F A := by
  rfl

section TilingAPI

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

@[simp, grind =]
lemma isTranslationalMultiTiling_iff {k : ℕ} {F : Finset G} {A : Set G} :
    IsTranslationalMultiTiling G k F A ↔
      ∀ x : G, ({y ∈ (F : Set G) | x - y ∈ A}).ncard = k := by
  rfl

lemma isTranslationalTiling_iff_isTranslationalMultiTiling {F : Finset G} {A : Set G} :
    IsTranslationalTiling G F A ↔ IsTranslationalMultiTiling G 1 F A := by
  rfl

@[simp, grind =]
lemma isTranslationalTiling_iff {F : Finset G} {A : Set G} :
    IsTranslationalTiling G F A ↔
      ∀ x : G, ({y ∈ (F : Set G) | x - y ∈ A}).ncard = 1 :=
  isTranslationalMultiTiling_iff

private lemma ncard_sep_eq_card_filter (F : Finset G) (A : Set G) [DecidablePred (· ∈ A)]
    (x : G) :
    ({y ∈ (F : Set G) | x - y ∈ A}).ncard = (F.filter fun y ↦ x - y ∈ A).card := by
  have hcoe : ((F.filter fun y ↦ x - y ∈ A : Finset G) : Set G) =
      {y ∈ (F : Set G) | x - y ∈ A} := by
    ext y
    simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- `Finset.filter` characterization of a level-$k$ translational multi-tiling. -/
theorem isTranslationalMultiTiling_iff_card_filter {k : ℕ} {F : Finset G} {A : Set G}
    [DecidablePred (· ∈ A)] :
    IsTranslationalMultiTiling G k F A ↔
      ∀ x : G, (F.filter fun y ↦ x - y ∈ A).card = k := by
  simp only [isTranslationalMultiTiling_iff, ncard_sep_eq_card_filter]

/-- `Finset.filter` characterization of a translational monotiling. -/
theorem isTranslationalTiling_iff_card_filter {F : Finset G} {A : Set G}
    [DecidablePred (· ∈ A)] :
    IsTranslationalTiling G F A ↔
      ∀ x : G, (F.filter fun y ↦ x - y ∈ A).card = 1 := by
  simp only [isTranslationalTiling_iff, ncard_sep_eq_card_filter]

/-- Indicator-convolution characterization of a level-$k$ translational multi-tiling:
$\sum_{y \in F} \mathbf{1}_A(x - y) = k$ in $\mathbb{Z}$ for all $x \in G$. -/
theorem isTranslationalMultiTiling_iff_sum_indicator {k : ℕ} {F : Finset G} {A : Set G} :
    IsTranslationalMultiTiling G k F A ↔
      ∀ x : G, (∑ y ∈ F, A.indicator (1 : G → ℤ) (x - y)) = (k : ℤ) := by
  classical
  rw [isTranslationalMultiTiling_iff_card_filter]
  refine forall_congr' fun x ↦ ?_
  have hsum : (∑ y ∈ F, A.indicator (1 : G → ℤ) (x - y)) =
      ((F.filter fun y ↦ x - y ∈ A).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : x - y ∈ A <;> simp [hy]
  rw [hsum, Nat.cast_inj]

/-- Indicator-convolution characterization of a translational monotiling:
$\sum_{y \in F} \mathbf{1}_A(x - y) = 1$ in $\mathbb{Z}$ for all $x \in G$. -/
theorem isTranslationalTiling_iff_sum_indicator {F : Finset G} {A : Set G} :
    IsTranslationalTiling G F A ↔
      ∀ x : G, (∑ y ∈ F, A.indicator (1 : G → ℤ) (x - y)) = 1 := by
  simpa using isTranslationalMultiTiling_iff_sum_indicator (G := G) (k := 1) (F := F) (A := A)

/-- Unique-factorization characterization of a translational monotiling: every $x \in G$ decomposes
uniquely as $y + a$ with $y \in F$ and $a \in A$. -/
theorem isTranslationalTiling_iff_existsUnique {F : Finset G} {A : Set G} :
    IsTranslationalTiling G F A ↔
      ∀ x : G, ∃! p : G × G, p.1 ∈ (F : Set G) ∧ p.2 ∈ A ∧ p.1 + p.2 = x := by
  classical
  rw [isTranslationalTiling_iff_card_filter]
  refine forall_congr' fun x ↦ ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨y, hy⟩
    have hy_mem : y ∈ F.filter fun z ↦ x - z ∈ A := by simp [hy]
    rw [Finset.mem_filter] at hy_mem
    refine ⟨(y, x - y), ⟨hy_mem.1, hy_mem.2, add_sub_cancel y x⟩, ?_⟩
    rintro ⟨y', a'⟩ ⟨hy', ha', hsum⟩
    have ha'_eq : a' = x - y' := eq_sub_of_add_eq' hsum
    have hy'_filt : y' ∈ F.filter fun z ↦ x - z ∈ A :=
      Finset.mem_filter.mpr ⟨hy', ha'_eq ▸ ha'⟩
    rw [hy, Finset.mem_singleton] at hy'_filt
    subst hy'_filt
    exact Prod.ext rfl ha'_eq
  · rintro ⟨⟨y, a⟩, ⟨hyF, haA, hsum⟩, huniq⟩
    have ha_eq : a = x - y := eq_sub_of_add_eq' hsum
    refine ⟨y, Finset.ext fun z ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzF, hzA⟩
      have hpair : (z, x - z) = (y, a) :=
        huniq (z, x - z) ⟨hzF, hzA, add_sub_cancel z x⟩
      exact congrArg Prod.fst hpair
    · rintro rfl
      exact ⟨hyF, ha_eq ▸ haA⟩

/-- `AddSubgroup.IsComplement` characterization of a translational monotiling. -/
theorem isTranslationalTiling_iff_isComplement {F : Finset G} {A : Set G} :
    IsTranslationalTiling G F A ↔ AddSubgroup.IsComplement (F : Set G) A := by
  rw [isTranslationalTiling_iff_existsUnique, AddSubgroup.isComplement_iff_existsUnique]
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨⟨y, a⟩, ⟨hy, ha, hsum⟩, huniq⟩
    refine ⟨(⟨y, hy⟩, ⟨a, ha⟩), hsum, ?_⟩
    rintro ⟨⟨y', hy'⟩, ⟨a', ha'⟩⟩ hsum'
    have h := huniq (y', a') ⟨hy', ha', hsum'⟩
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨⟨⟨y, hy⟩, ⟨a, ha⟩⟩, hsum, huniq⟩
    refine ⟨(y, a), ⟨hy, ha, hsum⟩, ?_⟩
    rintro ⟨y', a'⟩ ⟨hy', ha', hsum'⟩
    have h := huniq (⟨y', hy'⟩, ⟨a', ha'⟩) hsum'
    exact Prod.ext (congrArg (fun q ↦ (q.1 : G)) h) (congrArg (fun q ↦ (q.2 : G)) h)

/-- Additive equivalences preserve level-$k$ translational multi-tilings. -/
theorem IsTranslationalMultiTiling.image_addEquiv {k : ℕ} {F : Finset G} {A : Set G}
    (h : IsTranslationalMultiTiling G k F A) (e : G ≃+ G') :
    IsTranslationalMultiTiling G' k (F.map e.toEmbedding) (e '' A) := by
  classical
  rw [isTranslationalMultiTiling_iff_card_filter] at h ⊢
  intro x'
  rw [← h (e.symm x')]
  have hfilt :
      ((F.map e.toEmbedding).filter fun y' ↦ x' - y' ∈ e '' A) =
        (F.filter fun y ↦ e.symm x' - y ∈ A).map e.toEmbedding := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, hyF, rfl⟩, z, hzA, hz⟩
      refine ⟨y, ⟨hyF, ?_⟩, rfl⟩
      have hzy : z = e.symm x' - y := by
        apply e.injective
        have hz' : e z = x' - e y := hz
        rw [hz', map_sub, e.apply_symm_apply]
      exact hzy ▸ hzA
    · rintro ⟨y, ⟨hyF, hyA⟩, rfl⟩
      refine ⟨⟨y, hyF, rfl⟩, e.symm x' - y, hyA, ?_⟩
      change e (e.symm x' - y) = x' - e y
      rw [map_sub, e.apply_symm_apply]
  rw [hfilt, Finset.card_map]

/-- Additive equivalences preserve translational monotilings. -/
theorem IsTranslationalTiling.image_addEquiv {F : Finset G} {A : Set G}
    (h : IsTranslationalTiling G F A) (e : G ≃+ G') :
    IsTranslationalTiling G' (F.map e.toEmbedding) (e '' A) :=
  IsTranslationalMultiTiling.image_addEquiv h e

/-- On a finite additive commutative group $G$, a level-$k$ multi-tiling satisfies
$|F| \cdot |A| = k \cdot |G|$. -/
theorem IsTranslationalMultiTiling.card_mul_card_filter_univ [Fintype G]
    {k : ℕ} {F : Finset G} {A : Set G} [DecidablePred (· ∈ A)]
    (h : IsTranslationalMultiTiling G k F A) :
    F.card * (Finset.univ.filter fun a : G ↦ a ∈ A).card = k * Fintype.card G := by
  classical
  have h' := isTranslationalMultiTiling_iff_card_filter.mp h
  have hsum :
      (∑ x : G, (F.filter fun y ↦ x - y ∈ A).card) = k * Fintype.card G := by
    simp [h', mul_comm]
  rw [← hsum]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ y ∈ F,
      (∑ x : G, if x - y ∈ A then 1 else 0) =
        ∑ a : G, if a ∈ A then 1 else 0 := fun y _ ↦
    Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- On a finite additive commutative group $G$, if $F$ tiles $G$ by translations then
$|F|$ divides $|G|$. -/
theorem IsTranslationalTiling.card_dvd_card [Fintype G] {F : Finset G} {A : Set G}
    (h : IsTranslationalTiling G F A) : F.card ∣ Fintype.card G := by
  classical
  refine ⟨(Finset.univ.filter fun a : G ↦ a ∈ A).card, ?_⟩
  simpa using (IsTranslationalMultiTiling.card_mul_card_filter_univ h).symm

end TilingAPI

/-- The *Periodic Tiling Conjecture* for a fixed additive commutative group $G$: every finite tile
$F \subseteq G$ that admits a translational tiling of $G$ also admits a lattice-periodic
translational tiling of $G$. -/
def PeriodicTilingConjectureFor (G : Type*) [AddCommGroup G] : Prop :=
  ∀ F : Finset G, (∃ A : Set G, IsTranslationalTiling G F A) →
    ∃ Ap : Set G, IsLatticePeriodicSet G Ap ∧ IsTranslationalTiling G F Ap

lemma periodicTilingConjectureFor_def (G : Type*) [AddCommGroup G] :
    PeriodicTilingConjectureFor G =
      (∀ F : Finset G, (∃ A : Set G, IsTranslationalTiling G F A) →
        ∃ Ap : Set G, IsLatticePeriodicSet G Ap ∧ IsTranslationalTiling G F Ap) := by
  rfl

@[simp, grind =]
lemma periodicTilingConjectureFor_iff {G : Type*} [AddCommGroup G] :
    PeriodicTilingConjectureFor G ↔
      ∀ F : Finset G, (∃ A : Set G, IsTranslationalTiling G F A) →
        ∃ Ap : Set G, IsLatticePeriodicSet G Ap ∧ IsTranslationalTiling G F Ap := by
  rfl

/-- The *Periodic Tiling Conjecture* across all finitely generated additive commutative groups
(Lagarias--Wang, 1996; disproved in sufficiently high dimension by Greenfeld--Tao, *Ann. of Math.*
200 (2024), 301--363). -/
def PeriodicTilingConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [AddGroup.FG G], PeriodicTilingConjectureFor G

lemma periodicTilingConjecture_def :
    PeriodicTilingConjecture =
      ∀ (G : Type) [AddCommGroup G] [AddGroup.FG G], PeriodicTilingConjectureFor G := by
  rfl

lemma periodicTilingConjecture_iff :
    PeriodicTilingConjecture ↔
      ∀ (G : Type) [AddCommGroup G] [AddGroup.FG G], PeriodicTilingConjectureFor G := by
  rfl

/-- The *Bounded Integer Periodic Tiling Conjecture* for an additive commutative group $G$: for
every finitely supported $f : G \to_0 \mathbb{Z}$ and lattice-periodic $g : G \to \mathbb{Z}$, if
the discrete convolution equation $f * a = g$ admits a uniformly bounded integer solution
$a : G \to \mathbb{Z}$, then it admits a lattice-periodic integer solution
$a_{\mathrm{p}} : G \to \mathbb{Z}$. -/
def IntegerPeriodicTilingConjectureFor (G : Type*) [AddCommGroup G] : Prop :=
  ∀ (f : G →₀ ℤ) (g : G → ℤ), IsLatticePeriodicFun G g →
    (∃ (a : G → ℤ) (M : ℕ), (∀ x : G, (a x).natAbs ≤ M) ∧
      ∀ x : G, (∑ y ∈ f.support, f y * a (x - y)) = g x) →
    ∃ ap : G → ℤ, IsLatticePeriodicFun G ap ∧
      ∀ x : G, (∑ y ∈ f.support, f y * ap (x - y)) = g x

lemma integerPeriodicTilingConjectureFor_def (G : Type*) [AddCommGroup G] :
    IntegerPeriodicTilingConjectureFor G =
      (∀ (f : G →₀ ℤ) (g : G → ℤ), IsLatticePeriodicFun G g →
        (∃ (a : G → ℤ) (M : ℕ), (∀ x : G, (a x).natAbs ≤ M) ∧
          ∀ x : G, (∑ y ∈ f.support, f y * a (x - y)) = g x) →
        ∃ ap : G → ℤ, IsLatticePeriodicFun G ap ∧
          ∀ x : G, (∑ y ∈ f.support, f y * ap (x - y)) = g x) := by
  rfl

@[simp, grind =]
lemma integerPeriodicTilingConjectureFor_iff {G : Type*} [AddCommGroup G] :
    IntegerPeriodicTilingConjectureFor G ↔
      ∀ (f : G →₀ ℤ) (g : G → ℤ), IsLatticePeriodicFun G g →
        (∃ (a : G → ℤ) (M : ℕ), (∀ x : G, (a x).natAbs ≤ M) ∧
          ∀ x : G, (∑ y ∈ f.support, f y * a (x - y)) = g x) →
        ∃ ap : G → ℤ, IsLatticePeriodicFun G ap ∧
          ∀ x : G, (∑ y ∈ f.support, f y * ap (x - y)) = g x := by
  rfl

/-- On any finite additive commutative group $G$, `PeriodicTilingConjectureFor G` holds
unconditionally because every subset of $G$ is lattice-periodic. -/
theorem periodicTilingConjectureFor_of_finite (G : Type*) [AddCommGroup G] [Finite G] :
    PeriodicTilingConjectureFor G := by
  rintro F ⟨A, hA⟩
  exact ⟨A, isLatticePeriodicSet_of_finite A, hA⟩

/-- On any finite additive commutative group $G$, `IntegerPeriodicTilingConjectureFor G` holds
unconditionally because every integer-valued function on $G$ is lattice-periodic. -/
theorem integerPeriodicTilingConjectureFor_of_finite (G : Type*) [AddCommGroup G] [Finite G] :
    IntegerPeriodicTilingConjectureFor G := by
  rintro f g _ ⟨a, _, _, ha⟩
  exact ⟨a, isLatticePeriodicFun_of_finite a, ha⟩

end AddCommGroup

namespace AddEquiv

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

private lemma periodicTilingConjectureFor_imp (e : G ≃+ G')
    (hG : AddCommGroup.PeriodicTilingConjectureFor G) :
    AddCommGroup.PeriodicTilingConjectureFor G' := by
  rintro F' ⟨A', hA'⟩
  obtain ⟨Ap, hAp_per, hAp_tile⟩ :=
    hG (F'.map e.symm.toEmbedding) ⟨e.symm '' A', hA'.image_addEquiv e.symm⟩
  refine ⟨e '' Ap, hAp_per.image_addEquiv e, ?_⟩
  have hF : (F'.map e.symm.toEmbedding).map e.toEmbedding = F' := by
    ext x'
    simp
  have htile' := hAp_tile.image_addEquiv e
  rwa [hF] at htile'

/-- `AddCommGroup.PeriodicTilingConjectureFor` is invariant under additive group isomorphisms. -/
theorem periodicTilingConjectureFor_iff (e : G ≃+ G') :
    AddCommGroup.PeriodicTilingConjectureFor G ↔ AddCommGroup.PeriodicTilingConjectureFor G' :=
  ⟨periodicTilingConjectureFor_imp e, periodicTilingConjectureFor_imp e.symm⟩

private lemma conv_finsupp_embDomain (e : G' ≃+ G) (f' : G' →₀ ℤ) (a' : G' → ℤ) (x : G) :
    (∑ y ∈ (f'.embDomain e.toEmbedding).support,
      (f'.embDomain e.toEmbedding) y * a' (e.symm (x - y))) =
      ∑ y' ∈ f'.support, f' y' * a' (e.symm x - y') := by
  rw [Finsupp.support_embDomain, Finset.sum_map]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [Finsupp.embDomain_apply_self]
  congr 2
  change e.symm (x - e y') = e.symm x - y'
  rw [map_sub, e.symm_apply_apply]

private lemma integerPeriodicTilingConjectureFor_imp (e : G ≃+ G')
    (hG : AddCommGroup.IntegerPeriodicTilingConjectureFor G) :
    AddCommGroup.IntegerPeriodicTilingConjectureFor G' := by
  rintro f' g' hg' ⟨a', M, ha'M, ha'⟩
  let f : G →₀ ℤ := f'.embDomain e.symm.toEmbedding
  have hg : AddCommGroup.IsLatticePeriodicFun G (g' ∘ e) := hg'.comp_addEquiv e
  obtain ⟨ap, hap_per, hap_conv⟩ := hG f (g' ∘ e) hg
    ⟨a' ∘ e, M, fun x ↦ ha'M (e x), fun x ↦ by
      have h := conv_finsupp_embDomain e.symm f' a' x
      dsimp only [Function.comp_apply, AddEquiv.symm_symm] at h ⊢
      exact h.trans (ha' (e x))⟩
  refine ⟨ap ∘ e.symm, hap_per.comp_addEquiv e.symm, fun x' ↦ ?_⟩
  have hx := hap_conv (e.symm x')
  have hconv := conv_finsupp_embDomain e.symm f' (ap ∘ e.symm) (e.symm x')
  dsimp only [Function.comp_apply, AddEquiv.symm_symm] at hx hconv ⊢
  rw [e.apply_symm_apply] at hx hconv
  have hconv' :
      (∑ y ∈ f.support, f y * ap (e.symm x' - y)) =
        ∑ y' ∈ f'.support, f' y' * ap (e.symm (x' - y')) := by
    refine Eq.trans ?_ hconv
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [e.symm_apply_apply]
  rw [← hconv', hx]

/-- `AddCommGroup.IntegerPeriodicTilingConjectureFor` is invariant under additive group
isomorphisms. -/
theorem integerPeriodicTilingConjectureFor_iff (e : G ≃+ G') :
    AddCommGroup.IntegerPeriodicTilingConjectureFor G ↔
      AddCommGroup.IntegerPeriodicTilingConjectureFor G' :=
  ⟨integerPeriodicTilingConjectureFor_imp e, integerPeriodicTilingConjectureFor_imp e.symm⟩

end AddEquiv

namespace AddCommGroup

/-- The two-point interval $\{0, 1\} \subseteq \mathbb{Z}$ tiles $\mathbb{Z}$ periodically along
the even lattice $2\mathbb{Z}$. -/
theorem isLatticePeriodicSet_and_isTranslationalTiling_pair_int :
    IsLatticePeriodicSet ℤ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) ∧
      IsTranslationalTiling ℤ ({0, 1} : Finset ℤ) (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
  have htile :
      IsTranslationalTiling ℤ ({0, 1} : Finset ℤ) (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
    classical
    rw [isTranslationalTiling_iff_card_filter]
    intro x
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · have hfilt :
          Finset.filter (fun y : ℤ ↦ 2 * k - y ∈ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ))
            ({0, 1} : Finset ℤ) = {0} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, Int.cast_id]
        constructor
        · rintro ⟨rfl | rfl, m, hm⟩ <;> omega
        · rintro rfl
          exact ⟨Or.inl rfl, k, by omega⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt :
          Finset.filter (fun y : ℤ ↦ (2 * k + 1) - y ∈ (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ))
            ({0, 1} : Finset ℤ) = {1} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, Int.cast_id]
        constructor
        · rintro ⟨rfl | rfl, m, hm⟩ <;> omega
        · rintro rfl
          exact ⟨Or.inr rfl, k, by omega⟩
      rw [hfilt, Finset.card_singleton]
  refine ⟨?_, htile⟩
  have hcomp : AddSubgroup.IsComplement
      (({0, 1} : Finset ℤ) : Set ℤ) (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) :=
    isTranslationalTiling_iff_isComplement.mp htile
  have hfi : (AddSubgroup.zmultiples (2 : ℤ)).FiniteIndex :=
    (AddSubgroup.IsComplement.finite_left_iff hcomp).mp (Finset.finite_toSet _)
  refine ⟨AddSubgroup.zmultiples (2 : ℤ), hfi, fun x γ hγ ↦ ?_⟩
  exact ⟨fun h ↦ ((AddSubgroup.zmultiples (2 : ℤ)).add_mem_cancel_right hγ).mp h,
    fun h ↦ (AddSubgroup.zmultiples (2 : ℤ)).add_mem h hγ⟩

/-- The two-element subset $\{0, 2\} \subseteq \mathbb{Z}/3\mathbb{Z}$ admits no translational
tiling of $\mathbb{Z}/3\mathbb{Z}$ since $2 \nmid 3$. -/
theorem not_exists_isTranslationalTiling_pair_zmod_three :
    ¬ ∃ A : Set (ZMod 3), IsTranslationalTiling (ZMod 3) ({0, 2} : Finset (ZMod 3)) A := by
  rintro ⟨A, hA⟩
  have hdvd := hA.card_dvd_card
  have hcardF : ({0, 2} : Finset (ZMod 3)).card = 2 := by decide
  have hcardG : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  rw [hcardF, hcardG] at hdvd
  omega

end AddCommGroup
