module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Abstract Densities and Upper Densities on Positive Integers

Formalizes the Di Nasso–Jin axiomatic framework for abstract densities on `Set ℕ+` (2017) and the
Leonetti–Tringali axiomatization of upper densities on `Set ℕ+` (2020):

- **Translation and dilation primitives on `Set ℕ+`**: right translates `PNat.shiftRight`, left
  translates `PNat.shiftLeft`, and integer dilations `PNat.dilate`, together with `@[simp]`
  membership characterizations, monotonicity, emptiness, and composition laws.
- **Axiomatic density classes**: `PNat.IsAbstractDensity`, `PNat.IsSubadditive`,
  `PNat.IsTranslationInvariant`, `PNat.IsRich`, `PNat.IsAtomless`, `PNat.IsNegOneHomogeneous`, and
  `PNat.IsUpperDensity`, together with the derivation `PNat.IsUpperDensity.toIsAbstractDensity`
  (showing that every upper density vanishes on finite sets and hence is an abstract density).
- **Canonical concrete instantiation**: lifts `Dynamics.upperNaturalDensity` to
  `PNat.upperNaturalDensity` on `Set ℕ+` and proves it satisfies `PNat.IsUpperDensity`,
  `PNat.IsAbstractDensity`, `PNat.IsRich`, and `PNat.IsAtomless` (so every combination of
  axioms is jointly inhabited on a canonical density).

## Main declarations

- `PNat.shiftRight`, `PNat.shiftLeft`, `PNat.dilate`: right/left shifts and dilations on `Set ℕ+`.
- `PNat.IsAbstractDensity`, `PNat.IsSubadditive`, `PNat.IsTranslationInvariant`, `PNat.IsRich`,
  `PNat.IsAtomless`, `PNat.IsNegOneHomogeneous`, `PNat.IsUpperDensity`: axiomatic density classes.
- `PNat.IsAbstractDensity.map_empty`, `PNat.IsUpperDensity.map_singleton`,
  `PNat.IsUpperDensity.map_of_finite`, `PNat.IsUpperDensity.toIsAbstractDensity`: structural
  consequences of the upper-density axioms.
- `PNat.upperNaturalDensity`, `PNat.upperNaturalDensity_isUpperDensity`,
  `PNat.upperNaturalDensity_isAbstractDensity`, `PNat.upperNaturalDensity_isRich`,
  `PNat.upperNaturalDensity_isAtomless`: canonical instantiation via upper natural density.

## References

* Chance Sanford, *On a Notion of Density Related to Restricted Diophantine Approximation*,
  arXiv:2610.27497 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PNat

/-! ### Shift and dilation operations on `Set ℕ+` -/

section Operations

/-- Right translate $\mathcal{A} + k := \{a + k : a \in \mathcal{A}\}$ of a subset
$\mathcal{A} \subseteq \mathbb{N}^+$ by $k \in \mathbb{N}^+$. -/
@[expose] def shiftRight (A : Set ℕ+) (k : ℕ+) : Set ℕ+ :=
  {n : ℕ+ | ∃ a ∈ A, a + k = n}

/-- Definitional unfolding of `PNat.shiftRight`. -/
theorem shiftRight_def (A : Set ℕ+) (k : ℕ+) :
    shiftRight A k = {n : ℕ+ | ∃ a ∈ A, a + k = n} :=
  rfl

/-- Membership characterization for `PNat.shiftRight`. -/
@[simp, grind =]
theorem mem_shiftRight {A : Set ℕ+} {k n : ℕ+} :
    n ∈ shiftRight A k ↔ ∃ a ∈ A, a + k = n :=
  Iff.rfl

/-- Right translate of the empty set is empty. -/
@[simp]
theorem shiftRight_empty (k : ℕ+) : shiftRight ∅ k = ∅ := by
  ext n; simp

/-- Monotonicity of `PNat.shiftRight` under set inclusion. -/
theorem shiftRight_mono {A B : Set ℕ+} (hAB : A ⊆ B) (k : ℕ+) :
    shiftRight A k ⊆ shiftRight B k := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, hAB ha, rfl⟩

/-- Left translate $\mathcal{A} - k := \{n \in \mathbb{N}^+ : n + k \in \mathcal{A}\}$ of a subset
$\mathcal{A} \subseteq \mathbb{N}^+$ by $k \in \mathbb{N}^+$. -/
@[expose] def shiftLeft (A : Set ℕ+) (k : ℕ+) : Set ℕ+ :=
  {n : ℕ+ | n + k ∈ A}

/-- Definitional unfolding of `PNat.shiftLeft`. -/
theorem shiftLeft_def (A : Set ℕ+) (k : ℕ+) :
    shiftLeft A k = {n : ℕ+ | n + k ∈ A} :=
  rfl

/-- Membership characterization for `PNat.shiftLeft`. -/
@[simp, grind =]
theorem mem_shiftLeft {A : Set ℕ+} {k n : ℕ+} :
    n ∈ shiftLeft A k ↔ n + k ∈ A :=
  Iff.rfl

/-- Left translate of the empty set is empty. -/
@[simp]
theorem shiftLeft_empty (k : ℕ+) : shiftLeft ∅ k = ∅ := by
  ext n; simp

/-- Left translate of `Set.univ` is `Set.univ`. -/
@[simp]
theorem shiftLeft_univ (k : ℕ+) : shiftLeft Set.univ k = Set.univ := by
  ext n; simp

/-- Monotonicity of `PNat.shiftLeft` under set inclusion. -/
theorem shiftLeft_mono {A B : Set ℕ+} (hAB : A ⊆ B) (k : ℕ+) :
    shiftLeft A k ⊆ shiftLeft B k := fun _ hn ↦ hAB hn

/-- Left translating a right translate by the same step recovers the original set. -/
@[simp]
theorem shiftLeft_shiftRight (A : Set ℕ+) (k : ℕ+) :
    shiftLeft (shiftRight A k) k = A := by
  ext n
  simp only [mem_shiftLeft, mem_shiftRight]
  exact ⟨fun ⟨a, ha, h⟩ ↦ (add_right_cancel h) ▸ ha, fun hn ↦ ⟨n, hn, rfl⟩⟩

/-- Dilation $k \mathcal{A} := \{k a : a \in \mathcal{A}\}$ of a subset
$\mathcal{A} \subseteq \mathbb{N}^+$ by $k \in \mathbb{N}^+$. -/
@[expose] def dilate (k : ℕ+) (A : Set ℕ+) : Set ℕ+ :=
  {n : ℕ+ | ∃ a ∈ A, k * a = n}

/-- Definitional unfolding of `PNat.dilate`. -/
theorem dilate_def (k : ℕ+) (A : Set ℕ+) :
    dilate k A = {n : ℕ+ | ∃ a ∈ A, k * a = n} :=
  rfl

/-- Membership characterization for `PNat.dilate`. -/
@[simp, grind =]
theorem mem_dilate {k : ℕ+} {A : Set ℕ+} {n : ℕ+} :
    n ∈ dilate k A ↔ ∃ a ∈ A, k * a = n :=
  Iff.rfl

/-- Dilation of the empty set is empty. -/
@[simp]
theorem dilate_empty (k : ℕ+) : dilate k ∅ = ∅ := by
  ext n; simp

/-- Dilation by $1$ is the identity on subsets of $\mathbb{N}^+$. -/
@[simp]
theorem dilate_one (A : Set ℕ+) : dilate 1 A = A := by
  ext n
  simp only [mem_dilate, one_mul, exists_eq_right]

/-- Monotonicity of `PNat.dilate` under set inclusion. -/
theorem dilate_mono (k : ℕ+) {A B : Set ℕ+} (hAB : A ⊆ B) :
    dilate k A ⊆ dilate k B := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, hAB ha, rfl⟩

/-- Iterated dilation law $(k_1 k_2) \mathcal{A} = k_1 (k_2 \mathcal{A})$. -/
theorem dilate_mul (k₁ k₂ : ℕ+) (A : Set ℕ+) :
    dilate (k₁ * k₂) A = dilate k₁ (dilate k₂ A) := by
  ext n
  simp only [mem_dilate]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨k₂ * a, ⟨a, ha, rfl⟩, (mul_assoc k₁ k₂ a).symm⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, mul_assoc k₁ k₂ a⟩

end Operations

/-! ### Axiomatic density classes -/

section AxiomaticClasses

/-- A function $d : 2^{\mathbb{N}^+} \to [0, 1]$ is an *abstract density* (Di Nasso–Jin) if
$d(\mathbb{N}^+) = 1$, $d(\mathcal{A}) = 0$ for every finite $\mathcal{A}$, and
$\mathcal{A} \subseteq \mathcal{B} \implies d(\mathcal{A}) \le d(\mathcal{B})$. -/
class IsAbstractDensity (d : Set ℕ+ → ℝ) : Prop where
  /-- Density takes nonnegative values. -/
  nonneg : ∀ A : Set ℕ+, 0 ≤ d A
  /-- Density takes values at most $1$. -/
  le_one : ∀ A : Set ℕ+, d A ≤ 1
  /-- Full set $\mathbb{N}^+$ has density $1$. -/
  map_univ : d Set.univ = 1
  /-- Every finite subset has density $0$. -/
  map_of_finite : ∀ {A : Set ℕ+}, A.Finite → d A = 0
  /-- Density is monotone under set inclusion. -/
  mono : ∀ {A B : Set ℕ+}, A ⊆ B → d A ≤ d B

/-- An abstract density function $d$ is *subadditive* if
$d(\mathcal{A} \cup \mathcal{B}) \le d(\mathcal{A}) + d(\mathcal{B})$. -/
class IsSubadditive (d : Set ℕ+ → ℝ) : Prop where
  /-- Binary union subadditivity. -/
  union_le : ∀ A B : Set ℕ+, d (A ∪ B) ≤ d A + d B

/-- A density function $d$ is *translation invariant* if
$d(\mathcal{A} + k) = d(\mathcal{A} - k) = d(\mathcal{A})$ for all $\mathcal{A}$ and
$k \in \mathbb{N}^+$. Note that both right-shift and left-shift invariance are included in the
class; for subadditive densities vanishing on finite sets, left-shift invariance already follows
from right-shift invariance since $(\mathcal{A} - k) + k = \mathcal{A} \setminus \{1, \dots, k\}$.
-/
class IsTranslationInvariant (d : Set ℕ+ → ℝ) : Prop where
  /-- Right translation invariance. -/
  shiftRight_eq : ∀ (A : Set ℕ+) (k : ℕ+), d (shiftRight A k) = d A
  /-- Left translation invariance. -/
  shiftLeft_eq : ∀ (A : Set ℕ+) (k : ℕ+), d (shiftLeft A k) = d A

/-- A density function $d$ is *rich* if it attains every value $x \in [0, 1]$. -/
class IsRich (d : Set ℕ+ → ℝ) : Prop where
  /-- Every target value $x \in [0, 1]$ is realized by some subset. -/
  exists_eq : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∃ A : Set ℕ+, d A = x

/-- A density function $d$ is *atomless* if every subset $\mathcal{A}$ with $d(\mathcal{A}) > 0$
contains a subset $\mathcal{B} \subseteq \mathcal{A}$ with $0 < d(\mathcal{B}) < d(\mathcal{A})$. -/
class IsAtomless (d : Set ℕ+ → ℝ) : Prop where
  /-- Every positively dense subset contains a strictly smaller positively dense subset. -/
  exists_subset_lt : ∀ {A : Set ℕ+}, 0 < d A → ∃ B : Set ℕ+, B ⊆ A ∧ 0 < d B ∧ d B < d A

/-- A density function $d$ is *$(-1)$-homogeneous* if
$d(k\mathcal{A}) = k^{-1} d(\mathcal{A})$ for all $\mathcal{A}$ and $k \in \mathbb{N}^+$. -/
class IsNegOneHomogeneous (d : Set ℕ+ → ℝ) : Prop where
  /-- Homogeneity of degree $-1$ under positive integer dilations. -/
  dilate_eq : ∀ (k : ℕ+) (A : Set ℕ+), d (dilate k A) = (k : ℝ)⁻¹ * d A

/-- An *upper density* (Leonetti–Tringali) on `Set ℕ+` is a function taking values in $[0, 1]$
satisfying normalization, monotonicity, subadditivity, translation invariance, and
$(-1)$-homogeneity. -/
class IsUpperDensity (d : Set ℕ+ → ℝ) : Prop
    extends IsSubadditive d, IsTranslationInvariant d, IsNegOneHomogeneous d where
  /-- Upper density takes nonnegative values. -/
  nonneg : ∀ A : Set ℕ+, 0 ≤ d A
  /-- Upper density takes values at most $1$. -/
  le_one : ∀ A : Set ℕ+, d A ≤ 1
  /-- Full set $\mathbb{N}^+$ has upper density $1$. -/
  map_univ : d Set.univ = 1
  /-- Upper density is monotone under set inclusion. -/
  mono : ∀ {A B : Set ℕ+}, A ⊆ B → d A ≤ d B

/-- Every abstract density assigns density $0$ to the empty set. -/
theorem IsAbstractDensity.map_empty (d : Set ℕ+ → ℝ) [IsAbstractDensity d] : d ∅ = 0 :=
  IsAbstractDensity.map_of_finite Set.finite_empty

private lemma isUpperDensity_map_singleton_one (d : Set ℕ+ → ℝ) [IsUpperDensity d] :
    d {1} = 0 := by
  refine le_antisymm ?_ (IsUpperDensity.nonneg {1})
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let k : ℕ+ := ⟨n + 2, by omega⟩
  let r : ℕ+ := ⟨n + 1, by omega⟩
  have hshift : shiftRight ({1} : Set ℕ+) r = {k} := by
    ext m
    simp only [mem_shiftRight, Set.mem_singleton_iff, exists_eq_left]
    constructor <;> intro h
    · have hv := congrArg PNat.val h
      simp only [PNat.add_coe, PNat.one_coe] at hv
      have hm_eq : (m : ℕ) = n + 2 := by
        change 1 + (n + 1) = (m : ℕ) at hv
        omega
      exact PNat.coe_injective hm_eq
    · subst h
      exact PNat.coe_injective (by
        simp only [PNat.add_coe, PNat.one_coe]
        change 1 + (n + 1) = n + 2
        ring)
  have hsub : ({k} : Set ℕ+) ⊆ dilate k Set.univ := fun m hm ↦ by
    rw [Set.mem_singleton_iff] at hm
    exact ⟨1, Set.mem_univ 1, by rw [mul_one, hm]⟩
  have hle : d {1} ≤ ((k : ℕ) : ℝ)⁻¹ := by
    calc d {1} = d (shiftRight {1} r) := (IsTranslationInvariant.shiftRight_eq {1} r).symm
      _ = d {k} := by rw [hshift]
      _ ≤ d (dilate k Set.univ) := IsUpperDensity.mono hsub
      _ = ((k : ℕ) : ℝ)⁻¹ * d Set.univ := IsNegOneHomogeneous.dilate_eq k Set.univ
      _ = ((k : ℕ) : ℝ)⁻¹ := by rw [IsUpperDensity.map_univ (d := d), mul_one]
  have hlt : ((k : ℕ) : ℝ)⁻¹ < ε := by
    have hk : ((k : ℕ) : ℝ) = (n : ℝ) + 2 := by
      have : (k : ℕ) = n + 2 := rfl
      exact_mod_cast this
    rw [hk]
    have hinv : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    exact hinv.trans (by simpa [one_div] using hn)
  linarith

/-- Every upper density assigns density $0$ to the empty set. -/
theorem IsUpperDensity.map_empty (d : Set ℕ+ → ℝ) [IsUpperDensity d] : d ∅ = 0 :=
  le_antisymm ((IsUpperDensity.mono (Set.empty_subset {1})).trans_eq
    (isUpperDensity_map_singleton_one d)) (IsUpperDensity.nonneg ∅)

/-- Every upper density vanishes on singletons $\{a\} \subseteq \mathbb{N}^+$. -/
theorem IsUpperDensity.map_singleton (d : Set ℕ+ → ℝ) [IsUpperDensity d] (a : ℕ+) :
    d {a} = 0 := by
  by_cases ha : a = 1
  · exact ha ▸ isUpperDensity_map_singleton_one d
  · have ha_ne : (a : ℕ) ≠ 1 := fun h ↦ ha (PNat.coe_injective h)
    have ha1 : 0 < (a : ℕ) := a.pos
    have hpos : 0 < (a : ℕ) - 1 := by omega
    let k : ℕ+ := ⟨(a : ℕ) - 1, hpos⟩
    have hshift : shiftRight ({1} : Set ℕ+) k = {a} := by
      ext m
      simp only [mem_shiftRight, Set.mem_singleton_iff, exists_eq_left]
      constructor <;> intro h
      · have hv := congrArg PNat.val h
        simp only [PNat.add_coe, PNat.one_coe] at hv
        exact PNat.coe_injective (by change 1 + ((a : ℕ) - 1) = (m : ℕ) at hv; omega)
      · rw [h]
        exact PNat.coe_injective (by
          simp only [PNat.add_coe, PNat.one_coe]
          change 1 + ((a : ℕ) - 1) = (a : ℕ)
          omega)
    rw [← hshift, IsTranslationInvariant.shiftRight_eq (d := d),
      isUpperDensity_map_singleton_one d]

/-- Every upper density vanishes on finite subsets of $\mathbb{N}^+$. -/
theorem IsUpperDensity.map_of_finite (d : Set ℕ+ → ℝ) [IsUpperDensity d] {A : Set ℕ+}
    (hA : A.Finite) : d A = 0 := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact IsUpperDensity.map_empty d
  | @insert a s _ _ ih =>
    refine le_antisymm ?_ (IsUpperDensity.nonneg _)
    calc d (insert a s) = d ({a} ∪ s) := rfl
      _ ≤ d {a} + d s := IsSubadditive.union_le {a} s
      _ = 0 := by rw [IsUpperDensity.map_singleton d a, ih, add_zero]

/-- Every Leonetti–Tringali upper density is a Di Nasso–Jin abstract density. -/
theorem IsUpperDensity.toIsAbstractDensity (d : Set ℕ+ → ℝ) [IsUpperDensity d] :
    IsAbstractDensity d where
  nonneg := IsUpperDensity.nonneg
  le_one := IsUpperDensity.le_one
  map_univ := IsUpperDensity.map_univ
  map_of_finite hA := IsUpperDensity.map_of_finite d hA
  mono hAB := IsUpperDensity.mono hAB

end AxiomaticClasses

/-! ### Canonical concrete instantiation: upper natural density on `Set ℕ+` -/

section UpperNaturalDensity

/-- Upper natural density on `Set ℕ+`, obtained by lifting `Dynamics.upperNaturalDensity` along
the canonical inclusion `PNat.val : ℕ+ → ℕ`. -/
@[expose] noncomputable def upperNaturalDensity (A : Set ℕ+) : ℝ :=
  Dynamics.upperNaturalDensity ((PNat.val : ℕ+ → ℕ) '' A)

/-- Definitional unfolding of `PNat.upperNaturalDensity`. -/
theorem upperNaturalDensity_def (A : Set ℕ+) :
    upperNaturalDensity A = Dynamics.upperNaturalDensity ((PNat.val : ℕ+ → ℕ) '' A) :=
  rfl

private lemma prefixCard_image_shiftRight_add (A : Set ℕ+) (k : ℕ+) (n : ℕ) :
    Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) n ≤
      Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' shiftRight A k) n + (k : ℕ) := by
  have hsub : ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n ⊆
      ((fun x ↦ x - (k : ℕ)) ''
        (((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n)) ∪ Set.Ico (n - (k : ℕ)) n := by
    intro x ⟨hxA, hxn⟩
    rcases lt_or_ge x (n - (k : ℕ)) with hlt | hge
    · left
      rcases hxA with ⟨a, ha, rfl⟩
      have ha_lt : (a : ℕ) < n - (k : ℕ) := hlt
      refine ⟨(a : ℕ) + (k : ℕ), ⟨⟨a + k, ⟨a, ha, rfl⟩, ?_⟩, ?_⟩, ?_⟩
      · exact PNat.add_coe a k
      · change (a : ℕ) + (k : ℕ) < n
        omega
      · simp
    · right
      exact ⟨hge, hxn⟩
  have hfin1 : (((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n).Finite :=
    (Set.finite_Iio n).subset Set.inter_subset_right
  calc Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) n
      = (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n).ncard := Dynamics.prefixCard_def _ n
    _ ≤ (((fun x ↦ x - (k : ℕ)) ''
          (((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n)) ∪
          Set.Ico (n - (k : ℕ)) n).ncard :=
        Set.ncard_le_ncard hsub ((hfin1.image _).union (Set.finite_Ico _ _))
    _ ≤ ((fun x ↦ x - (k : ℕ)) ''
          (((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n)).ncard +
          (Set.Ico (n - (k : ℕ)) n).ncard := Set.ncard_union_le _ _
    _ ≤ (((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n).ncard + (k : ℕ) := by
        refine Nat.add_le_add Set.ncard_image_le ?_
        rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
        omega

private lemma prefixCard_image_shiftRight_le (A : Set ℕ+) (k : ℕ+) (n : ℕ) :
    Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' shiftRight A k) n ≤
      Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) n := by
  have hsub : ((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n ⊆
      (fun x ↦ x + (k : ℕ)) '' (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n) := by
    rintro x ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, hxn⟩
    have hxn' : (a : ℕ) + (k : ℕ) < n := by
      simpa only [PNat.add_coe, Set.mem_Iio] using hxn
    exact ⟨a, ⟨⟨a, ha, rfl⟩, by change (a : ℕ) < n; omega⟩, (PNat.add_coe a k).symm⟩
  have hfin : (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n).Finite :=
    (Set.finite_Iio n).subset Set.inter_subset_right
  calc Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' shiftRight A k) n
      = (((PNat.val : ℕ+ → ℕ) '' shiftRight A k) ∩ Set.Iio n).ncard :=
          Dynamics.prefixCard_def _ n
    _ ≤ ((fun x ↦ x + (k : ℕ)) '' (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n)).ncard :=
          Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n).ncard := Set.ncard_image_le

private lemma prefixCard_image_shiftLeft_add (A : Set ℕ+) (k : ℕ+) (n : ℕ) :
    Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) n ≤
      Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) n + (k : ℕ) := by
  have hsub : ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n ⊆
      ((fun x ↦ x + (k : ℕ)) ''
        (((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n)) ∪ Set.Icc 1 (k : ℕ) := by
    rintro x ⟨⟨a, ha, rfl⟩, hxn⟩
    rcases le_or_gt (a : ℕ) (k : ℕ) with hle | hgt
    · exact Or.inr ⟨a.pos, hle⟩
    · left
      let b : ℕ+ := ⟨(a : ℕ) - (k : ℕ), Nat.sub_pos_of_lt hgt⟩
      have hb_val : (b : ℕ) = (a : ℕ) - (k : ℕ) := rfl
      have hbk : b + k = a := PNat.coe_injective (by
        rw [PNat.add_coe, hb_val]
        omega)
      have han : (a : ℕ) < n := hxn
      refine ⟨b, ⟨⟨b, ?_, rfl⟩, ?_⟩, ?_⟩
      · rwa [mem_shiftLeft, hbk]
      · change (b : ℕ) < n
        omega
      · change (b : ℕ) + (k : ℕ) = (a : ℕ)
        omega
  have hfin1 : (((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n).Finite :=
    (Set.finite_Iio n).subset Set.inter_subset_right
  calc Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) n
      = (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n).ncard := Dynamics.prefixCard_def _ n
    _ ≤ (((fun x ↦ x + (k : ℕ)) ''
          (((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n)) ∪ Set.Icc 1 (k : ℕ)).ncard :=
        Set.ncard_le_ncard hsub ((hfin1.image _).union (Set.finite_Icc _ _))
    _ ≤ ((fun x ↦ x + (k : ℕ)) ''
          (((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n)).ncard +
          (Set.Icc 1 (k : ℕ)).ncard := Set.ncard_union_le _ _
    _ ≤ (((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n).ncard + (k : ℕ) := by
        refine Nat.add_le_add Set.ncard_image_le ?_
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
        omega

private lemma prefixCard_image_shiftLeft_le (A : Set ℕ+) (k : ℕ+) (n : ℕ) :
    Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) n ≤
      Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) (n + (k : ℕ)) := by
  have hsub : ((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n ⊆
      (fun x ↦ x - (k : ℕ)) '' (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio (n + (k : ℕ))) := by
    rintro x ⟨⟨b, hb, rfl⟩, hbn⟩
    have hbn' : (b : ℕ) < n := hbn
    refine ⟨(b : ℕ) + (k : ℕ), ⟨⟨b + k, hb, PNat.add_coe b k⟩, ?_⟩, by simp⟩
    change (b : ℕ) + (k : ℕ) < n + (k : ℕ)
    omega
  have hfin : (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio (n + (k : ℕ))).Finite :=
    (Set.finite_Iio _).subset Set.inter_subset_right
  calc Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) n
      = (((PNat.val : ℕ+ → ℕ) '' shiftLeft A k) ∩ Set.Iio n).ncard :=
          Dynamics.prefixCard_def _ n
    _ ≤ ((fun x ↦ x - (k : ℕ)) ''
          (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio (n + (k : ℕ)))).ncard :=
        Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio (n + (k : ℕ))).ncard := Set.ncard_image_le

private lemma prefixCard_image_add_le (S : Set ℕ) (k n : ℕ) :
    Dynamics.prefixCard S (n + k) ≤ Dynamics.prefixCard S n + k := by
  have hsub : S ∩ Set.Iio (n + k) ⊆ (S ∩ Set.Iio n) ∪ Set.Ico n (n + k) := by
    intro x ⟨hx, hlt⟩
    rcases lt_or_ge x n with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨h, hlt⟩
  calc Dynamics.prefixCard S (n + k) = (S ∩ Set.Iio (n + k)).ncard := Dynamics.prefixCard_def _ _
    _ ≤ ((S ∩ Set.Iio n) ∪ Set.Ico n (n + k)).ncard :=
        Set.ncard_le_ncard hsub
          (((Set.finite_Iio n).subset Set.inter_subset_right).union (Set.finite_Ico _ _))
    _ ≤ (S ∩ Set.Iio n).ncard + (Set.Ico n (n + k)).ncard := Set.ncard_union_le _ _
    _ = Dynamics.prefixCard S n + k := by
        rw [Dynamics.prefixCard_def, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]; omega

private lemma upperNaturalDensity_le_of_prefixCard_le_add {S₁ S₂ : Set ℕ} {c : ℕ}
    (hle : ∀ n : ℕ, Dynamics.prefixCard S₁ n ≤ Dynamics.prefixCard S₂ n + c) :
    Dynamics.upperNaturalDensity S₁ ≤ Dynamics.upperNaturalDensity S₂ := by
  have hlim := Dynamics.le_upperNaturalDensity_of_eventually_le (A := S₂) (B := S₁) (c := 1)
    (err := fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
    (Eventually.of_forall fun n ↦ by
      rw [one_mul, sub_le_iff_le_add, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle n) (Nat.cast_nonneg n))
  simpa only [one_mul] using hlim

private lemma prefixCardIcc_image_dilate (A : Set ℕ+) (k : ℕ+) (N : ℕ) :
    Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' dilate k A) N =
      Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) (N / (k : ℕ)) := by
  have himg : ((PNat.val : ℕ+ → ℕ) '' dilate k A) ∩ Set.Icc 1 N =
      (fun x ↦ (k : ℕ) * x) '' (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 (N / (k : ℕ))) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, ⟨_, hle⟩⟩
      rw [PNat.mul_coe] at hle ⊢
      exact ⟨a, ⟨⟨a, ha, rfl⟩, a.pos, (Nat.le_div_iff_mul_le k.pos).mpr
        (by rw [mul_comm]; exact hle)⟩, rfl⟩
    · rintro ⟨x, ⟨⟨a, ha, rfl⟩, _, hle⟩, rfl⟩
      refine ⟨⟨k * a, ⟨a, ha, rfl⟩, PNat.mul_coe k a⟩, Nat.mul_pos k.pos a.pos, ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le k.pos).mp hle
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, himg,
    Set.ncard_image_of_injective _ fun x y h ↦ mul_left_cancel₀ k.pos.ne' h]

private lemma union_upperNaturalDensity_le (A B : Set ℕ+) :
    upperNaturalDensity (A ∪ B) ≤ upperNaturalDensity A + upperNaturalDensity B := by
  rw [upperNaturalDensity_def, upperNaturalDensity_def, upperNaturalDensity_def]
  rw [Set.image_union]
  let S₁ := (PNat.val : ℕ+ → ℕ) '' A
  let S₂ := (PNat.val : ℕ+ → ℕ) '' B
  have hpoint : ∀ N : ℕ, (Dynamics.prefixCardIcc (S₁ ∪ S₂) N : ℝ) / (N : ℝ) ≤
      (Dynamics.prefixCardIcc S₁ N : ℝ) / (N : ℝ) +
        (Dynamics.prefixCardIcc S₂ N : ℝ) / (N : ℝ) := fun N ↦ by
    have hcard : Dynamics.prefixCardIcc (S₁ ∪ S₂) N ≤
        Dynamics.prefixCardIcc S₁ N + Dynamics.prefixCardIcc S₂ N := by
      have hunion : (S₁ ∪ S₂) ∩ Set.Icc 1 N = (S₁ ∩ Set.Icc 1 N) ∪ (S₂ ∩ Set.Icc 1 N) :=
        Set.union_inter_distrib_right _ _ _
      rw [Dynamics.prefixCardIcc_def, hunion]
      exact Set.ncard_union_le _ _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)
  calc Dynamics.upperNaturalDensity (S₁ ∪ S₂)
      ≤ Filter.limsup ((fun N ↦ (Dynamics.prefixCardIcc S₁ N : ℝ) / (N : ℝ)) +
          (fun N ↦ (Dynamics.prefixCardIcc S₂ N : ℝ) / (N : ℝ))) Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hpoint)
          (Dynamics.isCoboundedUnder_prefixCardIcc_div (S₁ ∪ S₂))
          (Filter.isBoundedUnder_le_add (Dynamics.isBoundedUnder_prefixCardIcc_div S₁)
            (Dynamics.isBoundedUnder_prefixCardIcc_div S₂))
    _ ≤ Dynamics.upperNaturalDensity S₁ + Dynamics.upperNaturalDensity S₂ :=
        limsup_add_le
          (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg S₁⟩)
          (Dynamics.isBoundedUnder_prefixCardIcc_div S₁)
          (Dynamics.isCoboundedUnder_prefixCardIcc_div S₂)
          (Dynamics.isBoundedUnder_prefixCardIcc_div S₂)

private lemma upperNaturalDensity_dilate_eq (k : ℕ+) (A : Set ℕ+) :
    upperNaturalDensity (dilate k A) = ((k : ℕ) : ℝ)⁻¹ * upperNaturalDensity A := by
  let S := (PNat.val : ℕ+ → ℕ) '' A
  have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
  have hdiv : Tendsto (fun N : ℕ ↦ N / (k : ℕ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(k : ℕ) * b, fun N hN ↦
      (Nat.le_div_iff_mul_le k.pos).mpr (by rw [mul_comm]; exact hN)⟩
  refine le_antisymm ?_ ?_
  · rw [upperNaturalDensity_def, upperNaturalDensity_def]
    have hev : ∀ᶠ N : ℕ in atTop,
        (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' dilate k A) N : ℝ) / (N : ℝ) ≤
          ((k : ℕ) : ℝ)⁻¹ *
            ((Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ)) := by
      filter_upwards [eventually_ge_atTop (k : ℕ)] with N hN
      rw [prefixCardIcc_image_dilate]
      have hdiv_pos : (0 : ℝ) < (N / (k : ℕ) : ℕ) := by
        exact_mod_cast Nat.div_pos hN k.pos
      have hmul_le : ((N / (k : ℕ) : ℕ) : ℝ) * (k : ℕ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N (k : ℕ)
      have h_inv : (N : ℝ)⁻¹ ≤ ((k : ℕ) : ℝ)⁻¹ * ((N / (k : ℕ) : ℕ) : ℝ)⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (mul_pos hk_pos hdiv_pos) (by linarith)
      calc (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / (N : ℝ)
          = (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) * (N : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) *
              (((k : ℕ) : ℝ)⁻¹ * ((N / (k : ℕ) : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h_inv (Nat.cast_nonneg _)
        _ = ((k : ℕ) : ℝ)⁻¹ *
              ((Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    have hcomp_cob : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ)) :=
      Filter.isCoboundedUnder_le_of_le atTop fun N ↦
        Dynamics.prefixCardIcc_div_nonneg S (N / (k : ℕ))
    have hcomp_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ)) :=
      hdiv.isBoundedUnder_comp (Dynamics.isBoundedUnder_prefixCardIcc_div S)
    calc Dynamics.upperNaturalDensity ((PNat.val : ℕ+ → ℕ) '' dilate k A)
        ≤ Filter.limsup (fun N : ℕ ↦ ((k : ℕ) : ℝ)⁻¹ *
            ((Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ))) atTop :=
          Filter.limsup_le_limsup hev
            (Dynamics.isCoboundedUnder_prefixCardIcc_div ((PNat.val : ℕ+ → ℕ) '' dilate k A))
            ((Filter.isBoundedUnder_of ⟨((k : ℕ) : ℝ)⁻¹, fun N ↦
              mul_le_of_le_one_right (by positivity)
                (Dynamics.prefixCardIcc_div_le_one S _)⟩))
      _ = ((k : ℕ) : ℝ)⁻¹ * Filter.limsup (fun N : ℕ ↦
            (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ)) atTop :=
          ((monotone_mul_left_of_nonneg (inv_nonneg.mpr hk_pos.le)).map_limsSup_of_continuousAt
            (F := Filter.map (fun N : ℕ ↦
              (Dynamics.prefixCardIcc S (N / (k : ℕ)) : ℝ) / ((N / (k : ℕ) : ℕ) : ℝ)) atTop)
            (continuous_const_mul _).continuousAt hcomp_bdd hcomp_cob).symm
      _ ≤ ((k : ℕ) : ℝ)⁻¹ * Dynamics.upperNaturalDensity S := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hdiv.limsup_comp_le_limsup
            (Filter.isCoboundedUnder_le_of_le (Filter.map (fun N ↦ N / (k : ℕ)) atTop)
              (Dynamics.prefixCardIcc_div_nonneg S))
            (Dynamics.isBoundedUnder_prefixCardIcc_div S)
  · obtain ⟨seq, hmono, _, hlim⟩ :=
      Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc S
    let seq' : ℕ → ℕ := fun j ↦ (k : ℕ) * seq j
    have hseq' : Tendsto seq' atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨j, hj⟩ := Filter.tendsto_atTop_atTop.mp hmono.tendsto_atTop b
        exact ⟨j, fun a ha ↦ le_trans (hj a ha) (Nat.le_mul_of_pos_left _ k.pos)⟩
    let lhs : ℕ → ℝ :=
      fun j ↦ ((k : ℕ) : ℝ)⁻¹ * ((Dynamics.prefixCardIcc S (seq j) : ℝ) / (seq j : ℝ))
    let u : ℕ → ℝ :=
      fun N ↦ (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' dilate k A) N : ℝ) / (N : ℝ)
    have hlhs : Tendsto lhs atTop (𝓝 (((k : ℕ) : ℝ)⁻¹ * Dynamics.upperNaturalDensity S)) :=
      hlim.const_mul _
    calc ((k : ℕ) : ℝ)⁻¹ * upperNaturalDensity A
        = ((k : ℕ) : ℝ)⁻¹ * Dynamics.upperNaturalDensity S := rfl
      _ = Filter.limsup lhs atTop := hlhs.limsup_eq.symm
      _ ≤ Filter.limsup (u ∘ seq') atTop := by
          refine Filter.limsup_le_limsup (Eventually.of_forall fun j ↦ ?_)
            hlhs.isCoboundedUnder_le
            (hseq'.isBoundedUnder_comp (Dynamics.isBoundedUnder_prefixCardIcc_div _))
          have heq : lhs j = u (seq' j) := by
            dsimp only [lhs, u, seq']
            rw [prefixCardIcc_image_dilate, Nat.mul_div_cancel_left _ k.pos, Nat.cast_mul]
            ring
          exact heq.le
      _ ≤ Filter.limsup u atTop :=
          hseq'.limsup_comp_le_limsup
            (Filter.isCoboundedUnder_le_of_le (Filter.map seq' atTop)
              (Dynamics.prefixCardIcc_div_nonneg _))
            (Dynamics.isBoundedUnder_prefixCardIcc_div _)
      _ = upperNaturalDensity (dilate k A) := rfl

/-- `PNat.upperNaturalDensity` satisfies every Leonetti–Tringali upper density axiom on
`Set ℕ+`. -/
theorem upperNaturalDensity_isUpperDensity : IsUpperDensity upperNaturalDensity where
  nonneg A := Dynamics.upperNaturalDensity_nonneg _
  le_one A := Dynamics.upperNaturalDensity_le_one _
  map_univ := by
    rw [upperNaturalDensity_def]
    have himg : ((PNat.val : ℕ+ → ℕ) '' (Set.univ : Set ℕ+)) = (Set.univ : Set ℕ) \ {0} := by
      ext n
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.pos.ne', fun hn ↦ ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩⟩
    rw [himg, Dynamics.upperNaturalDensity_diff_finite Set.univ (Set.finite_singleton 0),
      Dynamics.upperNaturalDensity_univ]
  mono hAB := Dynamics.upperNaturalDensity_mono (Set.image_mono hAB)
  union_le := union_upperNaturalDensity_le
  shiftRight_eq A k := by
    rw [upperNaturalDensity_def, upperNaturalDensity_def]
    exact le_antisymm
      (upperNaturalDensity_le_of_prefixCard_le_add (c := 0) fun n ↦ by
        rw [add_zero]; exact prefixCard_image_shiftRight_le A k n)
      (upperNaturalDensity_le_of_prefixCard_le_add (prefixCard_image_shiftRight_add A k))
  shiftLeft_eq A k := by
    rw [upperNaturalDensity_def, upperNaturalDensity_def]
    exact le_antisymm
      (upperNaturalDensity_le_of_prefixCard_le_add (c := (k : ℕ)) fun n ↦
        (prefixCard_image_shiftLeft_le A k n).trans (prefixCard_image_add_le _ k n))
      (upperNaturalDensity_le_of_prefixCard_le_add (prefixCard_image_shiftLeft_add A k))
  dilate_eq := upperNaturalDensity_dilate_eq

/-- `PNat.upperNaturalDensity` is a Di Nasso–Jin abstract density on `Set ℕ+`. -/
theorem upperNaturalDensity_isAbstractDensity : IsAbstractDensity upperNaturalDensity :=
  let _ : IsUpperDensity upperNaturalDensity := upperNaturalDensity_isUpperDensity
  IsUpperDensity.toIsAbstractDensity upperNaturalDensity

/-- `PNat.upperNaturalDensity` is rich: every value $x \in [0, 1]$ is attained by some
$\mathcal{A} \subseteq \mathbb{N}^+$. -/
theorem upperNaturalDensity_isRich : IsRich upperNaturalDensity where
  exists_eq {x} hx0 hx1 := by
    rcases eq_or_lt_of_le hx0 with rfl | _
    · exact ⟨∅, let _ : IsUpperDensity upperNaturalDensity := upperNaturalDensity_isUpperDensity
        IsUpperDensity.map_empty _⟩
    · let A : Set ℕ+ := {n : ℕ+ | Nat.floor (((n : ℕ) - 1 : ℝ) * x) < Nat.floor ((n : ℕ) * x)}
      have hcount : ∀ N : ℕ, Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) N =
          Nat.floor ((N : ℝ) * x) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          let n : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
          have hpart : ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 (N + 1) =
              if n ∈ A then insert (N + 1) (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 N)
              else ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 N := by
            ext m
            split_ifs with hnA
            · simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_insert_iff]
              constructor
              · rintro ⟨hm, hm1, hmN⟩
                rcases eq_or_lt_of_le hmN with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨hm, hm1, Nat.lt_succ_iff.mp hlt⟩
              · rintro (rfl | ⟨hm, hm1, hmN⟩)
                · exact ⟨⟨n, hnA, rfl⟩, by omega, le_rfl⟩
                · exact ⟨hm, hm1, by omega⟩
            · simp only [Set.mem_inter_iff, Set.mem_Icc]
              constructor
              · rintro ⟨hm, hm1, hmN⟩
                refine ⟨hm, hm1, ?_⟩
                by_contra hlt
                have hm_eq : m = N + 1 := by omega
                subst hm_eq
                rcases hm with ⟨a, haA, ha_eq⟩
                have han : a = n := PNat.coe_injective ha_eq
                exact hnA (han ▸ haA)
              · rintro ⟨hm, hm1, hmN⟩
                exact ⟨hm, hm1, by omega⟩
          have hfin : (((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 N).Finite :=
            (Set.finite_Icc 1 N).subset Set.inter_subset_right
          have hnotmem : N + 1 ∉ ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 N := by
            intro h
            have := h.2.2
            omega
          have hmono : Nat.floor ((N : ℝ) * x) ≤ Nat.floor (((N + 1 : ℕ) : ℝ) * x) :=
            Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast N.le_succ) hx0)
          have hstep : Nat.floor (((N + 1 : ℕ) : ℝ) * x) ≤ Nat.floor ((N : ℝ) * x) + 1 := by
            rw [← Nat.lt_succ_iff, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx0)]
            have h1 : (N : ℝ) * x < Nat.floor ((N : ℝ) * x) + 1 := Nat.lt_floor_add_one _
            push_cast
            nlinarith
          have hnA_iff :
              n ∈ A ↔ Nat.floor ((N : ℝ) * x) < Nat.floor (((N + 1 : ℕ) : ℝ) * x) := by
            change Nat.floor ((((n : ℕ) : ℝ) - 1) * x) < Nat.floor (((n : ℕ) : ℝ) * x) ↔ _
            have hn_cast : ((n : ℕ) : ℝ) = (N : ℝ) + 1 := by
              have : (n : ℕ) = N + 1 := rfl
              rw [this]
              push_cast
              rfl
            rw [hn_cast, add_sub_cancel_right]
            push_cast
            rfl
          rw [Dynamics.prefixCardIcc_def, hpart]
          split_ifs with hnA
          · rw [Set.ncard_insert_of_notMem hnotmem hfin, ← Dynamics.prefixCardIcc_def, ih]
            have := hnA_iff.mp hnA
            omega
          · rw [← Dynamics.prefixCardIcc_def, ih]
            have := mt hnA_iff.mpr hnA
            omega
      have hlim : Tendsto
          (fun N : ℕ ↦ (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) N : ℝ) / (N : ℝ))
          atTop (𝓝 x) := by
        have heq : ∀ᶠ N : ℕ in atTop,
            x - 1 / (N : ℝ) <
              (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) N : ℝ) / (N : ℝ) ∧
            (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) N : ℝ) / (N : ℝ) ≤ x := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          rw [hcount N]
          have hlt : (N : ℝ) * x - 1 < (Nat.floor ((N : ℝ) * x) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((N : ℝ) * x)]
          have hle : (Nat.floor ((N : ℝ) * x) : ℝ) ≤ (N : ℝ) * x :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hx0)
          constructor
          · rw [lt_div_iff₀ hN_pos, sub_mul, one_div_mul_cancel hN_pos.ne']
            linarith
          · exact (div_le_iff₀ hN_pos).mpr (by linarith)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
          tendsto_const_nhds
          (heq.mono fun _ h ↦ h.1.le) (heq.mono fun _ h ↦ h.2)
      exact ⟨A, by rw [upperNaturalDensity_def, Dynamics.upperNaturalDensity_def, hlim.limsup_eq]⟩

/-- `PNat.upperNaturalDensity` is atomless: every subset of positive density contains a subset
of strictly smaller positive density. -/
theorem upperNaturalDensity_isAtomless : IsAtomless upperNaturalDensity where
  exists_subset_lt {A} hA := by
    classical
    let S : Set ℕ := (PNat.val : ℕ+ → ℕ) '' A
    have hA_inf : S.Infinite := Dynamics.infinite_of_upperNaturalDensity_pos hA
    let B : Set ℕ+ := {a : ℕ+ | ∃ k : ℕ, (a : ℕ) = Nat.nth (· ∈ S) (2 * k)}
    have hBsub : B ⊆ A := by
      intro a ⟨k, hk⟩
      have hmem : (a : ℕ) ∈ S := hk ▸ Nat.nth_mem_of_infinite hA_inf (2 * k)
      rcases hmem with ⟨b, hb, hba⟩
      exact (PNat.coe_injective hba) ▸ hb
    have hSB : ((PNat.val : ℕ+ → ℕ) '' B) = {x : ℕ | ∃ k : ℕ, x = Nat.nth (· ∈ S) (2 * k)} := by
      ext x
      simp only [Set.mem_image, B, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨k, hk⟩, rfl⟩
        exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨a, _, ha⟩ := Nat.nth_mem_of_infinite hA_inf (2 * k)
        exact ⟨a, ⟨k, ha⟩, ha⟩
    have hB_card : ∀ N : ℕ,
        Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' B) N =
          (Dynamics.prefixCardIcc S N + 1) / 2 := by
      intro N
      have hmem_S : ∀ k, Nat.nth (· ∈ S) k ∈ S := fun k ↦ Nat.nth_mem_of_infinite hA_inf k
      have hpos_S : ∀ k, 1 ≤ Nat.nth (· ∈ S) k := fun k ↦ by
        rcases hmem_S k with ⟨a, _, ha⟩
        exact ha ▸ a.pos
      have hstrict : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hA_inf
      let m := Dynamics.prefixCardIcc S N
      have hm_bij : ∀ x : ℕ, x ∈ S ∩ Set.Icc 1 N ↔ ∃ k < m, x = Nat.nth (· ∈ S) k := by
        let f : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ S)
        have hS_fin : S ∩ Set.Icc 1 N = (f : Set ℕ) := by
          ext x; simp [f, and_comm]
        have hm_eq : m = f.card := by
          dsimp [m]
          rw [Dynamics.prefixCardIcc_def, hS_fin, Set.ncard_coe_finset]
        have hcount : Nat.count (· ∈ S) (N + 1) = m := by
          rw [Nat.count_eq_card_filter_range, hm_eq]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, f, Finset.mem_Icc]
          exact ⟨fun ⟨hk, hkS⟩ ↦ ⟨⟨by
              rcases hkS with ⟨a, _, rfl⟩; exact a.pos, Nat.lt_succ_iff.mp hk⟩, hkS⟩,
            fun ⟨⟨_, hkN⟩, hkS⟩ ↦ ⟨Nat.lt_succ_iff.mpr hkN, hkS⟩⟩
        intro x
        constructor
        · rintro ⟨hxS, _, hxN⟩
          have hx_lt : x < N + 1 := Nat.lt_succ_iff.mpr hxN
          refine ⟨Nat.count (· ∈ S) x, ?_, (Nat.nth_count hxS).symm⟩
          rw [← hcount]
          exact Nat.count_strict_mono hxS hx_lt
        · rintro ⟨k, hk, rfl⟩
          refine ⟨hmem_S k, hpos_S k, ?_⟩
          rw [← hcount] at hk
          exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hk)
      have hB_img : (((PNat.val : ℕ+ → ℕ) '' B) ∩ Set.Icc 1 N) =
          (fun k ↦ Nat.nth (· ∈ S) (2 * k)) ''
            ((Finset.range ((m + 1) / 2) : Finset ℕ) : Set ℕ) := by
        rw [hSB]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image,
          Finset.mem_coe, Finset.mem_range]
        constructor
        · rintro ⟨⟨k, rfl⟩, hx1, hxN⟩
          have hxS : Nat.nth (· ∈ S) (2 * k) ∈ S ∩ Set.Icc 1 N := ⟨hmem_S (2 * k), hx1, hxN⟩
          obtain ⟨j, hj, hj_eq⟩ := (hm_bij _).mp hxS
          have h2kj : 2 * k = j := hstrict.injective hj_eq
          exact ⟨k, by omega, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          have h2km : 2 * k < m := by omega
          have hx := (hm_bij (Nat.nth (· ∈ S) (2 * k))).mpr ⟨2 * k, h2km, rfl⟩
          exact ⟨⟨k, rfl⟩, hx.2⟩
      rw [Dynamics.prefixCardIcc_def, hB_img, Set.ncard_image_of_injective _ (fun a b h ↦ by
        have := hstrict.injective h; omega), Set.ncard_coe_finset, Finset.card_range]
    have hB_eq : upperNaturalDensity B = upperNaturalDensity A / 2 := by
      have hlow : upperNaturalDensity A / 2 ≤ upperNaturalDensity B := by
        obtain ⟨seq, hmono, _, hlim⟩ :=
          Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc S
        have hev : ∀ᶠ k : ℕ in atTop,
            (1 / 2 : ℝ) * ((Dynamics.prefixCardIcc S (seq k) : ℝ) / (seq k : ℝ)) - 0 ≤
              (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' B) (seq k) : ℝ) / (seq k : ℝ) :=
          Eventually.of_forall fun k ↦ by
            rw [sub_zero, hB_card (seq k)]
            have hm_le : Dynamics.prefixCardIcc S (seq k) ≤
                2 * ((Dynamics.prefixCardIcc S (seq k) + 1) / 2) := by omega
            have hm_real : (Dynamics.prefixCardIcc S (seq k) : ℝ) / 2 ≤
                (((Dynamics.prefixCardIcc S (seq k) + 1) / 2 : ℕ) : ℝ) := by
              have h := (Nat.cast_le (α := ℝ)).mpr hm_le
              push_cast at h
              linarith
            calc (1 / 2 : ℝ) * ((Dynamics.prefixCardIcc S (seq k) : ℝ) / (seq k : ℝ))
                = ((Dynamics.prefixCardIcc S (seq k) : ℝ) / 2) / (seq k : ℝ) := by ring
              _ ≤ (((Dynamics.prefixCardIcc S (seq k) + 1) / 2 : ℕ) : ℝ) / (seq k : ℝ) :=
                  div_le_div_of_nonneg_right hm_real (Nat.cast_nonneg _)
        rw [upperNaturalDensity_def, div_eq_mul_inv, mul_comm]
        exact Dynamics.le_upperNaturalDensity_of_tendsto_subseq_eventually_Icc hmono.tendsto_atTop
          hlim tendsto_const_nhds (by simpa only [one_div] using hev)
      have hupp : upperNaturalDensity B ≤ upperNaturalDensity A / 2 := by
        let f₁ : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) * ((Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ))
        let f₂ : ℕ → ℝ := fun N ↦ 1 / (N : ℝ)
        have hf₁_nonneg : ∀ N : ℕ, 0 ≤ f₁ N := fun N ↦
          mul_nonneg (by norm_num) (Dynamics.prefixCardIcc_div_nonneg S N)
        have hf₁_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop f₁ :=
          Filter.isBoundedUnder_of ⟨1, fun N ↦ by
            have hle1 : (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) ≤ 1 :=
              Dynamics.prefixCardIcc_div_le_one S N
            dsimp [f₁]
            nlinarith⟩
        have hf₂_lim : Tendsto f₂ atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
        have hmul : Filter.limsup f₁ atTop = (1 / 2 : ℝ) * Dynamics.upperNaturalDensity S :=
          ((monotone_mul_left_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).map_limsSup_of_continuousAt
            (F := Filter.map (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) atTop)
            (continuous_const_mul _).continuousAt
            (Dynamics.isBoundedUnder_prefixCardIcc_div S)
            (Dynamics.isCoboundedUnder_prefixCardIcc_div S)).symm
        have hlim_sum : Filter.limsup (f₁ + f₂) atTop ≤ upperNaturalDensity A / 2 := by
          calc Filter.limsup (f₁ + f₂) atTop
              ≤ Filter.limsup f₁ atTop + Filter.limsup f₂ atTop :=
                limsup_add_le (Filter.isBoundedUnder_of ⟨0, hf₁_nonneg⟩) hf₁_bdd
                  hf₂_lim.isCoboundedUnder_le hf₂_lim.isBoundedUnder_le
            _ = (1 / 2 : ℝ) * Dynamics.upperNaturalDensity S + 0 := by
                rw [hf₂_lim.limsup_eq, hmul]
            _ = upperNaturalDensity A / 2 := by
                rw [add_zero, upperNaturalDensity_def]; ring
        rw [upperNaturalDensity_def]
        refine Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
          (Filter.isBoundedUnder_le_add hf₁_bdd hf₂_lim.isBoundedUnder_le) hlim_sum
          (Eventually.of_forall fun N ↦ ?_)
        change (Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' B) N : ℝ) / (N : ℝ) ≤ f₁ N + f₂ N
        rw [hB_card N]
        have hm_le : 2 * ((Dynamics.prefixCardIcc S N + 1) / 2) ≤
            Dynamics.prefixCardIcc S N + 1 := by omega
        have hm_real : (((Dynamics.prefixCardIcc S N + 1) / 2 : ℕ) : ℝ) ≤
            ((Dynamics.prefixCardIcc S N : ℝ) + 1) / 2 := by
          have h := (Nat.cast_le (α := ℝ)).mpr hm_le
          push_cast at h
          linarith
        dsimp [f₁, f₂]
        calc (((Dynamics.prefixCardIcc S N + 1) / 2 : ℕ) : ℝ) / (N : ℝ)
            ≤ (((Dynamics.prefixCardIcc S N : ℝ) + 1) / 2) / (N : ℝ) :=
              div_le_div_of_nonneg_right hm_real (Nat.cast_nonneg _)
          _ = (1 / 2 : ℝ) * ((Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) +
                (1 / 2 : ℝ) / (N : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) * ((Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) + 1 / (N : ℝ) := by
              gcongr
              norm_num
      exact le_antisymm hupp hlow
    exact ⟨B, hBsub, by linarith, by linarith⟩

end UpperNaturalDensity

end PNat
