module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Independent Matrices of Partitions

This module formalizes independent matrices of partitions of full cardinality and proves
Engelking--Karłowicz's theorem on the existence of large independent matrices in Lean with
standard axioms (Engelking--Karłowicz, *Some theorems of set theory and their topological
consequences*, Fund. Math. 57 (1965), Theorem 3):

1. **Independent matrices (`Set.IsIndependentMatrix`)**: an $I \times K$-indexed family of subsets
   $A : I \to K \to \mathcal{P}(\alpha)$ is an *independent matrix* (`Set.IsIndependentMatrix A`)
   if each row $(A(\xi, \eta))_{\eta \in K}$ partitions $\alpha$ into pieces of cardinality
   $\#\alpha$ and for every finite subset $S \subseteq I$ and every choice function $p : S \to K$,
   the intersection $\bigcap_{\xi \in S} A(\xi, p(\xi))$ has cardinality $\#\alpha$. We provide
   unfolding lemmas (`Set.isIndependentMatrix_def`, `Set.isIndependentMatrix_iff`,
   `Set.isIndependentMatrix_iff_fun`), row-partition and intersection accessors
   (`Set.IsIndependentMatrix.disjoint`, `Set.IsIndependentMatrix.iUnion_eq_univ`,
   `Set.IsIndependentMatrix.exists_unique_mem`, `Set.IsIndependentMatrix.card_eq`,
   `Set.IsIndependentMatrix.card_iInter_eq`, `Set.IsIndependentMatrix.card_biInter_eq`,
   `Set.IsIndependentMatrix.nonempty_biInter`, `Set.IsIndependentMatrix.infinite_biInter`), and
   transport along injective row reindexings, column bijections, and carrier bijections
   (`Set.IsIndependentMatrix.comp_injective`, `Set.IsIndependentMatrix.comp_equiv_right`,
   `Set.isIndependentMatrix_image_equiv_iff`).
2. **Positive and negative witnesses on $\mathbb{N}$**: we construct explicit concrete independent
   matrices on $\mathbb{N}$ (`Set.isIndependentMatrix_unit_nat`,
   `Set.isIndependentMatrix_bool_nat`), establish non-tautology refutations showing that constant
   `Set.univ` matrices violate row disjointness (`Set.not_isIndependentMatrix_const_univ`,
   `Set.not_isIndependentMatrix_const_univ_nat`) and repeated rows of genuine full-cardinality
   partitions violate finite-intersection independence (`Set.not_isIndependentMatrix_of_row_eq`,
   `Set.not_isIndependentMatrix_repeat_bool_nat`), and specialize the main theorem to a
   continuum-sized matrix on $\mathbb{N}$ (`Set.exists_isIndependentMatrix_nat_continuum`).
3. **Engelking--Karłowicz's Theorem**: for every infinite type $\alpha$, there exists an
   independent matrix $A : \mathcal{P}(\alpha) \to \alpha \to \mathcal{P}(\alpha)$ of
   $2^{\#\alpha}$ partitions into $\#\alpha$ pieces (`Set.exists_isIndependentMatrix`), with the
   cardinal specialization on $\kappa.\mathrm{ord}.\mathrm{ToType}$ for every infinite cardinal
   $\kappa \ge \aleph_0$ (`Cardinal.exists_isIndependentMatrix`).

## Main declarations

- `Set.IsIndependentMatrix`, `Set.isIndependentMatrix_def`, `Set.isIndependentMatrix_iff`,
  `Set.isIndependentMatrix_iff_fun`
- `Set.IsIndependentMatrix.disjoint`, `Set.IsIndependentMatrix.iUnion_eq_univ`,
  `Set.IsIndependentMatrix.exists_unique_mem`, `Set.IsIndependentMatrix.card_eq`,
  `Set.IsIndependentMatrix.card_iInter_eq`, `Set.IsIndependentMatrix.card_biInter_eq`,
  `Set.IsIndependentMatrix.nonempty_biInter`, `Set.IsIndependentMatrix.infinite_biInter`
- `Set.IsIndependentMatrix.comp_injective`, `Set.IsIndependentMatrix.comp_equiv_right`,
  `Set.isIndependentMatrix_image_equiv_iff`
- `Set.isIndependentMatrix_unit_nat`, `Set.isIndependentMatrix_bool_nat`,
  `Set.not_isIndependentMatrix_const_univ`, `Set.not_isIndependentMatrix_const_univ_nat`,
  `Set.not_isIndependentMatrix_of_row_eq`, `Set.not_isIndependentMatrix_repeat_bool_nat`
- `Set.exists_isIndependentMatrix`, `Cardinal.exists_isIndependentMatrix`,
  `Set.exists_isIndependentMatrix_nat_continuum`

## References

* Klaas Pieter Hart, *Long chains in the Rudin-Frol\'ik order for uncountable cardinals*,
  arXiv:2303.14252 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped Cardinal

universe u v

namespace Set

section Definitions

/-- A family `A : I → K → Set α` is an *independent matrix* (of full-cardinality partitions) if
every row `A ξ` partitions `α` into subsets of cardinality `#α`, and for every finite subset
`S : Finset I` and choice function `p : S → K`, the intersection `⋂ ξ : S, A ξ.1 (p ξ)` has
cardinality `#α`. -/
def IsIndependentMatrix {α I K : Type*} (A : I → K → Set α) : Prop :=
  (∀ ξ : I, Pairwise (Disjoint on A ξ) ∧ (⋃ η : K, A ξ η) = Set.univ ∧
      ∀ η : K, #(A ξ η : Set α) = #α) ∧
    ∀ (S : Finset I) (p : S → K), #((⋂ ξ : S, A ξ.val (p ξ)) : Set α) = #α

/-- Definitional unfolding of `Set.IsIndependentMatrix`. -/
theorem isIndependentMatrix_def {α I K : Type*} (A : I → K → Set α) :
    IsIndependentMatrix A =
      ((∀ ξ : I, Pairwise (Disjoint on A ξ) ∧ (⋃ η : K, A ξ η) = Set.univ ∧
          ∀ η : K, #(A ξ η : Set α) = #α) ∧
        ∀ (S : Finset I) (p : S → K), #((⋂ ξ : S, A ξ.val (p ξ)) : Set α) = #α) :=
  rfl

/-- Logical equivalence unfolding `Set.IsIndependentMatrix`. -/
@[simp, grind =]
theorem isIndependentMatrix_iff {α I K : Type*} {A : I → K → Set α} :
    IsIndependentMatrix A ↔
      (∀ ξ : I, Pairwise (Disjoint on A ξ) ∧ (⋃ η : K, A ξ η) = Set.univ ∧
          ∀ η : K, #(A ξ η : Set α) = #α) ∧
        ∀ (S : Finset I) (p : S → K), #((⋂ ξ : S, A ξ.val (p ξ)) : Set α) = #α :=
  Iff.rfl

/-- When `K` is nonempty, `Set.IsIndependentMatrix A` is equivalent to replacing `p : S → K`
choice functions with total functions `p : I → K`. -/
theorem isIndependentMatrix_iff_fun {α I K : Type*} [Nonempty K] {A : I → K → Set α} :
    IsIndependentMatrix A ↔
      (∀ ξ : I, Pairwise (Disjoint on A ξ) ∧ (⋃ η : K, A ξ η) = Set.univ ∧
          ∀ η : K, #(A ξ η : Set α) = #α) ∧
        ∀ (S : Finset I) (p : I → K), #((⋂ ξ ∈ S, A ξ (p ξ)) : Set α) = #α := by
  classical
  refine ⟨fun ⟨hpart, hinter⟩ ↦ ⟨hpart, fun S p ↦ ?_⟩, fun ⟨hpart, hinter⟩ ↦ ⟨hpart, fun S p ↦ ?_⟩⟩
  · have heq : (⋂ ξ ∈ S, A ξ (p ξ)) = ⋂ ξ : S, A ξ.val (p ξ.val) := by
      ext x
      simp
    rw [heq]
    exact hinter S (fun ξ ↦ p ξ.val)
  · obtain ⟨k₀⟩ := ‹Nonempty K›
    let q : I → K := fun ξ ↦ if h : ξ ∈ S then p ⟨ξ, h⟩ else k₀
    have heq : (⋂ ξ : S, A ξ.val (p ξ)) = ⋂ ξ ∈ S, A ξ (q ξ) := by
      ext x
      simp only [mem_iInter, Subtype.forall]
      refine ⟨fun hx ξ hξ ↦ ?_, fun hx ξ hξ ↦ ?_⟩
      · simpa [q, hξ] using hx ξ hξ
      · simpa [q, hξ] using hx ξ hξ
    rw [heq]
    exact hinter S q

/-- Each row of an independent matrix consists of pairwise disjoint sets. -/
theorem IsIndependentMatrix.disjoint {α I K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (ξ : I) : Pairwise (Disjoint on A ξ) :=
  (hA.1 ξ).1

/-- Each row of an independent matrix covers `Set.univ`. -/
theorem IsIndependentMatrix.iUnion_eq_univ {α I K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (ξ : I) : (⋃ η : K, A ξ η) = Set.univ :=
  (hA.1 ξ).2.1

/-- Every element of `α` lies in a unique piece of each row of an independent matrix. -/
theorem IsIndependentMatrix.exists_unique_mem {α I K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (ξ : I) (x : α) : ∃! η : K, x ∈ A ξ η := by
  have hx : x ∈ ⋃ η : K, A ξ η := (hA.iUnion_eq_univ ξ).symm ▸ Set.mem_univ x
  obtain ⟨η, hη⟩ := Set.mem_iUnion.mp hx
  refine ⟨η, hη, fun η' hη' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hA.disjoint ξ hne) hη' hη

/-- Every cell of an independent matrix has cardinality `#α`. -/
theorem IsIndependentMatrix.card_eq {α I K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (ξ : I) (η : K) : #(A ξ η : Set α) = #α :=
  (hA.1 ξ).2.2 η

/-- Every finite indexed intersection across an independent matrix has cardinality `#α`. -/
theorem IsIndependentMatrix.card_iInter_eq {α I K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (S : Finset I) (p : S → K) :
    #((⋂ ξ : S, A ξ.val (p ξ)) : Set α) = #α :=
  hA.2 S p

/-- Bounded-intersection cardinality across an independent matrix using a total function
`p : I → K`. -/
theorem IsIndependentMatrix.card_biInter_eq {α I K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (S : Finset I) (p : I → K) :
    #((⋂ ξ ∈ S, A ξ (p ξ)) : Set α) = #α := by
  have heq : (⋂ ξ ∈ S, A ξ (p ξ)) = ⋂ ξ : S, A ξ.val (p ξ.val) := by
    ext x
    simp
  rw [heq]
  exact hA.card_iInter_eq S (fun ξ ↦ p ξ.val)

/-- On a nonempty type, every finite intersection across an independent matrix is nonempty. -/
theorem IsIndependentMatrix.nonempty_biInter {α I K : Type*} [Nonempty α] {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (S : Finset I) (p : I → K) :
    (⋂ ξ ∈ S, A ξ (p ξ)).Nonempty := by
  have hne : #((⋂ ξ ∈ S, A ξ (p ξ)) : Set α) ≠ 0 := by
    rw [hA.card_biInter_eq S p]
    exact Cardinal.mk_ne_zero α
  exact Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hne)

/-- On an infinite type, every finite intersection across an independent matrix is infinite. -/
theorem IsIndependentMatrix.infinite_biInter {α I K : Type*} [Infinite α] {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (S : Finset I) (p : I → K) :
    (⋂ ξ ∈ S, A ξ (p ξ)).Infinite := by
  have hle : ℵ₀ ≤ #((⋂ ξ ∈ S, A ξ (p ξ)) : Set α) := by
    rw [hA.card_biInter_eq S p]
    exact Cardinal.infinite_iff.mp ‹Infinite α›
  exact Set.infinite_coe_iff.mp (Cardinal.infinite_iff.mpr hle)

/-- Precomposing the row index of an independent matrix with an injective map preserves
independence. -/
theorem IsIndependentMatrix.comp_injective {α I I' K : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) {f : I' → I} (hf : Injective f) :
    IsIndependentMatrix (fun i η ↦ A (f i) η) := by
  classical
  refine ⟨fun i ↦ hA.1 (f i), fun S p ↦ ?_⟩
  let T : Finset I := S.map ⟨f, hf⟩
  have hmem : ∀ ξ : T, ∃ i ∈ S, f i = ξ.val := fun ξ ↦ by
    simpa [T] using Finset.mem_map.mp ξ.property
  let q : T → K := fun ξ ↦ p ⟨(hmem ξ).choose, (hmem ξ).choose_spec.1⟩
  have heq : (⋂ i : S, A (f i.val) (p i)) = ⋂ ξ : T, A ξ.val (q ξ) := by
    ext x
    simp only [mem_iInter, Subtype.forall]
    refine ⟨fun hx ξ hξ ↦ ?_, fun hx i hi ↦ ?_⟩
    · have hspec : (hmem ⟨ξ, hξ⟩).choose ∈ S ∧ f (hmem ⟨ξ, hξ⟩).choose = ξ :=
        (hmem ⟨ξ, hξ⟩).choose_spec
      have hx' : x ∈ A (f (hmem ⟨ξ, hξ⟩).choose) (q ⟨ξ, hξ⟩) :=
        hx (hmem ⟨ξ, hξ⟩).choose (hmem ⟨ξ, hξ⟩).choose_spec.1
      rwa [hspec.2] at hx'
    · have hξ : f i ∈ T := Finset.mem_map.mpr ⟨i, hi, rfl⟩
      have hspec := (hmem ⟨f i, hξ⟩).choose_spec
      have hch : (hmem ⟨f i, hξ⟩).choose = i := hf hspec.2
      have hq : q ⟨f i, hξ⟩ = p ⟨i, hi⟩ := by
        dsimp [q]
        congr 1
        exact Subtype.ext hch
      simpa only [hq] using hx (f i) hξ
  rw [heq]
  exact hA.2 T q

/-- Reindexing the column type of an independent matrix along a bijection preserves
independence. -/
theorem IsIndependentMatrix.comp_equiv_right {α I K K' : Type*} {A : I → K → Set α}
    (hA : IsIndependentMatrix A) (e : K' ≃ K) :
    IsIndependentMatrix (fun ξ η' ↦ A ξ (e η')) := by
  refine ⟨fun ξ ↦ ⟨?_, ?_, ?_⟩, fun S p ↦ ?_⟩
  · intro η₁ η₂ hne
    exact hA.disjoint ξ (e.injective.ne hne)
  · rw [← hA.iUnion_eq_univ ξ]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨η', hx⟩ ↦ ⟨e η', hx⟩, fun ⟨η, hx⟩ ↦ ⟨e.symm η, by simpa using hx⟩⟩
  · intro η'
    exact hA.card_eq ξ (e η')
  · exact hA.card_iInter_eq S (fun ξ ↦ e (p ξ))

private lemma mk_image_equiv {α : Type u} {β : Type v} (e : α ≃ β) (s : Set α)
    (hs : #s = #α) : #((e '' s) : Set β) = #β := by
  rw [← Cardinal.lift_inj.{v, u}]
  have h1 : Cardinal.lift.{u} #((e '' s) : Set β) = Cardinal.lift.{v} #s :=
    Cardinal.lift_mk_eq'.mpr ⟨(e.image s).symm⟩
  have h2 : Cardinal.lift.{u} #β = Cardinal.lift.{v} #α :=
    Cardinal.lift_mk_eq'.mpr ⟨e.symm⟩
  rw [h1, h2, hs]

private lemma isIndependentMatrix_image_equiv {α : Type u} {β : Type v} {I K : Type*}
    (e : α ≃ β) {A : I → K → Set α} (hA : IsIndependentMatrix A) :
    IsIndependentMatrix (fun ξ η ↦ e '' A ξ η) := by
  refine ⟨fun ξ ↦ ⟨?_, ?_, ?_⟩, fun S p ↦ ?_⟩
  · intro η₁ η₂ hne
    exact (Set.disjoint_image_iff e.injective).mpr (hA.disjoint ξ hne)
  · rw [← Set.image_iUnion, hA.iUnion_eq_univ ξ, Set.image_univ_of_surjective e.surjective]
  · intro η
    exact mk_image_equiv e (A ξ η) (hA.card_eq ξ η)
  · have himg : (⋂ ξ : S, e '' A ξ.val (p ξ)) = e '' ⋂ ξ : S, A ξ.val (p ξ) :=
      (Set.image_iInter e.bijective (fun ξ : S ↦ A ξ.val (p ξ))).symm
    rw [himg]
    exact mk_image_equiv e _ (hA.card_iInter_eq S p)

/-- Independence of a matrix of partitions is invariant under transporting along a carrier
bijection `e : α ≃ β`. -/
theorem isIndependentMatrix_image_equiv_iff {α : Type u} {β : Type v} {I K : Type*}
    (e : α ≃ β) (A : I → K → Set α) :
    IsIndependentMatrix (fun ξ η ↦ e '' A ξ η) ↔ IsIndependentMatrix A := by
  refine ⟨fun h ↦ ?_, isIndependentMatrix_image_equiv e⟩
  have hback : (fun ξ η ↦ e.symm '' (e '' A ξ η)) = A := by
    funext ξ η
    ext x
    simp
  rw [← hback]
  exact isIndependentMatrix_image_equiv e.symm h

end Definitions

/-! ### Positive and negative non-vacuity witnesses -/

section Witnesses

private lemma mk_nat_mul_add_mod (a b : ℕ) (ha : 0 < a) :
    #({n : ℕ | ∃ k : ℕ, n = a * k + b} : Set ℕ) = #ℕ := by
  refine le_antisymm (Cardinal.mk_set_le _) ?_
  let f : ℕ → ({n : ℕ | ∃ k : ℕ, n = a * k + b} : Set ℕ) :=
    fun k ↦ ⟨a * k + b, ⟨k, rfl⟩⟩
  have hf : Injective f := fun k₁ k₂ h ↦ by
    have h' : a * k₁ + b = a * k₂ + b := congrArg Subtype.val h
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h')
  exact Cardinal.mk_le_of_injective hf

private lemma mk_nat_of_subset_mul_add {s : Set ℕ} (a b : ℕ) (ha : 0 < a)
    (hsub : {n : ℕ | ∃ k : ℕ, n = a * k + b} ⊆ s) : #s = #ℕ :=
  le_antisymm (Cardinal.mk_set_le s)
    ((mk_nat_mul_add_mod a b ha).symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))

/-- Concrete positive witness on `ℕ` with `I = Unit` and `K = Bool`: partitioning `ℕ` into even
and odd numbers yields an independent matrix. -/
theorem isIndependentMatrix_unit_nat :
    IsIndependentMatrix (fun (_ : Unit) (b : Bool) ↦
      {n : ℕ | n % 2 = if b then 0 else 1}) := by
  let A : Unit → Bool → Set ℕ := fun _ b ↦ {n : ℕ | n % 2 = if b then 0 else 1}
  have hcard : ∀ b : Bool, #(A () b : Set ℕ) = #ℕ := by
    rintro (_ | _)
    · refine mk_nat_of_subset_mul_add 2 1 (by omega) fun n ⟨k, hk⟩ ↦ ?_
      change n % 2 = 1
      omega
    · refine mk_nat_of_subset_mul_add 2 0 (by omega) fun n ⟨k, hk⟩ ↦ ?_
      change n % 2 = 0
      omega
  refine ⟨fun _ ↦ ⟨?_, ?_, hcard⟩, fun S p ↦ ?_⟩
  · intro b₁ b₂ hne
    refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
    cases b₁ <;> cases b₂ <;> simp_all [A]
  · ext n
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h : n % 2 = 0
    · exact ⟨true, by simp [h]⟩
    · exact ⟨false, by simp; omega⟩
  · by_cases hmem : () ∈ S
    · have heq : (⋂ ξ : S, A ξ.val (p ξ)) = A () (p ⟨(), hmem⟩) := by
        ext n
        simp only [mem_iInter, Subtype.forall]
        refine ⟨fun h ↦ h () hmem, fun h u hu ↦ ?_⟩
        cases u
        exact h
      rw [heq]
      exact hcard (p ⟨(), hmem⟩)
    · have hempty : S = ∅ := by
        ext u
        cases u
        simpa using hmem
      subst hempty
      simp

/-- Concrete positive witness on `ℕ` with `I = Bool` and `K = Bool`: partitioning `ℕ` according to
the two lowest binary digits yields a two-row independent matrix. -/
theorem isIndependentMatrix_bool_nat :
    IsIndependentMatrix (fun (i b : Bool) ↦
      if i then {n : ℕ | (n / 2) % 2 = if b then 0 else 1}
      else {n : ℕ | n % 2 = if b then 0 else 1}) := by
  let A : Bool → Bool → Set ℕ := fun i b ↦
    if i then {n : ℕ | (n / 2) % 2 = if b then 0 else 1}
    else {n : ℕ | n % 2 = if b then 0 else 1}
  have hinter : ∀ (S : Finset Bool) (p : S → Bool),
      #((⋂ i : S, A i.val (p i)) : Set ℕ) = #ℕ := by
    classical
    intro S p
    let b₀ : Bool := if h : false ∈ S then p ⟨false, h⟩ else true
    let b₁ : Bool := if h : true ∈ S then p ⟨true, h⟩ else true
    let r : ℕ := (if b₀ then 0 else 1) + 2 * (if b₁ then 0 else 1)
    refine mk_nat_of_subset_mul_add 4 r (by omega) fun n ⟨k, hk⟩ ↦ ?_
    have hr0 : r % 2 = if b₀ then 0 else 1 := by
      dsimp only [r]
      cases b₀ <;> cases b₁ <;> decide
    have hr1 : (r / 2) % 2 = if b₁ then 0 else 1 := by
      dsimp only [r]
      cases b₀ <;> cases b₁ <;> decide
    simp only [mem_iInter, Subtype.forall]
    intro i hi
    cases i
    · have hp : p ⟨false, hi⟩ = b₀ := by simp [b₀, hi]
      rw [hp]
      change n % 2 = if b₀ then 0 else 1
      rw [← hr0]
      omega
    · have hp : p ⟨true, hi⟩ = b₁ := by simp [b₁, hi]
      rw [hp]
      change (n / 2) % 2 = if b₁ then 0 else 1
      rw [← hr1]
      omega
  refine ⟨fun i ↦ ⟨?_, ?_, fun b ↦ ?_⟩, hinter⟩
  · intro b₁ b₂ hne
    refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
    cases i <;> cases b₁ <;> cases b₂ <;> simp_all [A]
  · ext n
    simp only [mem_iUnion, mem_univ, iff_true]
    cases i
    · by_cases h : n % 2 = 0
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp; omega⟩
    · by_cases h : (n / 2) % 2 = 0
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp; omega⟩
  · change #(A i b : Set ℕ) = #ℕ
    have hsingle : (⋂ j : ({i} : Finset Bool), A j.val b) = A i b := by
      ext n
      simp
    rw [← hsingle]
    exact hinter {i} (fun _ ↦ b)

/-- On any nonempty carrier with nonempty row index and nontrivial column index, the constant
`Set.univ` matrix fails `Set.IsIndependentMatrix` because row disjointness fails. -/
theorem not_isIndependentMatrix_const_univ {α I K : Type*} [Nonempty α] [Nonempty I]
    [Nontrivial K] : ¬ IsIndependentMatrix (fun (_ : I) (_ : K) ↦ (Set.univ : Set α)) := by
  intro hA
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨k₁, k₂, hne⟩ := exists_pair_ne K
  exact Set.disjoint_left.mp (hA.disjoint i hne) (Set.mem_univ a) (Set.mem_univ a)

/-- Concrete negative non-tautology witness on `ℕ`: the constant `Set.univ` matrix fails
`Set.IsIndependentMatrix` because row disjointness fails. -/
theorem not_isIndependentMatrix_const_univ_nat :
    ¬ IsIndependentMatrix (fun _ _ : ℕ ↦ (Set.univ : Set ℕ)) :=
  not_isIndependentMatrix_const_univ

/-- On a nonempty carrier with nontrivial column index, no matrix with two equal rows can be
independent. -/
theorem not_isIndependentMatrix_of_row_eq {α I K : Type*} [Nonempty α] [Nontrivial K]
    {A : I → K → Set α} {ξ₁ ξ₂ : I} (hξ : ξ₁ ≠ ξ₂) (hrow : A ξ₁ = A ξ₂) :
    ¬ IsIndependentMatrix A := by
  classical
  intro hA
  obtain ⟨k₁, k₂, hk⟩ := exists_pair_ne K
  let S : Finset I := {ξ₁, ξ₂}
  let p : I → K := fun ξ ↦ if ξ = ξ₁ then k₁ else k₂
  obtain ⟨x, hx⟩ := hA.nonempty_biInter S p
  have hx₁ : x ∈ A ξ₁ k₁ := by
    have hp₁ : p ξ₁ = k₁ := by simp [p]
    simpa [S, hp₁] using Set.mem_iInter.mp (Set.mem_iInter.mp hx ξ₁) (by simp [S])
  have hx₂ : x ∈ A ξ₂ k₂ := by
    have hp₂ : p ξ₂ = k₂ := by simp [p, hξ.symm]
    simpa [S, hp₂] using Set.mem_iInter.mp (Set.mem_iInter.mp hx ξ₂) (by simp [S])
  rw [← hrow] at hx₂
  exact Set.disjoint_left.mp (hA.disjoint ξ₁ hk) hx₁ hx₂

/-- Concrete negative non-tautology witness on `ℕ`: repeating the even/odd partition across
`I = Bool` produces a matrix whose rows are genuine full-cardinality partitions yet fails
independence. -/
theorem not_isIndependentMatrix_repeat_bool_nat :
    ¬ IsIndependentMatrix (fun (_ : Bool) (b : Bool) ↦
      {n : ℕ | n % 2 = if b then 0 else 1}) :=
  not_isIndependentMatrix_of_row_eq Bool.false_ne_true rfl

end Witnesses

/-! ### Engelking--Karłowicz's Theorem -/

section EngelkingKarlowicz

private lemma exists_finset_sep {α : Type u} (S : Finset (Set α)) :
    ∃ F₀ : Finset α, ∀ X ∈ S, ∀ Y ∈ S,
      X ∩ (F₀ : Set α) = Y ∩ (F₀ : Set α) → X = Y := by
  classical
  refine Finset.induction_on S ⟨∅, by simp⟩ fun X T hXT ⟨F₀, hF₀⟩ ↦ ?_
  have hdiff : ∀ Y : T, ∃ a : α, ¬ (a ∈ X ↔ a ∈ Y.val) := fun Y ↦ by
    by_contra! hall
    exact hXT ((Set.ext hall) ▸ Y.property)
  choose witness hwitness using hdiff
  let F₁ : Finset α := F₀ ∪ Finset.univ.image witness
  refine ⟨F₁, fun A hA B hB hAB ↦ ?_⟩
  have hmem_iff : ∀ a ∈ F₁, a ∈ A ↔ a ∈ B := fun a ha ↦ by
    have h := congrArg (a ∈ ·) hAB
    simpa only [eq_iff_iff, mem_inter_iff, Finset.mem_coe, ha, and_true] using h
  rcases Finset.mem_insert.mp hA with rfl | hAT <;>
    rcases Finset.mem_insert.mp hB with rfl | hBT
  · rfl
  · exact (hwitness ⟨B, hBT⟩ (hmem_iff _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).elim
  · exact (hwitness ⟨A, hAT⟩ (hmem_iff _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).symm).elim
  · refine hF₀ A hAT B hBT (Set.ext fun a ↦ ?_)
    simp only [mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨haA, haF⟩ ↦ ⟨(hmem_iff a (Finset.mem_union_left _ haF)).mp haA, haF⟩,
      fun ⟨haB, haF⟩ ↦ ⟨(hmem_iff a (Finset.mem_union_left _ haF)).mpr haB, haF⟩⟩

/-- **Engelking--Karłowicz's Theorem**: for every infinite type `α`, there exists an independent
matrix `A : Set α → α → Set α` of `2 ^ #α` partitions of `α`, each into `#α` pieces of
cardinality `#α`. -/
theorem exists_isIndependentMatrix (α : Type u) [Infinite α] :
    ∃ A : Set α → α → Set α, IsIndependentMatrix A := by
  classical
  let P : Type u := α × Σ (F : Finset α), (F.powerset → α)
  have hα_inf : ℵ₀ ≤ #α := Cardinal.infinite_iff.mp ‹Infinite α›
  have hpow_card : ∀ F : Finset α, #(F.powerset → α) = #α := fun F ↦ by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset]
    exact Cardinal.power_nat_eq hα_inf (Finset.card_pos.mpr (Finset.powerset_nonempty F))
  have hP_card : #P = #α := by
    have hsig : #(Σ (F : Finset α), (F.powerset → α)) = #α := by
      rw [Cardinal.mk_sigma, show (fun F : Finset α ↦ #(F.powerset → α)) = fun _ ↦ #α from
        funext hpow_card, Cardinal.sum_const, Cardinal.mk_finset_of_infinite α,
        Cardinal.lift_id, Cardinal.mul_eq_self hα_inf]
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hsig,
      Cardinal.mul_eq_self hα_inf]
  let e : P ≃ α := Classical.choice (Cardinal.eq.mp hP_card)
  let B : Set α → α → Set P := fun X η ↦
    {p : P | p.2.2 ⟨p.2.1.filter (· ∈ X), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩ = η}
  have hB_inter : ∀ (S : Finset (Set α)) (p : S → α),
      #((⋂ X : S, B X.val (p X)) : Set P) = #P := by
    intro S p
    refine le_antisymm (Cardinal.mk_set_le _) ?_
    obtain ⟨F₀, hF₀⟩ := exists_finset_sep S
    let h₀ : F₀.powerset → α := fun T ↦
      if h : ∃ X : S, F₀.filter (· ∈ X.val) = T.val then p h.choose else Classical.arbitrary α
    have hh₀ : ∀ X : S,
        h₀ ⟨F₀.filter (· ∈ X.val), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩ = p X := by
      intro X
      let T : F₀.powerset :=
        ⟨F₀.filter (· ∈ X.val), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      have hex : ∃ Y : S, F₀.filter (· ∈ Y.val) = T.val := ⟨X, rfl⟩
      change (if h : ∃ Y : S, F₀.filter (· ∈ Y.val) = T.val then p h.choose else _) = p X
      rw [dite_eq_left hex]
      have hfilt : F₀.filter (· ∈ hex.choose.val) = F₀.filter (· ∈ X.val) := hex.choose_spec
      have hinter_eq : hex.choose.val ∩ (F₀ : Set α) = X.val ∩ (F₀ : Set α) := by
        ext a
        simp only [mem_inter_iff, Finset.mem_coe]
        refine ⟨fun ⟨ha1, haF⟩ ↦ ⟨?_, haF⟩, fun ⟨ha1, haF⟩ ↦ ⟨?_, haF⟩⟩
        · have ha : a ∈ F₀.filter (· ∈ hex.choose.val) := Finset.mem_filter.mpr ⟨haF, ha1⟩
          rw [hfilt] at ha
          exact (Finset.mem_filter.mp ha).2
        · have ha : a ∈ F₀.filter (· ∈ X.val) := Finset.mem_filter.mpr ⟨haF, ha1⟩
          rw [← hfilt] at ha
          exact (Finset.mem_filter.mp ha).2
      have hXeq : hex.choose = X := Subtype.ext (hF₀ _ hex.choose.property _ X.property hinter_eq)
      rw [hXeq]
    let g : α → ((⋂ X : S, B X.val (p X)) : Set P) := fun u ↦
      ⟨(u, ⟨F₀, h₀⟩), Set.mem_iInter.mpr fun X ↦ hh₀ X⟩
    have hg_inj : Injective g := fun u₁ u₂ hu ↦ congrArg (fun x ↦ x.val.1) hu
    calc #P = #α := hP_card
      _ ≤ #((⋂ X : S, B X.val (p X)) : Set P) := Cardinal.mk_le_of_injective hg_inj
  have hB : IsIndependentMatrix B := by
    refine ⟨fun X ↦ ⟨?_, ?_, ?_⟩, hB_inter⟩
    · intro η₁ η₂ hne
      exact Set.disjoint_left.mpr fun q hq₁ hq₂ ↦ hne (hq₁.symm.trans hq₂)
    · ext q
      simp [B]
    · intro η
      have hsingle : (⋂ Y : ({X} : Finset (Set α)), B Y.val η) = B X η := by
        ext q
        simp
      rw [← hsingle]
      exact hB_inter {X} (fun _ ↦ η)
  exact ⟨fun X η ↦ e '' B X η, (isIndependentMatrix_image_equiv_iff e B).mpr hB⟩

/-- Continuum-sized independent matrix on `ℕ`: there exists an independent matrix of `𝔠`
partitions of `ℕ`, each into `ℕ`-many infinite pieces. -/
theorem exists_isIndependentMatrix_nat_continuum :
    ∃ A : (𝔠 : Cardinal.{0}).ord.ToType → ℕ → Set ℕ, IsIndependentMatrix A := by
  obtain ⟨A₀, hA₀⟩ := exists_isIndependentMatrix ℕ
  have hcard : #((𝔠 : Cardinal.{0}).ord.ToType) = #(Set ℕ) := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_set, Cardinal.mk_denumerable,
      Cardinal.two_power_aleph0]
  let e : (𝔠 : Cardinal.{0}).ord.ToType ≃ Set ℕ := Classical.choice (Cardinal.eq.mp hcard)
  exact ⟨fun i n ↦ A₀ (e i) n, hA₀.comp_injective e.injective⟩

end EngelkingKarlowicz

end Set

namespace Cardinal

/-- **Engelking--Karłowicz's Theorem** (cardinal form): for every infinite cardinal `κ ≥ ℵ₀`,
there exists an independent matrix
`A : (2 ^ κ).ord.ToType → κ.ord.ToType → Set κ.ord.ToType`. -/
theorem exists_isIndependentMatrix {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ A : ((2 : Cardinal.{u}) ^ κ).ord.ToType → κ.ord.ToType → Set κ.ord.ToType,
      Set.IsIndependentMatrix A := by
  have hinf : Infinite κ.ord.ToType :=
    Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_ord_toType])
  obtain ⟨A₀, hA₀⟩ := Set.exists_isIndependentMatrix κ.ord.ToType
  have hcard : #(((2 : Cardinal.{u}) ^ κ).ord.ToType) = #(Set κ.ord.ToType) := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_set, Cardinal.mk_ord_toType]
  let e : ((2 : Cardinal.{u}) ^ κ).ord.ToType ≃ Set κ.ord.ToType :=
    Classical.choice (Cardinal.eq.mp hcard)
  exact ⟨fun i η ↦ A₀ (e i) η, hA₀.comp_injective e.injective⟩

end Cardinal
