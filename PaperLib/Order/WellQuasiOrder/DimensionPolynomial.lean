module

public import PaperLib.Order.WellQuasiOrder.ForbiddenBasis
public import PaperLib.RingTheory.MvPolynomial.PolyaBasis
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Card

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Partitioned Dickson–Kolchin–KLMP Dimension Polynomials

Given finite variable and block index types `σ` and `τ` together with a partition map
`part : σ → τ`, this module develops the combinatorial and algebraic theory of multivariate
dimension polynomials associated to subsets `A : Set (σ → ℕ)`:

1. **Partitioned avoiding multi-indices and box counting**: for `A : Set (σ → ℕ)`, the avoiding
   set `Order.avoidingMultiIndices A = (upperClosure A : Set (σ → ℕ))ᶜ` is downward-closed with
   finite minimal obstruction basis `Order.minimalObstructions (Order.avoidingMultiIndices A)` by
   Dickson's lemma (`Pi.wellQuasiOrderedLE`). Inside the partitioned box
   `Order.boundedMultiIndices part r`, the cardinality is
   `∏ j, (r j + blockCard part j).choose (blockCard part j)`, and the avoiding count
   `Order.avoidingCount part A r` depends only on `Order.avoidingMultiIndices A` and agrees with
   that of any forbidden basis `F`.
2. **Explicit inclusion–exclusion dimension polynomial (`Order.dimensionPolyIE`)**: for any finite
   `F : Finset (σ → ℕ)`, `Order.dimensionPolyIE part F : MvPolynomial τ ℚ` is an alternating sum
   of products of shifted binomial polynomials, lies in `MvPolynomial.mvIntValuedInt τ`, has
   coordinate degree at most `Order.blockCard part j` in `X j` and total degree at most
   `Fintype.card σ`, and evaluates at `Nat.cast ∘ r` to `Order.avoidingCount part F r` whenever
   `∀ j, Order.blockSup part F j ≤ r j`.
3. **Existence, uniqueness, degree, and vanishing (`Order.dimensionPoly`,
   `Order.existsUnique_dimensionPoly`, `Order.dimensionPoly_spec`)**: taking `F` to be the finite
   antichain of minimal obstructions produces the canonical multivariate dimension polynomial
   `Order.dimensionPoly part A`, uniquely determined by eventual agreement with
   `Order.avoidingCount part A r`. Under `[Nonempty σ]`, its total degree equals `Fintype.card σ`
   iff `A = ∅`, and it vanishes identically iff `(0 : σ → ℕ) ∈ A`.
4. **Examples and sharpness of hypotheses**: concrete computations on `Fin 2` and `Fin 3 → Fin 2`,
   together with a `Fin 0` example showing that `[Nonempty σ]` cannot be dropped from the
   maximal-degree characterization.

## Main declarations

* `Order.blockCard`, `Order.sum_blockCard`: block sizes of a partition `part : σ → τ`.
* `Order.avoidingMultiIndices`, `Order.finite_minimalObstructions_avoiding`: downward-closed
  avoiding locus and finiteness of its minimal obstruction basis.
* `Order.boundedMultiIndices`, `Order.boundedMultiIndicesEquiv`, `Order.ncard_boundedMultiIndices`:
  partitioned multi-index simplex box and its stars-and-bars cardinality.
* `Order.avoidingCount`, `Order.avoidingCount_eq_avoidingCount_minimalObstructions`: partitioned
  avoiding multi-index counting function and invariance under replacing `A` by a forbidden basis.
* `Order.blockSup`, `Order.dimensionPolyIE`, `Order.avoidingCount_eq_eval_dimensionPolyIE`:
  explicit inclusion–exclusion dimension polynomial for a finite forbidden basis.
* `Order.dimensionPoly`, `Order.existsUnique_dimensionPoly`, `Order.dimensionPoly_spec`:
  canonical existence, uniqueness, integrality, degree bounds, maximal-degree criterion, and
  vanishing characterization.

## References

* Alexander Levin, *Multivariate Bernstein-type Polynomials of Finitely Generated D-Modules*,
  arXiv:2404.02069 (2024) (source licensed under CC0 1.0).
-/

public section

namespace Order

section PartitionAndCounting

variable {σ τ : Type*}

/-- The number of variables in `σ` belonging to the `j`-th block `part ⁻¹' {j}`. -/
def blockCard [Fintype σ] [DecidableEq τ] (part : σ → τ) (j : τ) : ℕ :=
  (Finset.univ.filter fun i : σ ↦ part i = j).card

/-- Definitional formula for `Order.blockCard`. -/
theorem blockCard_def [Fintype σ] [DecidableEq τ] (part : σ → τ) (j : τ) :
    blockCard part j = (Finset.univ.filter fun i : σ ↦ part i = j).card := by
  rfl

/-- `Order.blockCard part j` equals the subtype cardinality `Fintype.card {i : σ // part i = j}`.
-/
theorem blockCard_eq_card_subtype [Fintype σ] [DecidableEq τ] (part : σ → τ) (j : τ) :
    blockCard part j = Fintype.card {i : σ // part i = j} := by
  rw [blockCard_def, Fintype.card_subtype]

/-- The block cardinalities of a partition `part : σ → τ` sum to `Fintype.card σ`. -/
theorem sum_blockCard [Fintype σ] [Fintype τ] [DecidableEq τ] (part : σ → τ) :
    ∑ j : τ, blockCard part j = Fintype.card σ := by
  simp only [blockCard_def]
  rw [← Finset.card_univ (α := σ)]
  exact (Finset.card_eq_sum_card_fiberwise (f := part) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The set of multi-indices `v : σ → ℕ` avoiding every element of `A : Set (σ → ℕ)` from above,
defined as the complement of the upper closure of `A`. -/
def avoidingMultiIndices (A : Set (σ → ℕ)) : Set (σ → ℕ) :=
  (upperClosure A : Set (σ → ℕ))ᶜ

/-- Definitional formula for `Order.avoidingMultiIndices`. -/
theorem avoidingMultiIndices_def (A : Set (σ → ℕ)) :
    avoidingMultiIndices A = (upperClosure A : Set (σ → ℕ))ᶜ := by
  rfl

/-- `Order.avoidingMultiIndices A` equals `(upperClosure A : Set (σ → ℕ))ᶜ`. -/
theorem avoidingMultiIndices_eq_compl_upperClosure (A : Set (σ → ℕ)) :
    avoidingMultiIndices A = (upperClosure A : Set (σ → ℕ))ᶜ := by
  rfl

/-- A multi-index `v : σ → ℕ` lies in `Order.avoidingMultiIndices A` iff no `a ∈ A` satisfies
`a ≤ v`. -/
theorem mem_avoidingMultiIndices_iff {A : Set (σ → ℕ)} {v : σ → ℕ} :
    v ∈ avoidingMultiIndices A ↔ ∀ a ∈ A, ¬ a ≤ v := by
  simp only [avoidingMultiIndices_def, Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure,
    not_exists, not_and]

/-- The avoiding set of the empty subset `∅ : Set (σ → ℕ)` is `Set.univ`. -/
@[simp]
theorem avoidingMultiIndices_empty :
    avoidingMultiIndices (∅ : Set (σ → ℕ)) = Set.univ := by
  ext v
  simp [mem_avoidingMultiIndices_iff]

/-- `Order.avoidingMultiIndices A` is empty iff `(0 : σ → ℕ) ∈ A`. -/
theorem avoidingMultiIndices_eq_empty_iff {A : Set (σ → ℕ)} :
    avoidingMultiIndices A = ∅ ↔ (0 : σ → ℕ) ∈ A := by
  constructor
  · intro h
    have h0 : (0 : σ → ℕ) ∉ avoidingMultiIndices A := by
      rw [h]
      exact Set.notMem_empty 0
    rw [mem_avoidingMultiIndices_iff] at h0
    push Not at h0
    rcases h0 with ⟨a, ha, ha0⟩
    have haz : a = 0 := le_antisymm ha0 (fun _ ↦ Nat.zero_le _)
    exact haz ▸ ha
  · intro h0
    ext v
    simp only [mem_avoidingMultiIndices_iff, Set.mem_empty_iff_false, iff_false, not_forall,
      not_not]
    exact ⟨0, h0, fun _ ↦ Nat.zero_le _⟩

/-- `Order.avoidingMultiIndices A` is a lower set in `σ → ℕ`. -/
theorem isLowerSet_avoidingMultiIndices (A : Set (σ → ℕ)) :
    IsLowerSet (avoidingMultiIndices A) := by
  rw [avoidingMultiIndices_def]
  exact (upperClosure A).upper.compl

/-- `A` is a forbidden basis for `Order.avoidingMultiIndices A`. -/
theorem isForbiddenBasis_avoidingMultiIndices (A : Set (σ → ℕ)) :
    IsForbiddenBasis (avoidingMultiIndices A) A :=
  isForbiddenBasis_iff_eq_compl_upperClosure.mpr (avoidingMultiIndices_def A)

/-- When `σ` is finite, `Order.minimalObstructions (Order.avoidingMultiIndices A)` is a forbidden
basis for `Order.avoidingMultiIndices A`. -/
theorem isForbiddenBasis_minimalObstructions_avoiding [Finite σ] (A : Set (σ → ℕ)) :
    IsForbiddenBasis (avoidingMultiIndices A) (minimalObstructions (avoidingMultiIndices A)) :=
  isForbiddenBasis_minimalObstructions (isLowerSet_avoidingMultiIndices A)

/-- **Dickson's finiteness theorem for minimal obstructions**: when `σ` is finite, the set of
minimal obstructions of `Order.avoidingMultiIndices A` is finite. -/
theorem finite_minimalObstructions_avoiding [Finite σ] (A : Set (σ → ℕ)) :
    (minimalObstructions (avoidingMultiIndices A)).Finite :=
  finite_minimalObstructions (avoidingMultiIndices A)

/-- Every minimal obstruction of `Order.avoidingMultiIndices A` belongs to `A`. -/
theorem minimalObstructions_avoiding_subset (A : Set (σ → ℕ)) :
    minimalObstructions (avoidingMultiIndices A) ⊆ A := by
  intro x hx
  have hxnot : x ∉ avoidingMultiIndices A := hx.notMem
  rw [mem_avoidingMultiIndices_iff] at hxnot
  push Not at hxnot
  rcases hxnot with ⟨a, ha, hax⟩
  have hxa : ¬ a < x := fun hlt ↦
    (mem_avoidingMultiIndices_iff.mp (hx.mem_of_lt hlt)) a ha le_rfl
  have heq : a = x := le_antisymm hax fun i ↦ by
    by_contra! hlt
    exact hxa (lt_of_le_not_ge hax fun hle ↦ (hle i).not_gt hlt)
  exact heq ▸ ha

/-- The partitioned multi-index box of `v : σ → ℕ` whose coordinate sum on each block
`part ⁻¹' {j}` is at most `r j`. -/
def boundedMultiIndices [Fintype σ] [DecidableEq τ] (part : σ → τ) (r : τ → ℕ) : Set (σ → ℕ) :=
  {v : σ → ℕ | ∀ j : τ, (∑ i ∈ Finset.univ.filter fun i ↦ part i = j, v i) ≤ r j}

/-- Definitional formula for `Order.boundedMultiIndices`. -/
theorem boundedMultiIndices_def [Fintype σ] [DecidableEq τ] (part : σ → τ) (r : τ → ℕ) :
    boundedMultiIndices part r =
      {v : σ → ℕ | ∀ j : τ, (∑ i ∈ Finset.univ.filter fun i ↦ part i = j, v i) ≤ r j} := by
  rfl

/-- Membership characterization of `Order.boundedMultiIndices`. -/
theorem mem_boundedMultiIndices_iff [Fintype σ] [DecidableEq τ] {part : σ → τ} {r : τ → ℕ}
    {v : σ → ℕ} :
    v ∈ boundedMultiIndices part r ↔
      ∀ j : τ, (∑ i ∈ Finset.univ.filter fun i ↦ part i = j, v i) ≤ r j := by
  rw [boundedMultiIndices_def]
  rfl

/-- The zero multi-index belongs to `Order.boundedMultiIndices part r` for every `r`. -/
theorem zero_mem_boundedMultiIndices [Fintype σ] [DecidableEq τ] (part : σ → τ) (r : τ → ℕ) :
    (0 : σ → ℕ) ∈ boundedMultiIndices part r := by
  intro j
  simp

/-- `Order.boundedMultiIndices part r` is monotone in the bound `r`. -/
theorem boundedMultiIndices_mono [Fintype σ] [DecidableEq τ] (part : σ → τ) {r₁ r₂ : τ → ℕ}
    (h : r₁ ≤ r₂) : boundedMultiIndices part r₁ ⊆ boundedMultiIndices part r₂ :=
  fun _ hv j ↦ (mem_boundedMultiIndices_iff.mp hv j).trans (h j)

/-- Every partitioned multi-index box `Order.boundedMultiIndices part r` is finite. -/
theorem finite_boundedMultiIndices [Fintype σ] [DecidableEq τ] (part : σ → τ) (r : τ → ℕ) :
    (boundedMultiIndices part r).Finite := by
  have hsub : boundedMultiIndices part r ⊆ {v : σ → ℕ | ∀ i : σ, v i ∈ Set.Iic (r (part i))} := by
    intro v hv i
    have hi : i ∈ Finset.univ.filter fun x : σ ↦ part x = part i := by simp
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans
      (mem_boundedMultiIndices_iff.mp hv (part i))
  exact (Set.Finite.pi' fun i ↦ Set.finite_le_nat (r (part i))).subset hsub

private noncomputable def boundedSumEquivSym {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    {w : α → ℕ // ∑ x, w x ≤ n} ≃ Sym (Option α) n :=
  let e₁ : {w : α → ℕ // ∑ x, w x ≤ n} ≃ {P : Option α → ℕ // ∑ x, P x = n} :=
    { toFun := fun w ↦
        ⟨fun x ↦ Option.casesOn x (n - ∑ y, w.val y) w.val, by
          have hw := w.property
          rw [Fintype.sum_option]
          dsimp only
          omega⟩
      invFun := fun P ↦
        ⟨fun x ↦ P.val (some x), by
          have hP := P.property
          rw [Fintype.sum_option] at hP
          change ∑ y, P.val (some y) ≤ n
          omega⟩
      left_inv := fun w ↦ by
        ext x
        rfl
      right_inv := fun P ↦ by
        ext x
        cases x with
        | none =>
          have hP := P.property
          rw [Fintype.sum_option] at hP
          change n - ∑ y, P.val (some y) = P.val none
          change P.val none + ∑ y, P.val (some y) = n at hP
          omega
        | some y => rfl }
  e₁.trans (Sym.equivNatSumOfFintype (Option α) n).symm

/-- Bijection between `Order.boundedMultiIndices part r` and products of symmetric powers
`∀ j : τ, Sym (Option {i : σ // part i = j}) (r j)`. -/
noncomputable def boundedMultiIndicesEquiv [Fintype σ] [DecidableEq τ]
    (part : σ → τ) (r : τ → ℕ) :
    {v // v ∈ boundedMultiIndices part r} ≃
      ∀ j : τ, Sym (Option {i : σ // part i = j}) (r j) := by
  classical
  let eBlock : {v // v ∈ boundedMultiIndices part r} ≃
      ∀ j : τ, {w : {i : σ // part i = j} → ℕ // ∑ x, w x ≤ r j} :=
    { toFun := fun v j ↦
        ⟨fun x ↦ v.val x.val, by
          have hv := mem_boundedMultiIndices_iff.mp v.property j
          rw [Finset.sum_subtype (Finset.univ.filter fun i : σ ↦ part i = j)
            (p := fun i ↦ part i = j) (fun _ ↦ by simp) (fun i ↦ v.val i)] at hv
          exact hv⟩
      invFun := fun u ↦
        ⟨fun i ↦ (u (part i)).val ⟨i, rfl⟩, mem_boundedMultiIndices_iff.mpr fun j ↦ by
          have hu := (u j).property
          have heq : ∑ i ∈ Finset.univ.filter (fun i : σ ↦ part i = j),
              (u (part i)).val ⟨i, rfl⟩ = ∑ x : {i : σ // part i = j}, (u j).val x := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
              (fun x _ ↦ ⟨x.val, by simp [x.property], rfl⟩) fun i hi ↦ ?_
            have hpi : part i = j := (Finset.mem_filter.mp hi).2
            subst hpi
            rfl
          exact heq.le.trans hu⟩
      left_inv := fun v ↦ by
        ext i
        rfl
      right_inv := fun u ↦ by
        ext j x
        rcases x with ⟨i, hi⟩
        subst hi
        rfl }
  exact eBlock.trans (Equiv.piCongrRight fun j ↦ boundedSumEquivSym (r j))

/-- **Stars-and-bars cardinality of a partitioned multi-index box**:
`(Order.boundedMultiIndices part r).ncard =
∏ j : τ, (r j + Order.blockCard part j).choose (Order.blockCard part j)`. -/
theorem ncard_boundedMultiIndices [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (r : τ → ℕ) :
    (boundedMultiIndices part r).ncard =
      ∏ j : τ, (r j + blockCard part j).choose (blockCard part j) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (boundedMultiIndicesEquiv part r),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Sym.card_sym_eq_choose, Fintype.card_option, ← blockCard_eq_card_subtype,
    Nat.add_right_comm, Nat.add_sub_cancel, add_comm (blockCard part j) (r j),
    Nat.choose_symm_add]

/-- The number of multi-indices in the partitioned box `Order.boundedMultiIndices part r` that avoid
every element of `A : Set (σ → ℕ)`. -/
noncomputable def avoidingCount [Fintype σ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) (r : τ → ℕ) : ℕ :=
  Set.ncard (avoidingMultiIndices A ∩ boundedMultiIndices part r)

/-- Definitional formula for `Order.avoidingCount`. -/
theorem avoidingCount_def [Fintype σ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) (r : τ → ℕ) :
    avoidingCount part A r = Set.ncard (avoidingMultiIndices A ∩ boundedMultiIndices part r) := by
  rfl

/-- For `A = ∅`, `Order.avoidingCount part ∅ r` equals the full box cardinality. -/
theorem avoidingCount_empty [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (r : τ → ℕ) :
    avoidingCount part (∅ : Set (σ → ℕ)) r =
      ∏ j : τ, (r j + blockCard part j).choose (blockCard part j) := by
  rw [avoidingCount_def, avoidingMultiIndices_empty, Set.univ_inter, ncard_boundedMultiIndices]

/-- When `(0 : σ → ℕ) ∈ A`, `Order.avoidingCount part A r = 0` for every `r`. -/
theorem avoidingCount_eq_zero_of_zero_mem [Fintype σ] [DecidableEq τ]
    (part : σ → τ) {A : Set (σ → ℕ)} (h0 : (0 : σ → ℕ) ∈ A) (r : τ → ℕ) :
    avoidingCount part A r = 0 := by
  rw [avoidingCount_def, avoidingMultiIndices_eq_empty_iff.mpr h0, Set.empty_inter, Set.ncard_empty]

/-- Equal avoiding loci yield equal avoiding counts. -/
theorem avoidingCount_eq_of_avoidingMultiIndices_eq [Fintype σ] [DecidableEq τ]
    (part : σ → τ) {A B : Set (σ → ℕ)} (h : avoidingMultiIndices A = avoidingMultiIndices B)
    (r : τ → ℕ) :
    avoidingCount part A r = avoidingCount part B r := by
  rw [avoidingCount_def, avoidingCount_def, h]

/-- Replacing `A` by any forbidden basis `F` for `Order.avoidingMultiIndices A` preserves
`Order.avoidingCount`. -/
theorem avoidingCount_eq_of_isForbiddenBasis [Fintype σ] [DecidableEq τ]
    (part : σ → τ) {A F : Set (σ → ℕ)} (hF : IsForbiddenBasis (avoidingMultiIndices A) F)
    (r : τ → ℕ) :
    avoidingCount part A r = avoidingCount part F r := by
  refine avoidingCount_eq_of_avoidingMultiIndices_eq part ?_ r
  rw [isForbiddenBasis_iff_eq_compl_upperClosure.mp hF, avoidingMultiIndices_eq_compl_upperClosure]

/-- `Order.avoidingCount part A r` coincides with the avoiding count of the finite minimal
obstruction basis `Order.minimalObstructions (Order.avoidingMultiIndices A)`. -/
theorem avoidingCount_eq_avoidingCount_minimalObstructions [Fintype σ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) (r : τ → ℕ) :
    avoidingCount part A r = avoidingCount part (minimalObstructions (avoidingMultiIndices A)) r :=
  avoidingCount_eq_of_isForbiddenBasis part (isForbiddenBasis_minimalObstructions_avoiding A) r

/-- `Order.avoidingCount` is antitone in `A`. -/
theorem avoidingCount_mono_left [Fintype σ] [DecidableEq τ] (part : σ → τ) {A B : Set (σ → ℕ)}
    (hAB : A ⊆ B) (r : τ → ℕ) :
    avoidingCount part B r ≤ avoidingCount part A r := by
  refine Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_)
    ((finite_boundedMultiIndices part r).subset Set.inter_subset_right)
  intro v hv
  rw [mem_avoidingMultiIndices_iff] at hv ⊢
  exact fun a ha ↦ hv a (hAB ha)

/-- `Order.avoidingCount` is monotone in `r`. -/
theorem avoidingCount_mono_right [Fintype σ] [DecidableEq τ] (part : σ → τ) (A : Set (σ → ℕ))
    {r₁ r₂ : τ → ℕ} (hr : r₁ ≤ r₂) :
    avoidingCount part A r₁ ≤ avoidingCount part A r₂ :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (boundedMultiIndices_mono part hr))
    ((finite_boundedMultiIndices part r₂).subset Set.inter_subset_right)

end PartitionAndCounting

section InclusionExclusionPoly

variable {σ τ : Type*}

/-- Block coordinate-supremum degree of a finite family `S : Finset (σ → ℕ)` on the `j`-th block
`part ⁻¹' {j}`. When `S = ∅`, `blockSup part ∅ j = 0`. -/
def blockSup [Fintype σ] [DecidableEq τ] (part : σ → τ) (S : Finset (σ → ℕ)) (j : τ) : ℕ :=
  ∑ i ∈ Finset.univ.filter fun i : σ ↦ part i = j, S.sup fun a ↦ a i

/-- Definitional formula for `Order.blockSup`. -/
theorem blockSup_def [Fintype σ] [DecidableEq τ] (part : σ → τ) (S : Finset (σ → ℕ)) (j : τ) :
    blockSup part S j = ∑ i ∈ Finset.univ.filter fun i : σ ↦ part i = j, S.sup fun a ↦ a i := by
  rfl

/-- The block supremum of the empty family vanishes. -/
@[simp]
theorem blockSup_empty [Fintype σ] [DecidableEq τ] (part : σ → τ) (j : τ) :
    blockSup part ∅ j = 0 := by
  simp [blockSup_def]

/-- The block supremum of a singleton `{a}` is the block coordinate sum of `a`. -/
theorem blockSup_singleton [Fintype σ] [DecidableEq τ] (part : σ → τ) (a : σ → ℕ) (j : τ) :
    blockSup part {a} j = ∑ i ∈ Finset.univ.filter fun i : σ ↦ part i = j, a i := by
  simp [blockSup_def]

/-- `Order.blockSup` is monotone in `S : Finset (σ → ℕ)`. -/
theorem blockSup_mono [Fintype σ] [DecidableEq τ] (part : σ → τ) {S T : Finset (σ → ℕ)}
    (hST : S ⊆ T) (j : τ) : blockSup part S j ≤ blockSup part T j := by
  simp only [blockSup_def]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sup_mono hST

/-- The explicit inclusion–exclusion multivariate dimension polynomial `Order.dimensionPolyIE` of a
finite obstruction set `F : Finset (σ → ℕ)` relative to `part : σ → τ`. -/
noncomputable def dimensionPolyIE [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) : MvPolynomial τ ℚ :=
  ∑ S ∈ F.powerset, (-1 : ℚ) ^ S.card •
    ∏ j : τ, Ring.choose
      (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ) -
        (blockSup part S j : MvPolynomial τ ℚ))
      (blockCard part j)

/-- Definitional powerset-sum formula for `Order.dimensionPolyIE`. -/
theorem dimensionPolyIE_def [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) :
    dimensionPolyIE part F =
      ∑ S ∈ F.powerset, (-1 : ℚ) ^ S.card •
        ∏ j : τ, Ring.choose
          (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ) -
            (blockSup part S j : MvPolynomial τ ℚ))
          (blockCard part j) := by
  rfl

/-- Subset-subtype sum presentation of `Order.dimensionPolyIE`. -/
theorem dimensionPolyIE_eq_sum_univ [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) :
    dimensionPolyIE part F =
      ∑ S ∈ (Finset.univ : Finset (Finset F)), (-1 : ℚ) ^ S.card •
        ∏ j : τ, Ring.choose
          (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ) -
            (blockSup part (S.image Subtype.val) j : MvPolynomial τ ℚ))
          (blockCard part j) := by
  rw [dimensionPolyIE_def]
  refine (Finset.sum_bij (fun S _ ↦ S.image Subtype.val) ?_ ?_ ?_ ?_).symm
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro S₁ _ S₂ _ heq
    ext x
    have hx : x.val ∈ S₁.image Subtype.val ↔ x.val ∈ S₂.image Subtype.val := by rw [heq]
    simpa [Finset.mem_image, Subtype.val_injective.eq_iff] using hx
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨T.subtype (· ∈ F), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hT hx, hx⟩⟩
  · intro S _
    rw [Finset.card_image_of_injective _ Subtype.val_injective]

/-- For `F = ∅`, `Order.dimensionPolyIE` simplifies to the box-cardinality product polynomial. -/
theorem dimensionPolyIE_empty [Fintype σ] [Fintype τ] [DecidableEq τ] (part : σ → τ) :
    dimensionPolyIE part ∅ =
      ∏ j : τ, Ring.choose (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ))
        (blockCard part j) := by
  simp [dimensionPolyIE_def]

private lemma ringChoose_X_add_nat_sub_nat_mem_mvIntValuedInt (j : τ) (k m n : ℕ) :
    Ring.choose (MvPolynomial.X j + (m : MvPolynomial τ ℚ) - (n : MvPolynomial τ ℚ)) k ∈
      MvPolynomial.mvIntValuedInt τ := by
  intro z
  have heval : MvPolynomial.eval (Int.cast ∘ z)
      (Ring.choose (MvPolynomial.X j + (m : MvPolynomial τ ℚ) - (n : MvPolynomial τ ℚ)) k) =
      ((Ring.choose (z j + (m : ℤ) - (n : ℤ)) k : ℤ) : ℚ) := by
    have hmap := Ring.map_choose (MvPolynomial.eval (Int.cast ∘ z : τ → ℚ))
      (MvPolynomial.X j + (m : MvPolynomial τ ℚ) - (n : MvPolynomial τ ℚ)) k
    rw [hmap]
    simp only [map_sub, map_add, MvPolynomial.eval_X, map_natCast, Function.comp_apply]
    have hint := Ring.map_choose (Int.castRingHom ℚ) (z j + (m : ℤ) - (n : ℤ)) k
    simpa using hint.symm
  refine ⟨Ring.choose (z j + (m : ℤ) - (n : ℤ)) k, ?_⟩
  have hfn : (algebraMap ℤ ℚ ∘ z) = (Int.cast ∘ z) := rfl
  rw [hfn, heval]
  rfl

/-- Every inclusion–exclusion dimension polynomial `Order.dimensionPolyIE part F` belongs to the
integer-valued polynomial ring `MvPolynomial.mvIntValuedInt τ`. -/
theorem dimensionPolyIE_mem_mvIntValuedInt [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) :
    dimensionPolyIE part F ∈ MvPolynomial.mvIntValuedInt τ := by
  rw [dimensionPolyIE_def]
  refine Subalgebra.sum_mem _ fun S _ ↦ ?_
  have hsign : ((-1 : ℚ) ^ S.card) = ((((-1 : ℤ) ^ S.card : ℤ) : ℚ)) := by push_cast; rfl
  rw [hsign, Int.cast_smul_eq_zsmul ℚ]
  refine Subalgebra.zsmul_mem _ ?_ ((-1 : ℤ) ^ S.card)
  exact Subalgebra.prod_mem _ fun j _ ↦
    ringChoose_X_add_nat_sub_nat_mem_mvIntValuedInt j (blockCard part j) (blockCard part j)
      (blockSup part S j)

private lemma degreeOf_ringChoose_X_add_C_le [DecidableEq τ] (i j : τ) (c : ℚ) (k : ℕ) :
    (Ring.choose (MvPolynomial.X j + MvPolynomial.C c) k).degreeOf i ≤
      if i = j then k else 0 := by
  have hfac : Ring.choose (MvPolynomial.X j + MvPolynomial.C c) k =
      (k.factorial : ℚ)⁻¹ •
        (descPochhammer ℤ k).smeval (MvPolynomial.X j + MvPolynomial.C c) := by
    rw [Ring.descPochhammer_eq_factorial_smul_choose, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [hfac, MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
  clear hfac
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    have hsub : ((Polynomial.X - (k : Polynomial ℤ)).smeval
        (MvPolynomial.X j + MvPolynomial.C c)).degreeOf i ≤ if i = j then 1 else 0 := by
      have heq : (Polynomial.X - (k : Polynomial ℤ)).smeval
          (MvPolynomial.X j + MvPolynomial.C c) =
          MvPolynomial.X j + MvPolynomial.C (c - (k : ℚ)) := by
        simp [Polynomial.smeval_sub, Polynomial.smeval_natCast, add_sub_assoc]
      rw [heq]
      refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
      rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C, max_zero]
    refine (add_le_add ih hsub).trans ?_
    split_ifs <;> omega

private lemma totalDegree_ringChoose_X_add_C_le (j : τ) (c : ℚ) (k : ℕ) :
    (Ring.choose (MvPolynomial.X j + MvPolynomial.C c) k).totalDegree ≤ k := by
  have hfac : Ring.choose (MvPolynomial.X j + MvPolynomial.C c) k =
      (k.factorial : ℚ)⁻¹ •
        (descPochhammer ℤ k).smeval (MvPolynomial.X j + MvPolynomial.C c) := by
    rw [Ring.descPochhammer_eq_factorial_smul_choose, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [hfac]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  clear hfac
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsub : ((Polynomial.X - (k : Polynomial ℤ)).smeval
        (MvPolynomial.X j + MvPolynomial.C c)).totalDegree ≤ 1 := by
      have heq : (Polynomial.X - (k : Polynomial ℤ)).smeval
          (MvPolynomial.X j + MvPolynomial.C c) =
          MvPolynomial.X j + MvPolynomial.C (c - (k : ℚ)) := by
        simp [Polynomial.smeval_sub, Polynomial.smeval_natCast, add_sub_assoc]
      rw [heq]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
      exact max_le le_rfl (Nat.zero_le 1)
    exact add_le_add ih hsub

/-- For every block `j : τ`, the coordinate degree of `Order.dimensionPolyIE part F` in `X j` is
at most `Order.blockCard part j`. -/
theorem degreeOf_dimensionPolyIE_le [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) (j : τ) :
    (dimensionPolyIE part F).degreeOf j ≤ blockCard part j := by
  rw [dimensionPolyIE_def]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
  refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  calc
    ∑ j' : τ, (Ring.choose (MvPolynomial.X j' + (blockCard part j' : MvPolynomial τ ℚ) -
        (blockSup part S j' : MvPolynomial τ ℚ)) (blockCard part j')).degreeOf j
      ≤ ∑ j' : τ, (if j = j' then blockCard part j' else 0) := by
        refine Finset.sum_le_sum fun j' _ ↦ ?_
        have harg : MvPolynomial.X j' + (blockCard part j' : MvPolynomial τ ℚ) -
            (blockSup part S j' : MvPolynomial τ ℚ) =
            MvPolynomial.X j' + MvPolynomial.C ((blockCard part j' : ℚ) - blockSup part S j') := by
          simp [add_sub_assoc]
        rw [harg]
        exact degreeOf_ringChoose_X_add_C_le j j' _ (blockCard part j')
    _ = blockCard part j := by simp

/-- The total degree of `Order.dimensionPolyIE part F` is at most `Fintype.card σ`. -/
theorem totalDegree_dimensionPolyIE_le [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) :
    (dimensionPolyIE part F).totalDegree ≤ Fintype.card σ := by
  rw [dimensionPolyIE_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun S _ ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j : τ, (Ring.choose (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ) -
        (blockSup part S j : MvPolynomial τ ℚ)) (blockCard part j)).totalDegree
      ≤ ∑ j : τ, blockCard part j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have harg : MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ) -
            (blockSup part S j : MvPolynomial τ ℚ) =
            MvPolynomial.X j + MvPolynomial.C ((blockCard part j : ℚ) - blockSup part S j) := by
          simp [add_sub_assoc]
        rw [harg]
        exact totalDegree_ringChoose_X_add_C_le j _ (blockCard part j)
    _ = Fintype.card σ := sum_blockCard part

private lemma card_finset_inf_eq_ncard_avoiding [Fintype σ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) (r : τ → ℕ) :
    let _ : Fintype {v // v ∈ boundedMultiIndices part r} :=
      (finite_boundedMultiIndices part r).fintype
    let E : (σ → ℕ) → Finset {v // v ∈ boundedMultiIndices part r} :=
      fun a ↦ Finset.univ.filter fun v ↦ a ≤ v.val
    (F.inf fun a ↦ (E a)ᶜ).card = avoidingCount part (F : Set (σ → ℕ)) r := by
  classical
  let _ : Fintype {v // v ∈ boundedMultiIndices part r} :=
    (finite_boundedMultiIndices part r).fintype
  let E : (σ → ℕ) → Finset {v // v ∈ boundedMultiIndices part r} :=
    fun a ↦ Finset.univ.filter fun v ↦ a ≤ v.val
  rw [avoidingCount_def, ← Nat.card_coe_set_eq]
  change (F.inf fun a ↦ (E a)ᶜ).card = _
  rw [← Fintype.card_coe (F.inf fun a ↦ (E a)ᶜ), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := fun v ↦ ⟨v.val.val, ?_, v.val.property⟩
      invFun := fun v ↦ ⟨⟨v.val, v.property.2⟩, ?_⟩
      left_inv := fun v ↦ by ext; rfl
      right_inv := fun v ↦ by ext; rfl }
  · have hv := v.property
    rw [Finset.mem_inf] at hv
    rw [mem_avoidingMultiIndices_iff]
    intro a ha
    have hva := hv a ha
    simpa [E, Finset.mem_compl, Finset.mem_filter] using hva
  · rw [Finset.mem_inf]
    intro a ha
    have hv := mem_avoidingMultiIndices_iff.mp v.property.1 a ha
    simpa [E, Finset.mem_compl, Finset.mem_filter] using hv

private lemma card_finset_inf_subset_eq_prod_choose [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) {F S : Finset (σ → ℕ)} (hSF : S ⊆ F) {r : τ → ℕ}
    (hr : ∀ j : τ, blockSup part F j ≤ r j) :
    let _ : Fintype {v // v ∈ boundedMultiIndices part r} :=
      (finite_boundedMultiIndices part r).fintype
    let E : (σ → ℕ) → Finset {v // v ∈ boundedMultiIndices part r} :=
      fun a ↦ Finset.univ.filter fun v ↦ a ≤ v.val
    (S.inf E).card =
      ∏ j : τ, ((r j - blockSup part S j) + blockCard part j).choose (blockCard part j) := by
  classical
  let _ : Fintype {v // v ∈ boundedMultiIndices part r} :=
    (finite_boundedMultiIndices part r).fintype
  let E : (σ → ℕ) → Finset {v // v ∈ boundedMultiIndices part r} :=
    fun a ↦ Finset.univ.filter fun v ↦ a ≤ v.val
  let s : σ → ℕ := fun i ↦ S.sup fun a ↦ a i
  let r' : τ → ℕ := fun j ↦ r j - blockSup part S j
  change (S.inf E).card = _
  rw [← ncard_boundedMultiIndices part r', ← Nat.card_coe_set_eq]
  rw [← Fintype.card_coe (S.inf E), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  have hs_le_iff : ∀ v : σ → ℕ, (∀ a ∈ S, a ≤ v) ↔ s ≤ v := fun v ↦
    ⟨fun hv i ↦ Finset.sup_le fun a ha ↦ hv a ha i, fun hv a ha i ↦ (Finset.le_sup ha).trans (hv i)⟩
  have hsup_le : ∀ j : τ, blockSup part S j ≤ r j := fun j ↦
    (blockSup_mono part hSF j).trans (hr j)
  refine
    { toFun := fun v ↦ ⟨fun i ↦ v.val.val i - s i, mem_boundedMultiIndices_iff.mpr fun j ↦ ?_⟩
      invFun := fun w ↦ ⟨⟨fun i ↦ s i + w.val i, mem_boundedMultiIndices_iff.mpr fun j ↦ ?_⟩, ?_⟩
      left_inv := fun v ↦ ?_
      right_inv := fun w ↦ ?_ }
  · have hvS : s ≤ v.val.val := by
      have hv := v.property
      rw [Finset.mem_inf] at hv
      refine (hs_le_iff v.val.val).mp fun a ha ↦ ?_
      simpa [E] using hv a ha
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : σ ↦ part i = j), (v.val.val i - s i) +
        blockSup part S j =
        ∑ i ∈ Finset.univ.filter (fun i : σ ↦ part i = j), v.val.val i := by
      rw [blockSup_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hvS i)
    have hle := mem_boundedMultiIndices_iff.mp v.val.property j
    dsimp only [r']
    omega
  · rw [Finset.sum_add_distrib, ← blockSup_def]
    have hw := mem_boundedMultiIndices_iff.mp w.property j
    dsimp only [r'] at hw
    have hle := hsup_le j
    omega
  · rw [Finset.mem_inf]
    intro a ha
    have hsa : s ≤ fun i ↦ s i + w.val i := fun i ↦ Nat.le_add_right _ _
    simpa [E] using (hs_le_iff _).mpr hsa a ha
  · ext i
    have hvS : s ≤ v.val.val := by
      have hv := v.property
      rw [Finset.mem_inf] at hv
      refine (hs_le_iff v.val.val).mp fun a ha ↦ ?_
      simpa [E] using hv a ha
    exact Nat.add_sub_cancel' (hvS i)
  · ext i
    exact Nat.add_sub_cancel_left (s i) (w.val i)

/-- **Explicit inclusion–exclusion counting theorem**: for every `r : τ → ℕ` satisfying
`∀ j : τ, Order.blockSup part F j ≤ r j`, the avoiding count `Order.avoidingCount part F r`
equals the evaluation `MvPolynomial.eval (Nat.cast ∘ r) (Order.dimensionPolyIE part F)`. -/
theorem avoidingCount_eq_eval_dimensionPolyIE [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (F : Finset (σ → ℕ)) {r : τ → ℕ}
    (hr : ∀ j : τ, blockSup part F j ≤ r j) :
    (avoidingCount part (F : Set (σ → ℕ)) r : ℚ) =
      MvPolynomial.eval (Nat.cast ∘ r) (dimensionPolyIE part F) := by
  classical
  let _ : Fintype {v // v ∈ boundedMultiIndices part r} :=
    (finite_boundedMultiIndices part r).fintype
  let E : (σ → ℕ) → Finset {v // v ∈ boundedMultiIndices part r} :=
    fun a ↦ Finset.univ.filter fun v ↦ a ≤ v.val
  have hcard : (avoidingCount part (F : Set (σ → ℕ)) r : ℤ) =
      ∑ S ∈ F.powerset, (-1 : ℤ) ^ S.card * ((S.inf E).card : ℤ) := by
    rw [← card_finset_inf_eq_ncard_avoiding part F r]
    exact Finset.inclusion_exclusion_card_inf_compl F E
  have hcardQ : (avoidingCount part (F : Set (σ → ℕ)) r : ℚ) =
      ∑ S ∈ F.powerset, (-1 : ℚ) ^ S.card * ((S.inf E).card : ℚ) := by
    have hq := congrArg (Int.cast : ℤ → ℚ) hcard
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hq
  rw [hcardQ, dimensionPolyIE_def, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [MvPolynomial.smul_eval, MvPolynomial.eval_prod]
  congr 1
  rw [card_finset_inf_subset_eq_prod_choose part hS hr, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmap := Ring.map_choose (MvPolynomial.eval (Nat.cast ∘ r : τ → ℚ))
    (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ) -
      (blockSup part S j : MvPolynomial τ ℚ)) (blockCard part j)
  rw [hmap]
  simp only [map_sub, map_add, MvPolynomial.eval_X, map_natCast, Function.comp_apply]
  have hle : blockSup part S j ≤ r j := (blockSup_mono part hS j).trans (hr j)
  have hnat : (r j : ℚ) + (blockCard part j : ℚ) - (blockSup part S j : ℚ) =
      (((r j - blockSup part S j + blockCard part j : ℕ) : ℚ)) := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    ring
  rw [hnat, Ring.choose_natCast]

end InclusionExclusionPoly

section DimensionPolynomial

variable {σ τ : Type*}

/-- The canonical partitioned Dickson–Kolchin–KLMP dimension polynomial of `A : Set (σ → ℕ)`
relative to `part : σ → τ`, defined via inclusion–exclusion on the finite minimal obstruction
basis `Order.minimalObstructions (Order.avoidingMultiIndices A)`. -/
noncomputable def dimensionPoly [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) : MvPolynomial τ ℚ :=
  dimensionPolyIE part (finite_minimalObstructions_avoiding A).toFinset

/-- Definitional formula for `Order.dimensionPoly`. -/
theorem dimensionPoly_def [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) :
    dimensionPoly part A =
      dimensionPolyIE part (finite_minimalObstructions_avoiding A).toFinset := by
  rfl

/-- Multivariate polynomial rigidity on upper cones in `ℕ^τ`: if `p, q : MvPolynomial τ ℚ` agree
when evaluated at `Nat.cast ∘ r` for all `r ≥ s`, then `p = q`. -/
theorem eq_of_forall_ge_eval_natCast_eq {p q : MvPolynomial τ ℚ} {s : τ → ℕ}
    (h : ∀ r : τ → ℕ, s ≤ r → MvPolynomial.eval (Nat.cast ∘ r) p =
      MvPolynomial.eval (Nat.cast ∘ r) q) :
    p = q := by
  let B : τ → Set ℚ := fun j ↦ Set.range fun k : ℕ ↦ ((s j + k : ℕ) : ℚ)
  have hB : ∀ j : τ, (B j).Infinite := fun j ↦
    Set.infinite_range_of_injective fun a b hab ↦ by
      have hab' : s j + a = s j + b := Nat.cast_injective hab
      omega
  refine MvPolynomial.funext_set B hB fun x hx ↦ ?_
  have hex : ∀ j : τ, ∃ k : ℕ, ((s j + k : ℕ) : ℚ) = x j := fun j ↦ hx j trivial
  let r : τ → ℕ := fun j ↦ s j + Classical.choose (hex j)
  have hsr : s ≤ r := fun j ↦ Nat.le_add_right _ _
  have hrx : (Nat.cast ∘ r : τ → ℚ) = x := by
    funext j
    exact Classical.choose_spec (hex j)
  rw [← hrx]
  exact h r hsr

/-- Every canonical dimension polynomial `Order.dimensionPoly part A` belongs to
`MvPolynomial.mvIntValuedInt τ` (and in particular takes integer values on `ℤ^τ`). -/
theorem dimensionPoly_mem_mvIntValuedInt [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) :
    dimensionPoly part A ∈ MvPolynomial.mvIntValuedInt τ :=
  dimensionPolyIE_mem_mvIntValuedInt part _

/-- Evaluating `Order.dimensionPoly part A` at any integer point `z : τ → ℤ` yields an integer
in `ℚ`. -/
theorem eval_intCast_dimensionPoly_mem_range [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) (z : τ → ℤ) :
    MvPolynomial.eval (Int.cast ∘ z) (dimensionPoly part A) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  simpa using MvPolynomial.mem_mvIntValued_iff.mp (dimensionPoly_mem_mvIntValuedInt part A) z

/-- `Order.dimensionPoly part A` evaluates to `(Order.avoidingCount part A r : ℚ)` for all
sufficiently large multi-indices `r : τ → ℕ`. -/
theorem exists_forall_ge_avoidingCount_eq_eval_dimensionPoly [Fintype σ] [Fintype τ]
    [DecidableEq τ] (part : σ → τ) (A : Set (σ → ℕ)) :
    ∃ s : τ → ℕ, ∀ r : τ → ℕ, s ≤ r →
      (avoidingCount part A r : ℚ) =
        MvPolynomial.eval (Nat.cast ∘ r) (dimensionPoly part A) := by
  let F₀ := (finite_minimalObstructions_avoiding A).toFinset
  refine ⟨blockSup part F₀, fun r hr ↦ ?_⟩
  rw [avoidingCount_eq_avoidingCount_minimalObstructions]
  have hF₀ : (F₀ : Set (σ → ℕ)) = minimalObstructions (avoidingMultiIndices A) :=
    Set.Finite.coe_toFinset _
  rw [← hF₀]
  exact avoidingCount_eq_eval_dimensionPolyIE part F₀ hr

/-- Uniqueness of `Order.dimensionPoly part A`: any `ω : MvPolynomial τ ℚ` agreeing with
`(Order.avoidingCount part A r : ℚ)` for all `r ≥ s` equals `Order.dimensionPoly part A`. -/
theorem eq_dimensionPoly_of_forall_ge_avoidingCount_eq_eval [Fintype σ] [Fintype τ]
    [DecidableEq τ] (part : σ → τ) (A : Set (σ → ℕ)) {ω : MvPolynomial τ ℚ} {s : τ → ℕ}
    (hω : ∀ r : τ → ℕ, s ≤ r →
      (avoidingCount part A r : ℚ) = MvPolynomial.eval (Nat.cast ∘ r) ω) :
    ω = dimensionPoly part A := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_ge_avoidingCount_eq_eval_dimensionPoly part A
  refine eq_of_forall_ge_eval_natCast_eq (s := s ⊔ s₀) fun r hr ↦ ?_
  have hr1 : s ≤ r := le_sup_left.trans hr
  have hr2 : s₀ ≤ r := le_sup_right.trans hr
  rw [← hω r hr1, hs₀ r hr2]

/-- Existence and uniqueness of the multivariate dimension polynomial `Order.dimensionPoly part A`
agreeing with `(Order.avoidingCount part A r : ℚ)` on a cone `{r | s ≤ r}`. -/
theorem existsUnique_dimensionPoly [Fintype σ] [Finite τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) :
    ∃! ω : MvPolynomial τ ℚ, ∃ s : τ → ℕ, ∀ r : τ → ℕ, s ≤ r →
      (avoidingCount part A r : ℚ) = MvPolynomial.eval (Nat.cast ∘ r) ω := by
  let _ : Fintype τ := Fintype.ofFinite τ
  refine ⟨dimensionPoly part A, exists_forall_ge_avoidingCount_eq_eval_dimensionPoly part A,
    fun ω ⟨s, hω⟩ ↦ eq_dimensionPoly_of_forall_ge_avoidingCount_eq_eval part A hω⟩

/-- For any finite forbidden basis `F` of `Order.avoidingMultiIndices A`, `Order.dimensionPoly
part A` coincides with `Order.dimensionPolyIE part F`. -/
theorem dimensionPoly_eq_dimensionPolyIE_of_isForbiddenBasis [Fintype σ] [Fintype τ]
    [DecidableEq τ] (part : σ → τ) {A : Set (σ → ℕ)} {F : Finset (σ → ℕ)}
    (hF : IsForbiddenBasis (avoidingMultiIndices A) (F : Set (σ → ℕ))) :
    dimensionPoly part A = dimensionPolyIE part F := by
  refine (eq_dimensionPoly_of_forall_ge_avoidingCount_eq_eval part A (s := blockSup part F)
    fun r hr ↦ ?_).symm
  rw [avoidingCount_eq_of_isForbiddenBasis part hF r]
  exact avoidingCount_eq_eval_dimensionPolyIE part F hr

/-- For every `j : τ`, `(Order.dimensionPoly part A).degreeOf j ≤ Order.blockCard part j`. -/
theorem degreeOf_dimensionPoly_le [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) (j : τ) :
    (dimensionPoly part A).degreeOf j ≤ blockCard part j :=
  degreeOf_dimensionPolyIE_le part _ j

/-- `(Order.dimensionPoly part A).totalDegree ≤ Fintype.card σ`. -/
theorem totalDegree_dimensionPoly_le [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) :
    (dimensionPoly part A).totalDegree ≤ Fintype.card σ :=
  totalDegree_dimensionPolyIE_le part _

/-- Explicit closed form of `Order.dimensionPoly part ∅`. -/
theorem dimensionPoly_empty [Fintype σ] [Fintype τ] [DecidableEq τ] (part : σ → τ) :
    dimensionPoly part (∅ : Set (σ → ℕ)) =
      ∏ j : τ, Ring.choose (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ))
        (blockCard part j) := by
  rw [← dimensionPolyIE_empty part]
  refine dimensionPoly_eq_dimensionPolyIE_of_isForbiddenBasis part ?_
  rw [Finset.coe_empty]
  exact isForbiddenBasis_avoidingMultiIndices ∅

/-- Vanishing criterion: `Order.dimensionPoly part A = 0` iff `(0 : σ → ℕ) ∈ A`. -/
theorem dimensionPoly_eq_zero_iff [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) :
    dimensionPoly part A = 0 ↔ (0 : σ → ℕ) ∈ A := by
  constructor
  · intro h0
    obtain ⟨s, hs⟩ := exists_forall_ge_avoidingCount_eq_eval_dimensionPoly part A
    have hcnt : avoidingCount part A s = 0 := by
      have hq := hs s le_rfl
      rw [h0, map_zero] at hq
      exact Nat.cast_eq_zero.mp hq
    rw [avoidingCount_def, Set.ncard_eq_zero
      ((finite_boundedMultiIndices part s).subset Set.inter_subset_right)] at hcnt
    have hnot : (0 : σ → ℕ) ∉ avoidingMultiIndices A := fun hmem ↦ by
      have hmem' : (0 : σ → ℕ) ∈ avoidingMultiIndices A ∩ boundedMultiIndices part s :=
        ⟨hmem, zero_mem_boundedMultiIndices part s⟩
      rw [hcnt] at hmem'
      exact hmem'
    rw [mem_avoidingMultiIndices_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨a, ha, ha0⟩
    have haz : a = 0 := le_antisymm ha0 (fun _ ↦ Nat.zero_le _)
    exact haz ▸ ha
  · intro h0
    refine (eq_dimensionPoly_of_forall_ge_avoidingCount_eq_eval part A (ω := 0) (s := 0)
      fun r _ ↦ ?_).symm
    rw [avoidingCount_eq_zero_of_zero_mem part h0 r, Nat.cast_zero, map_zero]

private noncomputable def diagPolyHom (τ : Type*) : MvPolynomial τ ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun _ : τ ↦ (Polynomial.X : Polynomial ℚ)

private lemma natDegree_diagPolyHom_le (ω : MvPolynomial τ ℚ) :
    (diagPolyHom τ ω).natDegree ≤ ω.totalDegree := by
  classical
  have hsum : ω = ∑ d ∈ ω.support, MvPolynomial.monomial d (ω.coeff d) := ω.as_sum
  conv_lhs => rw [hsum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  rw [diagPolyHom, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  have hprod : d.prod (fun _ e ↦ (Polynomial.X : Polynomial ℚ) ^ e) =
      Polynomial.X ^ (d.sum fun _ e ↦ e) := by
    rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.le_totalDegree hd)

private lemma eval_diagPolyHom (ω : MvPolynomial τ ℚ) (t : ℚ) :
    (diagPolyHom τ ω).eval t = MvPolynomial.eval (fun _ : τ ↦ t) ω := by
  have hcomp : (Polynomial.aeval t).comp (diagPolyHom τ) =
      MvPolynomial.aeval (fun _ : τ ↦ t) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [diagPolyHom]
  have h := AlgHom.congr_fun hcomp ω
  simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using h

private lemma monic_natDegree_smeval_descPochhammer (c : ℚ) (m : ℕ) :
    ((descPochhammer ℤ m).smeval (Polynomial.X + Polynomial.C c)).Monic ∧
      ((descPochhammer ℤ m).smeval (Polynomial.X + Polynomial.C c)).natDegree = m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    have hlin : (Polynomial.X - (m : Polynomial ℤ)).smeval (Polynomial.X + Polynomial.C c) =
        Polynomial.X + Polynomial.C (c - (m : ℚ)) := by
      simp [Polynomial.smeval_sub, Polynomial.smeval_natCast, add_sub_assoc]
    rw [hlin]
    have hm1 : (Polynomial.X + Polynomial.C (c - (m : ℚ))).Monic := Polynomial.monic_X_add_C _
    have hd1 : (Polynomial.X + Polynomial.C (c - (m : ℚ))).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    refine ⟨ih.1.mul hm1, ?_⟩
    rw [ih.1.natDegree_mul hm1, ih.2, hd1]

private lemma natDegree_diagPolyHom_ringChoose (j : τ) (k : ℕ) :
    (diagPolyHom τ (Ring.choose (MvPolynomial.X j + (k : MvPolynomial τ ℚ)) k)).natDegree = k ∧
      diagPolyHom τ (Ring.choose (MvPolynomial.X j + (k : MvPolynomial τ ℚ)) k) ≠ 0 := by
  have hmap : diagPolyHom τ (Ring.choose (MvPolynomial.X j + (k : MvPolynomial τ ℚ)) k) =
      Ring.choose (Polynomial.X + Polynomial.C (k : ℚ)) k := by
    have hm := Ring.map_choose (diagPolyHom τ).toRingHom
      (MvPolynomial.X j + (k : MvPolynomial τ ℚ)) k
    simpa [diagPolyHom] using hm
  rw [hmap]
  set p := Ring.choose (Polynomial.X + Polynomial.C (k : ℚ)) k
  have hfac : (k.factorial : ℚ) • p =
      (descPochhammer ℤ k).smeval (Polynomial.X + Polynomial.C (k : ℚ)) := by
    rw [Nat.cast_smul_eq_nsmul ℚ, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hmonic := monic_natDegree_smeval_descPochhammer (k : ℚ) k
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hfac
    exact hmonic.1.ne_zero hfac.symm
  refine ⟨?_, hp0⟩
  have hdeg := congrArg Polynomial.natDegree hfac
  rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hk0] at hdeg
  exact hdeg.trans hmonic.2

private lemma avoidingCount_diag_le_of_mem [Fintype σ] [Fintype τ] [DecidableEq τ]
    [DecidableEq σ] (part : σ → τ) {A : Set (σ → ℕ)} {a : σ → ℕ} (ha : a ∈ A) (r : ℕ)
    (hr : 1 ≤ r) :
    (avoidingCount part A (fun _ ↦ r) : ℚ) ≤
      (∑ i : σ, (a i : ℚ) *
        ∏ j : τ, ((blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j + 1 : ℚ) ^
          blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j)) *
        (r : ℚ) ^ (Fintype.card σ - 1) := by
  have hsub : avoidingMultiIndices A ∩ boundedMultiIndices part (fun _ ↦ r) ⊆
      ⋃ i : σ, {v ∈ boundedMultiIndices part (fun _ ↦ r) | v i < a i} := by
    intro v ⟨hvA, hvr⟩
    have hvnot : ¬ a ≤ v := mem_avoidingMultiIndices_iff.mp hvA a ha
    rw [Pi.le_def] at hvnot
    push Not at hvnot
    rcases hvnot with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hvr, hi⟩
  have hfin_union : (⋃ i : σ, {v ∈ boundedMultiIndices part (fun _ ↦ r) | v i < a i}).Finite :=
    Set.finite_iUnion fun i ↦
      (finite_boundedMultiIndices part (fun _ ↦ r)).subset fun _ h ↦ h.1
  have hncard : avoidingCount part A (fun _ ↦ r) ≤
      ∑ i : σ, ({v ∈ boundedMultiIndices part (fun _ ↦ r) | v i < a i}).ncard := by
    rw [avoidingCount_def]
    exact (Set.ncard_le_ncard hsub hfin_union).trans (Set.ncard_iUnion_le_of_fintype _)
  have hchoose_le : ∀ k : ℕ, (r + k).choose k ≤ (k + 1) ^ k * r ^ k := fun k ↦ by
    have h1 : (r + k).choose k ≤ (r + k).choose k * k.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    have h2 : (r + k).choose k * k.factorial = (r + k).descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hc : (r + k).choose k ≤ (r + k) ^ k :=
      h1.trans (h2.symm ▸ Nat.descFactorial_le_pow (r + k) k)
    have hrk : r + k ≤ (k + 1) * r := by nlinarith
    exact hc.trans ((Nat.pow_le_pow_left hrk k).trans_eq (mul_pow (k + 1) r k))
  have hterm : ∀ i : σ,
      ({v ∈ boundedMultiIndices part (fun _ ↦ r) | v i < a i}).ncard ≤
        a i * (∏ j : τ, (blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j + 1) ^
          blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j) * r ^ (Fintype.card σ - 1) := by
    intro i
    let part' : {x : σ // x ≠ i} → τ := fun x ↦ part x.val
    let S : Set (σ → ℕ) := {v ∈ boundedMultiIndices part (fun _ ↦ r) | v i < a i}
    have hfinS : S.Finite :=
      (finite_boundedMultiIndices part (fun _ ↦ r)).subset fun _ h ↦ h.1
    have hinj : Function.Injective (fun v : S ↦
        ((⟨v.val i, v.property.2⟩ : Fin (a i)),
          (⟨fun x ↦ v.val x.val, mem_boundedMultiIndices_iff.mpr fun j ↦ by
            have hv := mem_boundedMultiIndices_iff.mp v.property.1 j
            have hmap : ∑ x ∈ Finset.univ.filter (fun x : {x : σ // x ≠ i} ↦ part' x = j),
                v.val x.val =
                ∑ x ∈ (Finset.univ.filter (fun x : {x : σ // x ≠ i} ↦ part' x = j)).map
                  ⟨Subtype.val, Subtype.val_injective⟩, v.val x := by
              rw [Finset.sum_map]
              rfl
            rw [hmap]
            refine (Finset.sum_le_sum_of_subset ?_).trans hv
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
            simpa [part'] using (Finset.mem_filter.mp hx).2⟩ :
            ↥(boundedMultiIndices part' (fun _ ↦ r))))) := by
      intro v₁ v₂ heq
      have hfst : v₁.val i = v₂.val i := congrArg (Fin.val ∘ Prod.fst) heq
      have hsnd : ∀ x : {x : σ // x ≠ i}, v₁.val x.val = v₂.val x.val := fun x ↦
        congrArg (fun p ↦ p.2.val x) heq
      ext x
      by_cases hxi : x = i
      · exact hxi ▸ hfst
      · exact hsnd ⟨x, hxi⟩
    let _ : Finite S := hfinS.to_subtype
    let _ : Finite ↥(boundedMultiIndices part' (fun _ ↦ r)) :=
      (finite_boundedMultiIndices part' (fun _ ↦ r)).to_subtype
    have hcard_le : S.ncard ≤ a i * (boundedMultiIndices part' (fun _ ↦ r)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Fintype.card_fin (a i),
        ← Nat.card_eq_fintype_card, ← Nat.card_prod]
      exact Nat.card_le_card_of_injective _ hinj
    rw [ncard_boundedMultiIndices part' (fun _ ↦ r)] at hcard_le
    have hprod_le : (∏ j : τ, (r + blockCard part' j).choose (blockCard part' j)) ≤
        (∏ j : τ, (blockCard part' j + 1) ^ blockCard part' j) *
          r ^ (Fintype.card σ - 1) := by
      have hsum : ∑ j : τ, blockCard part' j = Fintype.card σ - 1 := by
        have hcard_ne : Fintype.card {x : σ // x ≠ i} = Fintype.card σ - 1 := by
          rw [Fintype.card_subtype, Finset.filter_ne',
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        rw [sum_blockCard part', hcard_ne]
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun j _ ↦ hchoose_le (blockCard part' j)
    exact hcard_le.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left (a i) hprod_le)
  have hnat : avoidingCount part A (fun _ ↦ r) ≤
      (∑ i : σ, a i * ∏ j : τ, (blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j + 1) ^
        blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j) * r ^ (Fintype.card σ - 1) := by
    rw [Finset.sum_mul]
    exact hncard.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  exact_mod_cast hnat

private lemma false_of_poly_eval_bounded_nat (q : Polynomial ℚ) {N : ℕ} (hN : 0 < N)
    (hdeg : q.natDegree = N) (hlc : q.leadingCoeff ≠ 0) {s_max : ℕ} {C_avoid : ℚ}
    (hle : ∀ r : ℕ, s_max ≤ r →
      0 ≤ q.eval (r : ℚ) ∧ q.eval (r : ℚ) ≤ C_avoid * (r : ℚ) ^ (N - 1)) :
    False := by
  let C_tail : ℚ := ∑ m ∈ q.eraseLead.support, |q.eraseLead.coeff m|
  have htail_bound : ∀ r : ℕ, 1 ≤ r → |q.eraseLead.eval (r : ℚ)| ≤ C_tail * (r : ℚ) ^ (N - 1) := by
    intro r hr
    rw [Polynomial.eval_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℚ) ≤ (r : ℚ))]
    have hm_deg : m ≤ N - 1 :=
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)).trans
        (hdeg ▸ Polynomial.eraseLead_natDegree_le q)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hr) hm_deg) (abs_nonneg _)
  have hq_decomp : q = Polynomial.C q.leadingCoeff * Polynomial.X ^ N + q.eraseLead := by
    simpa [hdeg, add_comm] using (Polynomial.eraseLead_add_C_mul_X_pow q).symm
  have hpow : ∀ r : ℕ, (r : ℚ) ^ N = (r : ℚ) * (r : ℚ) ^ (N - 1) := fun r ↦ by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  have hnat_gt : ∀ x : ℚ, ∃ r : ℕ, max 1 s_max ≤ r ∧ x < (r : ℚ) := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max ((max 1 s_max : ℕ) : ℚ) x)
    refine ⟨n, ?_, (le_max_right _ _).trans_lt hn⟩
    exact (Nat.cast_le (α := ℚ)).mp ((le_max_left _ _).trans hn.le)
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · have hcpos : 0 < -q.leadingCoeff := neg_pos.mpr hneg
    obtain ⟨r, hr_le, hr_gt⟩ := hnat_gt ((C_tail + 1) / (-q.leadingCoeff))
    have hr1 : 1 ≤ r := (le_max_left 1 s_max).trans hr_le
    have hrs : s_max ≤ r := (le_max_right 1 s_max).trans hr_le
    have hmul : C_tail + 1 < (-q.leadingCoeff) * (r : ℚ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hcpos).mp hr_gt
    have htail := (abs_le.mp (htail_bound r hr1)).2
    have hrN : (0 : ℚ) < (r : ℚ) ^ (N - 1) := pow_pos (by exact_mod_cast hr1) _
    have hval : q.eval (r : ℚ) < 0 := by
      calc
        q.eval (r : ℚ) = q.leadingCoeff * (r : ℚ) ^ N + q.eraseLead.eval (r : ℚ) := by
          conv_lhs => rw [hq_decomp]; simp
        _ = q.leadingCoeff * (r : ℚ) * (r : ℚ) ^ (N - 1) + q.eraseLead.eval (r : ℚ) := by
          rw [hpow r]; ring
        _ ≤ (q.leadingCoeff * (r : ℚ) + C_tail) * (r : ℚ) ^ (N - 1) := by linarith
        _ < 0 := mul_neg_of_neg_of_pos (by linarith) hrN
    exact absurd (hle r hrs).1 (not_le_of_gt hval)
  · obtain ⟨r, hr_le, hr_gt⟩ := hnat_gt ((C_avoid + C_tail + 1) / q.leadingCoeff)
    have hr1 : 1 ≤ r := (le_max_left 1 s_max).trans hr_le
    have hrs : s_max ≤ r := (le_max_right 1 s_max).trans hr_le
    have hmul : C_avoid + C_tail + 1 < q.leadingCoeff * (r : ℚ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hpos).mp hr_gt
    have htail := (abs_le.mp (htail_bound r hr1)).1
    have hrN : (0 : ℚ) < (r : ℚ) ^ (N - 1) := pow_pos (by exact_mod_cast hr1) _
    have hval : C_avoid * (r : ℚ) ^ (N - 1) < q.eval (r : ℚ) := by
      calc
        C_avoid * (r : ℚ) ^ (N - 1) <
            (q.leadingCoeff * (r : ℚ) - C_tail) * (r : ℚ) ^ (N - 1) :=
          mul_lt_mul_of_pos_right (by linarith) hrN
        _ = q.leadingCoeff * (r : ℚ) * (r : ℚ) ^ (N - 1) - C_tail * (r : ℚ) ^ (N - 1) := by ring
        _ ≤ q.leadingCoeff * (r : ℚ) ^ N + q.eraseLead.eval (r : ℚ) := by
          rw [hpow r]; ring_nf; linarith
        _ = q.eval (r : ℚ) := by
          conv_rhs => rw [hq_decomp]; simp
    exact absurd (hle r hrs).2 (not_le_of_gt hval)

/-- Maximal-degree characterization: when `[Nonempty σ]`, `(Order.dimensionPoly part A).totalDegree
= Fintype.card σ` if and only if `A = ∅`. -/
theorem totalDegree_dimensionPoly_eq_card_iff [Fintype σ] [Fintype τ] [DecidableEq τ]
    [Nonempty σ] (part : σ → τ) (A : Set (σ → ℕ)) :
    (dimensionPoly part A).totalDegree = Fintype.card σ ↔ A = ∅ := by
  classical
  constructor
  · intro hdeg
    by_contra hA
    obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hA
    let ω := dimensionPoly part A
    let N := Fintype.card σ
    have hN : 0 < N := Fintype.card_pos
    let n₀ : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm (blockCard part)
    have hωne : ω ≠ 0 := fun h0 ↦ by
      have hz : (dimensionPoly part A).totalDegree = 0 := by
        change ω.totalDegree = 0
        rw [h0, MvPolynomial.totalDegree_zero]
      omega
    have hsupp : ω.support.Nonempty := MvPolynomial.support_nonempty.mpr hωne
    obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ :=
      ω.support.exists_mem_eq_sup hsupp (fun d : τ →₀ ℕ ↦ d.sum fun _ e ↦ e)
    have hd₀_sum : ∑ j : τ, d₀ j = ∑ j : τ, blockCard part j := by
      have h1 : d₀.sum (fun _ e ↦ e) = N := by
        change d₀.sum (fun _ e ↦ e) = Fintype.card σ
        rw [← hdeg]
        exact hd₀_eq.symm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
      exact h1.trans (sum_blockCard part).symm
    have hd₀_le : ∀ j ∈ (Finset.univ : Finset τ), d₀ j ≤ blockCard part j := fun j _ ↦
      (MvPolynomial.le_degreeOf_of_mem_support j hd₀_mem).trans (degreeOf_dimensionPoly_le part A j)
    have hd₀_eq_n₀ : d₀ = n₀ := by
      have heq := (Finset.sum_eq_sum_iff_of_le hd₀_le).mp hd₀_sum
      ext j
      exact heq j (Finset.mem_univ j)
    have hn₀_supp : n₀ ∈ ω.support := hd₀_eq_n₀ ▸ hd₀_mem
    let q := diagPolyHom τ ω
    have hq_coeff : q.coeff N = ω.coeff n₀ := by
      have has : ω = ∑ d ∈ ω.support, MvPolynomial.monomial d (ω.coeff d) := ω.as_sum
      have hsum_coeff : q.coeff N =
          ∑ d ∈ ω.support, (diagPolyHom τ (MvPolynomial.monomial d (ω.coeff d))).coeff N := by
        change (Polynomial.lcoeff ℚ N) (diagPolyHom τ ω) = _
        conv_lhs => rw [has, map_sum, map_sum]
        rfl
      rw [hsum_coeff]
      have hterm : ∀ d ∈ ω.support,
          (diagPolyHom τ (MvPolynomial.monomial d (ω.coeff d))).coeff N =
            if d = n₀ then ω.coeff d else 0 := fun d hd ↦ by
        rw [diagPolyHom, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
        have hprod : d.prod (fun _ e ↦ (Polynomial.X : Polynomial ℚ) ^ e) =
            Polynomial.X ^ (∑ j : τ, d j) := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finset.prod_pow_eq_pow_sum]
        rw [hprod, Polynomial.coeff_C_mul_X_pow]
        have hsum_iff : (∑ j : τ, d j = N) ↔ d = n₀ := by
          constructor
          · intro hsum
            have hd_le : ∀ j ∈ (Finset.univ : Finset τ), d j ≤ blockCard part j := fun j _ ↦
              (MvPolynomial.le_degreeOf_of_mem_support j hd).trans
                (degreeOf_dimensionPoly_le part A j)
            have heq := (Finset.sum_eq_sum_iff_of_le hd_le).mp
              (hsum.trans (sum_blockCard part).symm)
            ext j
            exact heq j (Finset.mem_univ j)
          · rintro rfl
            simp [n₀, N, sum_blockCard part]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hsum_iff.mp h1.symm) h2
        · exact absurd (hsum_iff.mpr h2).symm h1
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd hn₀_supp h]
    have hq_deg : q.natDegree = N := by
      refine le_antisymm ((natDegree_diagPolyHom_le ω).trans hdeg.le) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hq_coeff]
      exact MvPolynomial.mem_support_iff.mp hn₀_supp
    have hq_lc : q.leadingCoeff ≠ 0 := by
      rw [← Polynomial.coeff_natDegree, hq_deg, hq_coeff]
      exact MvPolynomial.mem_support_iff.mp hn₀_supp
    let C_avoid : ℚ := ∑ i : σ, (a i : ℚ) *
      ∏ j : τ, ((blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j + 1 : ℚ) ^
        blockCard (fun x : {x : σ // x ≠ i} ↦ part x.val) j)
    obtain ⟨s, hs⟩ := exists_forall_ge_avoidingCount_eq_eval_dimensionPoly part A
    let s_max : ℕ := max 1 (Finset.univ.sup s)
    refine false_of_poly_eval_bounded_nat q hN hq_deg hq_lc (s_max := s_max) (C_avoid := C_avoid)
      fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (le_max_left 1 _).trans hr
    have hsr : s ≤ fun _ ↦ r := fun j ↦
      (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right 1 _).trans hr)
    have hq_eval : q.eval (r : ℚ) = (avoidingCount part A (fun _ ↦ r) : ℚ) := by
      rw [eval_diagPolyHom]
      exact (hs (fun _ ↦ r) hsr).symm
    rw [hq_eval]
    exact ⟨Nat.cast_nonneg _, avoidingCount_diag_le_of_mem part ha r hr1⟩
  · rintro rfl
    refine le_antisymm (totalDegree_dimensionPoly_le part ∅) ?_
    refine (natDegree_diagPolyHom_le (dimensionPoly part ∅)).trans' ?_
    rw [dimensionPoly_empty, map_prod]
    have hne : ∀ j ∈ (Finset.univ : Finset τ),
        diagPolyHom τ (Ring.choose (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ))
          (blockCard part j)) ≠ 0 := fun j _ ↦
      (natDegree_diagPolyHom_ringChoose j (blockCard part j)).2
    rw [Polynomial.natDegree_prod _ _ hne]
    refine le_of_eq ?_
    rw [← sum_blockCard part]
    exact Finset.sum_congr rfl fun j _ ↦
      (natDegree_diagPolyHom_ringChoose j (blockCard part j)).1.symm

/-- Bundled specification of `Order.dimensionPoly part A`:
1. Integer-valuedness in `MvPolynomial.mvIntValuedInt τ`;
2. Eventual agreement with `(Order.avoidingCount part A r : ℚ)` on a cone `{r | s ≤ r}`;
3. Uniqueness among polynomials in `MvPolynomial τ ℚ` with eventual agreement;
4. Coordinatewise degree bounds `≤ Order.blockCard part j` and total degree bound
   `≤ Fintype.card σ`;
5. Maximal-degree characterization (`totalDegree = Fintype.card σ ↔ A = ∅`) under `[Nonempty σ]`,
   and closed form for `A = ∅`;
6. Vanishing characterization (`dimensionPoly part A = 0 ↔ (0 : σ → ℕ) ∈ A`). -/
theorem dimensionPoly_spec [Fintype σ] [Fintype τ] [DecidableEq τ]
    (part : σ → τ) (A : Set (σ → ℕ)) :
    dimensionPoly part A ∈ MvPolynomial.mvIntValuedInt τ ∧
      (∃ s : τ → ℕ, ∀ r : τ → ℕ, s ≤ r →
        (avoidingCount part A r : ℚ) = MvPolynomial.eval (Nat.cast ∘ r) (dimensionPoly part A)) ∧
      (∀ (ω : MvPolynomial τ ℚ) (s : τ → ℕ),
        (∀ r : τ → ℕ, s ≤ r → (avoidingCount part A r : ℚ) = MvPolynomial.eval (Nat.cast ∘ r) ω) →
          ω = dimensionPoly part A) ∧
      ((∀ j : τ, (dimensionPoly part A).degreeOf j ≤ blockCard part j) ∧
        (dimensionPoly part A).totalDegree ≤ Fintype.card σ) ∧
      ((Nonempty σ → ((dimensionPoly part A).totalDegree = Fintype.card σ ↔ A = ∅)) ∧
        (A = ∅ → dimensionPoly part A = ∏ j : τ,
          Ring.choose (MvPolynomial.X j + (blockCard part j : MvPolynomial τ ℚ))
            (blockCard part j))) ∧
      (dimensionPoly part A = 0 ↔ (0 : σ → ℕ) ∈ A) :=
  ⟨dimensionPoly_mem_mvIntValuedInt part A,
    exists_forall_ge_avoidingCount_eq_eval_dimensionPoly part A,
    fun _ _ h ↦ eq_dimensionPoly_of_forall_ge_avoidingCount_eq_eval part A h,
    ⟨degreeOf_dimensionPoly_le part A, totalDegree_dimensionPoly_le part A⟩,
    ⟨fun _ ↦ totalDegree_dimensionPoly_eq_card_iff part A, fun h ↦ h ▸ dimensionPoly_empty part⟩,
    dimensionPoly_eq_zero_iff part A⟩

end DimensionPolynomial

section Witnesses

/-- Non-vacuity witness on `σ = Fin 2`, `τ = Fin 2`, `part = id`: avoiding `![1, 1]` has
dimension polynomial `X 0 + X 1 + 1` of total degree `1 < 2`. -/
theorem dimensionPoly_fin2_singleton_one_one :
    dimensionPoly (id : Fin 2 → Fin 2) ({![1, 1]} : Set (Fin 2 → ℕ)) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 1 ∧
      (dimensionPoly (id : Fin 2 → Fin 2) ({![1, 1]} : Set (Fin 2 → ℕ))).totalDegree = 1 := by
  have hbasis : IsForbiddenBasis (avoidingMultiIndices ({![1, 1]} : Set (Fin 2 → ℕ)))
      (({![1, 1]} : Finset (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) := by
    rw [Finset.coe_singleton]
    exact isForbiddenBasis_avoidingMultiIndices {![1, 1]}
  have hpoly : dimensionPoly (id : Fin 2 → Fin 2) ({![1, 1]} : Set (Fin 2 → ℕ)) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by
    rw [dimensionPoly_eq_dimensionPolyIE_of_isForbiddenBasis id hbasis, dimensionPolyIE_def]
    have hbc0 : blockCard (id : Fin 2 → Fin 2) 0 = 1 := by
      rw [blockCard_def]; decide
    have hbc1 : blockCard (id : Fin 2 → Fin 2) 1 = 1 := by
      rw [blockCard_def]; decide
    have hbs0 : blockSup (id : Fin 2 → Fin 2) {![1, 1]} 0 = 1 := by
      rw [blockSup_singleton]; decide
    have hbs1 : blockSup (id : Fin 2 → Fin 2) {![1, 1]} 1 = 1 := by
      rw [blockSup_singleton]; decide
    have hpow : ({![1, 1]} : Finset (Fin 2 → ℕ)).powerset = {∅, {![1, 1]}} := by
      ext s; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.singleton_nonempty (![1, 1] : Fin 2 → ℕ)).ne_empty.symm]
    simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
      Fin.prod_univ_two, blockSup_empty, Nat.cast_zero, sub_zero, hbc0, hbc1, hbs0, hbs1,
      Nat.cast_one, add_sub_cancel_right, Ring.choose_one_right]
    ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;> simp
  · have hcoeff : (MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 1 := by
      change (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) +
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) +
          (1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 1
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one, Finsupp.single_eq_single_iff]
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈
        (MvPolynomial.X 0 + MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℚ).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    simpa using MvPolynomial.le_totalDegree hmem

/-- Empty-obstruction witness on `Fin 2`: `dimensionPoly id ∅ = (X 0 + 1) * (X 1 + 1)` of
maximal total degree `2 = Fintype.card (Fin 2)`. -/
theorem dimensionPoly_fin2_empty :
    dimensionPoly (id : Fin 2 → Fin 2) (∅ : Set (Fin 2 → ℕ)) =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) ∧
      (dimensionPoly (id : Fin 2 → Fin 2) (∅ : Set (Fin 2 → ℕ))).totalDegree = 2 := by
  have hbc0 : blockCard (id : Fin 2 → Fin 2) 0 = 1 := by
    rw [blockCard_def]; decide
  have hbc1 : blockCard (id : Fin 2 → Fin 2) 1 = 1 := by
    rw [blockCard_def]; decide
  have hpoly : dimensionPoly (id : Fin 2 → Fin 2) (∅ : Set (Fin 2 → ℕ)) =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := by
    rw [dimensionPoly_empty, Fin.prod_univ_two, hbc0, hbc1, Nat.cast_one, Ring.choose_one_right,
      Ring.choose_one_right]
  exact ⟨hpoly, by
    simpa [Fintype.card_fin] using
      (totalDegree_dimensionPoly_eq_card_iff (id : Fin 2 → Fin 2) ∅).mpr rfl⟩

/-- Zero-obstruction witness on `Fin 2`: `dimensionPoly id {0} = 0`. -/
theorem dimensionPoly_fin2_singleton_zero :
    dimensionPoly (id : Fin 2 → Fin 2) ({0} : Set (Fin 2 → ℕ)) = 0 :=
  (dimensionPoly_eq_zero_iff (id : Fin 2 → Fin 2) {0}).mpr (Set.mem_singleton 0)

/-- Multi-block partition witness on `part : Fin 3 → Fin 2`: grouping coordinates `{0, 1}` and
`{2}` and forbidding `![1, 0, 0]` yields `(X 0 + 1) * (X 1 + 1)` of total degree `2 < 3`. -/
theorem dimensionPoly_fin3_fin2_witness :
    let part : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    dimensionPoly part ({![1, 0, 0]} : Set (Fin 3 → ℕ)) =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) ∧
      (dimensionPoly part ({![1, 0, 0]} : Set (Fin 3 → ℕ))).totalDegree = 2 := by
  intro part
  have hbasis : IsForbiddenBasis (avoidingMultiIndices ({![1, 0, 0]} : Set (Fin 3 → ℕ)))
      (({![1, 0, 0]} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)) := by
    rw [Finset.coe_singleton]
    exact isForbiddenBasis_avoidingMultiIndices {![1, 0, 0]}
  have hpoly : dimensionPoly part ({![1, 0, 0]} : Set (Fin 3 → ℕ)) =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := by
    rw [dimensionPoly_eq_dimensionPolyIE_of_isForbiddenBasis part hbasis, dimensionPolyIE_def]
    have hbc0 : blockCard part 0 = 2 := by
      rw [blockCard_def, Finset.card_filter, Fin.sum_univ_three]
      decide
    have hbc1 : blockCard part 1 = 1 := by
      rw [blockCard_def, Finset.card_filter, Fin.sum_univ_three]
      decide
    have hbs0 : blockSup part {![1, 0, 0]} 0 = 1 := by
      rw [blockSup_singleton, Finset.sum_filter, Fin.sum_univ_three]
      decide
    have hbs1 : blockSup part {![1, 0, 0]} 1 = 0 := by
      rw [blockSup_singleton, Finset.sum_filter, Fin.sum_univ_three]
      decide
    have hpow : ({![1, 0, 0]} : Finset (Fin 3 → ℕ)).powerset = {∅, {![1, 0, 0]}} := by
      ext s; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (Finset.singleton_nonempty (![1, 0, 0] : Fin 3 → ℕ)).ne_empty.symm]
    simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
      Fin.prod_univ_two, blockSup_empty, Nat.cast_zero, sub_zero, hbc0, hbc1, hbs0, hbs1,
      Nat.cast_one, Nat.cast_ofNat, Ring.choose_one_right]
    have h2 : (MvPolynomial.X 0 + 2 : MvPolynomial (Fin 2) ℚ) = (MvPolynomial.X 0 + 1) + 1 := by
      ring
    have hsub : (MvPolynomial.X 0 + 2 - 1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 0 + 1 := by
      ring
    have hpas : Ring.choose ((MvPolynomial.X 0 + 1) + 1 : MvPolynomial (Fin 2) ℚ) 2 =
        Ring.choose (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℚ) 1 +
          Ring.choose (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℚ) 2 :=
      Ring.choose_succ_succ (MvPolynomial.X 0 + 1) 1
    rw [hsub, h2, hpas, Ring.choose_one_right]
    ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h0 : (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    have h1 : (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    omega
  · have hcoeff : ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
      have hexp : ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) : MvPolynomial (Fin 2) ℚ) =
          MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by
        ring
      have hmul : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        simp [MvPolynomial.X]
      rw [hexp, hmul]
      change (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
            (1 : ℚ)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) +
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).coeff
            (Finsupp.single 0 1 + Finsupp.single 1 1) +
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).coeff
            (Finsupp.single 0 1 + Finsupp.single 1 1) +
          (1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1
      simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
    have hmem : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∈
        ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) : MvPolynomial (Fin 2) ℚ).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hdeg := MvPolynomial.le_totalDegree hmem
    simpa [Finsupp.sum_add_index] using hdeg

/-- Sharpness witness for `[Nonempty σ]` in `Order.totalDegree_dimensionPoly_eq_card_iff`:
when `σ = Fin 0` and `A = {0}`, `A ≠ ∅` yet `(Order.dimensionPoly Fin.elim0 A).totalDegree = 0 =
Fintype.card (Fin 0)`. -/
theorem dimensionPoly_fin0_sharpness :
    ({0} : Set (Fin 0 → ℕ)) ≠ ∅ ∧
      dimensionPoly (Fin.elim0 : Fin 0 → Fin 1) ({0} : Set (Fin 0 → ℕ)) = 0 ∧
      (dimensionPoly (Fin.elim0 : Fin 0 → Fin 1) ({0} : Set (Fin 0 → ℕ))).totalDegree =
        Fintype.card (Fin 0) := by
  have hzero : dimensionPoly (Fin.elim0 : Fin 0 → Fin 1) ({0} : Set (Fin 0 → ℕ)) = 0 :=
    (dimensionPoly_eq_zero_iff (Fin.elim0 : Fin 0 → Fin 1) {0}).mpr (Set.mem_singleton 0)
  refine ⟨(Set.singleton_nonempty (0 : Fin 0 → ℕ)).ne_empty, hzero, ?_⟩
  rw [hzero, MvPolynomial.totalDegree_zero, Fintype.card_fin]

end Witnesses

end Order
