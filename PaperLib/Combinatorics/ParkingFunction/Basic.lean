module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Weight

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parking Functions, Occupation Vectors, and Exact One-Coordinate Marginals

This module develops the combinatorial theory of parking functions on `Fin n → Fin n` using
zero-indexed slot preferences (`x i : Fin n` represents slot `x i + 1 ∈ {1, …, n}`).

We establish the sorting and permutation-invariance characterizations, the occupation-vector
multinomial fiber formula, the multivariate polynomial support identity for parking occupation
vectors, the Konheim–Weiss / Pollak enumeration `|(parkingFunctions n)| = (n + 1) ^ (n - 1)`
via the Raney circular-shift lemma on `ZMod (n + 1)`, and the exact Diaconis–Hicks one-coordinate
marginal counts, consecutive-difference decomposition, and reflection symmetry.

## Main declarations

* `Combinatorics.IsParkingFunction`, `Combinatorics.isParkingFunction_def`,
  `Combinatorics.isParkingFunction_iff`, `Combinatorics.instDecidableIsParkingFunction`,
  `Combinatorics.isParkingFunction_comp_equiv`, `Combinatorics.isParkingFunction_of_le`,
  `Combinatorics.isParkingFunction_iff_comp_sort_le`,
  `Combinatorics.isParkingFunction_iff_exists_perm_le`:
  parking function predicate, permutation invariance, monotonicity, and nondecreasing
  rearrangement characterizations.
* `Combinatorics.parkingFunctions`, `Combinatorics.parkingFunctions_def`,
  `Combinatorics.mem_parkingFunctions`, `Combinatorics.isParkingFunction_witness_fin2`,
  `Combinatorics.not_isParkingFunction_witness_fin2`:
  the finset of parking functions and nontrivial witnesses on `Fin 2`.
* `Combinatorics.occupationCount`, `Combinatorics.occupationCount_def`,
  `Combinatorics.occupationCount_apply`, `Combinatorics.sum_occupationCount`,
  `Combinatorics.degree_occupationCount`, `Combinatorics.occupationCount_comp_equiv`,
  `Combinatorics.IsParkingCount`, `Combinatorics.isParkingCount_def`,
  `Combinatorics.isParkingCount_iff`, `Combinatorics.instDecidableIsParkingCount`,
  `Combinatorics.isParkingFunction_iff_isParkingCount`:
  slot occupation vectors and parking count vectors.
* `Combinatorics.card_filter_occupationCount_eq`,
  `Combinatorics.card_filter_occupationCount_eq_div`:
  exact multinomial fiber cardinality `#{x | occupationCount x = c} * ∏ k, (c k)! = n!`.
* `Combinatorics.mem_support_prod_sum_X_iff`,
  `Combinatorics.support_prod_sum_X_eq_parkingCounts`:
  exact support characterization of `∏ i : Fin n, ∑ j ≤ i, X j` as the parking count vectors.
* `Combinatorics.card_parkingFunctions`:
  Konheim–Weiss / Pollak theorem `(parkingFunctions n).card = (n + 1) ^ (n - 1)`.
* `Combinatorics.parkingFirstCount`, `Combinatorics.parkingFirstCount_def`,
  `Combinatorics.card_filter_parkingFunctions_apply_eq`, `Combinatorics.sum_parkingFirstCount`,
  `Combinatorics.parkingFirstCount_last`, `Combinatorics.parkingFirstCount_sub_succ`,
  `Combinatorics.parkingFirstCount_antitone`, `Combinatorics.parkingFirstCount_add_reflection`,
  `Combinatorics.mul_parkingFirstCount_zero`, `Combinatorics.parkingFirstCount_zero`:
  exact one-coordinate marginal counts, consecutive-difference bijection, reflection identity,
  and boundary formulas.

## References

* Johan Kok, *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
  Functions*, arXiv:1409.4163 (2014) (source licensed under CC BY 3.0).
-/

public section

namespace Combinatorics

/-! ### Parking functions and rearrangement characterizations -/

/-- A preference vector `x : Fin n → Fin n` is a *parking function* of length `n` if for every
slot threshold `j : Fin n`, at least `j.1 + 1` cars prefer a slot `≤ j`. -/
def IsParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  ∀ j : Fin n, j.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card

/-- Definitional unfolding of `Combinatorics.IsParkingFunction`. -/
theorem isParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsParkingFunction x =
      ∀ j : Fin n, j.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card := by
  rfl

/-- Characterization of `Combinatorics.IsParkingFunction` by prefix counts. -/
theorem isParkingFunction_iff {n : ℕ} {x : Fin n → Fin n} :
    IsParkingFunction x ↔
      ∀ j : Fin n, j.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card := by
  rfl

/-- Decidability instance for `Combinatorics.IsParkingFunction`. -/
instance instDecidableIsParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsParkingFunction x) :=
  decidable_of_iff
    (∀ j : Fin n, j.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card)
    isParkingFunction_iff.symm

/-- Parking functions are invariant under permuting the car indices. -/
@[simp, grind =]
theorem isParkingFunction_comp_equiv {n : ℕ} (x : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsParkingFunction (x ∘ σ) ↔ IsParkingFunction x := by
  have hcard : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ x (σ i) ≤ j).card =
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card := fun j ↦ by
    refine Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)
  simp only [isParkingFunction_iff, Function.comp_apply, hcard]

/-- Decreasing entries pointwise preserves the parking function property. -/
theorem isParkingFunction_of_le {n : ℕ} {x y : Fin n → Fin n}
    (hx : IsParkingFunction x) (hxy : ∀ i, y i ≤ x i) : IsParkingFunction y := by
  intro j
  refine (hx j).trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

private theorem card_filter_le_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ j).card = j.val + 1 := by
  rw [← Finset.card_range (j.val + 1)]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)

private theorem card_filter_lt_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.val := by
  rw [← Finset.card_range j.val]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

/-- A preference vector `x : Fin n → Fin n` is a parking function if and only if its nondecreasing
rearrangement `x ∘ Tuple.sort x` satisfies `x (Tuple.sort x i) ≤ i` for every `i : Fin n`. -/
theorem isParkingFunction_iff_comp_sort_le {n : ℕ} (x : Fin n → Fin n) :
    IsParkingFunction x ↔ ∀ i : Fin n, x (Tuple.sort x i) ≤ i := by
  constructor
  · intro hx i
    have hys : IsParkingFunction (x ∘ Tuple.sort x) :=
      (isParkingFunction_comp_equiv x (Tuple.sort x)).mpr hx
    have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
    by_contra hnot
    have hlt : i < x (Tuple.sort x i) := lt_of_not_ge hnot
    have hsub : (Finset.univ.filter fun k : Fin n ↦ (x ∘ Tuple.sort x) k ≤ i) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkge
      exact not_lt_of_ge ((hmono (le_of_not_gt hkge)).trans hk) hlt
    have hcard := (hys i).trans (Finset.card_le_card hsub)
    rw [card_filter_lt_fin] at hcard
    omega
  · intro h
    rw [← isParkingFunction_comp_equiv x (Tuple.sort x)]
    intro j
    rw [← card_filter_le_fin j]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact (h i).trans hi

/-- A preference vector `x : Fin n → Fin n` is a parking function if and only if some permutation
of its coordinates is bounded pointwise by the identity. -/
theorem isParkingFunction_iff_exists_perm_le {n : ℕ} (x : Fin n → Fin n) :
    IsParkingFunction x ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x (σ i) ≤ i := by
  constructor
  · intro hx
    exact ⟨Tuple.sort x, (isParkingFunction_iff_comp_sort_le x).mp hx⟩
  · rintro ⟨σ, hσ⟩
    rw [← isParkingFunction_comp_equiv x σ]
    intro j
    rw [← card_filter_le_fin j]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact (hσ i).trans hi

/-- The finset of all parking functions of length `n`. -/
def parkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsParkingFunction

/-- Definitional unfolding of `Combinatorics.parkingFunctions`. -/
theorem parkingFunctions_def (n : ℕ) :
    parkingFunctions n = Finset.univ.filter IsParkingFunction := by
  rfl

/-- Membership characterization for `Combinatorics.parkingFunctions`. -/
@[simp, grind =]
theorem mem_parkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ parkingFunctions n ↔ IsParkingFunction x := by
  simp [parkingFunctions_def]

/-- Positive witness on the nontrivial carrier `Fin 2`: `![0, 1]` is a parking function. -/
theorem isParkingFunction_witness_fin2 :
    IsParkingFunction (![0, 1] : Fin 2 → Fin 2) := by
  decide

/-- Negative witness on the nontrivial carrier `Fin 2`: `![1, 1]` is not a parking function. -/
theorem not_isParkingFunction_witness_fin2 :
    ¬ IsParkingFunction (![1, 1] : Fin 2 → Fin 2) := by
  decide

/-! ### Occupation vectors, multinomial fibers, and polynomial support -/

/-- The slot occupation vector `occupationCount x : Fin n →₀ ℕ`, counting how many cars prefer
each slot `j : Fin n`. -/
noncomputable def occupationCount {n : ℕ} (x : Fin n → Fin n) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (x i) 1

/-- Definitional unfolding of `Combinatorics.occupationCount`. -/
theorem occupationCount_def {n : ℕ} (x : Fin n → Fin n) :
    occupationCount x = ∑ i : Fin n, Finsupp.single (x i) 1 := by
  rfl

/-- Evaluating `Combinatorics.occupationCount x` at slot `j` counts the cars preferring `j`. -/
@[simp, grind =]
theorem occupationCount_apply {n : ℕ} (x : Fin n → Fin n) (j : Fin n) :
    occupationCount x j = (Finset.univ.filter fun i : Fin n ↦ x i = j).card := by
  classical
  rw [occupationCount_def, sum_apply]
  simp [Finsupp.single_apply, eq_comm]

/-- The entries of `Combinatorics.occupationCount x` sum to `n`. -/
@[grind =]
theorem sum_occupationCount {n : ℕ} (x : Fin n → Fin n) :
    ∑ j : Fin n, occupationCount x j = n := by
  classical
  simp only [occupationCount_def, sum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

/-- The `Finsupp.degree` of `Combinatorics.occupationCount x` is `n`. -/
@[simp, grind =]
theorem degree_occupationCount {n : ℕ} (x : Fin n → Fin n) :
    (occupationCount x).degree = n := by
  rw [Finsupp.degree_eq_sum, sum_occupationCount]

/-- Permuting car indices leaves the slot occupation vector unchanged. -/
@[simp, grind =]
theorem occupationCount_comp_equiv {n : ℕ} (x : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    occupationCount (x ∘ σ) = occupationCount x := by
  ext j
  simp only [occupationCount_apply, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)

/-- A slot occupation vector `c : Fin n →₀ ℕ` is a *parking count vector* if its total degree is
`n` and every prefix sum `∑_{k ≤ j} c k` is at least `j.1 + 1`. -/
def IsParkingCount {n : ℕ} (c : Fin n →₀ ℕ) : Prop :=
  c.degree = n ∧ ∀ j : Fin n, j.val + 1 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k

/-- Definitional unfolding of `Combinatorics.IsParkingCount`. -/
theorem isParkingCount_def {n : ℕ} (c : Fin n →₀ ℕ) :
    IsParkingCount c =
      (c.degree = n ∧ ∀ j : Fin n, j.val + 1 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k) := by
  rfl

/-- Characterization of `Combinatorics.IsParkingCount`. -/
theorem isParkingCount_iff {n : ℕ} {c : Fin n →₀ ℕ} :
    IsParkingCount c ↔
      c.degree = n ∧ ∀ j : Fin n, j.val + 1 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k := by
  rfl

/-- Decidability instance for `Combinatorics.IsParkingCount`. -/
instance instDecidableIsParkingCount {n : ℕ} (c : Fin n →₀ ℕ) :
    Decidable (IsParkingCount c) :=
  decidable_of_iff
    (c.degree = n ∧ ∀ j : Fin n, j.val + 1 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), c k)
    isParkingCount_iff.symm

/-- A preference vector is a parking function if and only if its occupation vector is a parking
count vector. -/
theorem isParkingFunction_iff_isParkingCount {n : ℕ} (x : Fin n → Fin n) :
    IsParkingFunction x ↔ IsParkingCount (occupationCount x) := by
  have hsum : ∀ j : Fin n,
      ∑ k ∈ Finset.univ.filter (· ≤ j), occupationCount x k =
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card := fun j ↦ by
    simp only [occupationCount_apply]
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hkj, hik⟩ ↦ hik.symm ▸ hkj, fun hxi ↦ ⟨x i, hxi, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  simp only [isParkingFunction_iff, isParkingCount_iff, degree_occupationCount, true_and, hsum]

/-- Positive witness for `Combinatorics.IsParkingCount` on `Fin 2`. -/
theorem isParkingCount_witness_fin2 :
    IsParkingCount (occupationCount (![0, 1] : Fin 2 → Fin 2)) :=
  (isParkingFunction_iff_isParkingCount _).mp isParkingFunction_witness_fin2

/-- Negative witness for `Combinatorics.IsParkingCount` on `Fin 2`. -/
theorem not_isParkingCount_witness_fin2 :
    ¬ IsParkingCount (occupationCount (![1, 1] : Fin 2 → Fin 2)) :=
  fun h ↦ not_isParkingFunction_witness_fin2 ((isParkingFunction_iff_isParkingCount _).mpr h)

private theorem exists_occupationCount_eq {n : ℕ} (c : Fin n →₀ ℕ) (hc : c.degree = n) :
    ∃ x : Fin n → Fin n, occupationCount x = c := by
  have hcard : Fintype.card (Σ j : Fin n, Fin (c j)) = n := by
    rw [Fintype.card_sigma]
    simpa [Finsupp.degree_eq_sum] using hc
  let e : Fin n ≃ Σ j : Fin n, Fin (c j) := (Fintype.equivFinOfCardEq hcard).symm
  have hcast_heq : ∀ {a b : Fin n} (h : a = b) (p : Fin (c a)), HEq (h ▸ p) p := by
    rintro a _ rfl p; rfl
  refine ⟨fun i ↦ (e i).1, ?_⟩
  ext j
  rw [occupationCount_apply]
  have hbi : (Finset.univ.filter fun i : Fin n ↦ (e i).1 = j).card = Fintype.card (Fin (c j)) := by
    refine Finset.card_bij
      (fun i hi ↦ (Finset.mem_filter.mp hi).2 ▸ (e i).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun k _ ↦ ⟨e.symm ⟨j, k⟩, by simp, ?_⟩)
    · have h1 : (e i₁).1 = j := (Finset.mem_filter.mp hi₁).2
      have h2 : (e i₂).1 = j := (Finset.mem_filter.mp hi₂).2
      have hheq : HEq (e i₁).2 (e i₂).2 :=
        (hcast_heq h1 (e i₁).2).symm.trans ((heq_of_eq h).trans (hcast_heq h2 (e i₂).2))
      exact e.injective (Sigma.ext (h1.trans h2.symm) hheq)
    · have h1 : (e (e.symm ⟨j, k⟩)).1 = j := by simp
      have ha : HEq (h1 ▸ (e (e.symm ⟨j, k⟩)).2) (e (e.symm ⟨j, k⟩)).2 := hcast_heq h1 _
      have hb : e (e.symm ⟨j, k⟩) = ⟨j, k⟩ := e.apply_symm_apply _
      have hc' : HEq (e (e.symm ⟨j, k⟩)).2 k := by rw [hb]
      exact eq_of_heq (ha.trans hc')
  simpa using hbi

private def fiberPermEquiv {n : ℕ} {x y : Fin n → Fin n}
    (e : ∀ j : Fin n, {i : Fin n // y i = j} ≃ {i : Fin n // x i = j}) :
    Equiv.Perm (Fin n) where
  toFun i := (e (y i) ⟨i, rfl⟩).val
  invFun i := ((e (x i)).symm ⟨i, rfl⟩).val
  left_inv i := by
    let p := e (y i) ⟨i, rfl⟩
    have hx : x p.val = y i := p.property
    have hsub : ((e (x p.val)).symm ⟨p.val, rfl⟩).val = ((e (y i)).symm p).val := by
      have : ∀ (j : Fin n) (hj : x p.val = j),
          ((e j).symm ⟨p.val, hj⟩).val = ((e (x p.val)).symm ⟨p.val, rfl⟩).val := by
        rintro j rfl; rfl
      exact (this (y i) hx).symm
    change ((e (x p.val)).symm ⟨p.val, rfl⟩).val = i
    rw [hsub, Equiv.symm_apply_apply]
  right_inv i := by
    let q := (e (x i)).symm ⟨i, rfl⟩
    have hy : y q.val = x i := q.property
    have hsub : (e (y q.val) ⟨q.val, rfl⟩).val = (e (x i) q).val := by
      have : ∀ (j : Fin n) (hj : y q.val = j),
          (e j ⟨q.val, hj⟩).val = (e (y q.val) ⟨q.val, rfl⟩).val := by
        rintro j rfl; rfl
      exact (this (x i) hy).symm
    change (e (y q.val) ⟨q.val, rfl⟩).val = i
    rw [hsub, Equiv.apply_symm_apply]

private theorem exists_perm_of_occupationCount_eq {n : ℕ} {x y : Fin n → Fin n}
    (hxy : occupationCount x = occupationCount y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  have heq : ∀ j : Fin n,
      Nonempty ({i : Fin n // y i = j} ≃ {i : Fin n // x i = j}) := fun j ↦ by
    refine Fintype.card_eq.mp ?_
    have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) hxy
    simp only [Fintype.card_subtype]
    simpa [occupationCount_apply] using hj.symm
  let e : ∀ j : Fin n, {i : Fin n // y i = j} ≃ {i : Fin n // x i = j} := fun j ↦ (heq j).some
  refine ⟨fiberPermEquiv e, funext fun i ↦ (e (y i) ⟨i, rfl⟩).property⟩

private theorem card_perm_comp_eq {n : ℕ} (x : Fin n → Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ x ∘ σ = x).card =
      (occupationCount x).prod fun _ k ↦ k.factorial := by
  classical
  let G := ∀ j : Fin n, Equiv.Perm {i : Fin n // x i = j}
  have hprod : (occupationCount x).prod (fun _ k ↦ k.factorial) = Fintype.card G := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero), Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype, occupationCount_apply]
  rw [hprod]
  let heq : {σ : Equiv.Perm (Fin n) // x ∘ σ = x} ≃ G :=
    { toFun := fun ⟨σ, hσ⟩ j ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa [hi] using congrFun hσ i⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by
            have h := congrFun hσ (σ.symm i); simpa [hi] using h.symm⟩
          left_inv := fun ⟨i, _⟩ ↦ by ext; simp
          right_inv := fun ⟨i, _⟩ ↦ by ext; simp }
      invFun := fun g ↦ ⟨fiberPermEquiv g, funext fun i ↦ (g (x i) ⟨i, rfl⟩).property⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext i; rfl
      right_inv := fun g ↦ by
        funext j
        ext ⟨i, hi⟩
        cases hi
        rfl }
  rw [← Fintype.card_congr heq, Fintype.card_subtype]

/-- **Multinomial fiber identity**: for any `c : Fin n →₀ ℕ` of degree `n`, the number of vectors
`x : Fin n → Fin n` with occupation count `c` satisfies
`#{x | occupationCount x = c} * ∏ k, (c k)! = n!`. -/
theorem card_filter_occupationCount_eq {n : ℕ} (c : Fin n →₀ ℕ) (hc : c.degree = n) :
    (Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c).card *
        (c.prod fun _ k ↦ k.factorial) = n.factorial := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_occupationCount_eq c hc
  let S := Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), x₀ ∘ σ ∈ S := fun σ _ ↦ by
    simp [S, hx₀]
  have hfiber : ∀ x ∈ S,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ x₀ ∘ σ = x).card =
        c.prod fun _ k ↦ k.factorial := fun x hx ↦ by
    obtain ⟨τ, hτ⟩ := exists_perm_of_occupationCount_eq (hx₀.trans (Finset.mem_filter.mp hx).2.symm)
    have hbi : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ x₀ ∘ σ = x).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ x₀ ∘ σ = x₀).card := by
      refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) (fun σ hσ ↦ ?_)
        (fun _ _ _ _ h ↦ mul_right_cancel h) (fun σ hσ ↦ ⟨σ * τ, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i
        have h1 := congrFun hσ (τ⁻¹ i)
        have h2 := congrFun hτ (τ⁻¹ i)
        simp only [Function.comp_apply, Equiv.Perm.coe_mul] at h1 h2 ⊢
        rw [h1, ← h2]
        simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i
        have h1 := congrFun hσ (τ i)
        have h2 := congrFun hτ i
        simp only [Function.comp_apply, Equiv.Perm.coe_mul] at h1 h2 ⊢
        rw [h1, h2]
    rw [hbi, card_perm_comp_eq, hx₀]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ x₀ ∘ σ)
    (s := Finset.univ) (t := S) hmaps
  have hsum' : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      S.card * (c.prod fun _ k ↦ k.factorial) := by
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum'
  exact hsum'.symm

/-- Exact multinomial cardinality of the occupation-count fiber `#{x | occupationCount x = c}`. -/
theorem card_filter_occupationCount_eq_div {n : ℕ} (c : Fin n →₀ ℕ) (hc : c.degree = n) :
    (Finset.univ.filter fun x : Fin n → Fin n ↦ occupationCount x = c).card =
      n.factorial / (c.prod fun _ k ↦ k.factorial) := by
  have hpos : 0 < c.prod fun _ k ↦ k.factorial := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero)]
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (c j))
  rw [← card_filter_occupationCount_eq c hc, Nat.mul_div_cancel _ hpos]

private theorem coeff_prod_sum_X {R : Type*} [CommSemiring R] {n : ℕ} (c : Fin n →₀ ℕ) :
    (∏ i : Fin n,
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          (MvPolynomial.X j : MvPolynomial (Fin n) R)).coeff c =
      ((Finset.univ.filter fun a : Fin n → Fin n ↦
        (∀ i : Fin n, a i ≤ i) ∧ occupationCount a = c).card : R) := by
  classical
  have hexp :
      (∏ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≤ i), (MvPolynomial.X j : MvPolynomial (Fin n) R)) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin n ↦ ∀ i : Fin n, a i ≤ i),
          MvPolynomial.monomial (occupationCount a) (1 : R) := by
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun f _ i ↦ f i (Finset.mem_univ i))
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦
        (Finset.mem_filter.mp (Finset.mem_pi.mp hf i (Finset.mem_univ i))).2⟩)
      (fun f₁ _ f₂ _ h ↦ by funext i _; exact congrFun h i)
      (fun a ha ↦ ⟨fun i _ ↦ a i,
        Finset.mem_pi.mpr fun i _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2 i⟩, rfl⟩)
      (fun f _ ↦ ?_)
    have hmon := MvPolynomial.monomial_sum_prod (R := R) (Finset.univ : Finset (Fin n))
      (fun i ↦ Finsupp.single (f i (Finset.mem_univ i)) 1) (fun _ ↦ (1 : R))
    simpa [MvPolynomial.X, occupationCount_def] using hmon.symm
  rw [hexp, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

/-- A monomial exponent `c : Fin n →₀ ℕ` lies in the support of
`∏ i : Fin n, ∑ j ≤ i, X j` over any characteristic-zero commutative semiring if and only if
`c` is a parking count vector. -/
theorem mem_support_prod_sum_X_iff {R : Type*} [CommSemiring R] [CharZero R]
    {n : ℕ} (c : Fin n →₀ ℕ) :
    c ∈ (∏ i : Fin n,
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          (MvPolynomial.X j : MvPolynomial (Fin n) R)).support ↔
      IsParkingCount c := by
  rw [MvPolynomial.mem_support_iff, coeff_prod_sum_X, Nat.cast_ne_zero, Finset.card_ne_zero]
  constructor
  · rintro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hpf : IsParkingFunction a :=
      (isParkingFunction_iff_exists_perm_le a).mpr ⟨Equiv.refl _, ha.1⟩
    rw [← ha.2]
    exact (isParkingFunction_iff_isParkingCount a).mp hpf
  · intro hc
    obtain ⟨x, hx⟩ := exists_occupationCount_eq c hc.1
    have hpf : IsParkingFunction x :=
      (isParkingFunction_iff_isParkingCount x).mpr (hx.symm ▸ hc)
    refine ⟨x ∘ Tuple.sort x, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(isParkingFunction_iff_comp_sort_le x).mp hpf, by rw [occupationCount_comp_equiv, hx]⟩

/-- The support of `∏ i : Fin n, ∑ j ≤ i, X j` over any characteristic-zero commutative semiring
equals the set of parking count vectors `{c : Fin n →₀ ℕ | IsParkingCount c}`. -/
theorem support_prod_sum_X_eq_parkingCounts {R : Type*} [CommSemiring R] [CharZero R] (n : ℕ) :
    ((∏ i : Fin n,
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          (MvPolynomial.X j : MvPolynomial (Fin n) R)).support : Set (Fin n →₀ ℕ)) =
      {c : Fin n →₀ ℕ | IsParkingCount c} := by
  ext c
  exact mem_support_prod_sum_X_iff c

/-! ### Konheim–Weiss / Pollak circular enumeration -/

private def embedZMod {n : ℕ} (x : Fin n → Fin n) : Fin n → ZMod (n + 1) :=
  fun i ↦ ((x i).val : ZMod (n + 1))

private theorem embedZMod_injective {n : ℕ} : Function.Injective (@embedZMod n) := by
  intro x y hxy
  funext i
  have hi := congrArg ZMod.val (congrFun hxy i)
  rw [embedZMod, embedZMod, ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).isLt),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (y i).isLt)] at hi
  exact Fin.ext hi

private def IsGoodZMod {n : ℕ} (y : Fin n → ZMod (n + 1)) : Prop :=
  ∀ k : Fin n, k.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ k.val).card

private theorem isGoodZMod_embedZMod {n : ℕ} (x : Fin n → Fin n) :
    IsGoodZMod (embedZMod x) ↔ IsParkingFunction x := by
  have hval : ∀ i : Fin n, (embedZMod x i).val = (x i).val := fun i ↦
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).isLt)
  simp only [IsGoodZMod, isParkingFunction_iff, hval, Fin.le_def]

private theorem exists_embedZMod_of_isGoodZMod {n : ℕ} {y : Fin n → ZMod (n + 1)}
    (hy : IsGoodZMod y) : ∃ x : Fin n → Fin n, IsParkingFunction x ∧ embedZMod x = y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, funext fun i ↦ Fin.elim0 i⟩
  · have hlt : ∀ i : Fin n, (y i).val < n := by
      have htop : n ≤ (Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ n - 1).card := by
        have h := hy ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        simpa [Nat.sub_add_cancel hn] using h
      have hfull : (Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ n - 1) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        have hle : (Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ n - 1).card ≤ n := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
        simp only [Fintype.card_fin]
        omega
      intro i
      have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ (y i).val ≤ n - 1 := by
        rw [hfull]; exact Finset.mem_univ i
      have hle := (Finset.mem_filter.mp hi).2
      omega
    let x : Fin n → Fin n := fun i ↦ ⟨(y i).val, hlt i⟩
    have hembed : embedZMod x = y := by funext i; simp [embedZMod, x]
    exact ⟨x, (isGoodZMod_embedZMod x).mp (hembed.symm ▸ hy), hembed⟩

private theorem shift_unique {n : ℕ} (y : Fin n → ZMod (n + 1)) {c₁ c₂ : ZMod (n + 1)}
    (h₁ : IsGoodZMod fun i ↦ y i + c₁) (h₂ : IsGoodZMod fun i ↦ y i + c₂) : c₁ = c₂ := by
  by_contra hne
  let z : Fin n → ZMod (n + 1) := fun i ↦ y i + c₁
  let e : ZMod (n + 1) := c₂ - c₁
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hepos : 0 < e.val :=
    Nat.pos_of_ne_zero fun h ↦ he0 (by rw [← ZMod.natCast_zmod_val e, h]; simp)
  have helt : e.val < n + 1 := ZMod.val_lt e
  have hz2 : IsGoodZMod fun i ↦ z i + e := by convert h₂ using 1; funext i; simp [z, e]
  let d : ℕ := n + 1 - e.val
  let A := Finset.univ.filter fun i : Fin n ↦ (z i).val ≤ d - 1
  let B := Finset.univ.filter fun i : Fin n ↦ (z i + e).val ≤ e.val - 1
  have hA : d ≤ A.card := by simpa [A, show d - 1 + 1 = d by omega] using h₁ ⟨d - 1, by omega⟩
  have hB : e.val ≤ B.card := by
    simpa [B, Nat.sub_add_cancel hepos] using hz2 ⟨e.val - 1, by omega⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    have hzi : (z i).val ≤ d - 1 := (Finset.mem_filter.mp hiA).2
    have hzie : (z i + e).val ≤ e.val - 1 := (Finset.mem_filter.mp hiB).2
    have hadd : (z i + e).val = (z i).val + e.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcard : d + e.val ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hdisj]; exact Nat.add_le_add hA hB
  have hle_n : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
  omega

private theorem mod_inj_on_Ico {a d m : ℕ} (hd : d ≤ m) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Ico a (a + d)) (hr₂ : r₂ ∈ Finset.Ico a (a + d))
    (hmod : r₁ % m = r₂ % m) : r₁ = r₂ := by
  have h1 := Finset.mem_Ico.mp hr₁
  have h2 := Finset.mem_Ico.mp hr₂
  have h1' : r₁ = m * (r₁ / m) + r₁ % m := (Nat.div_add_mod r₁ m).symm
  have h2' : r₂ = m * (r₂ / m) + r₂ % m := (Nat.div_add_mod r₂ m).symm
  have hq : r₁ / m = r₂ / m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : m * (r₁ / m) + m ≤ m * (r₂ / m) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left m hlt
      omega
    · have hmul : m * (r₂ / m) + m ≤ m * (r₁ / m) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left m hgt
      omega
  rw [h1', h2', hq, hmod]

private theorem shift_exists {n : ℕ} (y : Fin n → ZMod (n + 1)) :
    ∃ c : ZMod (n + 1), IsGoodZMod fun i ↦ y i + c := by
  let cnt : ℕ → ℤ := fun r ↦
    ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % (n + 1)).card : ℤ) - 1
  let g : ℕ → ℤ := fun t ↦ ∑ r ∈ Finset.range t, cnt r
  have hperiod : ∀ t : ℕ, g (t + (n + 1)) = g t - 1 := fun t ↦ by
    have hsplit : g (t + (n + 1)) = g t + ∑ r ∈ Finset.Ico t (t + (n + 1)), cnt r := by
      simp only [g, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right t (n + 1))]
    rw [hsplit]
    have hmod_bij :
        ∑ r ∈ Finset.Ico t (t + (n + 1)),
            ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % (n + 1)).card : ℤ) =
          ∑ s ∈ Finset.range (n + 1),
            ((Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card : ℤ) := by
      refine Finset.sum_bij (fun r _ ↦ r % (n + 1))
        (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt r (Nat.succ_pos n)))
        (fun r₁ hr₁ r₂ hr₂ hmod ↦ mod_inj_on_Ico le_rfl hr₁ hr₂ hmod)
        (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      have hslt : s < n + 1 := Finset.mem_range.mp hs
      have htm : t % (n + 1) < n + 1 := Nat.mod_lt t (Nat.succ_pos n)
      refine ⟨t + (s + (n + 1) - t % (n + 1)) % (n + 1),
        Finset.mem_Ico.mpr
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos n)) t⟩, ?_⟩
      calc (t + (s + (n + 1) - t % (n + 1)) % (n + 1)) % (n + 1)
          = (t % (n + 1) + (s + (n + 1) - t % (n + 1)) % (n + 1)) % (n + 1) := by
              rw [Nat.add_mod, Nat.mod_mod]
        _ = (t % (n + 1) + (s + (n + 1) - t % (n + 1))) % (n + 1) := Nat.add_mod_mod _ _ _
        _ = (s + (n + 1)) % (n + 1) := by
              rw [show t % (n + 1) + (s + (n + 1) - t % (n + 1)) = s + (n + 1) by omega]
        _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hslt]
    have htot : ∑ s ∈ Finset.range (n + 1),
        (Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card = n := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range (n + 1)).biUnion
            (fun s ↦ Finset.univ.filter fun i : Fin n ↦ (y i).val = s) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact ⟨(y i).val, ZMod.val_lt (y i), rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hsum_cnt : ∑ r ∈ Finset.Ico t (t + (n + 1)), cnt r = -1 := by
      simp only [cnt, Finset.sum_sub_distrib, hmod_bij, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
      have htotZ : (∑ s ∈ Finset.range (n + 1),
          ((Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card : ℤ)) = n := by
        exact_mod_cast htot
      rw [htotZ]
      push_cast
      omega
    linarith
  have hdiff : ∀ a d : ℕ, d ≤ n + 1 →
      g (a + d) - g a =
        ((Finset.univ.filter fun i : Fin n ↦
          (y i + -(a : ZMod (n + 1))).val < d).card : ℤ) - (d : ℤ) := fun a d hd ↦ by
    have hsplit : g (a + d) - g a = ∑ r ∈ Finset.Ico a (a + d), cnt r := by
      have h := Finset.sum_range_add_sum_Ico cnt (Nat.le_add_right a d)
      linarith
    rw [hsplit]
    simp only [cnt, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    congr 1
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, ⟨har, hrad⟩, hir⟩
        have hcast : y i = (r : ZMod (n + 1)) := by
          rw [← ZMod.natCast_zmod_val (y i), hir, ZMod.natCast_mod]
        have hsub : y i + -(a : ZMod (n + 1)) = ((r - a : ℕ) : ZMod (n + 1)) := by
          rw [hcast, ← sub_eq_add_neg, Nat.cast_sub har]
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        omega
      · intro hlt
        let s := (y i + -(a : ZMod (n + 1))).val
        refine ⟨a + s, ⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        have hcast : ((a + s : ℕ) : ZMod (n + 1)) = y i := by
          push_cast; simp [s]
        rw [← hcast, ZMod.val_natCast]
    · intro r₁ hr₁ r₂ hr₂ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne (mod_inj_on_Ico hd hr₁ hr₂
          ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
  have hne_range : (Finset.range (n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let m₀ : ℤ := ((Finset.range (n + 1)).image g).min' (hne_range.image g)
  have hm₀_mem : m₀ ∈ (Finset.range (n + 1)).image g := Finset.min'_mem _ _
  have hm₀_le : ∀ t < n + 1, m₀ ≤ g t := fun t ht ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem g (Finset.mem_range.mpr ht))
  let mins := (Finset.range (n + 1)).filter fun t ↦ g t = m₀
  have hmins_ne : mins.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := Finset.mem_image.mp hm₀_mem
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
  let t₀ : ℕ := mins.min' hmins_ne
  have ht₀_mem : t₀ ∈ mins := Finset.min'_mem mins hmins_ne
  have ht₀_lt : t₀ < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
  have ht₀_val : g t₀ = m₀ := (Finset.mem_filter.mp ht₀_mem).2
  have ht₀_strict : ∀ u < t₀, m₀ < g u := fun u hu ↦
    lt_of_le_of_ne (hm₀_le u (hu.trans ht₀_lt)) fun heq ↦
      not_lt_of_ge (Finset.min'_le mins u
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans ht₀_lt), heq.symm⟩)) hu
  refine ⟨-(t₀ : ZMod (n + 1)), fun k ↦ ?_⟩
  have hge : 0 ≤ g (t₀ + (k.val + 1)) - g t₀ := by
    rcases lt_or_ge (t₀ + (k.val + 1)) (n + 1) with hlt | hge
    · linarith [hm₀_le (t₀ + (k.val + 1)) hlt]
    · let u := t₀ + (k.val + 1) - (n + 1)
      have hrew : t₀ + (k.val + 1) = u + (n + 1) := by omega
      have hper := hperiod u
      have hstr := ht₀_strict u (by omega)
      rw [hrew, hper, ht₀_val]
      omega
  have hd := hdiff t₀ (k.val + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt k.isLt))
  rw [hd] at hge
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦
        (y i + -(t₀ : ZMod (n + 1))).val < k.val + 1).card =
      (Finset.univ.filter fun i : Fin n ↦
        (y i + -(t₀ : ZMod (n + 1))).val ≤ k.val).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Nat.lt_succ_iff)
  rw [hcard_eq] at hge
  dsimp only
  omega

/-- **Konheim–Weiss / Pollak theorem**: the number of parking functions of length `n` is
`(n + 1) ^ (n - 1)`. -/
theorem card_parkingFunctions (n : ℕ) :
    (parkingFunctions n).card = (n + 1) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · classical
    let F : {x : Fin n → Fin n // x ∈ parkingFunctions n} × ZMod (n + 1) →
        (Fin n → ZMod (n + 1)) :=
      fun ⟨⟨x, _⟩, c⟩ i ↦ embedZMod x i + c
    have hinj : Function.Injective F := by
      rintro ⟨⟨x₁, hx₁⟩, c₁⟩ ⟨⟨x₂, hx₂⟩, c₂⟩ heq
      have hgood₁ : IsGoodZMod (embedZMod x₁) :=
        (isGoodZMod_embedZMod x₁).mpr (mem_parkingFunctions.mp hx₁)
      have hgood₂ : IsGoodZMod (embedZMod x₂) :=
        (isGoodZMod_embedZMod x₂).mpr (mem_parkingFunctions.mp hx₂)
      have hshift₁ : IsGoodZMod fun i ↦ F (⟨x₁, hx₁⟩, c₁) i + (-c₁) := by
        convert hgood₁ using 1; funext i; simp [F]
      have hshift₂ : IsGoodZMod fun i ↦ F (⟨x₁, hx₁⟩, c₁) i + (-c₂) := by
        rw [heq]; convert hgood₂ using 1; funext i; simp [F]
      have hc : c₁ = c₂ := neg_injective (shift_unique _ hshift₁ hshift₂)
      subst hc
      have hxx : x₁ = x₂ := embedZMod_injective (funext fun i ↦ add_right_cancel (congrFun heq i))
      subst hxx
      rfl
    have hsurj : Function.Surjective F := fun y ↦ by
      obtain ⟨c, hc⟩ := shift_exists y
      obtain ⟨x, hxpf, hxe⟩ := exists_embedZMod_of_isGoodZMod hc
      refine ⟨(⟨x, mem_parkingFunctions.mpr hxpf⟩, -c), funext fun i ↦ ?_⟩
      simp [F, congrFun hxe i]
    have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
    have hpow : (n + 1) ^ n = (n + 1) ^ (n - 1) * (n + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow] at hcard
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hcard

/-! ### Exact one-coordinate marginal counts and reflection symmetry -/

/-- The number of parking functions `x : Fin n → Fin n` whose first coordinate equals `j`. -/
def parkingFirstCount (n : ℕ) (j : Fin n) : ℕ :=
  ((parkingFunctions n).filter fun x ↦ x ⟨0, Fin.pos j⟩ = j).card

/-- Definitional unfolding of `Combinatorics.parkingFirstCount`. -/
theorem parkingFirstCount_def (n : ℕ) (j : Fin n) :
    parkingFirstCount n j =
      ((parkingFunctions n).filter fun x ↦ x ⟨0, Fin.pos j⟩ = j).card := by
  rfl

/-- By permutation invariance, every coordinate `i : Fin n` has the same marginal count
`Combinatorics.parkingFirstCount n j`. -/
theorem card_filter_parkingFunctions_apply_eq {n : ℕ} (i j : Fin n) :
    ((parkingFunctions n).filter fun x ↦ x i = j).card = parkingFirstCount n j := by
  rw [parkingFirstCount_def]
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, Fin.pos j⟩ i
  refine Finset.card_bij (fun x _ ↦ x ∘ σ) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ funext fun k ↦ by simpa [Function.comp_apply, σ] using congrFun h (σ k))
    (fun y hy ↦ ⟨y ∘ σ, ?_, funext fun k ↦ by simp [Function.comp_apply, σ]⟩)
  · simp only [Finset.mem_filter, mem_parkingFunctions, Function.comp_apply] at hx ⊢
    exact ⟨(isParkingFunction_comp_equiv x σ).mpr hx.1, by simp [σ, hx.2]⟩
  · simp only [Finset.mem_filter, mem_parkingFunctions, Function.comp_apply] at hy ⊢
    exact ⟨(isParkingFunction_comp_equiv y σ).mpr hy.1, by simp [σ, hy.2]⟩

/-- The marginal counts sum over all slots `j : Fin n` to the total number of parking functions. -/
theorem sum_parkingFirstCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, parkingFirstCount n j = (parkingFunctions n).card := by
  simp only [parkingFirstCount_def]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun j ↦ (parkingFunctions n).filter fun x ↦ x ⟨0, Fin.pos j⟩ = j) := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨x ⟨0, hn⟩, hx, rfl⟩⟩

/-- Exact count of parking functions with first entry equal to the last slot `Fin.last n`:
`parkingFirstCount (n + 1) (Fin.last n) = (parkingFunctions n).card`. -/
theorem parkingFirstCount_last (n : ℕ) :
    parkingFirstCount (n + 1) (Fin.last n) = (parkingFunctions n).card := by
  rw [parkingFirstCount_def]
  have hlt_tail : ∀ x : Fin (n + 1) → Fin (n + 1),
      IsParkingFunction x → x 0 = Fin.last n → ∀ i : Fin n, (x i.succ).val < n := by
    intro x hx hx0 i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · let S := Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ ⟨n - 1, by omega⟩
      have htop : n ≤ S.card := by
        have h := hx ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt hn Nat.one_pos)⟩
        simpa [S, Nat.sub_add_cancel hn] using h
      have h0not : (0 : Fin (n + 1)) ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hx0]
        change ¬ n ≤ n - 1
        omega
      have hsub : S ⊆ Finset.univ.erase (0 : Fin (n + 1)) :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ S, h0not⟩
      have hSe : S = Finset.univ.erase (0 : Fin (n + 1)) :=
        Finset.eq_of_subset_of_card_le hsub (by simp; omega)
      have hi_mem : i.succ ∈ S := by
        rw [hSe]; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
      have hle : (x i.succ).val ≤ n - 1 := (Finset.mem_filter.mp hi_mem).2
      omega
  refine Finset.card_bij
    (fun x hx i ↦ ⟨(x i.succ).val, hlt_tail x (mem_parkingFunctions.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_filter.mp hx).2 i⟩)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
  · simp only [mem_parkingFunctions, isParkingFunction_iff]
    intro j
    have hxpf := mem_parkingFunctions.mp (Finset.mem_filter.mp hx).1
    have hx0 : x 0 = Fin.last n := (Finset.mem_filter.mp hx).2
    have hcard : (Finset.univ.filter fun i : Fin n ↦
          (⟨(x i.succ).val, hlt_tail x hxpf hx0 i⟩ : Fin n) ≤ j).card =
        (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ j.castSucc).card := by
      refine Finset.card_bij (fun i _ ↦ i.succ)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun k hk ↦ ?_)
      have hk_le : (x k).val ≤ j.val := (Finset.mem_filter.mp hk).2
      have hk0 : k ≠ 0 := by intro h0; subst h0; rw [hx0, Fin.val_last] at hk_le; omega
      refine ⟨k.pred hk0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred k hk0⟩
      change (x (k.pred hk0).succ).val ≤ j.val
      rw [Fin.succ_pred]
      exact hk_le
    rw [hcard]
    simpa using hxpf j.castSucc
  · funext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    · have hi := congrArg Fin.val (congrFun h i)
      exact Fin.ext hi
  · let x : Fin (n + 1) → Fin (n + 1) := Fin.cases (Fin.last n) (fun i ↦ (y i).castSucc)
    refine ⟨x, ?_, funext fun i ↦ Fin.ext (by simp [x])⟩
    simp only [Finset.mem_filter, mem_parkingFunctions, isParkingFunction_iff]
    refine ⟨fun j ↦ ?_, rfl⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hlast | hlt
    · have hfull : (Finset.univ.filter fun k : Fin (n + 1) ↦ x k ≤ j) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        change (x k).val ≤ j.val; omega
      rw [hfull, Finset.card_univ, Fintype.card_fin]
      omega
    · refine (mem_parkingFunctions.mp hy ⟨j.val, hlt⟩).trans ?_
      refine Finset.card_le_card_of_injOn Fin.succ (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hile : (y i).val ≤ j.val := hi
      change (x i.succ).val ≤ j.val
      simpa [x] using hile

private theorem tight_iff_card_eq {m : ℕ} (j : Fin (m + 1)) (hj : j.val < m)
    (x : Fin (m + 1) → Fin (m + 1)) :
    (IsParkingFunction x ∧ x 0 = j ∧
        ¬ IsParkingFunction (Function.update x 0 ⟨j.val + 1, by omega⟩)) ↔
      (IsParkingFunction x ∧ x 0 = j ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.val + 1) := by
  let jSucc : Fin (m + 1) := ⟨j.val + 1, by omega⟩
  have herase : x 0 = j →
      (Finset.univ.filter fun i : Fin (m + 1) ↦ Function.update x 0 jSucc i ≤ j) =
        (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).erase 0 := fun _ ↦ by
    ext i
    by_cases hi : i = 0
    · subst hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
      change ¬ j.val + 1 ≤ j.val; omega
    · simp [hi]
  constructor
  · rintro ⟨hx, hx0, hnot⟩
    refine ⟨hx, hx0, le_antisymm ?_ (hx j)⟩
    by_contra hlt
    apply hnot
    intro k
    rcases lt_trichotomy k j with hk | rfl | hk
    · have hsame : (Finset.univ.filter fun i : Fin (m + 1) ↦ Function.update x 0 jSucc i ≤ k) =
          Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ k := by
        ext i; by_cases hi : i = 0
        · subst hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, hx0]
          have : k.val < j.val := hk
          exact ⟨fun h ↦ by change j.val + 1 ≤ k.val at h; omega,
            fun h ↦ by change j.val ≤ k.val at h; omega⟩
        · simp [hi]
      rw [hsame]; exact hx k
    · rw [herase hx0, Finset.card_erase_of_mem (by simp [hx0])]; omega
    · have hsame : (Finset.univ.filter fun i : Fin (m + 1) ↦ Function.update x 0 jSucc i ≤ k) =
          Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ k := by
        ext i; by_cases hi : i = 0
        · subst hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, hx0]
          have : j.val < k.val := hk
          exact ⟨fun _ ↦ le_of_lt hk, fun _ ↦ by change j.val + 1 ≤ k.val; omega⟩
        · simp [hi]
      rw [hsame]; exact hx k
  · rintro ⟨hx, hx0, hcard⟩
    refine ⟨hx, hx0, fun hpf ↦ ?_⟩
    have hmj := hpf j
    rw [herase hx0, Finset.card_erase_of_mem (by simp [hx0]), hcard] at hmj
    omega

private theorem tight_fiber_card {m : ℕ} (j : Fin (m + 1)) (hj : j.val < m)
    (S : Finset (Fin m)) (hScard : S.card = j.val) :
    ((parkingFunctions (m + 1)).filter fun x ↦
        x 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.val + 1 ∧
          (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j) = S).card =
      (parkingFunctions j.val).card * (parkingFunctions (m - j.val)).card := by
  classical
  let C : Finset (Fin m) := Finset.univ \ S
  have hCcard : C.card = m - j.val := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  let eS : Fin j.val ≃o S := S.orderIsoOfFin hScard
  let eC : Fin (m - j.val) ≃o C := C.orderIsoOfFin hCcard
  let F := (parkingFunctions (m + 1)).filter fun x ↦
    x 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.val + 1 ∧
      (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j) = S
  have hlt_S : ∀ x ∈ F, ∀ r ∈ S, (x r.succ).val < j.val := by
    intro x hx r hr
    obtain ⟨hxpf, hx0, _, hpx⟩ := Finset.mem_filter.mp hx
    have hxpf := mem_parkingFunctions.mp hxpf
    have hjpos : 0 < j.val := by have := Finset.card_pos.mpr ⟨r, hr⟩; omega
    let A := Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ ⟨j.val - 1, by omega⟩
    have hAcard : j.val ≤ A.card := by
      simpa [A, Nat.sub_add_cancel hjpos] using hxpf ⟨j.val - 1, by omega⟩
    have hAsub : A ⊆ S.image Fin.succ := by
      intro i hi
      have hile : (x i).val ≤ j.val - 1 := (Finset.mem_filter.mp hi).2
      have hi0 : i ≠ 0 := by intro h0; subst h0; rw [hx0] at hile; omega
      refine Finset.mem_image.mpr ⟨i.pred hi0, ?_, Fin.succ_pred i hi0⟩
      rw [← hpx]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
      change (x i).val ≤ j.val; omega
    have hAB : A = S.image Fin.succ :=
      Finset.eq_of_subset_of_card_le hAsub
        (by rw [Finset.card_image_of_injective _ (Fin.succ_injective _), hScard]; exact hAcard)
    have hrmem : r.succ ∈ A := hAB.symm ▸ Finset.mem_image_of_mem Fin.succ hr
    have hle : (x r.succ).val ≤ j.val - 1 := (Finset.mem_filter.mp hrmem).2
    omega
  have hgt_C : ∀ x ∈ F, ∀ r ∈ C, j.val + 1 ≤ (x r.succ).val := by
    intro x hx r hr
    have hrnot : r ∉ Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j :=
      (Finset.mem_filter.mp hx).2.2.2 ▸ (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrnot
    have : j.val < (x r.succ).val := hrnot
    omega
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun x hx ↦
      (fun a : Fin j.val ↦ ⟨(x (eS a).val.succ).val, hlt_S x hx (eS a).val (eS a).property⟩,
       fun b : Fin (m - j.val) ↦ ⟨(x (eC b).val.succ).val - (j.val + 1), by omega⟩))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hxpf, hx0, hcard, hpx⟩ := Finset.mem_filter.mp hx
    have hxpf := mem_parkingFunctions.mp hxpf
    rw [Finset.mem_product, mem_parkingFunctions, mem_parkingFunctions]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hce : (Finset.univ.filter fun a : Fin j.val ↦
            (⟨(x (eS a).val.succ).val, hlt_S x hx (eS a).val (eS a).property⟩ : Fin j.val) ≤
              k).card =
          (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ ⟨k.val, k.isLt.trans j.isLt⟩).card := by
        refine Finset.card_bij (fun a _ ↦ (eS a).val.succ)
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun a₁ _ a₂ _ h ↦ eS.injective (Subtype.ext (Fin.succ_injective _ h)))
          (fun i hi ↦ ?_)
        have hile : (x i).val ≤ k.val := (Finset.mem_filter.mp hi).2
        have hi0 : i ≠ 0 := by intro h0; subst h0; rw [hx0] at hile; omega
        have hrS : i.pred hi0 ∈ S := by
          rw [← hpx]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
          change (x i).val ≤ j.val; omega
        refine ⟨eS.symm ⟨i.pred hi0, hrS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by simp [Fin.succ_pred]⟩
        change (x (eS (eS.symm ⟨i.pred hi0, hrS⟩)).val.succ).val ≤ k.val
        simpa [Fin.succ_pred] using hile
      rw [hce]; simpa using hxpf ⟨k.val, k.isLt.trans j.isLt⟩
    · have hxm := hxpf ⟨j.val + 1 + k.val, by omega⟩
      let L := Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j
      let R := Finset.univ.filter fun i : Fin (m + 1) ↦ j < x i ∧
        x i ≤ ⟨j.val + 1 + k.val, by omega⟩
      have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun i hiL hiR ↦
        not_lt_of_ge (Finset.mem_filter.mp hiL).2 (Finset.mem_filter.mp hiR).2.1
      have hunion : L ∪ R = Finset.univ.filter fun i : Fin (m + 1) ↦
          x i ≤ ⟨j.val + 1 + k.val, by omega⟩ := by
        ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
          (·.2), fun h ↦ (le_or_gt (x i) j).imp_right fun hgt ↦ ⟨hgt, h⟩⟩
      have hRcard : R.card = (Finset.univ.filter fun b : Fin (m - j.val) ↦
          (⟨(x (eC b).val.succ).val - (j.val + 1), by omega⟩ : Fin (m - j.val)) ≤ k).card := by
        refine (Finset.card_bij (fun b _ ↦ (eC b).val.succ) (fun b hb ↦ ?_)
          (fun b₁ _ b₂ _ h ↦ eC.injective (Subtype.ext (Fin.succ_injective _ h)))
          (fun i hi ↦ ?_)).symm
        · have hble : (x (eC b).val.succ).val - (j.val + 1) ≤ k.val := (Finset.mem_filter.mp hb).2
          have hge := hgt_C x hx (eC b).val (eC b).property
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · change j.val < (x (eC b).val.succ).val; omega
          · change (x (eC b).val.succ).val ≤ j.val + 1 + k.val; omega
        · have hi' := (Finset.mem_filter.mp hi).2
          have hi0 : i ≠ 0 := by intro h0; subst h0; rw [hx0] at hi'; exact lt_irrefl _ hi'.1
          have hrC : i.pred hi0 ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            rw [← hpx]; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.succ_pred, not_le]; exact hi'.1⟩
          refine ⟨eC.symm ⟨i.pred hi0, hrC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [Fin.succ_pred]⟩
          have hle : (x i).val ≤ j.val + 1 + k.val := hi'.2
          change (x (eC (eC.symm ⟨i.pred hi0, hrC⟩)).val.succ).val - (j.val + 1) ≤ k.val
          simp only [OrderIso.apply_symm_apply, Fin.succ_pred]; omega
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hRcard] at hxm
      have hLcard : L.card = j.val + 1 := hcard
      dsimp only at hxm ⊢
      omega
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hx0₁ := (Finset.mem_filter.mp hx₁).2.1
    have hx0₂ := (Finset.mem_filter.mp hx₂).2.1
    funext i
    refine Fin.cases (hx0₁.trans hx0₂.symm) (fun r ↦ ?_) i
    by_cases hrS : r ∈ S
    · have hv := congrArg Fin.val (congrFun h1 (eS.symm ⟨r, hrS⟩))
      simp only [OrderIso.apply_symm_apply] at hv
      exact Fin.ext hv
    · have hrC : r ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩
      have hv := congrArg Fin.val (congrFun h2 (eC.symm ⟨r, hrC⟩))
      have hg1 := hgt_C x₁ hx₁ r hrC
      have hg2 := hgt_C x₂ hx₂ r hrC
      simp only [OrderIso.apply_symm_apply] at hv
      exact Fin.ext (by omega)
  · rcases p with ⟨y, z⟩
    rw [Finset.mem_product, mem_parkingFunctions, mem_parkingFunctions] at hp
    rcases hp with ⟨hy, hz⟩
    dsimp only at hy hz
    let x : Fin (m + 1) → Fin (m + 1) := Fin.cases j fun r ↦
      if hrS : r ∈ S then ⟨(y (eS.symm ⟨r, hrS⟩)).val, (y _).isLt.trans j.isLt⟩
      else ⟨j.val + 1 + (z (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩⟩)).val, by
        have := (z (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩⟩)).isLt; omega⟩
    have hxS : ∀ r (hrS : r ∈ S), x r.succ =
      ⟨(y (eS.symm ⟨r, hrS⟩)).val, (y _).isLt.trans j.isLt⟩ :=
      fun r hrS ↦ by simp [x, hrS]
    have hxC : ∀ r (hrC : r ∈ C),
        x r.succ = ⟨j.val + 1 + (z (eC.symm ⟨r, hrC⟩)).val,
          by have := (z (eC.symm ⟨r, hrC⟩)).isLt; omega⟩ :=
      fun r hrC ↦ by simp [x, (Finset.mem_sdiff.mp hrC).2]
    have hpx : (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j) = S := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrS : r ∈ S
      · rw [hxS r hrS]; exact ⟨fun _ ↦ hrS, fun _ ↦ le_of_lt (y _).isLt⟩
      · rw [hxC r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩)]
        exact ⟨fun h ↦ by change j.val + 1 + _ ≤ j.val at h; omega, fun h ↦ absurd h hrS⟩
    have hcard_j : (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.val + 1 := by
      have hbi : ((Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).erase 0).card =
          (Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j).card := by
        refine (Finset.card_bij (fun r _ ↦ r.succ)
          (fun r hr ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun i hi ↦ ⟨i.pred (Finset.mem_erase.mp hi).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Fin.succ_pred] using (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2⟩,
            Fin.succ_pred i (Finset.mem_erase.mp hi).1⟩)).symm
      have hmem0 : (0 : Fin (m + 1)) ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j := by
        simp [x]
      rw [Finset.card_erase_of_mem hmem0, hpx, hScard] at hbi
      have hpos := Finset.card_pos.mpr ⟨0, hmem0⟩
      omega
    have hxpf : IsParkingFunction x := by
      intro k
      rcases lt_or_ge k.val j.val with hlt | hge
      · refine (hy ⟨k.val,
        hlt⟩).trans (Finset.card_le_card_of_injOn (fun a : Fin j.val ↦ (eS a).val.succ)
          (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ eS.injective (Subtype.ext (Fin.succ_injective _ h))))
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hxS (eS a).val (eS a).property]
        change (y (eS.symm (eS a))).val ≤ k.val
        rw [OrderIso.symm_apply_apply]
        exact ha
      · rcases eq_or_lt_of_le hge with heq | hgt
        · rw [show k = j from Fin.ext heq.symm, hcard_j]
        · have hzm : k.val - (j.val + 1) + 1 ≤
              (Finset.univ.filter fun b : Fin (m - j.val) ↦ z b ≤
                ⟨k.val - (j.val + 1), by omega⟩).card :=
            hz ⟨k.val - (j.val + 1), by omega⟩
          let L := Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j
          let R := (Finset.univ.filter fun b : Fin (m - j.val) ↦
              z b ≤ ⟨k.val - (j.val + 1), by omega⟩).image (fun b ↦ (eC b).val.succ)
          have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun i hiL hiR ↦ by
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hiR
            have hle : (x (eC b).val.succ).val ≤ j.val := (Finset.mem_filter.mp hiL).2
            rw [hxC (eC b).val (eC b).property] at hle
            dsimp only at hle
            omega
          have hsub : L ∪ R ⊆ Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ k := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_union.mp hi with hiL | hiR
            · exact (Finset.mem_filter.mp hiL).2.trans (le_of_lt hgt)
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hiR
              rw [hxC (eC b).val (eC b).property]
              have hble : (z b).val ≤ k.val - (j.val + 1) := (Finset.mem_filter.mp hb).2
              change j.val + 1 + (z (eC.symm (eC b))).val ≤ k.val
              rw [OrderIso.symm_apply_apply]; omega
          have hRcard : R.card = (Finset.univ.filter fun b : Fin (m - j.val) ↦
              z b ≤ ⟨k.val - (j.val + 1), by omega⟩).card :=
            Finset.card_image_of_injective _ fun b₁ b₂ h ↦
              eC.injective (Subtype.ext (Fin.succ_injective _ h))
          have htot := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hRcard] at htot
          have hLcard : L.card = j.val + 1 := hcard_j
          omega
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_parkingFunctions.mpr hxpf, rfl, hcard_j, hpx⟩, ?_⟩
    ext a
    · simp [hxS (eS a).val (eS a).property]
    · simp [hxC (eC a).val (eC a).property]

private theorem tight_set_card_succ {m : ℕ} (j : Fin (m + 1)) (hj : j.val < m) :
    ((parkingFunctions (m + 1)).filter fun x ↦
        x 0 = j ∧ ¬ IsParkingFunction (Function.update x 0 ⟨j.val + 1, by omega⟩)).card =
      m.choose j.val * (parkingFunctions j.val).card * (parkingFunctions (m - j.val)).card := by
  classical
  let T := (parkingFunctions (m + 1)).filter fun x ↦
    x 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.val + 1
  have hTeq : ((parkingFunctions (m + 1)).filter fun x ↦
        x 0 = j ∧ ¬ IsParkingFunction (Function.update x 0 ⟨j.val + 1, by omega⟩)) = T := by
    ext x
    simp only [T, Finset.mem_filter, mem_parkingFunctions]
    exact tight_iff_card_eq j hj x
  rw [hTeq]
  let projS : (Fin (m + 1) → Fin (m + 1)) → Finset (Fin m) :=
    fun x ↦ Finset.univ.filter fun r : Fin m ↦ x r.succ ≤ j
  have hmaps : ∀ x ∈ T, projS x ∈ (Finset.univ : Finset (Fin m)).powersetCard j.val := by
    intro x hx
    obtain ⟨_, hx0, hcard⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hbi : (projS x).card =
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).erase 0).card := by
      refine Finset.card_bij (fun r _ ↦ r.succ)
        (fun r hr ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun i hi ↦ ⟨i.pred (Finset.mem_erase.mp hi).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Fin.succ_pred] using (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2⟩,
          Fin.succ_pred i (Finset.mem_erase.mp hi).1⟩)
    rw [hbi, Finset.card_erase_of_mem (by simp [hx0]), hcard]
    omega
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j.val,
      (T.filter fun x ↦ projS x = S).card =
        (parkingFunctions j.val).card * (parkingFunctions (m - j.val)).card := by
    intro S hS
    have hfeq : T.filter (fun x ↦ projS x = S) = (parkingFunctions (m + 1)).filter fun x ↦
        x 0 = j ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ j).card = j.val + 1 ∧
          projS x = S := by
      ext x; simp [T, and_assoc]
    rw [hfeq]
    exact tight_fiber_card j hj S (Finset.mem_powersetCard.mp hS).2
  have hsum := Finset.card_eq_sum_card_fiberwise (f := projS) (s := T)
    (t := (Finset.univ : Finset (Fin m)).powersetCard j.val) hmaps
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- **Consecutive-difference decomposition** of the one-coordinate marginal counts:
for `j.1 + 1 < n`,
`parkingFirstCount n j = parkingFirstCount n (j + 1) + (n - 1).choose j * |PF_j| * |PF_{n-1-j}|`. -/
theorem parkingFirstCount_sub_succ {n : ℕ} (j : Fin n) (hj : j.val + 1 < n) :
    parkingFirstCount n j =
      parkingFirstCount n ⟨j.val + 1, hj⟩ +
        (n - 1).choose j.val * (parkingFunctions j.val).card *
          (parkingFunctions (n - 1 - j.val)).card := by
  classical
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let jSucc : Fin (m + 1) := ⟨j.val + 1, hj⟩
    let A := (parkingFunctions (m + 1)).filter fun x ↦ x 0 = j
    let A₁ := A.filter fun x ↦ IsParkingFunction (Function.update x 0 jSucc)
    let A₂ := A.filter fun x ↦ ¬ IsParkingFunction (Function.update x 0 jSucc)
    have hsplit : A.card = A₁.card + A₂.card :=
      (Finset.card_filter_add_card_filter_not (s := A)
        (p := fun x ↦ IsParkingFunction (Function.update x 0 jSucc))).symm
    have hA₁ : A₁.card = parkingFirstCount (m + 1) jSucc := by
      rw [parkingFirstCount_def]
      refine Finset.card_bij (fun x _ ↦ Function.update x 0 jSucc) (fun x hx ↦ ?_)
        (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
      · simp only [A₁, A, Finset.mem_filter, mem_parkingFunctions] at hx ⊢
        exact ⟨hx.2, Function.update_self 0 jSucc x⟩
      · simp only [A₁, A, Finset.mem_filter] at hx₁ hx₂
        funext i
        by_cases hi : i = 0
        · rw [hi, hx₁.1.2, hx₂.1.2]
        · simpa [Function.update_of_ne hi] using congrFun h i
      · simp only [Finset.mem_filter, mem_parkingFunctions] at hy
        have hy0 : y 0 = jSucc := hy.2
        refine ⟨Function.update y 0 j, ?_, ?_⟩
        · simp only [A₁, A, Finset.mem_filter, mem_parkingFunctions]
          refine ⟨⟨isParkingFunction_of_le hy.1 fun i ↦ ?_, Function.update_self 0 j y⟩, ?_⟩
          · by_cases hi : i = 0
            · subst hi; rw [Function.update_self, hy0]; change j.val ≤ j.val + 1; omega
            · rw [Function.update_of_ne hi]
          · have hupd : Function.update (Function.update y 0 j) 0 jSucc = y := by
              funext i; by_cases hi : i = 0
              · subst hi; simp [hy0]
              · simp [Function.update_of_ne hi]
            rw [hupd]; exact hy.1
        · funext i; by_cases hi : i = 0
          · subst hi; simp [hy0]
          · simp [Function.update_of_ne hi]
    have hA₂ : A₂.card =
        m.choose j.val * (parkingFunctions j.val).card * (parkingFunctions (m - j.val)).card := by
      have hA₂_eq : A₂ = (parkingFunctions (m + 1)).filter fun x ↦
          x 0 = j ∧ ¬ IsParkingFunction (Function.update x 0 ⟨j.val + 1, hj⟩) := by
        ext x; simp [A₂, A, jSucc, and_assoc]
      rw [hA₂_eq]
      exact tight_set_card_succ j (by omega)
    have hA : A.card = parkingFirstCount (m + 1) j := rfl
    simpa [Nat.add_sub_cancel] using hA.symm.trans (hsplit.trans (by rw [hA₁, hA₂]))

/-- The one-coordinate marginal count `Combinatorics.parkingFirstCount n` is antitone in the slot
index `j : Fin n`. -/
theorem parkingFirstCount_antitone (n : ℕ) : Antitone (parkingFirstCount n) := by
  intro j₁ j₂ hle
  suffices ∀ d a : ℕ, (ha : a + d < n) →
      parkingFirstCount n ⟨a + d, ha⟩ ≤ parkingFirstCount n ⟨a, by omega⟩ by
    have h := this (j₂.val - j₁.val) j₁.val (by omega)
    have h1 : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin n) = j₂ := Fin.ext (by simp; omega)
    have h2 : (⟨j₁.val, by omega⟩ : Fin n) = j₁ := Fin.ext rfl
    simpa [h1, h2] using h
  intro d
  induction d with
  | zero => intro a _; exact le_rfl
  | succ d ih =>
    intro a ha
    have hstep := parkingFirstCount_sub_succ (n := n) ⟨a + d, by omega⟩
      (by change a + d + 1 < n; omega)
    have hfin : (⟨a + d + 1, by omega⟩ : Fin n) = ⟨a + (d + 1), ha⟩ :=
      Fin.ext (by dsimp only; omega)
    dsimp only at hstep
    rw [hfin] at hstep
    exact (by omega : parkingFirstCount n ⟨a + (d + 1), ha⟩ ≤
      parkingFirstCount n ⟨a + d, by omega⟩).trans (ih a (by omega))

/-- **Reflection symmetry** of the one-coordinate marginal counts: for `n ≥ 2` and `1 ≤ j < n`,
`parkingFirstCount n j + parkingFirstCount n (n - j) = parkingFirstCount n 0`. -/
theorem parkingFirstCount_add_reflection {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    parkingFirstCount n ⟨j, hjn⟩ + parkingFirstCount n ⟨n - j, by omega⟩ =
      parkingFirstCount n ⟨0, by omega⟩ := by
  have hbase : parkingFirstCount n ⟨1, by omega⟩ + parkingFirstCount n ⟨n - 1, by omega⟩ =
      parkingFirstCount n ⟨0, by omega⟩ := by
    have h0 := parkingFirstCount_sub_succ (n := n) ⟨0, by omega⟩ (by change 0 + 1 < n; omega)
    have hlast : parkingFirstCount n ⟨n - 1, by omega⟩ = (parkingFunctions (n - 1)).card := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simpa [Fin.last] using parkingFirstCount_last m
    have hpf0 : (parkingFunctions 0).card = 1 := by rw [card_parkingFunctions]; simp
    dsimp only at h0
    simp only [Nat.choose_zero_right, hpf0, mul_one, Nat.sub_zero, one_mul] at h0
    have h1eq : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext rfl
    rw [h1eq] at h0
    omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  induction k with
  | zero => exact hbase
  | succ k ih =>
    have hk_lt : k + 1 < n := by omega
    have hprev := ih (by omega) hk_lt
    have hstep1 := parkingFirstCount_sub_succ (n := n) ⟨k + 1, hk_lt⟩ hjn
    have hstep2 := parkingFirstCount_sub_succ (n := n) ⟨n - (k + 2), by omega⟩
      (by change n - (k + 2) + 1 < n; omega)
    dsimp only at hstep1 hstep2
    have hfin2 : (⟨n - (k + 2) + 1, by omega⟩ : Fin n) = ⟨n - (k + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin2] at hstep2
    have hsymm :
        (n - 1).choose (k + 1) * (parkingFunctions (k + 1)).card *
            (parkingFunctions (n - 1 - (k + 1))).card =
          (n - 1).choose (n - (k + 2)) * (parkingFunctions (n - (k + 2))).card *
            (parkingFunctions (n - 1 - (n - (k + 2)))).card := by
      have hch : (n - 1).choose (n - (k + 2)) = (n - 1).choose (k + 1) := by
        rw [show n - (k + 2) = (n - 1) - (k + 1) by omega, Nat.choose_symm (by omega)]
      rw [hch, show n - 1 - (n - (k + 2)) = k + 1 by omega,
        show n - 1 - (k + 1) = n - (k + 2) by omega]
      ring
    have hfin1 : (⟨k + 1 + 1, hjn⟩ : Fin n) = ⟨k + 2, hjn⟩ := Fin.ext rfl
    have hfin3 : (⟨n - (k + 1 + 1), by omega⟩ : Fin n) = ⟨n - (k + 2), by omega⟩ := Fin.ext rfl
    rw [hfin1] at hstep1 ⊢
    rw [hfin3]
    omega

/-- Exact identity `(n + 1) * parkingFirstCount n 0 = 2 * (n + 1) ^ (n - 1)` for all `n ≥ 1`. -/
theorem mul_parkingFirstCount_zero {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * parkingFirstCount n ⟨0, hn⟩ = 2 * (n + 1) ^ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hsum := sum_parkingFirstCount (n := 1) le_rfl
    rw [card_parkingFunctions, Fin.sum_univ_one] at hsum
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [h0, hsum]
  · have hn2 : 2 ≤ n := hgt
    have hsum_all := sum_parkingFirstCount (n := n) hn
    rw [card_parkingFunctions] at hsum_all
    let f : ℕ → ℕ := fun k ↦ if hk : k < n then parkingFirstCount n ⟨k, hk⟩ else 0
    have hsum_range : ∑ j : Fin n, parkingFirstCount n j = ∑ k ∈ Finset.range n, f k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [f, j.isLt]
    have hsplit : ∑ k ∈ Finset.range n, f k = f 0 + ∑ k ∈ Finset.Ico 1 n, f k := by
      have h1 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
    have hrefl_sum : ∑ k ∈ Finset.Ico 1 n, f (n - k) = ∑ k ∈ Finset.Ico 1 n, f k := by
      refine Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ by have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
        (fun k hk ↦ ⟨n - k,
          by have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          by have := Finset.mem_Ico.mp hk; omega⟩)
        (fun _ _ ↦ rfl)
    have hadd_sum : ∑ k ∈ Finset.Ico 1 n, (f k + f (n - k)) =
        (n - 1) * parkingFirstCount n ⟨0, hn⟩ := by
      have hconst : ∀ k ∈ Finset.Ico 1 n, f k + f (n - k) = parkingFirstCount n ⟨0, hn⟩ := by
        intro k hk
        have h1 := (Finset.mem_Ico.mp hk).1
        have h2 := (Finset.mem_Ico.mp hk).2
        simp only [f, h2, show n - k < n by omega, dite_true]
        exact parkingFirstCount_add_reflection hn2 h1 h2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [Finset.sum_add_distrib, hrefl_sum] at hadd_sum
    have hf0 : f 0 = parkingFirstCount n ⟨0, hn⟩ := by simp [f, show 0 < n by omega]
    rw [hsum_range, hsplit, hf0] at hsum_all
    have hmul : (n + 1) * parkingFirstCount n ⟨0, hn⟩ =
        2 * parkingFirstCount n ⟨0, hn⟩ + (n - 1) * parkingFirstCount n ⟨0, hn⟩ := by
      rw [show n + 1 = 2 + (n - 1) by omega, add_mul]
    omega

/-- Exact count of parking functions starting at slot `0`:
`parkingFirstCount n 0 = 2 * (n + 1) ^ (n - 2)` for all `n ≥ 2`. -/
theorem parkingFirstCount_zero {n : ℕ} (hn : 2 ≤ n) :
    parkingFirstCount n ⟨0, by omega⟩ = 2 * (n + 1) ^ (n - 2) := by
  have h := mul_parkingFirstCount_zero (n := n) (by omega)
  have hpow : 2 * (n + 1) ^ (n - 1) = (n + 1) * (2 * (n + 1) ^ (n - 2)) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
  rw [hpow] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h

end Combinatorics
