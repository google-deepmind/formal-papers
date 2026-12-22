module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic

/-!
# Van Ham Thermometer Booleanization and Asynchronous Digraph Isomorphism

Formalizes Van Ham's thermometer encoding for mixed-arity multivalued state spaces
$\Omega = \prod_{i=0}^{n-1} \mathrm{Fin}(k_i)$ into the Boolean hypercube $\{0, 1\}^K$ with
$K = \sum_{i=0}^{n-1} (k_i - 1)$, establishing the monotone admissible locus, exact
$\ell^1$-to-Hamming isometry, Boolean specialization, and asynchronous digraph isomorphisms.

## Main definitions

- `PaperLib.MultivaluedFunction.VanHamIndex`, `PaperLib.MultivaluedFunction.vanHamLen`,
  `PaperLib.MultivaluedFunction.vanHamIndexEquivFin`, `PaperLib.MultivaluedFunction.vanHamBit`,
  `PaperLib.MultivaluedFunction.vanHamMap`, `PaperLib.MultivaluedFunction.vanHamVec`: thermometer
  coordinates, block-lexicographic flattening, and Van Ham embeddings.
- `PaperLib.MultivaluedFunction.IsAdmissible`, `PaperLib.MultivaluedFunction.admissibleSet`,
  `PaperLib.MultivaluedFunction.admissibleVecSet`, `PaperLib.MultivaluedFunction.vanHamInv`,
  `PaperLib.MultivaluedFunction.vanHamEquiv`, `PaperLib.MultivaluedFunction.vanHamVecEquiv`:
  monotone admissible locus, Hamming-weight inverse, and canonical bijections.
- `PaperLib.MultivaluedFunction.booleanizeFun`, `PaperLib.MultivaluedFunction.booleanizeFunVec`,
  `PaperLib.MultivaluedFunction.booleanizeNet`, `PaperLib.MultivaluedFunction.booleanizeNetVec`:
  Booleanized threshold components and Van Ham Booleanizations of multivalued networks.
- `PaperLib.MultivaluedFunction.l1Dist`, `PaperLib.MultivaluedFunction.asyncDigraphMV`,
  `PaperLib.MultivaluedFunction.asyncDigraphMVLoopless`,
  `PaperLib.MultivaluedFunction.asyncDigraphBool`,
  `PaperLib.MultivaluedFunction.asyncDigraphBoolLoopless`: discrete $\ell^1$ metric and
  asynchronous state-transition digraphs (with and without self-loops).

## Main results

- `PaperLib.MultivaluedFunction.card_vanHamIndex`,
  `PaperLib.MultivaluedFunction.vanHamInv_vanHamMap`,
  `PaperLib.MultivaluedFunction.vanHamMap_vanHamInv`,
  `PaperLib.MultivaluedFunction.range_vanHamMap`, `PaperLib.MultivaluedFunction.range_vanHamVec`:
  cardinality, left/right inverses, and range characterizations of the Van Ham map.
- `PaperLib.MultivaluedFunction.hammingDist_vanHamMap`,
  `PaperLib.MultivaluedFunction.hammingDist_vanHamVec`,
  `PaperLib.MultivaluedFunction.l1Dist_eq_one_iff_hammingDist_vanHamMap_eq_one`: exact
  $\ell^1$-to-Hamming isometry and unit-step neighbor preservation.
- `PaperLib.MultivaluedFunction.admissibleSet_two_eq_univ`,
  `PaperLib.MultivaluedFunction.booleanizeNet_two_eq`: Boolean specialization at uniform arity $2$.
- `PaperLib.MultivaluedFunction.asyncDigraphIso`,
  `PaperLib.MultivaluedFunction.asyncDigraphLooplessIso`,
  `PaperLib.MultivaluedFunction.asyncDigraphVecIso`,
  `PaperLib.MultivaluedFunction.asyncDigraphVecLooplessIso`: asynchronous state-transition digraph
  isomorphisms.

## References

- P. Van Ham, *How to deal with variables with more than two levels*, in *Kinetic Logic: A Boolean
  Approach to the Analysis of Complex Regulatory Systems*, Springer (1979),
  DOI: 10.1007/978-3-642-49321-8_15.
- S. Kauffman, C. Peterson, B. Samuelsson, and C. Troein, *Genetic networks with canalyzing Boolean
  rules are always stable*, Proceedings of the National Academy of Sciences (2004),
  DOI: 10.1073/pnas.0407783101.
- G. Didier, E. Remy, and C. Chaouiya, *Mapping multivalued onto Boolean dynamics*, Journal of
  Theoretical Biology (2010), DOI: 10.1016/j.jtbi.2010.09.017.
* Élisabeth Remy, Paul Ruet, *From multivalued to Boolean functions: preservation of soft nested
  canalization*, arXiv:2305.13766 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MultivaluedFunction

open Finset

/-! ### Van Ham Indexing, Map, Admissible Locus, and Booleanization -/

section VanHamDefs

/-- Sigma index type `(i : Fin n) × Fin (k i - 1)` for Van Ham thermometer coordinates. -/
abbrev VanHamIndex {n : ℕ} (k : Fin n → ℕ) : Type := (i : Fin n) × Fin (k i - 1)

/-- Total Boolean dimension $K = \sum_{i=0}^{n-1} (k_i - 1)$ of Van Ham Booleanization. -/
@[expose]
def vanHamLen {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ i : Fin n, (k i - 1)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.vanHamLen`. -/
lemma vanHamLen_def {n : ℕ} (k : Fin n → ℕ) : vanHamLen k = ∑ i : Fin n, (k i - 1) := rfl

/-- Cardinality of `VanHamIndex k` equals `vanHamLen k`. -/
theorem card_vanHamIndex {n : ℕ} (k : Fin n → ℕ) : Fintype.card (VanHamIndex k) = vanHamLen k := by
  simp [vanHamLen]

/-- Block-lexicographic equivalence `VanHamIndex k ≃ Fin (vanHamLen k)`. -/
def vanHamIndexEquivFin {n : ℕ} (k : Fin n → ℕ) : VanHamIndex k ≃ Fin (vanHamLen k) :=
  finSigmaFinEquiv

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.vanHamIndexEquivFin`. -/
lemma vanHamIndexEquivFin_def {n : ℕ} (k : Fin n → ℕ) :
    vanHamIndexEquivFin k = finSigmaFinEquiv := by
  rw [vanHamIndexEquivFin]

/-- Evaluation of `vanHamIndexEquivFin`. -/
lemma vanHamIndexEquivFin_apply {n : ℕ} (k : Fin n → ℕ) (ia : VanHamIndex k) :
    vanHamIndexEquivFin k ia = finSigmaFinEquiv ia := by
  rw [vanHamIndexEquivFin_def]
  rfl

/-- Explicit block-offset formula for `(vanHamIndexEquivFin k ia : ℕ)`. -/
@[simp, grind =]
lemma vanHamIndexEquivFin_apply_val {n : ℕ} (k : Fin n → ℕ) (ia : VanHamIndex k) :
    (vanHamIndexEquivFin k ia : ℕ) =
      ∑ j : Fin ia.1, (k (Fin.castLE ia.1.isLt.le j) - 1) + (ia.2 : ℕ) := by
  rw [vanHamIndexEquivFin_apply, finSigmaFinEquiv_apply]

/-- Single thermometer bit at `(i, a) : VanHamIndex k`: `true` if `a + 1 ≤ x i`, else `false`. -/
def vanHamBit {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i))
    (ia : VanHamIndex k) : Bool := decide (ia.2.val + 1 ≤ (x ia.1).val)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.vanHamBit`. -/
lemma vanHamBit_def {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i))
    (ia : VanHamIndex k) : vanHamBit k x ia = decide (ia.2.val + 1 ≤ (x ia.1).val) := by
  rw [vanHamBit]

@[simp, grind =]
lemma vanHamBit_eq_true_iff {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i))
    (ia : VanHamIndex k) : vanHamBit k x ia = true ↔ ia.2.val + 1 ≤ (x ia.1).val := by
  rw [vanHamBit_def, decide_eq_true_iff]

@[simp, grind =]
lemma vanHamBit_eq_false_iff {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i))
    (ia : VanHamIndex k) : vanHamBit k x ia = false ↔ (x ia.1).val ≤ ia.2.val := by
  simp [vanHamBit]

/-- The Van Ham map sending `x : (i : Fin n) → Fin (k i)` to `VanHamIndex k → Bool`. -/
def vanHamMap {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) : VanHamIndex k → Bool :=
  vanHamBit k x

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.vanHamMap`. -/
lemma vanHamMap_def {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) :
    vanHamMap k x = vanHamBit k x := by
  rw [vanHamMap]

@[simp, grind =]
lemma vanHamMap_apply {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i))
    (ia : VanHamIndex k) : vanHamMap k x ia = vanHamBit k x ia := by
  rw [vanHamMap_def]

/-- Flattened Van Ham Boolean vector on `Fin (vanHamLen k)`. -/
def vanHamVec {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) :
    Fin (vanHamLen k) → Bool := fun j ↦ vanHamMap k x ((vanHamIndexEquivFin k).symm j)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.vanHamVec`. -/
lemma vanHamVec_def {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) :
    vanHamVec k x = fun j ↦ vanHamMap k x ((vanHamIndexEquivFin k).symm j) := by
  funext j
  rw [vanHamVec]

@[simp, grind =]
lemma vanHamVec_apply {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i))
    (j : Fin (vanHamLen k)) :
    vanHamVec k x j = vanHamBit k x ((vanHamIndexEquivFin k).symm j) := by
  rw [vanHamVec, vanHamMap_apply]

@[simp, grind =]
lemma vanHamVec_comp_vanHamIndexEquivFin {n : ℕ} (k : Fin n → ℕ)
    (x : (i : Fin n) → Fin (k i)) : vanHamVec k x ∘ vanHamIndexEquivFin k = vanHamMap k x := by
  ext ia; simp

/-- Monotone thermometer admissibility predicate on `VanHamIndex k → Bool`. -/
def IsAdmissible {n : ℕ} (k : Fin n → ℕ) (y : VanHamIndex k → Bool) : Prop :=
  ∀ (i : Fin n) (a b : Fin (k i - 1)), a ≤ b → y ⟨i, b⟩ = true → y ⟨i, a⟩ = true

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsAdmissible`. -/
lemma isAdmissible_def {n : ℕ} (k : Fin n → ℕ) (y : VanHamIndex k → Bool) :
    IsAdmissible k y =
      ∀ (i : Fin n) (a b : Fin (k i - 1)), a ≤ b → y ⟨i, b⟩ = true → y ⟨i, a⟩ = true := by
  rw [IsAdmissible]

/-- Logical characterization of `PaperLib.MultivaluedFunction.IsAdmissible`. -/
lemma isAdmissible_iff {n : ℕ} (k : Fin n → ℕ) (y : VanHamIndex k → Bool) :
    IsAdmissible k y ↔
      ∀ (i : Fin n) (a b : Fin (k i - 1)), a ≤ b → y ⟨i, b⟩ = true → y ⟨i, a⟩ = true := Iff.rfl

/-- The admissible monotone locus in `VanHamIndex k → Bool`. -/
@[expose]
def admissibleSet {n : ℕ} (k : Fin n → ℕ) : Set (VanHamIndex k → Bool) := {y | IsAdmissible k y}

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.admissibleSet`. -/
lemma admissibleSet_def {n : ℕ} (k : Fin n → ℕ) : admissibleSet k = {y | IsAdmissible k y} := rfl

@[simp, grind =]
lemma mem_admissibleSet_iff {n : ℕ} (k : Fin n → ℕ) (y : VanHamIndex k → Bool) :
    y ∈ admissibleSet k ↔ IsAdmissible k y := Iff.rfl

/-- The admissible monotone locus in `Fin (vanHamLen k) → Bool`. -/
@[expose]
def admissibleVecSet {n : ℕ} (k : Fin n → ℕ) : Set (Fin (vanHamLen k) → Bool) :=
  {y | IsAdmissible k (y ∘ vanHamIndexEquivFin k)}

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.admissibleVecSet`. -/
lemma admissibleVecSet_def {n : ℕ} (k : Fin n → ℕ) :
    admissibleVecSet k = {y | IsAdmissible k (y ∘ vanHamIndexEquivFin k)} := rfl

@[simp, grind =]
lemma mem_admissibleVecSet_iff {n : ℕ} (k : Fin n → ℕ) (y : Fin (vanHamLen k) → Bool) :
    y ∈ admissibleVecSet k ↔ IsAdmissible k (y ∘ vanHamIndexEquivFin k) := Iff.rfl

private lemma card_filter_fin_Ico (N lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ N) :
    #{a : Fin N | lo ≤ a.val ∧ a.val < hi} = hi - lo := by
  symm
  rw [← Finset.card_fin (hi - lo)]
  refine Finset.card_bij
    (fun (j : Fin (hi - lo)) _ ↦ ⟨lo + j.val, by have hj := j.isLt; omega⟩)
    (fun j _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_add_right _ _, by have hj := j.isLt; dsimp; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    (fun a ha ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact ⟨⟨a.val - lo, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Explicit Hamming-weight inverse of the Van Ham map. -/
def vanHamInv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : VanHamIndex k → Bool) (i : Fin n) : Fin (k i) :=
  ⟨#{a : Fin (k i - 1) | y ⟨i, a⟩ = true}, by
    have hle : #{a : Fin (k i - 1) | y ⟨i, a⟩ = true} ≤ k i - 1 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k i - 1)))
        (fun a ↦ y ⟨i, a⟩ = true)
    have hki := hk i; omega⟩

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.vanHamInv`. -/
lemma vanHamInv_def {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : VanHamIndex k → Bool) (i : Fin n) :
    (vanHamInv k hk y i : ℕ) = #{a : Fin (k i - 1) | y ⟨i, a⟩ = true} := by
  rw [vanHamInv]

/-- Value of `(vanHamInv k hk y i : ℕ)` as the block Hamming weight. -/
lemma vanHamInv_val {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : VanHamIndex k → Bool) (i : Fin n) :
    (vanHamInv k hk y i : ℕ) = #{a : Fin (k i - 1) | y ⟨i, a⟩ = true} := by
  rw [vanHamInv]

/-- Left inverse property: `vanHamInv k hk (vanHamMap k x) = x`. -/
@[simp]
theorem vanHamInv_vanHamMap {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (x : (i : Fin n) → Fin (k i)) : vanHamInv k hk (vanHamMap k x) = x := by
  ext i; rw [vanHamInv_val]
  have hfilt : Finset.univ.filter (fun a : Fin (k i - 1) ↦ vanHamMap k x ⟨i, a⟩ = true) =
      Finset.univ.filter (fun a : Fin (k i - 1) ↦ 0 ≤ a.val ∧ a.val < (x i).val) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, vanHamMap_apply,
      vanHamBit_eq_true_iff, Nat.zero_le]; omega
  rw [hfilt, card_filter_fin_Ico (k i - 1) 0 (x i).val (Nat.zero_le _)
    (by have := (x i).isLt; omega), Nat.sub_zero]

/-- Right inverse property on admissible configurations: `vanHamMap k (vanHamInv k hk y) = y`. -/
@[simp]
theorem vanHamMap_vanHamInv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : VanHamIndex k → Bool) (hy : IsAdmissible k y) : vanHamMap k (vanHamInv k hk y) = y := by
  ext ⟨i, a⟩; cases hya : y ⟨i, a⟩
  · rw [vanHamMap_apply, vanHamBit_eq_false_iff, vanHamInv_val]
    have hsub : Finset.univ.filter (fun b : Fin (k i - 1) ↦ y ⟨i, b⟩ = true) ⊆
        Finset.univ.filter (fun b : Fin (k i - 1) ↦ 0 ≤ b.val ∧ b.val < a.val) := by
      intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hb ⊢
      by_contra hle; have htrue := hy i a b (Fin.le_def.mpr (by omega)) hb
      rw [hya] at htrue; exact Bool.false_ne_true htrue
    exact (Finset.card_le_card hsub).trans_eq <|
      (card_filter_fin_Ico (k i - 1) 0 a.val (Nat.zero_le _) (by have := a.isLt; omega)).trans
        (Nat.sub_zero _)
  · rw [vanHamMap_apply, vanHamBit_eq_true_iff, vanHamInv_val]
    have hsub : Finset.univ.filter (fun b : Fin (k i - 1) ↦ 0 ≤ b.val ∧ b.val < a.val + 1) ⊆
        Finset.univ.filter (fun b : Fin (k i - 1) ↦ y ⟨i, b⟩ = true) := by
      intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hy i b a (Fin.le_def.mpr (by omega)) hya
    exact ((card_filter_fin_Ico (k i - 1) 0 (a.val + 1) (Nat.zero_le _)
      (by have := a.isLt; omega)).trans (Nat.sub_zero _)).symm.trans_le (Finset.card_le_card hsub)

/-- Every image of `vanHamMap k` satisfies `IsAdmissible k`. -/
@[simp]
theorem isAdmissible_vanHamMap {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) :
    IsAdmissible k (vanHamMap k x) := by
  rw [isAdmissible_iff]; intro i a b hab hb
  simp only [vanHamMap_apply, vanHamBit_eq_true_iff] at hb ⊢
  exact le_trans (Nat.add_le_add_right hab 1) hb

/-- Every image of `vanHamMap k` belongs to `admissibleSet k`. -/
theorem vanHamMap_mem_admissibleSet {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) :
    vanHamMap k x ∈ admissibleSet k :=
  isAdmissible_vanHamMap k x

/-- The range of `vanHamMap k` equals `admissibleSet k`. -/
theorem range_vanHamMap {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    Set.range (vanHamMap k) = admissibleSet k := by
  refine Set.Subset.antisymm ?_ fun y hy ↦ ⟨vanHamInv k hk y, vanHamMap_vanHamInv k hk y hy⟩
  rintro y ⟨x, rfl⟩; exact vanHamMap_mem_admissibleSet k x

/-- `vanHamMap k` is injective. -/
theorem vanHamMap_injective {n : ℕ} (k : Fin n → ℕ) : Function.Injective (vanHamMap k) := by
  by_cases hk : ∀ i, 0 < k i
  · intro x₁ x₂ h; simpa [vanHamInv_vanHamMap] using congrArg (vanHamInv k hk) h
  · push Not at hk; obtain ⟨i, hi⟩ := hk
    have h0 : k i = 0 := Nat.eq_zero_of_le_zero hi
    intro x₁; exact Fin.elim0 (h0 ▸ x₁ i)

/-- Canonical bijection between `((i : Fin n) → Fin (k i))` and `admissibleSet k`. -/
def vanHamEquiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    ((i : Fin n) → Fin (k i)) ≃ admissibleSet k where
  toFun x := ⟨vanHamMap k x, vanHamMap_mem_admissibleSet k x⟩
  invFun y := vanHamInv k hk y.val
  left_inv x := vanHamInv_vanHamMap k hk x
  right_inv y := Subtype.ext (vanHamMap_vanHamInv k hk y.val y.property)

@[simp]
lemma vanHamEquiv_apply {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (x : (i : Fin n) → Fin (k i)) :
    (vanHamEquiv k hk x : VanHamIndex k → Bool) = vanHamMap k x := by
  rw [vanHamEquiv]
  rfl

@[simp]
lemma vanHamEquiv_symm_apply {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (y : admissibleSet k) :
    (vanHamEquiv k hk).symm y = vanHamInv k hk y.val := by
  rw [vanHamEquiv]
  rfl

/-- Every image of `vanHamVec k` belongs to `admissibleVecSet k`. -/
theorem vanHamVec_mem_admissibleVecSet {n : ℕ} (k : Fin n → ℕ) (x : (i : Fin n) → Fin (k i)) :
    vanHamVec k x ∈ admissibleVecSet k := by
  simp

/-- `vanHamVec k` is injective. -/
theorem vanHamVec_injective {n : ℕ} (k : Fin n → ℕ) : Function.Injective (vanHamVec k) := by
  intro x₁ x₂ h; apply vanHamMap_injective k
  rw [← vanHamVec_comp_vanHamIndexEquivFin k x₁, ← vanHamVec_comp_vanHamIndexEquivFin k x₂, h]

/-- The range of `vanHamVec k` equals `admissibleVecSet k`. -/
theorem range_vanHamVec {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    Set.range (vanHamVec k) = admissibleVecSet k := by
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro y ⟨x, rfl⟩; exact vanHamVec_mem_admissibleVecSet k x
  · refine ⟨vanHamInv k hk (y ∘ vanHamIndexEquivFin k), ?_⟩
    have hmap := vanHamMap_vanHamInv k hk (y ∘ vanHamIndexEquivFin k) hy
    ext j; simpa [vanHamVec_apply] using congrFun hmap ((vanHamIndexEquivFin k).symm j)

/-- Canonical bijection between `((i : Fin n) → Fin (k i))` and `admissibleVecSet k`. -/
def vanHamVecEquiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    ((i : Fin n) → Fin (k i)) ≃ admissibleVecSet k where
  toFun x := ⟨vanHamVec k x, vanHamVec_mem_admissibleVecSet k x⟩
  invFun y := vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k)
  left_inv x := by simp [vanHamInv_vanHamMap]
  right_inv y := Subtype.ext <| by
    have hmap := vanHamMap_vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k) y.property
    ext j; simpa [vanHamVec_apply] using congrFun hmap ((vanHamIndexEquivFin k).symm j)

@[simp]
lemma vanHamVecEquiv_apply {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (x : (i : Fin n) → Fin (k i)) :
    (vanHamVecEquiv k hk x : Fin (vanHamLen k) → Bool) = vanHamVec k x := by
  rw [vanHamVecEquiv]
  rfl

@[simp]
lemma vanHamVecEquiv_symm_apply {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (y : admissibleVecSet k) :
    (vanHamVecEquiv k hk).symm y = vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k) := by
  rw [vanHamVecEquiv]
  rfl

/-- Booleanized threshold component `(f^β)_a : admissibleSet k → Bool` for `a : Fin (m - 1)`. -/
def booleanizeFun {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) (y : admissibleSet k) : Bool :=
  decide (a.val + 1 ≤ (f (vanHamInv k hk y.val)).val)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.booleanizeFun`. -/
lemma booleanizeFun_def {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) :
    booleanizeFun hk f a = fun y ↦ decide (a.val + 1 ≤ (f (vanHamInv k hk y.val)).val) := by
  funext y
  rw [booleanizeFun]

@[simp, grind =]
lemma booleanizeFun_apply {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) (y : admissibleSet k) :
    booleanizeFun hk f a y = decide (a.val + 1 ≤ (f (vanHamInv k hk y.val)).val) := by
  rw [booleanizeFun]

lemma booleanizeFun_eq_true_iff {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) (y : admissibleSet k) :
    booleanizeFun hk f a y = true ↔ a.val + 1 ≤ (f (vanHamInv k hk y.val)).val := by
  rw [booleanizeFun_apply, decide_eq_true_iff]

/-- Flattened Booleanized threshold component on `admissibleVecSet k`. -/
def booleanizeFunVec {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1))
    (y : admissibleVecSet k) : Bool :=
  decide (a.val + 1 ≤ (f (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))).val)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.booleanizeFunVec`. -/
lemma booleanizeFunVec_def {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) :
    booleanizeFunVec hk f a =
      fun y ↦
        decide (a.val + 1 ≤ (f (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))).val) := by
  funext y
  rw [booleanizeFunVec]

@[simp, grind =]
lemma booleanizeFunVec_apply {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) (y : admissibleVecSet k) :
    booleanizeFunVec hk f a y =
      decide (a.val + 1 ≤ (f (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))).val) := by
  rw [booleanizeFunVec]

lemma booleanizeFunVec_eq_true_iff {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) (y : admissibleVecSet k) :
    booleanizeFunVec hk f a y = true ↔
      a.val + 1 ≤ (f (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))).val := by
  rw [booleanizeFunVec_apply, decide_eq_true_iff]

lemma booleanizeFunVec_eq_booleanizeFun {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) (a : Fin (m - 1)) (y : admissibleVecSet k) :
    booleanizeFunVec hk f a y =
      booleanizeFun hk f a ⟨y.val ∘ vanHamIndexEquivFin k, y.property⟩ := by
  rw [booleanizeFunVec_apply, booleanizeFun_apply]

/-- Van Ham Booleanization `F^β : admissibleSet k → admissibleSet k` of a multivalued network. -/
def booleanizeNet {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (y : admissibleSet k) : admissibleSet k :=
  ⟨vanHamMap k (F (vanHamInv k hk y.val)), vanHamMap_mem_admissibleSet k _⟩

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.booleanizeNet`. -/
lemma booleanizeNet_def {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    booleanizeNet hk F =
      fun y ↦ ⟨vanHamMap k (F (vanHamInv k hk y.val)), vanHamMap_mem_admissibleSet k _⟩ := by
  funext y
  rw [booleanizeNet]

@[simp, grind =]
lemma booleanizeNet_apply {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) (y : admissibleSet k) :
    (booleanizeNet hk F y : VanHamIndex k → Bool) =
      vanHamMap k (F (vanHamInv k hk y.val)) := by
  rw [booleanizeNet]

lemma booleanizeNet_vanHamMap {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) (x : (i : Fin n) → Fin (k i)) :
    booleanizeNet hk F ⟨vanHamMap k x, vanHamMap_mem_admissibleSet k x⟩ =
      ⟨vanHamMap k (F x), vanHamMap_mem_admissibleSet k (F x)⟩ := by
  apply Subtype.ext; simp

lemma booleanizeNet_coord_eq_booleanizeFun {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (y : admissibleSet k) (ia : VanHamIndex k) :
    (booleanizeNet hk F y).val ia = booleanizeFun hk (fun x ↦ F x ia.1) ia.2 y := by
  rw [booleanizeNet_apply, vanHamMap_apply, vanHamBit_def, booleanizeFun_apply]

/-- Flattened Van Ham Booleanization `admissibleVecSet k → admissibleVecSet k`. -/
def booleanizeNetVec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (y : admissibleVecSet k) : admissibleVecSet k :=
  ⟨vanHamVec k (F (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))),
    vanHamVec_mem_admissibleVecSet k _⟩

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.booleanizeNetVec`. -/
lemma booleanizeNetVec_def {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    booleanizeNetVec hk F =
      fun y ↦ ⟨vanHamVec k (F (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))),
        vanHamVec_mem_admissibleVecSet k _⟩ := by
  funext y
  rw [booleanizeNetVec]

@[simp, grind =]
lemma booleanizeNetVec_apply {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) (y : admissibleVecSet k) :
    (booleanizeNetVec hk F y : Fin (vanHamLen k) → Bool) =
      vanHamVec k (F (vanHamInv k hk (y.val ∘ vanHamIndexEquivFin k))) := by
  rw [booleanizeNetVec]

lemma booleanizeNetVec_vanHamVec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) (x : (i : Fin n) → Fin (k i)) :
    booleanizeNetVec hk F ⟨vanHamVec k x, vanHamVec_mem_admissibleVecSet k x⟩ =
      ⟨vanHamVec k (F x), vanHamVec_mem_admissibleVecSet k (F x)⟩ := by
  apply Subtype.ext; simp

lemma booleanizeNetVec_coord_eq_booleanizeFunVec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (y : admissibleVecSet k) (j : Fin (vanHamLen k)) :
    (booleanizeNetVec hk F y).val j =
      booleanizeFunVec hk (fun x ↦ F x ((vanHamIndexEquivFin k).symm j).1)
        ((vanHamIndexEquivFin k).symm j).2 y := by
  rw [booleanizeNetVec_apply, vanHamVec_apply, vanHamBit_def, booleanizeFunVec_apply]

end VanHamDefs

/-! ### $\ell^1$-to-Hamming Isometry, Boolean Specialization, and Asynchronous Digraphs -/

section IsometryAndDigraph

/-- Discrete $\ell^1$ distance $\sum_{i=0}^{n-1} |x_i - x'_i|$ on `(i : Fin n) → Fin (k i)`. -/
def l1Dist {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) : ℕ :=
  ∑ i : Fin n, Int.natAbs ((x i : ℤ) - (x' i : ℤ))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.l1Dist`. -/
lemma l1Dist_def {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = ∑ i : Fin n, Int.natAbs ((x i : ℤ) - (x' i : ℤ)) := by
  rw [l1Dist]

@[simp]
theorem l1Dist_self {n : ℕ} {k : Fin n → ℕ} (x : (i : Fin n) → Fin (k i)) : l1Dist x x = 0 := by
  simp [l1Dist]

theorem l1Dist_comm {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = l1Dist x' x := by
  simp only [l1Dist]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Int.natAbs_neg, neg_sub]

@[simp]
theorem l1Dist_eq_zero {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = 0 ↔ x = x' := by
  simp only [l1Dist, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Int.natAbs_eq_zero,
    sub_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ Fin.ext (by have := h i; omega), fun h i ↦ by rw [h]⟩

lemma l1Dist_eq_one_iff {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = 1 ↔
      ∃ i : Fin n, (∀ j ≠ i, x j = x' j) ∧ Int.natAbs ((x i : ℤ) - (x' i : ℤ)) = 1 := by
  constructor
  · intro h
    rw [l1Dist] at h
    have hne : ∃ i : Fin n, Int.natAbs ((x i : ℤ) - (x' i : ℤ)) ≠ 0 := by
      by_contra hall; push Not at hall
      have hz : ∑ i : Fin n, Int.natAbs ((x i : ℤ) - (x' i : ℤ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨i, _⟩ := hne
    have hsplit : Int.natAbs ((x i : ℤ) - (x' i : ℤ)) +
        ∑ j ∈ Finset.univ.erase i, Int.natAbs ((x j : ℤ) - (x' j : ℤ)) = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ Int.natAbs ((x j : ℤ) - (x' j : ℤ)))
        (Finset.mem_univ i)]
      exact h
    have hi1 : Int.natAbs ((x i : ℤ) - (x' i : ℤ)) = 1 := by omega
    have hsum0 : ∑ j ∈ Finset.univ.erase i, Int.natAbs ((x j : ℤ) - (x' j : ℤ)) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hsum0
    refine ⟨i, fun j hj ↦ Fin.ext ?_, hi1⟩
    have hj0 := hsum0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    omega
  · rintro ⟨i, hrest, hi1⟩; rw [l1Dist, Finset.sum_eq_single i]
    · exact hi1
    · intro j _ hj; simp [hrest j hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma card_filter_vanHamBit_ne {n : ℕ} {k : Fin n → ℕ}
    (x x' : (i : Fin n) → Fin (k i)) (i : Fin n) :
    #{a : Fin (k i - 1) | vanHamBit k x ⟨i, a⟩ ≠ vanHamBit k x' ⟨i, a⟩} =
      Int.natAbs ((x i : ℤ) - (x' i : ℤ)) := by
  let u := (x i).val; let v := (x' i).val
  have hu_lt : u < k i := (x i).isLt; have hv_lt : v < k i := (x' i).isLt
  have hfilt : Finset.univ.filter (fun a : Fin (k i - 1) ↦
      vanHamBit k x ⟨i, a⟩ ≠ vanHamBit k x' ⟨i, a⟩) =
      Finset.univ.filter (fun a : Fin (k i - 1) ↦ min u v ≤ a.val ∧ a.val < max u v) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, vanHamBit, ne_eq,
      decide_eq_decide]
    change ¬ (a.val + 1 ≤ u ↔ a.val + 1 ≤ v) ↔ min u v ≤ a.val ∧ a.val < max u v; omega
  rw [hfilt, card_filter_fin_Ico (k i - 1) (min u v) (max u v) min_le_max (by omega)]
  omega

/-- Exact $\ell^1$-to-Hamming isometry for `vanHamMap`. -/
theorem hammingDist_vanHamMap {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    hammingDist (vanHamMap k x) (vanHamMap k x') = l1Dist x x' := by
  rw [hammingDist, l1Dist]
  have hbij : #{ia : VanHamIndex k | vanHamMap k x ia ≠ vanHamMap k x' ia} =
      ∑ i : Fin n, #{a : Fin (k i - 1) | vanHamBit k x ⟨i, a⟩ ≠ vanHamBit k x' ⟨i, a⟩} := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ia _ ↦ ⟨ia.1, ia.2⟩)
      (fun ia hia ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hia ⊢
        exact hia)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ h)
      (fun ⟨i, a⟩ ha ↦ ⟨⟨i, a⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha ⊢
        exact ha, rfl⟩)
  rw [hbij]; exact Finset.sum_congr rfl fun i _ ↦ card_filter_vanHamBit_ne x x' i

/-- Exact $\ell^1$-to-Hamming isometry for flattened vectors `vanHamVec`. -/
theorem hammingDist_vanHamVec {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    hammingDist (vanHamVec k x) (vanHamVec k x') = l1Dist x x' := by
  rw [← hammingDist_vanHamMap x x', hammingDist, hammingDist]
  refine Finset.card_bij (fun j _ ↦ (vanHamIndexEquivFin k).symm j)
    (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ (vanHamIndexEquivFin k).symm.injective h)
    (fun ia hia ↦ ⟨vanHamIndexEquivFin k ia, ?_, by simp⟩)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by simpa [vanHamVec_apply, vanHamMap_apply] using hj.2⟩
  · rw [Finset.mem_filter] at hia ⊢
    exact ⟨Finset.mem_univ _, by simpa [vanHamVec_apply, vanHamMap_apply] using hia.2⟩

/-- Preservation of unit-step neighbors for `vanHamMap`. -/
theorem l1Dist_eq_one_iff_hammingDist_vanHamMap_eq_one {n : ℕ} {k : Fin n → ℕ}
    (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = 1 ↔ hammingDist (vanHamMap k x) (vanHamMap k x') = 1 := by
  rw [hammingDist_vanHamMap]

/-- Preservation of unit-step neighbors for `vanHamVec`. -/
theorem l1Dist_eq_one_iff_hammingDist_vanHamVec_eq_one {n : ℕ} {k : Fin n → ℕ}
    (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = 1 ↔ hammingDist (vanHamVec k x) (vanHamVec k x') = 1 := by
  rw [hammingDist_vanHamVec]

/-- When all arities equal $2$, `vanHamLen (fun _ ↦ 2) = n`. -/
theorem vanHamLen_two (n : ℕ) : vanHamLen (fun _ : Fin n ↦ 2) = n := by simp [vanHamLen]

/-- When all arities equal $2$, `vanHamIndexEquivFin` maps `⟨i, a⟩` to index `i.val`. -/
theorem vanHamIndexEquivFin_two_val {n : ℕ} (i : Fin n) (a : Fin (2 - 1)) :
    (vanHamIndexEquivFin (fun _ : Fin n ↦ 2) ⟨i, a⟩ : ℕ) = i.val := by simp

/-- Boolean specialization: `admissibleSet (fun _ ↦ 2) = Set.univ`. -/
theorem admissibleSet_two_eq_univ (n : ℕ) : admissibleSet (fun _ : Fin n ↦ 2) = Set.univ := by
  ext y; simp only [mem_admissibleSet_iff, isAdmissible_iff, Set.mem_univ, iff_true]
  intro i a b _ hb; have hab : a = b := Fin.ext (by omega); rwa [hab]

/-- Boolean specialization for flattened vectors: `admissibleVecSet (fun _ ↦ 2) = Set.univ`. -/
theorem admissibleVecSet_two_eq_univ (n : ℕ) :
    admissibleVecSet (fun _ : Fin n ↦ 2) = Set.univ := by
  ext y; simp only [mem_admissibleVecSet_iff, isAdmissible_iff, Function.comp_apply, Set.mem_univ,
    iff_true]
  intro i a b _ hb; have hab : a = b := Fin.ext (by omega); rwa [hab]

/-- Boolean specialization: `booleanizeNet` at uniform arity $2$. -/
theorem booleanizeNet_two_eq {n : ℕ} (F : (Fin n → Fin 2) → (Fin n → Fin 2))
    (y : admissibleSet (fun _ : Fin n ↦ 2)) (ia : VanHamIndex (fun _ : Fin n ↦ 2)) :
    (booleanizeNet (fun _ ↦ Nat.zero_lt_two) F y).val ia =
      decide (F (fun j ↦ if y.val ⟨j, ⟨0, Nat.zero_lt_one⟩⟩ then 1 else 0) ia.1 = 1) := by
  have hinv : vanHamInv (fun _ : Fin n ↦ 2) (fun _ ↦ Nat.zero_lt_two) y.val =
      fun j ↦ if y.val ⟨j, ⟨0, Nat.zero_lt_one⟩⟩ then 1 else 0 := by
    ext j; rw [vanHamInv_val]; cases hyj : y.val ⟨j, ⟨0, Nat.zero_lt_one⟩⟩
    · have hz : #{a : Fin (2 - 1) | y.val ⟨j, a⟩ = true} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro a _
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := a.isLt; omega)
        rw [ha, hyj]; decide
      rw [hz]; simp
    · have ho : #{a : Fin (2 - 1) | y.val ⟨j, a⟩ = true} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨0, Nat.zero_lt_one⟩, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩,
            fun a _ ↦ Fin.ext (by have := a.isLt; omega)⟩⟩
      rw [ho]; simp
  rw [booleanizeNet_apply, hinv, vanHamMap_apply, vanHamBit_def]
  have ha0 : ia.2.val = 0 := by have hlt : ia.2.val < 1 := ia.2.isLt; omega
  have hF : (F (fun j ↦ if y.val ⟨j, ⟨0, Nat.zero_lt_one⟩⟩ then 1 else 0) ia.1).val < 2 :=
    (F _ ia.1).isLt
  simp only [ha0, zero_add, decide_eq_decide, Fin.ext_iff, Fin.val_one]; omega

/-- Asynchronous state-transition digraph $\Gamma_{\mathrm{async}}(F)$ (with self-loops at fixed
points) of a multivalued network `F`. -/
def asyncDigraphMV {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    Digraph ((i : Fin n) → Fin (k i)) where
  Adj x y := (y = x ∧ F x = x) ∨
    (l1Dist x y = 1 ∧ ∀ i : Fin n, x i ≠ y i →
      (y i : ℤ) = (x i : ℤ) + Int.sign ((F x i : ℤ) - (x i : ℤ)))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.asyncDigraphMV`. -/
lemma asyncDigraphMV_def {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    asyncDigraphMV F = ⟨fun x y ↦ (y = x ∧ F x = x) ∨
      (l1Dist x y = 1 ∧ ∀ i : Fin n, x i ≠ y i →
        (y i : ℤ) = (x i : ℤ) + Int.sign ((F x i : ℤ) - (x i : ℤ)))⟩ := by
  rw [asyncDigraphMV]

@[simp, grind =]
lemma asyncDigraphMV_adj {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (x y : (i : Fin n) → Fin (k i)) :
    (asyncDigraphMV F).Adj x y ↔ (y = x ∧ F x = x) ∨
      (l1Dist x y = 1 ∧ ∀ i : Fin n, x i ≠ y i →
        (y i : ℤ) = (x i : ℤ) + Int.sign ((F x i : ℤ) - (x i : ℤ))) := Iff.rfl

/-- Loopless asynchronous state-transition digraph of a multivalued network `F`. -/
def asyncDigraphMVLoopless {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    Digraph ((i : Fin n) → Fin (k i)) := (asyncDigraphMV F).loopless

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.asyncDigraphMVLoopless`. -/
lemma asyncDigraphMVLoopless_def {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    asyncDigraphMVLoopless F = (asyncDigraphMV F).loopless := by
  rw [asyncDigraphMVLoopless]

@[simp, grind =]
lemma asyncDigraphMVLoopless_adj {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (x y : (i : Fin n) → Fin (k i)) :
    (asyncDigraphMVLoopless F).Adj x y ↔
      l1Dist x y = 1 ∧ ∀ i : Fin n, x i ≠ y i →
        (y i : ℤ) = (x i : ℤ) + Int.sign ((F x i : ℤ) - (x i : ℤ)) := by
  rw [asyncDigraphMVLoopless_def, Digraph.loopless_adj, asyncDigraphMV_adj]
  constructor
  · rintro ⟨⟨rfl, _⟩ | h, hne⟩
    · exact False.elim (hne rfl)
    · exact h
  · intro h
    refine ⟨Or.inr h, fun hxy ↦ ?_⟩
    have hl1 := h.1; rw [hxy, l1Dist_self] at hl1; omega

theorem isLoopless_asyncDigraphMVLoopless {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMVLoopless F).IsLoopless := Digraph.isLoopless_loopless _

/-- Asynchronous state-transition digraph $\Gamma_{\mathrm{async}}(G)$ of a partial Boolean
network `G : X → X`. -/
def asyncDigraphBool {ι : Type*} [Fintype ι] {X : Set (ι → Bool)} (G : X → X) : Digraph X where
  Adj u v := (v = u ∧ G u = u) ∨
    (hammingDist u.val v.val = 1 ∧ ∀ j : ι, u.val j ≠ v.val j → v.val j = (G u).val j)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.asyncDigraphBool`. -/
lemma asyncDigraphBool_def {ι : Type*} [Fintype ι] {X : Set (ι → Bool)} (G : X → X) :
    asyncDigraphBool G = ⟨fun u v ↦ (v = u ∧ G u = u) ∨
      (hammingDist u.val v.val = 1 ∧
        ∀ j : ι, u.val j ≠ v.val j → v.val j = (G u).val j)⟩ := by
  rw [asyncDigraphBool]

@[simp, grind =]
lemma asyncDigraphBool_adj {ι : Type*} [Fintype ι] {X : Set (ι → Bool)} (G : X → X) (u v : X) :
    (asyncDigraphBool G).Adj u v ↔ (v = u ∧ G u = u) ∨
      (hammingDist u.val v.val = 1 ∧
        ∀ j : ι, u.val j ≠ v.val j → v.val j = (G u).val j) := Iff.rfl

/-- Loopless asynchronous state-transition digraph of a partial Boolean network `G : X → X`. -/
def asyncDigraphBoolLoopless {ι : Type*} [Fintype ι] {X : Set (ι → Bool)} (G : X → X) :
    Digraph X := (asyncDigraphBool G).loopless

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.asyncDigraphBoolLoopless`. -/
lemma asyncDigraphBoolLoopless_def {ι : Type*} [Fintype ι] {X : Set (ι → Bool)} (G : X → X) :
    asyncDigraphBoolLoopless G = (asyncDigraphBool G).loopless := by
  rw [asyncDigraphBoolLoopless]

@[simp, grind =]
lemma asyncDigraphBoolLoopless_adj {ι : Type*} [Fintype ι] {X : Set (ι → Bool)} (G : X → X)
    (u v : X) :
    (asyncDigraphBoolLoopless G).Adj u v ↔
      hammingDist u.val v.val = 1 ∧ ∀ j : ι, u.val j ≠ v.val j → v.val j = (G u).val j := by
  rw [asyncDigraphBoolLoopless_def, Digraph.loopless_adj, asyncDigraphBool_adj]
  constructor
  · rintro ⟨⟨rfl, _⟩ | h, hne⟩
    · exact False.elim (hne rfl)
    · exact h
  · intro h
    refine ⟨Or.inr h, fun huv ↦ ?_⟩
    have hhd := h.1; rw [huv, hammingDist_self] at hhd; omega

theorem isLoopless_asyncDigraphBoolLoopless {ι : Type*} [Fintype ι] {X : Set (ι → Bool)}
    (G : X → X) : (asyncDigraphBoolLoopless G).IsLoopless := Digraph.isLoopless_loopless _

private lemma unique_diff_vanHamMap {n : ℕ} {k : Fin n → ℕ} {x y : (i : Fin n) → Fin (k i)}
    {i : Fin n} (hrest : ∀ j ≠ i, x j = y j) {m : ℕ} (hm : m < k i - 1)
    (hstep : ∀ a : Fin (k i - 1), vanHamMap k x ⟨i, a⟩ ≠ vanHamMap k y ⟨i, a⟩ ↔ a.val = m) :
    ∀ ia : VanHamIndex k, vanHamMap k x ia ≠ vanHamMap k y ia ↔ ia = ⟨i, ⟨m, hm⟩⟩ := by
  rintro ⟨j, a⟩; by_cases hji : j = i
  · subst hji; simpa [Fin.ext_iff] using hstep a
  · exact iff_of_false (fun h ↦ h (by simp [vanHamMap_apply, vanHamBit_def, hrest j hji]))
      (fun h ↦ hji (congrArg Sigma.fst h))

private lemma async_nonloop_iff_vanHamMap {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (x y : (i : Fin n) → Fin (k i)) :
    (l1Dist x y = 1 ∧ ∀ i : Fin n, x i ≠ y i →
      (y i : ℤ) = (x i : ℤ) + Int.sign ((F x i : ℤ) - (x i : ℤ))) ↔
      (hammingDist (vanHamMap k x) (vanHamMap k y) = 1 ∧
        ∀ ia : VanHamIndex k, vanHamMap k x ia ≠ vanHamMap k y ia →
          vanHamMap k y ia = (booleanizeNet hk F (vanHamEquiv k hk x)).val ia) := by
  rw [← l1Dist_eq_one_iff_hammingDist_vanHamMap_eq_one x y]
  refine and_congr_right fun hl1 ↦ ?_
  obtain ⟨i, hrest, hi1⟩ := (l1Dist_eq_one_iff x y).mp hl1
  have hFx : (booleanizeNet hk F (vanHamEquiv k hk x)).val = vanHamMap k (F x) := by
    simp [booleanizeNet_apply, vanHamEquiv_apply]
  rw [hFx]
  have hdiff : ((y i : ℕ) = (x i : ℕ) + 1) ∨ ((x i : ℕ) = (y i : ℕ) + 1) := by omega
  rcases hdiff with hinc | hdec
  · have hm : (x i).val < k i - 1 := by have := (y i).isLt; omega
    let a₀ : Fin (k i - 1) := ⟨(x i).val, hm⟩
    have huniq := unique_diff_vanHamMap hrest hm fun a ↦ by
      simp only [vanHamMap_apply, ne_eq, decide_eq_decide, vanHamBit_def]
      constructor <;> intro h <;> omega
    have hy_true : vanHamMap k y ⟨i, a₀⟩ = true := by
      simp [vanHamMap_apply, vanHamBit_eq_true_iff, a₀, hinc]
    refine ⟨fun hmv ia hne ↦ ?_, fun hbool j hj ↦ ?_⟩
    · obtain rfl := (huniq ia).mp hne
      have hy_eq := hmv i (fun h ↦ by have := congrArg Fin.val h; omega)
      have _hsign : Int.sign ((F x i : ℤ) - (x i : ℤ)) = 1 := by omega
      have hlt : (x i).val < (F x i).val := by
        by_contra hle
        have hs0 : Int.sign ((F x i : ℤ) - (x i : ℤ)) ≤ 0 := Int.sign_nonpos_iff.mpr (by omega)
        omega
      have hFx_true : vanHamMap k (F x) ⟨i, a₀⟩ = true := by
        simp [vanHamMap_apply, vanHamBit_eq_true_iff, a₀, hlt]
      exact hy_true.trans hFx_true.symm
    · have hj_eq : j = i := by by_contra hne; exact hj (hrest j hne)
      subst hj_eq
      have hFx_true : vanHamMap k (F x) ⟨j, a₀⟩ = true :=
        (hbool ⟨j, a₀⟩ ((huniq ⟨j, a₀⟩).mpr rfl)).symm.trans hy_true
      rw [vanHamMap_apply, vanHamBit_eq_true_iff] at hFx_true
      have hpos : (0 : ℤ) < (F x j : ℤ) - (x j : ℤ) := by
        change (x j).val + 1 ≤ (F x j).val at hFx_true; omega
      rw [Int.sign_eq_one_iff_pos.mpr hpos]; omega
  · have hm : (y i).val < k i - 1 := by have := (x i).isLt; omega
    let a₀ : Fin (k i - 1) := ⟨(y i).val, hm⟩
    have huniq := unique_diff_vanHamMap hrest hm fun a ↦ by
      simp only [vanHamMap_apply, ne_eq, decide_eq_decide, vanHamBit_def]
      constructor <;> intro h <;> omega
    have hy_false : vanHamMap k y ⟨i, a₀⟩ = false := by
      simp [vanHamMap_apply, vanHamBit_eq_false_iff, a₀]
    refine ⟨fun hmv ia hne ↦ ?_, fun hbool j hj ↦ ?_⟩
    · obtain rfl := (huniq ia).mp hne
      have hy_eq := hmv i (fun h ↦ by have := congrArg Fin.val h; omega)
      have _hsign : Int.sign ((F x i : ℤ) - (x i : ℤ)) = -1 := by omega
      have hle : (F x i).val ≤ (y i).val := by
        by_contra hgt
        have hs0 : 0 ≤ Int.sign ((F x i : ℤ) - (x i : ℤ)) := Int.sign_nonneg_iff.mpr (by omega)
        omega
      have hFx_false : vanHamMap k (F x) ⟨i, a₀⟩ = false := by
        simp [vanHamMap_apply, vanHamBit_eq_false_iff, a₀, hle]
      exact hy_false.trans hFx_false.symm
    · have hj_eq : j = i := by by_contra hne; exact hj (hrest j hne)
      subst hj_eq
      have hFx_false : vanHamMap k (F x) ⟨j, a₀⟩ = false :=
        (hbool ⟨j, a₀⟩ ((huniq ⟨j, a₀⟩).mpr rfl)).symm.trans hy_false
      rw [vanHamMap_apply, vanHamBit_eq_false_iff] at hFx_false
      have hneg : (F x j : ℤ) - (x j : ℤ) < 0 := by
        change (F x j).val ≤ (y j).val at hFx_false; omega
      rw [Int.sign_eq_neg_one_iff_neg.mpr hneg]; omega

private lemma async_nonloop_iff_vanHamVec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (x y : (i : Fin n) → Fin (k i)) :
    (l1Dist x y = 1 ∧ ∀ i : Fin n, x i ≠ y i →
      (y i : ℤ) = (x i : ℤ) + Int.sign ((F x i : ℤ) - (x i : ℤ))) ↔
      (hammingDist (vanHamVec k x) (vanHamVec k y) = 1 ∧
        ∀ j : Fin (vanHamLen k), vanHamVec k x j ≠ vanHamVec k y j →
          vanHamVec k y j = (booleanizeNetVec hk F (vanHamVecEquiv k hk x)).val j) := by
  rw [async_nonloop_iff_vanHamMap hk F x y, ← l1Dist_eq_one_iff_hammingDist_vanHamMap_eq_one,
    l1Dist_eq_one_iff_hammingDist_vanHamVec_eq_one]
  refine and_congr_right fun _ ↦ ?_
  have hnet_v : (booleanizeNetVec hk F (vanHamVecEquiv k hk x)).val = vanHamVec k (F x) := by
    ext j; simp [booleanizeNetVec_apply, vanHamVecEquiv_apply, vanHamVec_apply]
  have hnet_m : (booleanizeNet hk F (vanHamEquiv k hk x)).val = vanHamMap k (F x) := by
    simp [booleanizeNet_apply, vanHamEquiv_apply]
  rw [hnet_v, hnet_m]
  refine ⟨fun h j hj ↦ ?_, fun h ia hia ↦ ?_⟩
  · simpa [vanHamVec_apply, vanHamMap_apply] using
      h ((vanHamIndexEquivFin k).symm j) (by simpa [vanHamVec_apply, vanHamMap_apply] using hj)
  · simpa [vanHamVec_apply, vanHamMap_apply] using
      h (vanHamIndexEquivFin k ia) (by simpa [vanHamVec_apply, vanHamMap_apply] using hia)

/-- Asynchronous state-transition digraph isomorphism via `vanHamEquiv`. -/
def asyncDigraphIso {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMV F).Iso (asyncDigraphBool (booleanizeNet hk F)) where
  toEquiv := vanHamEquiv k hk
  map_rel_iff' := by
    intro x y; simp only [asyncDigraphMV_adj, asyncDigraphBool_adj, vanHamEquiv_apply]
    refine or_congr ?_ (async_nonloop_iff_vanHamMap hk F x y).symm
    have hnet : booleanizeNet hk F (vanHamEquiv k hk x) = vanHamEquiv k hk (F x) :=
      Subtype.ext (by simp [booleanizeNet_apply])
    rw [hnet]
    exact and_congr (vanHamEquiv k hk).injective.eq_iff (vanHamEquiv k hk).injective.eq_iff

/-- Loopless asynchronous state-transition digraph isomorphism via `vanHamEquiv`. -/
def asyncDigraphLooplessIso {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMVLoopless F).Iso (asyncDigraphBoolLoopless (booleanizeNet hk F)) where
  toEquiv := vanHamEquiv k hk
  map_rel_iff' := by
    intro x y; rw [asyncDigraphMVLoopless_adj, asyncDigraphBoolLoopless_adj]
    exact (async_nonloop_iff_vanHamMap hk F x y).symm

/-- Flattened asynchronous state-transition digraph isomorphism on `admissibleVecSet k`. -/
def asyncDigraphVecIso {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMV F).Iso (asyncDigraphBool (booleanizeNetVec hk F)) where
  toEquiv := vanHamVecEquiv k hk
  map_rel_iff' := by
    intro x y; simp only [asyncDigraphMV_adj, asyncDigraphBool_adj, vanHamVecEquiv_apply]
    refine or_congr ?_ (async_nonloop_iff_vanHamVec hk F x y).symm
    have hnet : booleanizeNetVec hk F (vanHamVecEquiv k hk x) = vanHamVecEquiv k hk (F x) :=
      Subtype.ext (by ext j; simp [booleanizeNetVec_apply, vanHamVec_apply])
    rw [hnet]
    exact and_congr (vanHamVecEquiv k hk).injective.eq_iff (vanHamVecEquiv k hk).injective.eq_iff

/-- Flattened loopless asynchronous digraph isomorphism on `admissibleVecSet k`. -/
def asyncDigraphVecLooplessIso {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMVLoopless F).Iso (asyncDigraphBoolLoopless (booleanizeNetVec hk F)) where
  toEquiv := vanHamVecEquiv k hk
  map_rel_iff' := by
    intro x y; rw [asyncDigraphMVLoopless_adj, asyncDigraphBoolLoopless_adj]
    exact (async_nonloop_iff_vanHamVec hk F x y).symm

end IsometryAndDigraph

end PaperLib.MultivaluedFunction
