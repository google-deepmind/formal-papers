module

public import PaperLib.MeasureTheory.SetAlgebra.Charges
public import PaperLib.MeasureTheory.SetAlgebra.Isomorphism

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

/-!
# Alternating Set Functions and Choquet's Finite Representation Theorem

This module develops Choquet's hierarchy of $k$-alternating, $\infty$-alternating, weakly
$k$-alternating, and weakly $\infty$-alternating set functions on set algebras `(α, ℬ)`, principal
hit indicators, and Choquet's finite-domain representation and extreme-ray theorems:

- **Alternating sums**: `MeasureTheory.alternatingSum`, small-$k$ formulas, `Fin.last` recurrence
  (`alternatingSum_succ`), linearity, constant invariance, permutation symmetry, base
  disjointification, redundant/empty increment vanishing, union splitting
  (`alternatingSum_snoc_union`, `alternatingSum_update_union`), and `partitionQuotient`
  compatibility.
- **Strong and weak alternating hierarchies**: `IsKAlternatingOn`, `IsInfAlternatingOn`,
  `IsWeaklyKAlternatingOn`, `IsWeaklyInfAlternatingOn`, $k = 1, 2$ characterizations, downward
  monotonicity, finite measurable partition generation (`exists_isAlgebraPartition_fin`),
  finitariness, `AreSetFnIso` invariance, **equivalence of strong and weak alternating on arbitrary
  set algebras** (`isKAlternatingOn_iff_forall_isWeaklyKAlternatingOn`), and charge properties.
- **Hit indicators and Choquet's theorem**: `MeasureTheory.hitIndicator`, exact `alternatingSum`
  evaluation, `MeasureTheory.choquetCoeff`, hit-indicator basis expansion and uniqueness, Choquet's
  finite representation (`isInfAlternatingOn_univ_iff_existsUnique_hitIndicator`), extreme rays
  (`isExtreme_isInfAlternatingOn_univ_iff`), and hierarchy separation witnesses.

## Main declarations

- `MeasureTheory.alternatingSum`, `MeasureTheory.alternatingSum_succ`,
  `MeasureTheory.alternatingSum_snoc_union`, `MeasureTheory.alternatingSum_partitionQuotient`.
- `MeasureTheory.IsKAlternatingOn`, `MeasureTheory.IsInfAlternatingOn`,
  `MeasureTheory.IsWeaklyKAlternatingOn`, `MeasureTheory.IsWeaklyInfAlternatingOn`,
  `MeasureTheory.exists_isAlgebraPartition_fin`,
  `MeasureTheory.isKAlternatingOn_iff_forall_isWeaklyKAlternatingOn`,
  `MeasureTheory.isInfAlternatingOn_iff_forall_isWeaklyKAlternatingOn`,
  `MeasureTheory.isInfAlternatingOn_iff_monotoneOn_and_isWeaklyInfAlternatingOn`.
- `MeasureTheory.hitIndicator`, `MeasureTheory.alternatingSum_hitIndicator`,
  `MeasureTheory.choquetCoeff`, `MeasureTheory.sum_choquetCoeff_hitIndicator`,
  `MeasureTheory.isInfAlternatingOn_univ_iff_existsUnique_hitIndicator`,
  `MeasureTheory.isExtreme_isInfAlternatingOn_univ_iff`,
  `MeasureTheory.alternating_hierarchy_separation_witness`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Set Finset
open scoped Function

namespace MeasureTheory

/-! ### 1. Alternating Sums of Set Functions -/

section AlternatingSum
variable {α : Type*}

/-- Choquet's $k$-th alternating sum $\Delta_k \varphi(A_0; A_1, \dots, A_k)$ of `φ` at `A₀`. -/
noncomputable def alternatingSum {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) : ℝ :=
  ∑ K : Finset (Fin k), (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i)
/-- Definitional unfolding of `MeasureTheory.alternatingSum`. -/
theorem alternatingSum_def {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum φ A₀ A = ∑ K : Finset (Fin k), (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i) := by
  rfl
/-- At `k = 0`, `alternatingSum φ A₀ A` evaluates to `φ A₀`. -/
@[simp] theorem alternatingSum_zero (φ : Set α → ℝ) (A₀ : Set α) (A : Fin 0 → Set α) :
    alternatingSum φ A₀ A = φ A₀ := by
  rw [alternatingSum_def, Finset.univ_unique]
  simp [Subsingleton.elim (default : Finset (Fin 0)) ∅]
/-- Congruence of `MeasureTheory.alternatingSum` on unions `A₀ ∪ ⋃ i ∈ K, A i`. -/
theorem alternatingSum_congr {k : ℕ} {φ₁ φ₂ : Set α → ℝ} {A₀ : Set α} {A : Fin k → Set α}
    (h : ∀ K : Finset (Fin k), φ₁ (A₀ ∪ ⋃ i ∈ K, A i) = φ₂ (A₀ ∪ ⋃ i ∈ K, A i)) :
    alternatingSum φ₁ A₀ A = alternatingSum φ₂ A₀ A := Finset.sum_congr rfl fun K _ ↦ by rw [h K]
/-- Agreement of `φ₁` and `φ₂` on a set algebra `ℬ` preserves `alternatingSum` on `ℬ`. -/
theorem alternatingSum_congr_mem {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {k : ℕ}
    {φ₁ φ₂ : Set α → ℝ} (heq : ∀ X ∈ ℬ, φ₁ X = φ₂ X) {A₀ : Set α} (hA₀ : A₀ ∈ ℬ)
    {A : Fin k → Set α} (hA : ∀ i, A i ∈ ℬ) :
    alternatingSum φ₁ A₀ A = alternatingSum φ₂ A₀ A :=
  alternatingSum_congr fun K ↦ heq _ (hℬ.union_mem hA₀ (hℬ.biUnion_mem K fun i _ ↦ hA i))

/-- Recurrence splitting off the last increment `Fin.last k` in `MeasureTheory.alternatingSum`. -/
theorem alternatingSum_succ {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α) (A : Fin (k + 1) → Set α) :
    alternatingSum φ A₀ A = alternatingSum φ A₀ (A ∘ Fin.castSucc) -
      alternatingSum φ (A₀ ∪ A (Fin.last k)) (A ∘ Fin.castSucc) := by
  classical
  rw [alternatingSum_def, alternatingSum_def, alternatingSum_def, sub_eq_add_neg,
    ← Finset.sum_neg_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun K : Finset (Fin (k + 1)) ↦ Fin.last k ∉ K)]
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  congr 1
  · symm
    refine Finset.sum_bij (fun L _ ↦ L.map emb) (fun _ _ ↦ by simp [emb, Fin.castSucc_ne_last])
      (fun _ _ _ _ heq ↦ Finset.map_injective emb heq) (fun K hK ↦ ?_) fun L _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      refine ⟨Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ K, Finset.mem_univ _, ?_⟩
      ext j; exact Fin.lastCases (by simp [hK, emb, Fin.castSucc_ne_last]) (fun i ↦ by simp [emb]) j
    · have hunion : (⋃ i ∈ L.map emb, A i) = ⋃ i ∈ L, A (Fin.castSucc i) := by ext x; simp [emb]
      rw [Finset.card_map, hunion]; rfl
  · symm
    refine Finset.sum_bij (fun L _ ↦ insert (Fin.last k) (L.map emb)) (fun _ _ ↦ by simp)
      (fun L₁ _ L₂ _ heq ↦ ?_) (fun K hK ↦ ?_) fun L _ ↦ ?_
    · ext i
      have hmem : Fin.castSucc i ∈ insert (Fin.last k) (L₁.map emb) ↔
          Fin.castSucc i ∈ insert (Fin.last k) (L₂.map emb) := by rw [heq]
      simpa [emb, Fin.castSucc_ne_last i] using hmem
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hK
      refine ⟨Finset.univ.filter fun i : Fin k ↦ Fin.castSucc i ∈ K, Finset.mem_univ _, ?_⟩
      ext j; exact Fin.lastCases (by simp [hK]) (fun i ↦ by simp [emb, Fin.castSucc_ne_last i]) j
    · have hnot : Fin.last k ∉ L.map emb := by simp [emb, Fin.castSucc_ne_last]
      have hunion : A₀ ∪ (⋃ i ∈ insert (Fin.last k) (L.map emb), A i) =
          (A₀ ∪ A (Fin.last k)) ∪ ⋃ i ∈ L, A (Fin.castSucc i) := by
        ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk]
        exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨j, hj, hxj⟩ ↦
            hj.elim (fun hjl ↦ Or.inl (Or.inr (hjl ▸ hxj)))
              fun ⟨i, hi, hij⟩ ↦ Or.inr ⟨i, hi, hij ▸ hxj⟩,
          fun h ↦ h.elim (fun h0 ↦ h0.elim Or.inl fun hxl ↦ Or.inr ⟨Fin.last k, Or.inl rfl, hxl⟩)
            fun ⟨i, hi, hxi⟩ ↦ Or.inr ⟨Fin.castSucc i, Or.inr ⟨i, hi, rfl⟩, hxi⟩⟩
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hunion, pow_succ]
      dsimp [Function.comp]; ring

/-- At `k = 1`, `alternatingSum φ A₀ A = φ A₀ - φ (A₀ ∪ A 0)`. -/
theorem alternatingSum_one (φ : Set α → ℝ) (A₀ : Set α) (A : Fin 1 → Set α) :
    alternatingSum φ A₀ A = φ A₀ - φ (A₀ ∪ A 0) := by
  rw [alternatingSum_succ, alternatingSum_zero, alternatingSum_zero, Fin.last_zero]
/-- At `k = 2`, `alternatingSum φ A₀ A` expands to the second-order inclusion–exclusion sum. -/
theorem alternatingSum_two (φ : Set α → ℝ) (A₀ : Set α) (A : Fin 2 → Set α) :
    alternatingSum φ A₀ A = φ A₀ - φ (A₀ ∪ A 0) - φ (A₀ ∪ A 1) + φ (A₀ ∪ A 0 ∪ A 1) := by
  rw [alternatingSum_succ, alternatingSum_one, alternatingSum_one]
  have hu : A₀ ∪ A (Fin.last 1) ∪ (A ∘ Fin.castSucc) 0 = A₀ ∪ A 0 ∪ A 1 := by
    change A₀ ∪ A 1 ∪ A 0 = A₀ ∪ A 0 ∪ A 1; ext x; simp; tauto
  rw [hu]; change φ A₀ - φ (A₀ ∪ A 0) - (φ (A₀ ∪ A 1) - φ (A₀ ∪ A 0 ∪ A 1)) = _; ring
/-- `alternatingSum` of the zero set function is `0`. -/
@[simp] theorem alternatingSum_zero_fn {k : ℕ} (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (0 : Set α → ℝ) A₀ A = 0 := by simp [alternatingSum_def]
/-- Linearity of `MeasureTheory.alternatingSum` in `φ` under addition. -/
theorem alternatingSum_add {k : ℕ} (φ ψ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (φ + ψ) A₀ A = alternatingSum φ A₀ A + alternatingSum ψ A₀ A := by
  simp only [alternatingSum_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Linearity of `MeasureTheory.alternatingSum` in `φ` under negation. -/
theorem alternatingSum_neg {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (-φ) A₀ A = -alternatingSum φ A₀ A := by
  simp only [alternatingSum_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
/-- Linearity of `MeasureTheory.alternatingSum` in `φ` under subtraction. -/
theorem alternatingSum_sub {k : ℕ} (φ ψ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (φ - ψ) A₀ A = alternatingSum φ A₀ A - alternatingSum ψ A₀ A := by
  rw [sub_eq_add_neg, alternatingSum_add, alternatingSum_neg, sub_eq_add_neg]
/-- Linearity of `MeasureTheory.alternatingSum` in `φ` under scalar multiplication. -/
theorem alternatingSum_smul {k : ℕ} (c : ℝ) (φ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (c • φ) A₀ A = c * alternatingSum φ A₀ A := by
  rw [alternatingSum_def, alternatingSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Linearity of `MeasureTheory.alternatingSum` over finite sums of set functions. -/
theorem alternatingSum_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Set α → ℝ)
    (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (fun X ↦ ∑ b ∈ s, f b X) A₀ A = ∑ b ∈ s, alternatingSum (f b) A₀ A := by
  classical
  induction s using Finset.induction with
  | empty => simp [alternatingSum_def]
  | insert a s has ih =>
    have hfun : (fun X ↦ ∑ b ∈ insert a s, f b X) = f a + fun X ↦ ∑ b ∈ s, f b X := by
      ext X; simp [Finset.sum_insert has]
    rw [hfun, alternatingSum_add, ih, Finset.sum_insert has]
/-- For `k ≥ 1`, `alternatingSum` of any constant set function vanishes. -/
theorem alternatingSum_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (fun _ ↦ c) A₀ A = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [alternatingSum_succ, alternatingSum_def, alternatingSum_def]; exact sub_self _
/-- For `k ≥ 1`, adding a constant to `φ` leaves `alternatingSum` unchanged. -/
theorem alternatingSum_add_const {k : ℕ} (hk : 1 ≤ k) (φ : Set α → ℝ) (c : ℝ)
    (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum (fun X ↦ φ X + c) A₀ A = alternatingSum φ A₀ A := by
  change alternatingSum (φ + fun _ ↦ c) A₀ A = alternatingSum φ A₀ A
  rw [alternatingSum_add, alternatingSum_const hk, add_zero]

/-- Symmetry of `MeasureTheory.alternatingSum` under permutations of `Fin k`. -/
theorem alternatingSum_perm {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α)
    (e : Equiv.Perm (Fin k)) : alternatingSum φ A₀ (A ∘ e) = alternatingSum φ A₀ A := by
  rw [alternatingSum_def, alternatingSum_def]
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun K ↦ ?_
  have hcard : (Equiv.finsetCongr e K).card = K.card := by simp [Equiv.finsetCongr]
  have hunion : (⋃ i ∈ K, A (e i)) = ⋃ j ∈ Equiv.finsetCongr e K, A j := by
    ext x; simp only [Set.mem_iUnion, Equiv.finsetCongr_apply, Finset.mem_map_equiv]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨e i, by simpa using hi, hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨e.symm j, hj, by simpa using hx⟩⟩
  dsimp only [Function.comp_apply]; rw [hcard, hunion]
/-- Disjointifying the increments `A i` against the base set `A₀` preserves `alternatingSum`. -/
theorem alternatingSum_sdiff_base {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α) (A : Fin k → Set α) :
    alternatingSum φ A₀ (fun i ↦ A i \ A₀) = alternatingSum φ A₀ A := by
  classical
  rw [alternatingSum_def, alternatingSum_def]
  refine Finset.sum_congr rfl fun K _ ↦ congrArg ((-1 : ℝ) ^ K.card * φ ·) ?_
  ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨i, hi, hxi, _⟩ ↦ Or.inr ⟨i, hi, hxi⟩,
    fun h ↦ h.elim Or.inl fun ⟨i, hi, hxi⟩ ↦
      if hx₀ : x ∈ A₀ then Or.inl hx₀ else Or.inr ⟨i, hi, hxi, hx₀⟩⟩
/-- If some increment `A i` is already contained in `A₀`, then `alternatingSum φ A₀ A = 0`. -/
theorem alternatingSum_eq_zero_of_subset {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α)
    {A : Fin k → Set α} {i₀ : Fin k} (hsub : A i₀ ⊆ A₀) : alternatingSum φ A₀ A = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := i₀.isLt; omega⟩
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
  rw [← alternatingSum_perm φ A₀ A e, alternatingSum_succ]
  have hlast : (A ∘ e) (Fin.last m) = A i₀ := by simp [e]
  rw [hlast, Set.union_eq_self_of_subset_right hsub, sub_self]
/-- If some increment `A i` is empty, then `alternatingSum φ A₀ A = 0`. -/
theorem alternatingSum_eq_zero_of_eq_empty {k : ℕ} (φ : Set α → ℝ) (A₀ : Set α)
    {A : Fin k → Set α} {i₀ : Fin k} (hempty : A i₀ = ∅) : alternatingSum φ A₀ A = 0 :=
  alternatingSum_eq_zero_of_subset φ A₀ (hempty.symm ▸ Set.empty_subset A₀)
/-- Union-splitting identity for the last increment of `MeasureTheory.alternatingSum`. -/
theorem alternatingSum_snoc_union {m : ℕ} (φ : Set α → ℝ) (A₀ B C : Set α) (D : Fin m → Set α) :
    alternatingSum φ A₀ (Fin.snoc D (B ∪ C)) =
      alternatingSum φ A₀ (Fin.snoc D B) + alternatingSum φ (A₀ ∪ B) (Fin.snoc D C) := by
  rw [alternatingSum_succ, alternatingSum_succ, alternatingSum_succ]
  have hcast : ∀ X : Set α, Fin.snoc D X ∘ Fin.castSucc = D := fun X ↦ by
    ext i; simp [@Fin.snoc_castSucc m (fun _ ↦ Set α)]
  simp only [hcast, Fin.snoc_last, Set.union_assoc]; ring
/-- Union-splitting identity at an arbitrary coordinate `i : Fin k` of `alternatingSum`. -/
theorem alternatingSum_update_union {k : ℕ} [DecidableEq (Fin k)] (φ : Set α → ℝ)
    (A₀ B C : Set α) (A : Fin k → Set α) (i : Fin k) :
    alternatingSum φ A₀ (Function.update A i (B ∪ C)) =
      alternatingSum φ A₀ (Function.update A i B) +
        alternatingSum φ (A₀ ∪ B) (Function.update A i C) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := i.isLt; omega⟩
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
  let D : Fin m → Set α := fun j ↦ A (e (Fin.castSucc j))
  have hsnoc : ∀ X : Set α, Function.update A i X ∘ e = Fin.snoc D X := fun X ↦ by
    ext j; refine Fin.lastCases (by simp [e]) (fun r ↦ ?_) j
    have hne : e (Fin.castSucc r) ≠ i := fun h ↦
      Fin.castSucc_ne_last r (((Equiv.eq_symm_apply e).mpr h).trans (by simp [e]))
    simp [D, Function.update_of_ne hne, @Fin.snoc_castSucc m (fun _ ↦ Set α)]
  rw [← alternatingSum_perm φ A₀ (Function.update A i (B ∪ C)) e,
    ← alternatingSum_perm φ A₀ (Function.update A i B) e,
    ← alternatingSum_perm φ (A₀ ∪ B) (Function.update A i C) e,
    hsnoc (B ∪ C), hsnoc B, hsnoc C]
  exact alternatingSum_snoc_union φ A₀ B C D

private theorem alternatingSum_snoc_repeat {m : ℕ} (φ : Set α → ℝ) (A₀ : Set α)
    (D : Fin m → Set α) (i₀ : Fin m) :
    alternatingSum φ A₀ (Fin.snoc D (D i₀)) = alternatingSum φ A₀ D := by
  have hcast : Fin.snoc D (D i₀) ∘ Fin.castSucc = D := by
    ext j; simp [@Fin.snoc_castSucc m (fun _ ↦ Set α)]
  rw [alternatingSum_succ, hcast, Fin.snoc_last,
    alternatingSum_eq_zero_of_subset φ (A₀ ∪ D i₀) (i₀ := i₀) Set.subset_union_right, sub_zero]
/-- `partitionLift` commutes with finite indexed unions. -/
theorem partitionLift_biUnion_finset {S : Set α} (P : Finpartition S) {ι : Type*}
    (K : Finset ι) (A : ι → Set P.parts) :
    partitionLift P (⋃ i ∈ K, A i) = ⋃ i ∈ K, partitionLift P (A i) := by
  ext x; simp only [partitionLift_def, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨p, ⟨i, hi, hp⟩, hxp⟩ ↦ ⟨i, hi, p, hp, hxp⟩,
    fun ⟨i, hi, p, hp, hxp⟩ ↦ ⟨p, ⟨i, hi, hp⟩, hxp⟩⟩
/-- Compatibility of `MeasureTheory.alternatingSum` with `MeasureTheory.partitionQuotient`. -/
theorem alternatingSum_partitionQuotient {S : Set α} (P : Finpartition S) (φ : Set α → ℝ)
    {k : ℕ} (A₀ : Set P.parts) (A : Fin k → Set P.parts) :
    alternatingSum (partitionQuotient P φ) A₀ A =
      alternatingSum φ (partitionLift P A₀) (fun i ↦ partitionLift P (A i)) :=
  Finset.sum_congr rfl fun _ _ ↦ by
    simp only [partitionQuotient_apply, partitionLift_union, partitionLift_biUnion_finset]

end AlternatingSum

/-! ### 2. Strong and Weak Alternating Hierarchies -/

section Hierarchy
variable {α : Type*}

/-- `φ` is *$k$-alternating on `ℬ`* if `φ ∅ = 0` and $k$-th alternating sums on `ℬ` are `≤ 0`. -/
def IsKAlternatingOn (ℬ : Set (Set α)) (k : ℕ) (φ : Set α → ℝ) : Prop :=
  φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α, (∀ i, A i ∈ ℬ) → alternatingSum φ A₀ A ≤ 0
/-- Definitional unfolding of `MeasureTheory.IsKAlternatingOn`. -/
theorem isKAlternatingOn_def (ℬ : Set (Set α)) (k : ℕ) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ k φ = (φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α,
      (∀ i, A i ∈ ℬ) → alternatingSum φ A₀ A ≤ 0) := by rfl
/-- Logical characterization of `MeasureTheory.IsKAlternatingOn`. -/
@[simp, grind =] theorem isKAlternatingOn_iff (ℬ : Set (Set α)) (k : ℕ) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ k φ ↔ φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α,
      (∀ i, A i ∈ ℬ) → alternatingSum φ A₀ A ≤ 0 := by rw [isKAlternatingOn_def]
/-- A $k$-alternating set function vanishes at `∅`. -/
theorem IsKAlternatingOn.empty_eq_zero {ℬ : Set (Set α)} {k : ℕ} {φ : Set α → ℝ}
    (h : IsKAlternatingOn ℬ k φ) : φ ∅ = 0 := h.1
/-- Nonpositivity of `alternatingSum` for a $k$-alternating set function on `ℬ`. -/
theorem IsKAlternatingOn.alternatingSum_nonpos {ℬ : Set (Set α)} {k : ℕ} {φ : Set α → ℝ}
    (h : IsKAlternatingOn ℬ k φ) {A₀ : Set α} (hA₀ : A₀ ∈ ℬ) {A : Fin k → Set α}
    (hA : ∀ i, A i ∈ ℬ) : alternatingSum φ A₀ A ≤ 0 := h.2 hA₀ A hA

/-- `φ` is *$\infty$-alternating on `ℬ`* if `φ ∅ = 0` and `φ` is $k$-alternating for all `k ≥ 1`. -/
def IsInfAlternatingOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  φ ∅ = 0 ∧ ∀ k : ℕ, 1 ≤ k → IsKAlternatingOn ℬ k φ
/-- Definitional unfolding of `MeasureTheory.IsInfAlternatingOn`. -/
theorem isInfAlternatingOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsInfAlternatingOn ℬ φ = (φ ∅ = 0 ∧ ∀ k : ℕ, 1 ≤ k → IsKAlternatingOn ℬ k φ) := by rfl
/-- Logical characterization of `MeasureTheory.IsInfAlternatingOn`. -/
@[simp, grind =] theorem isInfAlternatingOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsInfAlternatingOn ℬ φ ↔ φ ∅ = 0 ∧ ∀ k : ℕ, 1 ≤ k → IsKAlternatingOn ℬ k φ := by
  rw [isInfAlternatingOn_def]
/-- An $\infty$-alternating set function vanishes at `∅`. -/
theorem IsInfAlternatingOn.empty_eq_zero {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ φ) : φ ∅ = 0 := h.1
/-- Every $\infty$-alternating set function is $k$-alternating for `k ≥ 1`. -/
theorem IsInfAlternatingOn.isKAlternatingOn {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ φ) {k : ℕ} (hk : 1 ≤ k) : IsKAlternatingOn ℬ k φ := h.2 k hk
/-- Characterization of `IsInfAlternatingOn` directly in terms of `alternatingSum`. -/
theorem isInfAlternatingOn_iff_alternatingSum (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsInfAlternatingOn ℬ φ ↔ φ ∅ = 0 ∧ ∀ k : ℕ, 1 ≤ k → ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α,
      (∀ i, A i ∈ ℬ) → alternatingSum φ A₀ A ≤ 0 := by
  simp only [isInfAlternatingOn_iff, isKAlternatingOn_iff]
  exact ⟨fun ⟨h0, hk⟩ ↦ ⟨h0, fun k h1 ↦ (hk k h1).2⟩,
    fun ⟨h0, hk⟩ ↦ ⟨h0, fun k h1 ↦ ⟨h0, hk k h1⟩⟩⟩

/-- `φ` is *weakly $k$-alternating on `ℬ`* if `φ ∅ = 0` and $k$-th alternating sums over pairwise
disjoint families `A₀, A₁, ..., A_k` in `ℬ` are nonpositive. -/
def IsWeaklyKAlternatingOn (ℬ : Set (Set α)) (k : ℕ) (φ : Set α → ℝ) : Prop :=
  φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α, (∀ i, A i ∈ ℬ) →
    Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A ≤ 0
/-- Definitional unfolding of `MeasureTheory.IsWeaklyKAlternatingOn`. -/
theorem isWeaklyKAlternatingOn_def (ℬ : Set (Set α)) (k : ℕ) (φ : Set α → ℝ) :
    IsWeaklyKAlternatingOn ℬ k φ = (φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α,
      (∀ i, A i ∈ ℬ) → Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A ≤ 0) := by rfl
/-- Logical characterization of `MeasureTheory.IsWeaklyKAlternatingOn`. -/
@[simp, grind =] theorem isWeaklyKAlternatingOn_iff (ℬ : Set (Set α)) (k : ℕ) (φ : Set α → ℝ) :
    IsWeaklyKAlternatingOn ℬ k φ ↔ φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α,
      (∀ i, A i ∈ ℬ) → Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A ≤ 0 := by
  rw [isWeaklyKAlternatingOn_def]
/-- A weakly $k$-alternating set function vanishes at `∅`. -/
theorem IsWeaklyKAlternatingOn.empty_eq_zero {ℬ : Set (Set α)} {k : ℕ} {φ : Set α → ℝ}
    (h : IsWeaklyKAlternatingOn ℬ k φ) : φ ∅ = 0 := h.1
/-- Every $k$-alternating set function is weakly $k$-alternating. -/
theorem IsKAlternatingOn.isWeaklyKAlternatingOn {ℬ : Set (Set α)} {k : ℕ} {φ : Set α → ℝ}
    (h : IsKAlternatingOn ℬ k φ) : IsWeaklyKAlternatingOn ℬ k φ :=
  ⟨h.1, fun _ hA₀ A hA _ ↦ h.2 hA₀ A hA⟩
/-- Explicit decomposition of `Pairwise (Disjoint on Fin.cons A₀ A)`. -/
theorem pairwise_disjoint_cons_iff {k : ℕ} {A₀ : Set α} {A : Fin k → Set α} :
    Pairwise (Disjoint on Fin.cons A₀ A) ↔
      (∀ i, Disjoint A₀ (A i)) ∧ Pairwise (Disjoint on A) := by
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Function.onFun] using h (Fin.succ_ne_zero i).symm,
    fun i j hij ↦ by simpa [Function.onFun] using h (Fin.succ_inj.not.mpr hij)⟩, ?_⟩
  rintro ⟨h0, hA⟩ x y
  refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
  · intro hxy; exact False.elim (hxy rfl)
  · intro j _; simpa [Function.onFun] using h0 j
  · intro i _; simpa [Function.onFun] using (h0 i).symm
  · intro i j hxy; simpa [Function.onFun] using hA fun h ↦ hxy (congrArg Fin.succ h)

/-- `φ` is *weakly $\infty$-alternating on `ℬ`* if `φ ∅ = 0` and `φ` is weakly $k$-alternating on
`ℬ` for every `k ≥ 2`. -/
def IsWeaklyInfAlternatingOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  φ ∅ = 0 ∧ ∀ k : ℕ, 2 ≤ k → IsWeaklyKAlternatingOn ℬ k φ
/-- Definitional unfolding of `MeasureTheory.IsWeaklyInfAlternatingOn`. -/
theorem isWeaklyInfAlternatingOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsWeaklyInfAlternatingOn ℬ φ =
      (φ ∅ = 0 ∧ ∀ k : ℕ, 2 ≤ k → IsWeaklyKAlternatingOn ℬ k φ) := by rfl
/-- Logical characterization of `MeasureTheory.IsWeaklyInfAlternatingOn`. -/
@[simp, grind =] theorem isWeaklyInfAlternatingOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsWeaklyInfAlternatingOn ℬ φ ↔
      φ ∅ = 0 ∧ ∀ k : ℕ, 2 ≤ k → IsWeaklyKAlternatingOn ℬ k φ := by
  rw [isWeaklyInfAlternatingOn_def]
/-- A weakly $\infty$-alternating set function vanishes at `∅`. -/
theorem IsWeaklyInfAlternatingOn.empty_eq_zero {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsWeaklyInfAlternatingOn ℬ φ) : φ ∅ = 0 := h.1
/-- Every $\infty$-alternating set function is weakly $\infty$-alternating. -/
theorem IsInfAlternatingOn.isWeaklyInfAlternatingOn {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ φ) : IsWeaklyInfAlternatingOn ℬ φ :=
  ⟨h.1, fun k hk ↦ (h.2 k (by omega)).isWeaklyKAlternatingOn⟩

/-- On a set algebra `ℬ`, $k$-alternatingness need only be checked on nonempty increments `A i`
disjoint from `A₀`. -/
theorem isKAlternatingOn_iff_disjoint_nonempty {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    (k : ℕ) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ k φ ↔ φ ∅ = 0 ∧ ∀ ⦃A₀⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set α, (∀ i, A i ∈ ℬ) →
      Disjoint A₀ (⋃ i, A i) → (∀ i, (A i).Nonempty) → alternatingSum φ A₀ A ≤ 0 := by
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun _ hA₀ A hA _ _ ↦ h hA₀ A hA⟩, fun ⟨h0, h⟩ ↦ ⟨h0, ?_⟩⟩
  intro A₀ hA₀ A hA; rw [← alternatingSum_sdiff_base]
  by_cases hne : ∀ i, (A i \ A₀).Nonempty
  · exact h hA₀ (fun i ↦ A i \ A₀) (fun i ↦ hℬ.sdiff_mem (hA i) hA₀)
      (Set.disjoint_iUnion_right.mpr fun _ ↦ Set.disjoint_sdiff_right) hne
  · push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    rw [alternatingSum_eq_zero_of_eq_empty φ A₀ hi₀]

/-- Downward monotonicity of `IsKAlternatingOn` for `1 ≤ l ≤ k`. -/
theorem IsKAlternatingOn.of_le {ℬ : Set (Set α)} {l k : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    {φ : Set α → ℝ} (h : IsKAlternatingOn ℬ k φ) : IsKAlternatingOn ℬ l φ := by
  have step : ∀ {m : ℕ}, 1 ≤ m → IsKAlternatingOn ℬ (m + 1) φ → IsKAlternatingOn ℬ m φ := by
    intro m hm hsucc
    refine ⟨hsucc.1, fun A₀ hA₀ A hA ↦ ?_⟩
    let i₀ : Fin m := ⟨0, hm⟩
    let B : Fin (m + 1) → Set α := @Fin.snoc m (fun _ ↦ Set α) A (A i₀)
    have hmem : ∀ j, B j ∈ ℬ := Fin.lastCases (by simpa [B] using hA i₀)
      fun i ↦ by simpa [B, @Fin.snoc_castSucc m (fun _ ↦ Set α)] using hA i
    have hle := hsucc.2 hA₀ B hmem
    rwa [alternatingSum_snoc_repeat] at hle
  induction hlk with
  | refl => exact h
  | @step m hlm ih => exact ih (step (hl.trans hlm) h)

/-- On a set algebra `ℬ`, $1$-alternatingness is equivalent to `φ ∅ = 0 ∧ MonotoneOn φ ℬ`. -/
theorem isKAlternatingOn_one_iff {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ 1 φ ↔ φ ∅ = 0 ∧ MonotoneOn φ ℬ := by
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun X hX Y hY hXY ↦ ?_⟩, fun ⟨h0, hmono⟩ ↦ ⟨h0, fun A₀ hA₀ A hA ↦ ?_⟩⟩
  · have hle := h hX ![Y] (fun i ↦ by fin_cases i; exact hY)
    rw [alternatingSum_one, Matrix.cons_val_zero, Set.union_eq_self_of_subset_left hXY] at hle
    linarith
  · rw [alternatingSum_one]
    linarith [hmono hA₀ (hℬ.union_mem hA₀ (hA 0)) Set.subset_union_left]
/-- On a set algebra `ℬ`, weak $1$-alternatingness is equivalent to `φ ∅ = 0 ∧ MonotoneOn φ ℬ`. -/
theorem isWeaklyKAlternatingOn_one_iff {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsWeaklyKAlternatingOn ℬ 1 φ ↔ φ ∅ = 0 ∧ MonotoneOn φ ℬ := by
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun X hX Y hY hXY ↦ ?_⟩,
    fun h ↦ ((isKAlternatingOn_one_iff hℬ φ).mpr h).isWeaklyKAlternatingOn⟩
  have hdj : Pairwise (Disjoint on Fin.cons X ![Y \ X]) := pairwise_disjoint_cons_iff.mpr
    ⟨fun i ↦ by fin_cases i; exact disjoint_sdiff_self_right,
      fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  have hle := h hX ![Y \ X] (fun i ↦ by fin_cases i; exact hℬ.sdiff_mem hY hX) hdj
  rw [alternatingSum_one, Matrix.cons_val_zero, Set.union_sdiff_cancel hXY] at hle; linarith

/-- On a set algebra `ℬ`, weak $2$-alternatingness is equivalent to `φ ∅ = 0 ∧ IsSubmodularOn`. -/
theorem isWeaklyKAlternatingOn_two_iff {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsWeaklyKAlternatingOn ℬ 2 φ ↔ φ ∅ = 0 ∧ IsSubmodularOn ℬ φ := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun X hX Y hY ↦ ?_⟩
    let A : Fin 2 → Set α := ![X \ Y, Y \ X]
    have hA : ∀ i, A i ∈ ℬ := fun i ↦ by
      fin_cases i <;> [exact hℬ.sdiff_mem hX hY; exact hℬ.sdiff_mem hY hX]
    have hdj : Pairwise (Disjoint on Fin.cons (X ∩ Y) A) := by
      rw [pairwise_disjoint_cons_iff]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> [exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2;
          exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1]
      · fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
        · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
        · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1
    have hle := h (hℬ.inter_mem hX hY) A hA hdj
    have hu0 : (X ∩ Y) ∪ A 0 = X := by ext x; simp [A]
    have hu1 : (X ∩ Y) ∪ A 1 = Y := by ext x; simp [A]; tauto
    have hu01 : (X ∩ Y) ∪ A 0 ∪ A 1 = X ∪ Y := by ext x; simp [A]
    rw [alternatingSum_two, hu01, hu0, hu1] at hle; linarith
  · rintro ⟨h0, hsub⟩
    refine ⟨h0, fun A₀ hA₀ A hA hdj ↦ ?_⟩
    rw [pairwise_disjoint_cons_iff] at hdj
    have hs := hsub (hℬ.union_mem hA₀ (hA 0)) (hℬ.union_mem hA₀ (hA 1))
    have hu : (A₀ ∪ A 0) ∪ (A₀ ∪ A 1) = A₀ ∪ A 0 ∪ A 1 := by ext x; simp; tauto
    have hi : (A₀ ∪ A 0) ∩ (A₀ ∪ A 1) = A₀ := by
      rw [← Set.union_inter_distrib_left, (hdj.2 (by decide)).inter_eq, Set.union_empty]
    rw [hu, hi] at hs; rw [alternatingSum_two]; linarith
/-- On a set algebra `ℬ`, $2$-alternatingness is `φ ∅ = 0 ∧ MonotoneOn φ ℬ ∧ IsSubmodularOn ℬ φ`. -/
theorem isKAlternatingOn_two_iff {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ 2 φ ↔ φ ∅ = 0 ∧ MonotoneOn φ ℬ ∧ IsSubmodularOn ℬ φ := by
  constructor
  · intro h
    exact ⟨h.1, ((isKAlternatingOn_one_iff hℬ φ).mp (h.of_le le_rfl (by decide))).2,
      ((isWeaklyKAlternatingOn_two_iff hℬ φ).mp h.isWeaklyKAlternatingOn).2⟩
  · rintro ⟨h0, hmono, hsub⟩
    refine ⟨h0, fun A₀ hA₀ A hA ↦ ?_⟩
    have hX := hℬ.union_mem hA₀ (hA 0); have hY := hℬ.union_mem hA₀ (hA 1)
    have hs := hsub hX hY
    have hm := hmono hA₀ (hℬ.inter_mem hX hY)
      (Set.subset_inter Set.subset_union_left Set.subset_union_left)
    have hu : (A₀ ∪ A 0) ∪ (A₀ ∪ A 1) = A₀ ∪ A 0 ∪ A 1 := by ext x; simp; tauto
    rw [hu] at hs; rw [alternatingSum_two]; linarith

/-- Every $\infty$-alternating set function on a set algebra `ℬ` is increasing on `ℬ`. -/
theorem IsInfAlternatingOn.monotoneOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ φ) : MonotoneOn φ ℬ :=
  ((isKAlternatingOn_one_iff hℬ φ).mp (h.isKAlternatingOn le_rfl)).2
/-- Every $\infty$-alternating set function on a set algebra `ℬ` is submodular on `ℬ`. -/
theorem IsInfAlternatingOn.isSubmodularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (h : IsInfAlternatingOn ℬ φ) : IsSubmodularOn ℬ φ :=
  ((isKAlternatingOn_two_iff hℬ φ).mp (h.isKAlternatingOn (by decide))).2.2
/-- Every weakly $\infty$-alternating set function on a set algebra `ℬ` is submodular on `ℬ`. -/
theorem IsWeaklyInfAlternatingOn.isSubmodularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (h : IsWeaklyInfAlternatingOn ℬ φ) : IsSubmodularOn ℬ φ :=
  ((isWeaklyKAlternatingOn_two_iff hℬ φ).mp (h.2 2 le_rfl)).2
/-- `IsKAlternatingOn` restricts to subfamilies. -/
theorem IsKAlternatingOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {k : ℕ} {φ : Set α → ℝ}
    (h : IsKAlternatingOn ℬ₂ k φ) : IsKAlternatingOn ℬ₁ k φ :=
  ⟨h.1, fun _ hA₀ A hA ↦ h.2 (hsub hA₀) A fun i ↦ hsub (hA i)⟩
/-- `IsInfAlternatingOn` restricts to subfamilies. -/
theorem IsInfAlternatingOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ₂ φ) : IsInfAlternatingOn ℬ₁ φ :=
  ⟨h.1, fun k hk ↦ (h.2 k hk).mono hsub⟩
/-- `IsWeaklyKAlternatingOn` restricts to subfamilies. -/
theorem IsWeaklyKAlternatingOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {k : ℕ}
    {φ : Set α → ℝ} (h : IsWeaklyKAlternatingOn ℬ₂ k φ) : IsWeaklyKAlternatingOn ℬ₁ k φ :=
  ⟨h.1, fun _ hA₀ A hA hdj ↦ h.2 (hsub hA₀) A (fun i ↦ hsub (hA i)) hdj⟩
/-- `IsWeaklyInfAlternatingOn` restricts to subfamilies. -/
theorem IsWeaklyInfAlternatingOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsWeaklyInfAlternatingOn ℬ₂ φ) : IsWeaklyInfAlternatingOn ℬ₁ φ :=
  ⟨h.1, fun k hk ↦ (h.2 k hk).mono hsub⟩
/-- The zero set function is $k$-alternating on every family. -/
theorem isKAlternatingOn_zero (ℬ : Set (Set α)) (k : ℕ) :
    IsKAlternatingOn ℬ k (0 : Set α → ℝ) := ⟨rfl, fun _ _ _ _ ↦ by simp⟩
/-- The zero set function is $\infty$-alternating on every family. -/
theorem isInfAlternatingOn_zero (ℬ : Set (Set α)) :
    IsInfAlternatingOn ℬ (0 : Set α → ℝ) := ⟨rfl, fun k _ ↦ isKAlternatingOn_zero ℬ k⟩
/-- Pointwise sums preserve `IsKAlternatingOn`. -/
theorem IsKAlternatingOn.add {ℬ : Set (Set α)} {k : ℕ} {φ ψ : Set α → ℝ}
    (hφ : IsKAlternatingOn ℬ k φ) (hψ : IsKAlternatingOn ℬ k ψ) :
    IsKAlternatingOn ℬ k (φ + ψ) :=
  ⟨by simp [hφ.1, hψ.1], fun _ hA₀ A hA ↦ by
    rw [alternatingSum_add]; exact add_nonpos (hφ.2 hA₀ A hA) (hψ.2 hA₀ A hA)⟩
/-- Nonnegative scalar multiples preserve `IsKAlternatingOn`. -/
theorem IsKAlternatingOn.smul {ℬ : Set (Set α)} {k : ℕ} {c : ℝ} (hc : 0 ≤ c) {φ : Set α → ℝ}
    (h : IsKAlternatingOn ℬ k φ) : IsKAlternatingOn ℬ k (c • φ) :=
  ⟨by simp [h.1], fun _ hA₀ A hA ↦ by
    rw [alternatingSum_smul]; exact mul_nonpos_of_nonneg_of_nonpos hc (h.2 hA₀ A hA)⟩
/-- Pointwise sums preserve `IsInfAlternatingOn`. -/
theorem IsInfAlternatingOn.add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsInfAlternatingOn ℬ φ) (hψ : IsInfAlternatingOn ℬ ψ) :
    IsInfAlternatingOn ℬ (φ + ψ) :=
  ⟨by simp [hφ.1, hψ.1], fun k hk ↦ (hφ.2 k hk).add (hψ.2 k hk)⟩
/-- Nonnegative scalar multiples preserve `IsInfAlternatingOn`. -/
theorem IsInfAlternatingOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ φ) : IsInfAlternatingOn ℬ (c • φ) :=
  ⟨by simp [h.1], fun k hk ↦ (h.2 k hk).smul hc⟩
/-- Finite nonnegative linear combinations preserve `IsInfAlternatingOn`. -/
theorem isInfAlternatingOn_sum {ι : Type*} {ℬ : Set (Set α)} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (f : ι → Set α → ℝ)
    (hf : ∀ i ∈ s, IsInfAlternatingOn ℬ (f i)) :
    IsInfAlternatingOn ℬ (fun X ↦ ∑ i ∈ s, c i * f i X) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hz : (fun X : Set α ↦ ∑ i ∈ (∅ : Finset ι), c i * f i X) = (0 : Set α → ℝ) := by
      ext; simp
    exact hz ▸ isInfAlternatingOn_zero ℬ
  | insert a s has ih =>
    have ha := (hf a (Finset.mem_insert_self a s)).smul (hc a (Finset.mem_insert_self a s))
    have hs := ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun X ↦ ∑ i ∈ insert a s, c i * f i X) =
        c a • f a + fun X ↦ ∑ i ∈ s, c i * f i X := by
      ext X; simp [Finset.sum_insert has, smul_eq_mul]
    exact hfun ▸ ha.add hs
/-- Pointwise sums preserve `IsWeaklyKAlternatingOn`. -/
theorem IsWeaklyKAlternatingOn.add {ℬ : Set (Set α)} {k : ℕ} {φ ψ : Set α → ℝ}
    (hφ : IsWeaklyKAlternatingOn ℬ k φ) (hψ : IsWeaklyKAlternatingOn ℬ k ψ) :
    IsWeaklyKAlternatingOn ℬ k (φ + ψ) :=
  ⟨by simp [hφ.1, hψ.1], fun _ hA₀ A hA hdj ↦ by
    rw [alternatingSum_add]; exact add_nonpos (hφ.2 hA₀ A hA hdj) (hψ.2 hA₀ A hA hdj)⟩
/-- Nonnegative scalar multiples preserve `IsWeaklyKAlternatingOn`. -/
theorem IsWeaklyKAlternatingOn.smul {ℬ : Set (Set α)} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {φ : Set α → ℝ} (h : IsWeaklyKAlternatingOn ℬ k φ) : IsWeaklyKAlternatingOn ℬ k (c • φ) :=
  ⟨by simp [h.1], fun _ hA₀ A hA hdj ↦ by
    rw [alternatingSum_smul]; exact mul_nonpos_of_nonneg_of_nonpos hc (h.2 hA₀ A hA hdj)⟩
/-- Pointwise sums preserve `IsWeaklyInfAlternatingOn`. -/
theorem IsWeaklyInfAlternatingOn.add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsWeaklyInfAlternatingOn ℬ φ) (hψ : IsWeaklyInfAlternatingOn ℬ ψ) :
    IsWeaklyInfAlternatingOn ℬ (φ + ψ) :=
  ⟨by simp [hφ.1, hψ.1], fun k hk ↦ (hφ.2 k hk).add (hψ.2 k hk)⟩
/-- Nonnegative scalar multiples preserve `IsWeaklyInfAlternatingOn`. -/
theorem IsWeaklyInfAlternatingOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c)
    {φ : Set α → ℝ} (h : IsWeaklyInfAlternatingOn ℬ φ) : IsWeaklyInfAlternatingOn ℬ (c • φ) :=
  ⟨by simp [h.1], fun k hk ↦ (h.2 k hk).smul hc⟩

/-- Every finite family `F : Fin m → Set α` in `ℬ` lies in a finite measurable partition algebra. -/
theorem exists_isAlgebraPartition_fin {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {m : ℕ} (F : Fin m → Set α) (hF : ∀ i, F i ∈ ℬ) :
    ∃ P : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ P ∧ ∀ i, F i ∈ partitionAlgebra Set.univ P := by
  induction m with
  | zero => exact ⟨⊤, isAlgebraPartition_top_univ hℬ, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨P₀, hP₀, hmem₀⟩ := ih (F ∘ Fin.castSucc) (fun i ↦ hF (Fin.castSucc i))
    obtain ⟨P₁, hP₁, hmem₁, _⟩ :=
      exists_isAlgebraPartition_pair hℬ (hF (Fin.last m)) (hF (Fin.last m))
    exact ⟨P₀ ⊓ P₁, hP₀.inf hℬ hP₁, Fin.lastCases (partitionAlgebra_mono inf_le_right hmem₁)
      fun i ↦ partitionAlgebra_mono inf_le_left (hmem₀ i)⟩

/-- Equivalence of `IsKAlternatingOn` for `partitionQuotient P φ` and `φ` on `partitionAlgebra`. -/
theorem isKAlternatingOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (k : ℕ)
    (φ : Set α → ℝ) :
    IsKAlternatingOn Set.univ k (partitionQuotient P φ) ↔
      IsKAlternatingOn (partitionAlgebra S P) k φ := by
  rw [isKAlternatingOn_iff, isKAlternatingOn_iff]
  have h0 : partitionQuotient P φ ∅ = φ ∅ := by simp
  rw [h0]; refine and_congr_right fun _ ↦ ⟨?_, fun h A₀ _ A _ ↦ ?_⟩
  · rintro h _ ⟨A₀, rfl⟩ X hX
    choose A hA using fun i ↦ (mem_partitionAlgebra_iff P _).mp (hX i)
    have hle := h (Set.mem_univ A₀) A (fun i ↦ Set.mem_univ (A i))
    rw [alternatingSum_partitionQuotient] at hle; simpa [hA] using hle
  · rw [alternatingSum_partitionQuotient]
    exact h ⟨A₀, rfl⟩ (fun i ↦ partitionLift P (A i)) fun i ↦ ⟨A i, rfl⟩

/-- Equivalence of `IsWeaklyKAlternatingOn` for `partitionQuotient P φ` and `partitionAlgebra`. -/
theorem isWeaklyKAlternatingOn_partitionQuotient_iff {S : Set α} (P : Finpartition S) (k : ℕ)
    (φ : Set α → ℝ) :
    IsWeaklyKAlternatingOn Set.univ k (partitionQuotient P φ) ↔
      IsWeaklyKAlternatingOn (partitionAlgebra S P) k φ := by
  have hdisj_lift : ∀ {U V : Set P.parts},
      Disjoint (partitionLift P U) (partitionLift P V) ↔ Disjoint U V := fun {U V} ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
      ← partitionLift_inter, ← partitionLift_empty P, partitionLift_inj]
  rw [isWeaklyKAlternatingOn_iff, isWeaklyKAlternatingOn_iff]
  have h0 : partitionQuotient P φ ∅ = φ ∅ := by simp
  rw [h0]; refine and_congr_right fun _ ↦ ⟨?_, fun h A₀ _ A _ hdj ↦ ?_⟩
  · rintro h _ ⟨A₀, rfl⟩ X hX hdj
    choose A hA using fun i ↦ (mem_partitionAlgebra_iff P _).mp (hX i)
    have hdj' : Pairwise (Disjoint on Fin.cons A₀ A) := by
      rw [pairwise_disjoint_cons_iff] at hdj ⊢
      refine ⟨fun i ↦ by rw [← hdisj_lift, hA i]; exact hdj.1 i, fun i j hij ↦ ?_⟩
      dsimp only [Function.onFun]; rw [← hdisj_lift, hA i, hA j]; exact hdj.2 hij
    have hle := h (Set.mem_univ A₀) A (fun i ↦ Set.mem_univ (A i)) hdj'
    rw [alternatingSum_partitionQuotient] at hle; simpa [hA] using hle
  · rw [alternatingSum_partitionQuotient]
    have hdj' : Pairwise (Disjoint on Fin.cons (partitionLift P A₀)
        (fun i ↦ partitionLift P (A i))) := by
      rw [pairwise_disjoint_cons_iff] at hdj ⊢
      exact ⟨fun i ↦ hdisj_lift.mpr (hdj.1 i),
        fun i j hij ↦ by dsimp only [Function.onFun]; exact hdisj_lift.mpr (hdj.2 hij)⟩
    exact h ⟨A₀, rfl⟩ (fun i ↦ partitionLift P (A i)) (fun i ↦ ⟨A i, rfl⟩) hdj'

/-- Pulling back a $k$-alternating set function along a measurable partition preserves it. -/
theorem IsKAlternatingOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {k : ℕ} {φ : Set α → ℝ}
    (h : IsKAlternatingOn ℬ k φ) : IsKAlternatingOn Set.univ k (partitionQuotient P φ) :=
  (isKAlternatingOn_partitionQuotient_iff P k φ).mpr (h.mono (partitionAlgebra_subset hℬ hP))

/-- Pulling back an $\infty$-alternating set function along a measurable partition preserves it. -/
theorem IsInfAlternatingOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (h : IsInfAlternatingOn ℬ φ) : IsInfAlternatingOn Set.univ (partitionQuotient P φ) :=
  ⟨partitionQuotient_empty P h.1, fun k hk ↦ (h.2 k hk).partitionQuotient hℬ hP⟩

/-- Pulling back a weakly $k$-alternating set function along a measurable partition preserves it. -/
theorem IsWeaklyKAlternatingOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {k : ℕ} {φ : Set α → ℝ}
    (h : IsWeaklyKAlternatingOn ℬ k φ) :
    IsWeaklyKAlternatingOn Set.univ k (partitionQuotient P φ) :=
  (isWeaklyKAlternatingOn_partitionQuotient_iff P k φ).mpr (h.mono (partitionAlgebra_subset hℬ hP))

/-- Pulling back a weakly $\infty$-alternating set function along a measurable partition. -/
theorem IsWeaklyInfAlternatingOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ : Set α → ℝ}
    (h : IsWeaklyInfAlternatingOn ℬ φ) :
    IsWeaklyInfAlternatingOn Set.univ (partitionQuotient P φ) :=
  ⟨partitionQuotient_empty P h.1, fun k hk ↦ (h.2 k hk).partitionQuotient hℬ hP⟩

/-- Finitariness of `IsKAlternatingOn` on a set algebra `ℬ`. -/
theorem isKAlternatingOn_iff_forall_partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    (k : ℕ) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ k φ ↔ ∀ P : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ P → IsKAlternatingOn Set.univ k (partitionQuotient P φ) := by
  refine ⟨fun h P hP ↦ h.partitionQuotient hℬ hP, fun h ↦ ?_⟩
  refine ⟨by simpa using (h ⊤ (isAlgebraPartition_top_univ hℬ)).1, fun A₀ hA₀ A hA ↦ ?_⟩
  obtain ⟨P, hP, hmem⟩ := exists_isAlgebraPartition_fin hℬ (Fin.cons A₀ A) (Fin.cases hA₀ hA)
  exact ((isKAlternatingOn_partitionQuotient_iff P k φ).mp (h P hP)).2
    (hmem 0) A fun i ↦ hmem i.succ

/-- Finitariness of `IsInfAlternatingOn` on a set algebra `ℬ`. -/
theorem isInfAlternatingOn_iff_forall_partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set α → ℝ) :
    IsInfAlternatingOn ℬ φ ↔ ∀ P : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ P → IsInfAlternatingOn Set.univ (partitionQuotient P φ) := by
  refine ⟨fun h P hP ↦ h.partitionQuotient hℬ hP, fun h ↦ ?_⟩
  refine ⟨by simpa using (h ⊤ (isAlgebraPartition_top_univ hℬ)).1, fun k hk ↦ ?_⟩
  rw [isKAlternatingOn_iff_forall_partitionQuotient hℬ]; exact fun P hP ↦ (h P hP).2 k hk

/-- Finitariness of `IsWeaklyKAlternatingOn` on a set algebra `ℬ`. -/
theorem isWeaklyKAlternatingOn_iff_forall_partitionQuotient {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) (k : ℕ) (φ : Set α → ℝ) :
    IsWeaklyKAlternatingOn ℬ k φ ↔ ∀ P : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ P → IsWeaklyKAlternatingOn Set.univ k (partitionQuotient P φ) := by
  refine ⟨fun h P hP ↦ h.partitionQuotient hℬ hP, fun h ↦ ?_⟩
  refine ⟨by simpa using (h ⊤ (isAlgebraPartition_top_univ hℬ)).1, fun A₀ hA₀ A hA hdj ↦ ?_⟩
  obtain ⟨P, hP, hmem⟩ := exists_isAlgebraPartition_fin hℬ (Fin.cons A₀ A) (Fin.cases hA₀ hA)
  exact ((isWeaklyKAlternatingOn_partitionQuotient_iff P k φ).mp (h P hP)).2
    (hmem 0) A (fun i ↦ hmem i.succ) hdj

/-- Finitariness of `IsWeaklyInfAlternatingOn` on a set algebra `ℬ`. -/
theorem isWeaklyInfAlternatingOn_iff_forall_partitionQuotient {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsWeaklyInfAlternatingOn ℬ φ ↔ ∀ P : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ P → IsWeaklyInfAlternatingOn Set.univ (partitionQuotient P φ) := by
  refine ⟨fun h P hP ↦ h.partitionQuotient hℬ hP, fun h ↦ ?_⟩
  refine ⟨by simpa using (h ⊤ (isAlgebraPartition_top_univ hℬ)).1, fun k hk ↦ ?_⟩
  rw [isWeaklyKAlternatingOn_iff_forall_partitionQuotient hℬ]; exact fun P hP ↦ (h P hP).2 k hk

private lemma alternatingSum_image_equiv {β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁) (e : α ≃ β) (hφ : ∀ X ∈ ℬ₁, φ₂ (e '' X) = φ₁ X)
    {k : ℕ} {A₀ : Set α} (hA₀ : A₀ ∈ ℬ₁) {A : Fin k → Set α} (hA : ∀ i, A i ∈ ℬ₁) :
    alternatingSum φ₂ (e '' A₀) (fun i ↦ e '' A i) = alternatingSum φ₁ A₀ A := by
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hmem := hℬ₁.union_mem hA₀ (hℬ₁.biUnion_mem K fun i _ ↦ hA i)
  have himg : e '' (A₀ ∪ ⋃ i ∈ K, A i) = e '' A₀ ∪ ⋃ i ∈ K, e '' A i := by
    rw [Set.image_union, Set.image_iUnion₂]
  rw [← himg, hφ _ hmem]

private lemma areSetFnIso_isKAlternatingOn_mpr {β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁) {k : ℕ}
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) (h2 : IsKAlternatingOn ℬ₂ k φ₂) : IsKAlternatingOn ℬ₁ k φ₁ := by
  obtain ⟨e, hℬ, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp h
  refine ⟨by simpa [h2.1] using (hφ ∅ hℬ₁.empty_mem).symm, fun A₀ hA₀ A hA ↦ ?_⟩
  rw [← alternatingSum_image_equiv hℬ₁ e hφ hA₀ hA]
  exact h2.2 ((hℬ A₀).mp hA₀) _ fun i ↦ (hℬ (A i)).mp (hA i)

/-- Invariance of `IsKAlternatingOn` under `MeasureTheory.AreSetFnIso` on set algebras. -/
theorem AreSetFnIso.isKAlternatingOn_iff {β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁) {k : ℕ}
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) : IsKAlternatingOn ℬ₁ k φ₁ ↔ IsKAlternatingOn ℬ₂ k φ₂ :=
  ⟨areSetFnIso_isKAlternatingOn_mpr (h.isSetAlgebra_iff.mp hℬ₁) h.symm,
    areSetFnIso_isKAlternatingOn_mpr hℬ₁ h⟩

/-- Invariance of `IsInfAlternatingOn` under `MeasureTheory.AreSetFnIso` on set algebras. -/
theorem AreSetFnIso.isInfAlternatingOn_iff {β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁) (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsInfAlternatingOn ℬ₁ φ₁ ↔ IsInfAlternatingOn ℬ₂ φ₂ := by
  have h0 : φ₁ ∅ = 0 ↔ φ₂ ∅ = 0 := by
    obtain ⟨e, _, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp h
    have he := hφ ∅ hℬ₁.empty_mem; simp only [Set.image_empty] at he; rw [he]
  exact and_congr h0 (forall_congr' fun k ↦ imp_congr_right fun _ ↦ h.isKAlternatingOn_iff hℬ₁)

private lemma areSetFnIso_isWeaklyKAlternatingOn_mpr {β : Type*} {ℬ₁ : Set (Set α)}
    {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁) {k : ℕ}
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) (h2 : IsWeaklyKAlternatingOn ℬ₂ k φ₂) :
    IsWeaklyKAlternatingOn ℬ₁ k φ₁ := by
  obtain ⟨e, hℬ, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp h
  refine ⟨by simpa [h2.1] using (hφ ∅ hℬ₁.empty_mem).symm, fun A₀ hA₀ A hA hdj ↦ ?_⟩
  rw [← alternatingSum_image_equiv hℬ₁ e hφ hA₀ hA]
  have hdj' : Pairwise (Disjoint on Fin.cons (e '' A₀) (fun i ↦ e '' A i)) := by
    rw [pairwise_disjoint_cons_iff] at hdj ⊢
    exact ⟨fun i ↦ Set.disjoint_image_of_injective e.injective (hdj.1 i),
      fun i j hij ↦ Set.disjoint_image_of_injective e.injective (hdj.2 hij)⟩
  exact h2.2 ((hℬ A₀).mp hA₀) _ (fun i ↦ (hℬ (A i)).mp (hA i)) hdj'

/-- Invariance of `IsWeaklyKAlternatingOn` under `MeasureTheory.AreSetFnIso` on set algebras. -/
theorem AreSetFnIso.isWeaklyKAlternatingOn_iff {β : Type*} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ}
    {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁) {k : ℕ}
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsWeaklyKAlternatingOn ℬ₁ k φ₁ ↔ IsWeaklyKAlternatingOn ℬ₂ k φ₂ :=
  ⟨areSetFnIso_isWeaklyKAlternatingOn_mpr (h.isSetAlgebra_iff.mp hℬ₁) h.symm,
    areSetFnIso_isWeaklyKAlternatingOn_mpr hℬ₁ h⟩

/-- Invariance of `IsWeaklyInfAlternatingOn` under `MeasureTheory.AreSetFnIso` on set algebras. -/
theorem AreSetFnIso.isWeaklyInfAlternatingOn_iff {β : Type*} {ℬ₁ : Set (Set α)}
    {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ} (hℬ₁ : IsSetAlgebra ℬ₁)
    (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsWeaklyInfAlternatingOn ℬ₁ φ₁ ↔ IsWeaklyInfAlternatingOn ℬ₂ φ₂ := by
  have h0 : φ₁ ∅ = 0 ↔ φ₂ ∅ = 0 := by
    obtain ⟨e, _, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp h
    have he := hφ ∅ hℬ₁.empty_mem; simp only [Set.image_empty] at he; rw [he]
  exact and_congr h0
    (forall_congr' fun k ↦ imp_congr_right fun _ ↦ h.isWeaklyKAlternatingOn_iff hℬ₁)

/-- Charges have vanishing $k$-th alternating sum on pairwise disjoint families in `ℬ` (`k ≥ 2`). -/
theorem IsChargeOn.alternatingSum_eq_zero {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (hμ : IsChargeOn ℬ μ) {k : ℕ} (hk : 2 ≤ k) {A₀ : Set α} (hA₀ : A₀ ∈ ℬ)
    {A : Fin k → Set α} (hA : ∀ i, A i ∈ ℬ) (hdj : Pairwise (Disjoint on Fin.cons A₀ A)) :
    alternatingSum μ A₀ A = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [pairwise_disjoint_cons_iff] at hdj; rw [alternatingSum_succ]
  have hshift : alternatingSum μ (A₀ ∪ A (Fin.last m)) (A ∘ Fin.castSucc) =
      alternatingSum (fun X ↦ μ X + μ (A (Fin.last m))) A₀ (A ∘ Fin.castSucc) := by
    rw [alternatingSum_def, alternatingSum_def]
    refine Finset.sum_congr rfl fun K _ ↦ congrArg ((-1 : ℝ) ^ K.card * ·) ?_
    have hUℬ := hℬ.union_mem hA₀ (hℬ.biUnion_mem K fun i _ ↦ hA (Fin.castSucc i))
    have hdisjU : Disjoint (A₀ ∪ ⋃ i ∈ K, A (Fin.castSucc i)) (A (Fin.last m)) :=
      Disjoint.union_left (hdj.1 (Fin.last m))
        (Set.disjoint_iUnion₂_left.mpr fun i _ ↦ hdj.2 (Fin.castSucc_ne_last i))
    have hunion : (A₀ ∪ A (Fin.last m)) ∪ (⋃ i ∈ K, A (Fin.castSucc i)) =
        (A₀ ∪ ⋃ i ∈ K, A (Fin.castSucc i)) ∪ A (Fin.last m) := by
      rw [Set.union_assoc, Set.union_comm (A (Fin.last m)), ← Set.union_assoc]
    dsimp only [Function.comp_apply]; rw [hunion, hμ.disjoint_union hUℬ (hA (Fin.last m)) hdisjU]
  rw [hshift, alternatingSum_add_const hm, sub_self]

/-- Every charge on a set algebra `ℬ` is weakly $k$-alternating for `k ≥ 2`. -/
theorem IsChargeOn.isWeaklyKAlternatingOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsChargeOn ℬ μ) {k : ℕ} (hk : 2 ≤ k) : IsWeaklyKAlternatingOn ℬ k μ :=
  ⟨hμ.empty_eq_zero, fun _ hA₀ A hA hdj ↦
    (hμ.alternatingSum_eq_zero hℬ hk hA₀ (A := A) hA hdj).le⟩

/-- Every charge on a set algebra `ℬ` is weakly $\infty$-alternating on `ℬ`. -/
theorem IsChargeOn.isWeaklyInfAlternatingOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsChargeOn ℬ μ) : IsWeaklyInfAlternatingOn ℬ μ :=
  ⟨hμ.empty_eq_zero, fun _ hk ↦ hμ.isWeaklyKAlternatingOn hℬ hk⟩

private lemma alternatingSum_update_finset_nonpos {β : Type*} {k : ℕ} [DecidableEq (Fin k)]
    {ψ : Set β → ℝ} (A : Fin k → Set β) (i : Fin k) (S : Finset β)
    (hsing : ∀ x ∈ S, ∀ X₀ : Set β, alternatingSum ψ X₀ (Function.update A i {x}) ≤ 0) :
    ∀ X₀ : Set β, alternatingSum ψ X₀ (Function.update A i (S : Set β)) ≤ 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro X₀
    have hempty : Function.update A i ((∅ : Finset β) : Set β) i = ∅ := by simp
    rw [alternatingSum_eq_zero_of_eq_empty ψ X₀ hempty]
  | insert a T _ ih =>
    intro X₀
    have hcoe : ((insert a T : Finset β) : Set β) = {a} ∪ (T : Set β) := by ext x; simp
    rw [hcoe, alternatingSum_update_union]
    exact add_nonpos (hsing a (Finset.mem_insert_self a T) X₀)
      (ih (fun x hx ↦ hsing x (Finset.mem_insert_of_mem hx)) (X₀ ∪ {a}))

private lemma isKAlternatingOn_univ_of_forall_weak_of_finite {β : Type*} [Finite β] :
    ∀ k : ℕ, 1 ≤ k → ∀ {ψ : Set β → ℝ},
      (∀ l : ℕ, 1 ≤ l → l ≤ k → IsWeaklyKAlternatingOn Set.univ l ψ) →
      IsKAlternatingOn Set.univ k ψ := by
  classical
  have : Fintype β := Fintype.ofFinite β
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ψ hw
    refine ⟨(hw 1 le_rfl hk).1, fun A₀ _ A _ ↦ ?_⟩
    suffices hmain : ∀ r : ℕ, ∀ B : Fin k → Set β,
        (Finset.univ.filter fun j : Fin k ↦ ¬ ∃ x : β, B j = {x}).card = r →
        ∀ X₀ : Set β, alternatingSum ψ X₀ B ≤ 0 from hmain _ A rfl A₀
    intro r; induction r with
    | zero =>
      intro B hcard X₀
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      choose x hx using fun j : Fin k ↦ by simpa using hcard (Finset.mem_univ j)
      rw [funext hx]
      by_cases hx₀ : ∃ j : Fin k, x j ∈ X₀
      · obtain ⟨j, hj⟩ := hx₀
        rw [alternatingSum_eq_zero_of_subset ψ X₀ (i₀ := j) (Set.singleton_subset_iff.mpr hj)]
      · push Not at hx₀
        by_cases hinj : Function.Injective x
        · have hdj : Pairwise (Disjoint on Fin.cons X₀ (fun j ↦ ({x j} : Set β))) :=
            pairwise_disjoint_cons_iff.mpr ⟨fun j ↦ Set.disjoint_singleton_right.mpr (hx₀ j),
              fun i j hij ↦ Set.disjoint_singleton.mpr fun heq ↦ hij (hinj heq)⟩
          exact (hw k hk le_rfl).2 (Set.mem_univ X₀) _ (fun _ ↦ Set.mem_univ _) hdj
        · unfold Function.Injective at hinj; push Not at hinj
          obtain ⟨i₁, i₂, hx12, hne12⟩ := hinj
          have hk2 : 2 ≤ k := by
            have hlt : 1 < Fintype.card (Fin k) := Fintype.one_lt_card_iff.mpr ⟨i₁, i₂, hne12⟩
            simp only [Fintype.card_fin] at hlt; omega
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have hm1 : 1 ≤ m := by omega
          let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₂ (Fin.last m)
          rw [← alternatingSum_perm ψ X₀ (fun j ↦ ({x j} : Set β)) e]
          let D : Fin m → Set β := fun j ↦ {x (e (Fin.castSucc j))}
          have he_ne : e.symm i₁ ≠ Fin.last m := fun h ↦
            hne12 (((Equiv.symm_apply_eq e).mp h).trans (by simp [e]))
          obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr he_ne
          have hDi₀ : D j₀ = {x i₂} := by
            have hej : e (Fin.castSucc j₀) = i₁ := by rw [hj₀, Equiv.apply_symm_apply]
            simp [D, hej, hx12]
          have hsnoc : ((fun j ↦ ({x j} : Set β)) ∘ e) = Fin.snoc D (D j₀) := by
            ext j; exact Fin.lastCases (by simp [e, hDi₀])
              (fun r ↦ by simp [D, @Fin.snoc_castSucc m (fun _ ↦ Set β)]) j
          rw [hsnoc, alternatingSum_snoc_repeat]
          exact (ih m (by omega) hm1 fun l hl1 hlm ↦ hw l hl1 (hlm.trans (by omega))).2
            (Set.mem_univ X₀) D (fun _ ↦ Set.mem_univ _)
    | succ s ihs =>
      intro B hcard X₀
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        fun j : Fin k ↦ ¬ ∃ x : β, B j = {x}).card)
      have hBi : B = Function.update B i ((B i).toFinset : Set β) := by
        ext j x; by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      rw [hBi]
      refine alternatingSum_update_finset_nonpos B i (B i).toFinset (fun x _ Y₀ ↦ ?_) X₀
      have hfilt : (Finset.univ.filter fun j : Fin k ↦
          ¬ ∃ y : β, Function.update B i {x} j = {y}) =
          (Finset.univ.filter fun j : Fin k ↦ ¬ ∃ y : β, B j = {y}).erase i := by
        ext j; by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      exact ihs (Function.update B i {x})
        (by rw [hfilt, Finset.card_erase_of_mem hi, hcard]; omega) Y₀

/-- **Equivalence of Strong and Weak $k$-Alternating Set Functions**: on any set algebra `ℬ` and
`k ≥ 1`, `φ` is $k$-alternating on `ℬ` iff `φ` is weakly $l$-alternating for all `1 ≤ l ≤ k`. -/
theorem isKAlternatingOn_iff_forall_isWeaklyKAlternatingOn {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) {k : ℕ} (hk : 1 ≤ k) (φ : Set α → ℝ) :
    IsKAlternatingOn ℬ k φ ↔ ∀ l : ℕ, 1 ≤ l → l ≤ k → IsWeaklyKAlternatingOn ℬ l φ := by
  refine ⟨fun h l hl hlk ↦ (h.of_le hl hlk).isWeaklyKAlternatingOn, fun hw ↦ ?_⟩
  rw [isKAlternatingOn_iff_forall_partitionQuotient hℬ]
  exact fun P hP ↦ isKAlternatingOn_univ_of_forall_weak_of_finite k hk fun l hl hlk ↦
    (hw l hl hlk).partitionQuotient hℬ hP

/-- On any set algebra `ℬ`, `IsInfAlternatingOn` holds iff `IsWeaklyKAlternatingOn` for `k ≥ 1`. -/
theorem isInfAlternatingOn_iff_forall_isWeaklyKAlternatingOn {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsInfAlternatingOn ℬ φ ↔ ∀ k : ℕ, 1 ≤ k → IsWeaklyKAlternatingOn ℬ k φ := by
  refine ⟨fun h k hk ↦ (h.2 k hk).isWeaklyKAlternatingOn, fun hw ↦ ⟨(hw 1 le_rfl).1, fun k hk ↦ ?_⟩⟩
  rw [isKAlternatingOn_iff_forall_isWeaklyKAlternatingOn hℬ hk]; exact fun l hl _ ↦ hw l hl

/-- On any set algebra `ℬ`, `IsInfAlternatingOn` is monotonicity plus `IsWeaklyInfAlternatingOn`. -/
theorem isInfAlternatingOn_iff_monotoneOn_and_isWeaklyInfAlternatingOn {ℬ : Set (Set α)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    IsInfAlternatingOn ℬ φ ↔ MonotoneOn φ ℬ ∧ IsWeaklyInfAlternatingOn ℬ φ := by
  rw [isInfAlternatingOn_iff_forall_isWeaklyKAlternatingOn hℬ]
  refine ⟨fun hw ↦ ⟨((isWeaklyKAlternatingOn_one_iff hℬ φ).mp (hw 1 le_rfl)).2,
    (hw 1 le_rfl).1, fun k hk ↦ hw k (by omega)⟩, fun ⟨hmono, h0, hw⟩ k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact (isWeaklyKAlternatingOn_one_iff hℬ φ).mpr ⟨h0, hmono⟩
  · exact hw k hk2

/-- Every nonnegative charge on a set algebra `ℬ` is $\infty$-alternating on `ℬ`. -/
theorem IsNonnegChargeOn.isInfAlternatingOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) : IsInfAlternatingOn ℬ μ :=
  (isInfAlternatingOn_iff_monotoneOn_and_isWeaklyInfAlternatingOn hℬ μ).mpr
    ⟨hμ.monotoneOn hℬ, hμ.isChargeOn.isWeaklyInfAlternatingOn hℬ⟩

/-- Every nonnegative charge on a set algebra `ℬ` is $k$-alternating on `ℬ` for `k ≥ 1`. -/
theorem IsNonnegChargeOn.isKAlternatingOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) {k : ℕ} (hk : 1 ≤ k) : IsKAlternatingOn ℬ k μ :=
  (hμ.isInfAlternatingOn hℬ).isKAlternatingOn hk

end Hierarchy

/-! ### 3. Principal Hit Indicators and Choquet's Finite Representation Theorem -/

section ChoquetFinite

variable {α : Type*}

/-- Principal hit indicator $\varphi_A(X)$, equal to `1` if `(X ∩ A).Nonempty` else `0`. -/
noncomputable def hitIndicator (A : Set α) (X : Set α) : ℝ :=
  by classical exact if (X ∩ A).Nonempty then 1 else 0

/-- Definitional unfolding of `MeasureTheory.hitIndicator`. -/
theorem hitIndicator_def (A X : Set α) :
    hitIndicator A X = (by classical exact if (X ∩ A).Nonempty then 1 else 0) := by rfl

/-- `hitIndicator ∅` vanishes identically. -/
@[simp]
theorem hitIndicator_empty_left (X : Set α) : hitIndicator (∅ : Set α) X = 0 := by
  simp [hitIndicator_def]

/-- `hitIndicator A` vanishes at `∅`. -/
@[simp]
theorem hitIndicator_empty_right (A : Set α) : hitIndicator A (∅ : Set α) = 0 := by
  simp [hitIndicator_def]

/-- `hitIndicator A X = 1` when `X` hits `A`. -/
theorem hitIndicator_of_nonempty {A X : Set α} (h : (X ∩ A).Nonempty) :
    hitIndicator A X = 1 := by simp [hitIndicator_def, h]

/-- `hitIndicator A X = 0` when `X` and `A` are disjoint. -/
theorem hitIndicator_of_disjoint {A X : Set α} (h : Disjoint X A) : hitIndicator A X = 0 := by
  rw [Set.disjoint_iff_inter_eq_empty] at h; simp [hitIndicator_def, h]

/-- `hitIndicator` takes nonnegative values. -/
theorem hitIndicator_nonneg (A X : Set α) : 0 ≤ hitIndicator A X := by
  rw [hitIndicator_def]; split_ifs <;> norm_num

/-- `hitIndicator` is bounded above by `1`. -/
theorem hitIndicator_le_one (A X : Set α) : hitIndicator A X ≤ 1 := by
  rw [hitIndicator_def]; split_ifs <;> norm_num

/-- `hitIndicator A Set.univ = 1` for every nonempty `A`. -/
theorem hitIndicator_univ_of_nonempty {A : Set α} (hA : A.Nonempty) :
    hitIndicator A Set.univ = 1 := hitIndicator_of_nonempty (by simpa using hA)

private lemma monotone_hitIndicator (A : Set α) : Monotone (hitIndicator A) := fun X Y hXY ↦ by
  by_cases h : (X ∩ A).Nonempty
  · rw [hitIndicator_of_nonempty h,
      hitIndicator_of_nonempty (h.mono (Set.inter_subset_inter_left A hXY))]
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hitIndicator_of_disjoint (Set.disjoint_iff_inter_eq_empty.mpr h)]
    exact hitIndicator_nonneg A Y

private lemma sum_powerset_neg_one_pow {β : Type*} [DecidableEq β] (Z : Finset β) :
    ∑ S ∈ Z.powerset, (-1 : ℝ) ^ S.card = if Z = ∅ then 1 else 0 := by
  induction Z using Finset.induction with
  | empty => simp
  | insert z Z hzZ ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ S ∈ Z.powerset.image (insert z), (-1 : ℝ) ^ S.card =
          - ∑ S ∈ Z.powerset, (-1 : ℝ) ^ S.card := by
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [Finset.card_insert_of_notMem fun hz ↦ hzZ (Finset.mem_powerset.mp hS hz), pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hz₁ : z ∉ S₁ := fun hz ↦ hzZ (Finset.mem_powerset.mp hS₁ hz)
          have hz₂ : z ∉ S₂ := fun hz ↦ hzZ (Finset.mem_powerset.mp hS₂ hz)
          ext x; by_cases hxz : x = z
          · subst hxz; simp [hz₁, hz₂]
          · simpa [hxz] using (show x ∈ insert z S₁ ↔ x ∈ insert z S₂ by rw [heq])
      rw [himg]; simp
    · rw [Finset.disjoint_left]; rintro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact hzZ (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self z T))

/-- Exact evaluation of `alternatingSum (hitIndicator A)` for `k ≥ 1`. -/
theorem alternatingSum_hitIndicator {k : ℕ} (hk : 1 ≤ k) (A A₀ : Set α) (B : Fin k → Set α) :
    alternatingSum (hitIndicator A) A₀ B =
      (by classical exact if Disjoint A₀ A ∧ ∀ i, (B i ∩ A).Nonempty then -1 else 0) := by
  classical
  have hred : alternatingSum (hitIndicator A) A₀ B =
      alternatingSum (hitIndicator A) (A₀ ∩ A) (fun i ↦ B i ∩ A) := by
    refine Finset.sum_congr rfl fun K _ ↦ congrArg ((-1 : ℝ) ^ K.card * ·) ?_
    have hinter : (A₀ ∪ ⋃ i ∈ K, B i) ∩ A = ((A₀ ∩ A) ∪ ⋃ i ∈ K, (B i ∩ A)) ∩ A := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]; tauto
    simp only [hitIndicator_def, hinter]
  rw [hred]; split_ifs with hcond
  · rw [Set.disjoint_iff_inter_eq_empty.mp hcond.1, alternatingSum_def]
    let U : Finset (Finset (Fin k)) := Finset.univ
    have hconst : ∑ K ∈ U, (-1 : ℝ) ^ K.card = 0 := by
      simpa [U, alternatingSum_def] using alternatingSum_const hk (1 : ℝ) (∅ : Set α) B
    rw [← Finset.add_sum_erase U _ (Finset.mem_univ (∅ : Finset (Fin k)))] at hconst ⊢
    have hempty : (-1 : ℝ) ^ (∅ : Finset (Fin k)).card *
        hitIndicator A (∅ ∪ ⋃ i ∈ (∅ : Finset (Fin k)), (B i ∩ A)) = 0 := by simp
    have hrest : ∑ K ∈ U.erase ∅, (-1 : ℝ) ^ K.card *
        hitIndicator A (∅ ∪ ⋃ i ∈ K, (B i ∩ A)) = ∑ K ∈ U.erase ∅, (-1 : ℝ) ^ K.card := by
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hK)
      obtain ⟨x, hxB, hxA⟩ := hcond.2 i
      have hne : ((∅ ∪ ⋃ j ∈ K, (B j ∩ A)) ∩ A).Nonempty :=
        ⟨x, Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hxB, hxA⟩), hxA⟩
      rw [hitIndicator_of_nonempty hne, mul_one]
    rw [hempty, hrest, zero_add]; simp only [Finset.card_empty, pow_zero] at hconst; linarith
  · by_cases hdj : Disjoint A₀ A
    · have hall : ¬ ∀ i, (B i ∩ A).Nonempty := fun h ↦ hcond ⟨hdj, h⟩
      push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      exact alternatingSum_eq_zero_of_eq_empty _ _ hi₀
    · obtain ⟨x, hx₀, hxA⟩ := Set.not_disjoint_iff_nonempty_inter.mp hdj
      have h1 : alternatingSum (hitIndicator A) (A₀ ∩ A) (fun i ↦ B i ∩ A) =
          alternatingSum (fun _ ↦ (1 : ℝ)) (A₀ ∩ A) (fun i ↦ B i ∩ A) :=
        alternatingSum_congr fun _ ↦ hitIndicator_of_nonempty ⟨x, Or.inl ⟨hx₀, hxA⟩, hxA⟩
      rw [h1, alternatingSum_const hk]

/-- Every principal hit indicator `hitIndicator A` is $k$-alternating on `ℬ` for `k ≥ 1`. -/
theorem isKAlternatingOn_hitIndicator (ℬ : Set (Set α)) {k : ℕ} (hk : 1 ≤ k) (A : Set α) :
    IsKAlternatingOn ℬ k (hitIndicator A) := by
  refine ⟨hitIndicator_empty_right A, fun A₀ _ B _ ↦ ?_⟩
  rw [alternatingSum_hitIndicator hk]; split_ifs <;> norm_num

/-- Every principal hit indicator `hitIndicator A` is $\infty$-alternating on every family `ℬ`. -/
theorem isInfAlternatingOn_hitIndicator (ℬ : Set (Set α)) (A : Set α) :
    IsInfAlternatingOn ℬ (hitIndicator A) :=
  ⟨hitIndicator_empty_right A, fun _ hk ↦ isKAlternatingOn_hitIndicator ℬ hk A⟩

/-- Choquet expansion coefficient $c_\varphi(A)$ of `φ : Set α → ℝ` on `[Fintype α]`. -/
noncomputable def choquetCoeff [Fintype α] (φ : Set α → ℝ) (A : Finset α) : ℝ :=
  by classical exact if A = ∅ then 0
    else ∑ Y : Finset α with A ∪ Y = Finset.univ, (- (-1 : ℝ) ^ (A ∩ Y).card) * φ (Y : Set α)

/-- Definitional unfolding of `MeasureTheory.choquetCoeff`. -/
theorem choquetCoeff_def [Fintype α] (φ : Set α → ℝ) (A : Finset α) :
    choquetCoeff φ A =
      (by classical exact if A = ∅ then 0
        else ∑ Y : Finset α with A ∪ Y = Finset.univ,
          (- (-1 : ℝ) ^ (A ∩ Y).card) * φ (Y : Set α)) := by rfl

/-- `choquetCoeff` vanishes at `∅`. -/
@[simp] theorem choquetCoeff_empty [Fintype α] (φ : Set α → ℝ) : choquetCoeff φ ∅ = 0 := by
  simp [choquetCoeff_def]
/-- Linearity of `MeasureTheory.choquetCoeff` under addition. -/
theorem choquetCoeff_add [Fintype α] (φ ψ : Set α → ℝ) (A : Finset α) :
    choquetCoeff (φ + ψ) A = choquetCoeff φ A + choquetCoeff ψ A := by
  classical
  simp only [choquetCoeff_def]; split_ifs <;> simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Linearity of `MeasureTheory.choquetCoeff` under scalar multiplication. -/
theorem choquetCoeff_smul [Fintype α] (c : ℝ) (φ : Set α → ℝ) (A : Finset α) :
    choquetCoeff (c • φ) A = c * choquetCoeff φ A := by
  classical
  simp only [choquetCoeff_def]; split_ifs
  · simp
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Linearity of `MeasureTheory.choquetCoeff` over finite sums. -/
theorem choquetCoeff_sum [Fintype α] {ι : Type*} (s : Finset ι) (f : ι → Set α → ℝ) (A : Finset α) :
    choquetCoeff (fun X ↦ ∑ i ∈ s, f i X) A = ∑ i ∈ s, choquetCoeff (f i) A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [choquetCoeff_def, Finset.sum_empty, mul_zero]; split_ifs <;> simp
  | insert a s has ih =>
    have hfun : (fun X ↦ ∑ i ∈ insert a s, f i X) = f a + fun X ↦ ∑ i ∈ s, f i X := by
      ext X; simp [Finset.sum_insert has]
    rw [hfun, choquetCoeff_add, ih, Finset.sum_insert has]

/-- When `φ ∅ = 0` and `A` is nonempty, `choquetCoeff φ A` restricts to nonempty `Y`. -/
theorem choquetCoeff_eq_sum_nonempty [Fintype α] {φ : Set α → ℝ} (h0 : φ ∅ = 0)
    {A : Finset α} (hA : A.Nonempty) :
    choquetCoeff φ A =
      (by classical exact ∑ Y : Finset α with A ∪ Y = Finset.univ ∧ Y.Nonempty,
        (- (-1 : ℝ) ^ (A ∩ Y).card) * φ (Y : Set α)) := by
  classical
  rw [choquetCoeff_def]; simp only [hA.ne_empty, ↓reduceIte]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun Y : Finset α ↦ A ∪ Y = Finset.univ)
    (fun Y : Finset α ↦ Y.Nonempty) (fun Y ↦ (- (-1 : ℝ) ^ (A ∩ Y).card) * φ (Y : Set α))
  have hz : ∑ Y ∈ (Finset.univ.filter fun Y : Finset α ↦ A ∪ Y = Finset.univ).filter
      (fun Y : Finset α ↦ ¬ Y.Nonempty), (- (-1 : ℝ) ^ (A ∩ Y).card) * φ (Y : Set α) = 0 :=
    Finset.sum_eq_zero fun Y hY ↦ by
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hY
      rw [hY.2, Finset.coe_empty, h0, mul_zero]
  rw [hz, add_zero, Finset.filter_filter] at hsplit; exact hsplit.symm

/-- For nonempty `A : Finset α` and enumeration `e : Fin k ≃ A`, `choquetCoeff φ A` equals
`- alternatingSum φ ((A : Set α)ᶜ) (fun i ↦ {(e i : α)})`. -/
theorem choquetCoeff_eq_neg_alternatingSum [Fintype α] (φ : Set α → ℝ) {A : Finset α}
    (hA : A.Nonempty) {k : ℕ} (e : Fin k ≃ A) :
    choquetCoeff φ A = -alternatingSum φ ((A : Set α)ᶜ) (fun i ↦ {(e i : α)}) := by
  classical
  rw [choquetCoeff_def]; simp only [hA.ne_empty, ↓reduceIte]
  rw [alternatingSum_def, ← Finset.sum_neg_distrib]
  let emb : Fin k ↪ α := ⟨fun i ↦ (e i).val, fun i j hij ↦ e.injective (Subtype.ext hij)⟩
  let f : Finset (Fin k) → Finset α := fun K ↦ Aᶜ ∪ K.map emb
  have hf_mem : ∀ K, f K ∈ Finset.univ.filter (fun Y ↦ A ∪ Y = Finset.univ) := fun K ↦ by
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]; ext x; simp; tauto
  symm; refine Finset.sum_bij (fun K _ ↦ f K) (fun K _ ↦ hf_mem K) ?_ ?_ ?_
  · intro K₁ _ K₂ _ heq; ext i
    have hmem : emb i ∈ f K₁ ↔ emb i ∈ f K₂ := by rw [heq]
    have hnot : emb i ∉ Aᶜ := Finset.notMem_compl.mpr (e i).property
    simpa only [f, Finset.mem_union, hnot, false_or, Finset.mem_map,
      emb.injective.eq_iff, exists_eq_right] using hmem
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    refine ⟨Finset.univ.filter fun i : Fin k ↦ (e i : α) ∈ Y, Finset.mem_univ _, ?_⟩
    ext x
    simp only [f, Finset.mem_union, Finset.mem_compl, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hxA : x ∈ A
    · simp only [hxA, not_true_eq_false, false_or]
      refine ⟨fun ⟨i, hiY, hix⟩ ↦ ?_, fun hxY ↦ ⟨e.symm ⟨x, hxA⟩, by simp [hxY], ?_⟩⟩
      · change (e i : α) = x at hix; exact hix ▸ hiY
      · change (e (e.symm ⟨x, hxA⟩) : α) = x; simp
    · have hxY : x ∈ Y := by simpa [hxA] using (hY.symm ▸ Finset.mem_univ x : x ∈ A ∪ Y)
      simp [hxA, hxY]
  · intro K _
    have hinter : A ∩ f K = K.map emb := by
      ext x; simp only [f, Finset.mem_inter, Finset.mem_union, Finset.mem_compl, Finset.mem_map]
      exact ⟨fun ⟨hxA, h⟩ ↦ h.elim (fun hxAc ↦ False.elim (hxAc hxA)) id,
        fun ⟨i, hi, hix⟩ ↦ ⟨hix ▸ (e i).property, Or.inr ⟨i, hi, hix⟩⟩⟩
    have hset : ((f K : Finset α) : Set α) = (A : Set α)ᶜ ∪ ⋃ i ∈ K, {(e i : α)} := by
      ext x
      simp only [f, Finset.coe_union, Finset.coe_compl, Set.mem_union, Set.mem_compl_iff,
        Finset.mem_coe, Finset.mem_map, Set.mem_iUnion, Set.mem_singleton_iff]
      exact or_congr_right ⟨fun ⟨i, hi, hix⟩ ↦ ⟨i, hi, hix.symm⟩,
        fun ⟨i, hi, hix⟩ ↦ ⟨i, hi, hix.symm⟩⟩
    rw [show (A ∩ f K).card = K.card by rw [hinter, Finset.card_map], hset, neg_mul]

/-- Every $\infty$-alternating function on `[Fintype α]` has nonnegative Choquet coefficients. -/
theorem IsInfAlternatingOn.choquetCoeff_nonneg [Fintype α] {φ : Set α → ℝ}
    (h : IsInfAlternatingOn Set.univ φ) (A : Finset α) : 0 ≤ choquetCoeff φ A := by
  classical
  by_cases hA : A = ∅
  · subst hA; simp
  · have hne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
    rw [choquetCoeff_eq_neg_alternatingSum φ hne (Fintype.equivFin A).symm, neg_nonneg]
    exact (h.isKAlternatingOn (Fintype.card_pos_iff.mpr hne.coe_sort)).2
      (Set.mem_univ _) _ (fun _ ↦ Set.mem_univ _)

/-- Kronecker-delta duality between `choquetCoeff` and `hitIndicator` on nonempty finsets. -/
theorem choquetCoeff_hitIndicator [Fintype α] {A B : Finset α}
    (hA : A.Nonempty) (_hB : B.Nonempty) :
    choquetCoeff (hitIndicator (B : Set α)) A = (by classical exact if B = A then 1 else 0) := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  rw [choquetCoeff_eq_neg_alternatingSum _ hA e,
    alternatingSum_hitIndicator (Fintype.card_pos_iff.mpr hA.coe_sort)]
  have hcond : (Disjoint ((A : Set α)ᶜ) (B : Set α) ∧
      ∀ i : Fin (Fintype.card A), ({(e i : α)} ∩ (B : Set α)).Nonempty) ↔ B = A := by
    refine ⟨fun ⟨hdj, hall⟩ ↦ Finset.Subset.antisymm
      (Finset.coe_subset.mp (Set.disjoint_compl_left_iff_subset.mp hdj)) fun x hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy1, hy2⟩ := hall (e.symm ⟨x, hx⟩)
      simp only [Equiv.apply_symm_apply, Set.mem_singleton_iff] at hy1
      subst hy1; exact Finset.mem_coe.mp hy2
    · rintro rfl
      exact ⟨disjoint_compl_left, fun i ↦ ⟨(e i : α), rfl, Finset.mem_coe.mpr (e i).property⟩⟩
  simp only [hcond]; split_ifs <;> norm_num

private lemma choquet_inner_sum_eq [Fintype α] [DecidableEq α] (X₀ Y : Finset α) (hY0 : Y ≠ ∅) :
    (∑ A : Finset α with A ∪ Y = Finset.univ ∧ (A ∩ X₀).Nonempty,
      (- (-1 : ℝ) ^ (A ∩ Y).card)) = if Y = X₀ then 1 else 0 := by
  have hbij : (∑ A : Finset α with A ∪ Y = Finset.univ ∧ (A ∩ X₀).Nonempty,
      (- (-1 : ℝ) ^ (A ∩ Y).card)) =
      ∑ S ∈ Y.powerset with ((Yᶜ ∪ S) ∩ X₀).Nonempty, (- (-1 : ℝ) ^ S.card) := by
    symm; refine Finset.sum_bij (fun S _ ↦ Yᶜ ∪ S) ?_ ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by ext x; simp; tauto, hS.2⟩
    · intro S₁ hS₁ S₂ hS₂ heq; simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂; ext x
      by_cases hxY : x ∈ Y
      · simpa [hxY] using (show x ∈ Yᶜ ∪ S₁ ↔ x ∈ Yᶜ ∪ S₂ by rw [heq])
      · exact ⟨fun h ↦ False.elim (hxY (hS₁.1 h)), fun h ↦ False.elim (hxY (hS₂.1 h))⟩
    · intro A hA; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hYA : Yᶜ ∪ (A ∩ Y) = A := by
        ext x; by_cases hxY : x ∈ Y
        · simp [hxY]
        · simp [hxY, show x ∈ A by simpa [hxY] using (hA.1.symm ▸ Finset.mem_univ x : x ∈ A ∪ Y)]
      exact ⟨A ∩ Y, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hYA.symm ▸ hA.2⟩, hYA⟩
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hinter : (Yᶜ ∪ S) ∩ Y = S := by
        ext x; by_cases hxY : x ∈ Y
        · simp [hxY]
        · simp [hxY, show x ∉ S from fun h ↦ hxY (hS.1 h)]
      rw [hinter]
  rw [hbij]
  have htot : ∑ S ∈ Y.powerset, (- (-1 : ℝ) ^ S.card) = 0 := by
    rw [Finset.sum_neg_distrib, sum_powerset_neg_one_pow]; simp [hY0]
  have hpart := Finset.sum_filter_add_sum_filter_not Y.powerset
    (fun S : Finset α ↦ ((Yᶜ ∪ S) ∩ X₀).Nonempty) (fun S ↦ (- (-1 : ℝ) ^ S.card))
  have hcomp : ∑ S ∈ Y.powerset with ¬ ((Yᶜ ∪ S) ∩ X₀).Nonempty,
      (-1 : ℝ) ^ S.card = if Y = X₀ then 1 else 0 := by
    by_cases hsub : X₀ ⊆ Y
    · have hfilt : (Y.powerset.filter fun S : Finset α ↦ ¬ ((Yᶜ ∪ S) ∩ X₀).Nonempty) =
          (Y \ X₀).powerset := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty]
        refine ⟨fun ⟨hSY, hemp⟩ x hxS ↦ Finset.mem_sdiff.mpr ⟨hSY hxS, fun hxX ↦
          Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxS,
            hxX⟩)⟩, fun hSd ↦ ⟨hSd.trans Finset.sdiff_subset, ?_⟩⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl, Finset.notMem_empty,
          iff_false, not_and]
        rintro (hxYc | hxS) hxX
        · exact hxYc (hsub hxX)
        · exact (Finset.mem_sdiff.mp (hSd hxS)).2 hxX
      rw [hfilt, sum_powerset_neg_one_pow]
      have heq : Y \ X₀ = ∅ ↔ Y = X₀ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun hYX ↦ Finset.Subset.antisymm hYX hsub, fun h ↦ h ▸ Finset.Subset.refl _⟩
      by_cases hYX : Y = X₀ <;> simp [heq, hYX]
    · simp only [show Y ≠ X₀ from fun h ↦ hsub (h ▸ Finset.Subset.refl _), ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hS
      exfalso; refine hsub fun x hxX ↦ ?_; by_contra hxY
      exact Finset.notMem_empty x
        (hS.2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_compl.mpr hxY), hxX⟩)
  have hcomp_neg : ∑ S ∈ Y.powerset with ¬ ((Yᶜ ∪ S) ∩ X₀).Nonempty,
      (- (-1 : ℝ) ^ S.card) = - if Y = X₀ then 1 else 0 := by rw [Finset.sum_neg_distrib, hcomp]
  linarith

/-- Every `φ : Set α → ℝ` with `φ ∅ = 0` on `[Fintype α]` expands in principal hit indicators. -/
theorem sum_choquetCoeff_hitIndicator [Fintype α] {φ : Set α → ℝ} (h0 : φ ∅ = 0) (X : Set α) :
    (by classical exact
      ∑ A ∈ Finset.univ.erase ∅, choquetCoeff φ A * hitIndicator (A : Set α) X) = φ X := by
  classical
  let X₀ : Finset α := X.toFinset
  have hX₀ : (X₀ : Set α) = X := Set.coe_toFinset X
  have hlhs : ∑ A ∈ Finset.univ.erase ∅, choquetCoeff φ A * hitIndicator (A : Set α) X =
      ∑ A : Finset α, choquetCoeff φ A * (if (A ∩ X₀).Nonempty then (1 : ℝ) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset α))]
    simp only [choquetCoeff_empty, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun A _ ↦ congrArg (choquetCoeff φ A * ·) ?_
    have hiff : ((X ∩ (A : Set α)).Nonempty) ↔ (A ∩ X₀).Nonempty := by
      rw [← hX₀, ← Finset.coe_inter, Finset.coe_nonempty, Finset.inter_comm]
    simp only [hitIndicator_def, hiff]
  have hexpand : ∑ A : Finset α, choquetCoeff φ A * (if (A ∩ X₀).Nonempty then (1 : ℝ) else 0) =
      ∑ Y : Finset α, (∑ A : Finset α with A ∪ Y = Finset.univ ∧ (A ∩ X₀).Nonempty,
        (- (-1 : ℝ) ^ (A ∩ Y).card)) * φ (Y : Set α) := by
    trans ∑ A : Finset α, ∑ Y : Finset α, (if A ∪ Y = Finset.univ ∧ (A ∩ X₀).Nonempty then
        (- (-1 : ℝ) ^ (A ∩ Y).card) * φ (Y : Set α) else 0)
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hAX : (A ∩ X₀).Nonempty
      · have hAne : A ≠ ∅ := fun h ↦ by simp [h] at hAX
        simp only [hAX, ↓reduceIte, mul_one, choquetCoeff_def, hAne, and_true, Finset.sum_filter]
      · simp [hAX]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_filter]
  have hsum_eq : ∑ Y : Finset α, (∑ A : Finset α with A ∪ Y = Finset.univ ∧ (A ∩ X₀).Nonempty,
      (- (-1 : ℝ) ^ (A ∩ Y).card)) * φ (Y : Set α) =
      ∑ Y : Finset α, if Y = X₀ then φ (Y : Set α) else 0 := by
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hY0 : Y = ∅
    · subst hY0; simp [h0]
    · rw [choquet_inner_sum_eq X₀ Y hY0]; split_ifs <;> simp
  rw [hlhs, hexpand, hsum_eq, Finset.sum_ite_eq' Finset.univ X₀ (fun Y ↦ φ (Y : Set α))]
  simp [hX₀]

/-- Uniqueness of coefficients in the principal hit-indicator basis on `[Fintype α]`. -/
theorem eq_choquetCoeff_of_sum_hitIndicator [Fintype α] {φ : Set α → ℝ} {c : Finset α → ℝ}
    (hrep : ∀ X : Set α, φ X =
      (by classical exact ∑ B ∈ Finset.univ.erase ∅, c B * hitIndicator (B : Set α) X))
    {A : Finset α} (hA : A.Nonempty) : c A = choquetCoeff φ A := by
  classical
  have hφ : φ = fun X ↦ ∑ B ∈ Finset.univ.erase ∅, (c B • hitIndicator (B : Set α)) X := by
    ext X; simpa [smul_eq_mul] using hrep X
  rw [hφ, choquetCoeff_sum]
  have hmemA : A ∈ Finset.univ.erase ∅ := Finset.mem_erase.mpr ⟨hA.ne_empty, Finset.mem_univ A⟩
  rw [← Finset.add_sum_erase _ _ hmemA]
  have hdiag : choquetCoeff (c A • hitIndicator (A : Set α)) A = c A := by
    rw [choquetCoeff_smul, choquetCoeff_hitIndicator hA hA]; simp
  have hoff : ∑ B ∈ (Finset.univ.erase ∅).erase A,
      choquetCoeff (c B • hitIndicator (B : Set α)) A = 0 := Finset.sum_eq_zero fun B hB ↦ by
    have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
    have hBne := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hB).2).1
    rw [choquetCoeff_smul, choquetCoeff_hitIndicator hA hBne]; simp [hBA]
  rw [hdiag, hoff, add_zero]

/-- **Choquet's Finite Representation Theorem**: on `[Fintype α]`, `φ` is $\infty$-alternating on
`Set.univ` iff it has a unique nonnegative hit-indicator expansion with `c ∅ = 0`. -/
theorem isInfAlternatingOn_univ_iff_existsUnique_hitIndicator [Fintype α] (φ : Set α → ℝ) :
    IsInfAlternatingOn Set.univ φ ↔ ∃! c : Finset α → ℝ, c ∅ = 0 ∧ (∀ A, 0 ≤ c A) ∧
      ∀ X : Set α, φ X =
        (by classical exact ∑ A ∈ Finset.univ.erase ∅, c A * hitIndicator (A : Set α) X) := by
  classical
  refine ⟨fun hφ ↦ ⟨choquetCoeff φ, ⟨choquetCoeff_empty φ, hφ.choquetCoeff_nonneg,
    fun X ↦ (sum_choquetCoeff_hitIndicator hφ.1 X).symm⟩, fun c ⟨hc0, _, hrep⟩ ↦ ?_⟩,
    fun ⟨c, ⟨_, hc_nn, hrep⟩, _⟩ ↦ ?_⟩
  · ext A; by_cases hA : A = ∅
    · subst hA; rw [hc0, choquetCoeff_empty]
    · exact eq_choquetCoeff_of_sum_hitIndicator hrep (Finset.ne_empty_iff_nonempty.mp hA)
  · rw [funext hrep]
    exact isInfAlternatingOn_sum _ c (fun A _ ↦ hc_nn A) _
      fun A _ ↦ isInfAlternatingOn_hitIndicator Set.univ (A : Set α)

/-- **Choquet's Extreme-Ray Characterization**: on `[Finite α]`, a normalized (`φ Set.univ = 1`)
$\infty$-alternating function is extremal iff `φ = hitIndicator A` for some nonempty `A`. -/
theorem isExtreme_isInfAlternatingOn_univ_iff [Finite α] {φ : Set α → ℝ}
    (hφ : IsInfAlternatingOn Set.univ φ) (huniv : φ Set.univ = 1) :
    (∀ ψ₁ ψ₂ : Set α → ℝ, IsInfAlternatingOn Set.univ ψ₁ → IsInfAlternatingOn Set.univ ψ₂ →
      φ = ψ₁ + ψ₂ → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ψ₁ = c₁ • φ ∧ ψ₂ = c₂ • φ) ↔
      ∃ A : Set α, A.Nonempty ∧ φ = hitIndicator A := by
  classical
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro hext
    have hsum1 : ∑ B ∈ Finset.univ.erase ∅, choquetCoeff φ B = 1 := by
      have h := (sum_choquetCoeff_hitIndicator hφ.1 Set.univ).trans huniv
      rwa [Finset.sum_congr rfl fun B hB ↦ by
        have hne : (B : Set α).Nonempty :=
          Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hB).1)
        rw [hitIndicator_univ_of_nonempty hne, mul_one]] at h
    have hex_pos : ∃ A₀ ∈ Finset.univ.erase ∅, 0 < choquetCoeff φ A₀ := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_eq_zero fun B hB ↦ le_antisymm (hall B hB) (hφ.choquetCoeff_nonneg B)]
    obtain ⟨A₀, hA₀_mem, hA₀_pos⟩ := hex_pos
    let ψ₁ : Set α → ℝ := choquetCoeff φ A₀ • hitIndicator (A₀ : Set α)
    let ψ₂ : Set α → ℝ := fun X ↦
      ∑ B ∈ (Finset.univ.erase ∅).erase A₀, choquetCoeff φ B * hitIndicator (B : Set α) X
    have hψ₁ : IsInfAlternatingOn Set.univ ψ₁ :=
      (isInfAlternatingOn_hitIndicator Set.univ (A₀ : Set α)).smul hA₀_pos.le
    have hψ₂ : IsInfAlternatingOn Set.univ ψ₂ :=
      isInfAlternatingOn_sum _ (choquetCoeff φ) (fun B _ ↦ hφ.choquetCoeff_nonneg B) _
        fun B _ ↦ isInfAlternatingOn_hitIndicator Set.univ (B : Set α)
    have hsplit : φ = ψ₁ + ψ₂ := by
      ext X; rw [← sum_choquetCoeff_hitIndicator hφ.1 X, ← Finset.add_sum_erase _ _ hA₀_mem]
      simp [ψ₁, ψ₂, smul_eq_mul]
    obtain ⟨c₁, _, _, _, h1, _⟩ := hext ψ₁ ψ₂ hψ₁ hψ₂ hsplit
    have hA₀_ne : (A₀ : Set α).Nonempty :=
      Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hA₀_mem).1)
    have hc₁ : c₁ = choquetCoeff φ A₀ := by
      have hv := congrFun h1 Set.univ
      simp only [ψ₁, Pi.smul_apply, smul_eq_mul, hitIndicator_univ_of_nonempty hA₀_ne,
        huniv, mul_one] at hv
      exact hv.symm
    refine ⟨(A₀ : Set α), hA₀_ne, ?_⟩
    ext X; have hv := congrFun h1 X; simp only [ψ₁, Pi.smul_apply, smul_eq_mul, hc₁] at hv
    exact mul_left_cancel₀ hA₀_pos.ne' hv.symm
  · rintro ⟨A, hA_ne, rfl⟩ ψ₁ ψ₂ hψ₁ hψ₂ hsplit
    let A₀ : Finset α := A.toFinset
    have hA₀_coe : (A₀ : Set α) = A := Set.coe_toFinset A
    have hA₀_ne : A₀.Nonempty := Finset.coe_nonempty.mp (hA₀_coe.symm ▸ hA_ne)
    have hA₀_mem : A₀ ∈ Finset.univ.erase ∅ :=
      Finset.mem_erase.mpr ⟨hA₀_ne.ne_empty, Finset.mem_univ A₀⟩
    have hoff : ∀ B ∈ (Finset.univ.erase ∅).erase A₀,
        choquetCoeff ψ₁ B = 0 ∧ choquetCoeff ψ₂ B = 0 := fun B hB ↦ by
      have hBA : A₀ ≠ B := fun h ↦ (Finset.mem_erase.mp hB).1 h.symm
      have hB_ne := Finset.ne_empty_iff_nonempty.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hB).2).1
      have hsumB : choquetCoeff ψ₁ B + choquetCoeff ψ₂ B = 0 := by
        rw [← choquetCoeff_add, ← hsplit, ← hA₀_coe, choquetCoeff_hitIndicator hB_ne hA₀_ne]
        simp [hBA]
      exact ⟨by linarith [hψ₁.choquetCoeff_nonneg B, hψ₂.choquetCoeff_nonneg B],
        by linarith [hψ₁.choquetCoeff_nonneg B, hψ₂.choquetCoeff_nonneg B]⟩
    have heq_ray : ∀ ψ : Set α → ℝ, ψ ∅ = 0 →
        (∀ B ∈ (Finset.univ.erase ∅).erase A₀, choquetCoeff ψ B = 0) →
        ψ = choquetCoeff ψ A₀ • hitIndicator A := fun ψ hψ0 hz ↦ by
      ext X; rw [← sum_choquetCoeff_hitIndicator hψ0 X, ← Finset.add_sum_erase _ _ hA₀_mem]
      rw [Finset.sum_eq_zero fun B hB ↦ by rw [hz B hB, zero_mul], add_zero, hA₀_coe]
      simp [smul_eq_mul]
    exact ⟨choquetCoeff ψ₁ A₀, hψ₁.choquetCoeff_nonneg A₀,
      choquetCoeff ψ₂ A₀, hψ₂.choquetCoeff_nonneg A₀,
      heq_ray ψ₁ hψ₁.1 fun B hB ↦ (hoff B hB).1, heq_ray ψ₂ hψ₂.1 fun B hB ↦ (hoff B hB).2⟩

/-- Non-degenerate separation witnesses across the alternating hierarchy:
1. `hitIndicator ({0, 1} : Set (Fin 4))` is $\infty$-alternating yet not a charge;
2. a set function on `Fin 3` that is $2$-alternating yet not weakly $3$-alternating;
3. `singleEdgeCutNat` is weakly $2$-alternating yet not $2$-alternating. -/
theorem alternating_hierarchy_separation_witness :
    (IsInfAlternatingOn Set.univ (hitIndicator ({0, 1} : Set (Fin 4))) ∧
      ¬ IsChargeOn Set.univ (hitIndicator ({0, 1} : Set (Fin 4)))) ∧
    (∃ ψ : Set (Fin 3) → ℝ, IsKAlternatingOn Set.univ 2 ψ ∧
      ¬ IsWeaklyKAlternatingOn Set.univ 3 ψ) ∧
    (IsWeaklyKAlternatingOn Set.univ 2 singleEdgeCutNat ∧
      ¬ IsKAlternatingOn Set.univ 2 singleEdgeCutNat) := by
  classical
  refine ⟨⟨isInfAlternatingOn_hitIndicator Set.univ _, fun hchg ↦ ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · have heq := hchg.disjoint_union (Set.mem_univ ({0} : Set (Fin 4))) (Set.mem_univ {1}) (by simp)
    rw [hitIndicator_of_nonempty ⟨0, by simp⟩, hitIndicator_of_nonempty ⟨0, by simp⟩,
      hitIndicator_of_nonempty ⟨1, by simp⟩] at heq
    norm_num at heq
  · let ψ : Set (Fin 3) → ℝ :=
      hitIndicator {0, 1} + hitIndicator {0, 2} + hitIndicator {1, 2} - hitIndicator Set.univ
    have hpair (a b : Fin 3) (X : Set (Fin 3)) : (X ∩ {a, b}).Nonempty ↔ a ∈ X ∨ b ∈ X :=
      ⟨fun ⟨x, hxX, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hxX],
        fun h ↦ h.elim (⟨a, ·, by simp⟩) (⟨b, ·, by simp⟩)⟩
    have hψ_eval : ∀ X : Set (Fin 3), ψ X =
        (if (0 : Fin 3) ∈ X ∨ 1 ∈ X then 1 else 0) + (if (0 : Fin 3) ∈ X ∨ 2 ∈ X then 1 else 0) +
        (if (1 : Fin 3) ∈ X ∨ 2 ∈ X then 1 else 0) -
        (if (0 : Fin 3) ∈ X ∨ 1 ∈ X ∨ 2 ∈ X then 1 else 0) := fun X ↦ by
      have huniv : (X ∩ Set.univ).Nonempty ↔ (0 : Fin 3) ∈ X ∨ 1 ∈ X ∨ 2 ∈ X := by
        simp only [Set.inter_univ, Set.Nonempty]
        exact ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp_all,
          fun h ↦ h.elim (⟨0, ·⟩) fun h' ↦ h'.elim (⟨1, ·⟩) (⟨2, ·⟩)⟩
      simp only [ψ, Pi.sub_apply, Pi.add_apply, hitIndicator_def, hpair, huniv]
    refine ⟨ψ, (isKAlternatingOn_two_iff isSetAlgebra_univ ψ).mpr ⟨by simp [ψ], ?_, ?_⟩, ?_⟩
    · intro X _ Y _ hXY
      rcases X.eq_empty_or_nonempty with rfl | ⟨x, hxX⟩
      · simp only [ψ, Pi.sub_apply, Pi.add_apply, hitIndicator_empty_right, add_zero, sub_zero]
        rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hyY⟩
        · simp
        · rw [hitIndicator_of_nonempty (A := Set.univ) ⟨y, hyY, trivial⟩]
          fin_cases y
          · linarith [hitIndicator_of_nonempty (A := ({0, 1} : Set (Fin 3))) ⟨0, hyY, by simp⟩,
              hitIndicator_of_nonempty (A := ({0, 2} : Set (Fin 3))) ⟨0, hyY, by simp⟩,
              hitIndicator_nonneg ({1, 2} : Set (Fin 3)) Y]
          · linarith [hitIndicator_of_nonempty (A := ({0, 1} : Set (Fin 3))) ⟨1, hyY, by simp⟩,
              hitIndicator_of_nonempty (A := ({1, 2} : Set (Fin 3))) ⟨1, hyY, by simp⟩,
              hitIndicator_nonneg ({0, 2} : Set (Fin 3)) Y]
          · linarith [hitIndicator_of_nonempty (A := ({0, 2} : Set (Fin 3))) ⟨2, hyY, by simp⟩,
              hitIndicator_of_nonempty (A := ({1, 2} : Set (Fin 3))) ⟨2, hyY, by simp⟩,
              hitIndicator_nonneg ({0, 1} : Set (Fin 3)) Y]
      · simp only [ψ, Pi.sub_apply, Pi.add_apply,
          hitIndicator_of_nonempty (A := Set.univ) ⟨x, hxX, trivial⟩,
          hitIndicator_of_nonempty (A := Set.univ) ⟨x, hXY hxX, trivial⟩]
        linarith [monotone_hitIndicator ({0, 1} : Set (Fin 3)) hXY,
          monotone_hitIndicator ({0, 2} : Set (Fin 3)) hXY,
          monotone_hitIndicator ({1, 2} : Set (Fin 3)) hXY]
    · rw [isSubmodularOn_univ_iff_singleton_insert]
      intro X u hu v hv huv; rw [hψ_eval, hψ_eval, hψ_eval, hψ_eval]
      fin_cases u <;> fin_cases v <;> try exact False.elim (huv rfl)
      all_goals
        by_cases x0 : (0 : Fin 3) ∈ X <;> by_cases x1 : (1 : Fin 3) ∈ X <;>
          by_cases x2 : (2 : Fin 3) ∈ X <;>
          simp_all only [Set.mem_insert_iff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
            or_true, true_or, or_false, false_or, ↓reduceIte, not_true_eq_false] <;>
          norm_num
    · intro hw3
      let A : Fin 3 → Set (Fin 3) := ![{0}, {1}, {2}]
      have hdj : Pairwise (Disjoint on Fin.cons (∅ : Set (Fin 3)) A) :=
        pairwise_disjoint_cons_iff.mpr ⟨fun _ ↦ disjoint_bot_left,
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [A, Function.onFun]⟩
      have hle := hw3.2 (Set.mem_univ ∅) A (fun _ ↦ Set.mem_univ _) hdj
      have hk3 : 1 ≤ 3 := by decide
      rw [show ψ = hitIndicator {0, 1} + hitIndicator {0, 2} + hitIndicator {1, 2} -
          hitIndicator Set.univ from rfl, alternatingSum_sub, alternatingSum_add,
        alternatingSum_add, alternatingSum_hitIndicator hk3, alternatingSum_hitIndicator hk3,
        alternatingSum_hitIndicator hk3, alternatingSum_hitIndicator hk3] at hle
      have hn (a b i : Fin 3) (hnot : i ∉ ({a, b} : Set (Fin 3))) :
          ¬ (Disjoint (∅ : Set (Fin 3)) {a, b} ∧ ∀ j, (A j ∩ {a, b}).Nonempty) :=
        fun ⟨_, h⟩ ↦ by obtain ⟨x, hx1, hx2⟩ := h i; fin_cases i <;> simp_all [A]
      have yuniv : Disjoint (∅ : Set (Fin 3)) Set.univ ∧ ∀ i, (A i ∩ Set.univ).Nonempty :=
        ⟨disjoint_bot_left, fun i ↦ by fin_cases i <;> simp [A]⟩
      simp only [hn 0 1 2 (by simp), hn 0 2 1 (by simp), hn 1 2 0 (by simp), yuniv,
        ↓reduceIte] at hle
      norm_num at hle
  · exact (isWeaklyKAlternatingOn_two_iff isSetAlgebra_univ _).mpr
      ⟨singleEdgeCutNat_empty, singleEdgeCutNat_witness.2.2.1⟩
  · intro hk2
    rw [isKAlternatingOn_two_iff isSetAlgebra_univ] at hk2
    exact singleEdgeCutNat_witness.2.2.2.2.1 hk2.2.1

end ChoquetFinite

end MeasureTheory
