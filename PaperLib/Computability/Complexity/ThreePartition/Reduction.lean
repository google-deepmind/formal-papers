module
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.ThreePartition.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Garey–Johnson Reduction from Exact Cover by 3-Sets (X3C) to 3-Partition

Formalizes the polynomial-weight Garey–Johnson reduction
`Computability.exactThreeCoverToThreePartition` from Exact Cover by 3-Sets
(`Computability.ExactThreeCoverInstance`) to 3-Partition (`Computability.ThreePartitionInstance`),
using 5-digit zero-carry signed base-$W$ weights and an alternating $4$-cycle gadget per candidate
triple.

## Main declarations

- **Element degree & reduction**: `Computability.x3cElemDeg`, `Computability.x3cScale`,
  `Computability.x3cRadix`, `Computability.x3cShift`, `Computability.x3cRho`,
  `Computability.x3cItemS1`, `Computability.x3cItemS0`, `Computability.x3cItemE1`,
  `Computability.x3cItemE0`, `Computability.x3cItemL`, `Computability.x3cItemR`,
  `Computability.x3cCoreItems`, `Computability.x3cCoreInstance`,
  `Computability.x3cIsYesTrivial`, `Computability.x3cIsCoreRegime`,
  `Computability.exactThreeCoverToThreePartition`,
  `Computability.encodeUnaryThreePartition_x3cCoreInstance`.
- **Permutation invariance & base-$W$ uniqueness**:
  `Computability.ThreePartitionInstance.IsWellFormed.of_perm`,
  `Computability.ThreePartitionInstance.HasThreePartition.of_perm`,
  `Computability.zero_carry_baseW_five`.
- **Well-formedness & equisatisfiability**:
  `Computability.exactThreeCoverToThreePartition_isWellFormed`,
  `Computability.exactThreeCoverToThreePartition_mem_iff`,
  `Computability.exactThreeCoverToThreePartition_mem_canonical_iff`.
## References
* Keramat Hasani, Frank Werner, *Parallel Machine Scheduling with a Singler Server
  and Loading-Unloading Operations*, arXiv:2608.12087 (2026) (CC BY 4.0). -/

@[expose] public section

namespace Computability

/-! ### Section 1: Permutation Invariance and Equivalence Transport for 3-Partition -/

private lemma exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂[e i] = l₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁' l₂' _ ih =>
    rcases ih with ⟨e, he⟩
    exact ⟨⟨Fin.cases 0 fun i ↦ (e i).succ, Fin.cases 0 fun j ↦ (e.symm j).succ,
      Fin.cases rfl fun i ↦ by simp, Fin.cases rfl fun j ↦ by simp⟩,
      Fin.cases rfl fun i' ↦ by simpa using he i'⟩
  | @swap x y l =>
    let i₀ : Fin (l.length + 2) := ⟨0, by simp⟩; let i₁ : Fin (l.length + 2) := ⟨1, by simp⟩
    refine ⟨Equiv.swap i₀ i₁, fun i ↦ ?_⟩; rcases i with ⟨_ | _ | k, hk⟩
    · simp [i₀, i₁]
    · simp [i₀, i₁]
    · have hval : (Equiv.swap i₀ i₁ ⟨k + 2, hk⟩).val = k + 2 := congrArg Fin.val
        (Equiv.swap_apply_of_ne_of_ne (by simp [i₀, Fin.ext_iff]) (by simp [i₁, Fin.ext_iff]))
      simp [Fin.getElem_fin, hval]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩; rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

namespace ThreePartitionInstance

/-- Well-formedness of a `ThreePartitionInstance` is invariant under permutations of `items`. -/
theorem IsWellFormed.of_perm {I₁ I₂ : ThreePartitionInstance} (hI : I₁.IsWellFormed)
    (hm : I₁.numTriples = I₂.numTriples) (hB : I₁.bound = I₂.bound)
    (hperm : I₁.items.Perm I₂.items) : I₂.IsWellFormed :=
  ⟨hperm.length_eq.symm.trans (hI.1.trans (congrArg (3 * ·) hm)),
    fun a ha ↦ hB ▸ hI.2.1 a (hperm.mem_iff.mpr ha), by rw [← hperm.sum_eq, hI.2.2, hm, hB]⟩

/-- Existence of a 3-partition solution is invariant under permutations of `items`. -/
theorem HasThreePartition.of_perm {I₁ I₂ : ThreePartitionInstance} (hI : I₁.HasThreePartition)
    (hm : I₁.numTriples = I₂.numTriples) (hB : I₁.bound = I₂.bound)
    (hperm : I₁.items.Perm I₂.items) : I₂.HasThreePartition := by
  rcases exists_equiv_of_perm hperm with ⟨e, he⟩; rcases hI with ⟨g, hg⟩
  refine ⟨fun j ↦ Fin.cast hm (g (e.symm j)), fun k ↦ ?_⟩
  let k' : Fin I₁.numTriples := Fin.cast hm.symm k
  have hfib : Finset.univ.filter (fun j : Fin I₂.items.length ↦
      Fin.cast hm (g (e.symm j)) = k) =
      (Finset.univ.filter (fun i : Fin I₁.items.length ↦ g i = k')).map e.toEmbedding := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun hj ↦ ⟨e.symm j, Fin.ext (by simpa [k'] using congrArg Fin.val hj), by simp⟩,
      fun ⟨i, hi, hje⟩ ↦ hje ▸ Fin.ext (by simpa [k'] using congrArg Fin.val hi)⟩
  obtain ⟨hc, hs⟩ := hg k'; rw [hfib, Finset.card_map, Finset.sum_map]
  exact ⟨hc, by rw [← hB, ← hs]; exact Finset.sum_congr rfl fun i _ ↦ he i⟩

end ThreePartitionInstance

private lemma hasThreePartition_iff_of_equiv {I : ThreePartitionInstance} {κ : Type*} [Fintype κ]
    (e : κ ≃ Fin I.items.length) (w : κ → ℕ) (hw : ∀ x, I.items[(e x).val] = w x) :
    I.HasThreePartition ↔
      ∃ g : κ → Fin I.numTriples, ∀ j : Fin I.numTriples,
        (Finset.univ.filter fun x ↦ g x = j).card = 3 ∧
          ∑ x ∈ Finset.univ.filter fun x ↦ g x = j, w x = I.bound := by
  classical
  constructor
  · rintro ⟨g, hg⟩; refine ⟨fun x ↦ g (e x), fun j ↦ ?_⟩
    have hfib : Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j) =
        (Finset.univ.filter fun x : κ ↦ g (e x) = j).map e.toEmbedding := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun hi ↦ ⟨e.symm i, by simpa using hi, by simp⟩, fun ⟨x, hx, hxe⟩ ↦ hxe ▸ hx⟩
    obtain ⟨hc, hs⟩ := hg j; rw [hfib, Finset.card_map] at hc; rw [hfib, Finset.sum_map] at hs
    exact ⟨hc, by simpa [hw] using hs⟩
  · rintro ⟨g, hg⟩; refine ⟨fun i ↦ g (e.symm i), fun j ↦ ?_⟩
    have hfib : Finset.univ.filter (fun i : Fin I.items.length ↦ g (e.symm i) = j) =
        (Finset.univ.filter fun x : κ ↦ g x = j).map e.toEmbedding := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun hi ↦ ⟨e.symm i, hi, by simp⟩, fun ⟨x, hx, hxe⟩ ↦ by subst hxe; simpa using hx⟩
    obtain ⟨hc, hs⟩ := hg j; rw [hfib, Finset.card_map, Finset.sum_map]
    exact ⟨hc, by simpa [hw] using hs⟩

/-! ### Section 2: Zero-Carry Base-$W$ Uniqueness and X3C Element Degrees -/

private lemma eq_zero_of_add_mul_eq_zero {W a b : ℤ} (hW : 0 < W) (ha : |a| < W)
    (h : a + W * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have h2 : W ≤ |W * b| := by
      rw [abs_mul, abs_of_pos hW]; exact le_mul_of_one_le_right hW.le (Int.one_le_abs hb0)
    have h3 : |a| = |W * b| := by rw [show a = -(W * b) by linarith, abs_neg]
    linarith
  subst hb; simp only [mul_zero, add_zero] at h; exact ⟨h, rfl⟩

/-- Uniqueness of 5-digit signed base-$W$ zero representation when every digit satisfies
`|s j| < W`. -/
theorem zero_carry_baseW_five {W : ℤ} (hW : 0 < W) (s : Fin 5 → ℤ)
    (hbound : ∀ j : Fin 5, |s j| < W) (hsum : ∑ j : Fin 5, s j * W ^ j.val = 0) :
    ∀ j : Fin 5, s j = 0 := by
  have hpoly : s 0 + W * (s 1 + W * (s 2 + W * (s 3 + W * s 4))) = 0 := by
    simp [Fin.sum_univ_five] at hsum; linarith
  obtain ⟨hs0, h1⟩ := eq_zero_of_add_mul_eq_zero hW (hbound 0) hpoly
  obtain ⟨hs1, h2⟩ := eq_zero_of_add_mul_eq_zero hW (hbound 1) h1
  obtain ⟨hs2, h3⟩ := eq_zero_of_add_mul_eq_zero hW (hbound 2) h2
  obtain ⟨hs3, hs4⟩ := eq_zero_of_add_mul_eq_zero hW (hbound 3) h3
  intro j; fin_cases j <;> assumption

/-- Number of candidate triples in `J` containing universe element `u`. -/
def x3cElemDeg (J : ExactThreeCoverInstance) (u : ℕ) : ℕ :=
  ((List.range J.triples.length).filter fun k ↦
    decide (tripleA1 J k = u ∨ tripleA2 J k = u ∨ tripleA3 J k = u)).length

/-- Definitional unfolding of `Computability.x3cElemDeg`. -/
lemma x3cElemDeg_def (J : ExactThreeCoverInstance) (u : ℕ) :
    x3cElemDeg J u = ((List.range J.triples.length).filter fun k ↦
      decide (tripleA1 J k = u ∨ tripleA2 J k = u ∨ tripleA3 J k = u)).length := rfl

private lemma list_range_filter_length_eq_sum (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ k ∈ Finset.range n, if p k then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    simp only [List.filter_cons, List.filter_nil]; cases p n <;> simp

private lemma x3cElemDeg_eq_card_filter (J : ExactThreeCoverInstance) (u : ℕ) :
    x3cElemDeg J u = (Finset.univ.filter fun k : Fin J.triples.length ↦
      tripleA1 J k.val = u ∨ tripleA2 J k.val = u ∨ tripleA3 J k.val = u).card := by
  rw [x3cElemDeg_def, list_range_filter_length_eq_sum, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range]
  simp only [decide_eq_true_eq]

private lemma wellFormed_triple_coords_lt {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    {k : ℕ} (hk : k < J.triples.length) :
    tripleA1 J k < tripleA2 J k ∧ tripleA2 J k < tripleA3 J k ∧ tripleA3 J k < J.numElts := by
  have hw := hJ.2 (J.triples[k]'hk) (List.getElem_mem hk)
  rwa [tripleA1_of_lt hk, tripleA2_of_lt hk, tripleA3_of_lt hk]

/-- Double-counting identity summing `x3cElemDeg J u * f u` over all universe elements `u`. -/
lemma sum_x3cElemDeg_mul (J : ExactThreeCoverInstance) (hJ : J.IsWellFormed) (f : ℕ → ℤ) :
    ∑ u ∈ Finset.range J.numElts, (x3cElemDeg J u : ℤ) * f u =
      ∑ k ∈ Finset.range J.triples.length,
        (f (tripleA1 J k) + f (tripleA2 J k) + f (tripleA3 J k)) := by
  have hdeg : ∀ u, (x3cElemDeg J u : ℤ) * f u = ∑ k ∈ Finset.range J.triples.length,
      if tripleA1 J k = u ∨ tripleA2 J k = u ∨ tripleA3 J k = u then f u else 0 := fun u ↦ by
    rw [x3cElemDeg_def, list_range_filter_length_eq_sum]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : tripleA1 J k = u ∨ tripleA2 J k = u ∨ tripleA3 J k = u <;> simp [h]
  simp_rw [hdeg]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨h12, h23, h3n⟩ := wellFormed_triple_coords_lt hJ (Finset.mem_range.mp hk)
  have hsplit : (∑ u ∈ Finset.range J.numElts,
      if tripleA1 J k = u ∨ tripleA2 J k = u ∨ tripleA3 J k = u then f u else 0) =
      ∑ u ∈ ({tripleA1 J k, tripleA2 J k, tripleA3 J k} : Finset ℕ), f u := by
    rw [← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]; ring

/-- Total element-degree sum in a well-formed X3C instance equals `3 * J.triples.length`. -/
lemma sum_x3cElemDeg (J : ExactThreeCoverInstance) (hJ : J.IsWellFormed) :
    ∑ u ∈ Finset.range J.numElts, x3cElemDeg J u = 3 * J.triples.length := by
  have h := sum_x3cElemDeg_mul J hJ (fun _ ↦ (1 : ℤ))
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact Nat.cast_injective (by push_cast; linarith :
    ((∑ u ∈ Finset.range J.numElts, x3cElemDeg J u : ℕ) : ℤ) = ((3 * J.triples.length : ℕ) : ℤ))

/-- Degree-weighted `(u + 1)` identity used for digit `j = 1` of the reduction. -/
lemma sum_x3cElemDeg_succ_mul (J : ExactThreeCoverInstance) (hJ : J.IsWellFormed) :
    ∑ u ∈ Finset.range J.numElts, (x3cElemDeg J u : ℤ) * ((u : ℤ) + 1) =
      ∑ k ∈ Finset.range J.triples.length,
        (((tripleA1 J k : ℤ) + 1) + ((tripleA2 J k : ℤ) + 1) + ((tripleA3 J k : ℤ) + 1)) :=
  sum_x3cElemDeg_mul J hJ (fun u ↦ (u : ℤ) + 1)

private lemma triples_length_ge_of_exactCover {J : ExactThreeCoverInstance}
    (hJ : J.IsWellFormed) (hcov : J.HasExactCover) : J.numElts / 3 ≤ J.triples.length := by
  rcases hcov with ⟨C, hC⟩
  have hmul := hJ.card_cover_mul_three hC; have hsub := Finset.card_le_card hC.1
  have hcol : J.collection.card ≤ J.triples.length := by
    rw [ExactThreeCoverInstance.collection_def]; exact (List.toFinset_card_le _).trans (by simp)
  omega

private lemma one_le_x3cElemDeg_of_exactCover {J : ExactThreeCoverInstance}
    (hcov : J.HasExactCover) {u : ℕ} (hu : u < J.numElts) : 1 ≤ x3cElemDeg J u := by
  rcases hcov with ⟨C, hsub, huniq⟩; obtain ⟨S, ⟨hSC, huS⟩, _⟩ := huniq ⟨u, hu⟩
  rcases ExactThreeCoverInstance.mem_collection_iff.mp (hsub hSC) with ⟨tr, htr, rfl⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htr; rw [ExactThreeCoverTriple.mem_toFinset_iff] at huS
  have hk_hit : tripleA1 J k = u ∨ tripleA2 J k = u ∨ tripleA3 J k = u := by
    rw [tripleA1_of_lt hk, tripleA2_of_lt hk, tripleA3_of_lt hk]
    rcases huS with h | h | h <;> [exact Or.inl h.symm;
      exact Or.inr (Or.inl h.symm); exact Or.inr (Or.inr h.symm)]
  rw [x3cElemDeg_eq_card_filter]
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr
    ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_hit⟩⟩)

/-! ### Section 3: Garey–Johnson Core Parameters, Item Weights, and Boundary Regimes -/

/-- Index scale parameter `N := J.numElts + J.triples.length + 4`. -/
def x3cScale (J : ExactThreeCoverInstance) : ℕ := J.numElts + J.triples.length + 4

/-- Definitional unfolding of `Computability.x3cScale`. -/
lemma x3cScale_def (J : ExactThreeCoverInstance) :
    x3cScale J = J.numElts + J.triples.length + 4 := rfl

/-- Zero-carry base `W := 8 * N`. -/
def x3cRadix (J : ExactThreeCoverInstance) : ℕ := 8 * x3cScale J

/-- Definitional unfolding of `Computability.x3cRadix`. -/
lemma x3cRadix_def (J : ExactThreeCoverInstance) : x3cRadix J = 8 * x3cScale J := rfl

/-- Uniform weight shift `M := 4 * W ^ 5 + 1`. -/
def x3cShift (J : ExactThreeCoverInstance) : ℕ := 4 * x3cRadix J ^ 5 + 1

/-- Definitional unfolding of `Computability.x3cShift`. -/
lemma x3cShift_def (J : ExactThreeCoverInstance) : x3cShift J = 4 * x3cRadix J ^ 5 + 1 := rfl

/-- Cyclic 4-cycle offset `(ρ₀, ρ₁, ρ₂, ρ₃) = (0, 3, 2, 1)`. -/
def x3cRho (r : ℕ) : ℕ := if r = 0 then 0 else if r = 1 then 3 else if r = 2 then 2 else 1

/-- Definitional unfolding of `Computability.x3cRho`. -/
lemma x3cRho_def (r : ℕ) :
    x3cRho r = if r = 0 then 0 else if r = 1 then 3 else if r = 2 then 2 else 1 := rfl

@[simp, grind =] lemma x3cRho_zero : x3cRho 0 = 0 := rfl

@[simp, grind =] lemma x3cRho_one : x3cRho 1 = 3 := rfl

@[simp, grind =] lemma x3cRho_two : x3cRho 2 = 2 := rfl

@[simp, grind =] lemma x3cRho_three : x3cRho 3 = 1 := rfl

/-- Active-triple token weight `S₁` with digits `(1, 0, 0, -3, 1)`. -/
def x3cItemS1 (J : ExactThreeCoverInstance) : ℕ :=
  x3cShift J + 1 + x3cRadix J ^ 4 - 3 * x3cRadix J ^ 3

/-- Definitional unfolding of `Computability.x3cItemS1`. -/
lemma x3cItemS1_def (J : ExactThreeCoverInstance) :
    x3cItemS1 J = x3cShift J + 1 + x3cRadix J ^ 4 - 3 * x3cRadix J ^ 3 := rfl

/-- Inactive-triple token weight `S₀` with digits `(1, 0, 0, 0, 1)`. -/
def x3cItemS0 (J : ExactThreeCoverInstance) : ℕ := x3cShift J + 1 + x3cRadix J ^ 4

/-- Definitional unfolding of `Computability.x3cItemS0`. -/
lemma x3cItemS0_def (J : ExactThreeCoverInstance) :
    x3cItemS0 J = x3cShift J + 1 + x3cRadix J ^ 4 := rfl

/-- Covered-element token weight `E₁(u)` with digits `(0, u + 1, 0, 1, 1)`. -/
def x3cItemE1 (J : ExactThreeCoverInstance) (u : ℕ) : ℕ :=
  x3cShift J + (u + 1) * x3cRadix J + x3cRadix J ^ 3 + x3cRadix J ^ 4

/-- Definitional unfolding of `Computability.x3cItemE1`. -/
lemma x3cItemE1_def (J : ExactThreeCoverInstance) (u : ℕ) :
    x3cItemE1 J u = x3cShift J + (u + 1) * x3cRadix J + x3cRadix J ^ 3 + x3cRadix J ^ 4 := rfl

/-- Uncovered-element token weight `E₀(u)` with digits `(0, u + 1, 0, 0, 1)`. -/
def x3cItemE0 (J : ExactThreeCoverInstance) (u : ℕ) : ℕ :=
  x3cShift J + (u + 1) * x3cRadix J + x3cRadix J ^ 4

/-- Definitional unfolding of `Computability.x3cItemE0`. -/
lemma x3cItemE0_def (J : ExactThreeCoverInstance) (u : ℕ) :
    x3cItemE0 J u = x3cShift J + (u + 1) * x3cRadix J + x3cRadix J ^ 4 := rfl

/-- Left connector weight `L_{k, r}` with digits `(0, 0, k + 1, ρ_r, 1)`. -/
def x3cItemL (J : ExactThreeCoverInstance) (k r : ℕ) : ℕ :=
  x3cShift J + (k + 1) * x3cRadix J ^ 2 + x3cRho r * x3cRadix J ^ 3 + x3cRadix J ^ 4

/-- Definitional unfolding of `Computability.x3cItemL`. -/
lemma x3cItemL_def (J : ExactThreeCoverInstance) (k r : ℕ) :
    x3cItemL J k r =
      x3cShift J + (k + 1) * x3cRadix J ^ 2 + x3cRho r * x3cRadix J ^ 3 + x3cRadix J ^ 4 := rfl

/-- Right receptor weight `R_{k, r}` with digits `(-α_r, -β_{k,r}, -(k+1), -ρ_r, -2)`. -/
def x3cItemR (J : ExactThreeCoverInstance) (k r : ℕ) : ℕ :=
  let W := x3cRadix J; let M := x3cShift J
  if r = 0 then M - (1 + (k + 1) * W ^ 2 + 2 * W ^ 4)
  else if r = 1 then M - ((tripleA1 J k + 1) * W + (k + 1) * W ^ 2 + 3 * W ^ 3 + 2 * W ^ 4)
  else if r = 2 then M - ((tripleA2 J k + 1) * W + (k + 1) * W ^ 2 + 2 * W ^ 3 + 2 * W ^ 4)
  else M - ((tripleA3 J k + 1) * W + (k + 1) * W ^ 2 + W ^ 3 + 2 * W ^ 4)

/-- Definitional unfolding of `Computability.x3cItemR`. -/
lemma x3cItemR_def (J : ExactThreeCoverInstance) (k r : ℕ) :
    x3cItemR J k r =
      let W := x3cRadix J; let M := x3cShift J
      if r = 0 then M - (1 + (k + 1) * W ^ 2 + 2 * W ^ 4)
      else if r = 1 then M - ((tripleA1 J k + 1) * W + (k + 1) * W ^ 2 + 3 * W ^ 3 + 2 * W ^ 4)
      else if r = 2 then M - ((tripleA2 J k + 1) * W + (k + 1) * W ^ 2 + 2 * W ^ 3 + 2 * W ^ 4)
      else M - ((tripleA3 J k + 1) * W + (k + 1) * W ^ 2 + W ^ 3 + 2 * W ^ 4) := rfl

@[simp, grind =] lemma x3cItemR_zero (J : ExactThreeCoverInstance) (k : ℕ) :
    x3cItemR J k 0 = x3cShift J - (1 + (k + 1) * x3cRadix J ^ 2 + 2 * x3cRadix J ^ 4) := rfl

@[simp, grind =] lemma x3cItemR_one (J : ExactThreeCoverInstance) (k : ℕ) :
    x3cItemR J k 1 = x3cShift J -
      ((tripleA1 J k + 1) * x3cRadix J + (k + 1) * x3cRadix J ^ 2 +
        3 * x3cRadix J ^ 3 + 2 * x3cRadix J ^ 4) := rfl

@[simp, grind =] lemma x3cItemR_two (J : ExactThreeCoverInstance) (k : ℕ) :
    x3cItemR J k 2 = x3cShift J -
      ((tripleA2 J k + 1) * x3cRadix J + (k + 1) * x3cRadix J ^ 2 +
        2 * x3cRadix J ^ 3 + 2 * x3cRadix J ^ 4) := rfl

@[simp, grind =] lemma x3cItemR_three (J : ExactThreeCoverInstance) (k : ℕ) :
    x3cItemR J k 3 = x3cShift J -
      ((tripleA3 J k + 1) * x3cRadix J + (k + 1) * x3cRadix J ^ 2 +
        x3cRadix J ^ 3 + 2 * x3cRadix J ^ 4) := rfl

/-- Core `12 * J.triples.length`-item weight list for the Garey–Johnson reduction. -/
def x3cCoreItems (J : ExactThreeCoverInstance) : List ℕ :=
  (List.range (J.numElts / 3)).map (fun _ ↦ x3cItemS1 J) ++
  (List.range (J.triples.length - J.numElts / 3)).map (fun _ ↦ x3cItemS0 J) ++
  ((List.range J.numElts).flatMap fun u ↦
    [x3cItemE1 J u] ++ (List.range (x3cElemDeg J u - 1)).map (fun _ ↦ x3cItemE0 J u)) ++
  (List.range J.triples.length).flatMap fun k ↦
    [x3cItemL J k 0, x3cItemL J k 1, x3cItemL J k 2, x3cItemL J k 3,
      x3cItemR J k 0, x3cItemR J k 1, x3cItemR J k 2, x3cItemR J k 3]

/-- Definitional unfolding of `Computability.x3cCoreItems`. -/
lemma x3cCoreItems_def (J : ExactThreeCoverInstance) :
    x3cCoreItems J =
      (List.range (J.numElts / 3)).map (fun _ ↦ x3cItemS1 J) ++
      (List.range (J.triples.length - J.numElts / 3)).map (fun _ ↦ x3cItemS0 J) ++
      ((List.range J.numElts).flatMap fun u ↦
        [x3cItemE1 J u] ++ (List.range (x3cElemDeg J u - 1)).map (fun _ ↦ x3cItemE0 J u)) ++
      (List.range J.triples.length).flatMap fun k ↦
        [x3cItemL J k 0, x3cItemL J k 1, x3cItemL J k 2, x3cItemL J k 3,
          x3cItemR J k 0, x3cItemR J k 1, x3cItemR J k 2, x3cItemR J k 3] := rfl

/-- Core 3-Partition instance constructed from an X3C instance `J`. -/
def x3cCoreInstance (J : ExactThreeCoverInstance) : ThreePartitionInstance :=
  ⟨4 * J.triples.length, 3 * x3cShift J, x3cCoreItems J⟩

/-- Definitional unfolding of `Computability.x3cCoreInstance`. -/
lemma x3cCoreInstance_def (J : ExactThreeCoverInstance) :
    x3cCoreInstance J = ⟨4 * J.triples.length, 3 * x3cShift J, x3cCoreItems J⟩ := rfl

/-- Boolean test for the trivial empty-universe yes-regime (`J.IsWellFormed ∧ J.numElts = 0`). -/
def x3cIsYesTrivial (J : ExactThreeCoverInstance) : Bool :=
  decide J.IsWellFormed && decide (J.numElts = 0)

/-- Definitional unfolding of `Computability.x3cIsYesTrivial`. -/
lemma x3cIsYesTrivial_def (J : ExactThreeCoverInstance) :
    x3cIsYesTrivial J = (decide J.IsWellFormed && decide (J.numElts = 0)) := rfl

@[simp, grind =] lemma x3cIsYesTrivial_eq_true_iff {J : ExactThreeCoverInstance} :
    x3cIsYesTrivial J = true ↔ J.IsWellFormed ∧ J.numElts = 0 := by simp [x3cIsYesTrivial]

/-- Boolean test for the nontrivial core regime (`J.IsWellFormed`, `J.numElts ≠ 0`,
`J.numElts / 3 ≤ J.triples.length`, and every `u < J.numElts` has `1 ≤ x3cElemDeg J u`). -/
def x3cIsCoreRegime (J : ExactThreeCoverInstance) : Bool :=
  decide J.IsWellFormed && !decide (J.numElts = 0) &&
    decide (J.numElts / 3 ≤ J.triples.length) &&
    (List.range J.numElts).all fun u ↦ decide (1 ≤ x3cElemDeg J u)

/-- Definitional unfolding of `Computability.x3cIsCoreRegime`. -/
lemma x3cIsCoreRegime_def (J : ExactThreeCoverInstance) :
    x3cIsCoreRegime J =
      (decide J.IsWellFormed && !decide (J.numElts = 0) &&
        decide (J.numElts / 3 ≤ J.triples.length) &&
        (List.range J.numElts).all fun u ↦ decide (1 ≤ x3cElemDeg J u)) := rfl

@[simp, grind =] lemma x3cIsCoreRegime_eq_true_iff {J : ExactThreeCoverInstance} :
    x3cIsCoreRegime J = true ↔
      J.IsWellFormed ∧ J.numElts ≠ 0 ∧ J.numElts / 3 ≤ J.triples.length ∧
        ∀ u < J.numElts, 1 ≤ x3cElemDeg J u := by
  simp only [x3cIsCoreRegime, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, and_assoc]

/-- Garey–Johnson many-one reduction from Exact Cover by 3-Sets (`ExactThreeCoverInstance`) to
3-Partition (`ThreePartitionInstance`). -/
def exactThreeCoverToThreePartition (J : ExactThreeCoverInstance) : ThreePartitionInstance :=
  if x3cIsYesTrivial J then yesWitnessThreePartition
  else if x3cIsCoreRegime J then x3cCoreInstance J
  else noWitnessThreePartition

/-- Definitional unfolding of `Computability.exactThreeCoverToThreePartition`. -/
lemma exactThreeCoverToThreePartition_def (J : ExactThreeCoverInstance) :
    exactThreeCoverToThreePartition J =
      (if x3cIsYesTrivial J then yesWitnessThreePartition
       else if x3cIsCoreRegime J then x3cCoreInstance J
       else noWitnessThreePartition) := rfl

/-- Regime lemma: empty well-formed X3C instances map to `yesWitnessThreePartition`. -/
lemma exactThreeCoverToThreePartition_of_yesTrivial {J : ExactThreeCoverInstance}
    (h : x3cIsYesTrivial J = true) :
    exactThreeCoverToThreePartition J = yesWitnessThreePartition := by
  rw [exactThreeCoverToThreePartition_def, ite_eq_left h]

/-- Regime lemma: core-regime X3C instances map to `x3cCoreInstance J`. -/
lemma exactThreeCoverToThreePartition_of_core {J : ExactThreeCoverInstance}
    (h : x3cIsCoreRegime J = true) :
    exactThreeCoverToThreePartition J = x3cCoreInstance J := by
  have hno : x3cIsYesTrivial J = false := by
    rcases x3cIsCoreRegime_eq_true_iff.mp h with ⟨_, hne, _⟩; simp [x3cIsYesTrivial, hne]
  rw [exactThreeCoverToThreePartition_def, hno, ite_eq_right (by simp), ite_eq_left h]

/-- Regime lemma: preprocessed negative X3C instances map to `noWitnessThreePartition`. -/
lemma exactThreeCoverToThreePartition_of_noTrivial {J : ExactThreeCoverInstance}
    (h1 : x3cIsYesTrivial J = false) (h2 : x3cIsCoreRegime J = false) :
    exactThreeCoverToThreePartition J = noWitnessThreePartition := by
  rw [exactThreeCoverToThreePartition_def, h1, h2]; rfl

/-- Explicit `encodeUnaryNat` + `List.flatMap` expansion of `encodeUnaryThreePartition` on
`x3cCoreInstance J`, for polynomial-time encoding verification. -/
lemma encodeUnaryThreePartition_x3cCoreInstance (J : ExactThreeCoverInstance) :
    encodeUnaryThreePartition (x3cCoreInstance J) =
      encodeUnaryNat (4 * J.triples.length) ++
      (encodeUnaryNat (3 * x3cShift J) ++
      (((List.range (J.numElts / 3)).flatMap fun _ ↦ encodeUnaryNat (x3cItemS1 J)) ++
      (((List.range (J.triples.length - J.numElts / 3)).flatMap fun _ ↦
        encodeUnaryNat (x3cItemS0 J)) ++
      (((List.range J.numElts).flatMap fun u ↦
        encodeUnaryNat (x3cItemE1 J u) ++
          ((List.range (x3cElemDeg J u - 1)).flatMap fun _ ↦
            encodeUnaryNat (x3cItemE0 J u))) ++
      ((List.range J.triples.length).flatMap fun k ↦
        encodeUnaryNat (x3cItemL J k 0) ++ (encodeUnaryNat (x3cItemL J k 1) ++
        (encodeUnaryNat (x3cItemL J k 2) ++ (encodeUnaryNat (x3cItemL J k 3) ++
        (encodeUnaryNat (x3cItemR J k 0) ++ (encodeUnaryNat (x3cItemR J k 1) ++
        (encodeUnaryNat (x3cItemR J k 2) ++ encodeUnaryNat (x3cItemR J k 3)))))))))))) := by
  rw [encodeUnaryThreePartition_def, ThreePartitionInstance.toNatList_def, x3cCoreInstance_def]
  simp only [encodeUnaryNatList_def, x3cCoreItems_def, List.flatMap_cons, List.flatMap_append,
    List.flatMap_map, List.flatMap_assoc, List.flatMap_nil, List.append_nil, List.append_assoc]

/-! ### Section 4: `GadgetItem` Representation, Digit Bounds, and Well-Formedness -/

private inductive GadgetItem (n₀ q t : ℕ) (deg : Fin n₀ → ℕ) : Type
  | sActive : Fin q → GadgetItem n₀ q t deg
  | sInactive : Fin (t - q) → GadgetItem n₀ q t deg
  | eCovered : Fin n₀ → GadgetItem n₀ q t deg
  | eUncovered : (u : Fin n₀) → Fin (deg u - 1) → GadgetItem n₀ q t deg
  | leftConn : Fin t → Fin 4 → GadgetItem n₀ q t deg
  | rightRec : Fin t → Fin 4 → GadgetItem n₀ q t deg

private def gadgetSumEquiv (n₀ q t : ℕ) (deg : Fin n₀ → ℕ) :
    GadgetItem n₀ q t deg ≃ Fin q ⊕ Fin (t - q) ⊕ Fin n₀ ⊕
      (Σ u : Fin n₀, Fin (deg u - 1)) ⊕ (Fin t × Fin 4) ⊕ (Fin t × Fin 4) where
  toFun
    | .sActive i => .inl i | .sInactive i => .inr (.inl i)
    | .eCovered u => .inr (.inr (.inl u))
    | .eUncovered u j => .inr (.inr (.inr (.inl ⟨u, j⟩)))
    | .leftConn k r => .inr (.inr (.inr (.inr (.inl (k, r)))))
    | .rightRec k r => .inr (.inr (.inr (.inr (.inr (k, r)))))
  invFun
    | .inl i => .sActive i | .inr (.inl i) => .sInactive i
    | .inr (.inr (.inl u)) => .eCovered u
    | .inr (.inr (.inr (.inl ⟨u, j⟩))) => .eUncovered u j
    | .inr (.inr (.inr (.inr (.inl (k, r))))) => .leftConn k r
    | .inr (.inr (.inr (.inr (.inr (k, r))))) => .rightRec k r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | i | u | ⟨u, j⟩ | ⟨k, r⟩ | ⟨k, r⟩ <;> rfl

private instance instFintypeGadgetItem (n₀ q t : ℕ) (deg : Fin n₀ → ℕ) :
    Fintype (GadgetItem n₀ q t deg) :=
  Fintype.ofEquiv _ (gadgetSumEquiv n₀ q t deg).symm

private lemma card_gadgetItem_eq (n₀ q t : ℕ) (deg : Fin n₀ → ℕ) (hq : q ≤ t)
    (hdeg : ∀ u : Fin n₀, 1 ≤ deg u) (hsum : ∑ u : Fin n₀, deg u = 3 * t) :
    Fintype.card (GadgetItem n₀ q t deg) = 12 * t := by
  rw [Fintype.card_congr (gadgetSumEquiv n₀ q t deg)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod]
  have hunc : n₀ + ∑ u : Fin n₀, (deg u - 1) = 3 * t := by
    calc n₀ + ∑ u : Fin n₀, (deg u - 1) = ∑ u : Fin n₀, (1 + (deg u - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ = ∑ u : Fin n₀, deg u := Finset.sum_congr rfl fun u _ ↦ by have := hdeg u; omega
      _ = 3 * t := hsum
  omega

private def gadgetWeight (J : ExactThreeCoverInstance) :
    GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val) → ℕ
  | .sActive _ => x3cItemS1 J | .sInactive _ => x3cItemS0 J
  | .eCovered u => x3cItemE1 J u.val | .eUncovered u _ => x3cItemE0 J u.val
  | .leftConn k r => x3cItemL J k.val r.val | .rightRec k r => x3cItemR J k.val r.val

private def gadgetList (J : ExactThreeCoverInstance) :
    List (GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val)) :=
  (List.finRange (J.numElts / 3)).map GadgetItem.sActive ++
  (List.finRange (J.triples.length - J.numElts / 3)).map GadgetItem.sInactive ++
  ((List.finRange J.numElts).flatMap fun u ↦
    [GadgetItem.eCovered u] ++
      (List.finRange (x3cElemDeg J u.val - 1)).map (GadgetItem.eUncovered u)) ++
  (List.finRange J.triples.length).flatMap fun k ↦
    [GadgetItem.leftConn k 0, GadgetItem.leftConn k 1, GadgetItem.leftConn k 2,
      GadgetItem.leftConn k 3, GadgetItem.rightRec k 0, GadgetItem.rightRec k 1,
      GadgetItem.rightRec k 2, GadgetItem.rightRec k 3]

private lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by induction l <;> simp [*]

private lemma list_flatMap_finRange_val {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i : Fin n ↦ f i.val) = (List.range n).flatMap f := by
  rw [list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map]
  congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma gadgetList_map_weight (J : ExactThreeCoverInstance) :
    (gadgetList J).map (gadgetWeight J) = x3cCoreItems J := by
  simp only [gadgetList, x3cCoreItems_def, List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · congr 1
    · congr 1 <;> exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [gadgetWeight]
    · rw [← list_flatMap_finRange_val]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi _ ↦ ?_)
      simp only [List.getElem_map, List.getElem_finRange, List.map_cons, List.map_nil]
      congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [gadgetWeight]
  · rw [← list_flatMap_finRange_val]
    exact congrArg List.flatten (List.ext_getElem (by simp) fun _ _ _ ↦ by simp [gadgetWeight])

private lemma mem_gadgetList (J : ExactThreeCoverInstance)
    (x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val)) :
    x ∈ gadgetList J := by
  simp only [gadgetList, List.mem_append, List.mem_map, List.mem_finRange,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  cases x with
  | sActive i => exact Or.inl (Or.inl (Or.inl ⟨i, trivial, rfl⟩))
  | sInactive i => exact Or.inl (Or.inl (Or.inr ⟨i, trivial, rfl⟩))
  | eCovered u => exact Or.inl (Or.inr ⟨u, trivial, Or.inl rfl⟩)
  | eUncovered u j => exact Or.inl (Or.inr ⟨u, trivial, Or.inr ⟨j, trivial, rfl⟩⟩)
  | leftConn k r => refine Or.inr ⟨k, trivial, ?_⟩; fin_cases r <;> simp
  | rightRec k r => refine Or.inr ⟨k, trivial, ?_⟩; fin_cases r <;> simp

private lemma gadgetList_length_eq_card (J : ExactThreeCoverInstance) :
    (gadgetList J).length = Fintype.card (GadgetItem J.numElts (J.numElts / 3) J.triples.length
      (fun u ↦ x3cElemDeg J u.val)) := by
  rw [Fintype.card_congr (gadgetSumEquiv _ _ _ _)]
  simp only [gadgetList, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, List.length_cons, List.length_nil, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod]
  have hsum : (List.map (fun u : Fin J.numElts ↦ 1 + (x3cElemDeg J u.val - 1))
      (List.finRange J.numElts)).sum =
      J.numElts + ∑ u : Fin J.numElts, (x3cElemDeg J u.val - 1) := by
    rw [← Fin.sum_univ_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have h8 : (List.map (fun _ : Fin J.triples.length ↦ 8)
      (List.finRange J.triples.length)).sum = 8 * J.triples.length := by
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  simp only [Nat.reduceAdd, Nat.zero_add] at hsum h8 ⊢; rw [hsum, h8]; omega

private lemma nodup_of_forall_mem_of_length_eq_card {α : Type*} [Fintype α]
    (L : List α) (hmem : ∀ x, x ∈ L) (hlen : L.length = Fintype.card α) : L.Nodup := by
  classical
  have hcard : L.toFinset.card = L.length := by
    rw [show L.toFinset = Finset.univ by ext x; simp [hmem x], Finset.card_univ, hlen]
  clear hmem hlen; induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · have heq : (a :: xs).toFinset = xs.toFinset := by
        ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun hx ↦ hx.elim (fun h' ↦ h' ▸ ha) id, Or.inr⟩
      have hle := List.toFinset_card_le xs; rw [heq, List.length_cons] at hcard; omega
    · have h' : xs.toFinset.card = xs.length := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simp [ha]),
          List.length_cons] at hcard; omega
      exact List.nodup_cons.mpr ⟨ha, ih h'⟩

private noncomputable def gadgetFinEquiv (J : ExactThreeCoverInstance) :
    Fin (gadgetList J).length ≃
      GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val) :=
  let L := gadgetList J
  have hnodup := nodup_of_forall_mem_of_length_eq_card L (mem_gadgetList J)
    (gadgetList_length_eq_card J)
  Equiv.ofBijective (fun i : Fin L.length ↦ L[i.val]'i.isLt)
    ⟨fun _ _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq), fun x ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_gadgetList J x); exact ⟨⟨i, hi⟩, rfl⟩⟩

private noncomputable def gadgetItemEquiv (J : ExactThreeCoverInstance) :
    GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val) ≃
      Fin (x3cCoreItems J).length :=
  (gadgetFinEquiv J).symm.trans (finCongr (by rw [← gadgetList_map_weight J, List.length_map]))

private lemma gadgetItemEquiv_weight (J : ExactThreeCoverInstance)
    (x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val)) :
    (x3cCoreItems J)[(gadgetItemEquiv J x).val] = gadgetWeight J x := by
  have hmap := gadgetList_map_weight J; let i := (gadgetFinEquiv J).symm x
  have hi : (gadgetList J)[i.val]'i.isLt = x := (gadgetFinEquiv J).apply_symm_apply x
  have hval : (gadgetItemEquiv J x).val = i.val := rfl
  have hm : (x3cCoreItems J)[(gadgetItemEquiv J x).val] =
      ((gadgetList J).map (gadgetWeight J))[i.val]'(by simp [i.isLt]) :=
    List.getElem_of_eq hmap.symm (by rw [hval, ← hmap, List.length_map]; exact i.isLt)
  rw [hm, List.getElem_map, hi]

private def gadgetDigit (J : ExactThreeCoverInstance) :
    GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val) →
      Fin 5 → ℤ
  | .sActive _, c => match c.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -3 | _ => 1
  | .sInactive _, c => match c.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 1
  | .eCovered u, c => match c.val with | 0 => 0 | 1 => (u.val : ℤ) + 1 | 2 => 0 | 3 => 1 | _ => 1
  | .eUncovered u _, c => match c.val with
    | 0 => 0 | 1 => (u.val : ℤ) + 1 | 2 => 0 | 3 => 0 | _ => 1
  | .leftConn k r, c => match c.val with
    | 0 => 0 | 1 => 0 | 2 => (k.val : ℤ) + 1 | 3 => (x3cRho r.val : ℤ) | _ => 1
  | .rightRec k r, c => match r.val, c.val with
    | 0, 0 => -1 | 0, 1 => 0 | 0, 2 => -((k.val : ℤ) + 1) | 0, 3 => 0 | 0, _ => -2
    | 1, 0 => 0 | 1, 1 => -((tripleA1 J k.val : ℤ) + 1)
    | 1, 2 => -((k.val : ℤ) + 1) | 1, 3 => -3 | 1, _ => -2
    | 2, 0 => 0 | 2, 1 => -((tripleA2 J k.val : ℤ) + 1)
    | 2, 2 => -((k.val : ℤ) + 1) | 2, 3 => -2 | 2, _ => -2
    | _, 0 => 0 | _, 1 => -((tripleA3 J k.val : ℤ) + 1)
    | _, 2 => -((k.val : ℤ) + 1) | _, 3 => -1 | _, _ => -2

private lemma abs_gadgetDigit_lt {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    (x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val))
    (c : Fin 5) : |gadgetDigit J x c| < (x3cScale J : ℤ) := by
  have hscale : (x3cScale J : ℤ) = (J.numElts : ℤ) + (J.triples.length : ℤ) + 4 := by
    rw [x3cScale_def]; push_cast; rfl
  rw [abs_lt]; cases x with
  | sActive _ | sInactive _ => fin_cases c <;> simp [gadgetDigit] <;> omega
  | eCovered u | eUncovered u _ => have hu := u.isLt; fin_cases c <;> simp [gadgetDigit] <;> omega
  | leftConn k r =>
    have hk := k.isLt; fin_cases c <;> fin_cases r <;> simp [gadgetDigit, x3cRho] <;> omega
  | rightRec k r =>
    have hk := k.isLt; obtain ⟨h12, h23, h3n⟩ := hJ.2 (J.triples[k.val]'hk) (List.getElem_mem hk)
    fin_cases r <;> fin_cases c <;> simp [gadgetDigit] <;> omega

private lemma x3cRadix_ge (J : ExactThreeCoverInstance) : 32 ≤ x3cRadix J := by
  rw [x3cRadix_def, x3cScale_def]; omega

private lemma scale_mul_sum_pow_four_lt (J : ExactThreeCoverInstance) :
    ((x3cScale J : ℤ) - 1) *
      (1 + (x3cRadix J : ℤ) + (x3cRadix J : ℤ) ^ 2 + (x3cRadix J : ℤ) ^ 3 +
        (x3cRadix J : ℤ) ^ 4) < (x3cRadix J : ℤ) ^ 5 := by
  set W : ℤ := (x3cRadix J : ℤ)
  have hW : 32 ≤ W := by dsimp only [W]; exact_mod_cast x3cRadix_ge J
  have hWN : 8 * (x3cScale J : ℤ) = W := by dsimp only [W]; rw [x3cRadix_def]; push_cast; rfl
  have hpow : W ≤ W ^ 2 ∧ W ^ 2 ≤ W ^ 3 ∧ 32 * W ^ 3 ≤ W ^ 4 :=
    ⟨by nlinarith, by nlinarith, by nlinarith [show (0 : ℤ) ≤ W ^ 3 by positivity]⟩
  have hsum : 1 + W + W ^ 2 + W ^ 3 + W ^ 4 < 2 * W ^ 4 := by nlinarith
  have hNpos : (0 : ℤ) < x3cScale J := by rw [x3cScale_def]; omega
  have h1 : ((x3cScale J : ℤ) - 1) * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) <
      (x3cScale J : ℤ) * (2 * W ^ 4) := by nlinarith [show (0 : ℤ) < W ^ 4 by positivity]
  have h2 : 8 * ((x3cScale J : ℤ) * (2 * W ^ 4)) = 2 * W ^ 5 := by rw [← hWN]; ring
  linarith [show (0 : ℤ) < W ^ 5 by positivity]

private lemma gadgetWeight_coe_int {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    (x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val)) :
    (gadgetWeight J x : ℤ) =
      (x3cShift J : ℤ) + ∑ c : Fin 5, gadgetDigit J x c * (x3cRadix J : ℤ) ^ c.val := by
  set W : ℕ := x3cRadix J; have hW : 32 ≤ W := x3cRadix_ge J
  have hW34 : 3 * W ^ 3 ≤ W ^ 4 := by
    have : W ^ 4 = W * W ^ 3 := by ring
    nlinarith [Nat.zero_le (W ^ 3)]
  have hM : x3cShift J = 4 * W ^ 5 + 1 := rfl
  have hR_le : ∀ a b c d : ℕ, a < x3cScale J → b < x3cScale J → c ≤ 3 → d ≤ 2 →
      a * W + b * W ^ 2 + c * W ^ 3 + d * W ^ 4 + 1 < W ^ 5 := by
    intro a b c d ha hb hc hd
    have hltN : (a : ℤ) * W + b * W ^ 2 + c * W ^ 3 + d * W ^ 4 + 1 ≤
        ((x3cScale J : ℤ) - 1) * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) := by
      have hN4 : (4 : ℤ) ≤ x3cScale J := by rw [x3cScale_def]; omega
      nlinarith [show (0 : ℤ) ≤ W by omega, show (0 : ℤ) ≤ W ^ 2 by positivity,
        show (0 : ℤ) ≤ W ^ 3 by positivity, show (0 : ℤ) ≤ W ^ 4 by positivity]
    exact_mod_cast hltN.trans_lt (scale_mul_sum_pow_four_lt J)
  rw [Fin.sum_univ_five]; cases x with
  | sActive _ =>
    have hsub : 3 * W ^ 3 ≤ x3cShift J + 1 + W ^ 4 := by omega
    rw [gadgetWeight, x3cItemS1_def, Nat.cast_sub hsub]; simp [gadgetDigit]; ring
  | sInactive _ => rw [gadgetWeight, x3cItemS0_def]; simp [gadgetDigit]; ring
  | eCovered u => rw [gadgetWeight, x3cItemE1_def]; simp [gadgetDigit]; ring
  | eUncovered u _ => rw [gadgetWeight, x3cItemE0_def]; simp [gadgetDigit]; ring
  | leftConn k r => rw [gadgetWeight, x3cItemL_def]; simp [gadgetDigit]; ring
  | rightRec k r =>
    have hk := k.isLt; obtain ⟨_, _, h3n⟩ := wellFormed_triple_coords_lt hJ hk
    have hW5 : W ^ 5 ≤ x3cShift J := by rw [hM]; omega
    have hs : 0 < x3cScale J ∧ k.val + 1 < x3cScale J ∧ tripleA1 J k.val + 1 < x3cScale J ∧
        tripleA2 J k.val + 1 < x3cScale J ∧ tripleA3 J k.val + 1 < x3cScale J := by
      rw [x3cScale_def]; omega
    fin_cases r
    · rw [gadgetWeight, x3cItemR_zero, Nat.cast_sub (by
        have := hR_le 0 (k.val + 1) 0 2 hs.1 hs.2.1 (by omega) (by omega)
        dsimp only [W] at this hW5; omega)]
      simp [gadgetDigit]; ring
    · rw [gadgetWeight, x3cItemR_one, Nat.cast_sub (by
        have := hR_le (tripleA1 J k.val + 1) (k.val + 1) 3 2 hs.2.2.1 hs.2.1 (by omega) (by omega)
        dsimp only [W] at this hW5; omega)]
      simp [gadgetDigit]; ring
    · rw [gadgetWeight, x3cItemR_two, Nat.cast_sub (by
        have := hR_le (tripleA2 J k.val + 1) (k.val + 1) 2 2 hs.2.2.2.1 hs.2.1 (by omega) (by omega)
        dsimp only [W] at this hW5; omega)]
      simp [gadgetDigit]; ring
    · rw [gadgetWeight, x3cItemR_three, Nat.cast_sub (by
        have := hR_le (tripleA3 J k.val + 1) (k.val + 1) 1 2 hs.2.2.2.2 hs.2.1 (by omega) (by omega)
        dsimp only [W] at this hW5; omega)]
      simp [gadgetDigit]; ring

private lemma gadgetWeight_window {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    (x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val)) :
    0 < gadgetWeight J x ∧ 3 * x3cShift J < 4 * gadgetWeight J x ∧
      2 * gadgetWeight J x < 3 * x3cShift J := by
  set W : ℤ := (x3cRadix J : ℤ)
  have hW : 32 ≤ W := by dsimp only [W]; exact_mod_cast x3cRadix_ge J
  have hdelta : |∑ c : Fin 5, gadgetDigit J x c * W ^ c.val| < W ^ 5 := by
    have hsum_le : ∑ c : Fin 5, |gadgetDigit J x c * W ^ c.val| ≤
        ((x3cScale J : ℤ) - 1) * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) := by
      calc ∑ c : Fin 5, |gadgetDigit J x c * W ^ c.val|
          ≤ ∑ c : Fin 5, ((x3cScale J : ℤ) - 1) * W ^ c.val := Finset.sum_le_sum fun c _ ↦ by
              rw [abs_mul, abs_pow, abs_of_pos (by omega : 0 < W)]
              exact mul_le_mul_of_nonneg_right (by have := abs_gadgetDigit_lt hJ x c; omega)
                (by positivity)
        _ = ((x3cScale J : ℤ) - 1) * (1 + W + W ^ 2 + W ^ 3 + W ^ 4) := by
              rw [← Finset.mul_sum]; simp [Fin.sum_univ_five]
    exact (Finset.abs_sum_le_sum_abs ..).trans_lt
      (hsum_le.trans_lt (scale_mul_sum_pow_four_lt J))
  have hw := gadgetWeight_coe_int hJ x
  have hM : (x3cShift J : ℤ) = 4 * W ^ 5 + 1 := by
    dsimp only [W]; rw [x3cShift_def]; push_cast; rfl
  have hdelta' := abs_lt.mp hdelta; have hW5pos : 0 < W ^ 5 := by positivity
  dsimp only [W] at hw hM hdelta' hW5pos; omega

private lemma sum_gadgetDigit_split (J : ExactThreeCoverInstance) (c : Fin 5) :
    (∑ x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val),
        gadgetDigit J x c) =
      (∑ i : Fin (J.numElts / 3), gadgetDigit J (.sActive i) c) +
      (∑ i : Fin (J.triples.length - J.numElts / 3), gadgetDigit J (.sInactive i) c) +
      (∑ u : Fin J.numElts, gadgetDigit J (.eCovered u) c) +
      (∑ u : Fin J.numElts, ∑ j : Fin (x3cElemDeg J u.val - 1),
        gadgetDigit J (.eUncovered u j) c) +
      (∑ p : Fin J.triples.length × Fin 4, gadgetDigit J (.leftConn p.1 p.2) c) +
      (∑ p : Fin J.triples.length × Fin 4, gadgetDigit J (.rightRec p.1 p.2) c) := by
  let e := gadgetSumEquiv J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val)
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]; dsimp [e, gadgetSumEquiv]; ring

private lemma sum_gadgetDigit_eq_zero {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    (hqt : J.numElts / 3 ≤ J.triples.length) (hdeg : ∀ u < J.numElts, 1 ≤ x3cElemDeg J u)
    (c : Fin 5) :
    ∑ x : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val),
      gadgetDigit J x c = 0 := by
  rw [sum_gadgetDigit_split]; set t := J.triples.length
  have h3q : 3 * (J.numElts / 3) = J.numElts := by have := hJ.1; omega
  have hunc_sum : ∑ u : Fin J.numElts, ((x3cElemDeg J u.val - 1 : ℕ) : ℤ) =
      3 * (t : ℤ) - (J.numElts : ℤ) := by
    have hsub : ∀ u : Fin J.numElts, ((x3cElemDeg J u.val - 1 : ℕ) : ℤ) =
        (x3cElemDeg J u.val : ℤ) - 1 := fun u ↦ Int.ofNat_sub (hdeg u.val u.isLt)
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [show ∑ u : Fin J.numElts, (x3cElemDeg J u.val : ℤ) = 3 * (t : ℤ) by
      exact_mod_cast (by rw [Fin.sum_univ_eq_sum_range (fun u ↦ x3cElemDeg J u),
        sum_x3cElemDeg J hJ])]
  fin_cases c
  · rw [show (⟨0, by decide⟩ : Fin 5) = 0 from rfl,
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.rightRec p.1 p.2) 0) = -(t : ℤ) by
        rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_four, gadgetDigit]]
    simp [gadgetDigit]; dsimp only [t] at *; omega
  · rw [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl]
    have hr : (∑ p : Fin t × Fin 4, gadgetDigit J (.rightRec p.1 p.2) 1) =
        -∑ k ∈ Finset.range t, (((tripleA1 J k : ℤ) + 1) + ((tripleA2 J k : ℤ) + 1) +
          ((tripleA3 J k : ℤ) + 1)) := by
      rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_four, gadgetDigit, Fin.val_zero,
        Fin.val_one, Fin.val_two, zero_add]
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range (fun k ↦
        -(((tripleA1 J k : ℤ) + 1) + ((tripleA2 J k : ℤ) + 1) + ((tripleA3 J k : ℤ) + 1)))]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hecov : ∑ u : Fin J.numElts, gadgetDigit J (.eCovered u) 1 +
        ∑ u : Fin J.numElts, ∑ j : Fin (x3cElemDeg J u.val - 1),
          gadgetDigit J (.eUncovered u j) 1 =
        ∑ u ∈ Finset.range J.numElts, (x3cElemDeg J u : ℤ) * ((u : ℤ) + 1) := by
      simp only [gadgetDigit, Fin.val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
        (fun u ↦ ((u : ℤ) + 1) + ((x3cElemDeg J u - 1 : ℕ) : ℤ) * ((u : ℤ) + 1))]
      exact Finset.sum_congr rfl fun u hu ↦ by
        rw [Int.ofNat_sub (hdeg u (Finset.mem_range.mp hu))]; ring
    rw [show (∑ i : Fin (J.numElts / 3), gadgetDigit J (.sActive i) 1) = 0 by simp [gadgetDigit],
      show (∑ i : Fin (t - J.numElts / 3), gadgetDigit J (.sInactive i) 1) = 0 by
        simp [gadgetDigit],
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.leftConn p.1 p.2) 1) = 0 by simp [gadgetDigit],
      hr, zero_add, zero_add, add_assoc, hecov, sum_x3cElemDeg_succ_mul J hJ]
    ring
  · rw [show (⟨2, by decide⟩ : Fin 5) = 2 from rfl,
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.leftConn p.1 p.2) 2) =
          4 * ∑ k : Fin t, ((k.val : ℤ) + 1) by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [gadgetDigit],
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.rightRec p.1 p.2) 2) =
          -4 * ∑ k : Fin t, ((k.val : ℤ) + 1) by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.sum_univ_four, gadgetDigit]; ring]
    simp [gadgetDigit]
  · rw [show (⟨3, by decide⟩ : Fin 5) = 3 from rfl,
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.leftConn p.1 p.2) 3) = 6 * (t : ℤ) by
        rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_four, gadgetDigit, x3cRho]; ring,
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.rightRec p.1 p.2) 3) = -6 * (t : ℤ) by
        rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_four, gadgetDigit]; ring]
    simp [gadgetDigit]; omega
  · rw [show (⟨4, by decide⟩ : Fin 5) = 4 from rfl,
      show (∑ p : Fin t × Fin 4, gadgetDigit J (.rightRec p.1 p.2) 4) = -8 * (t : ℤ) by
        rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_four, gadgetDigit]; ring]
    simp [gadgetDigit, hunc_sum]; dsimp only [t] at *; omega

private lemma sum_map_nodup_eq_finset_sum {α : Type*} [Fintype α] (L : List α)
    (hnodup : L.Nodup) (hmem : ∀ x, x ∈ L) (f : α → ℕ) :
    ((L.map f).sum : ℤ) = ∑ x : α, (f x : ℤ) := by
  classical
  have h1 : ∀ (L' : List α), L'.Nodup → ((L'.map f).sum : ℤ) = ∑ x ∈ L'.toFinset, (f x : ℤ) := by
    intro L' hL'; induction L' with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hL'
      rw [List.map_cons, List.sum_cons, Nat.cast_add, ih hxs, List.toFinset_cons,
        Finset.sum_insert (by simp [ha])]
  rw [h1 L hnodup, show L.toFinset = Finset.univ by ext x; simp [hmem x]]

private lemma x3cCoreInstance_isWellFormed {J : ExactThreeCoverInstance}
    (hcore : x3cIsCoreRegime J = true) : (x3cCoreInstance J).IsWellFormed := by
  classical
  obtain ⟨hJ, _, hqt, hdeg⟩ := x3cIsCoreRegime_eq_true_iff.mp hcore
  have hnodup := nodup_of_forall_mem_of_length_eq_card (gadgetList J) (mem_gadgetList J)
    (gadgetList_length_eq_card J)
  have hcard : Fintype.card (GadgetItem J.numElts (J.numElts / 3) J.triples.length
      (fun u ↦ x3cElemDeg J u.val)) = 12 * J.triples.length :=
    card_gadgetItem_eq _ _ _ _ hqt (fun u ↦ hdeg u.val u.isLt)
      (by rw [Fin.sum_univ_eq_sum_range (fun u ↦ x3cElemDeg J u)]; exact sum_x3cElemDeg J hJ)
  refine ⟨by rw [x3cCoreInstance_def, ← gadgetList_map_weight J, List.length_map,
    gadgetList_length_eq_card J, hcard]; ring, fun a ha ↦ ?_, ?_⟩
  · rw [x3cCoreInstance_def, ← gadgetList_map_weight J, List.mem_map] at ha
    rcases ha with ⟨x, _, rfl⟩; exact gadgetWeight_window hJ x
  · have hsumZ : ((x3cCoreItems J).sum : ℤ) =
        ((4 * J.triples.length * (3 * x3cShift J) : ℕ) : ℤ) := by
      rw [← gadgetList_map_weight J,
        sum_map_nodup_eq_finset_sum (gadgetList J) hnodup (mem_gadgetList J) (gadgetWeight J)]
      simp_rw [gadgetWeight_coe_int hJ]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        Finset.sum_comm, Finset.sum_eq_zero fun c _ ↦ by
          rw [← Finset.sum_mul, sum_gadgetDigit_eq_zero hJ hqt hdeg c, zero_mul], add_zero]
      push_cast; ring
    exact Nat.cast_injective hsumZ

/-- Every image `exactThreeCoverToThreePartition J` is a well-formed 3-Partition instance. -/
theorem exactThreeCoverToThreePartition_isWellFormed (J : ExactThreeCoverInstance) :
    (exactThreeCoverToThreePartition J).IsWellFormed := by
  by_cases h1 : x3cIsYesTrivial J = true
  · rw [exactThreeCoverToThreePartition_of_yesTrivial h1]
    exact yesWitnessThreePartition_isWellFormed
  · by_cases h2 : x3cIsCoreRegime J = true
    · rw [exactThreeCoverToThreePartition_of_core h2]; exact x3cCoreInstance_isWellFormed h2
    · rw [exactThreeCoverToThreePartition_of_noTrivial (Bool.eq_false_iff.mpr h1)
        (Bool.eq_false_iff.mpr h2)]; exact noWitnessThreePartition_isWellFormed

/-! ### Section 5: Forward and Backward Equisatisfiability Theorems -/

private def tripleSlot (J : ExactThreeCoverInstance) (k r : ℕ) : ℕ :=
  if r = 1 then tripleA1 J k else if r = 2 then tripleA2 J k else tripleA3 J k

private lemma tripleSlot_lt {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    {k : ℕ} (hk : k < J.triples.length) (r : ℕ) : tripleSlot J k r < J.numElts := by
  obtain ⟨_, _, h3n⟩ := wellFormed_triple_coords_lt hJ hk; unfold tripleSlot; split_ifs <;> omega

private lemma tripleSlot_injOn {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    {k : ℕ} (hk : k < J.triples.length) {r₁ r₂ : Fin 4}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (heq : tripleSlot J k r₁.val = tripleSlot J k r₂.val) :
    r₁ = r₂ := by
  obtain ⟨h12, h23, _⟩ := wellFormed_triple_coords_lt hJ hk
  fin_cases r₁ <;> fin_cases r₂ <;>
    first | exact absurd rfl hr₁ | exact absurd rfl hr₂ | rfl | (simp [tripleSlot] at heq; omega)

private lemma x3cRho_fin_inj {r₁ r₂ : Fin 4} (h : (x3cRho r₁.val : ℤ) = (x3cRho r₂.val : ℤ)) :
    r₁ = r₂ := by fin_cases r₁ <;> fin_cases r₂ <;> simp [x3cRho] at h ⊢

private lemma fin_heq_apply_eq {α β : Type*} {p : α → Finset β} {n : α → ℕ}
    (e : ∀ a, {b // b ∈ p a} ≃ Fin (n a)) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ b₂ : β} {h₁ : b₁ ∈ p a₁} {h₂ : b₂ ∈ p a₂}
    (h : e a₁ ⟨b₁, h₁⟩ ≍ e a₂ ⟨b₂, h₂⟩) : b₁ = b₂ := by
  subst ha; exact congrArg Subtype.val ((e a₁).injective (eq_of_heq h))

private lemma gadgetDigit_slot_sum_zero {J : ExactThreeCoverInstance}
    (X : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val))
    (k : Fin J.triples.length) (r : Fin 4) (active : Bool) (c : Fin 5)
    (hX : active = true → (r = 0 ∧ ∃ i, X = .sActive i) ∨
      (r ≠ 0 ∧ ∃ u, u.val = tripleSlot J k.val r.val ∧ X = .eCovered u))
    (hXi : active = false → (r = 0 ∧ ∃ i, X = .sInactive i) ∨
      (r ≠ 0 ∧ ∃ u j, u.val = tripleSlot J k.val r.val ∧ X = .eUncovered u j)) :
    gadgetDigit J (.rightRec k r) c + gadgetDigit J X c +
      gadgetDigit J (.leftConn k (if active then r + 1 else r)) c = 0 := by
  cases active
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hXi rfl with ⟨rfl, i, rfl⟩ | ⟨hr, u, j, hu, rfl⟩
    · fin_cases c <;> simp [gadgetDigit, x3cRho]
    · fin_cases r <;> [exact absurd rfl hr; skip; skip; skip] <;>
        fin_cases c <;> simp [gadgetDigit, tripleSlot, x3cRho] at hu ⊢ <;> linarith
  · simp only [↓reduceIte]
    rcases hX rfl with ⟨rfl, i, rfl⟩ | ⟨hr, u, hu, rfl⟩
    · fin_cases c <;> simp [gadgetDigit, x3cRho]
    · fin_cases r <;> [exact absurd rfl hr; skip; skip; skip] <;>
        fin_cases c <;> simp [gadgetDigit, tripleSlot, x3cRho] at hu ⊢ <;> linarith

private lemma x3cCoreInstance_complete {J : ExactThreeCoverInstance}
    (hcore : x3cIsCoreRegime J = true) (hcov : J.HasExactCover) :
    (x3cCoreInstance J).HasThreePartition := by
  classical
  obtain ⟨hJ, _, hqt, hdeg⟩ := x3cIsCoreRegime_eq_true_iff.mp hcore
  rcases hcov with ⟨C, hCsub, hCuniq⟩; let q := J.numElts / 3; let t := J.triples.length
  let deg : Fin J.numElts → ℕ := fun u ↦ x3cElemDeg J u.val
  have hCcard : C.card = q := by
    have := hJ.card_cover_mul_three ⟨hCsub, hCuniq⟩; have := hJ.1; omega
  let rep : ∀ S ∈ C, Fin t := fun S hS ↦
    let hmem := ExactThreeCoverInstance.mem_collection_iff.mp (hCsub hS)
    let hget := List.getElem_of_mem (Classical.choose_spec hmem).1
    ⟨Classical.choose hget, (Classical.choose_spec hget).1⟩
  have hrep_spec : ∀ (S : Finset (Fin J.numElts)) (hS : S ∈ C),
      (J.triples[(rep S hS).val]'(rep S hS).isLt).toFinset J.numElts = S := fun S hS ↦ by
    dsimp only [rep]; generalize_proofs hmem hget
    rw [(Classical.choose_spec hget).2]; exact (Classical.choose_spec hmem).2
  let K : Finset (Fin t) := C.attach.image fun s ↦ rep s.val s.property
  have hKcard : K.card = q := by
    rw [Finset.card_image_of_injective _ (fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ heq ↦ by
      dsimp only at heq
      have hset : S₁ = S₂ := by rw [← hrep_spec S₁ h₁, ← hrep_spec S₂ h₂, heq]
      subst hset; rfl), Finset.card_attach, hCcard]
  have hK_disj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ u : Fin J.numElts,
      u ∈ (J.triples[k₁.val]'k₁.isLt).toFinset J.numElts →
      u ∈ (J.triples[k₂.val]'k₂.isLt).toFinset J.numElts → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ u hu₁ hu₂
    rcases Finset.mem_image.mp hk₁ with ⟨⟨S₁, h₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨⟨S₂, h₂⟩, _, rfl⟩
    rw [hrep_spec S₁ h₁] at hu₁; rw [hrep_spec S₂ h₂] at hu₂
    obtain ⟨_, _, hu_uniq⟩ := hCuniq u
    have hS : S₁ = S₂ := (hu_uniq S₁ ⟨h₁, hu₁⟩).trans (hu_uniq S₂ ⟨h₂, hu₂⟩).symm
    subst hS; rfl
  have hK_not_card : (Finset.univ \ K : Finset (Fin t)).card = t - q := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin t)) K
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hKcard] at h; omega
  let Occ (u : Fin J.numElts) : Finset (Fin t) :=
    Finset.univ.filter fun k ↦ u ∈ (J.triples[k.val]'k.isLt).toFinset J.numElts
  have hOcc_card : ∀ u : Fin J.numElts, (Occ u).card = deg u := fun u ↦ by
    change (Occ u).card = x3cElemDeg J u.val; rw [x3cElemDeg_eq_card_filter]; congr 1; ext k
    simp only [Occ, Finset.mem_filter, Finset.mem_univ, true_and,
      ExactThreeCoverTriple.mem_toFinset_iff, tripleA1_of_lt k.isLt, tripleA2_of_lt k.isLt,
      tripleA3_of_lt k.isLt]; tauto
  have hOcc_inter_K : ∀ u : Fin J.numElts, (Occ u ∩ K).card = 1 := fun u ↦ by
    obtain ⟨S, ⟨hSC, _⟩, _⟩ := hCuniq u
    have hk₀ : rep S hSC ∈ K := Finset.mem_image.mpr ⟨⟨S, hSC⟩, Finset.mem_attach _ _, rfl⟩
    have hu₀ : rep S hSC ∈ Occ u := by
      simp only [Occ, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [hrep_spec S hSC]
    rw [show Occ u ∩ K = {rep S hSC} by
      ext k; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun ⟨hkO, hkK⟩ ↦ hK_disj k hkK (rep S hSC) hk₀ u
          (Finset.mem_filter.mp hkO).2 (Finset.mem_filter.mp hu₀).2,
        fun h ↦ h ▸ ⟨hu₀, hk₀⟩⟩, Finset.card_singleton]
  have hOcc_sdiff_card : ∀ u : Fin J.numElts, (Occ u \ K).card = deg u - 1 := fun u ↦ by
    have h := Finset.card_sdiff_add_card_inter (Occ u) K
    rw [hOcc_card u, hOcc_inter_K u] at h; omega
  let eK := K.equivFinOfCardEq hKcard
  let eNotK := (Finset.univ \ K : Finset (Fin t)).equivFinOfCardEq hK_not_card
  let eOcc : ∀ u : Fin J.numElts, {k : Fin t // k ∈ (Occ u \ K)} ≃ Fin (deg u - 1) :=
    fun u ↦ (Occ u \ K).equivFinOfCardEq (hOcc_sdiff_card u)
  have hmem_slot : ∀ (k : Fin t) (r : Fin 4), r ≠ 0 →
      (⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩ : Fin J.numElts) ∈
        (J.triples[k.val]'k.isLt).toFinset J.numElts := fun k r hr ↦ by
    rw [ExactThreeCoverTriple.mem_toFinset_iff, ← tripleA1_of_lt k.isLt,
      ← tripleA2_of_lt k.isLt, ← tripleA3_of_lt k.isLt]
    fin_cases r <;> [exact absurd rfl hr; exact Or.inl rfl;
      exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  let extItem (k : Fin t) (r : Fin 4) : GadgetItem J.numElts q t deg :=
    if hk : k ∈ K then
      if hr0 : r = 0 then .sActive (eK ⟨k, hk⟩)
      else .eCovered ⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩
    else
      if hr0 : r = 0 then .sInactive (eNotK ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩)
      else .eUncovered ⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩
        (eOcc _ ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, hmem_slot k r hr0⟩, hk⟩⟩)
  let slot : (Fin t × Fin 4) × Fin 3 → GadgetItem J.numElts q t deg := fun ⟨⟨k, r⟩, s⟩ ↦
    match s with
    | ⟨0, _⟩ => .rightRec k r
    | ⟨1, _⟩ => extItem k r
    | ⟨_, _⟩ => .leftConn k (if k ∈ K then r + 1 else r)
  have hext_inj : ∀ k₁ r₁ k₂ r₂, extItem k₁ r₁ = extItem k₂ r₂ → k₁ = k₂ ∧ r₁ = r₂ := by
    intro k₁ r₁ k₂ r₂ heq
    by_cases hk₁ : k₁ ∈ K <;> by_cases hk₂ : k₂ ∈ K <;>
      by_cases hr₁ : r₁ = 0 <;> by_cases hr₂ : r₂ = 0 <;>
      (dsimp only [extItem] at heq; split_ifs at heq; try cases heq)
    · exact ⟨Subtype.mk.inj (eK.injective (GadgetItem.sActive.inj heq)), hr₁.trans hr₂.symm⟩
    · have hval : tripleSlot J k₁.val r₁.val = tripleSlot J k₂.val r₂.val :=
        congrArg Fin.val (GadgetItem.eCovered.inj heq)
      have hmem₂ : (⟨tripleSlot J k₁.val r₁.val, tripleSlot_lt hJ k₁.isLt r₁.val⟩ : Fin J.numElts) ∈
          (J.triples[k₂.val]'k₂.isLt).toFinset J.numElts := by
        convert hmem_slot k₂ r₂ hr₂ using 1; exact Fin.ext hval
      have hkeq := hK_disj k₁ hk₁ k₂ hk₂ _ (hmem_slot k₁ r₁ hr₁) hmem₂
      subst hkeq; exact ⟨rfl, tripleSlot_injOn hJ k₁.isLt hr₁ hr₂ hval⟩
    · exact ⟨Subtype.mk.inj (eNotK.injective (GadgetItem.sInactive.inj heq)), hr₁.trans hr₂.symm⟩
    · rcases (GadgetItem.eUncovered.injEq ..).mp heq with ⟨hu, heq_occ⟩
      rcases fin_heq_apply_eq eOcc hu heq_occ with rfl
      exact ⟨rfl, tripleSlot_injOn hJ k₁.isLt hr₁ hr₂ (congrArg Fin.val hu)⟩
  have hslot_inj : Function.Injective slot := by
    rintro ⟨⟨k₁, r₁⟩, ⟨_ | _ | _ | _, hs₁⟩⟩ ⟨⟨k₂, r₂⟩, ⟨_ | _ | _ | _, hs₂⟩⟩ heq <;>
      first | (exfalso; omega) | dsimp only [slot] at heq
    all_goals try (cases heq; rfl)
    all_goals try (exfalso; dsimp only [extItem] at heq; split_ifs at heq; done)
    · obtain ⟨rfl, rfl⟩ := hext_inj k₁ r₁ k₂ r₂ heq; rfl
    · obtain ⟨rfl, hreq⟩ := GadgetItem.leftConn.inj heq
      have hr : r₁ = r₂ := by
        by_cases hk : k₁ ∈ K
        · simp only [ite_eq_left hk] at hreq; have hsub := congrArg (· - 1) hreq; simpa using hsub
        · simp only [ite_eq_right hk] at hreq; exact hreq
      subst hr; rfl
  have hcard_g : Fintype.card (GadgetItem J.numElts q t deg) = 12 * t :=
    card_gadgetItem_eq _ _ _ _ hqt (fun u ↦ hdeg u.val u.isLt)
      (by rw [Fin.sum_univ_eq_sum_range (fun u ↦ x3cElemDeg J u)]; exact sum_x3cElemDeg J hJ)
  let slotEquiv : (Fin t × Fin 4) × Fin 3 ≃ GadgetItem J.numElts q t deg :=
    Equiv.ofBijective slot ((Fintype.bijective_iff_injective_and_card slot).mpr
      ⟨hslot_inj, by simp [hcard_g]; ring⟩)
  refine (hasThreePartition_iff_of_equiv (gadgetItemEquiv J) (gadgetWeight J)
    (gadgetItemEquiv_weight J)).mpr ?_
  let eIdx : Fin t × Fin 4 ≃ Fin (x3cCoreInstance J).numTriples :=
    finProdFinEquiv.trans (finCongr (by rw [x3cCoreInstance_def]; ring))
  refine ⟨fun x ↦ eIdx (slotEquiv.symm x).1, fun j ↦ ?_⟩
  let kr := eIdx.symm j
  have hfun : Function.Injective (fun s ↦ slot (kr, s)) := fun s₁ s₂ h ↦
    (Prod.ext_iff.mp (@hslot_inj (kr, s₁) (kr, s₂) h)).2
  have hfib : Finset.univ.filter (fun x : GadgetItem J.numElts q t deg ↦
      eIdx (slotEquiv.symm x).1 = j) = (Finset.univ : Finset (Fin 3)).map ⟨_, hfun⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨(slotEquiv.symm x).2, by
        have hkr : kr = (slotEquiv.symm x).1 := (Equiv.symm_apply_eq eIdx).mpr hx.symm
        change slot (kr, (slotEquiv.symm x).2) = x; rw [hkr]; exact slotEquiv.apply_symm_apply x⟩,
      fun ⟨s, h⟩ ↦ by subst h; change eIdx (slotEquiv.symm (slotEquiv (kr, s))).1 = j; simp [kr]⟩
  rw [hfib, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map]
  refine ⟨rfl, ?_⟩; simp only [Fin.sum_univ_three]
  have hsumZ : ((gadgetWeight J (slot (kr, 0)) + gadgetWeight J (slot (kr, 1)) +
      gadgetWeight J (slot (kr, 2)) : ℕ) : ℤ) = ((3 * x3cShift J : ℕ) : ℤ) := by
    push_cast; rw [gadgetWeight_coe_int hJ, gadgetWeight_coe_int hJ, gadgetWeight_coe_int hJ]
    have hzero : ∀ c : Fin 5, gadgetDigit J (slot (kr, 0)) c + gadgetDigit J (slot (kr, 1)) c +
        gadgetDigit J (slot (kr, 2)) c = 0 := fun c ↦ by
      rcases kr with ⟨k, r⟩
      change gadgetDigit J (.rightRec k r) c + gadgetDigit J (extItem k r) c +
        gadgetDigit J (.leftConn k (if k ∈ K then r + 1 else r)) c = 0
      by_cases hk : k ∈ K <;> [rw [ite_eq_left hk]; rw [ite_eq_right hk]]
      · refine gadgetDigit_slot_sum_zero (extItem k r) k r true c (fun _ ↦ ?_) (fun h ↦ by cases h)
        by_cases hr0 : r = 0
        · exact Or.inl ⟨hr0, eK ⟨k, hk⟩, by simp [extItem, hk, hr0]⟩
        · exact Or.inr ⟨hr0, ⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩, rfl,
            by simp [extItem, hk, hr0]⟩
      · refine gadgetDigit_slot_sum_zero (extItem k r) k r false c (fun h ↦ by cases h) (fun _ ↦ ?_)
        by_cases hr0 : r = 0
        · exact Or.inl ⟨hr0, eNotK ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩,
            by simp [extItem, hk, hr0]⟩
        · exact Or.inr ⟨hr0, ⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩,
            eOcc _ ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ k, hmem_slot k r hr0⟩, hk⟩⟩, rfl, by simp [extItem, hk, hr0]⟩
    have hsum_d :
        (∑ c : Fin 5, gadgetDigit J (slot (kr, 0)) c * (x3cRadix J : ℤ) ^ c.val) +
        (∑ c : Fin 5, gadgetDigit J (slot (kr, 1)) c * (x3cRadix J : ℤ) ^ c.val) +
        (∑ c : Fin 5, gadgetDigit J (slot (kr, 2)) c * (x3cRadix J : ℤ) ^ c.val) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun c _ ↦ by rw [← add_mul, ← add_mul, hzero c, zero_mul]
    linarith
  exact Nat.cast_injective hsumZ

private def isGadgetRec {n₀ q t : ℕ} {deg : Fin n₀ → ℕ} : GadgetItem n₀ q t deg → Bool
  | .rightRec _ _ => true | _ => false

private def isGadgetLeft {n₀ q t : ℕ} {deg : Fin n₀ → ℕ} : GadgetItem n₀ q t deg → Bool
  | .leftConn _ _ => true | _ => false

private def isGadgetExt {n₀ q t : ℕ} {deg : Fin n₀ → ℕ} : GadgetItem n₀ q t deg → Bool
  | .sActive _ | .sInactive _ | .eCovered _ | .eUncovered _ _ => true | _ => false

private lemma card_filter_eq_four_mul {n₀ q t : ℕ} {deg : Fin n₀ → ℕ}
    (p : GadgetItem n₀ q t deg → Bool) (f : Fin t × Fin 4 → GadgetItem n₀ q t deg)
    (hinj : Function.Injective f) (hiff : ∀ x, p x = true ↔ ∃ a, f a = x) :
    (Finset.univ.filter fun x ↦ p x = true).card = 4 * t := by
  classical
  rw [show (Finset.univ.filter fun x ↦ p x = true) = Finset.univ.image f by ext x; simp [hiff x],
    Finset.card_image_of_injective _ hinj]; simp [mul_comm]

private lemma card_gadget_filter_ext {n₀ q t : ℕ} {deg : Fin n₀ → ℕ}
    (hcard_g : Fintype.card (GadgetItem n₀ q t deg) = 12 * t) :
    (Finset.univ.filter fun x : GadgetItem n₀ q t deg ↦ isGadgetExt x = true).card = 4 * t := by
  classical
  have hrec := card_filter_eq_four_mul isGadgetRec
    (fun p : Fin t × Fin 4 ↦ (GadgetItem.rightRec p.1 p.2 : GadgetItem n₀ q t deg))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := GadgetItem.rightRec.inj h; rfl)
    (fun x ↦ by cases x <;> simp [isGadgetRec])
  have hleft := card_filter_eq_four_mul isGadgetLeft
    (fun p : Fin t × Fin 4 ↦ (GadgetItem.leftConn p.1 p.2 : GadgetItem n₀ q t deg))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := GadgetItem.leftConn.inj h; rfl)
    (fun x ↦ by cases x <;> simp [isGadgetLeft])
  have hunion : (Finset.univ.filter fun x : GadgetItem n₀ q t deg ↦ isGadgetExt x = true) ∪
      (Finset.univ.filter fun x ↦ isGadgetLeft x = true) ∪
      (Finset.univ.filter fun x ↦ isGadgetRec x = true) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x <;> simp [isGadgetExt, isGadgetLeft, isGadgetRec]
  have hd1 : Disjoint (Finset.univ.filter fun x : GadgetItem n₀ q t deg ↦ isGadgetExt x = true)
      (Finset.univ.filter fun x ↦ isGadgetLeft x = true) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; cases x <;> simp [isGadgetExt, isGadgetLeft] at h1 h2
  have hd2 : Disjoint ((Finset.univ.filter fun x : GadgetItem n₀ q t deg ↦
      isGadgetExt x = true) ∪ (Finset.univ.filter fun x ↦ isGadgetLeft x = true))
      (Finset.univ.filter fun x ↦ isGadgetRec x = true) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> cases x <;> simp [isGadgetExt, isGadgetLeft, isGadgetRec] at h1 h2
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hrec, hleft,
    Finset.card_univ, hcard_g] at hc; omega

private lemma sound_fiber_digit_zero {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    (g : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val) →
      Fin (x3cCoreInstance J).numTriples)
    (hg : ∀ j : Fin (x3cCoreInstance J).numTriples,
      (Finset.univ.filter fun x ↦ g x = j).card = 3 ∧
        ∑ x ∈ Finset.univ.filter fun x ↦ g x = j, gadgetWeight J x = (x3cCoreInstance J).bound)
    (j : Fin (x3cCoreInstance J).numTriples) (c : Fin 5) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ g x = j), gadgetDigit J x c = 0 := by
  obtain ⟨hc, hs⟩ := hg j
  have hsZ : ∑ x ∈ Finset.univ.filter (fun x ↦ g x = j), (gadgetWeight J x : ℤ) =
      3 * (x3cShift J : ℤ) := by
    simpa [x3cCoreInstance_def] using (congrArg Nat.cast hs :
      ((∑ x ∈ Finset.univ.filter (fun x ↦ g x = j), gadgetWeight J x : ℕ) : ℤ) =
        (((x3cCoreInstance J).bound : ℕ) : ℤ))
  simp_rw [gadgetWeight_coe_int hJ] at hsZ
  rw [Finset.sum_add_distrib, Finset.sum_const, hc, nsmul_eq_mul, Finset.sum_comm] at hsZ
  push_cast at hsZ
  have hsum_zero : ∑ d : Fin 5, (∑ x ∈ Finset.univ.filter (fun x ↦ g x = j),
      gadgetDigit J x d) * (x3cRadix J : ℤ) ^ d.val = 0 := by
    have heq := Finset.sum_congr rfl fun d (_ : d ∈ (Finset.univ : Finset (Fin 5))) ↦
      (Finset.sum_mul (Finset.univ.filter (fun x ↦ g x = j))
        (fun x ↦ gadgetDigit J x d) ((x3cRadix J : ℤ) ^ d.val)).symm
    linarith
  have hWpos : (0 : ℤ) < x3cRadix J := by have := x3cRadix_ge J; omega
  have hbound : ∀ d : Fin 5, |∑ x ∈ Finset.univ.filter (fun x ↦ g x = j),
      gadgetDigit J x d| < (x3cRadix J : ℤ) := fun d ↦ by
    have hlt : ∑ x ∈ Finset.univ.filter (fun x ↦ g x = j), |gadgetDigit J x d| ≤
        ∑ _ ∈ Finset.univ.filter (fun x ↦ g x = j), ((x3cScale J : ℤ) - 1) :=
      Finset.sum_le_sum fun x _ ↦ by have := abs_gadgetDigit_lt hJ x d; omega
    rw [Finset.sum_const, hc, nsmul_eq_mul] at hlt; push_cast at hlt
    have hWN : 8 * (x3cScale J : ℤ) = x3cRadix J := by rw [x3cRadix_def]; push_cast; rfl
    have hN0 : (4 : ℤ) ≤ x3cScale J := by rw [x3cScale_def]; omega
    exact (Finset.abs_sum_le_sum_abs ..).trans_lt (by linarith)
  exact zero_carry_baseW_five hWpos _ hbound hsum_zero c

private lemma sound_fiber_decomp {J : ExactThreeCoverInstance} (hJ : J.IsWellFormed)
    (hqt : J.numElts / 3 ≤ J.triples.length) (hdeg : ∀ u < J.numElts, 1 ≤ x3cElemDeg J u)
    (g : GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val) →
      Fin (x3cCoreInstance J).numTriples)
    (hfib_digit : ∀ (j : Fin (x3cCoreInstance J).numTriples) (c : Fin 5),
      ∑ x ∈ Finset.univ.filter (fun x ↦ g x = j), gadgetDigit J x c = 0)
    (hcard3 : ∀ j, (Finset.univ.filter fun x ↦ g x = j).card = 3) :
    ∃ (X : Fin J.triples.length → Fin 4 →
        GadgetItem J.numElts (J.numElts / 3) J.triples.length (fun u ↦ x3cElemDeg J u.val))
      (π : Fin J.triples.length → Fin 4 → Fin 4),
      Function.Injective (fun p : Fin J.triples.length × Fin 4 ↦ g (.rightRec p.1 p.2)) ∧
      Function.Bijective (fun p : Fin J.triples.length × Fin 4 ↦ g (.rightRec p.1 p.2)) ∧
      (∀ k r, isGadgetExt (X k r) = true) ∧ (∀ k r, g (X k r) = g (.rightRec k r)) ∧
      (∀ k r, g (.leftConn k (π k r)) = g (.rightRec k r)) ∧
      (∀ k r x, g x = g (.rightRec k r) → isGadgetExt x = true → x = X k r) ∧
      (∀ k r (c : Fin 5), gadgetDigit J (.rightRec k r) c + gadgetDigit J (X k r) c +
        gadgetDigit J (.leftConn k (π k r)) c = 0) := by
  classical
  let fiber (j : Fin (x3cCoreInstance J).numTriples) := Finset.univ.filter fun x ↦ g x = j
  have hrec_card : ∀ j, ((fiber j).filter fun x ↦ isGadgetRec x = true).card = 1 := fun j ↦ by
    have h4 := hfib_digit j 4
    have hd4 : ∀ x, gadgetDigit J x 4 = if isGadgetRec x = true then -2 else 1 := fun x ↦ by
      cases x with | rightRec _ r => fin_cases r <;> rfl | _ => rfl
    simp_rw [hd4] at h4
    have hpart := Finset.sum_filter_add_sum_filter_not (fiber j) (fun x ↦ isGadgetRec x = true)
      (fun x ↦ if isGadgetRec x = true then (-2 : ℤ) else 1)
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2,
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2] at hpart
    simp only [Finset.sum_const, nsmul_eq_mul] at hpart
    have hcs := Finset.card_filter_add_card_filter_not (s := fiber j) (fun x ↦ isGadgetRec x = true)
    have hcard_j : (fiber j).card = 3 := hcard3 j
    change ∑ x ∈ fiber j, (if isGadgetRec x = true then (-2 : ℤ) else 1) = 0 at h4; omega
  let jOf (k : Fin J.triples.length) (r : Fin 4) := g (.rightRec k r)
  have hjOf_inj : Function.Injective (fun p : Fin J.triples.length × Fin 4 ↦ jOf p.1 p.2) := by
    rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ heq
    have h1 : GadgetItem.rightRec k₁ r₁ ∈ (fiber (jOf k₁ r₁)).filter fun x ↦
        isGadgetRec x = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have h2 : GadgetItem.rightRec k₂ r₂ ∈ (fiber (jOf k₁ r₁)).filter fun x ↦
        isGadgetRec x = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩, rfl⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hrec_card (jOf k₁ r₁))
    rw [hy, Finset.mem_singleton] at h1 h2
    obtain ⟨rfl, rfl⟩ := GadgetItem.rightRec.inj (h1.trans h2.symm); rfl
  have hjOf_bij : Function.Bijective (fun p : Fin J.triples.length × Fin 4 ↦ jOf p.1 p.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hjOf_inj, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        x3cCoreInstance_def]; dsimp only; ring⟩
  have hext_le : ∀ k r, ((fiber (jOf k r)).filter fun x ↦ isGadgetExt x = true).card ≤ 1 := by
    intro k r; by_contra hgt
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega :
      1 < ((fiber (jOf k r)).filter fun x ↦ isGadgetExt x = true).card)
    rcases Finset.mem_filter.mp hy with ⟨hyf, hye⟩; rcases Finset.mem_filter.mp hz with ⟨hzf, hze⟩
    have hry : GadgetItem.rightRec k r ≠ y := fun h ↦ by subst h; cases hye
    have hrz : GadgetItem.rightRec k r ≠ z := fun h ↦ by subst h; cases hze
    have hfib_eq : fiber (jOf k r) = {.rightRec k r, y, z} :=
      (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact hyf
        · exact hzf)
        (by rw [Finset.card_insert_of_notMem (by simp [hry, hrz]),
          Finset.card_pair hyz, hcard3 (jOf k r)])).symm
    have hd2 := hfib_digit (jOf k r) 2; change ∑ x ∈ fiber (jOf k r), gadgetDigit J x 2 = 0 at hd2
    rw [hfib_eq, Finset.sum_insert (by simp [hry, hrz]), Finset.sum_pair hyz] at hd2
    have hdy : gadgetDigit J y 2 = 0 := by cases y <;> first | rfl | cases hye
    have hdz : gadgetDigit J z 2 = 0 := by cases z <;> first | rfl | cases hze
    have hdr : gadgetDigit J (.rightRec k r) 2 = -((k.val : ℤ) + 1) := by fin_cases r <;> rfl
    rw [hdy, hdz, hdr] at hd2; omega
  have hcard_g : Fintype.card (GadgetItem J.numElts (J.numElts / 3) J.triples.length
      (fun u ↦ x3cElemDeg J u.val)) = 12 * J.triples.length :=
    card_gadgetItem_eq _ _ _ _ hqt (fun u ↦ hdeg u.val u.isLt)
      (by rw [Fin.sum_univ_eq_sum_range (fun u ↦ x3cElemDeg J u)]; exact sum_x3cElemDeg J hJ)
  have hext_sum : ∑ p : Fin J.triples.length × Fin 4,
      ((fiber (jOf p.1 p.2)).filter fun x ↦ isGadgetExt x = true).card = 4 * J.triples.length := by
    have hbi : (Finset.univ.filter fun x : GadgetItem J.numElts (J.numElts / 3) J.triples.length
        (fun u ↦ x3cElemDeg J u.val) ↦ isGadgetExt x = true) =
        (Finset.univ : Finset (Fin J.triples.length × Fin 4)).biUnion
          fun p ↦ (fiber (jOf p.1 p.2)).filter fun x ↦ isGadgetExt x = true := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
      exact ⟨fun hx ↦ let ⟨p, hp⟩ := hjOf_bij.2 (g x); ⟨p, hp.symm, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [← card_gadget_filter_ext hcard_g, hbi, Finset.card_biUnion fun p₁ _ p₂ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      exact hne (hjOf_inj ((Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2))]
  have hext_card : ∀ k r, ((fiber (jOf k r)).filter fun x ↦ isGadgetExt x = true).card = 1 := by
    intro k r; by_contra hne
    have hsum_lt := (Finset.sum_lt_sum (fun p _ ↦ hext_le p.1 p.2)
      ⟨(k, r), Finset.mem_univ _, lt_of_le_of_ne (hext_le k r) hne⟩).trans_eq
        (by simp [mul_comm] : (∑ _ : Fin J.triples.length × Fin 4, 1) = 4 * J.triples.length)
    omega
  have htriple : ∀ k r, ∃ (X : GadgetItem J.numElts (J.numElts / 3) J.triples.length
      (fun u ↦ x3cElemDeg J u.val)) (r' : Fin 4),
      isGadgetExt X = true ∧ g X = jOf k r ∧ g (.leftConn k r') = jOf k r ∧
      (∀ x, g x = jOf k r → isGadgetExt x = true → x = X) ∧
      ∀ c : Fin 5, gadgetDigit J (.rightRec k r) c + gadgetDigit J X c +
        gadgetDigit J (.leftConn k r') c = 0 := by
    intro k r; obtain ⟨X, hXeq⟩ := Finset.card_eq_one.mp (hext_card k r)
    rcases Finset.mem_filter.mp (hXeq ▸ Finset.mem_singleton_self X) with ⟨hXf, hXe⟩
    have hgX : g X = jOf k r := (Finset.mem_filter.mp hXf).2
    have hX_uniq : ∀ x, g x = jOf k r → isGadgetExt x = true → x = X := fun x hx hxe ↦
      (hXeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hxe⟩ :
        x ∈ ({X} : Finset _)) |> Finset.mem_singleton.mp
    have hrec_mem : GadgetItem.rightRec k r ∈ fiber (jOf k r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hneRX : GadgetItem.rightRec k r ≠ X := fun h ↦ by subst h; cases hXe
    let rem := ((fiber (jOf k r)).erase (.rightRec k r)).erase X
    obtain ⟨L, hLeq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hneRX.symm, hXf⟩),
        Finset.card_erase_of_mem hrec_mem, hcard3 (jOf k r)] : rem.card = 1)
    have hL_mem : L ∈ rem := hLeq ▸ Finset.mem_singleton_self L
    have hL_ne_X : L ≠ X := (Finset.mem_erase.mp hL_mem).1
    have hL_ne_R : L ≠ .rightRec k r := (Finset.mem_erase.mp (Finset.mem_erase.mp hL_mem).2).1
    have hLf : L ∈ fiber (jOf k r) := (Finset.mem_erase.mp (Finset.mem_erase.mp hL_mem).2).2
    have hgL : g L = jOf k r := (Finset.mem_filter.mp hLf).2
    obtain ⟨k', r', rfl⟩ : ∃ k' r', L = GadgetItem.leftConn k' r' := by
      cases hL : L with
      | leftConn k' r' => exact ⟨k', r', rfl⟩
      | rightRec _ _ =>
        exfalso
        have hL_in : L ∈ (fiber (jOf k r)).filter fun x ↦ isGadgetRec x = true :=
          Finset.mem_filter.mpr ⟨hLf, by simp [hL, isGadgetRec]⟩
        have hR_in : GadgetItem.rightRec k r ∈ (fiber (jOf k r)).filter fun x ↦
            isGadgetRec x = true := Finset.mem_filter.mpr ⟨hrec_mem, rfl⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hrec_card (jOf k r))
        rw [hy, Finset.mem_singleton] at hL_in hR_in; exact hL_ne_R (hL_in.trans hR_in.symm)
      | _ => exfalso; exact hL_ne_X (hX_uniq L hgL (by simp [hL, isGadgetExt]))
    have hfib_eq : fiber (jOf k r) = {.rightRec k r, X, .leftConn k' r'} :=
      (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hneRX, hL_ne_R.symm]),
          Finset.card_pair hL_ne_X.symm, hcard3 (jOf k r)])).symm
    have hk_eq : k' = k := by
      have hd2 := hfib_digit (jOf k r) 2; change ∑ x ∈ fiber (jOf k r), gadgetDigit J x 2 = 0 at hd2
      rw [hfib_eq, Finset.sum_insert (by simp [hneRX, hL_ne_R.symm]),
        Finset.sum_pair hL_ne_X.symm] at hd2
      have hdx : gadgetDigit J X 2 = 0 := by cases X <;> first | rfl | cases hXe
      have hdr : gadgetDigit J (.rightRec k r) 2 = -((k.val : ℤ) + 1) := by fin_cases r <;> rfl
      have hdl : gadgetDigit J (.leftConn k' r') 2 = (k'.val : ℤ) + 1 := rfl
      rw [hdx, hdr, hdl] at hd2; exact Fin.ext (by omega)
    subst k'; refine ⟨X, r', hXe, hgX, hgL, hX_uniq, fun c ↦ ?_⟩
    have hd := hfib_digit (jOf k r) c; change ∑ x ∈ fiber (jOf k r), gadgetDigit J x c = 0 at hd
    rw [hfib_eq, Finset.sum_insert (by simp [hneRX, hL_ne_R.symm]),
      Finset.sum_pair hL_ne_X.symm] at hd; linarith
  exact ⟨fun k r ↦ Classical.choose (htriple k r),
    fun k r ↦ Classical.choose (Classical.choose_spec (htriple k r)), hjOf_inj, hjOf_bij,
    fun k r ↦ (Classical.choose_spec (Classical.choose_spec (htriple k r))).1,
    fun k r ↦ (Classical.choose_spec (Classical.choose_spec (htriple k r))).2.1,
    fun k r ↦ (Classical.choose_spec (Classical.choose_spec (htriple k r))).2.2.1,
    fun k r ↦ (Classical.choose_spec (Classical.choose_spec (htriple k r))).2.2.2.1,
    fun k r ↦ (Classical.choose_spec (Classical.choose_spec (htriple k r))).2.2.2.2⟩

private lemma x3cCoreInstance_sound {J : ExactThreeCoverInstance}
    (hcore : x3cIsCoreRegime J = true) (hp : (x3cCoreInstance J).HasThreePartition) :
    J.HasExactCover := by
  classical
  obtain ⟨hJ, _, hqt, hdeg⟩ := x3cIsCoreRegime_eq_true_iff.mp hcore
  let q := J.numElts / 3; let t := J.triples.length
  let deg : Fin J.numElts → ℕ := fun u ↦ x3cElemDeg J u.val
  rcases (hasThreePartition_iff_of_equiv (gadgetItemEquiv J) (gadgetWeight J)
    (gadgetItemEquiv_weight J)).mp hp with ⟨g, hg⟩
  have hfib_digit := sound_fiber_digit_zero hJ g fun j ↦ by simpa [x3cCoreInstance_def] using hg j
  obtain ⟨X, π, hjOf_inj, hjOf_bij, hX_ext, hgX, hgL, hX_uniq, hdigit_triple⟩ :=
    sound_fiber_decomp hJ hqt hdeg g hfib_digit (fun j ↦ (hg j).1)
  have hπ_inj : ∀ k : Fin t, Function.Injective (π k) := fun k r₁ r₂ h ↦
    (Prod.ext_iff.mp (@hjOf_inj (k, r₁) (k, r₂) ((hgL k r₁).symm.trans
      ((congrArg (fun x ↦ g (.leftConn k x)) h).trans (hgL k r₂))))).2
  have hX_inj : ∀ k₁ r₁ k₂ r₂, X k₁ r₁ = X k₂ r₂ → k₁ = k₂ ∧ r₁ = r₂ := fun k₁ r₁ k₂ r₂ h ↦
    Prod.ext_iff.mp (@hjOf_inj (k₁, r₁) (k₂, r₂)
      ((hgX k₁ r₁).symm.trans ((congrArg g h).trans (hgX k₂ r₂))))
  have hX_zero : ∀ k : Fin t, (∃ i : Fin q, X k 0 = .sActive i) ∨
      (∃ i : Fin (t - q), X k 0 = .sInactive i) := fun k ↦ by
    have hd0 := hdigit_triple k 0 0; have hxe := hX_ext k 0
    cases hX : X k 0 with
    | sActive i => exact Or.inl ⟨i, rfl⟩ | sInactive i => exact Or.inr ⟨i, rfl⟩
    | eCovered _ | eUncovered _ _ => rw [hX] at hd0; simp [gadgetDigit] at hd0
    | leftConn _ _ | rightRec _ _ => rw [hX] at hxe; cases hxe
  have hfin_nz : ∀ r : Fin 4, r ≠ 0 → r = 1 ∨ r = 2 ∨ r = 3 := fun r hr ↦ by
    fin_cases r <;> [exact absurd rfl hr; exact Or.inl rfl;
      exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  have hX_slot : ∀ k : Fin t, ∀ r : Fin 4, r ≠ 0 →
      (∃ u : Fin J.numElts, u.val = tripleSlot J k.val r.val ∧ X k r = .eCovered u) ∨
      (∃ (u : Fin J.numElts) (j : Fin (deg u - 1)),
        u.val = tripleSlot J k.val r.val ∧ X k r = .eUncovered u j) := by
    intro k r hr
    have hslot_eq : ∀ u : Fin J.numElts, gadgetDigit J (.rightRec k r) 1 + ((u.val : ℤ) + 1) +
        gadgetDigit J (.leftConn k (π k r)) 1 = 0 → u.val = tripleSlot J k.val r.val := fun u h ↦ by
      rcases hfin_nz r hr with rfl | rfl | rfl
      · change (-((tripleA1 J k.val : ℤ) + 1)) + ((u.val : ℤ) + 1) + 0 = 0 at h
        change u.val = tripleA1 J k.val; omega
      · change (-((tripleA2 J k.val : ℤ) + 1)) + ((u.val : ℤ) + 1) + 0 = 0 at h
        change u.val = tripleA2 J k.val; omega
      · change (-((tripleA3 J k.val : ℤ) + 1)) + ((u.val : ℤ) + 1) + 0 = 0 at h
        change u.val = tripleA3 J k.val; omega
    have hd0 := hdigit_triple k r 0; have hd1 := hdigit_triple k r 1; have hxe := hX_ext k r
    cases hX : X k r with
    | sActive _ | sInactive _ =>
      rw [hX] at hd0; rcases hfin_nz r hr with rfl | rfl | rfl <;> simp [gadgetDigit] at hd0
    | eCovered u => rw [hX] at hd1; exact Or.inl ⟨u, hslot_eq u hd1, rfl⟩
    | eUncovered u j => rw [hX] at hd1; exact Or.inr ⟨u, j, hslot_eq u hd1, rfl⟩
    | leftConn _ _ | rightRec _ _ => rw [hX] at hxe; cases hxe
  have hX_active : ∀ k : Fin t, (∃ i : Fin q, X k 0 = .sActive i) → ∀ r : Fin 4, r ≠ 0 →
      X k r = .eCovered ⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩ := by
    intro k ⟨i, hi⟩
    have hpi0 : π k 0 = 1 := x3cRho_fin_inj (by
      have h0 := hdigit_triple k 0 3; rw [hi] at h0
      change (0 : ℤ) + (-3) + (x3cRho (π k 0).val : ℤ) = 0 at h0
      rw [Fin.val_one, x3cRho_one]; omega)
    have step_cov : ∀ r : Fin 4, r ≠ 0 → π k r ≠ r →
        X k r = .eCovered ⟨tripleSlot J k.val r.val, tripleSlot_lt hJ k.isLt r.val⟩ ∧
          (x3cRho (π k r).val : ℤ) = (x3cRho r.val : ℤ) - 1 := by
      intro r hr hpi_ne; have hdr := hdigit_triple k r 3
      rcases hX_slot k r hr with ⟨u, hu, hXu⟩ | ⟨u, j, hu, hXu⟩
      · refine ⟨hXu.trans (congrArg GadgetItem.eCovered (Fin.ext hu)), ?_⟩
        rw [hXu] at hdr
        rcases hfin_nz r hr with rfl | rfl | rfl <;> (simp [gadgetDigit, x3cRho] at hdr ⊢; omega)
      · exfalso; rw [hXu] at hdr
        exact hpi_ne (x3cRho_fin_inj (by
          rcases hfin_nz r hr with rfl | rfl | rfl <;>
            (simp [gadgetDigit, x3cRho] at hdr ⊢; omega)))
    have h1 := step_cov 1 (by decide) fun h ↦ by have := hπ_inj k (h.trans hpi0.symm); simp at this
    have hpi1 : π k 1 = 2 := x3cRho_fin_inj (by
      have h1r := h1.2; rw [Fin.val_one, x3cRho_one] at h1r; rw [Fin.val_two, x3cRho_two]; omega)
    have h2 := step_cov 2 (by decide) fun h ↦ by have := hπ_inj k (h.trans hpi1.symm); simp at this
    have hpi2 : π k 2 = 3 := x3cRho_fin_inj (by
      have h2r := h2.2; rw [Fin.val_two, x3cRho_two] at h2r
      rw [show (3 : Fin 4).val = 3 from rfl, x3cRho_three]; omega)
    have h3 := step_cov 3 (by decide) fun h ↦ by have := hπ_inj k (h.trans hpi2.symm); simp at this
    intro r hr; fin_cases r <;> [exact absurd rfl hr; exact h1.1; exact h2.1; exact h3.1]
  have hX_inactive : ∀ k : Fin t, (∃ i : Fin (t - q), X k 0 = .sInactive i) →
      ∀ r : Fin 4, r ≠ 0 → ¬ ∃ u, X k r = .eCovered u := by
    intro k ⟨i, hi⟩
    have hpi0 : π k 0 = 0 := x3cRho_fin_inj (by
      have h0 := hdigit_triple k 0 3; rw [hi] at h0
      change (0 : ℤ) + 0 + (x3cRho (π k 0).val : ℤ) = 0 at h0
      rw [Fin.val_zero, x3cRho_zero]; omega)
    have step_uncov : ∀ r : Fin 4, r ≠ 0 → (x3cRho (π k r).val : ℤ) ≠ (x3cRho r.val : ℤ) - 1 →
        (¬ ∃ u, X k r = .eCovered u) ∧ π k r = r := by
      intro r hr hforb; have hdr := hdigit_triple k r 3
      rcases hX_slot k r hr with ⟨u, _, hXu⟩ | ⟨u, j, _, hXu⟩
      · exfalso; rw [hXu] at hdr; apply hforb
        rcases hfin_nz r hr with rfl | rfl | rfl <;> (simp [gadgetDigit, x3cRho] at hdr ⊢; omega)
      · refine ⟨(fun ⟨u', hcov⟩ ↦ by rw [hXu] at hcov; cases hcov), ?_⟩
        rw [hXu] at hdr; refine x3cRho_fin_inj ?_
        rcases hfin_nz r hr with rfl | rfl | rfl <;> (simp [gadgetDigit, x3cRho] at hdr ⊢; omega)
    have h3 := step_uncov 3 (by decide) fun h ↦ by
      have := hπ_inj k ((x3cRho_fin_inj (by simpa [x3cRho] using h)).trans hpi0.symm); simp at this
    have h2 := step_uncov 2 (by decide) fun h ↦ by
      have := hπ_inj k ((x3cRho_fin_inj (by simpa [x3cRho] using h)).trans h3.2.symm); simp at this
    have h1 := step_uncov 1 (by decide) fun h ↦ by
      have := hπ_inj k ((x3cRho_fin_inj (by simpa [x3cRho] using h)).trans h2.2.symm); simp at this
    intro r hr; fin_cases r <;> [exact absurd rfl hr; exact h1.1; exact h2.1; exact h3.1]
  let K : Finset (Fin t) := Finset.univ.filter fun k ↦ ∃ i : Fin q, X k 0 = .sActive i
  let C : Finset (Finset (Fin J.numElts)) :=
      K.image fun k ↦ (J.triples[k.val]'k.isLt).toFinset J.numElts
  refine ⟨C, fun S hS ↦ ?_, fun u ↦ ?_⟩
  · rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
    exact ExactThreeCoverInstance.mem_collection_iff.mpr
      ⟨J.triples[k.val]'k.isLt, List.getElem_mem k.isLt, rfl⟩
  · obtain ⟨⟨k₀, r₀⟩, hk₀⟩ := hjOf_bij.2 (g (.eCovered u))
    have hX_eq : X k₀ r₀ = .eCovered u := (hX_uniq k₀ r₀ (.eCovered u) hk₀.symm rfl).symm
    have hr₀ : r₀ ≠ 0 := fun h ↦ by
      subst h; rcases hX_zero k₀ with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [hi] at hX_eq <;> cases hX_eq
    have hk₀K : k₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rcases hX_zero k₀ with hact | hinact
      · exact hact
      · exact absurd ⟨u, hX_eq⟩ (hX_inactive k₀ hinact r₀ hr₀)⟩
    have hu_in_k₀ : u ∈ (J.triples[k₀.val]'k₀.isLt).toFinset J.numElts := by
      rcases hX_slot k₀ r₀ hr₀ with ⟨u', hu', hXu'⟩ | ⟨_, _, _, hXu'⟩
      · rw [hX_eq] at hXu'
        have hu_val : u.val = tripleSlot J k₀.val r₀.val :=
          (congrArg Fin.val (GadgetItem.eCovered.inj hXu')).trans hu'
        rw [ExactThreeCoverTriple.mem_toFinset_iff, ← tripleA1_of_lt k₀.isLt,
          ← tripleA2_of_lt k₀.isLt, ← tripleA3_of_lt k₀.isLt, hu_val]
        rcases hfin_nz r₀ hr₀ with rfl | rfl | rfl <;> simp [tripleSlot]
      · rw [hX_eq] at hXu'; cases hXu'
    refine ⟨(J.triples[k₀.val]'k₀.isLt).toFinset J.numElts,
      ⟨Finset.mem_image.mpr ⟨k₀, hk₀K, rfl⟩, hu_in_k₀⟩, fun S' ⟨hS'C, huS'⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp hS'C with ⟨k', hk'K, rfl⟩
    have hk'act : ∃ i : Fin q, X k' 0 = .sActive i := (Finset.mem_filter.mp hk'K).2
    rw [ExactThreeCoverTriple.mem_toFinset_iff, ← tripleA1_of_lt k'.isLt,
      ← tripleA2_of_lt k'.isLt, ← tripleA3_of_lt k'.isLt] at huS'
    obtain ⟨r', hr'0, hu_slot⟩ : ∃ r' : Fin 4, r' ≠ 0 ∧ u.val = tripleSlot J k'.val r'.val := by
      rcases huS' with h1 | h2 | h3 <;> [exact ⟨1, by decide, h1⟩;
        exact ⟨2, by decide, h2⟩; exact ⟨3, by decide, h3⟩]
    have hX_eq' : X k' r' = .eCovered u := by
      rw [hX_active k' hk'act r' hr'0]; congr 1; exact Fin.ext hu_slot.symm
    rw [(hX_inj k' r' k₀ r₀ (hX_eq'.trans hX_eq.symm)).1]

/-- Exact equisatisfiability of `exactThreeCoverToThreePartition` into `threePartitionLanguage`
relative to `exactThreeCoverLanguage`. -/
theorem exactThreeCoverToThreePartition_mem_iff (J : ExactThreeCoverInstance) :
    exactThreeCoverToThreePartition J ∈ threePartitionLanguage ↔ J ∈ exactThreeCoverLanguage := by
  rw [mem_threePartitionLanguage_iff, mem_exactThreeCoverLanguage_iff]
  by_cases h1 : x3cIsYesTrivial J = true
  · rw [exactThreeCoverToThreePartition_of_yesTrivial h1]
    obtain ⟨hJ, hn0⟩ := x3cIsYesTrivial_eq_true_iff.mp h1
    refine ⟨fun _ ↦ ⟨hJ, ∅, Finset.empty_subset _, fun x ↦ by
      have : x.val < 0 := hn0 ▸ x.isLt; omega⟩, fun _ ↦ yesWitnessThreePartition_mem⟩
  · have h1f : x3cIsYesTrivial J = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : x3cIsCoreRegime J = true
    · rw [exactThreeCoverToThreePartition_of_core h2]
      have hJ := (x3cIsCoreRegime_eq_true_iff.mp h2).1
      exact ⟨fun ⟨_, hp⟩ ↦ ⟨hJ, x3cCoreInstance_sound h2 hp⟩,
        fun ⟨_, hcov⟩ ↦ ⟨x3cCoreInstance_isWellFormed h2, x3cCoreInstance_complete h2 hcov⟩⟩
    · rw [exactThreeCoverToThreePartition_of_noTrivial h1f (Bool.eq_false_iff.mpr h2)]
      refine ⟨fun h ↦ absurd h noWitnessThreePartition_not_mem, fun ⟨hJ, hcov⟩ ↦ ?_⟩
      exfalso; by_cases hn0 : J.numElts = 0
      · exact h1 (x3cIsYesTrivial_eq_true_iff.mpr ⟨hJ, hn0⟩)
      · exact h2 (x3cIsCoreRegime_eq_true_iff.mpr ⟨hJ, hn0,
          triples_length_ge_of_exactCover hJ hcov,
          fun _ hu ↦ one_le_x3cElemDeg_of_exactCover hcov hu⟩)

/-- Exact equisatisfiability of `exactThreeCoverToThreePartition` restricted to canonical X3C
instances. -/
theorem exactThreeCoverToThreePartition_mem_canonical_iff {J : ExactThreeCoverInstance}
    (hJ : J.IsCanonical) :
    exactThreeCoverToThreePartition J ∈ threePartitionLanguage ↔
      J ∈ canonicalExactThreeCoverLanguage := by
  rw [exactThreeCoverToThreePartition_mem_iff, mem_exactThreeCoverLanguage_iff,
    mem_canonicalExactThreeCoverLanguage_iff]
  exact ⟨fun h ↦ ⟨hJ, h.2⟩, fun h ↦ ⟨hJ.1, h.2⟩⟩

end Computability
