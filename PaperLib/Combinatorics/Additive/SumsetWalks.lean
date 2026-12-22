module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Sumset Bipartite Walk Counting

Given finite subsets `A, B, C` of an additive commutative group `G`, the sumset bipartite graph
`Finset.sumsetBipartiteGraph A B C` on `↥A ⊕ ↥B` joins `Sum.inl a` and `Sum.inr b` whenever
`(a : G) + (b : G) ∈ C`. Counting fixed-length walks in this bipartite graph via alternating edge
sums yields polynomial upper bounds on `#(A + B)` (for odd walk lengths) and `#(B - B)` (for even
walk lengths) in terms of `#C`, together with degree-based lower bounds on counts of walks of
length `2` and `3`.

## Main declarations

* `Finset.sumsetBipartiteGraph`, `Finset.sumsetBipartiteGraph_def`,
  `Finset.sumsetBipartiteGraph_adj_inl_inr`, `Finset.sumsetBipartiteGraph_adj_inr_inl`,
  `Finset.not_sumsetBipartiteGraph_adj_inl_inl`, `Finset.not_sumsetBipartiteGraph_adj_inr_inr`,
  `Finset.instDecidableRelSumsetBipartiteGraphAdj`: canonical bipartite graph on `↥A ⊕ ↥B` whose
  edges encode `(a : G) + (b : G) ∈ C`, with decidable adjacency and degree formulas.
* `Finset.card_add_mul_le_pow_of_odd_walks`, `Finset.card_add_le_pow_div_of_odd_walks`,
  `Finset.card_add_subset_mul_le_pow_of_odd_walks`,
  `Finset.card_add_subset_le_pow_div_of_odd_walks`: odd-length walk-counting upper bounds on
  `#(A + B)` and `#(A' + B')`.
* `Finset.card_sub_mul_le_pow_of_even_walks`, `Finset.card_sub_le_pow_div_of_even_walks`,
  `Finset.card_sub_left_mul_le_pow_of_even_walks`,
  `Finset.card_sub_left_le_pow_div_of_even_walks`: even-length walk-counting upper bounds on
  `#(B - B)` and `#(A - A)`.
* `Finset.le_card_finsetWalkLength_two_inr`, `Finset.two_mul_sub_le_card_finsetWalkLength_two_inr`,
  `Finset.two_mul_sub_le_card_finsetWalkLength_two_inl`,
  `Finset.le_card_finsetWalkLength_three_of_degree_inr`,
  `Finset.le_card_finsetWalkLength_three_of_degree_inl`,
  `Finset.mul_two_mul_sub_le_card_finsetWalkLength_three`: degree-based lower bounds on counts of
  walks of length `2` and `3`.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace Finset

/-! ### Sumset Bipartite Graph -/

section BipartiteGraph

variable {G : Type*} [AddCommGroup G]

/-- The bipartite simple graph on `↥A ⊕ ↥B` in which `Sum.inl a` and `Sum.inr b` are adjacent
if and only if `(a : G) + (b : G) ∈ C`, with no edges inside `↥A` or inside `↥B`. -/
def sumsetBipartiteGraph (A B C : Finset G) : SimpleGraph (↥A ⊕ ↥B) where
  Adj
    | Sum.inl a, Sum.inr b => (a : G) + (b : G) ∈ C
    | Sum.inr b, Sum.inl a => (a : G) + (b : G) ∈ C
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of `Finset.sumsetBipartiteGraph`. -/
theorem sumsetBipartiteGraph_def (A B C : Finset G) :
    sumsetBipartiteGraph A B C =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl a, Sum.inr b => (a : G) + (b : G) ∈ C
          | Sum.inr b, Sum.inl a => (a : G) + (b : G) ∈ C
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } :=
  rfl

/-- Adjacency between a left vertex `Sum.inl a` and a right vertex `Sum.inr b` in
`Finset.sumsetBipartiteGraph`. -/
@[simp, grind =]
theorem sumsetBipartiteGraph_adj_inl_inr (A B C : Finset G) (a : ↥A) (b : ↥B) :
    (sumsetBipartiteGraph A B C).Adj (Sum.inl a) (Sum.inr b) ↔ (a : G) + (b : G) ∈ C :=
  Iff.rfl

/-- Adjacency between a right vertex `Sum.inr b` and a left vertex `Sum.inl a` in
`Finset.sumsetBipartiteGraph`. -/
@[simp, grind =]
theorem sumsetBipartiteGraph_adj_inr_inl (A B C : Finset G) (b : ↥B) (a : ↥A) :
    (sumsetBipartiteGraph A B C).Adj (Sum.inr b) (Sum.inl a) ↔ (a : G) + (b : G) ∈ C :=
  Iff.rfl

/-- Left vertices are pairwise non-adjacent in `Finset.sumsetBipartiteGraph`. -/
@[simp, grind .]
theorem not_sumsetBipartiteGraph_adj_inl_inl (A B C : Finset G) (a a' : ↥A) :
    ¬(sumsetBipartiteGraph A B C).Adj (Sum.inl a) (Sum.inl a') :=
  id

/-- Right vertices are pairwise non-adjacent in `Finset.sumsetBipartiteGraph`. -/
@[simp, grind .]
theorem not_sumsetBipartiteGraph_adj_inr_inr (A B C : Finset G) (b b' : ↥B) :
    ¬(sumsetBipartiteGraph A B C).Adj (Sum.inr b) (Sum.inr b') :=
  id

/-- Decidable adjacency on `Finset.sumsetBipartiteGraph` when `G` has decidable equality. -/
instance instDecidableRelSumsetBipartiteGraphAdj [DecidableEq G] (A B C : Finset G) :
    DecidableRel (sumsetBipartiteGraph A B C).Adj
  | Sum.inl a, Sum.inr b => inferInstanceAs (Decidable ((a : G) + (b : G) ∈ C))
  | Sum.inr b, Sum.inl a => inferInstanceAs (Decidable ((a : G) + (b : G) ∈ C))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

private def sumsetVertexVal {A B : Finset G} : ↥A ⊕ ↥B → G
  | Sum.inl a => (a : G)
  | Sum.inr b => (b : G)

private lemma sumsetVertexVal_add_mem_of_adj {A B C : Finset G} {u v : ↥A ⊕ ↥B}
    (h : (sumsetBipartiteGraph A B C).Adj u v) :
    sumsetVertexVal u + sumsetVertexVal v ∈ C := by
  cases u with
  | inl a =>
    cases v with
    | inl _ => exact False.elim h
    | inr b => exact h
  | inr b =>
    cases v with
    | inl a =>
      change (b : G) + (a : G) ∈ C
      rw [add_comm]
      exact h
    | inr _ => exact False.elim h

private lemma adj_right_unique_of_add_eq {A B C : Finset G} {u v₁ v₂ : ↥A ⊕ ↥B}
    (h₁ : (sumsetBipartiteGraph A B C).Adj u v₁)
    (h₂ : (sumsetBipartiteGraph A B C).Adj u v₂)
    (heq : sumsetVertexVal u + sumsetVertexVal v₁ = sumsetVertexVal u + sumsetVertexVal v₂) :
    v₁ = v₂ := by
  have hv : sumsetVertexVal v₁ = sumsetVertexVal v₂ := add_left_cancel heq
  cases u with
  | inl _ =>
    cases v₁ with
    | inl _ => exact False.elim h₁
    | inr b₁ =>
      cases v₂ with
      | inl _ => exact False.elim h₂
      | inr b₂ => exact congrArg Sum.inr (Subtype.ext hv)
  | inr _ =>
    cases v₁ with
    | inr _ => exact False.elim h₁
    | inl a₁ =>
      cases v₂ with
      | inr _ => exact False.elim h₂
      | inl a₂ => exact congrArg Sum.inl (Subtype.ext hv)

private def walkEdgeSums {A B C : Finset G} :
    ∀ {k : ℕ} {u v : ↥A ⊕ ↥B} (p : (sumsetBipartiteGraph A B C).Walk u v),
      p.length = k → Fin k → ↥C
  | 0, _, _, _, _ => Fin.elim0
  | _ + 1, _, _, .cons h q, hlen =>
    Fin.cons ⟨sumsetVertexVal _ + sumsetVertexVal _, sumsetVertexVal_add_mem_of_adj h⟩
      (walkEdgeSums q (Nat.succ.inj hlen))

private lemma alternatingSum_walkEdgeSums {A B C : Finset G} :
    ∀ {k : ℕ} {u v : ↥A ⊕ ↥B} (p : (sumsetBipartiteGraph A B C).Walk u v) (hp : p.length = k),
      (∑ i : Fin k, (-1 : ℤ) ^ (i : ℕ) • (walkEdgeSums p hp i : G)) =
        sumsetVertexVal u - (-1 : ℤ) ^ k • sumsetVertexVal v
  | 0, _, _, .nil, _ => by simp
  | k + 1, u, v, .cons (v := w) h q, hp => by
    rw [Fin.sum_univ_succ]
    have ih := alternatingSum_walkEdgeSums q (Nat.succ.inj hp)
    have htail :
        (∑ j : Fin k, (-1 : ℤ) ^ (j.succ : ℕ) •
            (walkEdgeSums (.cons h q) hp j.succ : G)) =
          -(∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) • (walkEdgeSums q (Nat.succ.inj hp) j : G)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (-1 : ℤ) ^ ((j : ℕ) + 1) • (walkEdgeSums q (Nat.succ.inj hp) j : G) = _
      rw [pow_succ, mul_neg, mul_one, neg_zsmul]
    rw [htail, ih]
    have h0 : (-1 : ℤ) ^ ((0 : Fin (k + 1)) : ℕ) •
          (walkEdgeSums (.cons h q) hp 0 : G) =
        sumsetVertexVal u + sumsetVertexVal w := by
      simp [walkEdgeSums]
    rw [h0]
    calc (sumsetVertexVal u + sumsetVertexVal w) +
          -(sumsetVertexVal w - (-1 : ℤ) ^ k • sumsetVertexVal v)
        = sumsetVertexVal u + (-1 : ℤ) ^ k • sumsetVertexVal v := by abel
      _ = sumsetVertexVal u - (-1 : ℤ) ^ (k + 1) • sumsetVertexVal v := by
          rw [pow_succ, mul_neg, mul_one, neg_zsmul, sub_neg_eq_add]

private lemma walkEdgeSums_heq_of_eq {A B C : Finset G} :
    ∀ {k : ℕ} {u v₁ v₂ : ↥A ⊕ ↥B}
      (p₁ : (sumsetBipartiteGraph A B C).Walk u v₁) (hp₁ : p₁.length = k)
      (p₂ : (sumsetBipartiteGraph A B C).Walk u v₂) (hp₂ : p₂.length = k),
      walkEdgeSums p₁ hp₁ = walkEdgeSums p₂ hp₂ → v₁ = v₂ ∧ HEq p₁ p₂
  | 0, _, _, _, p₁, hp₁, p₂, hp₂, _ => by
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => exact ⟨rfl, HEq.rfl⟩
      | cons _ _ => simp at hp₂
    | cons _ _ => simp at hp₁
  | k + 1, _, _, _, .cons (v := w₁) h₁ q₁, hp₁, .cons (v := w₂) h₂ q₂, hp₂, heq => by
    have h0 : (walkEdgeSums (.cons h₁ q₁) hp₁ 0 : G) =
        (walkEdgeSums (.cons h₂ q₂) hp₂ 0 : G) :=
      congrArg Subtype.val (congrFun heq 0)
    have hw : w₁ = w₂ := adj_right_unique_of_add_eq h₁ h₂ h0
    subst hw
    have hh : h₁ = h₂ := Subsingleton.elim _ _
    subst hh
    have htail : walkEdgeSums q₁ (Nat.succ.inj hp₁) = walkEdgeSums q₂ (Nat.succ.inj hp₂) := by
      funext j
      exact congrFun heq j.succ
    obtain ⟨hv, hq⟩ := walkEdgeSums_heq_of_eq q₁ (Nat.succ.inj hp₁) q₂ (Nat.succ.inj hp₂) htail
    subst hv
    cases hq
    exact ⟨rfl, HEq.rfl⟩

private lemma walkEdgeSums_injective {A B C : Finset G} {k : ℕ} {u v : ↥A ⊕ ↥B}
    {p₁ p₂ : (sumsetBipartiteGraph A B C).Walk u v} (hp₁ : p₁.length = k) (hp₂ : p₂.length = k)
    (heq : walkEdgeSums p₁ hp₁ = walkEdgeSums p₂ hp₂) :
    p₁ = p₂ :=
  eq_of_heq (walkEdgeSums_heq_of_eq p₁ hp₁ p₂ hp₂ heq).2

end BipartiteGraph

/-! ### Degrees and Walk-Counting Sumset Bounds -/

section WalkBounds

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma neighborFinset_sumsetBipartiteGraph_inl (A B C : Finset G) (a : ↥A) :
    (sumsetBipartiteGraph A B C).neighborFinset (Sum.inl a) =
      (B.attach.filter fun b : ↥B ↦ (a : G) + (b : G) ∈ C).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext v
  cases v <;> simp

private lemma neighborFinset_sumsetBipartiteGraph_inr (A B C : Finset G) (b : ↥B) :
    (sumsetBipartiteGraph A B C).neighborFinset (Sum.inr b) =
      (A.attach.filter fun a : ↥A ↦ (a : G) + (b : G) ∈ C).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext v
  cases v <;> simp

/-- The degree of a left vertex `Sum.inl a` in `Finset.sumsetBipartiteGraph A B C` equals the
number of `b ∈ B` with `(a : G) + b ∈ C`. -/
theorem degree_sumsetBipartiteGraph_inl (A B C : Finset G) (a : ↥A) :
    (sumsetBipartiteGraph A B C).degree (Sum.inl a) = #{b ∈ B | (a : G) + b ∈ C} := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_sumsetBipartiteGraph_inl,
    card_map]
  have e : ↥(B.attach.filter fun b : ↥B ↦ (a : G) + (b : G) ∈ C) ≃
      ↥({b ∈ B | (a : G) + b ∈ C}) :=
    { toFun := fun b ↦ ⟨b.val.val, mem_filter.mpr ⟨b.val.property, (mem_filter.mp b.property).2⟩⟩
      invFun := fun b ↦ ⟨⟨b.val, (mem_filter.mp b.property).1⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp b.property).2⟩⟩
      left_inv := fun b ↦ by rcases b with ⟨⟨_, _⟩, _⟩; rfl
      right_inv := fun b ↦ by rcases b with ⟨_, _⟩; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- The degree of a right vertex `Sum.inr b` in `Finset.sumsetBipartiteGraph A B C` equals the
number of `a ∈ A` with `a + (b : G) ∈ C`. -/
theorem degree_sumsetBipartiteGraph_inr (A B C : Finset G) (b : ↥B) :
    (sumsetBipartiteGraph A B C).degree (Sum.inr b) = #{a ∈ A | a + (b : G) ∈ C} := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_sumsetBipartiteGraph_inr,
    card_map]
  have e : ↥(A.attach.filter fun a : ↥A ↦ (a : G) + (b : G) ∈ C) ≃
      ↥({a ∈ A | a + (b : G) ∈ C}) :=
    { toFun := fun a ↦ ⟨a.val.val, mem_filter.mpr ⟨a.val.property, (mem_filter.mp a.property).2⟩⟩
      invFun := fun a ↦ ⟨⟨a.val, (mem_filter.mp a.property).1⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp a.property).2⟩⟩
      left_inv := fun a ↦ by rcases a with ⟨⟨_, _⟩, _⟩; rfl
      right_inv := fun a ↦ by rcases a with ⟨_, _⟩; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- The degree of `Sum.inl a` in `Finset.sumsetBipartiteGraph A B C` equals
`#(({(a : G)} + B) ∩ C)`. -/
theorem degree_sumsetBipartiteGraph_inl_eq_card_inter (A B C : Finset G) (a : ↥A) :
    (sumsetBipartiteGraph A B C).degree (Sum.inl a) = #( ({(a : G)} + B) ∩ C ) := by
  rw [degree_sumsetBipartiteGraph_inl]
  refine card_nbij' (fun b ↦ (a : G) + b) (fun y ↦ -(a : G) + y) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_coe, mem_filter] at hb
    rw [mem_coe, mem_inter]
    exact ⟨add_mem_add (mem_singleton_self _) hb.1, hb.2⟩
  · intro y hy
    rw [mem_coe, mem_inter, mem_add] at hy
    rcases hy.1 with ⟨u, hu, b, hb, rfl⟩
    rw [mem_singleton] at hu
    subst hu
    rw [mem_coe, mem_filter]
    simpa using ⟨hb, hy.2⟩
  · intro b _
    simp
  · intro y _
    simp

/-- The degree of `Sum.inr b` in `Finset.sumsetBipartiteGraph A B C` equals
`#((A + {(b : G)}) ∩ C)`. -/
theorem degree_sumsetBipartiteGraph_inr_eq_card_inter (A B C : Finset G) (b : ↥B) :
    (sumsetBipartiteGraph A B C).degree (Sum.inr b) = #( (A + {(b : G)}) ∩ C ) := by
  rw [degree_sumsetBipartiteGraph_inr]
  refine card_nbij' (fun a ↦ a + (b : G)) (fun y ↦ y - (b : G)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_coe, mem_filter] at ha
    rw [mem_coe, mem_inter]
    exact ⟨add_mem_add ha.1 (mem_singleton_self _), ha.2⟩
  · intro y hy
    rw [mem_coe, mem_inter, mem_add] at hy
    rcases hy.1 with ⟨a, ha, v, hv, rfl⟩
    rw [mem_singleton] at hv
    subst hv
    rw [mem_coe, mem_filter]
    simpa using ⟨ha, hy.2⟩
  · intro a _
    simp
  · intro y _
    simp

/-- **Odd-walk sumset bound on subsets**: if `k` is odd, `A' ⊆ A`, `B' ⊆ B`, and every pair
`(a, b) ∈ A' × B'` is connected by at least `w` walks of length `k` in
`Finset.sumsetBipartiteGraph A B C`, then `(#(A' + B') : ℝ) * w ≤ (#C : ℝ) ^ k`. -/
theorem card_add_subset_mul_le_pow_of_odd_walks {A B C A' B' : Finset G} {k : ℕ} {w : ℝ}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hk : Odd k)
    (hw : ∀ a (ha : a ∈ A') b (hb : b ∈ B'),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k
        (Sum.inl ⟨a, hA' ha⟩) (Sum.inr ⟨b, hB' hb⟩)) : ℝ)) :
    (#(A' + B') : ℝ) * w ≤ (#C : ℝ) ^ k := by
  classical
  have hrep : ∀ x : ↥(A' + B'), ∃ ab : ↥A' × ↥B', (ab.1 : G) + (ab.2 : G) = (x : G) := by
    rintro ⟨x, hx⟩
    rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  choose rep hrep_eq using hrep
  let Γ := sumsetBipartiteGraph A B C
  let startV : ↥(A' + B') → ↥A ⊕ ↥B := fun x ↦ Sum.inl ⟨(rep x).1, hA' (rep x).1.property⟩
  let endV : ↥(A' + B') → ↥A ⊕ ↥B := fun x ↦ Sum.inr ⟨(rep x).2, hB' (rep x).2.property⟩
  let S : Finset (Σ x : ↥(A' + B'), Γ.Walk (startV x) (endV x)) :=
    (A' + B').attach.sigma fun x ↦ Γ.finsetWalkLength k (startV x) (endV x)
  have hS_le : #S ≤ #C ^ k := by
    let φ : {z // z ∈ S} → (Fin k → ↥C) := fun z ↦
      walkEdgeSums z.val.2 (SimpleGraph.mem_finsetWalkLength_iff.mp (mem_sigma.mp z.property).2)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨x₁, p₁⟩, hz₁⟩ ⟨⟨x₂, p₂⟩, hz₂⟩ hφ
      have hp₁ : p₁.length = k := SimpleGraph.mem_finsetWalkLength_iff.mp (mem_sigma.mp hz₁).2
      have hp₂ : p₂.length = k := SimpleGraph.mem_finsetWalkLength_iff.mp (mem_sigma.mp hz₂).2
      have halt₁ := alternatingSum_walkEdgeSums p₁ hp₁
      have halt₂ := alternatingSum_walkEdgeSums p₂ hp₂
      change (∑ i : Fin k, (-1 : ℤ) ^ (i : ℕ) • (φ ⟨⟨x₁, p₁⟩, hz₁⟩ i : G)) = _ at halt₁
      change (∑ i : Fin k, (-1 : ℤ) ^ (i : ℕ) • (φ ⟨⟨x₂, p₂⟩, hz₂⟩ i : G)) = _ at halt₂
      rw [hφ] at halt₁
      have hval : sumsetVertexVal (startV x₁) - (-1 : ℤ) ^ k • sumsetVertexVal (endV x₁) =
          sumsetVertexVal (startV x₂) - (-1 : ℤ) ^ k • sumsetVertexVal (endV x₂) :=
        halt₁.symm.trans halt₂
      simp only [hk.neg_one_pow, neg_one_zsmul, sub_neg_eq_add] at hval
      have hx_eq : (x₁ : G) = (x₂ : G) := by
        calc (x₁ : G) = ((rep x₁).1 : G) + ((rep x₁).2 : G) := (hrep_eq x₁).symm
          _ = ((rep x₂).1 : G) + ((rep x₂).2 : G) := hval
          _ = (x₂ : G) := hrep_eq x₂
      have hx : x₁ = x₂ := Subtype.ext hx_eq
      subst hx
      have hp : p₁ = p₂ := walkEdgeSums_injective hp₁ hp₂ hφ
      subst hp
      rfl
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simpa [Fintype.card_coe] using hcard
  have hS_sum : (#S : ℝ) =
      ∑ x ∈ (A' + B').attach, (#(Γ.finsetWalkLength k (startV x) (endV x)) : ℝ) := by
    rw [card_sigma]
    push_cast
    rfl
  calc (#(A' + B') : ℝ) * w
      = ∑ _x ∈ (A' + B').attach, w := by simp
    _ ≤ ∑ x ∈ (A' + B').attach, (#(Γ.finsetWalkLength k (startV x) (endV x)) : ℝ) := by
        refine sum_le_sum fun x _ ↦ ?_
        exact hw ((rep x).1 : G) (rep x).1.property ((rep x).2 : G) (rep x).2.property
    _ = (#S : ℝ) := hS_sum.symm
    _ ≤ (#C : ℝ) ^ k := by exact_mod_cast hS_le

/-- Division form of `Finset.card_add_subset_mul_le_pow_of_odd_walks` when `0 < w`. -/
theorem card_add_subset_le_pow_div_of_odd_walks {A B C A' B' : Finset G} {k : ℕ} {w : ℝ}
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hk : Odd k) (hw_pos : 0 < w)
    (hw : ∀ a (ha : a ∈ A') b (hb : b ∈ B'),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k
        (Sum.inl ⟨a, hA' ha⟩) (Sum.inr ⟨b, hB' hb⟩)) : ℝ)) :
    (#(A' + B') : ℝ) ≤ (#C : ℝ) ^ k / w :=
  (le_div_iff₀ hw_pos).mpr (card_add_subset_mul_le_pow_of_odd_walks hA' hB' hk hw)

/-- **Odd-walk sumset bound**: if `k` is odd and every `(a, b) ∈ A × B` is connected by at least
`w` walks of length `k` in `Finset.sumsetBipartiteGraph A B C`, then
`(#(A + B) : ℝ) * w ≤ (#C : ℝ) ^ k`. -/
theorem card_add_mul_le_pow_of_odd_walks {A B C : Finset G} {k : ℕ} {w : ℝ} (hk : Odd k)
    (hw : ∀ (a : ↥A) (b : ↥B),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inl a) (Sum.inr b)) : ℝ)) :
    (#(A + B) : ℝ) * w ≤ (#C : ℝ) ^ k :=
  card_add_subset_mul_le_pow_of_odd_walks Subset.rfl Subset.rfl hk
    (fun a ha b hb ↦ hw ⟨a, ha⟩ ⟨b, hb⟩)

/-- Division form of `Finset.card_add_mul_le_pow_of_odd_walks` when `0 < w`. -/
theorem card_add_le_pow_div_of_odd_walks {A B C : Finset G} {k : ℕ} {w : ℝ} (hk : Odd k)
    (hw_pos : 0 < w)
    (hw : ∀ (a : ↥A) (b : ↥B),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inl a) (Sum.inr b)) : ℝ)) :
    (#(A + B) : ℝ) ≤ (#C : ℝ) ^ k / w :=
  (le_div_iff₀ hw_pos).mpr (card_add_mul_le_pow_of_odd_walks hk hw)

/-- **Even-walk difference-set bound**: if `k` is even and every `(b, b') ∈ B × B` is connected by
at least `w` walks of length `k` in `Finset.sumsetBipartiteGraph A B C`, then
`(#(B - B) : ℝ) * w ≤ (#C : ℝ) ^ k`. -/
theorem card_sub_mul_le_pow_of_even_walks {A B C : Finset G} {k : ℕ} {w : ℝ} (hk : Even k)
    (hw : ∀ (b b' : ↥B),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inr b) (Sum.inr b')) : ℝ)) :
    (#(B - B) : ℝ) * w ≤ (#C : ℝ) ^ k := by
  classical
  have hrep : ∀ x : ↥(B - B), ∃ bb : ↥B × ↥B, (bb.1 : G) - (bb.2 : G) = (x : G) := by
    rintro ⟨x, hx⟩
    rcases mem_sub.mp hx with ⟨b, hb, b', hb', rfl⟩
    exact ⟨(⟨b, hb⟩, ⟨b', hb'⟩), rfl⟩
  choose rep hrep_eq using hrep
  let Γ := sumsetBipartiteGraph A B C
  let startV : ↥(B - B) → ↥A ⊕ ↥B := fun x ↦ Sum.inr (rep x).1
  let endV : ↥(B - B) → ↥A ⊕ ↥B := fun x ↦ Sum.inr (rep x).2
  let S : Finset (Σ x : ↥(B - B), Γ.Walk (startV x) (endV x)) :=
    (B - B).attach.sigma fun x ↦ Γ.finsetWalkLength k (startV x) (endV x)
  have hS_le : #S ≤ #C ^ k := by
    let φ : {z // z ∈ S} → (Fin k → ↥C) := fun z ↦
      walkEdgeSums z.val.2 (SimpleGraph.mem_finsetWalkLength_iff.mp (mem_sigma.mp z.property).2)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨x₁, p₁⟩, hz₁⟩ ⟨⟨x₂, p₂⟩, hz₂⟩ hφ
      have hp₁ : p₁.length = k := SimpleGraph.mem_finsetWalkLength_iff.mp (mem_sigma.mp hz₁).2
      have hp₂ : p₂.length = k := SimpleGraph.mem_finsetWalkLength_iff.mp (mem_sigma.mp hz₂).2
      have halt₁ := alternatingSum_walkEdgeSums p₁ hp₁
      have halt₂ := alternatingSum_walkEdgeSums p₂ hp₂
      change (∑ i : Fin k, (-1 : ℤ) ^ (i : ℕ) • (φ ⟨⟨x₁, p₁⟩, hz₁⟩ i : G)) = _ at halt₁
      change (∑ i : Fin k, (-1 : ℤ) ^ (i : ℕ) • (φ ⟨⟨x₂, p₂⟩, hz₂⟩ i : G)) = _ at halt₂
      rw [hφ] at halt₁
      have hval : sumsetVertexVal (startV x₁) - (-1 : ℤ) ^ k • sumsetVertexVal (endV x₁) =
          sumsetVertexVal (startV x₂) - (-1 : ℤ) ^ k • sumsetVertexVal (endV x₂) :=
        halt₁.symm.trans halt₂
      simp only [hk.neg_one_pow, one_zsmul] at hval
      have hx_eq : (x₁ : G) = (x₂ : G) := by
        calc (x₁ : G) = ((rep x₁).1 : G) - ((rep x₁).2 : G) := (hrep_eq x₁).symm
          _ = ((rep x₂).1 : G) - ((rep x₂).2 : G) := hval
          _ = (x₂ : G) := hrep_eq x₂
      have hx : x₁ = x₂ := Subtype.ext hx_eq
      subst hx
      have hp : p₁ = p₂ := walkEdgeSums_injective hp₁ hp₂ hφ
      subst hp
      rfl
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simpa [Fintype.card_coe] using hcard
  have hS_sum : (#S : ℝ) =
      ∑ x ∈ (B - B).attach, (#(Γ.finsetWalkLength k (startV x) (endV x)) : ℝ) := by
    rw [card_sigma]
    push_cast
    rfl
  calc (#(B - B) : ℝ) * w
      = ∑ _x ∈ (B - B).attach, w := by simp
    _ ≤ ∑ x ∈ (B - B).attach, (#(Γ.finsetWalkLength k (startV x) (endV x)) : ℝ) := by
        refine sum_le_sum fun x _ ↦ hw (rep x).1 (rep x).2
    _ = (#S : ℝ) := hS_sum.symm
    _ ≤ (#C : ℝ) ^ k := by exact_mod_cast hS_le

/-- Division form of `Finset.card_sub_mul_le_pow_of_even_walks` when `0 < w`. -/
theorem card_sub_le_pow_div_of_even_walks {A B C : Finset G} {k : ℕ} {w : ℝ} (hk : Even k)
    (hw_pos : 0 < w)
    (hw : ∀ (b b' : ↥B),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inr b) (Sum.inr b')) : ℝ)) :
    (#(B - B) : ℝ) ≤ (#C : ℝ) ^ k / w :=
  (le_div_iff₀ hw_pos).mpr (card_sub_mul_le_pow_of_even_walks hk hw)

/-- **Even-walk left difference-set bound**: if `k` is even and every `(a, a') ∈ A × A` is
connected by at least `w` walks of length `k` in `Finset.sumsetBipartiteGraph A B C`, then
`(#(A - A) : ℝ) * w ≤ (#C : ℝ) ^ k`. -/
theorem card_sub_left_mul_le_pow_of_even_walks {A B C : Finset G} {k : ℕ} {w : ℝ} (hk : Even k)
    (hw : ∀ (a a' : ↥A),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inl a) (Sum.inl a')) : ℝ)) :
    (#(A - A) : ℝ) * w ≤ (#C : ℝ) ^ k := by
  let iso : sumsetBipartiteGraph B A C ≃g sumsetBipartiteGraph A B C :=
    { toEquiv := Equiv.sumComm ↥B ↥A
      map_rel_iff' := by
        intro u v
        cases u <;> cases v <;> simp [add_comm] }
  refine card_sub_mul_le_pow_of_even_walks (A := B) (B := A) (C := C) hk fun a a' ↦ ?_
  have hcard : #((sumsetBipartiteGraph B A C).finsetWalkLength k (Sum.inr a) (Sum.inr a')) =
      #((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inl a) (Sum.inl a')) := by
    rw [← SimpleGraph.card_set_walk_length_eq, ← SimpleGraph.card_set_walk_length_eq]
    have hmap_inv : ∀ {u v : ↥A ⊕ ↥B}
        (p : (sumsetBipartiteGraph A B C).Walk u v),
        ((p.map iso.symm.toHom).map iso.toHom).support = p.support := by
      intro u v p
      induction p with
      | nil => simp
      | @cons u' v' w' _ p' ih =>
        rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
        rw [SimpleGraph.Walk.support_cons, List.map_cons, List.map_cons,
          show iso.toHom (iso.symm.toHom u') = u' by cases u' <;> rfl]
        congr 1
        simp only [SimpleGraph.Walk.support_map] at ih
        exact ih
    have hmap_inv' : ∀ {u v : ↥B ⊕ ↥A}
        (p : (sumsetBipartiteGraph B A C).Walk u v),
        ((p.map iso.toHom).map iso.symm.toHom).support = p.support := by
      intro u v p
      induction p with
      | nil => simp
      | @cons u' v' w' _ p' ih =>
        rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
        rw [SimpleGraph.Walk.support_cons, List.map_cons, List.map_cons,
          show iso.symm.toHom (iso.toHom u') = u' by cases u' <;> rfl]
        congr 1
        simp only [SimpleGraph.Walk.support_map] at ih
        exact ih
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨(p.val.map iso.toHom).copy rfl rfl, by
          have hp : p.val.length = k := p.property
          change ((p.val.map iso.toHom).copy rfl rfl).length = k
          simp [hp]⟩
        invFun := fun p ↦ ⟨(p.val.map iso.symm.toHom).copy rfl rfl, by
          have hp : p.val.length = k := p.property
          change ((p.val.map iso.symm.toHom).copy rfl rfl).length = k
          simp [hp]⟩
        left_inv := fun p ↦ Subtype.ext <| SimpleGraph.Walk.ext_support <| by
          change ((SimpleGraph.Walk.map iso.symm.toHom
            ((p.val.map iso.toHom).copy rfl rfl)).copy rfl rfl).support = p.val.support
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
            SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
          have hs := hmap_inv' p.val
          rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hs
          exact hs
        right_inv := fun p ↦ Subtype.ext <| SimpleGraph.Walk.ext_support <| by
          change ((SimpleGraph.Walk.map iso.toHom
            ((p.val.map iso.symm.toHom).copy rfl rfl)).copy rfl rfl).support = p.val.support
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
            SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
          have hs := hmap_inv p.val
          rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hs
          exact hs }
  rw [hcard]
  exact hw a a'

/-- Division form of `Finset.card_sub_left_mul_le_pow_of_even_walks` when `0 < w`. -/
theorem card_sub_left_le_pow_div_of_even_walks {A B C : Finset G} {k : ℕ} {w : ℝ} (hk : Even k)
    (hw_pos : 0 < w)
    (hw : ∀ (a a' : ↥A),
      w ≤ (#((sumsetBipartiteGraph A B C).finsetWalkLength k (Sum.inl a) (Sum.inl a')) : ℝ)) :
    (#(A - A) : ℝ) ≤ (#C : ℝ) ^ k / w :=
  (le_div_iff₀ hw_pos).mpr (card_sub_left_mul_le_pow_of_even_walks hk hw)

private lemma card_finsetWalkLength_two_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (u v : V) :
    #(Γ.finsetWalkLength 2 u v) = #(Γ.neighborFinset u ∩ Γ.neighborFinset v) := by
  rw [← SimpleGraph.card_set_walk_length_eq]
  have e₁ : {p : Γ.Walk u v | p.length = 2} ≃ {p : Γ.Walk u v // p.length = 2} := Equiv.refl _
  have e₂ := Γ.walkLengthTwoEquivCommonNeighbors u v
  have e₃ : ↥(Γ.commonNeighbors u v) ≃ ↥(Γ.neighborFinset u ∩ Γ.neighborFinset v) :=
    { toFun := fun w ↦ ⟨w.val,
      mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset Γ u w.val).mpr w.property.1,
        (SimpleGraph.mem_neighborFinset Γ v w.val).mpr w.property.2⟩⟩
      invFun := fun w ↦ ⟨w.val,
        ⟨(SimpleGraph.mem_neighborFinset Γ u w.val).mp (mem_inter.mp w.property).1,
        (SimpleGraph.mem_neighborFinset Γ v w.val).mp (mem_inter.mp w.property).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcongr := Fintype.card_congr ((e₁.trans e₂).trans e₃)
  simpa only [Fintype.card_coe] using hcongr

/-- **Length-`2` right-walk count from degrees**: if `b₁, b₂ : ↥B` have degrees at least `dB₁` and
`dB₂` in `Finset.sumsetBipartiteGraph A B C`, then there are at least `dB₁ + dB₂ - #A` walks of
length `2` from `Sum.inr b₁` to `Sum.inr b₂`. -/
theorem le_card_finsetWalkLength_two_inr {A B C : Finset G} {b₁ b₂ : ↥B} {dB₁ dB₂ : ℝ}
    (hb₁ : dB₁ ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b₁) : ℝ))
    (hb₂ : dB₂ ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b₂) : ℝ)) :
    dB₁ + dB₂ - (#A : ℝ) ≤
      (#((sumsetBipartiteGraph A B C).finsetWalkLength 2 (Sum.inr b₁) (Sum.inr b₂)) : ℝ) := by
  let Γ := sumsetBipartiteGraph A B C
  rw [card_finsetWalkLength_two_eq_card_inter]
  have hunion_sub : Γ.neighborFinset (Sum.inr b₁) ∪ Γ.neighborFinset (Sum.inr b₂) ⊆
      A.attach.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro v hv
    rw [mem_union, neighborFinset_sumsetBipartiteGraph_inr,
      neighborFinset_sumsetBipartiteGraph_inr] at hv
    rcases hv with hv | hv
    · rw [mem_map] at hv
      rcases hv with ⟨a, ha, rfl⟩
      exact mem_map_of_mem _ (filter_subset _ _ ha)
    · rw [mem_map] at hv
      rcases hv with ⟨a, ha, rfl⟩
      exact mem_map_of_mem _ (filter_subset _ _ ha)
  have hunion_le : #(Γ.neighborFinset (Sum.inr b₁) ∪ Γ.neighborFinset (Sum.inr b₂)) ≤ #A := by
    calc #(Γ.neighborFinset (Sum.inr b₁) ∪ Γ.neighborFinset (Sum.inr b₂))
        ≤ #(A.attach.map ⟨Sum.inl, Sum.inl_injective⟩) := card_le_card hunion_sub
      _ = #A := by simp
  have hie : #(Γ.neighborFinset (Sum.inr b₁) ∪ Γ.neighborFinset (Sum.inr b₂)) +
      #(Γ.neighborFinset (Sum.inr b₁) ∩ Γ.neighborFinset (Sum.inr b₂)) =
      Γ.degree (Sum.inr b₁) + Γ.degree (Sum.inr b₂) := by
    simpa using card_union_add_card_inter
      (Γ.neighborFinset (Sum.inr b₁)) (Γ.neighborFinset (Sum.inr b₂))
  have hie_real : ((#(Γ.neighborFinset (Sum.inr b₁) ∪ Γ.neighborFinset (Sum.inr b₂)) : ℕ) : ℝ) +
      ((#(Γ.neighborFinset (Sum.inr b₁) ∩ Γ.neighborFinset (Sum.inr b₂)) : ℕ) : ℝ) =
      (Γ.degree (Sum.inr b₁) : ℝ) + (Γ.degree (Sum.inr b₂) : ℝ) := by exact_mod_cast hie
  have hunion_real :
      ((#(Γ.neighborFinset (Sum.inr b₁) ∪ Γ.neighborFinset (Sum.inr b₂)) : ℕ) : ℝ) ≤ (#A : ℝ) := by
    exact_mod_cast hunion_le
  linarith

/-- Uniform right-degree specialization of `Finset.le_card_finsetWalkLength_two_inr`: if `b₁, b₂`
both have degree at least `dB`, then at least `2 * dB - #A` walks of length `2` join them. -/
theorem two_mul_sub_le_card_finsetWalkLength_two_inr {A B C : Finset G} {b₁ b₂ : ↥B} {dB : ℝ}
    (hb₁ : dB ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b₁) : ℝ))
    (hb₂ : dB ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b₂) : ℝ)) :
    2 * dB - (#A : ℝ) ≤
      (#((sumsetBipartiteGraph A B C).finsetWalkLength 2 (Sum.inr b₁) (Sum.inr b₂)) : ℝ) := by
  linarith [le_card_finsetWalkLength_two_inr hb₁ hb₂]

/-- **Length-`2` left-walk count from degrees**: if `a₁, a₂ : ↥A` both have degree at least `dA`
in `Finset.sumsetBipartiteGraph A B C`, then at least `2 * dA - #B` walks of length `2` join
`Sum.inl a₁` and `Sum.inl a₂`. -/
theorem two_mul_sub_le_card_finsetWalkLength_two_inl {A B C : Finset G} {a₁ a₂ : ↥A} {dA : ℝ}
    (ha₁ : dA ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inl a₁) : ℝ))
    (ha₂ : dA ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inl a₂) : ℝ)) :
    2 * dA - (#B : ℝ) ≤
      (#((sumsetBipartiteGraph A B C).finsetWalkLength 2 (Sum.inl a₁) (Sum.inl a₂)) : ℝ) := by
  let Γ := sumsetBipartiteGraph A B C
  rw [card_finsetWalkLength_two_eq_card_inter]
  have hunion_sub : Γ.neighborFinset (Sum.inl a₁) ∪ Γ.neighborFinset (Sum.inl a₂) ⊆
      B.attach.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro v hv
    rw [mem_union, neighborFinset_sumsetBipartiteGraph_inl,
      neighborFinset_sumsetBipartiteGraph_inl] at hv
    rcases hv with hv | hv
    · rw [mem_map] at hv
      rcases hv with ⟨b, hb, rfl⟩
      exact mem_map_of_mem _ (filter_subset _ _ hb)
    · rw [mem_map] at hv
      rcases hv with ⟨b, hb, rfl⟩
      exact mem_map_of_mem _ (filter_subset _ _ hb)
  have hunion_le : #(Γ.neighborFinset (Sum.inl a₁) ∪ Γ.neighborFinset (Sum.inl a₂)) ≤ #B := by
    calc #(Γ.neighborFinset (Sum.inl a₁) ∪ Γ.neighborFinset (Sum.inl a₂))
        ≤ #(B.attach.map ⟨Sum.inr, Sum.inr_injective⟩) := card_le_card hunion_sub
      _ = #B := by simp
  have hie : #(Γ.neighborFinset (Sum.inl a₁) ∪ Γ.neighborFinset (Sum.inl a₂)) +
      #(Γ.neighborFinset (Sum.inl a₁) ∩ Γ.neighborFinset (Sum.inl a₂)) =
      Γ.degree (Sum.inl a₁) + Γ.degree (Sum.inl a₂) := by
    simpa using card_union_add_card_inter
      (Γ.neighborFinset (Sum.inl a₁)) (Γ.neighborFinset (Sum.inl a₂))
  have hie_real : ((#(Γ.neighborFinset (Sum.inl a₁) ∪ Γ.neighborFinset (Sum.inl a₂)) : ℕ) : ℝ) +
      ((#(Γ.neighborFinset (Sum.inl a₁) ∩ Γ.neighborFinset (Sum.inl a₂)) : ℕ) : ℝ) =
      (Γ.degree (Sum.inl a₁) : ℝ) + (Γ.degree (Sum.inl a₂) : ℝ) := by exact_mod_cast hie
  have hunion_real :
      ((#(Γ.neighborFinset (Sum.inl a₁) ∪ Γ.neighborFinset (Sum.inl a₂)) : ℕ) : ℝ) ≤ (#B : ℝ) := by
    exact_mod_cast hunion_le
  linarith

private lemma card_finsetWalkLength_succ {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (n : ℕ) (u v : V) :
    #(Γ.finsetWalkLength (n + 1) u v) =
      ∑ w ∈ Γ.neighborFinset u, #(Γ.finsetWalkLength n w v) := by
  rw [← SimpleGraph.card_set_walk_length_eq]
  simp_rw [← SimpleGraph.card_set_walk_length_eq]
  have hcongr :
      {p : Γ.Walk u v | p.length = n + 1} ≃
        Σ w : ↥(Γ.neighborFinset u), {q : Γ.Walk w.val v | q.length = n} :=
    { toFun := fun ⟨p, hp⟩ ↦ match p with
        | .nil => False.elim (by simp [Set.mem_ofPred_eq] at hp)
        | .cons (v := w) h q =>
          ⟨⟨w, (SimpleGraph.mem_neighborFinset Γ u w).mpr h⟩,
            ⟨q, Nat.succ.inj (by simpa [Set.mem_ofPred_eq] using hp)⟩⟩
      invFun := fun wp ↦
        ⟨SimpleGraph.Walk.cons
          ((SimpleGraph.mem_neighborFinset Γ u wp.1.val).mp wp.1.property) wp.2.val,
          by
            have hlen : wp.2.val.length = n := wp.2.property
            simp [Set.mem_ofPred_eq, hlen]⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | nil => simp [Set.mem_ofPred_eq] at hp
        | cons _ _ => rfl
      right_inv := fun ⟨⟨w, hw⟩, ⟨q, hq⟩⟩ ↦ rfl }
  rw [Fintype.card_congr hcongr, Fintype.card_sigma]
  exact sum_attach (Γ.neighborFinset u) fun w ↦ Fintype.card {q : Γ.Walk w v | q.length = n}

/-- **Length-`3` walk count from left degree and uniform right degrees**: if `Sum.inl a` has degree
at least `dA ≥ 0`, `Sum.inr b` has degree at least `dB`, and every right vertex `Sum.inr b'` has
degree at least `dB_all`, then at least `dA * (dB - (#A - dB_all))` walks of length `3` join
`Sum.inl a` to `Sum.inr b`. -/
theorem le_card_finsetWalkLength_three_of_degree_inr {A B C : Finset G} {a : ↥A} {b : ↥B}
    {dA dB dB_all : ℝ} (hdA_nonneg : 0 ≤ dA)
    (ha : dA ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inl a) : ℝ))
    (hb : dB ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b) : ℝ))
    (hb_all : ∀ b' : ↥B, dB_all ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b') : ℝ)) :
    dA * (dB - ((#A : ℝ) - dB_all)) ≤
      (#((sumsetBipartiteGraph A B C).finsetWalkLength 3 (Sum.inl a) (Sum.inr b)) : ℝ) := by
  let Γ := sumsetBipartiteGraph A B C
  by_cases hpos : dB - ((#A : ℝ) - dB_all) ≤ 0
  · have hle : dA * (dB - ((#A : ℝ) - dB_all)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdA_nonneg hpos
    exact hle.trans (Nat.cast_nonneg _)
  · push Not at hpos
    rw [card_finsetWalkLength_succ Γ 2 (Sum.inl a) (Sum.inr b)]
    push_cast
    have hstep : ∀ w ∈ Γ.neighborFinset (Sum.inl a),
        dB - ((#A : ℝ) - dB_all) ≤ (#(Γ.finsetWalkLength 2 w (Sum.inr b)) : ℝ) := by
      intro w hw
      rw [neighborFinset_sumsetBipartiteGraph_inl, mem_map] at hw
      rcases hw with ⟨b', _, rfl⟩
      have h2 : dB_all + dB - (#A : ℝ) ≤
          (#(Γ.finsetWalkLength 2 (Sum.inr b') (Sum.inr b)) : ℝ) :=
        le_card_finsetWalkLength_two_inr (hb_all b') hb
      change dB - ((#A : ℝ) - dB_all) ≤ (#(Γ.finsetWalkLength 2 (Sum.inr b') (Sum.inr b)) : ℝ)
      linarith
    calc dA * (dB - ((#A : ℝ) - dB_all))
        ≤ (Γ.degree (Sum.inl a) : ℝ) * (dB - ((#A : ℝ) - dB_all)) :=
          mul_le_mul_of_nonneg_right ha hpos.le
      _ = (#(Γ.neighborFinset (Sum.inl a)) : ℝ) * (dB - ((#A : ℝ) - dB_all)) := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ = ∑ _w ∈ Γ.neighborFinset (Sum.inl a), (dB - ((#A : ℝ) - dB_all)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Γ.neighborFinset (Sum.inl a), (#(Γ.finsetWalkLength 2 w (Sum.inr b)) : ℝ) :=
          sum_le_sum hstep

/-- Uniform right-degree specialization of `Finset.le_card_finsetWalkLength_three_of_degree_inr`:
if `Sum.inl a` has degree at least `dA ≥ 0` and every right vertex `Sum.inr b'` has degree at least
`dB`, then at least `dA * (2 * dB - #A)` walks of length `3` join `Sum.inl a` to `Sum.inr b`. -/
theorem mul_two_mul_sub_le_card_finsetWalkLength_three {A B C : Finset G} {a : ↥A} {b : ↥B}
    {dA dB : ℝ} (hdA_nonneg : 0 ≤ dA)
    (ha : dA ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inl a) : ℝ))
    (hb : ∀ b' : ↥B, dB ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b') : ℝ)) :
    dA * (2 * dB - (#A : ℝ)) ≤
      (#((sumsetBipartiteGraph A B C).finsetWalkLength 3 (Sum.inl a) (Sum.inr b)) : ℝ) := by
  have h := le_card_finsetWalkLength_three_of_degree_inr hdA_nonneg ha (hb b) hb
  linarith

/-- **Length-`3` walk count from right degree and uniform left degrees**: if `Sum.inr b` has degree
at least `dB ≥ 0`, `Sum.inl a` has degree at least `dA`, and every left vertex `Sum.inl a'` has
degree at least `dA_all`, then at least `dB * (dA - (#B - dA_all))` walks of length `3` join
`Sum.inl a` to `Sum.inr b`. -/
theorem le_card_finsetWalkLength_three_of_degree_inl {A B C : Finset G} {a : ↥A} {b : ↥B}
    {dA dB dA_all : ℝ} (hdB_nonneg : 0 ≤ dB)
    (ha : dA ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inl a) : ℝ))
    (hb : dB ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inr b) : ℝ))
    (ha_all : ∀ a' : ↥A, dA_all ≤ ((sumsetBipartiteGraph A B C).degree (Sum.inl a') : ℝ)) :
    dB * (dA - ((#B : ℝ) - dA_all)) ≤
      (#((sumsetBipartiteGraph A B C).finsetWalkLength 3 (Sum.inl a) (Sum.inr b)) : ℝ) := by
  let Γ := sumsetBipartiteGraph A B C
  have hrev : #(Γ.finsetWalkLength 3 (Sum.inl a) (Sum.inr b)) =
      #(Γ.finsetWalkLength 3 (Sum.inr b) (Sum.inl a)) := by
    refine card_nbij' SimpleGraph.Walk.reverse SimpleGraph.Walk.reverse ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_coe, SimpleGraph.mem_finsetWalkLength_iff] at hp ⊢
      exact (SimpleGraph.Walk.length_reverse p).trans hp
    · intro p hp
      rw [mem_coe, SimpleGraph.mem_finsetWalkLength_iff] at hp ⊢
      exact (SimpleGraph.Walk.length_reverse p).trans hp
    · intro p _
      exact SimpleGraph.Walk.reverse_reverse p
    · intro p _
      exact SimpleGraph.Walk.reverse_reverse p
  rw [hrev]
  by_cases hpos : dA - ((#B : ℝ) - dA_all) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hdB_nonneg hpos).trans (Nat.cast_nonneg _)
  · push Not at hpos
    rw [card_finsetWalkLength_succ Γ 2 (Sum.inr b) (Sum.inl a)]
    push_cast
    have hstep : ∀ w ∈ Γ.neighborFinset (Sum.inr b),
        dA - ((#B : ℝ) - dA_all) ≤ (#(Γ.finsetWalkLength 2 w (Sum.inl a)) : ℝ) := by
      intro w hw
      rw [neighborFinset_sumsetBipartiteGraph_inr, mem_map] at hw
      rcases hw with ⟨a', _, rfl⟩
      have hunion_sub : Γ.neighborFinset (Sum.inl a') ∪ Γ.neighborFinset (Sum.inl a) ⊆
          B.attach.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro v hv
        rw [mem_union, neighborFinset_sumsetBipartiteGraph_inl,
          neighborFinset_sumsetBipartiteGraph_inl] at hv
        rcases hv with hv | hv
        · rw [mem_map] at hv
          rcases hv with ⟨b₀, hb₀, rfl⟩
          exact mem_map_of_mem _ (filter_subset _ _ hb₀)
        · rw [mem_map] at hv
          rcases hv with ⟨b₀, hb₀, rfl⟩
          exact mem_map_of_mem _ (filter_subset _ _ hb₀)
      have hunion_le : #(Γ.neighborFinset (Sum.inl a') ∪ Γ.neighborFinset (Sum.inl a)) ≤ #B :=
        (card_le_card hunion_sub).trans_eq (by simp)
      change dA - ((#B : ℝ) - dA_all) ≤ (#(Γ.finsetWalkLength 2 (Sum.inl a') (Sum.inl a)) : ℝ)
      rw [card_finsetWalkLength_two_eq_card_inter]
      have hie : #(Γ.neighborFinset (Sum.inl a') ∪ Γ.neighborFinset (Sum.inl a)) +
          #(Γ.neighborFinset (Sum.inl a') ∩ Γ.neighborFinset (Sum.inl a)) =
          Γ.degree (Sum.inl a') + Γ.degree (Sum.inl a) := by
        simpa using card_union_add_card_inter
          (Γ.neighborFinset (Sum.inl a')) (Γ.neighborFinset (Sum.inl a))
      have hie_real :
          ((#(Γ.neighborFinset (Sum.inl a') ∪ Γ.neighborFinset (Sum.inl a)) : ℕ) : ℝ) +
          ((#(Γ.neighborFinset (Sum.inl a') ∩ Γ.neighborFinset (Sum.inl a)) : ℕ) : ℝ) =
          (Γ.degree (Sum.inl a') : ℝ) + (Γ.degree (Sum.inl a) : ℝ) := by exact_mod_cast hie
      have hunion_real :
          ((#(Γ.neighborFinset (Sum.inl a') ∪ Γ.neighborFinset (Sum.inl a)) : ℕ) : ℝ) ≤
          (#B : ℝ) := by exact_mod_cast hunion_le
      have ha' := ha_all a'
      linarith
    calc dB * (dA - ((#B : ℝ) - dA_all))
        ≤ (Γ.degree (Sum.inr b) : ℝ) * (dA - ((#B : ℝ) - dA_all)) :=
          mul_le_mul_of_nonneg_right hb hpos.le
      _ = (#(Γ.neighborFinset (Sum.inr b)) : ℝ) * (dA - ((#B : ℝ) - dA_all)) := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ = ∑ _w ∈ Γ.neighborFinset (Sum.inr b), (dA - ((#B : ℝ) - dA_all)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Γ.neighborFinset (Sum.inr b), (#(Γ.finsetWalkLength 2 w (Sum.inl a)) : ℝ) :=
          sum_le_sum hstep

end WalkBounds

end Finset
