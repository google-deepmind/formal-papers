module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Analysis.Convex.Mul

/-!
# Diagonal Bipartite Ramsey Numbers and Thomason's Theorem

This module develops the theory of diagonal bipartite Ramsey numbers $b(n)$ and
proves Thomason's theorem (1982): $b(n) \le 2^n (n - 1) + 1$ for all $n \ge 1$.

1. **Bipartite Ramsey predicate and equivalences**: `PaperLib.SimpleGraph.IsBipartiteRamsey N n`,
   monotonicity/antitonicity, boundary values `n = 0, 1`, equivalence with binary relations on
   `Fin N` and arbitrary finite sets `X, Y`, and equivalence with induced (`↪g`) and subgraph (`⊑`)
   copies of `completeBipartiteGraph (Fin n) (Fin n)` in `G` or its bipartite complement.
2. **Thomason's theorem (1982)**: `PaperLib.SimpleGraph.isBipartiteRamsey_two_pow_mul_pred_add_one`
   proves `IsBipartiteRamsey (2 ^ n * (n - 1) + 1) n` (`1 ≤ n`) via Zarankiewicz star counting
   (`n = 2`), `P_2` cherry double-counting with discrete convexity across certified degree
   intervals (`n ∈ {4, 5, 6, 7}`), exact regularity parity (`n = 3`), and discrete convexity
   combined with convexity of $t \mapsto t^n$ and Bernoulli's inequality (`n ≥ 8`).
3. **Bipartite Ramsey number and exact small values**: `PaperLib.SimpleGraph.bipartiteRamsey n`,
   threshold equivalences, monotonicity, `bipartiteRamsey_le`,
   `exists_complete_or_anticomplete_of_card_ge`, exact values `b(0) = 0`, `b(1) = 1`, `b(2) = 5`,
   and `[Nontrivial]` separation witnesses.

## Main declarations

- `PaperLib.SimpleGraph.IsBipartiteRamsey`, `PaperLib.SimpleGraph.isBipartiteRamsey_def`,
  `PaperLib.SimpleGraph.isBipartiteRamsey_iff`,
  `PaperLib.SimpleGraph.IsBipartiteRamsey.mono_left`,
  `PaperLib.SimpleGraph.IsBipartiteRamsey.anti_right`,
  `PaperLib.SimpleGraph.isBipartiteRamsey_zero`, `PaperLib.SimpleGraph.isBipartiteRamsey_one_iff`,
  `PaperLib.SimpleGraph.le_of_isBipartiteRamsey`
- `PaperLib.SimpleGraph.isBipartiteRamsey_iff_forall_rel`,
  `PaperLib.SimpleGraph.IsBipartiteRamsey.exists_complete_or_anticomplete`,
  `PaperLib.SimpleGraph.exists_completeBipartite_iff_nonempty_embedding`,
  `PaperLib.SimpleGraph.nonempty_embedding_completeBipartiteGraph_iff_isContained`,
  `PaperLib.SimpleGraph.isBipartiteRamsey_iff_nonempty_embedding`,
  `PaperLib.SimpleGraph.isBipartiteRamsey_iff_isContained`
- `PaperLib.SimpleGraph.bipartiteRamsey`, `PaperLib.SimpleGraph.bipartiteRamsey_def`,
  `PaperLib.SimpleGraph.isBipartiteRamsey_two_pow_mul_pred_add_one`,
  `PaperLib.SimpleGraph.exists_isBipartiteRamsey`
- `PaperLib.SimpleGraph.isBipartiteRamsey_bipartiteRamsey`,
  `PaperLib.SimpleGraph.bipartiteRamsey_le_iff`,
  `PaperLib.SimpleGraph.lt_bipartiteRamsey_iff`, `PaperLib.SimpleGraph.le_bipartiteRamsey_iff`,
  `PaperLib.SimpleGraph.bipartiteRamsey_mono`, `PaperLib.SimpleGraph.self_le_bipartiteRamsey`,
  `PaperLib.SimpleGraph.bipartiteRamsey_le`,
  `PaperLib.SimpleGraph.exists_complete_or_anticomplete_of_card_ge`
- `PaperLib.SimpleGraph.bipartiteRamsey_zero`, `PaperLib.SimpleGraph.bipartiteRamsey_one`,
  `PaperLib.SimpleGraph.not_isBipartiteRamsey_four_two`,
  `PaperLib.SimpleGraph.bipartiteRamsey_two`,
  `PaperLib.SimpleGraph.isBipartiteRamsey_five_two_and_not_four_two`

## References

- A. Thomason, *On finite Ramsey numbers*, European J. Combin. **3** (1982), 263–273.
- L. W. Beineke and A. J. Schwenk, *On a bipartite form of the Ramsey problem*, Congressus
  Numerantium **15** (1975), 17–22.
* Łukasz Bożyk, Oscar Defrain, Karolina Okrasa, Michał Pilipczuk, *On digraphs without onion
  star immersions*, arXiv:2211.15477 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Bipartite Ramsey Predicate and Equivalences -/

section BipartiteRamseyPredicate

private def relGraph {V W : Type*} (R : V → W → Prop) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr w => R v w | Sum.inr w, Sum.inl v => R v w | _, _ => False
  symm := ⟨by rintro (v | w) (v' | w') h <;> exact h⟩
  loopless := ⟨by rintro (v | w) h <;> exact h⟩

private lemma relGraph_le_completeBipartiteGraph {V W : Type*} (R : V → W → Prop) :
    relGraph R ≤ completeBipartiteGraph V W := by
  rintro (v | w) (v' | w') h <;> simp [relGraph, completeBipartiteGraph_adj] at h ⊢

/-- Diagonal bipartite Ramsey predicate: `IsBipartiteRamsey N n` holds if every bipartite graph
`G ≤ completeBipartiteGraph (Fin N) (Fin N)` contains `n`-element subsets `A, B : Finset (Fin N)`
that are either complete or anti-complete between `Sum.inl '' A` and `Sum.inr '' B`. -/
def IsBipartiteRamsey (N n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
    ∃ A B : Finset (Fin N), A.card = n ∧ B.card = n ∧
      ((∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) ∨
        (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj (Sum.inl a) (Sum.inr b)))

/-- Definitional equality for `PaperLib.SimpleGraph.IsBipartiteRamsey`. -/
theorem isBipartiteRamsey_def (N n : ℕ) :
    IsBipartiteRamsey N n =
      (∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
        ∃ A B : Finset (Fin N), A.card = n ∧ B.card = n ∧
          ((∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) ∨
            (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj (Sum.inl a) (Sum.inr b)))) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBipartiteRamsey`. -/
@[grind =]
theorem isBipartiteRamsey_iff (N n : ℕ) :
    IsBipartiteRamsey N n ↔
      ∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
        ∃ A B : Finset (Fin N), A.card = n ∧ B.card = n ∧
          ((∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) ∨
            (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj (Sum.inl a) (Sum.inr b))) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBipartiteRamsey` in terms of binary relations on
`Fin N`. -/
theorem isBipartiteRamsey_iff_forall_rel (N n : ℕ) :
    IsBipartiteRamsey N n ↔
      ∀ R : Fin N → Fin N → Prop,
        ∃ A B : Finset (Fin N), A.card = n ∧ B.card = n ∧
          ((∀ a ∈ A, ∀ b ∈ B, R a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ R a b)) :=
  ⟨fun h R ↦ h (relGraph R) (relGraph_le_completeBipartiteGraph R),
   fun h G _ ↦ h fun a b ↦ G.Adj (Sum.inl a) (Sum.inr b)⟩

/-- Transfer of `PaperLib.SimpleGraph.IsBipartiteRamsey` to any binary relation `R : α → β → Prop`
on finite sets `X : Finset α` and `Y : Finset β` with `N ≤ X.card` and `N ≤ Y.card`. -/
theorem IsBipartiteRamsey.exists_complete_or_anticomplete {α β : Type*} {N n : ℕ}
    (h : IsBipartiteRamsey N n) (R : α → β → Prop) {X : Finset α} {Y : Finset β}
    (hX : N ≤ X.card) (hY : N ≤ Y.card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, A.card = n ∧ B.card = n ∧
      ((∀ a ∈ A, ∀ b ∈ B, R a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ R a b)) := by
  obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hY
  let eX : Fin N ≃ X' := (Fintype.equivFinOfCardEq (by simpa using hX'card)).symm
  let eY : Fin N ≃ Y' := (Fintype.equivFinOfCardEq (by simpa using hY'card)).symm
  let fX : Fin N ↪ α := ⟨fun i ↦ (eX i).val, Subtype.val_injective.comp eX.injective⟩
  let fY : Fin N ↪ β := ⟨fun j ↦ (eY j).val, Subtype.val_injective.comp eY.injective⟩
  obtain ⟨A, B, hA, hB, hAB⟩ :=
    (isBipartiteRamsey_iff_forall_rel N n).mp h fun i j ↦ R (fX i) (fY j)
  refine ⟨A.map fX, ?_, B.map fY, ?_, by simp [hA], by simp [hB], hAB.imp ?_ ?_⟩
  · intro _ ha; rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩; exact hX'sub (eX i).property
  · intro _ hb; rcases Finset.mem_map.mp hb with ⟨j, _, rfl⟩; exact hY'sub (eY j).property
  · intro hpos _ ha _ hb; rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩; exact hpos i hi j hj
  · intro hneg _ ha _ hb; rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩; exact hneg i hi j hj

/-- Monotonicity of `PaperLib.SimpleGraph.IsBipartiteRamsey` in the host part size `N`. -/
theorem IsBipartiteRamsey.mono_left {N N' n : ℕ} (h : IsBipartiteRamsey N n) (hN : N ≤ N') :
    IsBipartiteRamsey N' n := by
  rw [isBipartiteRamsey_iff_forall_rel]; intro R
  have hc : N ≤ (Finset.univ : Finset (Fin N')).card := by simpa using hN
  obtain ⟨A, _, B, _, hA, hB, hAB⟩ := h.exists_complete_or_anticomplete R hc hc
  exact ⟨A, B, hA, hB, hAB⟩

/-- Antitonicity of `PaperLib.SimpleGraph.IsBipartiteRamsey` in the target part size `n`. -/
theorem IsBipartiteRamsey.anti_right {N n n' : ℕ} (h : IsBipartiteRamsey N n) (hn : n' ≤ n) :
    IsBipartiteRamsey N n' := by
  rw [isBipartiteRamsey_iff_forall_rel] at h ⊢; intro R
  obtain ⟨A, B, hA, hB, hAB⟩ := h R
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (hA ▸ hn)
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (hB ▸ hn)
  exact ⟨A', B', hA'card, hB'card, hAB.imp
    (fun hp a ha b hb ↦ hp a (hA'sub ha) b (hB'sub hb))
    (fun hn a ha b hb ↦ hn a (hA'sub ha) b (hB'sub hb))⟩

/-- Every host size `N` trivially satisfies `IsBipartiteRamsey N 0` via empty subsets. -/
@[simp]
theorem isBipartiteRamsey_zero (N : ℕ) : IsBipartiteRamsey N 0 :=
  fun _ _ ↦ ⟨∅, ∅, rfl, rfl, Or.inl fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- Exact characterization at target size `1`: `IsBipartiteRamsey N 1 ↔ 1 ≤ N`. -/
@[simp]
theorem isBipartiteRamsey_one_iff (N : ℕ) : IsBipartiteRamsey N 1 ↔ 1 ≤ N := by
  refine ⟨fun h ↦ by obtain ⟨A, _, hA, _, _⟩ := h ⊥ bot_le; simpa [hA] using Finset.card_le_univ A,
    fun hN G _ ↦ ?_⟩
  let i₀ : Fin N := ⟨0, hN⟩
  refine ⟨{i₀}, {i₀}, rfl, rfl, (em (G.Adj (Sum.inl i₀) (Sum.inr i₀))).imp ?_ ?_⟩ <;>
    exact fun h _ ha _ hb ↦ by rwa [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

/-- Any `IsBipartiteRamsey N n` witness forces `n ≤ N`. -/
theorem le_of_isBipartiteRamsey {N n : ℕ} (h : IsBipartiteRamsey N n) : n ≤ N := by
  obtain ⟨A, _, hA, _, _⟩ := h ⊥ bot_le; simpa [hA] using Finset.card_le_univ A

private lemma card_preimage_of_forall_mem {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {S : Finset β} (hS : ∀ y ∈ S, ∃ x : α, y = f x) : (S.preimage f hf.injOn).card = S.card := by
  have hmap : (S.preimage f hf.injOn).map ⟨f, hf⟩ = S := by
    ext y; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ by obtain ⟨x, rfl⟩ := hS y hy; exact ⟨x, hy, rfl⟩⟩
  rw [← Finset.card_map ⟨f, hf⟩, hmap]

private lemma exists_card_adj_of_isCompleteBetween_inl {V : Type*} {G : SimpleGraph (V ⊕ V)}
    (hG : G ≤ completeBipartiteGraph V V) {L R : Finset (V ⊕ V)} {n : ℕ}
    (hL : L.card = n) (hR : R.card = n) (hcomp : G.IsCompleteBetween L R)
    {v₀ : V} (hv₀ : Sum.inl v₀ ∈ L) {y₀ : V ⊕ V} (hy₀ : y₀ ∈ R) :
    ∃ A B : Finset V, A.card = n ∧ B.card = n ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b) := by
  have hRinr : ∀ y ∈ R, ∃ w : V, y = Sum.inr w := fun y hy ↦ by
    have hadj := hG (hcomp hv₀ hy)
    cases y with | inl _ => simp [completeBipartiteGraph_adj] at hadj | inr w => exact ⟨w, rfl⟩
  obtain ⟨w₀, hw₀⟩ := hRinr y₀ hy₀
  have hLinl : ∀ x ∈ L, ∃ v : V, x = Sum.inl v := fun x hx ↦ by
    have hadj := hG (hcomp hx hy₀); rw [hw₀] at hadj
    cases x with | inl v => exact ⟨v, rfl⟩ | inr _ => simp [completeBipartiteGraph_adj] at hadj
  exact ⟨L.preimage Sum.inl Sum.inl_injective.injOn, R.preimage Sum.inr Sum.inr_injective.injOn,
    (card_preimage_of_forall_mem Sum.inl_injective hLinl).trans hL,
    (card_preimage_of_forall_mem Sum.inr_injective hRinr).trans hR,
    fun _ ha _ hb ↦ hcomp (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)⟩

private lemma exists_card_adj_of_isContained {V : Type*} {G : SimpleGraph (V ⊕ V)}
    (hG : G ≤ completeBipartiteGraph V V) {n : ℕ}
    (hcont : completeBipartiteGraph (Fin n) (Fin n) ⊑ G) :
    ∃ A B : Finset V, A.card = n ∧ B.card = n ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b) := by
  classical
  cases n with
  | zero => exact ⟨∅, ∅, rfl, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k =>
    rw [completeBipartiteGraph_isContained_iff] at hcont
    rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
    simp only [Fintype.card_fin] at hLcard hRcard
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    cases hx₀' : x₀ with
    | inl v₀ =>
      exact exists_card_adj_of_isCompleteBetween_inl hG hLcard hRcard hcomp (hx₀' ▸ hx₀) hy₀
    | inr w₀ =>
      have hadj := hG (hcomp hx₀ hy₀); rw [hx₀'] at hadj
      cases hy₀' : y₀ with
      | inr _ => rw [hy₀'] at hadj; simp [completeBipartiteGraph_adj] at hadj
      | inl v₀ =>
        exact exists_card_adj_of_isCompleteBetween_inl hG hRcard hLcard
          (fun _ hy _ hx ↦ (hcomp hx hy).symm) (hy₀' ▸ hy₀) hx₀

/-- In a bipartite graph `G ≤ completeBipartiteGraph V V`, an `n × n` complete bipartite subgraph
between the two parts exists if and only if `completeBipartiteGraph (Fin n) (Fin n)` embeds as an
induced subgraph of `G`. -/
theorem exists_completeBipartite_iff_nonempty_embedding {V : Type*} {G : SimpleGraph (V ⊕ V)}
    (hG : G ≤ completeBipartiteGraph V V) (n : ℕ) :
    (∃ A B : Finset V, A.card = n ∧ B.card = n ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) ↔
    Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G) := by
  refine ⟨?_, fun ⟨f⟩ ↦ exists_card_adj_of_isContained hG ⟨⟨f.toHom, f.injective⟩⟩⟩
  rintro ⟨A, B, hA, hB, hAB⟩
  let eA : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let eB : Fin n ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let f : Fin n ⊕ Fin n ↪ V ⊕ V :=
    ⟨Sum.map (fun i ↦ (eA i).val) (fun j ↦ (eB j).val),
     Function.Injective.sumMap (Subtype.val_injective.comp eA.injective)
       (Subtype.val_injective.comp eB.injective)⟩
  refine ⟨⟨f, ?_⟩⟩
  rintro (i | j) (i' | j')
  · simp only [f, Function.Embedding.coeFn_mk, Sum.map_inl, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self, iff_false]
    exact fun hadj ↦ by simpa [completeBipartiteGraph_adj] using hG hadj
  · simpa [f, completeBipartiteGraph_adj] using hAB (eA i).val (eA i).property (eB j').val
      (eB j').property
  · simpa [f, completeBipartiteGraph_adj] using (hAB (eA i').val (eA i').property (eB j).val
      (eB j).property).symm
  · simp only [f, Function.Embedding.coeFn_mk, Sum.map_inr, completeBipartiteGraph_adj,
      Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, false_and, and_false, or_self, iff_false]
    exact fun hadj ↦ by simpa [completeBipartiteGraph_adj] using hG hadj

/-- For `G ≤ completeBipartiteGraph V V`, containing an induced copy (`↪g`) of
`completeBipartiteGraph (Fin n) (Fin n)` is equivalent to containing a subgraph copy (`⊑`). -/
theorem nonempty_embedding_completeBipartiteGraph_iff_isContained {V : Type*}
    {G : SimpleGraph (V ⊕ V)} (hG : G ≤ completeBipartiteGraph V V) (n : ℕ) :
    Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G) ↔
      completeBipartiteGraph (Fin n) (Fin n) ⊑ G :=
  ⟨fun ⟨f⟩ ↦ ⟨⟨f.toHom, f.injective⟩⟩,
   fun h ↦ (exists_completeBipartite_iff_nonempty_embedding hG n).mp
     (exists_card_adj_of_isContained hG h)⟩

/-- Equivalence between `PaperLib.SimpleGraph.IsBipartiteRamsey` and induced copies (`↪g`) of
`completeBipartiteGraph (Fin n) (Fin n)` in `G` or its bipartite complement. -/
theorem isBipartiteRamsey_iff_nonempty_embedding (N n : ℕ) :
    IsBipartiteRamsey N n ↔
      ∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
        Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g G) ∨
          Nonempty (completeBipartiteGraph (Fin n) (Fin n) ↪g
            completeBipartiteGraph (Fin N) (Fin N) \ G) := by
  refine forall₂_congr fun G hG ↦ ?_
  rw [← exists_completeBipartite_iff_nonempty_embedding hG n,
    ← exists_completeBipartite_iff_nonempty_embedding sdiff_le n]
  refine ⟨fun ⟨A, B, hA, hB, h⟩ ↦ h.imp (fun hp ↦ ⟨A, B, hA, hB, hp⟩) (fun hn ↦ ⟨A, B, hA, hB,
      fun a ha b hb ↦ (sdiff_adj ..).mpr ⟨by simp [completeBipartiteGraph_adj], hn a ha b hb⟩⟩),
    fun h ↦ h.elim (fun ⟨A, B, hA, hB, hAB⟩ ↦ ⟨A, B, hA, hB, Or.inl hAB⟩)
      (fun ⟨A, B, hA, hB, hAB⟩ ↦ ⟨A, B, hA, hB, Or.inr fun a ha b hb ↦
        ((sdiff_adj ..).mp (hAB a ha b hb)).2⟩)⟩

/-- Equivalence between `PaperLib.SimpleGraph.IsBipartiteRamsey` and subgraph copies (`⊑`) of
`completeBipartiteGraph (Fin n) (Fin n)` in `G` or its bipartite complement. -/
theorem isBipartiteRamsey_iff_isContained (N n : ℕ) :
    IsBipartiteRamsey N n ↔
      ∀ G : SimpleGraph (Fin N ⊕ Fin N), G ≤ completeBipartiteGraph (Fin N) (Fin N) →
        completeBipartiteGraph (Fin n) (Fin n) ⊑ G ∨
          completeBipartiteGraph (Fin n) (Fin n) ⊑
            completeBipartiteGraph (Fin N) (Fin N) \ G := by
  rw [isBipartiteRamsey_iff_nonempty_embedding]
  exact forall₂_congr fun G hG ↦
    or_congr (nonempty_embedding_completeBipartiteGraph_iff_isContained hG n)
      (nonempty_embedding_completeBipartiteGraph_iff_isContained sdiff_le n)

/-- The diagonal bipartite Ramsey number `b(n)`: the least natural number `N` such that every
bipartite graph `G ≤ completeBipartiteGraph (Fin N) (Fin N)` contains an `n × n` complete or
anti-complete bipartite subgraph between its two parts. -/
noncomputable def bipartiteRamsey (n : ℕ) : ℕ := sInf {N : ℕ | IsBipartiteRamsey N n}

/-- Definitional equality for `PaperLib.SimpleGraph.bipartiteRamsey`. -/
theorem bipartiteRamsey_def (n : ℕ) :
    bipartiteRamsey n = sInf {N : ℕ | IsBipartiteRamsey N n} := by rfl

end BipartiteRamseyPredicate

/-! ### 2. Oriented Star Counting, Discrete Convexity, and Double-Counting Engine -/

section ThomasonEngine

private lemma sum_base_add_ite {N : ℕ} (f : Fin N → ℕ) (P : Fin N → Prop) [DecidablePred P]
    (base δ : ℕ) (hf : ∀ x : Fin N, f x = base + if P x then δ else 0) :
    ∑ x : Fin N, f x = N * base + δ * #(Finset.univ.filter P) := by
  rw [Finset.sum_congr rfl fun x _ ↦ hf x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, mul_comm #(Finset.univ.filter P)]

private lemma forall_eq_of_le_of_sum_eq {N c : ℕ} {f : Fin N → ℕ} (hle : ∀ x, f x ≤ c)
    (hsum : ∑ x, f x = N * c) (x : Fin N) : f x = c :=
  (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := f) (g := fun _ ↦ c)
    fun y _ ↦ hle y).mp (by simpa [Finset.sum_const, smul_eq_mul] using hsum) x (Finset.mem_univ x)

private lemma forall_eq_of_ge_of_sum_eq {N c : ℕ} {f : Fin N → ℕ} (hge : ∀ x, c ≤ f x)
    (hsum : ∑ x, f x = N * c) (x : Fin N) : f x = c :=
  ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ ↦ c) (g := f)
    fun y _ ↦ hge y).mp (by simpa [Finset.sum_const, smul_eq_mul] using hsum.symm)
    x (Finset.mem_univ x)).symm

private lemma sum_descFactorial_card_filter_right_le {V W : Type*} [Fintype V] [Fintype W]
    (R : V → W → Prop) [DecidableRel R] {s t : ℕ}
    (hfree : ∀ (S : Finset V) (T : Finset W), S.card = s → T.card = t →
      ∃ v ∈ S, ∃ w ∈ T, ¬ R v w) :
    ∑ w : W, (#(Finset.univ.filter fun v : V ↦ R v w)).descFactorial s ≤
      (t - 1) * (Fintype.card V).descFactorial s := by
  classical
  have hch : ∑ w : W, (#(Finset.univ.filter fun v : V ↦ R v w)).choose s ≤
      (t - 1) * (Fintype.card V).choose s := by
    have hcount : ∑ w : W, (#(Finset.univ.filter fun v : V ↦ R v w)).choose s =
        ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
          #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, R v w) := by
      rw [show ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
            #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, R v w) =
          ∑ w : W, #(((Finset.univ : Finset V).powersetCard s).filter fun S ↦ ∀ v ∈ S, R v w) by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.card_powersetCard]; congr 1; ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      rw [subset_iff]; simp only [mem_filter, mem_univ, true_and]; exact and_comm
    rw [hcount]
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm])
    by_contra hlt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (by omega : t ≤ #(Finset.univ.filter fun w : W ↦ ∀ v ∈ S, R v w))
    obtain ⟨v, hv, w, hw, hnr⟩ := hfree S T (Finset.mem_powersetCard.mp hS).2 hTcard
    exact hnr ((Finset.mem_filter.mp (hTsub hw)).2 v hv)
  have h := Nat.mul_le_mul_left s.factorial hch; rw [Finset.mul_sum] at h
  calc ∑ w : W, (#(Finset.univ.filter fun v : V ↦ R v w)).descFactorial s
      = ∑ w : W, s.factorial * (#(Finset.univ.filter fun v : V ↦ R v w)).choose s :=
        Finset.sum_congr rfl fun _ _ ↦ Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ s.factorial * ((t - 1) * (Fintype.card V).choose s) := h
    _ = (t - 1) * (Fintype.card V).descFactorial s := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

private lemma sum_update_eq {m : ℕ} (f : Fin m → ℕ) (i : Fin m) (a : ℕ) (φ : ℕ → ℕ) :
    ∑ k : Fin m, φ (Function.update f i a k) + φ (f i) = ∑ k : Fin m, φ (f k) + φ a := by
  have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ φ (Function.update f i a k))
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ φ (f k)) (Finset.mem_univ i)
  have h3 : ∑ k ∈ Finset.univ.erase i, φ (Function.update f i a k) =
      ∑ k ∈ Finset.univ.erase i, φ (f k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  simp only [Function.update_self] at h1; rw [h3] at h1; omega

private lemma exists_le_sum_eq {m : ℕ} :
    ∀ (d E : ℕ) (f : Fin m → ℕ), E ≤ ∑ i, f i → ∑ i, f i - E = d →
      ∃ g : Fin m → ℕ, (∀ i, g i ≤ f i) ∧ ∑ i, g i = E
  | 0, _, f, hE, hd => ⟨f, fun _ ↦ le_rfl, by omega⟩
  | d + 1, E, f, hE, hd => by
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, f i ≠ 0)
    have hsum := sum_update_eq f j (f j - 1) (fun x ↦ x)
    obtain ⟨g, hg, hgs⟩ :=
      exists_le_sum_eq d E (Function.update f j (f j - 1)) (by omega) (by omega)
    exact ⟨g, fun i ↦ (hg i).trans (by by_cases hi : i = j <;> simp [hi]), hgs⟩

private def starMinDesc (E m s : ℕ) : ℕ :=
  (E % m) * (E / m + 1).descFactorial s + (m - E % m) * (E / m).descFactorial s

private lemma choose_discrete_convexity_eq {m : ℕ} (hm : 0 < m) (s E : ℕ) :
    ∀ (S : ℕ) (f : Fin m → ℕ), ∑ i, f i = E → ∑ i, (f i) ^ 2 = S →
      (E % m) * (E / m + 1).choose s + (m - E % m) * (E / m).choose s ≤ ∑ i, (f i).choose s := by
  intro S; induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro f hsum hsq
    by_cases hgap : ∃ i j : Fin m, f i + 2 ≤ f j
    · rcases hgap with ⟨i, j, hij⟩
      have hne : i ≠ j := fun h ↦ by subst h; omega
      let f₁ := Function.update f i (f i + 1); let f' := Function.update f₁ j (f j - 1)
      have hf₁j : f₁ j = f j := Function.update_of_ne hne.symm _ _
      have hpair : ∀ φ : ℕ → ℕ,
          ∑ k, φ (f' k) + φ (f i) + φ (f j) = ∑ k, φ (f k) + φ (f i + 1) + φ (f j - 1) :=
        fun φ ↦ by
          have h1 : ∑ k, φ (f' k) + φ (f₁ j) = ∑ k, φ (f₁ k) + φ (f j - 1) :=
            sum_update_eq f₁ j (f j - 1) φ
          have h2 : ∑ k, φ (f₁ k) + φ (f i) = ∑ k, φ (f k) + φ (f i + 1) :=
            sum_update_eq f i (f i + 1) φ
          rw [hf₁j] at h1; omega
      have hsum' : ∑ k, f' k = E := by have := hpair (fun x ↦ x); omega
      have hsq_lt : ∑ k, (f' k) ^ 2 < S := by
        have h1 := hpair (· ^ 2); set b := f j - 1; have hfj : f j = b + 1 := by omega
        rw [hfj] at h1; have : (f i + 1) ^ 2 + b ^ 2 < (f i) ^ 2 + (b + 1) ^ 2 := by nlinarith
        omega
      have hch_le : ∑ k, (f' k).choose s ≤ ∑ k, (f k).choose s := by
        have h1 := hpair (·.choose s)
        have : (f i + 1).choose s + (f j - 1).choose s ≤ (f i).choose s + (f j).choose s := by
          cases s with
          | zero => simp
          | succ s' =>
            set b := f j - 1; have hfj : f j = b + 1 := by omega
            rw [hfj, Nat.choose_succ_succ (f i) s', Nat.choose_succ_succ b s']
            simp only [Nat.succ_eq_add_one]
            have := Nat.choose_le_choose s' (by omega : f i ≤ b); omega
        omega
      exact (ih _ hsq_lt f' hsum' rfl).trans hch_le
    · push Not at hgap
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
      let mn := Finset.univ.inf' hne f
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne f
      have hbounds : ∀ k : Fin m, f k = mn ∨ f k = mn + 1 := fun k ↦ by
        have := Finset.inf'_le f (Finset.mem_univ k); have := hgap i₀ k; omega
      let A := Finset.univ.filter fun k : Fin m ↦ f k = mn + 1
      have hAlt : #A < m := by
        simpa using Finset.card_lt_card (s := A) (Finset.ssubset_iff_subset_ne.mpr
          ⟨subset_univ _, fun h ↦ by
            have : i₀ ∈ A := h ▸ Finset.mem_univ i₀; simp only [A, mem_filter] at this; omega⟩)
      have hEeq : E = m * mn + #A := by
        simpa [A, hsum] using sum_base_add_ite f (fun k ↦ f k = mn + 1) mn 1
          fun k ↦ by rcases hbounds k with h | h <;> simp [h]
      have hq : E / m = mn := by rw [hEeq, Nat.mul_add_div hm, Nat.div_eq_of_lt hAlt, add_zero]
      have hr : E % m = #A := by rw [hEeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hAlt]
      have hcompl : #(Finset.univ.filter fun k : Fin m ↦ ¬ f k = mn + 1) = m - #A := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun k ↦ f k = mn + 1)
        simp only [Finset.card_univ, Fintype.card_fin] at h; dsimp [A]; omega
      rw [Finset.sum_congr rfl fun k _ ↦
        (by rcases hbounds k with h | h <;> simp [h] :
          (f k).choose s = if f k = mn + 1 then (mn + 1).choose s else mn.choose s),
        Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        hcompl, hq, hr]

private lemma descFactorial_discrete_convexity {m : ℕ} (hm : 0 < m) (s E : ℕ) (f : Fin m → ℕ)
    (hE : E ≤ ∑ i, f i) : starMinDesc E m s ≤ ∑ i, (f i).descFactorial s := by
  obtain ⟨g, hg, hgs⟩ := exists_le_sum_eq (∑ i, f i - E) E f hE rfl
  have h := Nat.mul_le_mul_left s.factorial ((choose_discrete_convexity_eq hm s E _ g hgs rfl).trans
    (Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose s (hg i)))
  rw [mul_add, Finset.mul_sum] at h
  calc starMinDesc E m s
      = s.factorial * ((E % m) * (E / m + 1).choose s) +
          s.factorial * ((m - E % m) * (E / m).choose s) := by
        dsimp [starMinDesc]; simp only [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ ∑ i, s.factorial * (f i).choose s := h
    _ = ∑ i, (f i).descFactorial s :=
        Finset.sum_congr rfl fun _ _ ↦ (Nat.descFactorial_eq_factorial_mul_choose _ _).symm

private def rowDeg {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) : ℕ :=
  #(Finset.univ.filter fun y : Fin N ↦ R x y)

private abbrev colDeg {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (y : Fin N) : ℕ :=
  rowDeg (fun b a ↦ R a b) y

private def eVal {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) : ℕ :=
  ∑ y : {y : Fin N // R x y},
    #(Finset.univ.filter fun x' : {x' : Fin N // x' ≠ x} ↦ R x'.val y.val)

private lemma rowDeg_le {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) :
    rowDeg R x ≤ N := by
  simpa [rowDeg] using Finset.card_le_univ (Finset.univ.filter fun y : Fin N ↦ R x y)

private lemma rowDeg_compl {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) :
    rowDeg (fun a b ↦ ¬ R a b) x = N - rowDeg R x := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun y ↦ R x y)
  simp only [Finset.card_univ, Fintype.card_fin] at h; dsimp [rowDeg]; omega

private lemma eVal_eq_sum_right {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) :
    eVal R x = ∑ x' : {x' : Fin N // x' ≠ x},
      #(Finset.univ.filter fun y : {y : Fin N // R x y} ↦ R x'.val y.val) := by
  dsimp [eVal]; simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma card_otherSub {N : ℕ} (x : Fin N) : Fintype.card {x' : Fin N // x' ≠ x} = N - 1 := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun x' : Fin N ↦ x' ≠ x) = Finset.univ.erase x
      by ext x'; simp [Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

private lemma eVal_not_not {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) :
    eVal (fun a b ↦ ¬ ¬ R a b) x = eVal R x := by
  dsimp [eVal]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ not_not) _ _ fun _ ↦ by
    congr 1; ext; simp

private lemma sum_eVal_eq_sum_colDeg_mul_pred {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] :
    ∑ x : Fin N, eVal R x = ∑ y : Fin N, colDeg R y * (colDeg R y - 1) := by
  have he : ∀ x : Fin N, eVal R x = ∑ y : Fin N,
      if R x y then #(Finset.univ.filter fun x' : Fin N ↦ x' ≠ x ∧ R x' y) else 0 := fun x ↦ by
    symm; rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
    let eY : {y : Fin N // y ∈ Finset.univ.filter fun y : Fin N ↦ R x y} ≃ {y : Fin N // R x y} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    refine Fintype.sum_equiv eY _ _ fun y ↦ ?_
    let f : {x' : Fin N // x' ≠ x} ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map f]; congr 1; ext x'
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f, eY,
      Function.Embedding.coeFn_mk, Equiv.subtypeEquivRight_apply_coe]
    exact ⟨fun ⟨hne, hr⟩ ↦ ⟨⟨x', hne⟩, hr, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨z.property, hz⟩⟩
  rw [Finset.sum_congr rfl fun x _ ↦ he x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun x hx ↦ ?_, Finset.sum_const, smul_eq_mul]
  · rfl
  · rw [show (Finset.univ.filter fun x' : Fin N ↦ x' ≠ x ∧ R x' y) =
        (Finset.univ.filter fun x' : Fin N ↦ R x' y).erase x by ext x'; simp [Finset.mem_erase],
      Finset.card_erase_of_mem hx, colDeg, rowDeg]

private lemma cherry_sum_eq (k c : ℕ) (hc : c ≤ 2 * k + 1) :
    ((c * (c - 1) + (2 * k + 1 - c) * (2 * k - c) : ℕ) : ℤ) =
      2 * (k : ℤ) ^ 2 + 2 * ((c : ℤ) - k) * ((c : ℤ) - k - 1) := by
  by_cases hc0 : c = 0
  · subst hc0; simp only [zero_mul, Nat.sub_zero, zero_add]; push_cast; ring
  · by_cases hc1 : c = 2 * k + 1
    · subst hc1; simp only [Nat.add_sub_cancel, Nat.sub_self, zero_mul, add_zero]; push_cast; ring
    · have h1 : 1 ≤ c := by omega
      have h2 : c ≤ 2 * k := by omega
      zify [h1, h2, hc]; ring

private lemma cherry_sum_ge (k c : ℕ) (hc : c ≤ 2 * k + 1) :
    2 * k ^ 2 ≤ c * (c - 1) + (2 * k + 1 - c) * (2 * k - c) := by
  have heq := cherry_sum_eq k c hc
  have hprod : (0 : ℤ) ≤ ((c : ℤ) - k) * ((c : ℤ) - k - 1) := by
    rcases le_or_gt (c : ℤ) k with hle | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact Int.ofNat_le.mp (by rw [heq]; push_cast; linarith)

private lemma cherry_sum_eq_iff {k c : ℕ} (hc : c ≤ 2 * k + 1) :
    c * (c - 1) + (2 * k + 1 - c) * (2 * k - c) = 2 * k ^ 2 ↔ c = k ∨ c = k + 1 := by
  have heq := cherry_sum_eq k c hc
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl <;> (apply Int.ofNat_inj.mp; rw [heq]; push_cast; ring)⟩
  have h' : ((c * (c - 1) + (2 * k + 1 - c) * (2 * k - c) : ℕ) : ℤ) = ((2 * k ^ 2 : ℕ) : ℤ) :=
    congrArg Int.ofNat h
  rw [heq] at h'; push_cast at h'
  rcases mul_eq_zero.mp (by linarith : ((c : ℤ) - k) * ((c : ℤ) - k - 1) = 0) with h1 | h2 <;>
    omega

private lemma sum_eVal_add_ge {k : ℕ} (R : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop)
    [DecidableRel R] :
    (2 * k + 1) * (2 * k ^ 2) ≤
      ∑ x : Fin (2 * k + 1), (eVal R x + eVal (fun a b ↦ ¬ R a b) x) := by
  rw [Finset.sum_add_distrib, sum_eVal_eq_sum_colDeg_mul_pred, sum_eVal_eq_sum_colDeg_mul_pred,
    ← Finset.sum_add_distrib]
  refine (by simp [Finset.sum_const] :
      (2 * k + 1) * (2 * k ^ 2) = ∑ _y : Fin (2 * k + 1), 2 * k ^ 2).trans_le
    (Finset.sum_le_sum fun y _ ↦ ?_)
  simp only [colDeg]
  rw [rowDeg_compl (fun b a ↦ R a b),
    show 2 * k + 1 - rowDeg (fun b a ↦ R a b) y - 1 = 2 * k - rowDeg (fun b a ↦ R a b) y by omega]
  exact cherry_sum_ge k (rowDeg (fun b a ↦ R a b) y) (rowDeg_le (fun b a ↦ R a b) y)

private lemma nbrRel_oriented_free {N n : ℕ} (hn : 1 ≤ n) (R : Fin N → Fin N → Prop)
    (hfree : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (x : Fin N) :
    ∀ (S : Finset {y : Fin N // R x y}) (T : Finset {x' : Fin N // x' ≠ x}),
      S.card = n → T.card = n - 1 → ∃ y ∈ S, ∃ x' ∈ T, ¬ R x'.val y.val := by
  intro S T hS hT; by_contra hall; push Not at hall
  let B₀ : Finset (Fin N) := S.map ⟨Subtype.val, Subtype.val_injective⟩
  let A' : Finset (Fin N) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hxnot : x ∉ A' := fun hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨x', _, hxx'⟩; exact x'.property hxx'
  obtain ⟨a, ha, b, hb, hnr⟩ := hfree (insert x A') B₀
    (by rw [Finset.card_insert_of_notMem hxnot, Finset.card_map, hT]; omega)
    (by rw [Finset.card_map, hS])
  rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact hnr y.property
  · rcases Finset.mem_map.mp ha' with ⟨x', hx', rfl⟩; exact hnr (hall y hy x' hx')

private lemma starMinDesc_le_of_le_eVal {N M n E : ℕ} (hn : 1 ≤ n) (hM : 0 < M) (hNM : N - 1 = M)
    (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hfree : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (x : Fin N) (hE : E ≤ eVal R x) :
    starMinDesc E M n ≤ (n - 2) * (rowDeg R x).descFactorial n := by
  rw [eVal_eq_sum_right] at hE
  let e : {x' : Fin N // x' ≠ x} ≃ Fin M := Fintype.equivFinOfCardEq (by rw [card_otherSub, hNM])
  let f : Fin M → ℕ := fun i ↦
    #(Finset.univ.filter fun y : {y : Fin N // R x y} ↦ R (e.symm i).val y.val)
  have hf_sum : ∑ i : Fin M, f i = ∑ w : {x' : Fin N // x' ≠ x},
      #(Finset.univ.filter fun y : {y : Fin N // R x y} ↦ R w.val y.val) :=
    Fintype.sum_equiv e.symm f _ fun _ ↦ rfl
  have hf_desc : ∑ i : Fin M, (f i).descFactorial n = ∑ w : {x' : Fin N // x' ≠ x},
      (#(Finset.univ.filter fun y : {y : Fin N // R x y} ↦ R w.val y.val)).descFactorial n :=
    Fintype.sum_equiv e.symm (fun i ↦ (f i).descFactorial n) _ fun _ ↦ rfl
  have hstar := sum_descFactorial_card_filter_right_le
    (fun (y : {y : Fin N // R x y}) (w : {x' : Fin N // x' ≠ x}) ↦ R w.val y.val)
    (nbrRel_oriented_free hn R hfree x)
  rw [Fintype.card_subtype, show n - 1 - 1 = n - 2 by omega] at hstar
  exact (descFactorial_discrete_convexity hM n E f (hf_sum.symm ▸ hE)).trans
    (hf_desc.trans_le hstar)

private lemma eVal_le_of_dir1 {N M n b E : ℕ} (hn : 1 ≤ n) (hM : 0 < M) (hNM : N - 1 = M)
    (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hfree : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (x : Fin N) (hux : rowDeg R x ≤ b)
    (hbound : (n - 2) * b.descFactorial n < starMinDesc (E + 1) M n) : eVal R x ≤ E := by
  by_contra hgt
  have h1 := starMinDesc_le_of_le_eVal hn hM hNM R hfree x (by omega : E + 1 ≤ eVal R x)
  have hmono : (rowDeg R x).descFactorial n ≤ b.descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left n.factorial (Nat.choose_le_choose n hux)
  have := Nat.mul_le_mul_left (n - 2) hmono; omega

private lemma eVal_le_of_dir2 {N M n b E : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hNM : N - 1 = M)
    (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hfree : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (x : Fin N) (hux : rowDeg R x ≤ b)
    (hbound : (n - 1) * M.descFactorial (n - 1) < starMinDesc (E + 1) b (n - 1)) :
    eVal R x ≤ E := by
  by_contra hgt
  let V := {y : Fin N // R x y}; let W := {x' : Fin N // x' ≠ x}
  set u : ℕ := Fintype.card V
  have hu : u ≤ b := by dsimp [u, V]; rw [Fintype.card_subtype]; exact hux
  let e : V ≃ Fin u := Fintype.equivFin V
  let f : Fin b → ℕ := fun i ↦
    if h : i.val < u then #(Finset.univ.filter fun w : W ↦ R w.val (e.symm ⟨i.val, h⟩).val) else 0
  have hpad : ∀ (φ : ℕ → ℕ), φ 0 = 0 →
      ∑ i : Fin b, φ (f i) = ∑ v : V, φ (#(Finset.univ.filter fun w : W ↦ R w.val v.val)) :=
    fun φ hφ0 ↦ by
      let ι : Fin u ↪ Fin b := Fin.castLEEmb hu
      have hcomp : ∑ i ∈ Finset.univ \ Finset.univ.map ι, φ (f i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : ¬ i.val < u := fun hlt ↦ (Finset.mem_sdiff.mp hi).2
            (Finset.mem_map.mpr ⟨(⟨i.val, hlt⟩ : Fin u), Finset.mem_univ _, Fin.ext rfl⟩)
          simp [f, hnot, hφ0]
      rw [← Finset.union_sdiff_of_subset (subset_univ (Finset.univ.map ι)),
        Finset.sum_union disjoint_sdiff_self_right, hcomp, add_zero, Finset.sum_map,
        show ∑ j : Fin u, φ (f (ι j)) =
            ∑ j : Fin u, φ (#(Finset.univ.filter fun w : W ↦ R w.val (e.symm j).val)) from
          Finset.sum_congr rfl fun j _ ↦ by simp [f, ι, j.isLt]]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hf_sum : ∑ i : Fin b, f i = eVal R x := hpad (fun z ↦ z) rfl
  have hconv := descFactorial_discrete_convexity hb (n - 1) (E + 1) f (by omega)
  have hf_desc := hpad (·.descFactorial (n - 1)) (by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩; rw [hm, Nat.descFactorial_succ]; simp)
  have hstar := sum_descFactorial_card_filter_right_le (fun (w : W) (v : V) ↦ R w.val v.val)
    fun T S hT hS ↦ by
      obtain ⟨v, hv, w, hw, hnr⟩ := nbrRel_oriented_free (by omega) R hfree x S T hS hT
      exact ⟨w, hw, v, hv, hnr⟩
  rw [card_otherSub, hNM] at hstar; omega

private lemma eVal_le_mul {N M b : ℕ} (hNM : N - 1 = M)
    (R : Fin N → Fin N → Prop) [DecidableRel R] (x : Fin N) (hux : rowDeg R x ≤ b) :
    eVal R x ≤ b * M :=
  (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_univ _).trans
    (by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_subtype,
          card_otherSub, hNM]; exact Nat.mul_le_mul_right M hux)

end ThomasonEngine

/-! ### 3. Proof of Thomason's Theorem -/

section ThomasonProof

private lemma relGraph_degree_inr {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R]
    [DecidableRel (relGraph R).Adj] (y : Fin N) :
    (relGraph R).degree (Sum.inr y) = colDeg R y := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
    show (relGraph R).neighborFinset (Sum.inr y) =
        (Finset.univ.filter fun x : Fin N ↦ R x y).map ⟨Sum.inl, Sum.inl_injective⟩ by
      ext z; rw [_root_.SimpleGraph.mem_neighborFinset]
      cases z with | inl _ => simp [relGraph] | inr _ => simp [relGraph],
    Finset.card_map, colDeg, rowDeg]

private lemma thomason_two : IsBipartiteRamsey 5 2 := by
  classical
  rw [isBipartiteRamsey_iff_forall_rel]
  intro R; by_contra hno; push Not at hno
  let R' : Fin 5 → Fin 5 → Prop := fun a b ↦ ¬ R a b
  have hfreeR : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (relGraph R) := fun hc ↦ by
    obtain ⟨A, B, hA, hB, hAB⟩ :=
      exists_card_adj_of_isContained (relGraph_le_completeBipartiteGraph R) hc
    obtain ⟨a, ha, b, hb, hnr⟩ := (hno A B hA hB).1; exact hnr (hAB a ha b hb)
  have hfreeR' : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (relGraph R') := fun hc ↦ by
    obtain ⟨A, B, hA, hB, hAB⟩ :=
      exists_card_adj_of_isContained (relGraph_le_completeBipartiteGraph R') hc
    obtain ⟨a, ha, b, hb, hr⟩ := (hno A B hA hB).2; exact hAB a ha b hb hr
  have hs1 : ∑ y : Fin 5, (colDeg R y).choose 2 ≤ 10 := by
    simpa only [relGraph_degree_inr, Fintype.card_fin,
      show (2 - 1) * (5 : ℕ).choose 2 = 10 by decide] using
      sum_choose_degree_inr_le_of_free_completeBipartiteGraph
        (relGraph_le_completeBipartiteGraph R) hfreeR
  have hs2 : ∑ y : Fin 5, (5 - colDeg R y).choose 2 ≤ 10 := by
    simpa only [relGraph_degree_inr, R', colDeg, rowDeg_compl (fun b a ↦ R a b), Fintype.card_fin,
      show (2 - 1) * (5 : ℕ).choose 2 = 10 by decide] using
      sum_choose_degree_inr_le_of_free_completeBipartiteGraph
        (relGraph_le_completeBipartiteGraph R') hfreeR'
  have h4 : ∀ c ≤ 5, 4 ≤ c.choose 2 + (5 - c).choose 2 := by decide
  have h23 : ∀ c ≤ 5, c.choose 2 + (5 - c).choose 2 = 4 → c = 2 ∨ c = 3 := by decide
  have hge : ∀ y : Fin 5, 4 ≤ (colDeg R y).choose 2 + (5 - colDeg R y).choose 2 :=
    fun y ↦ h4 (colDeg R y) (rowDeg_le (fun b a ↦ R a b) y)
  have hsum20 : ∑ y : Fin 5, ((colDeg R y).choose 2 + (5 - colDeg R y).choose 2) = 5 * 4 := by
    have hlo := (by decide : 5 * 4 = ∑ _y : Fin 5, 4).trans_le (Finset.sum_le_sum fun y _ ↦ hge y)
    rw [Finset.sum_add_distrib] at hlo ⊢; omega
  have hd23 : ∀ y : Fin 5, colDeg R y = 2 ∨ colDeg R y = 3 := fun y ↦
    h23 (colDeg R y) (rowDeg_le (fun b a ↦ R a b) y) (forall_eq_of_ge_of_sum_eq hge hsum20 y)
  have hs1_eq : ∑ y : Fin 5, (colDeg R y).choose 2 = 10 := by
    rw [Finset.sum_add_distrib] at hsum20; omega
  have hparity := sum_base_add_ite (fun y : Fin 5 ↦ (colDeg R y).choose 2) (fun y ↦ colDeg R y = 3)
    1 2 fun y ↦ by rcases hd23 y with h | h <;> simp [h]
  omega

private def checkInterval (n M N limit a b E₁ E₂ kind₁ kind₂ : ℕ) : Bool :=
  decide (E₁ + E₂ ≤ limit) &&
  (match kind₁ with
   | 0 => decide (b * M ≤ E₁)
   | 1 => decide ((n - 2) * b.descFactorial n < starMinDesc (E₁ + 1) M n)
   | _ => decide (0 < b ∧ (n - 1) * M.descFactorial (n - 1) < starMinDesc (E₁ + 1) b (n - 1))) &&
  (match kind₂ with
   | 0 => decide ((N - a) * M ≤ E₂)
   | 1 => decide ((n - 2) * (N - a).descFactorial n < starMinDesc (E₂ + 1) M n)
   | _ => decide (0 < N - a ∧
            (n - 1) * M.descFactorial (n - 1) < starMinDesc (E₂ + 1) (N - a) (n - 1)))

private def checkIntervals (n M N limit : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | lo, hi, [] => decide (hi < lo)
  | lo, hi, (b, E₁, E₂, k₁, k₂) :: rest =>
    decide (lo ≤ b) && checkInterval n M N limit lo b E₁ E₂ k₁ k₂ &&
      checkIntervals n M N limit (b + 1) hi rest

private lemma eVal_le_of_kind {N M n b E kind : ℕ} (hn : 2 ≤ n) (hM : 0 < M) (hNM : N - 1 = M)
    (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hfree : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (x : Fin N) (hux : rowDeg R x ≤ b)
    (hchk : (match kind with
      | 0 => decide (b * M ≤ E)
      | 1 => decide ((n - 2) * b.descFactorial n < starMinDesc (E + 1) M n)
      | _ => decide (0 < b ∧
          (n - 1) * M.descFactorial (n - 1) < starMinDesc (E + 1) b (n - 1))) = true) :
    eVal R x ≤ E := by
  cases kind with
  | zero => exact (eVal_le_mul hNM R x hux).trans (of_decide_eq_true hchk)
  | succ k => cases k with
    | zero => exact eVal_le_of_dir1 (by omega) hM hNM R hfree x hux (of_decide_eq_true hchk)
    | succ _ =>
      obtain ⟨hb, hbd⟩ := of_decide_eq_true hchk; exact eVal_le_of_dir2 hn hb hNM R hfree x hux hbd

private lemma eVal_add_le_of_checkIntervals {N M n limit : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    (hNM : N - 1 = M) (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hfreeR : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (hfreeB : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, R a b)
    (x : Fin N) :
    ∀ (cert : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (lo hi : ℕ),
      checkIntervals n M N limit lo hi cert = true →
      lo ≤ rowDeg R x → rowDeg R x ≤ hi → eVal R x + eVal (fun a b ↦ ¬ R a b) x ≤ limit
  | [], _, _, hchk, _, _ => by have := of_decide_eq_true hchk; omega
  | (b, E₁, E₂, k₁, k₂) :: rest, lo, hi, hchk, hlo, hhi => by
    simp only [checkIntervals, Bool.and_eq_true] at hchk; rcases hchk with ⟨⟨_, hiv⟩, hrest⟩
    by_cases hle : rowDeg R x ≤ b
    · simp only [checkInterval, Bool.and_eq_true] at hiv; rcases hiv with ⟨⟨hsum, hc₁⟩, hc₂⟩
      have h1 := eVal_le_of_kind hn hM hNM R hfreeR x hle hc₁
      have h2 := eVal_le_of_kind hn hM hNM (fun a b ↦ ¬ R a b) (fun A B hA hB ↦ by
        obtain ⟨a, ha, b, hb, hr⟩ := hfreeB A B hA hB; exact ⟨a, ha, b, hb, not_not.mpr hr⟩)
        x (by rw [rowDeg_compl]; omega) hc₂
      have := of_decide_eq_true hsum; omega
    · exact eVal_add_le_of_checkIntervals hn hM hNM R hfreeR hfreeB x rest (b + 1) hi hrest
        (by omega) hhi

private lemma isBipartiteRamsey_of_cert {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (cert : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hcert : checkIntervals n (2 * k) (2 * k + 1) (2 * k ^ 2 - 1) 0 k cert = true) :
    IsBipartiteRamsey (2 * k + 1) n := by
  classical
  rw [isBipartiteRamsey_iff_forall_rel]
  intro R; by_contra hno; push Not at hno
  have hlt : ∀ x : Fin (2 * k + 1),
      eVal R x + eVal (fun a b ↦ ¬ R a b) x ≤ 2 * k ^ 2 - 1 := fun x ↦ by
    have := rowDeg_le R x
    by_cases hle : rowDeg R x ≤ k
    · exact eVal_add_le_of_checkIntervals hn (by omega) (by omega) R
        (fun A B hA hB ↦ (hno A B hA hB).1) (fun A B hA hB ↦ (hno A B hA hB).2)
        x cert 0 k hcert (Nat.zero_le _) hle
    · have hsym := eVal_add_le_of_checkIntervals hn (by omega) (by omega) (fun a b ↦ ¬ R a b)
        (fun A B hA hB ↦ by
          obtain ⟨a, ha, b, hb, hr⟩ := (hno A B hA hB).2; exact ⟨a, ha, b, hb, not_not.mpr hr⟩)
        (fun A B hA hB ↦ (hno A B hA hB).1) x cert 0 k hcert (Nat.zero_le _)
        (by rw [rowDeg_compl]; omega)
      rw [eVal_not_not, add_comm] at hsym; exact hsym
  have hsum_le := (Finset.sum_le_sum fun x _ ↦ hlt x).trans
    (by simp [Finset.sum_const] :
      ∑ _x : Fin (2 * k + 1), (2 * k ^ 2 - 1) ≤ (2 * k + 1) * (2 * k ^ 2 - 1))
  have hsum_ge := sum_eVal_add_ge R
  have : 1 ≤ 2 * k ^ 2 := by nlinarith
  have := Nat.mul_lt_mul_of_pos_left (by omega : 2 * k ^ 2 - 1 < 2 * k ^ 2)
    (by omega : 0 < 2 * k + 1)
  omega

private lemma thomason_three : IsBipartiteRamsey 17 3 := by
  classical
  rw [isBipartiteRamsey_iff_forall_rel]
  intro R; by_contra hno; push Not at hno
  let R' : Fin 17 → Fin 17 → Prop := fun a b ↦ ¬ R a b
  have hfreeR : ∀ (A B : Finset (Fin 17)), A.card = 3 → B.card = 3 → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b :=
    fun A B hA hB ↦ (hno A B hA hB).1
  have hfreeR' : ∀ (A B : Finset (Fin 17)), A.card = 3 → B.card = 3 → ∃ a ∈ A, ∃ b ∈ B, ¬ R' a b :=
    fun A B hA hB ↦ by
      obtain ⟨a, ha, b, hb, hr⟩ := (hno A B hA hB).2; exact ⟨a, ha, b, hb, not_not.mpr hr⟩
  have hcert : checkIntervals 3 16 17 127 0 7
      [(1, 16, 99, 0, 2), (3, 33, 92, 1, 2), (5, 42, 85, 1, 2),
       (6, 49, 78, 1, 2), (7, 54, 73, 1, 1)] = true := by decide
  have h89 : ∀ (Q : Fin 17 → Fin 17 → Prop) [DecidableRel Q],
      (∀ (A B : Finset (Fin 17)), A.card = 3 → B.card = 3 → ∃ a ∈ A, ∃ b ∈ B, ¬ Q a b) →
      ∀ x : Fin 17, (rowDeg Q x ≤ 8 → eVal Q x ≤ 61) ∧ (rowDeg Q x ≤ 9 → eVal Q x ≤ 67) :=
    fun Q _ hQ x ↦
      ⟨fun h ↦ eVal_le_of_dir1 (by norm_num) (by norm_num) rfl Q hQ x h (by decide),
       fun h ↦ eVal_le_of_dir1 (by norm_num) (by norm_num) rfl Q hQ x h (by decide)⟩
  have hnot89 : ∀ x : Fin 17, rowDeg R x ≤ 7 ∨ 10 ≤ rowDeg R x →
      eVal R x + eVal R' x ≤ 127 := fun x hx ↦ by
    have := rowDeg_le R x
    rcases hx with hlo | hhi
    · exact eVal_add_le_of_checkIntervals (by norm_num) (by norm_num) rfl R hfreeR
        (fun A B hA hB ↦ (hno A B hA hB).2) x _ 0 7 hcert (Nat.zero_le _) hlo
    · have hsym := eVal_add_le_of_checkIntervals (by norm_num) (by norm_num) rfl R' hfreeR' hfreeR
        x _ 0 7 hcert (Nat.zero_le _) (by rw [rowDeg_compl]; omega)
      have hnn : eVal (fun a b ↦ ¬ R' a b) x = eVal R x := eVal_not_not R x
      rw [hnn, add_comm] at hsym; exact hsym
  have hle128 : ∀ x : Fin 17, eVal R x + eVal R' x ≤ 128 := fun x ↦ by
    by_cases h8 : rowDeg R x = 8
    · have := (h89 R hfreeR x).1 (by omega)
      have := (h89 R' hfreeR' x).2 (by rw [rowDeg_compl]; omega); omega
    · by_cases h9 : rowDeg R x = 9
      · have := (h89 R hfreeR x).2 (by omega)
        have := (h89 R' hfreeR' x).1 (by rw [rowDeg_compl]; omega); omega
      · exact (hnot89 x (by omega)).trans (by norm_num)
  have hsum_ge : 17 * 128 ≤ ∑ x : Fin 17, (eVal R x + eVal R' x) := by
    simpa only [show 2 * 8 + 1 = 17 by norm_num, show 2 * 8 ^ 2 = 128 by norm_num] using
      sum_eVal_add_ge (k := 8) R
  have hsum_eq : ∑ x : Fin 17, (eVal R x + eVal R' x) = 17 * 128 := by
    have := (Finset.sum_le_sum fun x _ ↦ hle128 x).trans
      (by decide : ∑ _x : Fin 17, 128 ≤ 17 * 128); omega
  have heach128 := forall_eq_of_le_of_sum_eq hle128 hsum_eq
  have hrow89 : ∀ x : Fin 17, rowDeg R x = 8 ∨ rowDeg R x = 9 := fun x ↦ by
    by_contra h; have := hnot89 x (by omega); have := heach128 x; omega
  have hcol_sum : ∑ y : Fin 17,
      (colDeg R y * (colDeg R y - 1) + (17 - colDeg R y) * (16 - colDeg R y)) = 17 * 128 := by
    rw [Finset.sum_add_distrib, sum_eVal_eq_sum_colDeg_mul_pred,
      sum_eVal_eq_sum_colDeg_mul_pred, ← Finset.sum_add_distrib] at hsum_eq
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).symm.trans hsum_eq
    simp only [colDeg, R']
    rw [rowDeg_compl (fun b a ↦ R a b),
      show 17 - rowDeg (fun b a ↦ R a b) y - 1 = 16 - rowDeg (fun b a ↦ R a b) y by omega]
  have hcol89 : ∀ y : Fin 17, colDeg R y = 8 ∨ colDeg R y = 9 := fun y ↦
    (cherry_sum_eq_iff (k := 8) (rowDeg_le (fun b a ↦ R a b) y)).mp
      (forall_eq_of_ge_of_sum_eq
        (fun z ↦ cherry_sum_ge 8 (colDeg R z) (rowDeg_le (fun b a ↦ R a b) z)) hcol_sum y)
  have hrow_sum := sum_base_add_ite (rowDeg R) (fun x ↦ rowDeg R x = 9) 8 1
    fun x ↦ by rcases hrow89 x with h | h <;> simp [h]
  have hcol_deg_sum := sum_base_add_ite (colDeg R) (fun y ↦ colDeg R y = 9) 8 1
    fun y ↦ by rcases hcol89 y with h | h <;> simp [h]
  have hdeg_eq : ∑ x : Fin 17, rowDeg R x = ∑ y : Fin 17, colDeg R y := by
    simp only [colDeg, rowDeg, Finset.card_filter]; exact Finset.sum_comm
  have heR_sum := sum_base_add_ite (eVal R) (fun x ↦ rowDeg R x = 9) 61 6 fun x ↦ by
    rcases hrow89 x with h | h
    · have := (h89 R hfreeR x).1 (by omega)
      have := (h89 R' hfreeR' x).2 (by rw [rowDeg_compl]; omega)
      have := heach128 x; simp [h]; omega
    · have := (h89 R hfreeR x).2 (by omega)
      have := (h89 R' hfreeR' x).1 (by rw [rowDeg_compl]; omega)
      have := heach128 x; simp [h]; omega
  have hcR_sum := sum_base_add_ite (fun y ↦ colDeg R y * (colDeg R y - 1))
    (fun y ↦ colDeg R y = 9) 56 16 fun y ↦ by rcases hcol89 y with h | h <;> simp [h]
  have := sum_eVal_eq_sum_colDeg_mul_pred R; omega

private lemma thomason_four : IsBipartiteRamsey 49 4 :=
  isBipartiteRamsey_of_cert (n := 4) (k := 24) (by norm_num) (by norm_num)
    [(6, 174, 956, 1, 2), (11, 282, 861, 1, 2), (14, 345, 789, 1, 2), (16, 389, 745, 1, 2),
     (18, 432, 715, 1, 2), (19, 452, 684, 1, 2), (20, 475, 669, 1, 2), (21, 495, 647, 1, 1),
     (22, 517, 626, 1, 1), (23, 539, 603, 1, 1), (24, 560, 583, 1, 1)] (by decide)

private lemma thomason_five : IsBipartiteRamsey 129 5 :=
  isBipartiteRamsey_of_cert (n := 5) (k := 64) (by norm_num) (by norm_num)
    [(16, 1108, 7041, 1, 2), (28, 1830, 6327, 1, 2), (37, 2372, 5807, 1, 2),
     (43, 2735, 5407, 1, 2), (48, 3037, 5135, 1, 2), (52, 3278, 4905, 1, 2),
     (55, 3461, 4719, 1, 2), (58, 3640, 4546, 1, 1), (61, 3823, 4366, 1, 1),
     (64, 4003, 4184, 1, 1)] (by decide)

private lemma thomason_six : IsBipartiteRamsey 321 6 :=
  isBipartiteRamsey_of_cert (n := 6) (k := 160) (by norm_num) (by norm_num)
    [(37, 6133, 45047, 1, 2), (65, 10440, 40713, 1, 2), (86, 13677, 37447, 1, 2),
     (102, 16142, 34950, 1, 2), (115, 18146, 33019, 1, 2), (125, 19687, 31429, 1, 2),
     (133, 20920, 30192, 1, 2), (140, 22000, 29194, 1, 2), (146, 22924, 28167, 1, 1),
     (152, 23848, 27241, 1, 1), (158, 24773, 26315, 1, 1), (160, 25082, 25390, 1, 1)] (by decide)

private lemma thomason_seven : IsBipartiteRamsey 769 7 :=
  isBipartiteRamsey_of_cert (n := 7) (k := 384) (by norm_num) (by norm_num)
    [(79, 30765, 264089, 1, 2), (141, 53944, 240956, 1, 2), (189, 71898, 222722, 1, 2),
     (228, 86488, 208400, 1, 2), (259, 98086, 196619, 1, 2), (284, 107440, 187154, 1, 2),
     (305, 115296, 179452, 1, 2), (322, 121654, 172930, 1, 2), (337, 127266, 167616, 1, 2),
     (350, 132132, 162433, 1, 1), (363, 136993, 157571, 1, 1), (376, 141857, 152707, 1, 1),
     (384, 144849, 147842, 1, 1)] (by decide)

private lemma four_mul_pred_add_le_two_pow {n : ℕ} (hn : 8 ≤ n) :
    4 * n * (n - 1) + n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have : m - 1 + 1 = m := by omega
    rw [Nat.add_sub_cancel]; nlinarith

private lemma eVal_real_kst_bound {N M n : ℕ} (hn : 2 ≤ n) (hM : 0 < M) (hNM : N - 1 = M)
    (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hfree : ∀ (A B : Finset (Fin N)), A.card = n → B.card = n → ∃ a ∈ A, ∃ b ∈ B, ¬ R a b)
    (x : Fin N) {c : ℝ} (hc : 0 ≤ c) (hcn : ((n : ℝ) - 2) ≤ (M : ℝ) * c ^ n) :
    (eVal R x : ℝ) ≤ c * (M : ℝ) * (rowDeg R x : ℝ) + ((n : ℝ) - 1) * (M : ℝ) := by
  set e : ℕ := eVal R x; set u : ℕ := rowDeg R x
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hsmall : e ≤ (n - 1) * M
  · have hcast : (e : ℝ) ≤ (((n - 1) * M : ℕ) : ℝ) := by exact_mod_cast hsmall
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    have : 0 ≤ c * (M : ℝ) * (u : ℝ) := by positivity
    linarith
  · set q := e / M; set r := e % M
    have hr_lt : r < M := Nat.mod_lt e hM
    have hdiv : M * q + r = e := Nat.div_add_mod e M
    have hq_ge : n - 1 ≤ q := by nlinarith
    set a : ℕ := q - (n - 1)
    have hpow_le_df : ∀ d : ℕ, (d - (n - 1)) ^ n ≤ d.descFactorial n := fun d ↦ by
      rw [Nat.descFactorial_eq_prod_range]
      calc (d - (n - 1)) ^ n = ∏ _i ∈ Finset.range n, (d - (n - 1)) := by simp
        _ ≤ ∏ i ∈ Finset.range n, (d - i) := Finset.prod_le_prod fun i hi ↦ by
          have := Finset.mem_range.mp hi; omega
    have hnat : r * (a + 1) ^ n + (M - r) * a ^ n ≤ (n - 2) * u ^ n :=
      ((Nat.add_le_add
        (Nat.mul_le_mul_left r (by
          simpa only [show q + 1 - (n - 1) = a + 1 by omega] using hpow_le_df (q + 1)))
        (Nat.mul_le_mul_left (M - r) (hpow_le_df q))).trans
        (starMinDesc_le_of_le_eVal (by omega) hM hNM R hfree x le_rfl)).trans
        (Nat.mul_le_mul_left (n - 2) (Nat.descFactorial_le_pow u n))
    set X : ℝ := ((e : ℝ) - ((n : ℝ) - 1) * (M : ℝ)) / (M : ℝ)
    have hconv := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.mpr (Nat.cast_nonneg a))
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1))
      (by positivity : (0 : ℝ) ≤ ((M - r : ℕ) : ℝ) / (M : ℝ))
      (by positivity : (0 : ℝ) ≤ (r : ℝ) / (M : ℝ))
      (by rw [Nat.cast_sub hr_lt.le]; field_simp; ring)
    simp only [smul_eq_mul] at hconv
    rw [show ((M - r : ℕ) : ℝ) / (M : ℝ) * (a : ℝ) + (r : ℝ) / (M : ℝ) * ((a : ℝ) + 1) = X by
      have he_r : (e : ℝ) = (M : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
      have ha_r : (a : ℝ) = (q : ℝ) - ((n : ℝ) - 1) := by
        rw [Nat.cast_sub hq_ge, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [Nat.cast_sub hr_lt.le]; dsimp [X]; rw [he_r, ha_r]; field_simp; ring] at hconv
    have hMXn : (M : ℝ) * X ^ n ≤ ((n : ℝ) - 2) * (u : ℝ) ^ n := by
      have h1 := mul_le_mul_of_nonneg_left hconv hM_pos.le
      have h2 : (M : ℝ) * (((M - r : ℕ) : ℝ) / (M : ℝ) * (a : ℝ) ^ n +
          (r : ℝ) / (M : ℝ) * ((a : ℝ) + 1) ^ n) =
          ((r * (a + 1) ^ n + (M - r) * a ^ n : ℕ) : ℝ) := by push_cast; field_simp; ring
      have h3 : ((r * (a + 1) ^ n + (M - r) * a ^ n : ℕ) : ℝ) ≤ (((n - 2) * u ^ n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_ofNat] at h3; linarith
    have hX_le := le_of_pow_le_pow_left₀ (by omega) (by positivity) (le_of_mul_le_mul_left
      (calc (M : ℝ) * X ^ n ≤ ((n : ℝ) - 2) * (u : ℝ) ^ n := hMXn
        _ ≤ ((M : ℝ) * c ^ n) * (u : ℝ) ^ n := by gcongr
        _ = (M : ℝ) * (c * (u : ℝ)) ^ n := by ring) hM_pos)
    have hMX : (M : ℝ) * X = (e : ℝ) - ((n : ℝ) - 1) * (M : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
    have := mul_le_mul_of_nonneg_left hX_le hM_pos.le; linarith

private lemma thomason_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    IsBipartiteRamsey (2 ^ n * (n - 1) + 1) n := by
  classical
  let k : ℕ := 2 ^ (n - 1) * (n - 1)
  have hM_eq : 2 ^ n * (n - 1) = 2 * k := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    dsimp [k]; rw [this]; ring
  rw [hM_eq, isBipartiteRamsey_iff_forall_rel]
  intro R; by_contra hno; push Not at hno
  have hM_pos : 0 < 2 * k := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; have : 1 ≤ n - 1 := by omega
    dsimp [k]; nlinarith
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinv_le : 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith) (by positivity)
  let c : ℝ := (1 / 2 : ℝ) * (1 - 1 / ((n : ℝ) * ((n : ℝ) - 1)))
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
  have hM_real : ((2 * k : ℕ) : ℝ) = (2 : ℝ) ^ n * ((n : ℝ) - 1) := by
    rw [← hM_eq]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; rfl
  have hcn : ((n : ℝ) - 2) ≤ ((2 * k : ℕ) : ℝ) * c ^ n := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / ((n : ℝ) * ((n : ℝ) - 1)))) n
    rw [show 1 + (n : ℝ) * -(1 / ((n : ℝ) * ((n : ℝ) - 1))) = ((n : ℝ) - 2) / ((n : ℝ) - 1) by
          field_simp; ring,
        show 1 + -(1 / ((n : ℝ) * ((n : ℝ) - 1))) = 1 - 1 / ((n : ℝ) * ((n : ℝ) - 1)) by ring]
      at hbern
    rw [show ((2 * k : ℕ) : ℝ) * c ^ n =
        ((n : ℝ) - 1) * (1 - 1 / ((n : ℝ) * ((n : ℝ) - 1))) ^ n by
      rw [hM_real]; dsimp [c]; rw [mul_pow, one_div_pow]; field_simp]
    simpa only [mul_div_cancel₀ _ hn1_pos.ne'] using mul_le_mul_of_nonneg_left hbern hn1_pos.le
  have hpow_real : 4 * (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have hcast : ((4 * n * (n - 1) + n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast four_mul_pred_add_le_two_pow hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast; exact hcast
  have hkey : c * ((2 * k + 1 : ℕ) : ℝ) + 2 * ((n : ℝ) - 1) < ((2 * k : ℕ) : ℝ) / 2 := by
    have hdiff : ((2 * k : ℕ) : ℝ) / 2 - (c * ((2 * k + 1 : ℕ) : ℝ) + 2 * ((n : ℝ) - 1)) =
        (((2 * k : ℕ) : ℝ) + 1 - ((n : ℝ) - 1) * (4 * (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ))) /
          (2 * (n : ℝ) * ((n : ℝ) - 1)) := by dsimp [c]; push_cast; field_simp; ring
    have hnum : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + 1 -
        ((n : ℝ) - 1) * (4 * (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ)) := by rw [hM_real]; nlinarith
    linarith [div_pos hnum (by positivity : (0 : ℝ) < 2 * (n : ℝ) * ((n : ℝ) - 1))]
  have hstrict_x : ∀ x : Fin (2 * k + 1),
      ((eVal R x + eVal (fun a b ↦ ¬ R a b) x : ℕ) : ℝ) < ((2 * k ^ 2 : ℕ) : ℝ) := fun x ↦ by
    have h1 := eVal_real_kst_bound (by omega) hM_pos (by omega) R
      (fun A B hA hB ↦ (hno A B hA hB).1) x hc_nonneg hcn
    have h2 := eVal_real_kst_bound (by omega) hM_pos (by omega) (fun a b ↦ ¬ R a b)
      (fun A B hA hB ↦ by
        obtain ⟨a, ha, b, hb, hr⟩ := (hno A B hA hB).2; exact ⟨a, ha, b, hb, not_not.mpr hr⟩)
      x hc_nonneg hcn
    have hrow_add : (rowDeg R x : ℝ) + (rowDeg (fun a b ↦ ¬ R a b) x : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := rowDeg_le R x; rw [rowDeg_compl]; omega :
        rowDeg R x + rowDeg (fun a b ↦ ¬ R a b) x = 2 * k + 1)
    have hcomb : c * ((2 * k : ℕ) : ℝ) * (rowDeg R x : ℝ) +
        c * ((2 * k : ℕ) : ℝ) * (rowDeg (fun a b ↦ ¬ R a b) x : ℝ) =
        c * ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by rw [← mul_add, hrow_add]
    have hmul := mul_lt_mul_of_pos_right hkey (Nat.cast_pos.mpr hM_pos)
    rw [Nat.cast_add, show ((2 * k ^ 2 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) ^ 2 / 2 by push_cast; ring]
    nlinarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (2 * k + 1))))
    Finset.univ_nonempty fun x _ ↦ hstrict_x x
  have hsum_ge_r : (((2 * k + 1) * (2 * k ^ 2) : ℕ) : ℝ) ≤
      ∑ x : Fin (2 * k + 1), ((eVal R x + eVal (fun a b ↦ ¬ R a b) x : ℕ) : ℝ) := by
    exact_mod_cast sum_eVal_add_ge R
  have hrhs : ∑ _x : Fin (2 * k + 1), ((2 * k ^ 2 : ℕ) : ℝ) =
      (((2 * k + 1) * (2 * k ^ 2) : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Thomason's Theorem (1982)**: for every integer `n ≥ 1`, every bipartite graph
`G ≤ completeBipartiteGraph (Fin (2 ^ n * (n - 1) + 1)) (Fin (2 ^ n * (n - 1) + 1))` contains an
`n × n` complete or anti-complete bipartite subgraph between its two parts. -/
theorem isBipartiteRamsey_two_pow_mul_pred_add_one {n : ℕ} (hn : 1 ≤ n) :
    IsBipartiteRamsey (2 ^ n * (n - 1) + 1) n := by
  match n, hn with
  | 1, _ => exact (isBipartiteRamsey_one_iff 1).mpr le_rfl
  | 2, _ => exact thomason_two
  | 3, _ => exact thomason_three
  | 4, _ => exact thomason_four
  | 5, _ => exact thomason_five
  | 6, _ => exact thomason_six
  | 7, _ => exact thomason_seven
  | m + 8, _ => exact thomason_ge_eight (by omega)

/-- Finiteness of diagonal bipartite Ramsey numbers: every `n : ℕ` admits `N : ℕ` satisfying
`IsBipartiteRamsey N n`. -/
theorem exists_isBipartiteRamsey (n : ℕ) : ∃ N : ℕ, IsBipartiteRamsey N n := by
  cases n with
  | zero => exact ⟨0, isBipartiteRamsey_zero 0⟩
  | succ k => exact ⟨_, isBipartiteRamsey_two_pow_mul_pred_add_one (Nat.succ_pos k)⟩

end ThomasonProof

/-! ### 4. Bipartite Ramsey Number API, Thomason's Bound, and Exact Small Values -/

section BipartiteRamseyNumber

/-- Attainment of `PaperLib.SimpleGraph.bipartiteRamsey`:
`IsBipartiteRamsey (bipartiteRamsey n) n`. -/
theorem isBipartiteRamsey_bipartiteRamsey (n : ℕ) : IsBipartiteRamsey (bipartiteRamsey n) n :=
  Nat.sInf_mem (show {N : ℕ | IsBipartiteRamsey N n}.Nonempty from exists_isBipartiteRamsey n)

/-- Threshold characterization: `bipartiteRamsey n ≤ N ↔ IsBipartiteRamsey N n`. -/
@[simp, grind =]
theorem bipartiteRamsey_le_iff {n N : ℕ} : bipartiteRamsey n ≤ N ↔ IsBipartiteRamsey N n :=
  ⟨fun h ↦ (isBipartiteRamsey_bipartiteRamsey n).mono_left h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization: `N < bipartiteRamsey n ↔ ¬ IsBipartiteRamsey N n`. -/
theorem lt_bipartiteRamsey_iff {n N : ℕ} : N < bipartiteRamsey n ↔ ¬ IsBipartiteRamsey N n := by
  rw [← not_le, bipartiteRamsey_le_iff]

/-- Non-strict lower-bound characterization:
`N ≤ bipartiteRamsey n ↔ ∀ M < N, ¬ IsBipartiteRamsey M n`. -/
theorem le_bipartiteRamsey_iff {N n : ℕ} :
    N ≤ bipartiteRamsey n ↔ ∀ M < N, ¬ IsBipartiteRamsey M n :=
  ⟨fun h _ hM ↦ lt_bipartiteRamsey_iff.mp (lt_of_lt_of_le hM h), fun h ↦ by
    by_contra hlt
    exact h (bipartiteRamsey n) (Nat.lt_of_not_ge hlt) (isBipartiteRamsey_bipartiteRamsey n)⟩

/-- Monotonicity of `PaperLib.SimpleGraph.bipartiteRamsey`. -/
theorem bipartiteRamsey_mono : Monotone bipartiteRamsey := fun _ _ hmn ↦
  bipartiteRamsey_le_iff.mpr ((isBipartiteRamsey_bipartiteRamsey _).anti_right hmn)

/-- Trivial lower bound `n ≤ bipartiteRamsey n`. -/
theorem self_le_bipartiteRamsey (n : ℕ) : n ≤ bipartiteRamsey n :=
  le_of_isBipartiteRamsey (isBipartiteRamsey_bipartiteRamsey n)

/-- **Thomason's Upper Bound (1982)**: `bipartiteRamsey n ≤ 2 ^ n * (n - 1) + 1` for all `1 ≤ n`. -/
theorem bipartiteRamsey_le {n : ℕ} (hn : 1 ≤ n) : bipartiteRamsey n ≤ 2 ^ n * (n - 1) + 1 :=
  bipartiteRamsey_le_iff.mpr (isBipartiteRamsey_two_pow_mul_pred_add_one hn)

/-- Finset relation form of Thomason's theorem: for any binary relation `R : α → β → Prop` on finite
sets `X : Finset α` and `Y : Finset β` with `|X|, |Y| ≥ 2 ^ n * (n - 1) + 1` (`1 ≤ n`), there exist
`n`-element subsets `A ⊆ X` and `B ⊆ Y` that are either complete or anti-complete for `R`. -/
theorem exists_complete_or_anticomplete_of_card_ge {α β : Type*} {n : ℕ} (hn : 1 ≤ n)
    (R : α → β → Prop) {X : Finset α} {Y : Finset β}
    (hX : 2 ^ n * (n - 1) + 1 ≤ X.card) (hY : 2 ^ n * (n - 1) + 1 ≤ Y.card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, A.card = n ∧ B.card = n ∧
      ((∀ a ∈ A, ∀ b ∈ B, R a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ R a b)) :=
  (isBipartiteRamsey_two_pow_mul_pred_add_one hn).exists_complete_or_anticomplete R hX hY

/-- Exact boundary evaluation `bipartiteRamsey 0 = 0`. -/
@[simp]
theorem bipartiteRamsey_zero : bipartiteRamsey 0 = 0 :=
  Nat.eq_zero_of_le_zero (bipartiteRamsey_le_iff.mpr (isBipartiteRamsey_zero 0))

/-- Exact boundary evaluation `bipartiteRamsey 1 = 1`. -/
@[simp]
theorem bipartiteRamsey_one : bipartiteRamsey 1 = 1 :=
  le_antisymm (bipartiteRamsey_le_iff.mpr ((isBipartiteRamsey_one_iff 1).mpr le_rfl))
    (self_le_bipartiteRamsey 1)

/-- Negative witness `¬ IsBipartiteRamsey 4 2`, exhibited by the cyclic $8$-cycle relation
`(i.val + j.val) % 4 < 2` on `Fin 4 × Fin 4`. -/
theorem not_isBipartiteRamsey_four_two : ¬ IsBipartiteRamsey 4 2 := by
  rw [isBipartiteRamsey_iff_forall_rel]; push Not
  let R : Fin 4 → Fin 4 → Prop := fun i j ↦ (i.val + j.val) % 4 < 2
  refine ⟨R, fun A B hA hB ↦ ?_⟩
  obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp hA
  have hpos_bound : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
      #(Finset.univ.filter fun j : Fin 4 ↦ R i₁ j ∧ R i₂ j) ≤ 1 := by decide
  have hneg_bound : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
      #(Finset.univ.filter fun j : Fin 4 ↦ ¬ R i₁ j ∧ ¬ R i₂ j) ≤ 1 := by decide
  constructor
  · by_contra hpos; push Not at hpos
    have hsub : B ⊆ Finset.univ.filter fun j : Fin 4 ↦ R a₁ j ∧ R a₂ j := fun b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpos a₁ (by simp) b hb, hpos a₂ (by simp) b hb⟩
    have := (Finset.card_le_card hsub).trans (hpos_bound a₁ a₂ ha); omega
  · by_contra hneg; push Not at hneg
    have hsub : B ⊆ Finset.univ.filter fun j : Fin 4 ↦ ¬ R a₁ j ∧ ¬ R a₂ j := fun b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hneg a₁ (by simp) b hb, hneg a₂ (by simp) b hb⟩
    have := (Finset.card_le_card hsub).trans (hneg_bound a₁ a₂ ha); omega

/-- Exact small evaluation `bipartiteRamsey 2 = 5`, showing sharpness of Thomason's bound at
`n = 2`. -/
theorem bipartiteRamsey_two : bipartiteRamsey 2 = 5 :=
  le_antisymm (bipartiteRamsey_le (by norm_num))
    (by have := lt_bipartiteRamsey_iff.mpr not_isBipartiteRamsey_four_two; omega)

/-- Nontrivial positive and negative separation witness for
`PaperLib.SimpleGraph.IsBipartiteRamsey` at target size `2`:
`IsBipartiteRamsey 5 2 ∧ ¬ IsBipartiteRamsey 4 2`. -/
theorem isBipartiteRamsey_five_two_and_not_four_two :
    IsBipartiteRamsey 5 2 ∧ ¬ IsBipartiteRamsey 4 2 :=
  ⟨thomason_two, not_isBipartiteRamsey_four_two⟩

end BipartiteRamseyNumber

end PaperLib.SimpleGraph
