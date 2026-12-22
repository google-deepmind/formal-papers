module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PathNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred

/-!
# Induced Paths in Biclique-Subgraph-Free Simple Graphs

This module proves under standard Lean axioms the extremal graph theory theorem of Hunter,
Milojević, Sudakov, and Tomon establishing doubly-logarithmic induced path forcing in
$K_{r,r}$-subgraph-free finite simple graphs of large path number, derives its clean
fractional-power (`99 / 100`) corollary across all path thresholds `r ≤ n`, and proves the
Erdős–Szekeres binomial power bound, the Ramsey reduction from `(K_s, K_{t,t})`-induced-freeness to
$K_{s^t, s^t}$-subgraph freeness, and exact base-case and hypothesis-sharpness characterizations.

## Main declarations

* `Nat.choose_add_sub_two_le_pow`: Erdős–Szekeres binomial upper bound
  `(s + t - 2).choose (t - 1) ≤ s ^ t` for `1 ≤ s` and `1 ≤ t`.
* `SimpleGraph.completeBipartiteGraph_free_mono`: monotonicity of biclique-subgraph-freeness.
* `SimpleGraph.completeBipartiteGraph_free_of_isInducedSubgraphFree`: every `K_s`-free finite
  simple graph with no induced `K_{t,t}` is `K_{s^t, s^t}`-subgraph-free (`1 ≤ s`, `1 ≤ t`).
* `SimpleGraph.two_le_pathNumber_iff_nonempty_pathGraph_two_embedding`: a finite simple graph has
  path number at least `2` if and only if it admits an induced embedding of `pathGraph 2`.
* `SimpleGraph.pathNumber_le_one_of_completeBipartiteGraph_one_free`,
  `SimpleGraph.isInducedSubgraphFree_pathGraph_three_completeGraph`,
  `SimpleGraph.completeBipartiteGraph_free_bot_and_isInducedSubgraphFree_pathGraph_two`:
  `r = 1` base case and necessity of biclique-subgraph-freeness and large path number.
* `SimpleGraph.exists_inducedPath_of_completeBipartiteGraph_free`: theorem of Hunter, Milojević,
  Sudakov, and Tomon (2026) forcing an induced `pathGraph (m + 1)` with
  `m ≥ c * log_2(log_2 n) / (r * log_2(log_2(log_2 n)))` in `K_{r,r}`-subgraph-free graphs.
* `SimpleGraph.exists_inducedPath_rpow_of_completeBipartiteGraph_free`,
  `SimpleGraph.exists_inducedPath_rpow_of_cliqueFree_of_isInducedSubgraphFree`: uniform
  `(log_2(log_2 n)) ^ (99 / 100) / r` corollaries for all `2 ≤ r ≤ n`.

## References

* Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič, *Excluding paths and bicliques*,
  arXiv:2607.13995 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

private lemma choose_add_one_le_pow :
    ∀ a b : ℕ, (a + b + 1).choose (b + 1) ≤ (a + 1) ^ (b + 1)
  | 0, b => by simp
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
    have ih₁ := choose_add_one_le_pow (a + 1) b
    have ih₂ := choose_add_one_le_pow a (b + 1)
    have hpow : (a + 1) ^ (b + 1) ≤ (a + 2) ^ (b + 1) :=
      Nat.pow_le_pow_left (Nat.le_succ (a + 1)) (b + 1)
    have hstep : (a + 1 + (b + 1) + 1).choose (b + 2) =
        (a + 1 + b + 1).choose (b + 1) + (a + (b + 1) + 1).choose (b + 2) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.choose_succ_succ (a + b + 2) (b + 1)
    calc
      (a + 1 + (b + 1) + 1).choose (b + 2)
          = (a + 1 + b + 1).choose (b + 1) + (a + (b + 1) + 1).choose (b + 2) := hstep
      _ ≤ (a + 2) ^ (b + 1) + (a + 1) ^ (b + 2) := Nat.add_le_add ih₁ ih₂
      _ = (a + 2) ^ (b + 1) + (a + 1) ^ (b + 1) * (a + 1) := by rw [pow_succ (a + 1)]
      _ ≤ (a + 2) ^ (b + 1) + (a + 2) ^ (b + 1) * (a + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (a + 1) hpow) _
      _ = (a + 2) ^ (b + 2) := by rw [pow_succ (a + 2)]; ring
termination_by a b => a + b

private lemma choose_add_sub_two_le_choose_add_sub_one {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s + t - 2).choose (t - 1) ≤ (s + t - 1).choose t := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have heq : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have heq₂ : a + 1 + (b + 1) - 2 = a + b := by omega
  rw [heq, heq₂, show b + 1 - 1 = b from rfl, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private lemma choose_add_sub_one_le_pow {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s + t - 1).choose t ≤ s ^ t := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have heq : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [heq]
  exact choose_add_one_le_pow a b

/-- **Erdős–Szekeres binomial power bound**: for integers `1 ≤ s` and `1 ≤ t`, the central Ramsey
binomial coefficient satisfies `(s + t - 2).choose (t - 1) ≤ s ^ t`. -/
theorem choose_add_sub_two_le_pow {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s + t - 2).choose (t - 1) ≤ s ^ t :=
  (choose_add_sub_two_le_choose_add_sub_one hs ht).trans (choose_add_sub_one_le_pow hs ht)

end Nat

namespace SimpleGraph

section BinomialAndRamseyReduction

/-- Monotonicity of complete-bipartite subgraph-freeness in the part sizes: if `G` contains no
subgraph copy of `K_{r₁, u₁}` and `r₁ ≤ r₂`, `u₁ ≤ u₂`, then `G` contains no subgraph copy of
`K_{r₂, u₂}`. -/
theorem completeBipartiteGraph_free_mono {V : Type*} {G : SimpleGraph V} {r₁ r₂ u₁ u₂ : ℕ}
    (hr : r₁ ≤ r₂) (hu : u₁ ≤ u₂)
    (h : (completeBipartiteGraph (Fin r₁) (Fin u₁)).Free G) :
    (completeBipartiteGraph (Fin r₂) (Fin u₂)).Free G := by
  rintro ⟨f⟩
  apply h
  let emb : Fin r₁ ⊕ Fin u₁ ↪ Fin r₂ ⊕ Fin u₂ :=
    (Fin.castLEEmb hr).sumMap (Fin.castLEEmb hu)
  refine ⟨⟨⟨fun x ↦ f (emb x), ?_⟩, f.injective.comp emb.injective⟩⟩
  rintro (i | i) (j | j) hadj
  · simp at hadj
  · have hadj' : (completeBipartiteGraph (Fin r₂) (Fin u₂)).Adj
        (emb (Sum.inl i)) (emb (Sum.inr j)) := by simp [emb]
    exact f.toHom.map_adj hadj'
  · have hadj' : (completeBipartiteGraph (Fin r₂) (Fin u₂)).Adj
        (emb (Sum.inr i)) (emb (Sum.inl j)) := by simp [emb]
    exact f.toHom.map_adj hadj'
  · simp at hadj

private lemma exists_indep_embedding_of_cliqueFree {V : Type*} {G : SimpleGraph V} {s t N : ℕ}
    (hram : cliqueRamsey s t ≤ N) (hcl : G.CliqueFree s) (g : Fin N ↪ V) :
    ∃ I : Fin t ↪ Fin N, ∀ i j : Fin t, ¬ G.Adj (g (I i)) (g (I j)) := by
  classical
  let C : TopEdgeLabeling (Fin N) (Fin 2) :=
    EdgeLabeling.mk (fun x y _ ↦ if G.Adj (g x) (g y) then 0 else 1)
      (fun x y _ ↦ by simp [adj_comm])
  have hEdge := isEdgeRamsey₂_iff.mp (cliqueRamsey_le_iff.mp hram) C
  rcases hEdge with h₀ | h₁
  · obtain ⟨f₀⟩ := h₀
    exfalso
    have hcopy : Copy (completeGraph (Fin s)) G := by
      refine ⟨⟨fun i ↦ g (f₀ i), fun {i j} hij ↦ ?_⟩, g.injective.comp f₀.injective⟩
      have h0 : (C.labelGraph 0).Adj (f₀ i) (f₀ j) := f₀.toHom.map_adj hij
      rw [EdgeLabeling.labelGraph_adj] at h0
      obtain ⟨_, hget⟩ := h0
      change (if G.Adj (g (f₀ i)) (g (f₀ j)) then (0 : Fin 2) else 1) = 0 at hget
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hget
      exact one_ne_zero hget
    exact (cliqueFree_iff_isEmpty_copy_top_fin.mp hcl).false hcopy
  · obtain ⟨f₁⟩ := h₁
    refine ⟨⟨f₁, f₁.injective⟩, fun i j hij ↦ ?_⟩
    change G.Adj (g (f₁ i)) (g (f₁ j)) at hij
    have hne : i ≠ j := fun heq ↦ (G.ne_of_adj hij) (heq ▸ rfl)
    have h1 : (C.labelGraph 1).Adj (f₁ i) (f₁ j) := f₁.toHom.map_adj hne
    rw [EdgeLabeling.labelGraph_adj] at h1
    obtain ⟨_, hget⟩ := h1
    change (if G.Adj (g (f₁ i)) (g (f₁ j)) then (0 : Fin 2) else 1) = 1 at hget
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hij).elim] at hget
    exact zero_ne_one hget

/-- **Ramsey biclique-subgraph reduction**: if a finite simple graph `G` is `K_s`-free and
contains no induced copy of `K_{t,t}` (`1 ≤ s`, `1 ≤ t`), then `G` contains no (not necessarily
induced) subgraph copy of `K_{s^t, s^t}`. -/
theorem completeBipartiteGraph_free_of_isInducedSubgraphFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hcl : G.CliqueFree s)
    (hbi : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) :
    (completeBipartiteGraph (Fin (s ^ t)) (Fin (s ^ t))).Free G := by
  rintro ⟨f⟩
  have _ : Fintype V := Fintype.ofFinite V
  have hram : cliqueRamsey s t ≤ s ^ t := by
    refine (cliqueRamsey_le_choose hs ht).trans ?_
    rw [Nat.choose_symm_of_eq_add (by omega : s + t - 2 = (s - 1) + (t - 1))]
    exact Nat.choose_add_sub_two_le_pow hs ht
  let gL : Fin (s ^ t) ↪ V := ⟨fun x ↦ f (Sum.inl x), f.injective.comp Sum.inl_injective⟩
  let gR : Fin (s ^ t) ↪ V := ⟨fun y ↦ f (Sum.inr y), f.injective.comp Sum.inr_injective⟩
  obtain ⟨IL, hIL⟩ := exists_indep_embedding_of_cliqueFree hram hcl gL
  obtain ⟨IR, hIR⟩ := exists_indep_embedding_of_cliqueFree hram hcl gR
  let embSum : Fin t ⊕ Fin t ↪ V :=
    ⟨Sum.elim (fun i ↦ gL (IL i)) (fun j ↦ gR (IR j)), by
      rintro (i | i) (j | j) heq
      · exact congrArg Sum.inl (IL.injective (gL.injective heq))
      · exact (Sum.inl_ne_inr (f.injective heq)).elim
      · exact (Sum.inl_ne_inr (f.injective heq.symm)).elim
      · exact congrArg Sum.inr (IR.injective (gR.injective heq))⟩
  have hind : completeBipartiteGraph (Fin t) (Fin t) ↪g G :=
    { toEmbedding := embSum
      map_rel_iff' := by
        rintro (i | i) (j | j)
        · exact ⟨fun h ↦ (hIL i j h).elim, by simp⟩
        · have hadj : (completeBipartiteGraph (Fin (s ^ t)) (Fin (s ^ t))).Adj
              (Sum.inl (IL i)) (Sum.inr (IR j)) := by simp
          exact ⟨by simp, fun _ ↦ f.toHom.map_adj hadj⟩
        · have hadj : (completeBipartiteGraph (Fin (s ^ t)) (Fin (s ^ t))).Adj
              (Sum.inr (IR i)) (Sum.inl (IL j)) := by simp
          exact ⟨by simp, fun _ ↦ f.toHom.map_adj hadj⟩
        · exact ⟨fun h ↦ (hIR i j h).elim, by simp⟩ }
  exact ((isInducedSubgraphFree_iff _ _).mp hbi).false hind

end BinomialAndRamseyReduction

section BaseCasesAndSharpness

/-- A finite simple graph `G` has path number at least `2` if and only if `G` admits an induced
embedding of `pathGraph 2`. -/
theorem two_le_pathNumber_iff_nonempty_pathGraph_two_embedding {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    2 ≤ G.pathNumber ↔ Nonempty (pathGraph 2 ↪g G) := by
  refine ⟨fun hpath ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hne : G ≠ ⊥ := fun hbot ↦ by
      have hle := pathNumber_le_one_iff_eq_bot.mpr hbot
      omega
    have hex : ∃ u v : V, G.Adj u v := by
      by_contra! hno
      apply hne
      ext x y
      simp [hno x y]
    obtain ⟨u, v, huv⟩ := hex
    have hne_uv : u ≠ v := G.ne_of_adj huv
    let emb2 : Fin 2 ↪ V :=
      ⟨fun i ↦ if i = 0 then u else v, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hne_uv.symm]⟩
    refine ⟨{
      toEmbedding := emb2
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j
        · simp [emb2]
        · exact ⟨by simp [pathGraph_adj], fun _ ↦ huv⟩
        · exact ⟨by simp [pathGraph_adj], fun _ ↦ huv.symm⟩
        · simp [emb2] }⟩
  · simpa [pathNumber_pathGraph] using e.pathNumber_le

/-- Base case `r = 1`: every finite simple graph containing no subgraph copy of `K_{1,1}` is
edgeless and therefore has `G.pathNumber ≤ 1`. -/
theorem pathNumber_le_one_of_completeBipartiteGraph_one_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : (completeBipartiteGraph (Fin 1) (Fin 1)).Free G) :
    G.pathNumber ≤ 1 := by
  rw [pathNumber_le_one_iff_eq_bot]
  by_contra hne
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    apply hne
    ext x y
    simp [hno x y]
  obtain ⟨u, v, huv⟩ := hex
  have hne_uv : u ≠ v := G.ne_of_adj huv
  apply h
  refine ⟨⟨⟨Sum.elim (fun _ ↦ u) (fun _ ↦ v), ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) hadj
    · simp at hadj
    · exact huv
    · exact huv.symm
    · simp at hadj
  · rintro (i | i) (j | j) heq
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact (hne_uv heq).elim
    · exact (hne_uv heq.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim i j)

/-- Sharpness of biclique-subgraph-freeness: for every `n : ℕ`, the complete graph
`completeGraph (Fin n)` has path number `n` yet contains no induced `pathGraph 3`. -/
theorem isInducedSubgraphFree_pathGraph_three_completeGraph (n : ℕ) :
    (completeGraph (Fin n)).IsInducedSubgraphFree (pathGraph 3) ∧
      (completeGraph (Fin n)).pathNumber = n := by
  refine ⟨?_, ?_⟩
  · rw [isInducedSubgraphFree_iff, isEmpty_iff]
    intro e
    have h02_ne : e 0 ≠ e 2 := e.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    have hadj_top : (completeGraph (Fin n)).Adj (e 0) (e 2) := h02_ne
    have hadj_path : (pathGraph 3).Adj 0 2 := e.map_adj_iff.mp hadj_top
    simp [pathGraph_adj] at hadj_path
  · rw [completeGraph_eq_top, pathNumber_top, Nat.card_fin]

/-- Sharpness of the path-number hypothesis: for every `1 ≤ r` and vertex type `V`, the edgeless
graph `⊥ : SimpleGraph V` is `K_{r,r}`-subgraph-free yet contains no induced `pathGraph 2`. -/
theorem completeBipartiteGraph_free_bot_and_isInducedSubgraphFree_pathGraph_two {r : ℕ}
    (hr : 1 ≤ r) (V : Type*) :
    (completeBipartiteGraph (Fin r) (Fin r)).Free (⊥ : SimpleGraph V) ∧
      (⊥ : SimpleGraph V).IsInducedSubgraphFree (pathGraph 2) := by
  refine ⟨free_bot ?_, ?_⟩
  · intro hbot
    let i₀ : Fin r := ⟨0, hr⟩
    have hadj : (completeBipartiteGraph (Fin r) (Fin r)).Adj (Sum.inl i₀) (Sum.inr i₀) := by simp
    rw [hbot] at hadj
    exact hadj
  · rw [isInducedSubgraphFree_iff, isEmpty_iff]
    intro e
    have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
    exact e.toHom.map_adj hadj

end BaseCasesAndSharpness

section BicliqueInducedPathPillar

private def pathGraphCastLEEmbedding {a b : ℕ} (hab : a ≤ b) : pathGraph a ↪g pathGraph b where
  toEmbedding := Fin.castLEEmb hab
  map_rel_iff' := fun {_ _} ↦ by simp [pathGraph_adj]

private def mkPathGraphEmbedding {W : Type*} {H : SimpleGraph W} {L : ℕ}
    (u : Fin (L + 1) → W) (hinj : Function.Injective u)
    (hstep : ∀ i : Fin L, H.Adj (u i.castSucc) (u i.succ))
    (hnochord : ∀ {i j : Fin (L + 1)}, i.val + 1 < j.val → ¬ H.Adj (u i) (u j)) :
    pathGraph (L + 1) ↪g H where
  toEmbedding := ⟨u, hinj⟩
  map_rel_iff' := fun {i j} ↦ by
    simp only [Function.Embedding.coeFn_mk, pathGraph_adj]
    refine ⟨fun hadj ↦ ?_, fun hij ↦ ?_⟩
    · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact if h1 : i.val + 1 = j.val then .inl h1 else (hnochord (by omega) hadj).elim
      · exact (H.ne_of_adj hadj (congrArg u (Fin.ext heq))).elim
      · exact if h1 : j.val + 1 = i.val then .inr h1 else (hnochord (by omega) hadj.symm).elim
    · rcases hij with hij | hji
      · let idx : Fin L := ⟨i.val, by omega⟩
        have h := hstep idx
        rwa [show idx.castSucc = i from Fin.ext rfl,
          show idx.succ = j from Fin.ext (by dsimp [idx]; omega)] at h
      · let idx : Fin L := ⟨j.val, by omega⟩
        have h := (hstep idx).symm
        rwa [show idx.castSucc = j from Fin.ext rfl,
          show idx.succ = i from Fin.ext (by dsimp [idx]; omega)] at h

private lemma completeBipartiteGraph_free_of_copy {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {r : ℕ} (f : Copy H G)
    (hG : (completeBipartiteGraph (Fin r) (Fin r)).Free G) :
    (completeBipartiteGraph (Fin r) (Fin r)).Free H :=
  fun ⟨g⟩ ↦ hG ⟨⟨f.toHom.comp g.toHom, f.injective.comp g.injective⟩⟩

private def heavyOverlapFinset {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r B : ℕ) (v : W) : Finset W :=
  Finset.univ.filter fun u ↦
    4 * r * (H.neighborFinset v).card ≤ B * (H.neighborFinset v ∩ H.neighborFinset u).card

private lemma self_mem_heavyOverlapFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r B : ℕ} (hB : 4 * r ≤ B) (v : W) :
    v ∈ heavyOverlapFinset H r B v := by
  simp only [heavyOverlapFinset, Finset.mem_filter, Finset.mem_univ, Finset.inter_self, true_and]
  exact Nat.mul_le_mul_right _ hB

private lemma sum_card_inter_neighborFinset_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (U A : Finset W) :
    ∑ u ∈ U, (A ∩ H.neighborFinset u).card = ∑ w ∈ A, (U ∩ H.neighborFinset w).card := by
  have hL : ∀ u : W, (A ∩ H.neighborFinset u).card = ∑ w ∈ A, if H.Adj u w then 1 else 0 :=
    fun u ↦ by rw [← Finset.card_filter]; congr 1; ext w; simp [mem_neighborFinset]
  have hR : ∀ w : W, (U ∩ H.neighborFinset w).card = ∑ u ∈ U, if H.Adj w u then 1 else 0 :=
    fun w ↦ by rw [← Finset.card_filter]; congr 1; ext u; simp [mem_neighborFinset]
  simp_rw [hL, hR]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]

private lemma card_heavyOverlapFinset_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r B : ℕ} (hr : 2 ≤ r) (hB : 4 * r ≤ B)
    (hfree : (completeBipartiteGraph (Fin r) (Fin r)).Free H) (v : W)
    (hdeg : B ^ r ≤ (H.neighborFinset v).card) :
    (heavyOverlapFinset H r B v).card ≤ B := by
  by_contra! hgt
  have hv_mem := self_mem_heavyOverlapFinset H hB v
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_erase_of_mem hv_mem]; omega :
      B ≤ ((heavyOverlapFinset H r B v).erase v).card)
  have hvU : v ∉ U := fun hv ↦ (Finset.mem_erase.mp (hU_sub hv)).1 rfl
  let A : Finset W := H.neighborFinset v
  let a : ℕ := A.card
  have hU_heavy : ∀ u ∈ U, 4 * r * a ≤ B * (A ∩ H.neighborFinset u).card := fun u hu ↦
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hU_sub hu)).2).2
  have hB_pos : 0 < B := by omega
  let degU : W → ℕ := fun w ↦ (U ∩ H.neighborFinset w).card
  have hsum_deg : 4 * r * a ≤ ∑ w ∈ A, degU w := by
    have hmul : B * (4 * r * a) ≤ B * ∑ w ∈ A, degU w := calc
      B * (4 * r * a) = ∑ _u ∈ U, 4 * r * a := by simp [hU_card]
      _ ≤ ∑ u ∈ U, B * (A ∩ H.neighborFinset u).card := Finset.sum_le_sum hU_heavy
      _ = B * ∑ u ∈ U, (A ∩ H.neighborFinset u).card := (Finset.mul_sum U _ B).symm
      _ = B * ∑ w ∈ A, degU w := by dsimp [degU]; rw [sum_card_inter_neighborFinset_eq]
    exact Nat.le_of_mul_le_mul_left hmul hB_pos
  let A_high : Finset W := A.filter fun w ↦ 3 * r ≤ degU w
  let A_low : Finset W := A.filter fun w ↦ ¬ 3 * r ≤ degU w
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun w ↦ 3 * r ≤ degU w) degU
  have hlow : ∑ w ∈ A_low, degU w ≤ 3 * r * a := calc
    ∑ w ∈ A_low, degU w ≤ ∑ _w ∈ A_low, 3 * r :=
      Finset.sum_le_sum fun w hw ↦ by have := (Finset.mem_filter.mp hw).2; omega
    _ = A_low.card * (3 * r) := by simp
    _ ≤ a * (3 * r) := Nat.mul_le_mul_right _ (Finset.card_filter_le A _)
    _ = 3 * r * a := Nat.mul_comm _ _
  have h4ra : 4 * r * a = r * a + 3 * r * a := by ring
  have hhigh_sum : r * a ≤ ∑ w ∈ A_high, degU w := by
    change ∑ w ∈ A_high, degU w + ∑ w ∈ A_low, degU w = ∑ w ∈ A, degU w at hsplit; omega
  have hhigh_ub : ∑ w ∈ A_high, degU w ≤ B * A_high.card := calc
    ∑ w ∈ A_high, degU w ≤ ∑ _w ∈ A_high, B := Finset.sum_le_sum fun w _ ↦
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hU_card
    _ = B * A_high.card := by simp [Nat.mul_comm]
  have hA_high_card : r * B ^ (r - 1) ≤ A_high.card := by
    have hBr : B ^ r = B * B ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hmul : B * (r * B ^ (r - 1)) ≤ B * A_high.card := calc
      B * (r * B ^ (r - 1)) = r * B ^ r := by rw [hBr]; ring
      _ ≤ r * a := Nat.mul_le_mul_left r hdeg
      _ ≤ B * A_high.card := hhigh_sum.trans hhigh_ub
    exact Nat.le_of_mul_le_mul_left hmul hB_pos
  have hex_sub : ∀ w ∈ A_high, ∃ L ⊆ U ∩ H.neighborFinset w, L.card = r - 1 := fun w hw ↦ by
    have hge : 3 * r ≤ (U ∩ H.neighborFinset w).card := (Finset.mem_filter.mp hw).2
    exact Finset.exists_subset_card_eq (by omega)
  let pickL : W → Finset W := fun w ↦ if hw : w ∈ A_high then (hex_sub w hw).choose else ∅
  have hmaps : ∀ w ∈ A_high, pickL w ∈ U.powersetCard (r - 1) := fun w hw ↦ by
    simp only [pickL, hw, ↓reduceDIte]
    exact Finset.mem_powersetCard.mpr
      ⟨(hex_sub w hw).choose_spec.1.trans Finset.inter_subset_left, (hex_sub w hw).choose_spec.2⟩
  have hpigeon_lt : (U.powersetCard (r - 1)).card * (r - 1) < A_high.card := by
    have hpow_pos : 0 < B ^ (r - 1) := pow_pos hB_pos _
    have hchoose : (U.powersetCard (r - 1)).card ≤ B ^ (r - 1) := by
      rw [Finset.card_powersetCard, hU_card]; exact Nat.choose_le_pow B (r - 1)
    have hstep_mul : B ^ (r - 1) * (r - 1) + B ^ (r - 1) = r * B ^ (r - 1) := by
      cases r with | zero => omega | succ r' => simp [Nat.add_comm, Nat.mul_add, Nat.mul_comm]
    have h1 := Nat.mul_le_mul_right (r - 1) hchoose
    omega
  obtain ⟨L, hL_mem, hfiber⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpigeon_lt
  obtain ⟨R, hR_sub, hR_card⟩ :=
    Finset.exists_subset_card_eq (by omega : r ≤ (A_high.filter fun w ↦ pickL w = L).card)
  obtain ⟨hLU, hL_card⟩ := Finset.mem_powersetCard.mp hL_mem
  have hvL : v ∉ L := fun hv ↦ hvU (hLU hv)
  let left : Finset W := insert v L
  have hleft_card : left.card = Fintype.card (Fin r) := by
    rw [Finset.card_insert_of_notMem hvL, hL_card, Fintype.card_fin]; omega
  have hright_card : R.card = Fintype.card (Fin r) := by rw [hR_card, Fintype.card_fin]
  have hcomp : H.IsCompleteBetween (left : Set W) (R : Set W) := by
    intro x hx y hy
    obtain ⟨hyA_high, hpick⟩ := Finset.mem_filter.mp (hR_sub hy)
    have hv_adj_y : H.Adj v y := (mem_neighborFinset H v y).mp (Finset.mem_filter.mp hyA_high).1
    simp only [left, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hxL
    · exact hv_adj_y
    · simp only [pickL, hyA_high, ↓reduceDIte] at hpick
      have hx_inter := (hex_sub y hyA_high).choose_spec.1 (hpick ▸ hxL)
      exact ((mem_neighborFinset H y x).mp (Finset.mem_inter.mp hx_inter).2).symm
  exact hfree ⟨Copy.completeBipartiteGraph (α := Fin r) (β := Fin r) left R
    hleft_card hright_card hcomp⟩

private noncomputable def walkWeight {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : ∀ {t : ℕ}, (Fin (t + 1) → W) → ℝ
  | 0, u => (H.degree (u 0) : ℝ)
  | t + 1, u =>
    if H.Adj (u (Fin.castSucc (Fin.last t))) (u (Fin.last (t + 1))) then
      walkWeight H (Fin.init u) / (H.degree (u (Fin.castSucc (Fin.last t))) : ℝ)
    else 0

private lemma walkWeight_nonneg {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : ∀ {t : ℕ} (u : Fin (t + 1) → W), 0 ≤ walkWeight H u
  | 0, _ => Nat.cast_nonneg _
  | _ + 1, u => by
    dsimp [walkWeight]; split_ifs
    · exact div_nonneg (walkWeight_nonneg H (Fin.init u)) (Nat.cast_nonneg _)
    · exact le_rfl

private lemma walkWeight_snoc {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {t : ℕ} (p : Fin (t + 1) → W) (z : W) :
    walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) =
      if H.Adj (p (Fin.last t)) z then walkWeight H p / (H.degree (p (Fin.last t)) : ℝ) else 0 := by
  dsimp [walkWeight]; rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]

private lemma sum_fin_succ_pi {W : Type*} [Fintype W] {s : ℕ} (F : (Fin (s + 2) → W) → ℝ) :
    ∑ u : Fin (s + 2) → W, F u =
      ∑ p : Fin (s + 1) → W, ∑ z : W, F (Fin.snoc (α := fun _ ↦ W) p z) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (s + 2) ↦ W) _ F (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.snocEquiv_apply]

private lemma sum_walkWeight_snoc {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hdeg : ∀ w : W, 1 ≤ H.degree w) {t : ℕ} (p : Fin (t + 1) → W) :
    ∑ z : W, walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) = walkWeight H p := by
  simp_rw [walkWeight_snoc]; rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (H.Adj (p (Fin.last t)))).card = H.degree (p (Fin.last t)) := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext z; simp [mem_neighborFinset]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (H.degree (p (Fin.last t)) : ℝ) := by exact_mod_cast hdeg _
  exact mul_div_cancel₀ _ hpos.ne'

private lemma sum_walkWeight_eq {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hdeg : ∀ w : W, 1 ≤ H.degree w) :
    ∀ (t : ℕ), ∑ u : Fin (t + 1) → W, walkWeight H u = ∑ w : W, (H.degree w : ℝ)
  | 0 => Fintype.sum_bijective (fun u : Fin 1 → W ↦ u 0)
      ⟨fun u v h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h, fun w ↦ ⟨fun _ ↦ w, rfl⟩⟩ _ _
      fun _ ↦ rfl
  | s + 1 => by
    rw [sum_fin_succ_pi]; simp_rw [sum_walkWeight_snoc H hdeg]; exact sum_walkWeight_eq H hdeg s

private lemma walkWeight_eq_ite_prod {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    ∀ {t : ℕ} (u : Fin (t + 1) → W),
      walkWeight H u =
        if ∀ i : Fin t, H.Adj (u i.castSucc) (u i.succ) then
          (H.degree (u 0) : ℝ) * ∏ i : Fin t, ((H.degree (u i.castSucc) : ℝ))⁻¹
        else 0
  | 0, u => by simp [walkWeight]
  | t + 1, u => by
    dsimp [walkWeight]
    rw [walkWeight_eq_ite_prod H (Fin.init u), Fin.prod_univ_castSucc]
    have hiff := Fin.forall_fin_succ' (P := fun i : Fin (t + 1) ↦ H.Adj (u i.castSucc) (u i.succ))
    have hinit : (∀ i : Fin t, H.Adj ((Fin.init u) i.castSucc) ((Fin.init u) i.succ)) ↔
        ∀ i : Fin t, H.Adj (u i.castSucc.castSucc) (u i.castSucc.succ) := Iff.rfl
    have hlast : H.Adj (u (Fin.castSucc (Fin.last t))) (u (Fin.last (t + 1))) ↔
        H.Adj (u (Fin.last t).castSucc) (u (Fin.last t).succ) := Iff.rfl
    split_ifs with h1 h2 hall hall hall
    · have h0 : (Fin.init u) 0 = u 0 := rfl
      have hp : (∏ i : Fin t, ((H.degree ((Fin.init u) i.castSucc) : ℝ))⁻¹) =
          ∏ i : Fin t, ((H.degree (u i.castSucc.castSucc) : ℝ))⁻¹ := rfl
      rw [h0, hp, div_eq_mul_inv, mul_assoc]
    · exact (hall (hiff.mpr ⟨hinit.mp h2, hlast.mp h1⟩)).elim
    · exact (h2 (hinit.mpr (hiff.mp hall).1)).elim
    · exact zero_div _
    · exact (h1 (hlast.mpr (hiff.mp hall).2)).elim
    · rfl

private def revTuple {W : Type*} {t : ℕ} (u : Fin (t + 1) → W) : Fin (t + 1) → W := fun k ↦ u k.rev

private lemma walkWeight_revTuple {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hdeg : ∀ w : W, 1 ≤ H.degree w) {t : ℕ} (u : Fin (t + 1) → W) :
    walkWeight H (revTuple u) = walkWeight H u := by
  rcases t with _ | s
  · congr 1; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
  · rw [walkWeight_eq_ite_prod, walkWeight_eq_ite_prod]
    have hrev_cs : ∀ i : Fin (s + 1), (i.castSucc).rev = (i.rev).succ := fun i ↦ by
      ext; simp [Fin.rev]; omega
    have hrev_su : ∀ i : Fin (s + 1), (i.succ).rev = (i.rev).castSucc := fun i ↦ by
      ext; simp [Fin.rev]
    have hadj_iff : (∀ i : Fin (s + 1), H.Adj (revTuple u i.castSucc) (revTuple u i.succ)) ↔
        ∀ i : Fin (s + 1), H.Adj (u i.castSucc) (u i.succ) :=
      ⟨fun h i ↦ by
        have hi := h i.rev; dsimp [revTuple] at hi
        rw [hrev_cs, hrev_su, Fin.rev_rev] at hi; exact hi.symm,
       fun h i ↦ by dsimp [revTuple]; rw [hrev_cs, hrev_su]; exact (h i.rev).symm⟩
    split_ifs with hadjL hadj hadj
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0L : (H.degree (revTuple u 0) : ℝ) ≠ 0 := by have := hdeg (revTuple u 0); positivity
      have h0R : (H.degree (u 0) : ℝ) ≠ 0 := by have := hdeg (u 0); positivity
      have hcast0 : (0 : Fin (s + 1)).castSucc = (0 : Fin (s + 2)) := rfl
      rw [hcast0, ← mul_assoc, mul_inv_cancel₀ h0L, one_mul,
        ← mul_assoc, mul_inv_cancel₀ h0R, one_mul]
      refine Fintype.prod_bijective Fin.rev Fin.rev_bijective _ _ fun j ↦ ?_
      have heq_v : revTuple u j.succ.castSucc = u j.rev.succ.castSucc := by
        dsimp [revTuple]; congr 1; ext; simp [Fin.rev]; omega
      congr! 3
    · exact (hadj (hadj_iff.mp hadjL)).elim
    · exact (hadjL (hadj_iff.mpr hadj)).elim
    · rfl

private lemma snoc_of_val_lt {W : Type*} {s : ℕ} (p : Fin (s + 1) → W) (z : W)
    {k : Fin (s + 2)} (hk : k.val < s + 1) :
    Fin.snoc (α := fun _ ↦ W) p z k = p ⟨k.val, hk⟩ := by
  have heq : k = (⟨k.val, hk⟩ : Fin (s + 1)).castSucc := Fin.ext rfl
  conv_lhs => rw [heq]
  rw [Fin.snoc_castSucc]

private lemma sum_walkWeight_ternary_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ w : W, 1 ≤ H.degree w)
    {R : W → W → W → Prop} [∀ x y z, Decidable (R x y z)] {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ x y : W, ∀ [DecidableEq W],
      (((H.neighborFinset y).filter (R x y)).card : ℝ) ≤ α * (H.degree y : ℝ)) :
    ∀ {t : ℕ} (i j : Fin (t + 1)) (hij : i < j),
      (∑ u : Fin (t + 1) → W,
        if R (u i) (u ⟨j.val - 1, by omega⟩) (u j) then walkWeight H u else 0) ≤
        α * ∑ w : W, (H.degree w : ℝ)
  | 0, i, j, hij => by exfalso; omega
  | s + 1, i, j, hij => by
    classical
    rw [sum_fin_succ_pi]
    have hi_lt : i.val < s + 1 := by omega
    have hjprev_lt : j.val - 1 < s + 1 := by omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj_eq | hj_lt
    · have hj_last : j = Fin.last (s + 1) := Fin.ext hj_eq
      have hinner : ∀ p : Fin (s + 1) → W,
          (∑ z : W, if R (Fin.snoc (α := fun _ ↦ W) p z i)
              (Fin.snoc (α := fun _ ↦ W) p z ⟨j.val - 1, by omega⟩)
              (Fin.snoc (α := fun _ ↦ W) p z j)
            then walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) else 0) ≤
          α * walkWeight H p := by
        intro p
        have hprev_eq : (⟨j.val - 1, hjprev_lt⟩ : Fin (s + 1)) = Fin.last s := by
          ext; dsimp; omega
        have hlhs : (∑ z : W,
            if R (Fin.snoc (α := fun _ ↦ W) p z i)
                (Fin.snoc (α := fun _ ↦ W) p z ⟨j.val - 1, by omega⟩)
                (Fin.snoc (α := fun _ ↦ W) p z j)
              then walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) else 0) =
            ∑ z : W, if z ∈ (H.neighborFinset (p (Fin.last s))).filter
              (R (p ⟨i.val, hi_lt⟩) (p (Fin.last s)))
              then walkWeight H p / (H.degree (p (Fin.last s)) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [snoc_of_val_lt p z hi_lt, snoc_of_val_lt p z hjprev_lt, hprev_eq, hj_last,
            Fin.snoc_last, walkWeight_snoc]
          by_cases hadj : H.Adj (p (Fin.last s)) z <;>
            by_cases hr : R (p ⟨i.val, hi_lt⟩) (p (Fin.last s)) z <;>
            simp [hadj, hr, mem_neighborFinset]
        rw [hlhs, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        have hw_nn : 0 ≤ walkWeight H p := walkWeight_nonneg H p
        have hd_pos : (0 : ℝ) < (H.degree (p (Fin.last s)) : ℝ) := by exact_mod_cast hdeg _
        calc
          (((H.neighborFinset (p (Fin.last s))).filter
              (R (p ⟨i.val, hi_lt⟩) (p (Fin.last s)))).card : ℝ) *
              (walkWeight H p / (H.degree (p (Fin.last s)) : ℝ))
              ≤ (α * (H.degree (p (Fin.last s)) : ℝ)) *
                (walkWeight H p / (H.degree (p (Fin.last s)) : ℝ)) :=
            mul_le_mul_of_nonneg_right (hstep _ _) (div_nonneg hw_nn hd_pos.le)
          _ = α * walkWeight H p := by field_simp [hd_pos.ne']
      calc
        (∑ p : Fin (s + 1) → W, ∑ z : W,
            if R (Fin.snoc (α := fun _ ↦ W) p z i)
                (Fin.snoc (α := fun _ ↦ W) p z ⟨j.val - 1, by omega⟩)
                (Fin.snoc (α := fun _ ↦ W) p z j)
              then walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) else 0)
            ≤ ∑ p : Fin (s + 1) → W, α * walkWeight H p := Finset.sum_le_sum fun p _ ↦ hinner p
        _ = α * ∑ w : W, (H.degree w : ℝ) := by
          rw [← Finset.mul_sum, sum_walkWeight_eq H hdeg s]
    · let i' : Fin (s + 1) := ⟨i.val, hi_lt⟩
      let j' : Fin (s + 1) := ⟨j.val, hj_lt⟩
      have hij' : i' < j' := Fin.lt_def.mpr (Fin.lt_def.mp hij)
      have heq_sum : (∑ p : Fin (s + 1) → W, ∑ z : W,
          if R (Fin.snoc (α := fun _ ↦ W) p z i)
              (Fin.snoc (α := fun _ ↦ W) p z ⟨j.val - 1, by omega⟩)
              (Fin.snoc (α := fun _ ↦ W) p z j)
            then walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) else 0) =
          ∑ p : Fin (s + 1) → W,
            if R (p i') (p ⟨j'.val - 1, by omega⟩) (p j') then walkWeight H p else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hcongr : ∀ z : W,
            (if R (Fin.snoc (α := fun _ ↦ W) p z i)
                (Fin.snoc (α := fun _ ↦ W) p z ⟨j.val - 1, by omega⟩)
                (Fin.snoc (α := fun _ ↦ W) p z j)
              then walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) else 0) =
            if R (p i') (p ⟨j'.val - 1, by omega⟩) (p j')
              then walkWeight H (Fin.snoc (α := fun _ ↦ W) p z) else 0 := fun z ↦ by
          rw [snoc_of_val_lt p z hi_lt, snoc_of_val_lt p z hjprev_lt, snoc_of_val_lt p z hj_lt]
        simp_rw [hcongr]
        split_ifs
        · exact sum_walkWeight_snoc H hdeg p
        · simp
      rw [heq_sum]
      exact sum_walkWeight_ternary_le H hdeg hα hstep i' j' hij'

private lemma sum_ite_exists_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] [DecidablePred fun b ↦ ∃ a, P a b]
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ b : β, if ∃ a : α, P a b then w b else 0) ≤
      ∑ a : α, ∑ b : β, if P a b then w b else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hex : ∃ a : α, P a b
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨a₀, ha₀⟩
    have hle := Finset.single_le_sum (f := fun a : α ↦ if P a b then w b else 0)
      (fun a _ ↦ by split_ifs; exacts [hw b, le_rfl]) (Finset.mem_univ a₀)
    simpa [ha₀] using hle
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun a _ ↦ by split_ifs; exacts [hw b, le_rfl]

private lemma exists_pathGraph_embedding_of_minDegree_ge {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hfree : (completeBipartiteGraph (Fin r) (Fin r)).Free H)
    (hdeg : ∀ w : W, (8 * r * k ^ 2) ^ r ≤ H.degree w) :
    Nonempty (pathGraph k ↪g H) := by
  classical
  let B : ℕ := 8 * r * k ^ 2
  have hB_ge : 4 * r ≤ B := by
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    dsimp [B]; nlinarith
  have hB_pos : 0 < B := by omega
  have hdeg1 : ∀ w : W, 1 ≤ H.degree w := fun w ↦
    (one_le_pow₀ (by omega : 1 ≤ B)).trans (hdeg w)
  let t : ℕ := k - 1
  have htk : t + 1 = k := by omega
  let Z : ℝ := ∑ w : W, (H.degree w : ℝ)
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hZ_pos : 0 < Z := by
    have hw₀ : (0 : ℝ) < (H.degree w₀ : ℝ) := by exact_mod_cast hdeg1 w₀
    exact lt_of_lt_of_le hw₀ (Finset.single_le_sum (f := fun w : W ↦ (H.degree w : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ w₀))
  let P₁ : Fin (t + 1) × Fin (t + 1) → (Fin (t + 1) → W) → Prop :=
    fun p u ↦ p.1 < p.2 ∧ u p.1 ∈ heavyOverlapFinset H r B (u p.2)
  let P₂ : Fin (t + 1) × Fin (t + 1) → (Fin (t + 1) → W) → Prop :=
    fun p u ↦ ∃ _ : p.1.val + 1 < p.2.val,
      H.Adj (u p.1) (u p.2) ∧
        u p.1 ∉ heavyOverlapFinset H r B (u ⟨p.2.val - 1, by omega⟩)
  have hR₁_step : ∀ x y : W, ∀ [DecidableEq W],
      (((H.neighborFinset y).filter (fun z ↦ z ∈ heavyOverlapFinset H r B x)).card : ℝ) ≤
        (B : ℝ)⁻¹ * (H.degree y : ℝ) := by
    intro x y _
    have hcard_le : ((H.neighborFinset y).filter
        (fun z ↦ z ∈ heavyOverlapFinset H r B x)).card ≤ B :=
      (Finset.card_le_card fun z hz ↦ (Finset.mem_filter.mp hz).2).trans
        (card_heavyOverlapFinset_le H hr hB_ge hfree x
          (by rw [card_neighborFinset_eq_degree]; exact hdeg x))
    have hBr : B * B ≤ H.degree y :=
      (sq B).symm.trans_le ((Nat.pow_le_pow_right hB_pos hr).trans (hdeg y))
    have hB_r_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    rw [le_inv_mul_iff₀ hB_r_pos]
    calc
      (B : ℝ) * (((H.neighborFinset y).filter
          (fun z ↦ z ∈ heavyOverlapFinset H r B x)).card : ℝ)
          ≤ (B : ℝ) * (B : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) hB_r_pos.le
      _ ≤ (H.degree y : ℝ) := by exact_mod_cast hBr
  have hP₁_pair : ∀ p : Fin (t + 1) × Fin (t + 1),
      (∑ u : Fin (t + 1) → W, if P₁ p u then walkWeight H u else 0) ≤ (B : ℝ)⁻¹ * Z := by
    intro p
    by_cases hp : p.1 < p.2
    · have hrev_lt : p.2.rev < p.1.rev := by simp only [Fin.lt_def, Fin.rev] at hp ⊢; omega
      have hbij : (∑ u : Fin (t + 1) → W, if P₁ p u then walkWeight H u else 0) =
          ∑ v : Fin (t + 1) → W,
            if v p.1.rev ∈ heavyOverlapFinset H r B (v p.2.rev) then walkWeight H v else 0 :=
        Fintype.sum_bijective revTuple
          ⟨fun a b h ↦ funext fun i ↦ by simpa [revTuple] using congrFun h i.rev,
           fun u ↦ ⟨revTuple u, funext fun i ↦ by simp [revTuple]⟩⟩ _ _ fun v ↦ by
          dsimp [P₁, revTuple]; rw [walkWeight_revTuple H hdeg1 v]; simp [hp]
      rw [hbij]
      exact sum_walkWeight_ternary_le H hdeg1
        (R := fun x _ z ↦ z ∈ heavyOverlapFinset H r B x)
        (inv_nonneg.mpr (Nat.cast_nonneg B))
        (fun x y _ ↦ by convert hR₁_step x y) p.2.rev p.1.rev hrev_lt
    · rw [Finset.sum_eq_zero fun u _ ↦ by simp [P₁, hp]]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) hZ_pos.le
  have hR₂_step : ∀ x y : W, ∀ [DecidableEq W],
      (((H.neighborFinset y).filter
          (fun z ↦ H.Adj x z ∧ x ∉ heavyOverlapFinset H r B y)).card : ℝ) ≤
        ((4 * r : ℝ) / (B : ℝ)) * (H.degree y : ℝ) := by
    intro x y _
    have hB_r_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    by_cases hx : x ∈ heavyOverlapFinset H r B y
    · have hemp : (H.neighborFinset y).filter
          (fun z ↦ H.Adj x z ∧ x ∉ heavyOverlapFinset H r B y) = ∅ := by ext z; simp [hx]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · have hnot : ¬ 4 * r * (H.neighborFinset y).card ≤
          B * (H.neighborFinset y ∩ H.neighborFinset x).card := fun h ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      have hfeq : (H.neighborFinset y).filter
          (fun z ↦ H.Adj x z ∧ x ∉ heavyOverlapFinset H r B y) =
          H.neighborFinset y ∩ H.neighborFinset x := by ext z; simp [hx, mem_neighborFinset]
      rw [hfeq, div_mul_eq_mul_div, le_div_iff₀ hB_r_pos, ← card_neighborFinset_eq_degree,
        mul_comm _ (B : ℝ)]
      exact_mod_cast (by omega : B * (H.neighborFinset y ∩ H.neighborFinset x).card ≤
        4 * r * (H.neighborFinset y).card)
  have hP₂_pair : ∀ p : Fin (t + 1) × Fin (t + 1),
      (∑ u : Fin (t + 1) → W, if P₂ p u then walkWeight H u else 0) ≤
        ((4 * r : ℝ) / (B : ℝ)) * Z := by
    intro p
    by_cases hlt : p.1.val + 1 < p.2.val
    · have hp_lt : p.1 < p.2 := Fin.lt_def.mpr (by omega)
      have heq : (∑ u : Fin (t + 1) → W, if P₂ p u then walkWeight H u else 0) =
          ∑ u : Fin (t + 1) → W,
            if H.Adj (u p.1) (u p.2) ∧
                u p.1 ∉ heavyOverlapFinset H r B (u ⟨p.2.val - 1, by omega⟩)
              then walkWeight H u else 0 := Finset.sum_congr rfl fun u _ ↦ by simp [P₂, hlt]
      rw [heq]
      exact sum_walkWeight_ternary_le H hdeg1
        (R := fun x y z ↦ H.Adj x z ∧ x ∉ heavyOverlapFinset H r B y)
        (by positivity) (fun x y _ ↦ by convert hR₂_step x y) p.1 p.2 hp_lt
    · rw [Finset.sum_eq_zero fun u _ ↦ by simp [P₂, hlt]]; positivity
  let isBad : (Fin (t + 1) → W) → Prop := fun u ↦ (∃ p, P₁ p u) ∨ (∃ p, P₂ p u)
  have hcard_pairs : (Fintype.card (Fin (t + 1) × Fin (t + 1)) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, htk]; push_cast; ring
  have hbad_lt : (∑ u : Fin (t + 1) → W, if isBad u then walkWeight H u else 0) < Z := by
    have hle_or : (∑ u : Fin (t + 1) → W, if isBad u then walkWeight H u else 0) ≤
        (∑ u : Fin (t + 1) → W, if ∃ p, P₁ p u then walkWeight H u else 0) +
          (∑ u : Fin (t + 1) → W, if ∃ p, P₂ p u then walkWeight H u else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hw := walkWeight_nonneg H u
      dsimp [isBad]
      by_cases h1 : ∃ p, P₁ p u <;> by_cases h2 : ∃ p, P₂ p u
      · simp only [h1, h2, or_self, ↓reduceIte]; linarith
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hsum₁ : (∑ u : Fin (t + 1) → W, if ∃ p, P₁ p u then walkWeight H u else 0) ≤
        (k : ℝ) ^ 2 * ((B : ℝ)⁻¹ * Z) := by
      refine (sum_ite_exists_le P₁ _ (walkWeight_nonneg H)).trans ?_
      refine (Finset.sum_le_sum fun p _ ↦ hP₁_pair p).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_pairs]
    have hsum₂ : (∑ u : Fin (t + 1) → W, if ∃ p, P₂ p u then walkWeight H u else 0) ≤
        (k : ℝ) ^ 2 * (((4 * r : ℝ) / (B : ℝ)) * Z) := by
      refine (sum_ite_exists_le P₂ _ (walkWeight_nonneg H)).trans ?_
      refine (Finset.sum_le_sum fun p _ ↦ hP₂_pair p).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_pairs]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hB_eq : (B : ℝ) = 8 * (r : ℝ) * (k : ℝ) ^ 2 := by dsimp [B]; push_cast; ring
    have hterm₁ : (k : ℝ) ^ 2 * ((B : ℝ)⁻¹ * Z) ≤ (1 / 16 : ℝ) * Z := by
      rw [hB_eq]
      have h1 : (k : ℝ) ^ 2 * ((8 * (r : ℝ) * (k : ℝ) ^ 2)⁻¹ * Z) = Z / (8 * (r : ℝ)) := by
        field_simp [hr_pos.ne', hk_pos.ne']
      rw [h1, div_le_iff₀ (by positivity)]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hterm₂ : (k : ℝ) ^ 2 * (((4 * r : ℝ) / (B : ℝ)) * Z) = (1 / 2 : ℝ) * Z := by
      rw [hB_eq]; field_simp [hr_pos.ne', hk_pos.ne']; ring
    linarith
  have hex_good : ∃ u : Fin (t + 1) → W, ¬ isBad u ∧ 0 < walkWeight H u := by
    by_contra! hall
    have hsum_eq : Z = ∑ u : Fin (t + 1) → W, if isBad u then walkWeight H u else 0 := by
      dsimp [Z]; rw [← sum_walkWeight_eq H hdeg1 t]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hb : isBad u
      · simp [hb]
      · simp only [hb, ↓reduceIte]; exact le_antisymm (hall u hb) (walkWeight_nonneg H u)
    linarith
  obtain ⟨u, hgood, hpos_w⟩ := hex_good
  simp only [isBad, not_or, not_exists] at hgood
  obtain ⟨hno₁, hno₂⟩ := hgood
  have hwalk : ∀ i : Fin t, H.Adj (u i.castSucc) (u i.succ) := by
    by_contra hnot; rw [walkWeight_eq_ite_prod] at hpos_w
    simp [hnot] at hpos_w
  have hinj : Function.Injective u := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hno₁ (i, j) ⟨hlt, hij ▸ self_mem_heavyOverlapFinset H hB_ge (u j)⟩).elim
    · exact heq
    · exact (hno₁ (j, i) ⟨hgt, hij.symm ▸ self_mem_heavyOverlapFinset H hB_ge (u i)⟩).elim
  have hno_chord : ∀ {i j : Fin (t + 1)}, i.val + 1 < j.val → ¬ H.Adj (u i) (u j) :=
    fun {i j} hlt hadj ↦ hno₂ (i, j) ⟨hlt, hadj, fun hmem ↦
      hno₁ (i, ⟨j.val - 1, by omega⟩) ⟨Fin.lt_def.mpr (by dsimp; omega), hmem⟩⟩
  exact ⟨htk ▸ mkPathGraphEmbedding u hinj hwalk hno_chord⟩

private def dagLayer {m : ℕ} (hm : 1 ≤ m) (A : Fin m → Fin m → Prop) [DecidableRel A] :
    ℕ → Finset (Fin m)
  | 0 => {⟨0, hm⟩}
  | k + 1 => (dagLayer hm A k).biUnion fun x ↦ Finset.univ.filter (A x)

private lemma mem_dagLayer_succ {m : ℕ} {hm : 1 ≤ m} {A : Fin m → Fin m → Prop}
    [DecidableRel A] {k : ℕ} {y : Fin m} :
    y ∈ dagLayer hm A (k + 1) ↔ ∃ x ∈ dagLayer hm A k, A x y := by simp [dagLayer]

private lemma card_dagLayer_le_pow {m Δ : ℕ} (hm : 1 ≤ m) {A : Fin m → Fin m → Prop}
    [DecidableRel A] (hdeg : ∀ x : Fin m, (Finset.univ.filter (A x)).card ≤ Δ) :
    ∀ k : ℕ, (dagLayer hm A k).card ≤ Δ ^ k
  | 0 => by simp [dagLayer]
  | k + 1 => calc
    (dagLayer hm A (k + 1)).card
        ≤ ∑ x ∈ dagLayer hm A k, (Finset.univ.filter (A x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ dagLayer hm A k, Δ := Finset.sum_le_sum fun x _ ↦ hdeg x
    _ ≤ Δ ^ k * Δ := by simp [Nat.mul_le_mul_right Δ (card_dagLayer_le_pow hm hdeg k)]
    _ = Δ ^ (k + 1) := (pow_succ Δ k).symm

private lemma sum_pow_lt_pow_succ {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∀ L : ℕ, (∑ k ∈ Finset.range (L + 1), Δ ^ k) < Δ ^ (L + 1)
  | 0 => by simp; omega
  | L + 1 => by
    calc
      ∑ k ∈ Finset.range (L + 2), Δ ^ k
          = (∑ k ∈ Finset.range (L + 1), Δ ^ k) + Δ ^ (L + 1) := Finset.sum_range_succ _ (L + 1)
      _ < Δ ^ (L + 1) + Δ ^ (L + 1) := Nat.add_lt_add_right (sum_pow_lt_pow_succ hΔ L) _
      _ = 2 * Δ ^ (L + 1) := (two_mul _).symm
      _ ≤ Δ * Δ ^ (L + 1) := Nat.mul_le_mul_right _ hΔ
      _ = Δ ^ (L + 2) := (pow_succ' Δ (L + 1)).symm

private lemma mem_dagLayer_self {m : ℕ} (hm : 1 ≤ m) {A : Fin m → Fin m → Prop}
    [DecidableRel A] (hham : ∀ (i : ℕ) (hi : i + 1 < m), A ⟨i, by omega⟩ ⟨i + 1, hi⟩) :
    ∀ (r : ℕ) (hr : r < m), (⟨r, hr⟩ : Fin m) ∈ dagLayer hm A r
  | 0, _ => by simp [dagLayer]
  | r + 1, hr =>
    mem_dagLayer_succ.mpr ⟨⟨r, by omega⟩, mem_dagLayer_self hm hham r (by omega), hham r hr⟩

private noncomputable def dagPath {m : ℕ} {hm : 1 ≤ m} {A : Fin m → Fin m → Prop}
    [DecidableRel A] : ∀ {k : ℕ} {y : Fin m}, y ∈ dagLayer hm A k → Fin (k + 1) → Fin m
  | 0, _, _ => fun _ ↦ ⟨0, hm⟩
  | _ + 1, y, hy =>
    Fin.snoc (α := fun _ ↦ Fin m) (dagPath (mem_dagLayer_succ.mp hy).choose_spec.1) y

private lemma dagPath_zero_last_and_step {m : ℕ} {hm : 1 ≤ m} {A : Fin m → Fin m → Prop}
    [DecidableRel A] :
    ∀ {k : ℕ} {y : Fin m} (hy : y ∈ dagLayer hm A k),
      dagPath hy 0 = ⟨0, hm⟩ ∧ dagPath hy (Fin.last k) = y ∧
        ∀ i : Fin k, A (dagPath hy i.castSucc) (dagPath hy i.succ)
  | 0, y, hy => ⟨rfl, (Finset.mem_singleton.mp hy).symm, fun i ↦ Fin.elim0 i⟩
  | k + 1, y, hy => by
    let hex := mem_dagLayer_succ.mp hy
    obtain ⟨h0, hlast, hstep⟩ := dagPath_zero_last_and_step hex.choose_spec.1
    refine ⟨?_, Fin.snoc_last (α := fun _ : Fin (k + 2) ↦ Fin m) y _, ?_⟩
    · change Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin m) (dagPath hex.choose_spec.1) y
        (0 : Fin (k + 1)).castSucc = (⟨0, hm⟩ : Fin m)
      rw [Fin.snoc_castSucc, h0]
    · rw [Fin.forall_fin_succ']
      refine ⟨fun i ↦ ?_, ?_⟩
      · change A (Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin m) (dagPath hex.choose_spec.1) y
            i.castSucc.castSucc)
          (Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin m) (dagPath hex.choose_spec.1) y
            i.succ.castSucc)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hstep i
      · change A (Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin m) (dagPath hex.choose_spec.1) y
            (Fin.last k).castSucc)
          (Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin m) (dagPath hex.choose_spec.1) y
            (Fin.last (k + 1)))
        rw [Fin.snoc_castSucc, Fin.snoc_last, hlast]; exact hex.choose_spec.2

private lemma walk_mem_dagLayer_add {m L : ℕ} {hm : 1 ≤ m} {A : Fin m → Fin m → Prop}
    [DecidableRel A] {f : Fin (L + 1) → Fin m}
    (hstep : ∀ i : Fin L, A (f i.castSucc) (f i.succ)) :
    ∀ {b d t : ℕ} (hbd : b + d ≤ L),
      f ⟨b, by omega⟩ ∈ dagLayer hm A t → f ⟨b + d, by omega⟩ ∈ dagLayer hm A (t + d)
  | b, 0, t, _, hb => by simpa
  | b, d + 1, t, hbd, hb => by
    have ih := walk_mem_dagLayer_add hstep (b := b) (d := d) (t := t) (by omega) hb
    let idx : Fin L := ⟨b + d, by omega⟩
    have hcs : idx.castSucc = ⟨b + d, by omega⟩ := Fin.ext rfl
    have hsu : idx.succ = ⟨b + (d + 1), by omega⟩ := Fin.ext (by dsimp [idx]; omega)
    have hadj := hstep idx
    rw [hcs, hsu] at hadj
    exact mem_dagLayer_succ.mpr ⟨f ⟨b + d, by omega⟩, ih, hadj⟩

private lemma strictMono_of_lt_succ {L m : ℕ} {f : Fin (L + 1) → Fin m}
    (h : ∀ a : Fin L, f a.castSucc < f a.succ) : StrictMono f := by
  have haux : ∀ (d a : ℕ) (had : a + (d + 1) < L + 1),
      f ⟨a, by omega⟩ < f ⟨a + (d + 1), had⟩ := by
    intro d
    induction d with
    | zero =>
      intro a had
      let idx : Fin L := ⟨a, by omega⟩
      have h1 := h idx
      rwa [show idx.castSucc = ⟨a, by omega⟩ from Fin.ext rfl,
        show idx.succ = ⟨a + 1, had⟩ from Fin.ext rfl] at h1
    | succ d ih =>
      intro a had
      let idx : Fin L := ⟨a + d + 1, by omega⟩
      have h1 := h idx
      rw [show idx.castSucc = ⟨a + (d + 1), by omega⟩ from Fin.ext (by dsimp [idx]; omega),
        show idx.succ = ⟨a + (d + 2), had⟩ from Fin.ext (by dsimp [idx]; omega)] at h1
      exact (ih a (by omega)).trans h1
  intro i j hij
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  have heq : j = ⟨i.val + ((j.val - i.val - 1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq]; exact haux (j.val - i.val - 1) i.val (by omega)

private lemma exists_induced_subseq_of_forward_dag {m Δ : ℕ} (hm : 1 ≤ m) (hΔ : 2 ≤ Δ)
    {A : Fin m → Fin m → Prop} [DecidableRel A]
    (hA_lt : ∀ i j : Fin m, A i j → i < j)
    (hA_ham : ∀ (i : ℕ) (hi : i + 1 < m), A ⟨i, by omega⟩ ⟨i + 1, hi⟩)
    (hA_deg : ∀ i : Fin m, (Finset.univ.filter (A i)).card ≤ Δ) :
    ∃ L : ℕ, m < Δ ^ (L + 1) ∧
      ∃ f : Fin (L + 1) → Fin m, StrictMono f ∧
        (∀ a : Fin L, A (f a.castSucc) (f a.succ)) ∧
        (∀ a b : Fin (L + 1), a.val + 1 < b.val → ¬ A (f a) (f b)) := by
  classical
  have hex_layer : ∀ y : Fin m, ∃ k : ℕ, y ∈ dagLayer hm A k :=
    fun y ↦ ⟨y.val, mem_dagLayer_self hm hA_ham y.val y.isLt⟩
  let minD : Fin m → ℕ := fun y ↦ Nat.find (hex_layer y)
  obtain ⟨yStar, _, hyStar⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ minD
  let L : ℕ := minD yStar
  have hle_L : ∀ y : Fin m, minD y ≤ L := fun y ↦ by
    change minD y ≤ minD yStar; rw [← hyStar]; exact Finset.le_sup (Finset.mem_univ y)
  have hm_lt : m < Δ ^ (L + 1) := by
    have hcov : (Finset.univ : Finset (Fin m)) ⊆
        (Finset.range (L + 1)).biUnion (dagLayer hm A) := fun y _ ↦
      Finset.mem_biUnion.mpr ⟨minD y, Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_L y)),
        Nat.find_spec (hex_layer y)⟩
    calc
      m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ ≤ ((Finset.range (L + 1)).biUnion (dagLayer hm A)).card := Finset.card_le_card hcov
      _ ≤ ∑ k ∈ Finset.range (L + 1), (dagLayer hm A k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (L + 1), Δ ^ k :=
        Finset.sum_le_sum fun k _ ↦ card_dagLayer_le_pow hm hA_deg k
      _ < Δ ^ (L + 1) := sum_pow_lt_pow_succ hΔ L
  have hy_mem : yStar ∈ dagLayer hm A L := Nat.find_spec (hex_layer yStar)
  let f : Fin (L + 1) → Fin m := dagPath hy_mem
  obtain ⟨hf0, hflast, hfstep⟩ := dagPath_zero_last_and_step hy_mem
  have hf_mono : StrictMono f := strictMono_of_lt_succ fun a ↦ hA_lt _ _ (hfstep a)
  have hf_no_chord : ∀ a b : Fin (L + 1), a.val + 1 < b.val → ¬ A (f a) (f b) := by
    intro a b hab hadj
    have hfa_mem : f a ∈ dagLayer hm A a.val := by
      simpa using walk_mem_dagLayer_add hfstep (b := 0) (d := a.val) (t := 0) (by omega)
        (by simpa [hf0, dagLayer] : f ⟨0, by omega⟩ ∈ dagLayer hm A 0)
    have hfb_mem : f b ∈ dagLayer hm A (a.val + 1) := mem_dagLayer_succ.mpr ⟨f a, hfa_mem, hadj⟩
    have hy_short : yStar ∈ dagLayer hm A ((a.val + 1) + (L - b.val)) := by
      have h := walk_mem_dagLayer_add hfstep (b := b.val) (d := L - b.val) (t := a.val + 1)
        (by omega) hfb_mem
      rwa [show (⟨b.val + (L - b.val), by omega⟩ : Fin (L + 1)) = Fin.last L from
        Fin.ext (by dsimp; omega), hflast] at h
    exact Nat.find_min (hex_layer yStar) (by omega : (a.val + 1) + (L - b.val) < L) hy_short
  exact ⟨L, hm_lt, f, hf_mono, hfstep, hf_no_chord⟩

private lemma exists_minDegree_subset_or_orientation {n : ℕ} (G₀ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] (d : ℕ) :
    ∀ S : Finset (Fin n),
      (∃ T ⊆ S, T.Nonempty ∧ ∀ x ∈ T, d + 1 ≤ (T ∩ G₀.neighborFinset x).card) ∨
      (∃ D : Fin n → Fin n → Prop,
        (∀ x ∈ S, ∀ y ∈ S, G₀.Adj x y → D x y ∨ D y x) ∧
        (∀ x ∈ S, ∀ (hdec : DecidablePred (D x)), (@Finset.filter _ (D x) hdec S).card ≤ d)) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact .inr ⟨fun _ _ ↦ False, by simp, by simp⟩
    · by_cases hall : ∀ x ∈ S, d + 1 ≤ (S ∩ G₀.neighborFinset x).card
      · exact .inl ⟨S, Finset.Subset.rfl, hSne, hall⟩
      · push Not at hall
        obtain ⟨v, hvS, hdeg_v⟩ := hall
        let S' : Finset (Fin n) := S.erase v
        rcases ih S' (Finset.erase_ssubset hvS) with ⟨T, hTS', hTne, hTdeg⟩ | ⟨D', hD'_or, hD'_deg⟩
        · exact .inl ⟨T, hTS'.trans (Finset.erase_subset v S), hTne, hTdeg⟩
        · let D : Fin n → Fin n → Prop := fun x y ↦
            (x = v ∧ y ∈ S' ∧ G₀.Adj v y) ∨ (x ∈ S' ∧ y ∈ S' ∧ D' x y)
          refine .inr ⟨D, fun x hx y hy hadj ↦ ?_, fun x hx hdec ↦ ?_⟩
          · by_cases hxv : x = v
            · subst hxv
              exact .inl (.inl ⟨rfl, Finset.mem_erase.mpr ⟨G₀.ne_of_adj hadj.symm, hy⟩, hadj⟩)
            · by_cases hyv : y = v
              · subst hyv; exact .inr (.inl ⟨rfl, Finset.mem_erase.mpr ⟨hxv, hx⟩, hadj.symm⟩)
              · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxv, hx⟩
                have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hyv, hy⟩
                exact (hD'_or x hxS' y hyS' hadj).elim
                  (fun hxy ↦ .inl (.inr ⟨hxS', hyS', hxy⟩))
                  (fun hyx ↦ .inr (.inr ⟨hyS', hxS', hyx⟩))
          · by_cases hxv : x = v
            · subst hxv
              have hsub : @Finset.filter _ (D x) hdec S ⊆ S ∩ G₀.neighborFinset x := fun y hy ↦ by
                obtain ⟨hyS, hDy⟩ := (@Finset.mem_filter _ (D x) hdec S y).mp hy
                rcases hDy with ⟨-, -, hadj⟩ | ⟨hxS', -, -⟩
                · exact Finset.mem_inter.mpr ⟨hyS, (mem_neighborFinset G₀ x y).mpr hadj⟩
                · exact ((Finset.mem_erase.mp hxS').1 rfl).elim
              exact (Finset.card_le_card hsub).trans (by omega)
            · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxv, hx⟩
              let hdec' : DecidablePred (D' x) := Classical.decPred (D' x)
              have hfeq : @Finset.filter _ (D x) hdec S = @Finset.filter _ (D' x) hdec' S' := by
                ext y
                simp only [@Finset.mem_filter _ (D x) hdec S, @Finset.mem_filter _ (D' x) hdec' S']
                refine ⟨fun ⟨_, hDy⟩ ↦ ?_, fun ⟨hyS', hD'y⟩ ↦
                  ⟨Finset.erase_subset v S hyS', .inr ⟨hxS', hyS', hD'y⟩⟩⟩
                rcases hDy with ⟨rfl, -, -⟩ | ⟨-, hyS', hD'y⟩
                · exact (hxv rfl).elim
                · exact ⟨hyS', hD'y⟩
              rw [hfeq]; exact hD'_deg x hxS' hdec'

private lemma exists_pathGraph_embedding_of_orientation {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G₀ : SimpleGraph (Fin n))
    (hham : ∀ (i : ℕ) (hi : i + 1 < n), G₀.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩)
    (D : Fin n → Fin n → Prop)
    (hD_or : ∀ x y : Fin n, G₀.Adj x y → D x y ∨ D y x)
    (hD_deg : ∀ x : Fin n, ∀ (hdec : DecidablePred (D x)),
      (@Finset.filter _ (D x) hdec Finset.univ).card ≤ d) :
    ∃ L₁ L₂ : ℕ, n < (d + 1) ^ (L₁ + 1) ∧ L₁ + 1 < (d + 1) ^ (L₂ + 1) ∧
      Nonempty (pathGraph (L₂ + 1) ↪g G₀) := by
  classical
  let A₁ : Fin n → Fin n → Prop := fun i j ↦ i < j ∧ G₀.Adj i j ∧ (i.val + 1 = j.val ∨ D i j)
  have hA₁_deg : ∀ i : Fin n, (Finset.univ.filter (A₁ i)).card ≤ d + 1 := fun i ↦ by
    by_cases hi1 : i.val + 1 < n
    · have hsub : Finset.univ.filter (A₁ i) ⊆
          insert (⟨i.val + 1, hi1⟩ : Fin n) (Finset.univ.filter (D i)) := fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2.2.2 with heq | hDij
        · exact Finset.mem_insert.mpr (.inl (Fin.ext heq.symm))
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hDij⟩))
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD_deg i _) 1))
    · have hsub : Finset.univ.filter (A₁ i) ⊆ Finset.univ.filter (D i) := fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2.2.2 with heq | hDij
        · exfalso; have := j.isLt; omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hDij⟩
      exact (Finset.card_le_card hsub).trans ((hD_deg i _).trans (Nat.le_succ d))
  obtain ⟨L₁, hL₁_lt, f₁, hf₁_mono, hf₁_step, hf₁_nochord⟩ :=
    exists_induced_subseq_of_forward_dag hn (by omega : 2 ≤ d + 1) (fun _ _ h ↦ h.1)
      (fun i hi ↦ ⟨Fin.lt_def.mpr (by dsimp; omega), hham i hi, .inl rfl⟩) hA₁_deg
  let m₁ : ℕ := L₁ + 1
  let g : Fin m₁ → Fin n := fun x ↦ f₁ x.rev
  have hg_inj : Function.Injective g := hf₁_mono.injective.comp Fin.rev_injective
  let A₂ : Fin m₁ → Fin m₁ → Prop := fun x y ↦ x < y ∧ G₀.Adj (g x) (g y)
  have hA₂_ham : ∀ (x : ℕ) (hx : x + 1 < m₁), A₂ ⟨x, by omega⟩ ⟨x + 1, hx⟩ := fun x hx ↦ by
    refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
    let a : Fin L₁ := ⟨L₁ - 1 - x, by omega⟩
    have ha_cs : a.castSucc = (⟨x + 1, hx⟩ : Fin m₁).rev := by ext; simp [a, m₁, Fin.rev]; omega
    have ha_su : a.succ = (⟨x, by omega⟩ : Fin m₁).rev := by ext; simp [a, m₁, Fin.rev]; omega
    have hadj := (hf₁_step a).2.1; rw [ha_cs, ha_su] at hadj; exact hadj.symm
  have hA₂_deg : ∀ x : Fin m₁, (Finset.univ.filter (A₂ x)).card ≤ d + 1 := fun x ↦ by
    have hchord_D : ∀ y : Fin m₁, x.val + 1 < y.val → G₀.Adj (g x) (g y) → D (g x) (g y) :=
      fun y hxy hadj ↦ by
        have hrev_lt : y.rev.val + 1 < x.rev.val := by simp only [Fin.rev, m₁]; omega
        have hnD : ¬ D (f₁ y.rev) (f₁ x.rev) := fun hDyx ↦
          hf₁_nochord y.rev x.rev hrev_lt
            ⟨hf₁_mono (Fin.lt_def.mpr (by omega)), hadj.symm, .inr hDyx⟩
        exact (hD_or (g x) (g y) hadj).resolve_right hnD
    let mappedD : Finset (Fin m₁) := Finset.univ.filter fun y ↦ D (g x) (g y)
    have hmapped_le : mappedD.card ≤ d := by
      rw [← Finset.card_image_of_injective mappedD hg_inj]
      have hsub : mappedD.image g ⊆ Finset.univ.filter (D (g x)) := fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      exact (Finset.card_le_card hsub).trans (hD_deg (g x) _)
    by_cases hx1 : x.val + 1 < m₁
    · have hsub : Finset.univ.filter (A₂ x) ⊆ insert (⟨x.val + 1, hx1⟩ : Fin m₁) mappedD :=
        fun y hy ↦ by
          obtain ⟨hxy, hadj⟩ := (Finset.mem_filter.mp hy).2
          have hxy_val := Fin.lt_def.mp hxy
          exact if heq : x.val + 1 = y.val then Finset.mem_insert.mpr (.inl (Fin.ext heq.symm))
            else Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, hchord_D y (by omega) hadj⟩))
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hmapped_le 1))
    · have hsub : Finset.univ.filter (A₂ x) ⊆ mappedD := fun y hy ↦ by
        exfalso; have := Fin.lt_def.mp (Finset.mem_filter.mp hy).2.1; have := y.isLt; omega
      exact (Finset.card_le_card hsub).trans (hmapped_le.trans (Nat.le_succ d))
  obtain ⟨L₂, hL₂_lt, f₂, hf₂_mono, hf₂_step, hf₂_nochord⟩ :=
    exists_induced_subseq_of_forward_dag (by omega : 1 ≤ m₁) (by omega : 2 ≤ d + 1)
      (fun _ _ h ↦ h.1) hA₂_ham hA₂_deg
  exact ⟨L₁, L₂, hL₁_lt, hL₂_lt, ⟨mkPathGraphEmbedding (g ∘ f₂) (hg_inj.comp hf₂_mono.injective)
    (fun idx ↦ (hf₂_step idx).2) (fun {p q} hpq hadj ↦
      hf₂_nochord p q hpq ⟨hf₂_mono (Fin.lt_def.mpr (by omega)), hadj⟩)⟩⟩

private lemma two_le_logb_two_logb_two_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hn_cast : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]; norm_num; exact hn
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; exact h4

private lemma lt_two_rpow_half_of_gt_128 {x : ℝ} (hx : 128 < x) : x < (2 : ℝ) ^ (x / 2) := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set u : ℝ := (x / 2) * Real.log 2
  have hu_gt : x / 4 < u := by dsimp [u]; nlinarith
  have hexp_half : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hexp_sq : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    have hmul : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (1 + u / 2)]
  rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * (x / 2) = u by dsimp [u]; ring]
  nlinarith

/-- **Hunter–Milojević–Sudakov–Tomon Theorem** (Zach Hunter, Aleksa Milojević, Benny Sudakov, and
István Tomon, "Long induced paths in $K_{s,s}$-free graphs", *Journal of Graph Theory* (2026),
DOI `10.1002/jgt.70040`): there exist an absolute constant `c > 0` and a threshold `n₀ ≥ 16` such
that for all `2 ≤ r`, `max r n₀ ≤ n`, and every finite `K_{r,r}`-subgraph-free simple graph `G`
with `n ≤ G.pathNumber`, `G` contains an induced `pathGraph (m + 1)` with
`c * log_2(log_2 n) / (r * log_2(log_2(log_2 n))) ≤ m`. -/
theorem exists_inducedPath_of_completeBipartiteGraph_free :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ ⦃r n : ℕ⦄, 2 ≤ r → max r n₀ ≤ n →
        ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
          (completeBipartiteGraph (Fin r) (Fin r)).Free G →
          n ≤ G.pathNumber →
          ∃ m : ℕ,
            c * Real.logb 2 (Real.logb 2 (n : ℝ)) /
              ((r : ℝ) * Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ)))) ≤ (m : ℝ) ∧
            Nonempty (pathGraph (m + 1) ↪g G) := by
  classical
  refine ⟨1 / 64, by norm_num, 16, le_rfl, fun {r n} hr hn_max {V} _ G hfree hpath ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_right r 16).trans hn_max
  set y : ℝ := Real.logb 2 (n : ℝ)
  set x : ℝ := Real.logb 2 y
  set z : ℝ := Real.logb 2 x
  set T : ℝ := (1 / 64 : ℝ) * x / ((r : ℝ) * z)
  by_cases hT : T ≤ 1
  · exact ⟨1, by simpa using hT,
      two_le_pathNumber_iff_nonempty_pathGraph_two_embedding.mp ((by omega : 2 ≤ n).trans hpath)⟩
  · push Not at hT
    have hx2 : 2 ≤ x := two_le_logb_two_logb_two_of_sixteen_le hn16
    have hz1 : 1 ≤ z := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hx2
    have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hz_pos : 0 < z := by linarith
    have hrz_pos : 0 < (r : ℝ) * z := mul_pos hr_pos hz_pos
    have hx_gt_64rz : 64 * ((r : ℝ) * z) < x := by
      have h1 : 1 < (1 / 64 : ℝ) * x / ((r : ℝ) * z) := hT; rw [one_lt_div hrz_pos] at h1; linarith
    have hrz_ge_2 : 2 ≤ (r : ℝ) * z := by nlinarith
    have hx_gt_128 : 128 < x := by linarith
    let m : ℕ := Nat.ceil T
    have hm_ge_T : T ≤ (m : ℝ) := Nat.le_ceil T
    have hm_lt : (m : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ T)
    have hm_gt_1 : 1 < m := by exact_mod_cast (hT.trans_le hm_ge_T : (1 : ℝ) < (m : ℝ))
    let k : ℕ := m + 1
    have hk_lt_x : (k : ℝ) < x := by
      have hk_cast : (k : ℝ) = (m : ℝ) + 1 := by dsimp [k]; push_cast; ring
      have hT_le : T ≤ x / 128 := by
        dsimp [T]; rw [div_le_div_iff₀ hrz_pos (by norm_num : (0 : ℝ) < 128)]; nlinarith
      linarith
    have hr_lt_x : (r : ℝ) < x := by nlinarith
    let B : ℕ := 8 * r * k ^ 2
    let d : ℕ := B ^ r
    obtain ⟨φ⟩ := (le_pathNumber_iff_pathGraph_isContained (by omega : 1 ≤ n)).mp hpath
    let G₀ : SimpleGraph (Fin n) := G.comap φ.toEmbedding
    let emb₀ : G₀ ↪g G := { toEmbedding := φ.toEmbedding, map_rel_iff' := Iff.rfl }
    have hfree₀ : (completeBipartiteGraph (Fin r) (Fin r)).Free G₀ :=
      completeBipartiteGraph_free_of_copy emb₀.toCopy hfree
    have hham₀ : ∀ (i : ℕ) (hi : i + 1 < n), G₀.Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := fun i hi ↦
      φ.toHom.map_adj (pathGraph_adj.mpr (.inl rfl))
    refine ⟨m, hm_ge_T, ?_⟩
    rcases exists_minDegree_subset_or_orientation G₀ d Finset.univ with
      ⟨S, _, hSne, hSdeg⟩ | ⟨D, hD_or, hD_deg⟩
    · have _ : Nonempty (S : Set (Fin n)) := hSne.coe_sort
      let H : SimpleGraph (S : Set (Fin n)) := G₀.induce (S : Set (Fin n))
      have hfreeH : (completeBipartiteGraph (Fin r) (Fin r)).Free H :=
        completeBipartiteGraph_free_of_copy (Embedding.induce (S : Set (Fin n))).toCopy hfree₀
      have hdegH : ∀ w : (S : Set (Fin n)), (8 * r * k ^ 2) ^ r ≤ H.degree w := fun ⟨u, hu⟩ ↦ by
        rw [← card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ Subtype.val_injective]
        have hsub : S ∩ G₀.neighborFinset u ⊆ (H.neighborFinset ⟨u, hu⟩).image Subtype.val :=
          fun v hv ↦ by
            obtain ⟨hvS, hvN⟩ := Finset.mem_inter.mp hv
            exact Finset.mem_image.mpr ⟨⟨v, hvS⟩,
              (mem_neighborFinset H _ _).mpr ((mem_neighborFinset G₀ u v).mp hvN), rfl⟩
        exact (Nat.le_succ d).trans ((hSdeg u hu).trans (Finset.card_le_card hsub))
      obtain ⟨embH⟩ := exists_pathGraph_embedding_of_minDegree_ge H hr (by omega : 2 ≤ k)
        hfreeH hdegH
      exact ⟨emb₀.comp ((Embedding.induce (S : Set (Fin n))).comp embH)⟩
    · have hd1 : 1 ≤ d := one_le_pow₀ (show 0 < B by dsimp [B, k]; positivity)
      obtain ⟨L₁, L₂, hL₁, hL₂, ⟨embL₂⟩⟩ :=
        exists_pathGraph_embedding_of_orientation (by omega : 1 ≤ n) hd1 G₀
          hham₀ D (fun x y hadj ↦ hD_or x (Finset.mem_univ x) y (Finset.mem_univ y) hadj)
          (fun x hdec ↦ hD_deg x (Finset.mem_univ x) hdec)
      have hd_plus_lt : ((d + 1 : ℕ) : ℝ) < x ^ (4 * r) := by
        have hd1_le : d + 1 ≤ (16 * r * k ^ 2) ^ r := calc
          d + 1 ≤ d + d := Nat.add_le_add_left hd1 d
          _ = 2 * B ^ r := (two_mul (B ^ r)).symm
          _ ≤ 2 ^ r * B ^ r := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
          _ = (16 * r * k ^ 2) ^ r := by rw [← Nat.mul_pow 2 B r]; dsimp [B]; ring_nf
        have hbase_lt : ((16 * r * k ^ 2 : ℕ) : ℝ) < x ^ 4 := by
          push_cast
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk2 : (k : ℝ) ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hk_lt_x
          have h16r : 16 * (r : ℝ) < x ^ 2 := by nlinarith
          nlinarith [sq_nonneg x]
        calc
          ((d + 1 : ℕ) : ℝ) ≤ (((16 * r * k ^ 2) ^ r : ℕ) : ℝ) := by exact_mod_cast hd1_le
          _ < (x ^ 4) ^ r := by
            rw [Nat.cast_pow]; exact pow_lt_pow_left₀ hbase_lt (Nat.cast_nonneg _) (by omega)
          _ = x ^ (4 * r) := (pow_mul x 4 r).symm
      have hlog_d1 : Real.logb 2 ((d + 1 : ℕ) : ℝ) < 4 * (r : ℝ) * z := by
        have hlt := Real.logb_lt_logb one_lt_two (by positivity) hd_plus_lt
        rwa [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by linarith),
          show ((4 * r : ℕ) : ℝ) * z = 4 * (r : ℝ) * z by push_cast; ring] at hlt
      have hy_eq_rpow : y = (2 : ℝ) ^ x :=
        (Real.rpow_logb zero_lt_two one_lt_two.ne'
          (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n)))).symm
      have hy_lt : y < ((L₁ + 1 : ℕ) : ℝ) * (4 * (r : ℝ) * z) := by
        have hn_cast_lt : (n : ℝ) < (((d + 1) ^ (L₁ + 1) : ℕ) : ℝ) := by exact_mod_cast hL₁
        have hlog_lt := Real.logb_lt_logb one_lt_two
          (by exact_mod_cast (by omega : 0 < n)) hn_cast_lt
        rw [Nat.cast_pow, ← Real.rpow_natCast,
          Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog_lt
        exact hlog_lt.trans (mul_lt_mul_of_pos_left hlog_d1 (by positivity))
      have h4rz_lt_half : 4 * (r : ℝ) * z < (2 : ℝ) ^ (x / 2) :=
        (by linarith : 4 * (r : ℝ) * z < x).trans (lt_two_rpow_half_of_gt_128 hx_gt_128)
      have hL₁_gt_half : (2 : ℝ) ^ (x / 2) < ((L₁ + 1 : ℕ) : ℝ) := by
        have hhalf_pos : 0 < (2 : ℝ) ^ (x / 2) := Real.rpow_pos_of_pos zero_lt_two _
        have hsplit : (2 : ℝ) ^ x = (2 : ℝ) ^ (x / 2) * (2 : ℝ) ^ (x / 2) := by
          rw [← Real.rpow_add zero_lt_two]; ring_nf
        have hprod : (2 : ℝ) ^ (x / 2) * (2 : ℝ) ^ (x / 2) <
            ((L₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (x / 2) := by
          rw [← hsplit, ← hy_eq_rpow]
          exact hy_lt.trans (mul_lt_mul_of_pos_left h4rz_lt_half (by positivity))
        exact lt_of_mul_lt_mul_right hprod hhalf_pos.le
      have hx_half_lt : x / 2 < ((L₂ + 1 : ℕ) : ℝ) * (4 * (r : ℝ) * z) := by
        have hcomb : (2 : ℝ) ^ (x / 2) < (((d + 1) ^ (L₂ + 1) : ℕ) : ℝ) :=
          hL₁_gt_half.trans (by exact_mod_cast hL₂)
        have hlog_lt := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hcomb
        rw [Real.logb_rpow zero_lt_two one_lt_two.ne', Nat.cast_pow, ← Real.rpow_natCast,
          Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog_lt
        exact hlog_lt.trans (mul_lt_mul_of_pos_left hlog_d1 (by positivity))
      have hm_lt_L₂ : m < L₂ + 1 := by
        have hL₂_gt : x / (8 * ((r : ℝ) * z)) < ((L₂ + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        have h2T : 2 * T < x / (8 * ((r : ℝ) * z)) := by
          dsimp [T]; rw [mul_div_assoc', div_lt_div_iff₀ hrz_pos (by positivity)]; nlinarith
        exact_mod_cast (by linarith : (m : ℝ) < ((L₂ + 1 : ℕ) : ℝ))
      exact ⟨emb₀.comp (embL₂.comp (pathGraphCastLEEmbedding (by omega : m + 1 ≤ L₂ + 1)))⟩

private lemma logb_two_le_two_hundred_mul_rpow {x : ℝ} (hx : 2 ≤ x) :
    Real.logb 2 x ≤ 200 * x ^ (1 / 100 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hrpow_pos : 0 < x ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hlog_eq : Real.log x = 100 * Real.log (x ^ (1 / 100 : ℝ)) := by
    rw [Real.log_rpow hx_pos]
    ring
  have hlog_le : Real.log x ≤ 100 * x ^ (1 / 100 : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos hrpow_pos
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogb_nonneg : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two hx_gt_one.le
  have hmul : Real.logb 2 x * Real.log 2 = Real.log x := by
    rw [← Real.log_div_log]
    exact div_mul_cancel₀ (Real.log x) hlog2_pos.ne'
  have half_le : (1 / 2 : ℝ) * Real.logb 2 x ≤ Real.logb 2 x * Real.log 2 := by
    nlinarith
  linarith

private lemma rpow_99_div_100_le_two_hundred_mul_div_logb {x : ℝ} (hx : 2 ≤ x) :
    x ^ (99 / 100 : ℝ) ≤ 200 * x / Real.logb 2 x := by
  have hx_pos : 0 < x := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hlogb_pos : 0 < Real.logb 2 x := Real.logb_pos one_lt_two hx_gt_one
  rw [le_div_iff₀ hlogb_pos]
  have hlogb_le := logb_two_le_two_hundred_mul_rpow hx
  have hrpow_nonneg : 0 ≤ x ^ (99 / 100 : ℝ) := Real.rpow_nonneg hx_pos.le _
  have hsplit : x ^ (99 / 100 : ℝ) * x ^ (1 / 100 : ℝ) = x := by
    rw [← Real.rpow_add hx_pos]
    norm_num
  calc
    x ^ (99 / 100 : ℝ) * Real.logb 2 x
        ≤ x ^ (99 / 100 : ℝ) * (200 * x ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogb_le hrpow_nonneg
    _ = 200 * (x ^ (99 / 100 : ℝ) * x ^ (1 / 100 : ℝ)) := by ring
    _ = 200 * x := by rw [hsplit]

/-- Sub-doubly-logarithmic power corollary of `exists_inducedPath_of_completeBipartiteGraph_free`:
there exists `a ∈ (0, 1]` such that for all `2 ≤ r ≤ n` and every finite `K_{r,r}`-subgraph-free
simple graph `G` with `n ≤ G.pathNumber`, `G` contains an induced `pathGraph (m + 1)` with
`a * (log_2(log_2 n)) ^ (99 / 100) / r ≤ m`. -/
theorem exists_inducedPath_rpow_of_completeBipartiteGraph_free :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ ⦃r n : ℕ⦄, 2 ≤ r → r ≤ n →
        ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
          (completeBipartiteGraph (Fin r) (Fin r)).Free G →
          n ≤ G.pathNumber →
          ∃ m : ℕ,
            a * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ (99 / 100 : ℝ) / (r : ℝ) ≤ (m : ℝ) ∧
            Nonempty (pathGraph (m + 1) ↪g G) := by
  obtain ⟨c, hc, n₀, hn₀, hmain⟩ := exists_inducedPath_of_completeBipartiteGraph_free
  let M : ℝ := max 1 (Real.logb 2 (Real.logb 2 (n₀ : ℝ)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMrpow_pos : 0 < M ^ (99 / 100 : ℝ) := Real.rpow_pos_of_pos hM_pos _
  let a : ℝ := min 1 (min (c / 200) (2 / M ^ (99 / 100 : ℝ)))
  have ha_pos : 0 < a := by
    refine lt_min zero_lt_one (lt_min ?_ (div_pos zero_lt_two hMrpow_pos))
    linarith
  have ha_le_one : a ≤ 1 := min_le_left _ _
  have ha_le_c : a ≤ c / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have ha_le_M : a ≤ 2 / M ^ (99 / 100 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a, ha_pos, ha_le_one, fun {r n} hr hrn {V} _ G hfree hpath ↦ ?_⟩
  by_cases hlarge : max r n₀ ≤ n
  · obtain ⟨m, hm_le, hm_emb⟩ := hmain hr hlarge G hfree hpath
    refine ⟨m, ?_, hm_emb⟩
    have hn16 : 16 ≤ n := hn₀.trans ((le_max_right r n₀).trans hlarge)
    set x : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
    have hx2 : 2 ≤ x := two_le_logb_two_logb_two_of_sixteen_le hn16
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.logb 2 x := Real.logb_pos one_lt_two (by linarith)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hrpow_le := rpow_99_div_100_le_two_hundred_mul_div_logb hx2
    have hrpow_nonneg : 0 ≤ x ^ (99 / 100 : ℝ) := Real.rpow_nonneg hx_pos.le _
    calc
      a * x ^ (99 / 100 : ℝ) / (r : ℝ)
          ≤ (c / 200) * (200 * x / Real.logb 2 x) / (r : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        exact mul_le_mul ha_le_c hrpow_le hrpow_nonneg (by linarith)
      _ = c * x / ((r : ℝ) * Real.logb 2 x) := by
        field_simp [hr_pos.ne', hlogx_pos.ne']
      _ ≤ (m : ℝ) := hm_le
  · have hn_lt : n < n₀ := by
      simp only [max_le_iff, hrn, true_and, not_le] at hlarge
      exact hlarge
    have hpath2 : 2 ≤ G.pathNumber := (hr.trans hrn).trans hpath
    have hemb : Nonempty (pathGraph 2 ↪g G) :=
      two_le_pathNumber_iff_nonempty_pathGraph_two_embedding.mp hpath2
    refine ⟨1, ?_, hemb⟩
    push_cast
    have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    rcases eq_or_lt_of_le (hr.trans hrn) with rfl | hn3
    · rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, Real.logb_one,
        Real.zero_rpow (by norm_num)]
      simp
    · have hn_ge_3 : 3 ≤ n := hn3
      have hn_le_n0 : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn_lt.le
      have hn_ge_2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hlogn_ge_1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        rw [← Real.logb_self_eq_one one_lt_two]
        exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hn_ge_2
      have hlogn_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (n₀ : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith) hn_le_n0
      set y : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
      have hy_nonneg : 0 ≤ y := Real.logb_nonneg one_lt_two hlogn_ge_1
      have hy_le_M : y ≤ M :=
        (Real.logb_le_logb_of_le one_lt_two (by linarith) hlogn_le).trans (le_max_right _ _)
      have hy_rpow : y ^ (99 / 100 : ℝ) ≤ M ^ (99 / 100 : ℝ) :=
        Real.rpow_le_rpow hy_nonneg hy_le_M (by norm_num)
      rw [div_le_one hr_pos]
      calc
        a * y ^ (99 / 100 : ℝ)
            ≤ (2 / M ^ (99 / 100 : ℝ)) * M ^ (99 / 100 : ℝ) := by
          exact mul_le_mul ha_le_M hy_rpow (Real.rpow_nonneg hy_nonneg _)
            (div_nonneg zero_le_two hMrpow_pos.le)
        _ = 2 := div_mul_cancel₀ 2 hMrpow_pos.ne'
        _ ≤ (r : ℝ) := hr_cast

/-- Induced-path forcing in `(K_s, K_{t,t})`-free finite simple graphs: combining the Ramsey
biclique-subgraph reduction with `exists_inducedPath_rpow_of_completeBipartiteGraph_free`, there
exists `a ∈ (0, 1]` such that for all `1 ≤ s`, `1 ≤ t`, `2 ≤ s ^ t ≤ n`, and every `K_s`-free,
induced-`K_{t,t}`-free finite simple graph `G` with `n ≤ G.pathNumber`, `G` contains an induced
`pathGraph (m + 1)` with `a * (log_2(log_2 n)) ^ (99 / 100) / s ^ t ≤ m`. -/
theorem exists_inducedPath_rpow_of_cliqueFree_of_isInducedSubgraphFree :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ ⦃s t n : ℕ⦄, 1 ≤ s → 1 ≤ t → 2 ≤ s ^ t → s ^ t ≤ n →
        ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
          G.CliqueFree s →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
          n ≤ G.pathNumber →
          ∃ m : ℕ,
            a * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ (99 / 100 : ℝ) /
              ((s ^ t : ℕ) : ℝ) ≤ (m : ℝ) ∧
            Nonempty (pathGraph (m + 1) ↪g G) := by
  obtain ⟨a, ha_pos, ha_le, hmain⟩ := exists_inducedPath_rpow_of_completeBipartiteGraph_free
  refine ⟨a, ha_pos, ha_le, fun {s t n} hs ht hpow hle {V} _ G hcl hbi hpath ↦ ?_⟩
  exact hmain hpow hle G
    (completeBipartiteGraph_free_of_isInducedSubgraphFree hs ht hcl hbi) hpath

end BicliqueInducedPathPillar

end SimpleGraph
