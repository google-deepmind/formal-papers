module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphical Bell Invariants of Empty Graphs, Cliques, and Trees

This module computes exact graphical Stirling numbers $S(G, k)$, graphical Bell numbers
$\mathcal{B}(G)$, graphical $2$-Bell numbers $\mathcal{T}(G)$, and average color counts
$\mathcal{A}(G)$ for empty graphs $\overline{K_n}$, complete graphs $K_n$ and $K_n \oplus_g p K_1$,
and finite trees (including paths $P_n$ and stars $K_{1,m}$) and $T \oplus_g p K_1$.

## Main declarations

* `SimpleGraph.colorPartitionCount_bot`, `SimpleGraph.graphicalBell_bot`,
  `SimpleGraph.graphicalTwoBell_bot`, `SimpleGraph.sum_range_mul_stirlingSecond`,
  `SimpleGraph.avgColorCount_bot`:
  $S(\overline{K_n}, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$, $\mathcal{B}(\overline{K_n}) = B_n$,
  $\mathcal{T}(\overline{K_n}) = B_{n + 1} - B_n$.
* `SimpleGraph.colorPartitionCount_top`, `SimpleGraph.graphicalBell_top`,
  `SimpleGraph.graphicalTwoBell_top`, `SimpleGraph.avgColorCount_top`,
  `SimpleGraph.colorPartitionCount_top_sum_bot`, `SimpleGraph.graphicalBell_top_sum_bot`,
  `SimpleGraph.graphicalTwoBell_top_sum_bot`, `SimpleGraph.avgColorCount_top_sum_bot`:
  formulas for $K_n$ and $K_n \oplus_g p K_1$.
* `SimpleGraph.IsTree.colorPartitionCount_eq`, `SimpleGraph.IsTree.graphicalBell_eq`,
  `SimpleGraph.IsTree.graphicalTwoBell_eq`, `SimpleGraph.IsTree.avgColorCount_eq`,
  `SimpleGraph.IsTree.graphicalBell_sum_bot`, `SimpleGraph.IsTree.graphicalTwoBell_sum_bot`,
  `SimpleGraph.IsTree.avgColorCount_sum_bot`: tree and $T \oplus_g p K_1$ evaluations, specialized
  to `pathGraph` and `completeBipartiteGraph`.

## Source correspondence

* `prop:sg_gb_basic_families`: `SimpleGraph.colorPartitionCount_bot`,
  `SimpleGraph.graphicalBell_bot`, `SimpleGraph.graphicalTwoBell_bot`,
  `SimpleGraph.avgColorCount_bot`, `SimpleGraph.colorPartitionCount_top`,
  `SimpleGraph.colorPartitionCount_top_sum_bot`, `SimpleGraph.IsTree.colorPartitionCount_eq`,
  `SimpleGraph.IsTree.graphicalBell_eq`, `SimpleGraph.IsTree.graphicalTwoBell_eq`,
  `SimpleGraph.IsTree.graphicalBell_sum_bot`, `SimpleGraph.IsTree.graphicalTwoBell_sum_bot`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat Finset

namespace SimpleGraph

section BotAndTop

variable {V W : Type*}

private lemma bot_sum_top_unit_eq_bot (V : Type*) :
    (⊥ : SimpleGraph V) ⊕g (⊤ : SimpleGraph Unit) = (⊥ : SimpleGraph (V ⊕ Unit)) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;> simp

/-- Graphical Stirling number of the edgeless graph:
$S(\overline{K_n}, k) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
@[simp]
theorem colorPartitionCount_bot [Finite V] (k : ℕ) :
    (⊥ : SimpleGraph V).colorPartitionCount k = (Nat.card V).stirlingSecond k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [colorPartitionCount_eq_card_finpartition]
  have hindep : ∀ P : Finpartition (Finset.univ : Finset V),
      ∀ s ∈ P.parts, (⊥ : SimpleGraph V).IsIndepSet (s : Set V) := by
    intro P s _ x _ y _ _ hadj
    exact hadj
  let e :
      {P : Finpartition (Finset.univ : Finset V) //
        (∀ s ∈ P.parts, (⊥ : SimpleGraph V).IsIndepSet (s : Set V)) ∧ #P.parts = k} ≃
      {P : Finpartition (Finset.univ : Finset V) // #P.parts = k} :=
    { toFun := fun P ↦ ⟨P.val, P.property.2⟩
      invFun := fun P ↦ ⟨P.val, hindep P.val, P.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Fintype {P : Finpartition (Finset.univ : Finset V) // #P.parts = k} :=
    Subtype.fintype _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finpartition.card_filter_card_parts_eq, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Graphical Bell number of the edgeless graph: $\mathcal{B}(\overline{K_n}) = B_n$. -/
@[simp]
theorem graphicalBell_bot [Finite V] :
    (⊥ : SimpleGraph V).graphicalBell = (Nat.card V).bell := by
  rw [graphicalBell_eq_sum_colorPartitionCount]
  simp_rw [colorPartitionCount_bot]
  exact (Nat.bell_eq_sum_stirlingSecond (Nat.card V)).symm

/-- Graphical $2$-Bell number of the edgeless graph:
$\mathcal{T}(\overline{K_n}) = B_{n + 1} - B_n$. -/
@[simp]
theorem graphicalTwoBell_bot [Finite V] :
    (⊥ : SimpleGraph V).graphicalTwoBell = (Nat.card V + 1).bell - (Nat.card V).bell := by
  have hsum := graphicalBell_sum_unique (⊥ : SimpleGraph V) (⊤ : SimpleGraph Unit)
  rw [bot_sum_top_unit_eq_bot, graphicalBell_bot, graphicalBell_bot, Nat.card_sum,
    Nat.card_unique (α := Unit)] at hsum
  omega

/-- First-moment Stirling identity
$\sum_{k=0}^{n} k\,\genfrac{\{}{\}}{0pt}{}{n}{k} = B_{n + 1} - B_n$. -/
theorem sum_range_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k * n.stirlingSecond k = (n + 1).bell - n.bell := by
  have hT := (⊥ : SimpleGraph (Fin n)).graphicalTwoBell_eq_sum_mul_colorPartitionCount
  simp only [Nat.card_fin, colorPartitionCount_bot, graphicalTwoBell_bot] at hT
  exact hT.symm

/-- Average color count of the edgeless graph:
$\mathcal{A}(\overline{K_n}) = (B_{n + 1} - B_n) / B_n$. -/
@[simp]
theorem avgColorCount_bot [Finite V] :
    (⊥ : SimpleGraph V).avgColorCount =
      (((Nat.card V + 1).bell - (Nat.card V).bell : ℕ) : ℚ) / ((Nat.card V).bell : ℚ) := by
  rw [avgColorCount_def, graphicalBell_bot, graphicalTwoBell_bot]

/-- Graphical Stirling number of the complete graph:
$S(K_n, k) = [k = n]$. -/
@[simp]
theorem colorPartitionCount_top [Finite V] (k : ℕ) :
    (⊤ : SimpleGraph V).colorPartitionCount k = if k = Nat.card V then 1 else 0 := by
  rcases eq_or_ne k (Nat.card V) with rfl | hk
  · simp
  · simp only [hk, ↓reduceIte]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · refine colorPartitionCount_eq_zero_of_not_colorable fun hc ↦ ?_
      have : Fintype V := Fintype.ofFinite V
      have hcard : Fintype.card V ≤ Fintype.card (Fin k) :=
        Fintype.card_le_of_injective hc.some (Hom.injective_of_top_hom hc.some)
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
      omega
    · exact colorPartitionCount_eq_zero_of_lt hgt

/-- Graphical Bell number of the complete graph: $\mathcal{B}(K_n) = 1$. -/
@[simp]
theorem graphicalBell_top [Finite V] :
    (⊤ : SimpleGraph V).graphicalBell = 1 := by
  rw [graphicalBell_eq_sum_colorPartitionCount]
  simp [colorPartitionCount_top]

/-- Graphical $2$-Bell number of the complete graph: $\mathcal{T}(K_n) = n$. -/
@[simp]
theorem graphicalTwoBell_top [Finite V] :
    (⊤ : SimpleGraph V).graphicalTwoBell = Nat.card V := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount]
  simp [colorPartitionCount_top]

/-- Average color count of the complete graph: $\mathcal{A}(K_n) = n$. -/
@[simp]
theorem avgColorCount_top [Finite V] :
    (⊤ : SimpleGraph V).avgColorCount = (Nat.card V : ℚ) := by
  simpa using ((⊤ : SimpleGraph V).avgColorCount_eq_card_iff).2 rfl

/-- For `k < Nat.card V`, $S(K_n \oplus_g p K_1, k) = 0$. -/
theorem colorPartitionCount_top_sum_bot_of_lt [Finite V] [Finite W] {k : ℕ}
    (hk : k < Nat.card V) :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).colorPartitionCount k = 0 := by
  refine colorPartitionCount_eq_zero_of_not_colorable fun hc ↦ ?_
  have : Fintype V := Fintype.ofFinite V
  let c : (⊤ : SimpleGraph V).Coloring (Fin k) :=
    hc.some.comp ⟨Sum.inl, fun h ↦ sum_adj_inl.2 h⟩
  have hcard : Fintype.card V ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_injective c (Hom.injective_of_top_hom c)
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
  omega

/-- For `Nat.card V ≤ k`,
$S(K_n \oplus_g p K_1, k) = \sum_{j=0}^{n} \binom{n}{j}\binom{k - j}{n - j}(n - j)!
\genfrac{\{}{\}}{0pt}{}{p}{k - j}$. -/
theorem colorPartitionCount_top_sum_bot_of_le [Finite V] [Finite W] {k : ℕ}
    (hk : Nat.card V ≤ k) :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).colorPartitionCount k =
      ∑ j ∈ Finset.range (Nat.card V + 1),
        (Nat.card V).choose j * (k - j).choose (Nat.card V - j) * (Nat.card V - j)! *
          (Nat.card W).stirlingSecond (k - j) := by
  rw [colorPartitionCount_sum]
  simp_rw [colorPartitionCount_top, colorPartitionCount_bot]
  have hrow : ∀ i ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (i + 1),
        i.choose j * (k - j).choose (i - j) * (i - j)! *
          (if i = Nat.card V then 1 else 0) * (Nat.card W).stirlingSecond (k - j)) =
        if i = Nat.card V then
          ∑ j ∈ Finset.range (Nat.card V + 1),
            (Nat.card V).choose j * (k - j).choose (Nat.card V - j) *
              (Nat.card V - j)! * (Nat.card W).stirlingSecond (k - j)
        else 0 := fun i _ ↦ by
    split_ifs with hi
    · subst hi
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp
  rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

/-- Unconditional formula for $S(K_n \oplus_g p K_1, k)$ avoiding $\mathbb{N}$-subtraction
artifacts when `k < n`: summing `j` over `Finset.range (min k n + 1)`. -/
theorem colorPartitionCount_top_sum_bot [Finite V] [Finite W] (k : ℕ) :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).colorPartitionCount k =
      ∑ j ∈ Finset.range (min k (Nat.card V) + 1),
        (Nat.card V).choose j * (k - j).choose (Nat.card V - j) * (Nat.card V - j)! *
          (Nat.card W).stirlingSecond (k - j) := by
  rcases le_or_gt (Nat.card V) k with hk | hk
  · rw [colorPartitionCount_top_sum_bot_of_le hk, min_eq_right hk]
  · rw [colorPartitionCount_top_sum_bot_of_lt hk, min_eq_left hk.le]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Nat.choose_eq_zero_of_lt (by omega : k - j < Nat.card V - j)]
    simp

/-- Graphical Bell number of $K_n \oplus_g p K_1$:
$\mathcal{B}(K_n \oplus_g p K_1) = \sum_{k=n}^{n+p}\sum_{j=0}^{n} \binom{n}{j}\binom{k - j}{n - j}
(n - j)!\,\genfrac{\{}{\}}{0pt}{}{p}{k - j}$. -/
theorem graphicalBell_top_sum_bot [Finite V] [Finite W] :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).graphicalBell =
      ∑ k ∈ Finset.Icc (Nat.card V) (Nat.card V + Nat.card W),
        ∑ j ∈ Finset.range (Nat.card V + 1),
          (Nat.card V).choose j * (k - j).choose (Nat.card V - j) * (Nat.card V - j)! *
            (Nat.card W).stirlingSecond (k - j) := by
  rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_sum, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (Nat.card V))
      (by omega : Nat.card V ≤ Nat.card V + Nat.card W + 1),
    ← Finset.range_eq_Ico]
  have hlo : ∑ k ∈ Finset.range (Nat.card V),
      ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).colorPartitionCount k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ colorPartitionCount_top_sum_bot_of_lt (Finset.mem_range.1 hk)
  have hIcc : Finset.Ico (Nat.card V) (Nat.card V + Nat.card W + 1) =
      Finset.Icc (Nat.card V) (Nat.card V + Nat.card W) :=
    Finset.ext fun _ ↦ by simp
  rw [hlo, zero_add, hIcc]
  exact Finset.sum_congr rfl fun k hk ↦
    colorPartitionCount_top_sum_bot_of_le (Finset.mem_Icc.1 hk).1

/-- Graphical $2$-Bell number of $K_n \oplus_g p K_1$:
$\mathcal{T}(K_n \oplus_g p K_1) = \sum_{k=n}^{n+p} k \sum_{j=0}^{n}
\binom{n}{j}\binom{k - j}{n - j}(n - j)!\,\genfrac{\{}{\}}{0pt}{}{p}{k - j}$. -/
theorem graphicalTwoBell_top_sum_bot [Finite V] [Finite W] :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
      ∑ k ∈ Finset.Icc (Nat.card V) (Nat.card V + Nat.card W),
        k * ∑ j ∈ Finset.range (Nat.card V + 1),
          (Nat.card V).choose j * (k - j).choose (Nat.card V - j) * (Nat.card V - j)! *
            (Nat.card W).stirlingSecond (k - j) := by
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_sum, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (Nat.card V))
      (by omega : Nat.card V ≤ Nat.card V + Nat.card W + 1),
    ← Finset.range_eq_Ico]
  have hlo : ∑ k ∈ Finset.range (Nat.card V),
      k * ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).colorPartitionCount k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [colorPartitionCount_top_sum_bot_of_lt (Finset.mem_range.1 hk), mul_zero]
  have hIcc : Finset.Ico (Nat.card V) (Nat.card V + Nat.card W + 1) =
      Finset.Icc (Nat.card V) (Nat.card V + Nat.card W) :=
    Finset.ext fun _ ↦ by simp
  rw [hlo, zero_add, hIcc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [colorPartitionCount_top_sum_bot_of_le (Finset.mem_Icc.1 hk).1]

/-- Average color count of $K_n \oplus_g p K_1$. -/
theorem avgColorCount_top_sum_bot [Finite V] [Finite W] :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ k ∈ Finset.Icc (Nat.card V) (Nat.card V + Nat.card W),
        k * ∑ j ∈ Finset.range (Nat.card V + 1),
          (Nat.card V).choose j * (k - j).choose (Nat.card V - j) * (Nat.card V - j)! *
            (Nat.card W).stirlingSecond (k - j) : ℕ) : ℚ) /
      (∑ k ∈ Finset.Icc (Nat.card V) (Nat.card V + Nat.card W),
        ∑ j ∈ Finset.range (Nat.card V + 1),
          (Nat.card V).choose j * (k - j).choose (Nat.card V - j) * (Nat.card V - j)! *
            (Nat.card W).stirlingSecond (k - j) : ℕ) := by
  rw [avgColorCount_def, graphicalBell_top_sum_bot, graphicalTwoBell_top_sum_bot]

end BotAndTop

section TreesAndStars

variable {V W : Type*}

private lemma colorPartitionSubsetCount_singleton [Finite V] (G : SimpleGraph V)
    (u : V) (i k : ℕ) :
    G.colorPartitionSubsetCount ({u} : Set V) i k =
      if i = 1 then G.colorPartitionCount k else 0 := by
  have hone : ∀ P : G.Partition,
      Nat.card {s : P.parts // (s.val ∩ ({u} : Set V)).Nonempty} = 1 := fun P ↦ by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨P.partOfVertex u, P.partOfVertex_mem u⟩, ⟨u, P.mem_partOfVertex u, rfl⟩⟩, ?_⟩
    rintro ⟨⟨s, hs⟩, ⟨x, hxs, hxu⟩⟩
    obtain rfl : x = u := hxu
    exact Subtype.ext (Subtype.ext (Partition.partOfVertex_eq_of_mem hs hxs).symm)
  by_cases hi1 : i = 1
  · subst hi1
    simp only [↓reduceIte, colorPartitionSubsetCount_def, colorPartitionCount_def]
    exact Nat.card_congr
      { toFun := fun P ↦ ⟨P.val, P.property.1⟩
        invFun := fun P ↦ ⟨P.val, P.property, hone P.val⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · simp only [hi1, ↓reduceIte, colorPartitionSubsetCount_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨P, _, hP⟩ ↦ hi1 (hP ▸ hone P)⟩

private lemma colorPartitionCount_add_one_of_ncard_neighborSet_eq_one [Finite V]
    (G : SimpleGraph V) {v : V} (hdeg : Nat.card (G.neighborSet v) = 1) (k : ℕ) :
    G.colorPartitionCount (k + 1) =
      (G.induce ({v}ᶜ : Set V)).colorPartitionCount k +
        k * (G.induce ({v}ᶜ : Set V)).colorPartitionCount (k + 1) := by
  classical
  have : Fintype (G.neighborSet v) := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := (Fintype.card_eq_one_iff (α := G.neighborSet v)).1
    (by rw [← Nat.card_eq_fintype_card]; exact hdeg)
  have hset : G.neighborSet v = {w.val} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ w.property⟩
    exact congrArg Subtype.val (hw ⟨x, hx⟩)
  have hwv : w.val ≠ v := (G.ne_of_adj w.property).symm
  have hpre :
      (Subtype.val ⁻¹' G.neighborSet v : Set ({v}ᶜ : Set V)) =
        {(⟨w.val, hwv⟩ : ({v}ᶜ : Set V))} := by
    ext ⟨x, hx⟩
    simp [hset, Subtype.ext_iff]
  have hrec := colorPartitionSubsetCount_neighborSet_add_one G v 1 k
  rw [hpre, colorPartitionSubsetCount_singleton, colorPartitionSubsetCount_singleton] at hrec
  rw [hset, colorPartitionSubsetCount_singleton] at hrec
  simpa using hrec

private lemma isTree_colorPartitionCount_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {T : SimpleGraph V}, T.IsTree → Nat.card V = n →
      ∀ k : ℕ, T.colorPartitionCount k = if k = 0 then 0 else (n - 1).stirlingSecond (k - 1) := by
  intro n
  induction n with
  | zero =>
    intro V _ T hT hcard _
    have : Nonempty V := hT.connected.nonempty
    have hpos : 0 < Nat.card V := Nat.card_pos
    omega
  | succ m ih =>
    intro V _ T hT hcard k
    rcases m with _ | r
    · have hle : ENat.card V ≤ 1 := by simp [ENat.card_eq_coe_natCard, hcard]
      have : Subsingleton V := (ENat.card_le_one_iff_subsingleton V).1 hle
      have : Nonempty V := hT.connected.nonempty
      let hu : Unique V := ⟨⟨Classical.arbitrary V⟩, fun _ ↦ Subsingleton.elim _ _⟩
      rw [colorPartitionCount_unique]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ.injEq]
        cases k' with
        | zero => simp
        | succ k'' => simp [Nat.stirlingSecond_zero_succ]
    · have hgt : 1 < Nat.card V := by omega
      have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 hgt
      have : Fintype V := Fintype.ofFinite V
      classical
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hdeg_ncard : Nat.card (T.neighborSet v) = 1 := by
        rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hv]
      have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      have hcard' : Nat.card ({v}ᶜ : Set V) = r + 1 := by
        rw [Nat.card_eq_fintype_card]
        have hc : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
          rw [Fintype.card_subtype]
          simp [Finset.filter_ne']
        rw [hc, ← Nat.card_eq_fintype_card]
        omega
      cases k with
      | zero =>
        have : Nonempty V := hT.connected.nonempty
        simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [colorPartitionCount_add_one_of_ncard_neighborSet_eq_one T hdeg_ncard k',
          ih hT' hcard' k', ih hT' hcard' (k' + 1)]
        cases k' with
        | zero =>
          have : Nonempty ({v}ᶜ : Set V) := hT'.connected.nonempty
          simp [Nat.stirlingSecond_succ_zero]
        | succ k'' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            Nat.stirlingSecond_succ_succ]
          ring

/-- Graphical Stirling number of any finite tree of order $n$:
$S(T, k) = \genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}$ for $k \ge 1$ and $0$ for $k = 0$. -/
theorem IsTree.colorPartitionCount_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ) :
    T.colorPartitionCount k =
      if k = 0 then 0 else (Nat.card V - 1).stirlingSecond (k - 1) :=
  isTree_colorPartitionCount_aux (Nat.card V) hT rfl k

/-- Graphical Bell number of any finite tree of order $n$:
$\mathcal{B}(T) = B_{n - 1}$. -/
theorem IsTree.graphicalBell_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.graphicalBell = (Nat.card V - 1).bell := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  rw [graphicalBell_eq_sum_colorPartitionCount_Icc,
    Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
      rw [hT.colorPartitionCount_eq k, ite_eq_right hk0]]
  have hIco : Finset.Icc 1 (Nat.card V) = Finset.Ico 1 (Nat.card V + 1) :=
    Finset.ext fun _ ↦ by simp
  have hshift :
      ∑ k ∈ Finset.Icc 1 (Nat.card V), (Nat.card V - 1).stirlingSecond (k - 1) =
        ∑ m ∈ Finset.range (Nat.card V - 1 + 1), (Nat.card V - 1).stirlingSecond m := by
    rw [hIco, ← Finset.sum_Ico_add' _ 0 (Nat.card V) 1, Finset.range_eq_Ico,
      show Nat.card V - 1 + 1 = Nat.card V by omega]
    simp
  rw [hshift, ← Nat.bell_eq_sum_stirlingSecond]

/-- Graphical $2$-Bell number of any finite tree of order $n$:
$\mathcal{T}(T) = B_n$. -/
theorem IsTree.graphicalTwoBell_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.graphicalTwoBell = (Nat.card V).bell := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount_Icc,
    Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
      rw [hT.colorPartitionCount_eq k, ite_eq_right hk0]]
  have hIco : Finset.Icc 1 (Nat.card V) = Finset.Ico 1 (Nat.card V + 1) :=
    Finset.ext fun _ ↦ by simp
  have hmatch :
      ∑ k ∈ Finset.Icc 1 (Nat.card V), k * (Nat.card V - 1).stirlingSecond (k - 1) =
        ∑ x ∈ Finset.Ico 0 (Nat.card V), (x + 1) * (Nat.card V - 1).stirlingSecond x := by
    rw [hIco,
      ← Finset.sum_Ico_add' (fun k ↦ k * (Nat.card V - 1).stirlingSecond (k - 1)) 0 (Nat.card V) 1]
    simp
  have hdecomp :
      ∑ x ∈ Finset.Ico 0 (Nat.card V), (x + 1) * (Nat.card V - 1).stirlingSecond x =
        ∑ x ∈ Finset.range (Nat.card V - 1 + 1), x * (Nat.card V - 1).stirlingSecond x +
          ∑ x ∈ Finset.range (Nat.card V - 1 + 1), (Nat.card V - 1).stirlingSecond x := by
    rw [Finset.range_eq_Ico, show Nat.card V - 1 + 1 = Nat.card V by omega,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hB : Nat.bell (Nat.card V - 1) ≤ Nat.bell (Nat.card V) := by
    rw [show Nat.card V = (Nat.card V - 1) + 1 by omega, Nat.bell_succ]
    have hzero : 0 ∈ Finset.Iic (Nat.card V - 1) := by simp
    have hle := Finset.single_le_sum (f := fun k ↦ Nat.choose (Nat.card V - 1) k *
        (Nat.card V - 1 - k).bell) (fun _ _ ↦ Nat.zero_le _) hzero
    simpa using hle
  rw [hmatch, hdecomp, sum_range_mul_stirlingSecond (Nat.card V - 1),
    ← Nat.bell_eq_sum_stirlingSecond (Nat.card V - 1),
    show Nat.card V - 1 + 1 = Nat.card V by omega]
  omega

/-- Average color count of any finite tree of order $n$:
$\mathcal{A}(T) = B_n / B_{n - 1}$. -/
theorem IsTree.avgColorCount_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.avgColorCount = ((Nat.card V).bell : ℚ) / ((Nat.card V - 1).bell : ℚ) := by
  rw [avgColorCount_def, hT.graphicalBell_eq, hT.graphicalTwoBell_eq]

private def attachLeafGraph {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = v₀
    | some a, none => a = v₀
    | none, none => False
  symm.symm := by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl := by
    rintro (_ | a) h
    · exact h
    · exact G.loopless.irrefl a h

@[simp]
private lemma attachLeafGraph_adj_some_some {G : SimpleGraph V} {v₀ a b : V} :
    (attachLeafGraph G v₀).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

@[simp]
private lemma attachLeafGraph_adj_none_some {G : SimpleGraph V} {v₀ b : V} :
    (attachLeafGraph G v₀).Adj none (some b) ↔ b = v₀ := Iff.rfl

@[simp]
private lemma attachLeafGraph_adj_some_none {G : SimpleGraph V} {v₀ a : V} :
    (attachLeafGraph G v₀).Adj (some a) none ↔ a = v₀ := Iff.rfl

private lemma attachLeafGraph_adj_none_none {G : SimpleGraph V} {v₀ : V} :
    ¬ (attachLeafGraph G v₀).Adj none none := fun h ↦ h

private lemma attachLeafGraph_isCycle_of_map {V : Type*} {G : SimpleGraph V}
    {v₀ : V} {a : V} {c : (attachLeafGraph G v₀).Walk (some a) (some a)}
    (hc : c.IsCycle) (hnone : none ∉ c.support) :
    ∃ cw : G.Walk a a, cw.IsCycle := by
  let s : Set (Option V) := {none}ᶜ
  have hs : ∀ x ∈ c.support, x ∈ s := fun x hx h ↦ hnone (h ▸ hx)
  let ci : ((attachLeafGraph G v₀).induce s).Walk ⟨some a, Option.some_ne_none a⟩
      ⟨some a, Option.some_ne_none a⟩ := c.induce s hs
  have hmap : ci.map (Embedding.induce s).toHom = c := Walk.map_induce c hs
  have hci_cycle : ci.IsCycle :=
    (Walk.isCycle_map_iff_of_injective
      (Embedding.induce (G := attachLeafGraph G v₀) s).injective).1 (hmap ▸ hc)
  let e : (attachLeafGraph G v₀).induce s ≃g G :=
    { toFun := fun ⟨x, hx⟩ ↦ Option.get x (Option.isSome_iff_ne_none.2 hx)
      invFun := fun b ↦ ⟨some b, Option.some_ne_none b⟩
      left_inv := by rintro ⟨_ | b, hb⟩; exacts [False.elim (hb rfl), rfl]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨_ | a', ha'⟩ ⟨_ | b', hb'⟩
        · exact False.elim (ha' rfl)
        · exact False.elim (ha' rfl)
        · exact False.elim (hb' rfl)
        · rfl }
  exact ⟨ci.map e.toHom, hci_cycle.map e.injective⟩

private lemma isTree_attachLeafGraph {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V) :
    (attachLeafGraph T v₀).IsTree := by
  have hconn : (attachLeafGraph T v₀).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hnone_v : (attachLeafGraph T v₀).Reachable none (some v₀) :=
      Adj.reachable ((attachLeafGraph_adj_none_some (G := T)).2 rfl)
    have hreach_v : ∀ a : V, (attachLeafGraph T v₀).Reachable (some a) (some v₀) := fun a ↦ by
      obtain ⟨w⟩ := hT.connected a v₀
      exact ⟨w.map ⟨some, fun h ↦ h⟩⟩
    rcases x with _ | a <;> rcases y with _ | b
    · exact Reachable.refl _
    · exact hnone_v.trans (hreach_v b).symm
    · exact (hreach_v a).trans hnone_v.symm
    · exact (hreach_v a).trans (hreach_v b).symm
  have hacyc : (attachLeafGraph T v₀).IsAcyclic := by
    classical
    intro u c hc
    by_cases hmem : (none : Option V) ∈ c.support
    · let c' := c.rotate none hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hsnd : c'.snd = some v₀ := by
        have h1 := c'.adj_snd hc'.not_nil
        rcases hcs : c'.snd with _ | a
        · rw [hcs] at h1
          exact False.elim (attachLeafGraph_adj_none_none h1)
        · rw [hcs] at h1
          exact congrArg some ((attachLeafGraph_adj_none_some).1 h1)
      have hpen : c'.penultimate = some v₀ := by
        have h2 := c'.adj_penultimate hc'.not_nil
        rcases hcp : c'.penultimate with _ | a
        · rw [hcp] at h2
          exact False.elim (attachLeafGraph_adj_none_none h2)
        · rw [hcp] at h2
          exact congrArg some ((attachLeafGraph_adj_some_none).1 h2)
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · rcases u with _ | a
      · exact False.elim (hmem c.start_mem_support)
      · obtain ⟨cw, hcw⟩ := attachLeafGraph_isCycle_of_map hc hmem
        exact hT.isAcyclic cw hcw
  exact ⟨hconn, hacyc⟩

private def isoAttachLeafSum {V : Type*} (T : SimpleGraph V) (v₀ : V) (p : ℕ) :
    ((T ⊕g (⊥ : SimpleGraph (Fin (p + 1)))) ⊔ edge (Sum.inl v₀) (Sum.inr (Fin.last p))) ≃g
      attachLeafGraph T v₀ ⊕g (⊥ : SimpleGraph (Fin p)) where
  toFun := fun
    | Sum.inl a => Sum.inl (some a)
    | Sum.inr j => if h : j = Fin.last p then Sum.inl none else
        Sum.inr ⟨j.val, by
          have hj : j.val < p + 1 := j.isLt
          have hne : j.val ≠ p := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last p).symm))
          omega⟩
  invFun := fun
    | Sum.inl (some a) => Sum.inl a
    | Sum.inl none => Sum.inr (Fin.last p)
    | Sum.inr j => Sum.inr j.castSucc
  left_inv := by
    rintro (a | j)
    · rfl
    · by_cases h : j = Fin.last p
      · subst h; simp
      · simp only [h, ↓reduceDIte]
        apply congrArg Sum.inr
        ext
        rfl
  right_inv := by
    rintro ((_ | a) | j)
    · simp
    · rfl
    · have hne : j.castSucc ≠ Fin.last p := (Fin.castSucc_lt_last j).ne
      simp only [hne, ↓reduceDIte]
      apply congrArg Sum.inr
      ext
      rfl
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · simp [edge_adj]
    · by_cases hj : j = Fin.last p
      · subst hj
        simp [edge_adj, eq_comm]
      · simp [hj, edge_adj]
    · by_cases hi : i = Fin.last p
      · subst hi
        simp [edge_adj, eq_comm]
      · simp [hi, edge_adj]
    · by_cases hi : i = Fin.last p <;> by_cases hj : j = Fin.last p
      · subst hi hj
        simp
      · simp [hi, hj, edge_adj]
      · simp [hi, hj, edge_adj]
      · simp [hi, hj, edge_adj]

private def isoMergeLeafSum {V : Type*} (T : SimpleGraph V) (v₀ : V) (p : ℕ) :
    (T ⊕g (⊥ : SimpleGraph (Fin (p + 1)))).mergeVertices (Sum.inl v₀) (Sum.inr (Fin.last p)) ≃g
      T ⊕g (⊥ : SimpleGraph (Fin p)) where
  toFun := fun
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j.val, by
        have hlt : j.val < p + 1 := j.isLt
        have hne : j ≠ Fin.last p := fun h ↦ hj (congrArg Sum.inr h)
        have hv : j.val ≠ p := fun h ↦ hne (Fin.ext (h.trans (Fin.val_last p).symm))
        omega⟩
  invFun := fun
    | Sum.inl a => ⟨Sum.inl a, Sum.inl_ne_inr⟩
    | Sum.inr j => ⟨Sum.inr j.castSucc, fun h ↦ (Fin.castSucc_lt_last j).ne (Sum.inr.inj h)⟩
  left_inv := by
    rintro ⟨a | j, hj⟩
    · rfl
    · apply Subtype.ext; apply congrArg Sum.inr; ext; rfl
  right_inv := by
    rintro (a | j)
    · rfl
    · apply congrArg Sum.inr; ext; rfl
  map_rel_iff' {x y} := by
    have hne : (Sum.inl v₀ : V ⊕ Fin (p + 1)) ≠ Sum.inr (Fin.last p) := Sum.inl_ne_inr
    rcases x with ⟨a | i, ha⟩ <;> rcases y with ⟨b | j, hb⟩
    · by_cases hav : a = v₀ <;> by_cases hbv : b = v₀
      · subst hav hbv
        simp
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hav),
          mergeVertices_adj_left hne (fun h ↦ hbv (Sum.inl.inj h))]
        simp
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbv),
          mergeVertices_adj_right hne (fun h ↦ hav (Sum.inl.inj h))]
        simp
      · rw [mergeVertices_adj_of_ne (fun h ↦ hav (Sum.inl.inj h))
            (fun h ↦ hbv (Sum.inl.inj h))]
        simp
    · by_cases hav : a = v₀
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hav),
          mergeVertices_adj_left hne Sum.inr_ne_inl]
        simp
      · rw [mergeVertices_adj_of_ne (fun h ↦ hav (Sum.inl.inj h)) Sum.inr_ne_inl]
        simp
    · by_cases hbv : b = v₀
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbv),
          mergeVertices_adj_right hne Sum.inr_ne_inl]
        simp
      · rw [mergeVertices_adj_of_ne Sum.inr_ne_inl (fun h ↦ hbv (Sum.inl.inj h))]
        simp
    · rw [mergeVertices_adj_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp

private lemma isTree_sum_bot_fin_aux :
    ∀ p : ℕ, ∀ {V : Type*} [Finite V] {T : SimpleGraph V}, T.IsTree →
      (T ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell =
        ∑ i ∈ Finset.range (p + 1), p.choose i * (Nat.card V + i - 1).bell ∧
      (T ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell =
        ∑ i ∈ Finset.range (p + 1), p.choose i * (Nat.card V + i).bell := by
  intro p
  induction p with
  | zero =>
    intro V _ T hT
    have he : T ⊕g (⊥ : SimpleGraph (Fin 0)) ≃g T :=
      { toFun := Sum.elim id Fin.elim0
        invFun := Sum.inl
        left_inv := by rintro (a | i); exacts [rfl, Fin.elim0 i]
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (a | i) <;> rintro (b | j)
          · rfl
          · exact Fin.elim0 j
          · exact Fin.elim0 i
          · exact Fin.elim0 i }
    rw [he.graphicalBell_eq, he.graphicalTwoBell_eq, hT.graphicalBell_eq, hT.graphicalTwoBell_eq]
    simp
  | succ p ih =>
    intro V _ T hT
    obtain ⟨v₀⟩ := hT.connected.nonempty
    have : Nonempty V := ⟨v₀⟩
    let T' := attachLeafGraph T v₀
    have hT' : T'.IsTree := isTree_attachLeafGraph hT v₀
    have hcard_opt : Nat.card (Option V) = Nat.card V + 1 := by
      classical
      have : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
    have hrecB := graphicalBell_eq_sup_edge_add_mergeVertices
      (T ⊕g (⊥ : SimpleGraph (Fin (p + 1)))) (Sum.inl_ne_inr : Sum.inl v₀ ≠ Sum.inr (Fin.last p))
      (by simp)
    have hrecT := graphicalTwoBell_eq_sup_edge_add_mergeVertices
      (T ⊕g (⊥ : SimpleGraph (Fin (p + 1)))) (Sum.inl_ne_inr : Sum.inl v₀ ≠ Sum.inr (Fin.last p))
      (by simp)
    rw [(isoAttachLeafSum T v₀ p).graphicalBell_eq, (isoMergeLeafSum T v₀ p).graphicalBell_eq]
      at hrecB
    rw [(isoAttachLeafSum T v₀ p).graphicalTwoBell_eq, (isoMergeLeafSum T v₀ p).graphicalTwoBell_eq]
      at hrecT
    obtain ⟨ihB', ihT'⟩ := ih hT'
    obtain ⟨ihB, ihT⟩ := ih hT
    have hcomb : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.range (p + 1), p.choose i * f (i + 1) +
          ∑ i ∈ Finset.range (p + 1), p.choose i * f i =
        ∑ i ∈ Finset.range (p + 2), (p + 1).choose i * f i := fun f ↦ by
      rw [Finset.sum_range_succ' (fun i ↦ p.choose i * f i),
        Finset.sum_range_succ (fun i ↦ p.choose i * f (i + 1)),
        Finset.sum_range_succ' (fun i ↦ (p + 1).choose i * f i),
        Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.choose_succ_succ]
      have hmid :
          ∑ i ∈ Finset.range p, p.choose i * f (i + 1) +
            ∑ i ∈ Finset.range p, p.choose (i + 1) * f (i + 1) =
          ∑ i ∈ Finset.range p, (p.choose i + p.choose (i + 1)) * f (i + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hfin : (∑ i ∈ Finset.range p, p.choose i * f (i + 1) + f (p + 1)) +
          (∑ i ∈ Finset.range p, p.choose (i + 1) * f (i + 1) + f 0) =
          (∑ i ∈ Finset.range p, (p.choose i + p.choose (i + 1)) * f (i + 1) + f (p + 1)) +
            f 0 := by
        rw [← hmid]
        ring
      exact hfin
    refine ⟨?_, ?_⟩
    · rw [hrecB, ihB', ihB, hcard_opt]
      have hshift :
          ∑ i ∈ Finset.range (p + 1), p.choose i * (Nat.card V + 1 + i - 1).bell =
            ∑ i ∈ Finset.range (p + 1), p.choose i * (Nat.card V + (i + 1) - 1).bell :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show Nat.card V + 1 + i - 1 = Nat.card V + (i + 1) - 1 by omega]
      rw [hshift]
      exact hcomb (fun i ↦ (Nat.card V + i - 1).bell)
    · rw [hrecT, ihT', ihT, hcard_opt]
      have hshift :
          ∑ i ∈ Finset.range (p + 1), p.choose i * (Nat.card V + 1 + i).bell =
            ∑ i ∈ Finset.range (p + 1), p.choose i * (Nat.card V + (i + 1)).bell :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show Nat.card V + 1 + i = Nat.card V + (i + 1) by omega]
      rw [hshift]
      exact hcomb (fun i ↦ (Nat.card V + i).bell)

/-- Graphical Bell number of a tree disjoint-unioned with an edgeless graph:
$\mathcal{B}(T \oplus_g p K_1) = \sum_{i=0}^{p} \binom{p}{i}\,B_{n + i - 1}$. -/
theorem IsTree.graphicalBell_sum_bot [Finite V] [Finite W] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (T ⊕g (⊥ : SimpleGraph W)).graphicalBell =
      ∑ i ∈ Finset.range (Nat.card W + 1), (Nat.card W).choose i * (Nat.card V + i - 1).bell := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  refine Trunc.induction_on (Fintype.truncEquivFin W) fun eW ↦ ?_
  have he : T ⊕g (⊥ : SimpleGraph W) ≃g T ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W))) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl V) eW
      map_rel_iff' := by
        rintro (a | i) <;> rintro (b | j) <;> simp }
  rw [he.graphicalBell_eq, (isTree_sum_bot_fin_aux (Fintype.card W) hT).1,
    Nat.card_eq_fintype_card (α := W), Nat.card_eq_fintype_card (α := V)]

/-- Graphical $2$-Bell number of a tree disjoint-unioned with an edgeless graph:
$\mathcal{T}(T \oplus_g p K_1) = \sum_{i=0}^{p} \binom{p}{i}\,B_{n + i}$. -/
theorem IsTree.graphicalTwoBell_sum_bot [Finite V] [Finite W] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (T ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
      ∑ i ∈ Finset.range (Nat.card W + 1), (Nat.card W).choose i * (Nat.card V + i).bell := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  refine Trunc.induction_on (Fintype.truncEquivFin W) fun eW ↦ ?_
  have he : T ⊕g (⊥ : SimpleGraph W) ≃g T ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W))) :=
    { toEquiv := Equiv.sumCongr (Equiv.refl V) eW
      map_rel_iff' := by
        rintro (a | i) <;> rintro (b | j) <;> simp }
  rw [he.graphicalTwoBell_eq, (isTree_sum_bot_fin_aux (Fintype.card W) hT).2,
    Nat.card_eq_fintype_card (α := W), Nat.card_eq_fintype_card (α := V)]

/-- Average color count of a tree disjoint-unioned with an edgeless graph:
$\mathcal{A}(T \oplus_g p K_1) = \left(\sum_{i=0}^{p}\binom{p}{i}B_{n+i}\right) /
\left(\sum_{i=0}^{p}\binom{p}{i}B_{n+i-1}\right)$. -/
theorem IsTree.avgColorCount_sum_bot [Finite V] [Finite W] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (T ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (Nat.card V + i).bell : ℕ) : ℚ) /
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (Nat.card V + i - 1).bell : ℕ) : ℚ) := by
  rw [avgColorCount_def, hT.graphicalBell_sum_bot, hT.graphicalTwoBell_sum_bot]

/-- Graphical Stirling number of `pathGraph n` (`1 ≤ n`). -/
theorem colorPartitionCount_pathGraph {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (pathGraph n).colorPartitionCount k = if k = 0 then 0 else (n - 1).stirlingSecond (k - 1) := by
  simpa using (isTree_pathGraph.2 (by omega)).colorPartitionCount_eq k

/-- Graphical Bell number of `pathGraph n` (`1 ≤ n`): $\mathcal{B}(P_n) = B_{n - 1}$. -/
theorem graphicalBell_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).graphicalBell = (n - 1).bell := by
  simpa using (isTree_pathGraph.2 (by omega)).graphicalBell_eq

/-- Graphical $2$-Bell number of `pathGraph n` (`1 ≤ n`): $\mathcal{T}(P_n) = B_n$. -/
theorem graphicalTwoBell_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).graphicalTwoBell = n.bell := by
  simpa using (isTree_pathGraph.2 (by omega)).graphicalTwoBell_eq

/-- Average color count of `pathGraph n` (`1 ≤ n`): $\mathcal{A}(P_n) = B_n / B_{n - 1}$. -/
theorem avgColorCount_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).avgColorCount = (n.bell : ℚ) / ((n - 1).bell : ℚ) := by
  simpa using (isTree_pathGraph.2 (by omega)).avgColorCount_eq

/-- Graphical Bell number of `pathGraph n ⊕g p K_1` (`1 ≤ n`). -/
theorem graphicalBell_pathGraph_sum_bot [Finite W] {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n ⊕g (⊥ : SimpleGraph W)).graphicalBell =
      ∑ i ∈ Finset.range (Nat.card W + 1), (Nat.card W).choose i * (n + i - 1).bell := by
  simpa using (isTree_pathGraph.2 (by omega)).graphicalBell_sum_bot (W := W)

/-- Graphical $2$-Bell number of `pathGraph n ⊕g p K_1` (`1 ≤ n`). -/
theorem graphicalTwoBell_pathGraph_sum_bot [Finite W] {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
      ∑ i ∈ Finset.range (Nat.card W + 1), (Nat.card W).choose i * (n + i).bell := by
  simpa using (isTree_pathGraph.2 (by omega)).graphicalTwoBell_sum_bot (W := W)

/-- Average color count of `pathGraph n ⊕g p K_1` (`1 ≤ n`). -/
theorem avgColorCount_pathGraph_sum_bot [Finite W] {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (n + i).bell : ℕ) : ℚ) /
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (n + i - 1).bell : ℕ) : ℚ) := by
  simpa using (isTree_pathGraph.2 (by omega)).avgColorCount_sum_bot (W := W)

/-- Any star graph `completeBipartiteGraph α β` with `[Unique α]` is a tree. -/
theorem isTree_completeBipartiteGraph_unique {α : Type*} [Unique α] (β : Type*) :
    (completeBipartiteGraph α β).IsTree where
  connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach : ∀ z : α ⊕ β,
        (completeBipartiteGraph α β).Reachable z (Sum.inl (default : α)) := by
      rintro (a | b)
      · rw [Unique.eq_default a]
      · exact Adj.reachable (by simp [completeBipartiteGraph])
    exact (hreach x).trans (hreach y).symm
  isAcyclic := by
    intro u c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hadj01 := c.adj_getVert_succ (i := 0) (by omega)
    have hadj12 := c.adj_getVert_succ (i := 1) (by omega)
    have hadj23 := c.adj_getVert_succ (i := 2) (by omega)
    rcases hx0 : c.getVert 0 with a0 | b0
    · have h2 : c.getVert 2 = Sum.inl default := by
        rcases hx1 : c.getVert 1 with a1 | b1
        · rw [hx0, hx1] at hadj01
          simp [completeBipartiteGraph] at hadj01
        · rcases hx2 : c.getVert 2 with a2 | b2
          · exact congrArg Sum.inl (Unique.eq_default a2)
          · rw [hx1, hx2] at hadj12
            simp [completeBipartiteGraph] at hadj12
      have heq02 : c.getVert 0 = c.getVert 2 := by
        rw [hx0, Unique.eq_default a0, h2]
      have h02 := hc.getVert_injOn' (by rw [Set.mem_Iio]; omega)
        (by rw [Set.mem_Iio]; omega) heq02
      omega
    · rcases hx1 : c.getVert 1 with a1 | b1
      · rcases hx2 : c.getVert 2 with a2 | b2
        · rw [hx1, hx2] at hadj12
          simp [completeBipartiteGraph] at hadj12
        · rcases hx3 : c.getVert 3 with a3 | b3
          · rcases lt_or_eq_of_le hlen with hlt4 | h3
            · have heq13 : c.getVert 1 = c.getVert 3 := by
                rw [hx1, hx3, Unique.eq_default a1, Unique.eq_default a3]
              have h13 := hc.getVert_injOn' (by rw [Set.mem_Iio]; omega)
                (by rw [Set.mem_Iio]; omega) heq13
              omega
            · have hlast := h3 ▸ c.getVert_length
              rw [c.getVert_zero] at hx0
              rw [hlast, hx0] at hx3
              exact Sum.inl_ne_inr hx3.symm
          · rw [hx2, hx3] at hadj23
            simp [completeBipartiteGraph] at hadj23
      · rw [hx0, hx1] at hadj01
        simp [completeBipartiteGraph] at hadj01

/-- Average color count of a star disjoint-unioned with an edgeless graph:
$\mathcal{A}(K_{1, m} \oplus_g p K_1) = \left(\sum_{i=0}^{p}\binom{p}{i}B_{m+1+i}\right) /
\left(\sum_{i=0}^{p}\binom{p}{i}B_{m+i}\right)$. -/
theorem avgColorCount_completeBipartiteGraph_unique_sum_bot {α β : Type*} [Unique α]
    [Finite β] [Finite W] :
    (completeBipartiteGraph α β ⊕g (⊥ : SimpleGraph W)).avgColorCount =
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (1 + Nat.card β + i).bell : ℕ) : ℚ) /
      ((∑ i ∈ Finset.range (Nat.card W + 1),
          (Nat.card W).choose i * (Nat.card β + i).bell : ℕ) : ℚ) := by
  have h := (isTree_completeBipartiteGraph_unique (α := α) β).avgColorCount_sum_bot (W := W)
  rw [Nat.card_sum, Nat.card_unique (α := α)] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show 1 + Nat.card β + i - 1 = Nat.card β + i by omega]

end TreesAndStars

end SimpleGraph
