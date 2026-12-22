module

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# The Erdős–Gallai Criterion and Connected Graphical Realizations

This module formalizes the Erdős–Gallai degree-sequence criterion for finite simple graphs via the
constructive degree-by-degree augmentation algorithm of Tripathi, Venugopalan, and West, together
with the `n ≥ 2` prefix-range reduction and the existence of connected realizations for positive
graphical sequences of sum at least `2 * (n - 1)`.

## Main declarations

* `SimpleGraph.IsErdosGallaiPrefix`, `SimpleGraph.isErdosGallaiPrefix_def`,
  `SimpleGraph.isErdosGallaiPrefix_iff`: the `k`-prefix Erdős–Gallai inequality
  `∑ i < k, d i ≤ k * (k - 1) + ∑ k ≤ i, min k (d i)`.
* `SimpleGraph.IsErdosGallai`, `SimpleGraph.isErdosGallai_def`, `SimpleGraph.isErdosGallai_iff`:
  the full Erdős–Gallai criterion on `Fin n → ℕ`.
* `SimpleGraph.isErdosGallai_iff_of_two_le`: for `2 ≤ n` and antitone `d`, equivalence with
  even degree sum and the prefix bounds `1 ≤ k ≤ n - 1`.
* `SimpleGraph.IsGraphical.isErdosGallaiPrefix`, `SimpleGraph.IsGraphical.isErdosGallai`:
  necessity of the Erdős–Gallai bounds for graphical sequences.
* `SimpleGraph.isErdosGallai_iff_isGraphical`: the Erdős–Gallai characterization theorem for
  nonincreasing sequences `d : Fin n → ℕ`.
* `SimpleGraph.exists_connected_of_isGraphical`,
  `SimpleGraph.exists_connected_degree_of_isGraphical`: every positive graphical sequence on
  `Fin n` (`1 ≤ n`) with `2 * (n - 1) ≤ ∑ i, d i` admits a connected simple graph realization.
* Concrete `[Nontrivial]` and boundary witnesses: `SimpleGraph.isErdosGallai_fin5_witness`,
  `SimpleGraph.not_isErdosGallai_fin4_witness`, `SimpleGraph.not_isErdosGallai_fin1_two`.

## References

* Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov, *Extremizing antiregular
  graphs by modifying total $\sigma$-irregularity*, arXiv:2411.01530 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### The Erdős–Gallai predicate and basic properties -/

section ErdosGallaiDef

/-- The prefix Erdős–Gallai bound at index `k`: the sum of the first `k` degrees `d i`
(`i.val < k`) is at most `k * (k - 1) + ∑_{k ≤ i.val} min k (d i)`. -/
def IsErdosGallaiPrefix {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∑ i : Fin n with i.val < k, d i ≤
    k * (k - 1) + ∑ i : Fin n with k ≤ i.val, min k (d i)

/-- Definitional unfolding of `SimpleGraph.IsErdosGallaiPrefix`. -/
theorem isErdosGallaiPrefix_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    IsErdosGallaiPrefix d k ↔
      ∑ i : Fin n with i.val < k, d i ≤
        k * (k - 1) + ∑ i : Fin n with k ≤ i.val, min k (d i) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsErdosGallaiPrefix`. -/
@[simp, grind =]
theorem isErdosGallaiPrefix_iff {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    IsErdosGallaiPrefix d k ↔
      ∑ i : Fin n with i.val < k, d i ≤
        k * (k - 1) + ∑ i : Fin n with k ≤ i.val, min k (d i) :=
  Iff.rfl

/-- A degree sequence `d : Fin n → ℕ` satisfies the Erdős–Gallai criterion if it is antitone
(nonincreasing), has even sum, satisfies `d i < n` for all `i`, and satisfies the prefix
Erdős–Gallai bound for every `1 ≤ k ≤ n`. -/
def IsErdosGallai {n : ℕ} (d : Fin n → ℕ) : Prop :=
  Antitone d ∧ Even (∑ i, d i) ∧ (∀ i, d i < n) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix d k

/-- Definitional unfolding of `SimpleGraph.IsErdosGallai`. -/
theorem isErdosGallai_def {n : ℕ} (d : Fin n → ℕ) :
    IsErdosGallai d ↔
      Antitone d ∧ Even (∑ i, d i) ∧ (∀ i, d i < n) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix d k :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsErdosGallai`. -/
@[simp, grind =]
theorem isErdosGallai_iff {n : ℕ} (d : Fin n → ℕ) :
    IsErdosGallai d ↔
      Antitone d ∧ Even (∑ i, d i) ∧ (∀ i, d i < n) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          ∑ i : Fin n with i.val < k, d i ≤
            k * (k - 1) + ∑ i : Fin n with k ≤ i.val, min k (d i) :=
  Iff.rfl

/-- For `2 ≤ n` and an antitone sequence `d : Fin n → ℕ`, the Erdős–Gallai criterion reduces to
even degree sum together with the prefix bounds `1 ≤ k ≤ n - 1`: the `k = 1` bound already forces
`d 0 ≤ n - 1`, which gives `d i < n` for all `i` and the `k = n` prefix bound automatically. -/
theorem isErdosGallai_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hanti : Antitone d) :
    IsErdosGallai d ↔
      Even (∑ i, d i) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → IsErdosGallaiPrefix d k := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨_, heven, _, hpref⟩
    exact ⟨heven, fun k hk1 hkn ↦ hpref k hk1 (by omega)⟩
  · rintro ⟨heven, hpref⟩
    have hk1 := hpref 1 le_rfl (by omega)
    rw [isErdosGallaiPrefix_iff] at hk1
    have hfilt_lt : (univ.filter fun i : Fin n ↦ i.val < 1) = {0} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]
      omega
    have hfilt_ge : (univ.filter fun i : Fin n ↦ 1 ≤ i.val) = univ.erase 0 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero,
        and_true]
      exact Nat.one_le_iff_ne_zero
    have hlhs : (∑ i : Fin n with i.val < 1, d i) = d 0 := by
      rw [hfilt_lt, sum_singleton]
    have hrhs : ∑ i : Fin n with 1 ≤ i.val, min 1 (d i) ≤ n - 1 := by
      calc
        ∑ i : Fin n with 1 ≤ i.val, min 1 (d i)
            ≤ ∑ _i : Fin n with 1 ≤ _i.val, 1 := sum_le_sum fun i _ ↦ min_le_left _ _
        _ = #(univ.filter fun i : Fin n ↦ 1 ≤ i.val) := by
              rw [sum_const, smul_eq_mul, mul_one]
        _ = n - 1 := by
              rw [hfilt_ge, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hd0 : d 0 ≤ n - 1 := by omega
    have hlt : ∀ i : Fin n, d i < n := fun i ↦ by
      have hi : d i ≤ d 0 := hanti (Fin.zero_le i)
      omega
    refine ⟨hanti, heven, hlt, fun k hk1 hkn ↦ ?_⟩
    by_cases hkle : k ≤ n - 1
    · exact hpref k hk1 hkle
    · have hkeq : k = n := by omega
      rw [hkeq, isErdosGallaiPrefix_iff]
      have hfilt_all : (univ.filter fun i : Fin n ↦ i.val < n) = univ := by
        ext i
        simp
      calc
        ∑ i : Fin n with i.val < n, d i = ∑ i : Fin n, d i := by rw [hfilt_all]
        _ ≤ ∑ _i : Fin n, (n - 1) := sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hlt i)
        _ = n * (n - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ n * (n - 1) + ∑ i : Fin n with n ≤ i.val, min n (d i) := Nat.le_add_right _ _

end ErdosGallaiDef

/-! ### Double counting and necessity -/

section Necessity

private lemma sum_card_inter_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ i ∈ S, #(G.neighborFinset i ∩ Sᶜ) = ∑ j ∈ Sᶜ, #(G.neighborFinset j ∩ S) := by
  have h1 : ∀ i, G.neighborFinset i ∩ Sᶜ = Sᶜ.filter (G.Adj i) := fun i ↦ by
    ext j
    simp [mem_neighborFinset, and_comm]
  have h2 : ∀ j, G.neighborFinset j ∩ S = S.filter (G.Adj j) := fun j ↦ by
    ext i
    simp [mem_neighborFinset, and_comm]
  simp_rw [h1, h2, card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [adj_comm]

/-- Every graphical degree sequence on `Fin n` satisfies the Erdős–Gallai prefix bound for
every `k : ℕ`. -/
theorem IsGraphical.isErdosGallaiPrefix {n : ℕ} {d : Fin n → ℕ}
    (hd : IsGraphical d) (k : ℕ) : IsErdosGallaiPrefix d k := by
  classical
  rcases (isGraphical_iff_exists_degree d).mp hd with ⟨G, _, hG⟩
  rw [isErdosGallaiPrefix_iff]
  let S : Finset (Fin n) := univ.filter fun i ↦ i.val < k
  have hSc : Sᶜ = univ.filter fun i : Fin n ↦ k ≤ i.val := by
    ext i
    simp [S]
  have hScard : #S ≤ k := by
    let f : S → Fin k := fun i ↦ ⟨i.val.val, (mem_filter.mp i.property).2⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hval : (f a).val = (f b).val := congrArg (Fin.val : Fin k → ℕ) hab
      exact Subtype.ext (Fin.ext hval)
    calc
      #S = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective f hinj
      _ = k := Fintype.card_fin k
  have hsplit : ∀ i : Fin n,
      G.degree i = #(G.neighborFinset i ∩ S) + #(G.neighborFinset i ∩ Sᶜ) := fun i ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
    · congr 1
      ext j
      simp only [mem_union, mem_inter, mem_compl]
      tauto
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (mem_compl.mp (mem_inter.mp hj2).2) (mem_inter.mp hj1).2
  have hsum_in : ∑ i ∈ S, #(G.neighborFinset i ∩ S) ≤ k * (k - 1) := by
    have hle : ∀ i ∈ S, #(G.neighborFinset i ∩ S) ≤ k - 1 := fun i hi ↦ by
      have hsub : G.neighborFinset i ∩ S ⊆ S.erase i := fun j hj ↦ by
        rw [mem_inter, mem_neighborFinset] at hj
        exact mem_erase.mpr ⟨hj.1.ne.symm, hj.2⟩
      calc
        #(G.neighborFinset i ∩ S) ≤ #(S.erase i) := card_le_card hsub
        _ = #S - 1 := card_erase_of_mem hi
        _ ≤ k - 1 := Nat.sub_le_sub_right hScard 1
    calc
      ∑ i ∈ S, #(G.neighborFinset i ∩ S) ≤ ∑ _i ∈ S, (k - 1) := sum_le_sum hle
      _ = #S * (k - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hScard
  have hsum_cross :
      ∑ i ∈ S, #(G.neighborFinset i ∩ Sᶜ) ≤ ∑ j ∈ Sᶜ, min k (d j) := by
    rw [sum_card_inter_compl_eq]
    refine sum_le_sum fun j _ ↦ le_min ?_ ?_
    · calc
        #(G.neighborFinset j ∩ S) ≤ #S := card_le_card inter_subset_right
        _ ≤ k := hScard
    · calc
        #(G.neighborFinset j ∩ S) ≤ #(G.neighborFinset j) := card_le_card inter_subset_left
        _ = d j := by rw [card_neighborFinset_eq_degree, ← hG j]
  have hdeg_sum : ∑ i ∈ S, d i = ∑ i ∈ S, G.degree i :=
    sum_congr rfl fun i _ ↦ by rw [← hG i]
  rw [show (univ.filter fun i : Fin n ↦ i.val < k) = S from rfl, ← hSc, hdeg_sum]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  exact Nat.add_le_add hsum_in hsum_cross

/-- Necessity of the Erdős–Gallai criterion: every antitone graphical degree sequence on
`Fin n` satisfies `IsErdosGallai`. -/
theorem IsGraphical.isErdosGallai {n : ℕ} {d : Fin n → ℕ}
    (hd : IsGraphical d) (hanti : Antitone d) : IsErdosGallai d :=
  ⟨hanti, hd.even_sum, fun i ↦ by simpa using hd.lt_card i,
    fun k _ _ ↦ hd.isErdosGallaiPrefix k⟩

end Necessity

/-! ### Edge surgery helper and Tripathi–Venugopalan–West augmentation -/

section EdgeEdit

private def editEdges {V : Type*} (G : SimpleGraph V) (D A : Finset (Sym2 V)) :
    SimpleGraph V :=
  (G \ fromEdgeSet (D : Set (Sym2 V))) ⊔ fromEdgeSet (A : Set (Sym2 V))

private lemma editEdges_adj {V : Type*} (G : SimpleGraph V) (D A : Finset (Sym2 V))
    (hA_diag : ∀ e ∈ A, ¬ e.IsDiag) {x y : V} :
    (editEdges G D A).Adj x y ↔ (G.Adj x y ∧ s(x, y) ∉ D) ∨ s(x, y) ∈ A := by
  simp only [editEdges, sup_adj, sdiff_adj, fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · rintro (⟨hxy, hnot⟩ | ⟨hmem, _⟩)
    · exact Or.inl ⟨hxy, fun hs ↦ hnot ⟨hs, hxy.ne⟩⟩
    · exact Or.inr hmem
  · rintro (⟨hxy, hnot⟩ | hmem)
    · exact Or.inl ⟨hxy, fun h ↦ hnot h.1⟩
    · refine Or.inr ⟨hmem, fun heq ↦ ?_⟩
      subst heq
      exact hA_diag s(x, x) hmem (Sym2.mk_isDiag_iff.mpr rfl)

private lemma degree_editEdges_add_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D A : Finset (Sym2 V))
    (hD : ∀ e ∈ D, e ∈ G.edgeSet) (hA_not : ∀ e ∈ A, e ∉ G.edgeSet)
    (hA_diag : ∀ e ∈ A, ¬ e.IsDiag) [DecidableRel (editEdges G D A).Adj] (x : V) :
    (editEdges G D A).degree x + #(univ.filter fun y ↦ s(x, y) ∈ D) =
      G.degree x + #(univ.filter fun y ↦ s(x, y) ∈ A) := by
  let Dx : Finset V := univ.filter fun y ↦ s(x, y) ∈ D
  let Ax : Finset V := univ.filter fun y ↦ s(x, y) ∈ A
  have hDx_sub : Dx ⊆ G.neighborFinset x := fun y hy ↦ by
    rw [mem_filter] at hy
    rw [mem_neighborFinset]
    exact hD s(x, y) hy.2
  have hdisj : Disjoint (G.neighborFinset x \ Dx) Ax := by
    rw [Finset.disjoint_left]
    intro y hyG hyA
    rw [mem_sdiff, mem_neighborFinset] at hyG
    rw [mem_filter] at hyA
    exact hA_not s(x, y) hyA.2 hyG.1
  have hN : (editEdges G D A).neighborFinset x = (G.neighborFinset x \ Dx) ∪ Ax := by
    ext y
    simp only [mem_neighborFinset, editEdges_adj G D A hA_diag, mem_union, mem_sdiff,
      mem_filter, mem_univ, true_and, Dx, Ax]
  rw [← card_neighborFinset_eq_degree, hN, card_union_of_disjoint hdisj,
    ← card_neighborFinset_eq_degree, ← card_sdiff_add_card_eq_card hDx_sub]
  dsimp only [Dx, Ax]
  omega

private lemma card_filter_sym2_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {a b x : V} (hab : a ≠ b) :
    #(univ.filter fun y : V ↦ s(x, y) = s(a, b)) = if x = a ∨ x = b then 1 else 0 := by
  split_ifs with hx
  · rcases hx with rfl | rfl
    · have hfilt : (univ.filter fun y : V ↦ s(x, y) = s(x, b)) = {b} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Sym2.eq_iff]
        grind
      rw [hfilt, card_singleton]
    · have hfilt : (univ.filter fun y : V ↦ s(x, y) = s(a, x)) = {a} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Sym2.eq_iff]
        grind
      rw [hfilt, card_singleton]
  · have hfilt : (univ.filter fun y : V ↦ s(x, y) = s(a, b)) = ∅ := by
      ext y
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Sym2.eq_iff]
      grind
    rw [hfilt, card_empty]

private lemma card_filter_sym2_pair {V : Type*} [Fintype V] [DecidableEq V]
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (x : V) :
    #(univ.filter fun y : V ↦ s(x, y) ∈ ({e₁, e₂} : Finset (Sym2 V))) =
      #(univ.filter fun y : V ↦ s(x, y) = e₁) +
        #(univ.filter fun y : V ↦ s(x, y) = e₂) := by
  let S₁ : Finset V := univ.filter fun y ↦ s(x, y) = e₁
  let S₂ : Finset V := univ.filter fun y ↦ s(x, y) = e₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [mem_filter] at hy1 hy2
    exact hne (hy1.2.symm.trans hy2.2)
  have hunion : (univ.filter fun y : V ↦ s(x, y) ∈ ({e₁, e₂} : Finset (Sym2 V))) = S₁ ∪ S₂ := by
    ext y
    simp [S₁, S₂]
  rw [hunion, card_union_of_disjoint hdisj]

private lemma card_filter_sym2_empty {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    #(univ.filter fun y : V ↦ s(x, y) ∈ (∅ : Finset (Sym2 V))) = 0 := by
  simp

private lemma card_filter_sym2_mem_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {a b x : V} (hab : a ≠ b) :
    #(univ.filter fun y : V ↦ s(x, y) ∈ ({s(a, b)} : Finset (Sym2 V))) =
      if x = a ∨ x = b then 1 else 0 := by
  simp_rw [mem_singleton]
  exact card_filter_sym2_singleton hab

end EdgeEdit

section ErdosGallaiSufficiency

private def TVWInv {n : ℕ} (d : Fin n → ℕ) (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  r ≤ n ∧
  (∀ i : Fin n, i.val < r → (G.neighborSet i).ncard = d i) ∧
  (∀ i : Fin n, (G.neighborSet i).ncard ≤ d i) ∧
  (∀ i j : Fin n, r < i.val → r < j.val → ¬ G.Adj i j)

private lemma exists_gt_neighbor_not_adj {n : ℕ} {d : Fin n → ℕ}
    (hanti : Antitone d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {r : ℕ} (hr : r < n) (hinv : TVWInv d r G)
    (hdef : G.degree ⟨r, hr⟩ < d ⟨r, hr⟩)
    (hno_b : ∀ x : Fin n, x.val < r → G.Adj x ⟨r, hr⟩)
    {u : Fin n} (hu : u.val < r) :
    ∃ w : Fin n, r < w.val ∧ G.Adj u w ∧ ¬ G.Adj ⟨r, hr⟩ w := by
  let rv : Fin n := ⟨r, hr⟩
  have hdef' : G.degree rv < d rv := hdef
  have hdu_eq : G.degree u = d u := by
    rw [← G.ncard_neighborSet u]
    exact hinv.2.1 u hu
  have hle_d : d rv ≤ d u := hanti (Fin.le_def.mpr (Nat.le_of_lt hu))
  have hlt_deg : G.degree rv < G.degree u := by omega
  have hurv : G.Adj u rv := hno_b u hu
  have hu_mem : u ∈ insert rv (G.neighborFinset rv) :=
    mem_insert_of_mem ((mem_neighborFinset G rv u).mpr hurv.symm)
  have hrv_not : rv ∉ G.neighborFinset rv := G.notMem_neighborFinset_self rv
  have hnot_sub : ¬ (G.neighborFinset u ⊆ insert rv (G.neighborFinset rv)) := by
    intro hsub
    have hsub' : G.neighborFinset u ⊆ (insert rv (G.neighborFinset rv)).erase u :=
      subset_erase.mpr ⟨hsub, G.notMem_neighborFinset_self u⟩
    have hcard := card_le_card hsub'
    rw [card_erase_of_mem hu_mem, card_insert_of_notMem hrv_not] at hcard
    simp only [card_neighborFinset_eq_degree, Nat.add_sub_cancel] at hcard
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨w, hwu, hw_not⟩
  rw [mem_neighborFinset] at hwu
  simp only [mem_insert, mem_neighborFinset, not_or] at hw_not
  have hwr_gt : r < w.val := by
    by_contra hle
    have hlt_or_eq : w.val < r ∨ w.val = r := by omega
    rcases hlt_or_eq with hwlt | hweq
    · exact hw_not.2 (hno_b w hwlt).symm
    · exact hw_not.1 (Fin.ext hweq)
  exact ⟨w, hwr_gt, hwu, hw_not.2⟩

private lemma tvw_aug_step {n : ℕ} {d : Fin n → ℕ} (hd : IsErdosGallai d)
    {r : ℕ} (hr : r < n) {G : SimpleGraph (Fin n)} (hinv : TVWInv d r G)
    (hdef : (G.neighborSet ⟨r, hr⟩).ncard < d ⟨r, hr⟩) :
    ∃ G' : SimpleGraph (Fin n),
      TVWInv d r G' ∧ (G.neighborSet ⟨r, hr⟩).ncard < (G'.neighborSet ⟨r, hr⟩).ncard := by
  classical
  rcases hd with ⟨hanti, heven, _, hpref⟩
  rcases hinv with ⟨hr_le, hdeg_lt_r, hdeg_le, hindep⟩
  let rv : Fin n := ⟨r, hr⟩
  have hrv_val : rv.val = r := rfl
  have hdeg_lt_r' : ∀ i : Fin n, i.val < r → G.degree i = d i := fun i hi ↦ by
    rw [← G.ncard_neighborSet i]
    exact hdeg_lt_r i hi
  have hdeg_le' : ∀ i : Fin n, G.degree i ≤ d i := fun i ↦ by
    rw [← G.ncard_neighborSet i]
    exact hdeg_le i
  have hdef' : G.degree rv < d rv := by
    rw [← G.ncard_neighborSet rv]
    exact hdef
  have hinv_pack : TVWInv d r G := ⟨hr_le, hdeg_lt_r, hdeg_le, hindep⟩
  have finish_edit : ∀ (D A : Finset (Sym2 (Fin n)))
      (hD : ∀ e ∈ D, e ∈ G.edgeSet) (hA_not : ∀ e ∈ A, e ∉ G.edgeSet)
      (hA_diag : ∀ e ∈ A, ¬ e.IsDiag)
      (hA_bd : ∀ a b : Fin n, r < a.val → r < b.val → s(a, b) ∉ A)
      (hdeg_lt_new : ∀ i : Fin n, i.val < r → (editEdges G D A).degree i = G.degree i)
      (hdeg_gt_le : ∀ i : Fin n, r < i.val → (editEdges G D A).degree i ≤ d i)
      (hrv_inc : G.degree rv < (editEdges G D A).degree rv)
      (hrv_le : (editEdges G D A).degree rv ≤ d rv),
      ∃ G' : SimpleGraph (Fin n),
        TVWInv d r G' ∧ (G.neighborSet rv).ncard < (G'.neighborSet rv).ncard := by
    intro D A hD hA_not hA_diag hA_bd hdeg_lt_new hdeg_gt_le hrv_inc hrv_le
    refine ⟨editEdges G D A, ⟨hr_le, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rw [(editEdges G D A).ncard_neighborSet i, hdeg_lt_new i hi, hdeg_lt_r' i hi]
    · intro i
      rw [(editEdges G D A).ncard_neighborSet i]
      rcases lt_trichotomy i.val r with hlt | heq | hgt
      · rw [hdeg_lt_new i hlt]
        exact hdeg_le' i
      · have hirv : i = rv := Fin.ext heq
        subst hirv
        exact hrv_le
      · exact hdeg_gt_le i hgt
    · intro a b ha hb hadj
      rw [editEdges_adj G D A hA_diag] at hadj
      rcases hadj with ⟨hab, _⟩ | hmem
      · exact hindep a b ha hb hab
      · exact hA_bd a b ha hb hmem
    · rw [G.ncard_neighborSet rv, (editEdges G D A).ncard_neighborSet rv]
      exact hrv_inc
  -- Case (a): some `j > r` has `G.degree j < d j` and `¬ G.Adj rv j`
  by_cases ha : ∃ j : Fin n, r < j.val ∧ G.degree j < d j ∧ ¬ G.Adj rv j
  · rcases ha with ⟨j, hjr, hjd, hnadj⟩
    have hrj : rv ≠ j := by rintro rfl; omega
    let D : Finset (Sym2 (Fin n)) := ∅
    let A : Finset (Sym2 (Fin n)) := {s(rv, j)}
    have hD : ∀ e ∈ D, e ∈ G.edgeSet := by simp [D]
    have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
      simp only [A, mem_singleton, forall_eq, mem_edgeSet]
      exact hnadj
    have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
      simp only [A, mem_singleton, forall_eq, Sym2.mk_isDiag_iff]
      exact hrj
    have hdeg_eq := fun x ↦ degree_editEdges_add_card G D A hD hA_not hA_diag x
    have hDcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ D) = 0 := card_filter_sym2_empty
    have hAcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ A) =
        if x = rv ∨ x = j then 1 else 0 := fun x ↦ card_filter_sym2_mem_singleton hrj
    refine finish_edit D A hD hA_not hA_diag ?_ ?_ ?_ ?_ ?_
    · intro a b ha' hb' hmem
      simp only [A, mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
    · intro i hi
      have h1 := hdeg_eq i
      rw [hDcard i, hAcard i] at h1
      have hirv : i ≠ rv := by rintro rfl; omega
      have hij : i ≠ j := by rintro rfl; omega
      simp [hirv, hij] at h1
      omega
    · intro i hi
      have h1 := hdeg_eq i
      rw [hDcard i, hAcard i] at h1
      have hirv : i ≠ rv := by rintro rfl; omega
      have hle := hdeg_le' i
      rcases eq_or_ne i j with rfl | hij
      · simp [hirv] at h1
        omega
      · simp [hirv, hij] at h1
        omega
    · have h1 := hdeg_eq rv
      rw [hDcard rv, hAcard rv] at h1
      simp at h1
      omega
    · have h1 := hdeg_eq rv
      rw [hDcard rv, hAcard rv] at h1
      simp at h1
      omega
  push Not at ha
  -- Case (b): some `u < r` is not adjacent to `rv`
  by_cases hb : ∃ u : Fin n, u.val < r ∧ ¬ G.Adj u rv
  · rcases hb with ⟨u, hur, hnadj_u⟩
    have hdu_eq : G.degree u = d u := hdeg_lt_r' u hur
    have hle_d : d rv ≤ d u := hanti (Fin.le_def.mpr (Nat.le_of_lt hur))
    have hlt_deg : G.degree rv < G.degree u := by omega
    have hnot_sub : ¬ (G.neighborFinset u ⊆ G.neighborFinset rv) := by
      intro hsub
      have hcard := card_le_card hsub
      simp only [card_neighborFinset_eq_degree] at hcard
      omega
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨w, hwu, hwr⟩
    rw [mem_neighborFinset] at hwu hwr
    have huw : u ≠ w := hwu.ne
    have hurv : u ≠ rv := by rintro rfl; omega
    have hwrv : w ≠ rv := fun h ↦ by
      subst h
      exact hnadj_u hwu
    rcases lt_trichotomy w.val r with hwr_lt | hwr_eq | hwr_gt
    · -- Subcase (b2): `w.val < r`
      by_cases hgap2 : G.degree rv + 2 ≤ d rv
      · -- Subcase (b2i): replace `s(u, w)` with `s(u, rv)` and `s(w, rv)`
        let D : Finset (Sym2 (Fin n)) := {s(u, w)}
        let A : Finset (Sym2 (Fin n)) := {s(u, rv), s(w, rv)}
        have hD : ∀ e ∈ D, e ∈ G.edgeSet := by
          simp only [D, mem_singleton, forall_eq, mem_edgeSet]
          exact hwu
        have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
          simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
          exact ⟨hnadj_u, fun h ↦ hwr h.symm⟩
        have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
          simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
            Sym2.mk_isDiag_iff]
          exact ⟨hurv, hwrv⟩
        have hAne : s(u, rv) ≠ s(w, rv) := by
          simp only [ne_eq, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨h1, _⟩)
          · exact huw rfl
          · exact hurv h1
        have hdeg_eq := fun x ↦ degree_editEdges_add_card G D A hD hA_not hA_diag x
        have hDcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ D) =
            if x = u ∨ x = w then 1 else 0 := fun x ↦ card_filter_sym2_mem_singleton huw
        have hAcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ A) =
            (if x = u ∨ x = rv then 1 else 0) + (if x = w ∨ x = rv then 1 else 0) := fun x ↦ by
          rw [card_filter_sym2_pair hAne, card_filter_sym2_singleton hurv,
            card_filter_sym2_singleton hwrv]
        refine finish_edit D A hD hA_not hA_diag ?_ ?_ ?_ ?_ ?_
        · intro a b ha' hb' hmem
          simp only [A, mem_insert, mem_singleton, Sym2.eq_iff] at hmem
          rcases hmem with (⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> omega
        · intro i hi
          have h1 := hdeg_eq i
          rw [hDcard i, hAcard i] at h1
          have hirv : i ≠ rv := by rintro rfl; omega
          rcases eq_or_ne i u with rfl | hiu
          · simp [huw, hurv] at h1
            omega
          · rcases eq_or_ne i w with rfl | hiw
            · simp [huw.symm, hwrv] at h1
              omega
            · simp [hiu, hiw, hirv] at h1
              omega
        · intro i hi
          have h1 := hdeg_eq i
          rw [hDcard i, hAcard i] at h1
          have hiu : i ≠ u := by rintro rfl; omega
          have hiw : i ≠ w := by rintro rfl; omega
          have hirv : i ≠ rv := by rintro rfl; omega
          simp [hiu, hiw, hirv] at h1
          have hle := hdeg_le' i
          omega
        · have h1 := hdeg_eq rv
          rw [hDcard rv, hAcard rv] at h1
          simp [hurv.symm, hwrv.symm] at h1
          omega
        · have h1 := hdeg_eq rv
          rw [hDcard rv, hAcard rv] at h1
          simp [hurv.symm, hwrv.symm] at h1
          omega
      · -- Subcase (b2ii): `G.degree rv + 1 = d rv`; parity gives `k > r` with `G.degree k < d k`
        have hdef_eq : G.degree rv + 1 = d rv := by omega
        have hsum_deg : Even (∑ i : Fin n, G.degree i) := by
          refine ⟨#G.edgeFinset, ?_⟩
          rw [G.sum_degrees_eq_twice_card_edges, two_mul]
        have heven_diff : Even (∑ i : Fin n, (d i - G.degree i)) := by
          have hsum_sub : ∑ i : Fin n, (d i - G.degree i) + ∑ i : Fin n, G.degree i =
              ∑ i : Fin n, d i := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ ↦ ?_
            exact Nat.sub_add_cancel (hdeg_le' i)
          rcases heven with ⟨a, ha_eq⟩
          rcases hsum_deg with ⟨b, hb_eq⟩
          refine ⟨a - b, ?_⟩
          omega
        have hex_k : ∃ k : Fin n, r < k.val ∧ G.degree k < d k := by
          by_contra hno_k
          push Not at hno_k
          have hodd_sum : ∑ i : Fin n, (d i - G.degree i) = 1 := by
            have hr_mem : rv ∈ (univ : Finset (Fin n)) := mem_univ rv
            rw [← add_sum_erase _ _ hr_mem]
            have hrest : ∑ i ∈ univ.erase rv, (d i - G.degree i) = 0 := by
              refine sum_eq_zero fun i hi ↦ ?_
              have hne : i ≠ rv := (mem_erase.mp hi).1
              have hlt_or_gt : i.val < r ∨ r < i.val := by
                have : i.val ≠ r := fun h ↦ hne (Fin.ext h)
                omega
              rcases hlt_or_gt with hilt | higt
              · have hdeq := hdeg_lt_r' i hilt
                omega
              · have hdge := hno_k i higt
                have hdle := hdeg_le' i
                omega
            rw [hrest, add_zero]
            omega
          rw [hodd_sum] at heven_diff
          exact Nat.not_even_one heven_diff
        rcases hex_k with ⟨k, hkr, hkd⟩
        have hrk_adj : G.Adj rv k := ha k hkr hkd
        have hrk : rv ≠ k := hrk_adj.ne
        have huk : u ≠ k := by rintro rfl; omega
        have hwk : w ≠ k := by rintro rfl; omega
        let D : Finset (Sym2 (Fin n)) := {s(u, w), s(rv, k)}
        let A : Finset (Sym2 (Fin n)) := {s(u, rv), s(w, rv)}
        have hDne : s(u, w) ≠ s(rv, k) := by
          simp only [ne_eq, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨_, h2⟩)
          · exact hurv rfl
          · exact hwrv h2
        have hAne : s(u, rv) ≠ s(w, rv) := by
          simp only [ne_eq, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨h1, _⟩)
          · exact huw rfl
          · exact hurv h1
        have hD : ∀ e ∈ D, e ∈ G.edgeSet := by
          simp only [D, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
          exact ⟨hwu, hrk_adj⟩
        have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
          simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
          exact ⟨hnadj_u, fun h ↦ hwr h.symm⟩
        have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
          simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
            Sym2.mk_isDiag_iff]
          exact ⟨hurv, hwrv⟩
        have hdeg_eq := fun x ↦ degree_editEdges_add_card G D A hD hA_not hA_diag x
        have hDcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ D) =
            (if x = u ∨ x = w then 1 else 0) + (if x = rv ∨ x = k then 1 else 0) := fun x ↦ by
          rw [card_filter_sym2_pair hDne, card_filter_sym2_singleton huw,
            card_filter_sym2_singleton hrk]
        have hAcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ A) =
            (if x = u ∨ x = rv then 1 else 0) + (if x = w ∨ x = rv then 1 else 0) := fun x ↦ by
          rw [card_filter_sym2_pair hAne, card_filter_sym2_singleton hurv,
            card_filter_sym2_singleton hwrv]
        refine finish_edit D A hD hA_not hA_diag ?_ ?_ ?_ ?_ ?_
        · intro a b ha' hb' hmem
          simp only [A, mem_insert, mem_singleton, Sym2.eq_iff] at hmem
          rcases hmem with (⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> omega
        · intro i hi
          have h1 := hdeg_eq i
          rw [hDcard i, hAcard i] at h1
          have hirv : i ≠ rv := by rintro rfl; omega
          have hik : i ≠ k := by rintro rfl; omega
          rcases eq_or_ne i u with rfl | hiu
          · simp [huw, hurv, huk] at h1
            omega
          · rcases eq_or_ne i w with rfl | hiw
            · simp [huw.symm, hwrv, hwk] at h1
              omega
            · simp [hiu, hiw, hirv, hik] at h1
              omega
        · intro i hi
          have h1 := hdeg_eq i
          rw [hDcard i, hAcard i] at h1
          have hiu : i ≠ u := by rintro rfl; omega
          have hiw : i ≠ w := by rintro rfl; omega
          have hirv : i ≠ rv := by rintro rfl; omega
          have hle := hdeg_le' i
          rcases eq_or_ne i k with rfl | hik
          · simp [huk.symm, hwk.symm, hrk.symm] at h1
            omega
          · simp [hiu, hiw, hirv, hik] at h1
            omega
        · have h1 := hdeg_eq rv
          rw [hDcard rv, hAcard rv] at h1
          simp [hurv.symm, hwrv.symm, hrk] at h1
          omega
        · have h1 := hdeg_eq rv
          rw [hDcard rv, hAcard rv] at h1
          simp [hurv.symm, hwrv.symm, hrk] at h1
          omega
    · exact absurd (Fin.ext hwr_eq) hwrv
    · -- Subcase (b1): `r < w.val`; replace `s(u, w)` with `s(u, rv)`
      let D : Finset (Sym2 (Fin n)) := {s(u, w)}
      let A : Finset (Sym2 (Fin n)) := {s(u, rv)}
      have hD : ∀ e ∈ D, e ∈ G.edgeSet := by
        simp only [D, mem_singleton, forall_eq, mem_edgeSet]
        exact hwu
      have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
        simp only [A, mem_singleton, forall_eq, mem_edgeSet]
        exact hnadj_u
      have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
        simp only [A, mem_singleton, forall_eq, Sym2.mk_isDiag_iff]
        exact hurv
      have hdeg_eq := fun x ↦ degree_editEdges_add_card G D A hD hA_not hA_diag x
      have hDcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ D) =
          if x = u ∨ x = w then 1 else 0 := fun x ↦ card_filter_sym2_mem_singleton huw
      have hAcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ A) =
          if x = u ∨ x = rv then 1 else 0 := fun x ↦ card_filter_sym2_mem_singleton hurv
      refine finish_edit D A hD hA_not hA_diag ?_ ?_ ?_ ?_ ?_
      · intro a b ha' hb' hmem
        simp only [A, mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
      · intro i hi
        have h1 := hdeg_eq i
        rw [hDcard i, hAcard i] at h1
        have hiw : i ≠ w := by rintro rfl; omega
        have hirv : i ≠ rv := by rintro rfl; omega
        rcases eq_or_ne i u with rfl | hiu
        · simp [huw, hurv] at h1
          omega
        · simp [hiu, hiw, hirv] at h1
          omega
      · intro i hi
        have h1 := hdeg_eq i
        rw [hDcard i, hAcard i] at h1
        have hiu : i ≠ u := by rintro rfl; omega
        have hirv : i ≠ rv := by rintro rfl; omega
        have hle := hdeg_le' i
        rcases eq_or_ne i w with rfl | hiw
        · simp [huw.symm, hwrv] at h1
          omega
        · simp [hiu, hiw, hirv] at h1
          omega
      · have h1 := hdeg_eq rv
        rw [hDcard rv, hAcard rv] at h1
        simp [hurv.symm, hwrv.symm] at h1
        omega
      · have h1 := hdeg_eq rv
        rw [hDcard rv, hAcard rv] at h1
        simp [hurv.symm, hwrv.symm] at h1
        omega
  push Not at hb
  -- Case (c): all `u < r` are adjacent to `rv`, and some `u, v < r` are distinct and non-adjacent
  by_cases hc : ∃ u v : Fin n, u.val < r ∧ v.val < r ∧ u ≠ v ∧ ¬ G.Adj u v
  · rcases hc with ⟨u, v, hur, hvr, huv, hnadj_uv⟩
    obtain ⟨w, hwr, huw, hnrw⟩ := exists_gt_neighbor_not_adj hanti G hr hinv_pack hdef' hb hur
    obtain ⟨z, hzr, hvz, hnrz⟩ := exists_gt_neighbor_not_adj hanti G hr hinv_pack hdef' hb hvr
    have huw_ne : u ≠ w := huw.ne
    have hvz_ne : v ≠ z := hvz.ne
    have hurv : u ≠ rv := by rintro rfl; omega
    have hvrv : v ≠ rv := by rintro rfl; omega
    have hwrv : w ≠ rv := by rintro rfl; omega
    have hzrv : z ≠ rv := by rintro rfl; omega
    have huz : u ≠ z := by rintro rfl; omega
    have hvw : v ≠ w := by rintro rfl; omega
    have hDne : s(u, w) ≠ s(v, z) := by
      simp only [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact huv rfl
      · exact huz rfl
    have hAne : s(u, v) ≠ s(rv, w) := by
      simp only [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hurv rfl
      · exact hvrv rfl
    let D : Finset (Sym2 (Fin n)) := {s(u, w), s(v, z)}
    let A : Finset (Sym2 (Fin n)) := {s(u, v), s(rv, w)}
    have hD : ∀ e ∈ D, e ∈ G.edgeSet := by
      simp only [D, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
      exact ⟨huw, hvz⟩
    have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
      simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
      exact ⟨hnadj_uv, hnrw⟩
    have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
      simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff]
      exact ⟨huv, hwrv.symm⟩
    have hdeg_eq := fun x ↦ degree_editEdges_add_card G D A hD hA_not hA_diag x
    have hDcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ D) =
        (if x = u ∨ x = w then 1 else 0) + (if x = v ∨ x = z then 1 else 0) := fun x ↦ by
      rw [card_filter_sym2_pair hDne, card_filter_sym2_singleton huw_ne,
        card_filter_sym2_singleton hvz_ne]
    have hAcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ A) =
        (if x = u ∨ x = v then 1 else 0) + (if x = rv ∨ x = w then 1 else 0) := fun x ↦ by
      rw [card_filter_sym2_pair hAne, card_filter_sym2_singleton huv,
        card_filter_sym2_singleton hwrv.symm]
    refine finish_edit D A hD hA_not hA_diag ?_ ?_ ?_ ?_ ?_
    · intro a b ha' hb' hmem
      simp only [A, mem_insert, mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with (⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> omega
    · intro i hi
      have h1 := hdeg_eq i
      rw [hDcard i, hAcard i] at h1
      have hiw : i ≠ w := by rintro rfl; omega
      have hiz : i ≠ z := by rintro rfl; omega
      have hirv : i ≠ rv := by rintro rfl; omega
      rcases eq_or_ne i u with rfl | hiu
      · simp [huw_ne, huv, huz, hurv] at h1
        omega
      · rcases eq_or_ne i v with rfl | hiv
        · simp [huv.symm, hvw, hvz_ne, hvrv] at h1
          omega
        · simp [hiu, hiv, hiw, hiz, hirv] at h1
          omega
    · intro i hi
      have h1 := hdeg_eq i
      rw [hDcard i, hAcard i] at h1
      have hiu : i ≠ u := by rintro rfl; omega
      have hiv : i ≠ v := by rintro rfl; omega
      have hirv : i ≠ rv := by rintro rfl; omega
      simp [hiu, hiv, hirv] at h1
      have hle := hdeg_le' i
      split_ifs at h1 <;> omega
    · have h1 := hdeg_eq rv
      rw [hDcard rv, hAcard rv] at h1
      simp [hurv.symm, hwrv.symm, hvrv.symm, hzrv.symm] at h1
      omega
    · have h1 := hdeg_eq rv
      rw [hDcard rv, hAcard rv] at h1
      simp [hurv.symm, hwrv.symm, hvrv.symm, hzrv.symm] at h1
      omega
  push Not at hc
  -- Case (d): `{0, ..., r}` induces `K_{r+1}`; apply Erdős–Gallai prefix bound at `r + 1`
  let S : Finset (Fin n) := univ.filter fun i ↦ i.val < r + 1
  have hSc : Sᶜ = univ.filter fun i : Fin n ↦ r + 1 ≤ i.val := by
    ext i
    simp [S]
  have hScard : #S = r + 1 := by
    let e : S ≃ Fin (r + 1) :=
      { toFun := fun i ↦ ⟨i.val.val, (mem_filter.mp i.property).2⟩
        invFun := fun j ↦ ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_fin]
  have hK : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j := by
    intro i hi j hj hij
    rw [mem_filter] at hi hj
    have hi_le : i.val ≤ r := by omega
    have hj_le : j.val ≤ r := by omega
    rcases lt_or_eq_of_le hi_le with hilt | hieq <;>
      rcases lt_or_eq_of_le hj_le with hjlt | hjeq
    · exact hc i j hilt hjlt hij
    · have hjrv : j = rv := Fin.ext hjeq
      rw [hjrv]
      exact hb i hilt
    · have hirv : i = rv := Fin.ext hieq
      rw [hirv]
      exact (hb j hjlt).symm
    · exact absurd (Fin.ext (hieq.trans hjeq.symm)) hij
  have hN_gt_sub : ∀ j : Fin n, r < j.val → G.neighborFinset j ⊆ S := fun j hj w hw ↦ by
    rw [mem_neighborFinset] at hw
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra hle
    exact hindep j w hj (by omega) hw
  have hdeg_gt_le_min : ∀ j : Fin n, r < j.val → G.degree j ≤ min (r + 1) (d j) := fun j hj ↦ by
    refine le_min ?_ (hdeg_le' j)
    calc
      G.degree j = #(G.neighborFinset j) := (card_neighborFinset_eq_degree _ _).symm
      _ ≤ #S := card_le_card (hN_gt_sub j hj)
      _ = r + 1 := hScard
  have hsum_G :
      ∑ i ∈ S, G.degree i = (r + 1) * r + ∑ j ∈ Sᶜ, G.degree j := by
    have hsplit : ∀ i ∈ S, G.degree i = r + #(G.neighborFinset i ∩ Sᶜ) := fun i hi ↦ by
      have hsub_in : G.neighborFinset i ∩ S = S.erase i := by
        ext w
        simp only [mem_inter, mem_neighborFinset, mem_erase, ne_eq]
        constructor
        · rintro ⟨hiw, hwS⟩
          exact ⟨hiw.ne.symm, hwS⟩
        · rintro ⟨hwi, hwS⟩
          exact ⟨hK i hi w hwS (Ne.symm hwi), hwS⟩
      have hpart : G.degree i = #(G.neighborFinset i ∩ S) + #(G.neighborFinset i ∩ Sᶜ) := by
        rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
        · congr 1
          ext w
          simp only [mem_union, mem_inter, mem_compl]
          tauto
        · exact Finset.disjoint_left.mpr fun w hw1 hw2 ↦
            (mem_compl.mp (mem_inter.mp hw2).2) (mem_inter.mp hw1).2
      rw [hpart, hsub_in, card_erase_of_mem hi, hScard, Nat.add_sub_cancel]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, hScard, smul_eq_mul,
      sum_card_inter_compl_eq]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hSc, mem_filter] at hj
    have hsub : G.neighborFinset j ∩ S = G.neighborFinset j :=
      inter_eq_left.mpr (hN_gt_sub j (by omega))
    rw [hsub, card_neighborFinset_eq_degree]
  have hex_k : ∃ k : Fin n, r < k.val ∧ G.Adj rv k ∧ G.degree k < min (r + 1) (d k) := by
    by_contra hno_k
    push Not at hno_k
    have hmin_eq : ∀ j ∈ Sᶜ, min (r + 1) (d j) = G.degree j := fun j hj ↦ by
      rw [hSc, mem_filter] at hj
      have hjr : r < j.val := by omega
      have hle := hdeg_gt_le_min j hjr
      by_cases hadj : G.Adj rv j
      · have hge := hno_k j hjr hadj
        omega
      · have hno_lt : ¬ G.degree j < d j := fun hlt ↦ hadj (ha j hjr hlt)
        have hd_eq : G.degree j = d j := by
          have := hdeg_le' j
          omega
        have hsub_er : G.neighborFinset j ⊆ S.erase rv := fun w hw ↦ by
          refine mem_erase.mpr ⟨?_, hN_gt_sub j hjr hw⟩
          rintro rfl
          exact hadj ((mem_neighborFinset G j rv).mp hw).symm
        have hrv_mem : rv ∈ S := mem_filter.mpr ⟨mem_univ _, by change r < r + 1; omega⟩
        have hcard_er : G.degree j ≤ r := by
          calc
            G.degree j = #(G.neighborFinset j) := (card_neighborFinset_eq_degree _ _).symm
            _ ≤ #(S.erase rv) := card_le_card hsub_er
            _ = #S - 1 := card_erase_of_mem hrv_mem
            _ = r := by rw [hScard]; omega
        omega
    have hEG := hpref (r + 1) (by omega) (by omega)
    rw [isErdosGallaiPrefix_iff] at hEG
    have hS_eq : (univ.filter fun i : Fin n ↦ i.val < r + 1) = S := rfl
    have hSc_eq : (univ.filter fun i : Fin n ↦ r + 1 ≤ i.val) = Sᶜ := hSc.symm
    rw [hS_eq, hSc_eq, Nat.add_sub_cancel] at hEG
    have hsum_min : ∑ j ∈ Sᶜ, min (r + 1) (d j) = ∑ j ∈ Sᶜ, G.degree j :=
      sum_congr rfl hmin_eq
    have hlt_sum : ∑ i ∈ S, G.degree i < ∑ i ∈ S, d i := by
      refine sum_lt_sum (fun i _ ↦ hdeg_le' i) ⟨rv, ?_, hdef'⟩
      exact mem_filter.mpr ⟨mem_univ _, by change r < r + 1; omega⟩
    omega
  rcases hex_k with ⟨k, hkr, hrk_adj, hk_lt_min⟩
  have hkr1 : G.degree k < r + 1 := lt_of_lt_of_le hk_lt_min (min_le_left _ _)
  have hkd : G.degree k < d k := lt_of_lt_of_le hk_lt_min (min_le_right _ _)
  have hnot_sub_S : ¬ (S ⊆ G.neighborFinset k) := by
    intro hsub
    have hcard := card_le_card hsub
    rw [card_neighborFinset_eq_degree, hScard] at hcard
    omega
  rw [Finset.not_subset] at hnot_sub_S
  rcases hnot_sub_S with ⟨u, huS, hu_notN⟩
  rw [mem_filter] at huS
  rw [mem_neighborFinset] at hu_notN
  have hnadj_uk : ¬ G.Adj u k := fun h ↦ hu_notN h.symm
  have hurv : u ≠ rv := by
    rintro rfl
    exact hnadj_uk hrk_adj
  have hur : u.val < r := by
    have : u.val ≠ r := fun h ↦ hurv (Fin.ext h)
    omega
  obtain ⟨w, hwr, huw, hnrw⟩ := exists_gt_neighbor_not_adj hanti G hr hinv_pack hdef' hb hur
  have huw_ne : u ≠ w := huw.ne
  have huk_ne : u ≠ k := by rintro rfl; omega
  have hwrv : w ≠ rv := by rintro rfl; omega
  have hwk : w ≠ k := by
    rintro rfl
    exact hnadj_uk huw
  have hAne : s(u, k) ≠ s(rv, w) := by
    simp only [ne_eq, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨heq, _⟩)
    · exact hurv rfl
    · exact huw_ne heq
  let D : Finset (Sym2 (Fin n)) := {s(u, w)}
  let A : Finset (Sym2 (Fin n)) := {s(u, k), s(rv, w)}
  have hD : ∀ e ∈ D, e ∈ G.edgeSet := by
    simp only [D, mem_singleton, forall_eq, mem_edgeSet]
    exact huw
  have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
    simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
    exact ⟨hnadj_uk, hnrw⟩
  have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
    simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff]
    exact ⟨huk_ne, hwrv.symm⟩
  have hdeg_eq := fun x ↦ degree_editEdges_add_card G D A hD hA_not hA_diag x
  have hDcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ D) =
      if x = u ∨ x = w then 1 else 0 := fun x ↦ card_filter_sym2_mem_singleton huw_ne
  have hAcard : ∀ x, #(univ.filter fun y ↦ s(x, y) ∈ A) =
      (if x = u ∨ x = k then 1 else 0) + (if x = rv ∨ x = w then 1 else 0) := fun x ↦ by
    rw [card_filter_sym2_pair hAne, card_filter_sym2_singleton huk_ne,
      card_filter_sym2_singleton hwrv.symm]
  refine finish_edit D A hD hA_not hA_diag ?_ ?_ ?_ ?_ ?_
  · intro a b ha' hb' hmem
    simp only [A, mem_insert, mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with (⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> omega
  · intro i hi
    have h1 := hdeg_eq i
    rw [hDcard i, hAcard i] at h1
    have hiw : i ≠ w := by rintro rfl; omega
    have hik : i ≠ k := by rintro rfl; omega
    have hirv : i ≠ rv := by rintro rfl; omega
    rcases eq_or_ne i u with rfl | hiu
    · simp [huw_ne, huk_ne, hurv] at h1
      omega
    · simp [hiu, hiw, hik, hirv] at h1
      omega
  · intro i hi
    have h1 := hdeg_eq i
    rw [hDcard i, hAcard i] at h1
    have hiu : i ≠ u := by rintro rfl; omega
    have hirv : i ≠ rv := by rintro rfl; omega
    have hle := hdeg_le' i
    rcases eq_or_ne i w with rfl | hiw
    · simp [huw_ne.symm, hwk, hwrv] at h1
      omega
    · rcases eq_or_ne i k with rfl | hik
      · simp [huk_ne.symm, hwk.symm, hrk_adj.ne.symm] at h1
        omega
      · simp [hiu, hiw, hik, hirv] at h1
        omega
  · have h1 := hdeg_eq rv
    rw [hDcard rv, hAcard rv] at h1
    simp [hurv.symm, hwrv.symm, hrk_adj.ne] at h1
    omega
  · have h1 := hdeg_eq rv
    rw [hDcard rv, hAcard rv] at h1
    simp [hurv.symm, hwrv.symm, hrk_adj.ne] at h1
    omega

private lemma tvw_fill_vertex {n : ℕ} {d : Fin n → ℕ} (hd : IsErdosGallai d)
    {r : ℕ} (hr : r < n) :
    ∀ (m : ℕ) (G : SimpleGraph (Fin n)),
      TVWInv d r G → d ⟨r, hr⟩ - (G.neighborSet ⟨r, hr⟩).ncard ≤ m →
      ∃ G' : SimpleGraph (Fin n), TVWInv d (r + 1) G' := by
  intro m
  induction m with
  | zero =>
    intro G hinv hle
    have heq : (G.neighborSet ⟨r, hr⟩).ncard = d ⟨r, hr⟩ := by
      have h1 := hinv.2.2.1 ⟨r, hr⟩
      omega
    refine ⟨G, hr, fun i hi ↦ ?_, hinv.2.2.1, fun i j hi hj ↦ hinv.2.2.2 i j (by omega) (by omega)⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
    · exact hinv.2.1 i hilt
    · have : i = ⟨r, hr⟩ := Fin.ext hieq
      subst this
      exact heq
  | succ m ih =>
    intro G hinv hle
    by_cases heq : (G.neighborSet ⟨r, hr⟩).ncard = d ⟨r, hr⟩
    · refine ⟨G, hr, fun i hi ↦ ?_, hinv.2.2.1, fun i j hi hj ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
        · exact hinv.2.1 i hilt
        · have : i = ⟨r, hr⟩ := Fin.ext hieq
          subst this
          exact heq
      · exact hinv.2.2.2 i j (by omega) (by omega)
    · have hdef : (G.neighborSet ⟨r, hr⟩).ncard < d ⟨r, hr⟩ := by
        have h1 := hinv.2.2.1 ⟨r, hr⟩
        omega
      obtain ⟨G', hinv', hlt'⟩ := tvw_aug_step hd hr hinv hdef
      exact ih G' hinv' (by omega)

private lemma tvw_run_to_end {n : ℕ} {d : Fin n → ℕ} (hd : IsErdosGallai d) :
    ∀ (rem r : ℕ), r + rem = n → ∀ (G : SimpleGraph (Fin n)),
      TVWInv d r G → ∃ G' : SimpleGraph (Fin n), TVWInv d n G' := by
  intro rem
  induction rem with
  | zero =>
    intro r hr G hinv
    have hrn : r = n := by omega
    subst hrn
    exact ⟨G, hinv⟩
  | succ rem ih =>
    intro r hr G hinv
    have hr_lt : r < n := by omega
    obtain ⟨G', hinv'⟩ := tvw_fill_vertex hd hr_lt (d ⟨r, hr_lt⟩) G hinv (Nat.sub_le _ _)
    exact ih (r + 1) (by omega) G' hinv'

/-- **Erdős–Gallai Theorem**: a nonincreasing (antitone) sequence `d : Fin n → ℕ` is graphical if
and only if it satisfies the Erdős–Gallai criterion `IsErdosGallai d`. -/
theorem isErdosGallai_iff_isGraphical {n : ℕ} {d : Fin n → ℕ} (hanti : Antitone d) :
    IsErdosGallai d ↔ IsGraphical d := by
  refine ⟨fun hd ↦ ?_, fun hg ↦ hg.isErdosGallai hanti⟩
  have hinv0 : TVWInv d 0 (⊥ : SimpleGraph (Fin n)) := by
    refine ⟨Nat.zero_le n, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i ↦ ?_, fun _ _ _ _ h ↦ h⟩
    simp
  obtain ⟨G, hinv⟩ := tvw_run_to_end hd n 0 (zero_add n) ⊥ hinv0
  exact ⟨G, fun i ↦ hinv.2.1 i i.isLt⟩

end ErdosGallaiSufficiency

/-! ### Connected realizations of graphical sequences -/

section ConnectedRealization

/-- Every positive graphical degree sequence `d : Fin n → ℕ` (`1 ≤ n`, `1 ≤ d i` for all `i`)
with degree sum at least `2 * (n - 1)` is realized by a connected simple graph on `Fin n`. -/
theorem exists_connected_of_isGraphical {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : IsGraphical d) (hpos : ∀ i, 1 ≤ d i) (hsum : 2 * (n - 1) ≤ ∑ i, d i) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∀ i, (G.neighborSet i).ncard = d i := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Finset (SimpleGraph (Fin n)) := univ.filter fun G ↦ ∀ i, G.degree i = d i
  have hS_ne : S.Nonempty := by
    rcases hd with ⟨G₀, hG₀⟩
    refine ⟨G₀, mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩⟩
    rw [← G₀.ncard_neighborSet i, hG₀ i]
  obtain ⟨G, hGmem, hGmin⟩ := exists_min_image S (fun G ↦ Fintype.card G.ConnectedComponent) hS_ne
  rw [mem_filter] at hGmem
  have hGdeg : ∀ i, G.degree i = d i := hGmem.2
  have hGncard : ∀ i, (G.neighborSet i).ncard = d i := fun i ↦ by
    rw [G.ncard_neighborSet i, hGdeg i]
  by_cases hc : Fintype.card G.ConnectedComponent ≤ 1
  · have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hc
    refine ⟨G, ⟨fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩, hGncard⟩
  · exfalso
    have hc2 : 2 ≤ Fintype.card G.ConnectedComponent := by omega
    have hc_le_n : Fintype.card G.ConnectedComponent ≤ n := by
      simpa using Fintype.card_le_of_surjective G.connectedComponentMk Quot.mk_surjective
    have hn2 : 2 ≤ n := le_trans hc2 hc_le_n
    have hnot_acyc : ¬ G.IsAcyclic := by
      intro hacyc
      have hcard_eq := hacyc.ncard_edgeSet_add_card_connectedComponent
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_eq
      have hsum_deg : ∑ i, d i = 2 * G.edgeSet.ncard := by
        calc
          ∑ i, d i = ∑ i, G.degree i := sum_congr rfl fun i _ ↦ (hGdeg i).symm
          _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
          _ = 2 * G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
      omega
    rw [isAcyclic_iff_forall_adj_isBridge] at hnot_acyc
    push Not at hnot_acyc
    rcases hnot_acyc with ⟨u, v, huv_adj, huv_not_bridge⟩
    have hcomp_nontriv : Nontrivial G.ConnectedComponent :=
      Fintype.one_lt_card_iff_nontrivial.mp hc2
    obtain ⟨C₂, hC₂⟩ := exists_ne (G.connectedComponentMk u)
    obtain ⟨x, hxC₂⟩ := C₂.exists_rep
    have hnot_reach_ux : ¬ G.Reachable u x := by
      intro hreach
      rw [← hxC₂] at hC₂
      exact hC₂ (ConnectedComponent.sound hreach).symm
    have hnot_reach_vx : ¬ G.Reachable v x := fun hreach ↦
      hnot_reach_ux (huv_adj.reachable.trans hreach)
    have hdx_pos : 0 < #(G.neighborFinset x) := by
      rw [card_neighborFinset_eq_degree, hGdeg x]
      exact hpos x
    obtain ⟨y, hyx⟩ := Finset.card_pos.mp hdx_pos
    rw [mem_neighborFinset] at hyx
    have hnot_reach_uy : ¬ G.Reachable u y := fun hreach ↦
      hnot_reach_ux (hreach.trans hyx.symm.reachable)
    have hnot_reach_vy : ¬ G.Reachable v y := fun hreach ↦
      hnot_reach_vx (hreach.trans hyx.symm.reachable)
    have huv_ne : u ≠ v := huv_adj.ne
    have hxy_ne : x ≠ y := hyx.ne
    have hux_ne : u ≠ x := fun h ↦ hnot_reach_ux (h ▸ Reachable.refl u)
    have huy_ne : u ≠ y := fun h ↦ hnot_reach_uy (h ▸ Reachable.refl u)
    have hvx_ne : v ≠ x := fun h ↦ hnot_reach_vx (h ▸ Reachable.refl v)
    have hvy_ne : v ≠ y := fun h ↦ hnot_reach_vy (h ▸ Reachable.refl v)
    have hnadj_ux : ¬ G.Adj u x := fun h ↦ hnot_reach_ux h.reachable
    have hnadj_vy : ¬ G.Adj v y := fun h ↦ hnot_reach_vy h.reachable
    let D : Finset (Sym2 (Fin n)) := {s(u, v), s(x, y)}
    let A : Finset (Sym2 (Fin n)) := {s(u, x), s(v, y)}
    let G' : SimpleGraph (Fin n) := editEdges G D A
    have hDne : s(u, v) ≠ s(x, y) := by
      simp only [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hux_ne rfl
      · exact huy_ne rfl
    have hAne : s(u, x) ≠ s(v, y) := by
      simp only [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact huv_ne rfl
      · exact huy_ne rfl
    have hD : ∀ e ∈ D, e ∈ G.edgeSet := by
      simp only [D, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
      exact ⟨huv_adj, hyx⟩
    have hA_not : ∀ e ∈ A, e ∉ G.edgeSet := by
      simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_edgeSet]
      exact ⟨hnadj_ux, hnadj_vy⟩
    have hA_diag : ∀ e ∈ A, ¬ e.IsDiag := by
      simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff]
      exact ⟨hux_ne, hvy_ne⟩
    have hG'mem : G' ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩
      have hdeg_eq := degree_editEdges_add_card G D A hD hA_not hA_diag i
      have hDcard : #(univ.filter fun w ↦ s(i, w) ∈ D) =
          (if i = u ∨ i = v then 1 else 0) + (if i = x ∨ i = y then 1 else 0) := by
        rw [card_filter_sym2_pair hDne, card_filter_sym2_singleton huv_ne,
          card_filter_sym2_singleton hxy_ne]
      have hAcard : #(univ.filter fun w ↦ s(i, w) ∈ A) =
          (if i = u ∨ i = x then 1 else 0) + (if i = v ∨ i = y then 1 else 0) := by
        rw [card_filter_sym2_pair hAne, card_filter_sym2_singleton hux_ne,
          card_filter_sym2_singleton hvy_ne]
      rw [hDcard, hAcard] at hdeg_eq
      rw [← hGdeg i]
      rcases eq_or_ne i u with rfl | hiu
      · simp [huv_ne, hux_ne, huy_ne] at hdeg_eq
        omega
      · rcases eq_or_ne i v with rfl | hiv
        · simp [huv_ne.symm, hvx_ne, hvy_ne] at hdeg_eq
          omega
        · rcases eq_or_ne i x with rfl | hix
          · simp [hux_ne.symm, hvx_ne.symm, hxy_ne] at hdeg_eq
            omega
          · rcases eq_or_ne i y with rfl | hiy
            · simp [huy_ne.symm, hvy_ne.symm, hxy_ne.symm] at hdeg_eq
              omega
            · simp [hiu, hiv, hix, hiy] at hdeg_eq
              omega
    have hreach_uv' : G'.Reachable u v := by
      obtain ⟨p, hp⟩ :=
        reachable_deleteEdges_iff_exists_walk.mp (isBridge_iff.not_left.mp huv_not_bridge)
      refine ⟨p.transfer G' fun e he ↦ ?_⟩
      have heG : e ∈ G.edgeSet := p.edges_subset_edgeSet he
      have he_ne_uv : e ≠ s(u, v) := fun h ↦ hp (h ▸ he)
      have he_ne_xy : e ≠ s(x, y) := by
        rintro rfl
        have hmem_supp : x ∈ p.support := p.fst_mem_support_of_mem_edges he
        exact hnot_reach_ux ⟨p.takeUntil x hmem_supp⟩
      induction e with
      | mk a b =>
        rw [mem_edgeSet] at heG ⊢
        rw [editEdges_adj G D A hA_diag]
        exact Or.inl ⟨heG, by simp [D, he_ne_uv, he_ne_xy]⟩
    have hreach_ux' : G'.Reachable u x := by
      refine Adj.reachable ?_
      rw [editEdges_adj G D A hA_diag]
      exact Or.inr (by simp [A])
    have hreach_vy' : G'.Reachable v y := by
      refine Adj.reachable ?_
      rw [editEdges_adj G D A hA_diag]
      exact Or.inr (by simp [A])
    have hreach_xy' : G'.Reachable x y :=
      hreach_ux'.symm.trans (hreach_uv'.trans hreach_vy')
    have hreach_mono : ∀ ⦃a b : Fin n⦄, G.Reachable a b → G'.Reachable a b := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact Reachable.refl _
      | @cons a c b hac _ ih =>
        have hac' : G'.Reachable a c := by
          by_cases h1 : s(a, c) = s(u, v)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach_uv'
            · exact hreach_uv'.symm
          · by_cases h2 : s(a, c) = s(x, y)
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hreach_xy'
              · exact hreach_xy'.symm
            · refine Adj.reachable ?_
              rw [editEdges_adj G D A hA_diag]
              exact Or.inl ⟨hac, by simp [D, h1, h2]⟩
        exact hac'.trans ih
    let f : G.ConnectedComponent → G'.ConnectedComponent :=
      Quot.lift G'.connectedComponentMk fun _ _ hab ↦ ConnectedComponent.eq.mpr (hreach_mono hab)
    have hfx : f (G.connectedComponentMk x) = f (G.connectedComponentMk u) :=
      ConnectedComponent.eq.mpr hreach_ux'.symm
    have hne_comp : G.connectedComponentMk x ≠ G.connectedComponentMk u := fun h ↦
      hnot_reach_ux (ConnectedComponent.exact h).symm
    have hsub_img : (univ : Finset G'.ConnectedComponent) ⊆
        (univ.erase (G.connectedComponentMk u)).image f := by
      intro C' _
      obtain ⟨w, hw_rep⟩ := C'.exists_rep
      have hw_eq : C' = G'.connectedComponentMk w := hw_rep.symm
      rw [hw_eq, mem_image]
      by_cases hw : G.connectedComponentMk w = G.connectedComponentMk u
      · refine ⟨G.connectedComponentMk x, mem_erase.mpr ⟨hne_comp, mem_univ _⟩, ?_⟩
        calc
          f (G.connectedComponentMk x) = f (G.connectedComponentMk u) := hfx
          _ = f (G.connectedComponentMk w) := by rw [hw]
          _ = G'.connectedComponentMk w := rfl
      · exact ⟨G.connectedComponentMk w, mem_erase.mpr ⟨hw, mem_univ _⟩, rfl⟩
    have hcard_lt : Fintype.card G'.ConnectedComponent < Fintype.card G.ConnectedComponent := by
      calc
        Fintype.card G'.ConnectedComponent = #(univ : Finset G'.ConnectedComponent) :=
          (card_univ).symm
        _ ≤ #((univ.erase (G.connectedComponentMk u)).image f) := card_le_card hsub_img
        _ ≤ #(univ.erase (G.connectedComponentMk u)) := card_image_le
        _ < #(univ : Finset G.ConnectedComponent) := card_erase_lt_of_mem (mem_univ _)
        _ = Fintype.card G.ConnectedComponent := card_univ
    have hmin_le := hGmin G' hG'mem
    omega

/-- Degree-function variant of `exists_connected_of_isGraphical`: every positive graphical
degree sequence `d : Fin n → ℕ` (`1 ≤ n`, `1 ≤ d i`) with `2 * (n - 1) ≤ ∑ i, d i` admits a
connected simple graph `G` with a decidable adjacency relation satisfying `G.degree i = d i` for
all `i`. -/
theorem exists_connected_degree_of_isGraphical {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : IsGraphical d) (hpos : ∀ i, 1 ≤ d i) (hsum : 2 * (n - 1) ≤ ∑ i, d i) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ ∀ i, G.degree i = d i := by
  classical
  obtain ⟨G, hconn, hG⟩ := exists_connected_of_isGraphical hn hd hpos hsum
  refine ⟨G, inferInstance, hconn, fun i ↦ ?_⟩
  rw [← G.ncard_neighborSet i, hG i]

end ConnectedRealization

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Positive witness on `Fin 5`: the non-regular sequence `(3, 3, 2, 2, 2)` satisfies the
Erdős–Gallai criterion, is graphical, and admits a connected simple graph realization. -/
theorem isErdosGallai_fin5_witness :
    Nontrivial (Fin 5) ∧
      IsErdosGallai ![3, 3, 2, 2, 2] ∧
      IsGraphical ![3, 3, 2, 2, 2] ∧
      ∃ G : SimpleGraph (Fin 5), G.Connected ∧
        ∀ i, (G.neighborSet i).ncard = ![3, 3, 2, 2, 2] i := by
  let d : Fin 5 → ℕ := ![3, 3, 2, 2, 2]
  have hanti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have heven : Even (∑ i, d i) := by
    have hsum : ∑ i, d i = 12 := by decide
    rw [hsum]
    exact ⟨6, rfl⟩
  have hlt : ∀ i, d i < 5 := by
    intro i
    fin_cases i <;> decide
  have hpref : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → IsErdosGallaiPrefix d k := by
    intro k hk1 hk5
    rw [isErdosGallaiPrefix_iff]
    interval_cases k <;> decide
  have hEG : IsErdosGallai d := ⟨hanti, heven, hlt, hpref⟩
  have hg : IsGraphical d := (isErdosGallai_iff_isGraphical hanti).mp hEG
  have hpos : ∀ i, 1 ≤ d i := by
    intro i
    fin_cases i <;> decide
  have hsum : 2 * (5 - 1) ≤ ∑ i, d i := by decide
  exact ⟨inferInstance, hEG, hg, exists_connected_of_isGraphical (by omega) hg hpos hsum⟩

/-- Negative witness on `Fin 4`: the even-sum antitone sequence `(3, 3, 2, 0)` violates the
`k = 2` Erdős–Gallai prefix bound (`6 ≰ 2 + 2 + 0 = 4`) and is neither Erdős–Gallai nor
graphical. -/
theorem not_isErdosGallai_fin4_witness :
    Nontrivial (Fin 4) ∧
      ¬ IsErdosGallai ![3, 3, 2, 0] ∧
      ¬ IsGraphical ![3, 3, 2, 0] := by
  let d : Fin 4 → ℕ := ![3, 3, 2, 0]
  have hanti : Antitone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hnot_pref : ¬ IsErdosGallaiPrefix d 2 := by
    rw [isErdosGallaiPrefix_iff]
    decide
  have hnot_EG : ¬ IsErdosGallai d := fun h ↦ hnot_pref (h.2.2.2 2 (by omega) (by omega))
  have hnot_g : ¬ IsGraphical d := fun hg ↦ hnot_EG ((isErdosGallai_iff_isGraphical hanti).mpr hg)
  exact ⟨inferInstance, hnot_EG, hnot_g⟩

/-- Boundary witness on `Fin 1`: the sequence `(2)` has even sum and vacuously satisfies all
prefix bounds `1 ≤ k ≤ 1 - 1`, yet violates `d 0 < 1` (and the `k = 1` bound) and is neither
Erdős–Gallai nor graphical. -/
theorem not_isErdosGallai_fin1_two :
    Even (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 1 - 1 → IsErdosGallaiPrefix (![2] : Fin 1 → ℕ) k) ∧
      ¬ IsErdosGallai (![2] : Fin 1 → ℕ) ∧
      ¬ IsGraphical (![2] : Fin 1 → ℕ) := by
  let d : Fin 1 → ℕ := ![2]
  have heven : Even (∑ i : Fin 1, d i) := by
    have hsum : ∑ i : Fin 1, d i = 2 := by decide
    rw [hsum]
    exact ⟨1, rfl⟩
  have hvac : ∀ k : ℕ, 1 ≤ k → k ≤ 1 - 1 → IsErdosGallaiPrefix d k := fun k hk1 hk0 ↦ by omega
  have hnot_EG : ¬ IsErdosGallai d := fun h ↦ by
    have := h.2.2.1 0
    simp [d] at this
  have hnot_g : ¬ IsGraphical d := fun hg ↦ by
    have := hg.lt_card 0
    simp [d] at this
  exact ⟨heven, hvac, hnot_EG, hnot_g⟩

end Witnesses

end SimpleGraph
