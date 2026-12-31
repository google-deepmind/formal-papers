/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Alon–Sudakov Independence Number Lower Bound

This module derives a finite local-to-global independence bound by specializing the disjoint-clique
argument at the start of the proof of Theorem 2.1 in N. Alon and B. Sudakov, "On graphs with
subgraphs having large independence numbers", *J. Graph Theory* 56(2):149–157 (2007),
pp. 151–152, DOI: 10.1002/jgt.20264. That theorem states asymptotic bounds for `t < s < n / 2`.
The exact finite bound below follows here from the edge-matching argument, including when
`s ≤ n` rather than `s < n / 2`.

Specifically, if `t < s`, `s ≤ 2 * t - 2`, and `s ≤ Fintype.card V`, and every `s`-element subset
of `V` contains a `t`-element independent set of `G : SimpleGraph V`, then
`Fintype.card V - 2 * (s - t) ≤ G.indepNum`, whence `Fintype.card V - s + 2 ≤ G.indepNum` and
`Fintype.card V - s + 1 ≤ G.indepNum` (which also covers `s ≤ 2 * t - 3`). We also provide the
equivalent formulation in terms of `(G.induce (S : Set V)).indepNum` and a sharpness witness on
`Fin 6` given by the disjoint union `K_3 ⊔ K_3`, demonstrating that `s ≤ 2 * t - 2` cannot be
relaxed to `s = 2 * t` (at `t = 2`, `s = 4`).

## Main declarations

- `SimpleGraph.indepNum_ge_two_sub_of_forall_induce_indepNum`,
  `SimpleGraph.indepNum_ge_add_two_of_forall_induce_indepNum`,
  `SimpleGraph.indepNum_ge_of_forall_induce_indepNum`.
- `SimpleGraph.exists_isNIndepSet_subset_iff_le_indepNum_induce`,
  `SimpleGraph.indepNum_ge_of_forall_induce_le_indepNum`.
- `SimpleGraph.alonSudakovSharpnessGraph`, `SimpleGraph.alonSudakovSharpnessGraph_def`,
  `SimpleGraph.alonSudakovSharpnessGraph_adj`,
  `SimpleGraph.alonSudakovSharpnessGraph_forall_card_four`,
  `SimpleGraph.alonSudakovSharpnessGraph_indepNum`,
  `SimpleGraph.alonSudakovSharpnessGraph_sharpness`.

## Source correspondence

The proof uses a maximum edge matching. If it contained `s - t + 1` edges, their endpoints
could be extended to an `s`-element vertex subset (using `s ≤ 2 * t - 2`), with independence
number at most `t - 1`. The unmatched vertices therefore give the exact finite lower bound.

Boris Bukh, *Radon partitions in convexity spaces*, arXiv:1009.2384v1 (2010), Lemma 10, p. 7
(preprint, CC-PDDC), attributes the weaker conclusion `n - s + 1` to the Alon–Sudakov result.
Its printed hypothesis `t < s ≤ 2 * s - 3` is insufficient for that conclusion: the local
`K_3 ⊔ K_3` witness below meets the printed inequality for `t = 2`, `s = 4`. This module
uses the explicit hypothesis `s ≤ 2 * t - 2` and does not assert the printed version.
The witness and induced-subgraph identities are local Lean constructions.
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Alon–Sudakov Independence Number Bounds -/

section AlonSudakovBound

private def isEdgeMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, #e = 2 ∧ G.IsClique (e : Set V)) ∧ (M : Set (Finset V)).Pairwise Disjoint

private lemma card_inter_le_one_of_isIndepSet_isClique {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {I e : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (he : G.IsClique (e : Set V)) :
    #(I ∩ e) ≤ 1 := by
  by_contra! hgt
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hgt
  rw [Finset.mem_inter] at hx hy
  exact hI hx.1 hy.1 hxy (he hx.2 hy.2 hxy)

private lemma card_biUnion_edgeMatching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Finset V)} (hM : isEdgeMatching G M) : #(M.biUnion id) = 2 * #M := by
  rw [Finset.card_biUnion (t := id) hM.2]
  calc
    ∑ e ∈ M, #e = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e he ↦ (hM.1 e he).1)
    _ = #M * 2 := Finset.sum_const_nat (fun _ _ ↦ rfl)
    _ = 2 * #M := Nat.mul_comm _ _

/-- If `t < s`, `s ≤ 2 * t - 2`, and `s ≤ Fintype.card V`, and every `s`-element subset of `V`
contains a `t`-element independent set of `G`, then
`Fintype.card V - 2 * (s - t) ≤ G.indepNum`. -/
theorem indepNum_ge_two_sub_of_forall_induce_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t s : ℕ} (hts : t < s) (hs : s ≤ 2 * t - 2)
    (hsn : s ≤ Fintype.card V)
    (hsub : ∀ S : Finset V, #S = s → ∃ I ⊆ S, #I = t ∧ G.IsIndepSet (I : Set V)) :
    Fintype.card V - 2 * (s - t) ≤ G.indepNum := by
  classical
  let matchings : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun M ↦ isEdgeMatching G M
  have hempty : (∅ : Finset (Finset V)) ∈ matchings := by
    simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image matchings Finset.card ⟨∅, hempty⟩
  have hM : isEdgeMatching G M := (Finset.mem_filter.mp hMmem).2
  let R : Finset V := Finset.univ \ M.biUnion id
  have hR_indep : G.IsIndepSet (R : Set V) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_biUnion, id_eq, not_exists, not_and, R] at hu hv
    let e : Finset V := {u, v}
    have he_card : #e = 2 := Finset.card_pair huv
    have he_clique : G.IsClique (e : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, e] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hxy rfl).elim
    have he_disj : ∀ f ∈ M, Disjoint e f := by
      intro f hf
      rw [Finset.disjoint_left]
      intro w hw hwf
      simp only [Finset.mem_insert, Finset.mem_singleton, e] at hw
      rcases hw with rfl | rfl
      · exact hu f hf hwf
      · exact hv f hf hwf
    have he_not_mem : e ∉ M := by
      intro heM
      exact hu e heM (Finset.mem_insert_self u {v})
    have hins : insert e M ∈ matchings := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hfM
        · exact ⟨he_card, he_clique⟩
        · exact hM.1 f hfM
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hM.2, fun f hfM _ ↦ ⟨he_disj f hfM, (he_disj f hfM).symm⟩⟩
    have hle := hMmax (insert e M) hins
    rw [Finset.card_insert_of_notMem he_not_mem] at hle
    omega
  have hR_le : #R ≤ G.indepNum := hR_indep.card_le_indepNum
  have hR_card : #R = Fintype.card V - 2 * #M := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_biUnion_edgeMatching hM]
  have hM_bound : Fintype.card V - 2 * #M ≤ G.indepNum := hR_card ▸ hR_le
  by_cases hle : #M ≤ s - t
  · have hsub_le : Fintype.card V - 2 * (s - t) ≤ Fintype.card V - 2 * #M := by omega
    exact hsub_le.trans hM_bound
  · exfalso
    have hk : s - t + 1 ≤ #M := by omega
    obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hk
    have hM' : isEdgeMatching G M' :=
      ⟨fun e he ↦ hM.1 e (hM'sub he), hM.2.mono hM'sub⟩
    let U : Finset V := M'.biUnion id
    have hU_card : #U = 2 * (s - t + 1) := by
      dsimp [U]
      rw [card_biUnion_edgeMatching hM', hM'card]
    have hUs : #U ≤ s := by omega
    have hW_le : s - #U ≤ #(Finset.univ \ U) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hW_le
    let S : Finset V := U ∪ W
    have hUW_disj : Disjoint U W := by
      rw [Finset.disjoint_right]
      intro w hw
      exact (Finset.mem_sdiff.mp (hWsub hw)).2
    have hS_card : #S = s := by
      dsimp [S]
      rw [Finset.card_union_of_disjoint hUW_disj, hWcard]
      omega
    obtain ⟨I, hIS, hIcard, hIindep⟩ := hsub S hS_card
    have hI_inter_card : #(I ∩ U) ≤ #M' := by
      have hsub_bi : I ∩ U ⊆ M'.biUnion (fun e ↦ I ∩ e) := by
        intro v hv
        rw [Finset.mem_inter, Finset.mem_biUnion] at hv
        obtain ⟨hvI, e, heM', hve⟩ := hv
        exact Finset.mem_biUnion.mpr ⟨e, heM', Finset.mem_inter.mpr ⟨hvI, hve⟩⟩
      calc
        #(I ∩ U) ≤ #(M'.biUnion (fun e ↦ I ∩ e)) := Finset.card_le_card hsub_bi
        _ ≤ ∑ e ∈ M', #(I ∩ e) := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ M', 1 := Finset.sum_le_sum fun e he ↦
            card_inter_le_one_of_isIndepSet_isClique hIindep (hM'.1 e he).2
        _ = #M' := by simp
    have hI_sdiff_card : #(I \ U) ≤ s - #U := by
      have hsub_W : I \ U ⊆ W := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        have hvS := hIS hv.1
        rcases Finset.mem_union.mp hvS with hvU | hvW
        · exact (hv.2 hvU).elim
        · exact hvW
      exact (Finset.card_le_card hsub_W).trans hWcard.le
    have hI_split : #I = #(I ∩ U) + #(I \ U) :=
      (Finset.card_inter_add_card_sdiff I U).symm
    omega

/-- Under the hypotheses of `SimpleGraph.indepNum_ge_two_sub_of_forall_induce_indepNum`, the
linear corollary `Fintype.card V - s + 2 ≤ G.indepNum` holds. -/
theorem indepNum_ge_add_two_of_forall_induce_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t s : ℕ} (hts : t < s) (hs : s ≤ 2 * t - 2)
    (hsn : s ≤ Fintype.card V)
    (hsub : ∀ S : Finset V, #S = s → ∃ I ⊆ S, #I = t ∧ G.IsIndepSet (I : Set V)) :
    Fintype.card V - s + 2 ≤ G.indepNum := by
  have h := indepNum_ge_two_sub_of_forall_induce_indepNum G hts hs hsn hsub
  omega

/-- **Finite consequence of the Alon–Sudakov clique argument**: if `t < s`, `s ≤ 2 * t - 2`
(in particular, if `s ≤ 2 * t - 3`), and `s ≤ Fintype.card V`, and every `s`-element vertex subset
contains a `t`-element independent set of `G`, then `Fintype.card V - s + 1 ≤ G.indepNum`. -/
theorem indepNum_ge_of_forall_induce_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t s : ℕ} (hts : t < s) (hs : s ≤ 2 * t - 2)
    (hsn : s ≤ Fintype.card V)
    (hsub : ∀ S : Finset V, #S = s → ∃ I ⊆ S, #I = t ∧ G.IsIndepSet (I : Set V)) :
    Fintype.card V - s + 1 ≤ G.indepNum := by
  have h := indepNum_ge_add_two_of_forall_induce_indepNum G hts hs hsn hsub
  omega

end AlonSudakovBound

/-! ### 2. Induced-Subgraph Independence Number Formulation -/

section InducedVariant

/-- A finite vertex subset `S` contains a `t`-element independent set in `G` if and only if
`t ≤ (G.induce (S : Set V)).indepNum`. -/
theorem exists_isNIndepSet_subset_iff_le_indepNum_induce {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (t : ℕ) :
    (∃ I ⊆ S, G.IsNIndepSet t I) ↔ t ≤ (G.induce (S : Set V)).indepNum := by
  classical
  constructor
  · rintro ⟨I, hIS, hI⟩
    let I' : Finset (S : Set V) := I.subtype (· ∈ S)
    have hI'_indep : (G.induce (S : Set V)).IsIndepSet (I' : Set (S : Set V)) := by
      rintro a ha b hb hab hadj
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    have hI'_img : I'.image Subtype.val = I := by
      ext v
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right, I']
      exact ⟨fun ⟨_, hvI⟩ ↦ hvI, fun hvI ↦ ⟨hIS hvI, hvI⟩⟩
    have hcard : I'.card = t := by
      rw [← Finset.card_image_of_injective I' Subtype.val_injective, hI'_img, hI.card_eq]
    rw [← hcard]
    exact hI'_indep.card_le_indepNum
  · intro ht
    obtain ⟨J, hJ⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
    rw [← hJ.card_eq] at ht
    obtain ⟨J', hJ'J, hJ'card⟩ := Finset.exists_subset_card_eq ht
    refine ⟨J'.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
      exact x.property
    · intro a ha b hb hab hadj
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
        at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact hJ.isIndepSet (hJ'J hx) (hJ'J hy) (fun h ↦ hab (congrArg Subtype.val h)) hadj
    · rw [Finset.card_map, hJ'card]

/-- Induced-subgraph formulation of the finite lower bound: if `t < s`, `s ≤ 2 * t - 2`,
and `s ≤ Fintype.card V`, and every `s`-element subset `S` satisfies
`t ≤ (G.induce (S : Set V)).indepNum`, then `Fintype.card V - s + 1 ≤ G.indepNum`. -/
theorem indepNum_ge_of_forall_induce_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t s : ℕ} (hts : t < s) (hs : s ≤ 2 * t - 2)
    (hsn : s ≤ Fintype.card V)
    (hsub : ∀ S : Finset V, #S = s → t ≤ (G.induce (S : Set V)).indepNum) :
    Fintype.card V - s + 1 ≤ G.indepNum := by
  refine indepNum_ge_of_forall_induce_indepNum G hts hs hsn fun S hS ↦ ?_
  obtain ⟨I, hIS, hI⟩ := (exists_isNIndepSet_subset_iff_le_indepNum_induce G S t).mpr (hsub S hS)
  exact ⟨I, hIS, hI.card_eq, hI.isIndepSet⟩

end InducedVariant

/-! ### 3. Sharpness Witness on `Fin 6` (`K_3 ⊔ K_3`) -/

section SharpnessWitness

/-- The disjoint union of two triangles `K_3 ⊔ K_3` on `Fin 6`, joining distinct vertices in the
same block `{0, 1, 2}` or `{3, 4, 5}`. -/
def alonSudakovSharpnessGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val / 3 = j.val / 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.alonSudakovSharpnessGraph`. -/
@[simp]
theorem alonSudakovSharpnessGraph_adj (i j : Fin 6) :
    alonSudakovSharpnessGraph.Adj i j ↔ i ≠ j ∧ i.val / 3 = j.val / 3 :=
  Iff.rfl

/-- Definitional unfolding of `SimpleGraph.alonSudakovSharpnessGraph`. -/
theorem alonSudakovSharpnessGraph_def :
    alonSudakovSharpnessGraph =
      { Adj := fun i j : Fin 6 ↦ i ≠ j ∧ i.val / 3 = j.val / 3
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  SimpleGraph.ext (funext₂ fun i j ↦ propext (alonSudakovSharpnessGraph_adj i j))

private lemma card_filter_lt_three_le {S : Finset (Fin 6)} :
    #(S.filter fun x : Fin 6 ↦ x.val < 3) ≤ 3 := by
  have himg : ((S.filter fun x : Fin 6 ↦ x.val < 3).image Fin.val) ⊆ Finset.range 3 := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_filter] at hx
    exact Finset.mem_range.mpr hx.2
  calc
    #(S.filter fun x : Fin 6 ↦ x.val < 3)
      = #((S.filter fun x : Fin 6 ↦ x.val < 3).image Fin.val) :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ #(Finset.range 3) := Finset.card_le_card himg
    _ = 3 := Finset.card_range 3

private lemma card_filter_not_lt_three_le {S : Finset (Fin 6)} :
    #(S.filter fun x : Fin 6 ↦ ¬ x.val < 3) ≤ 3 := by
  have himg : ((S.filter fun x : Fin 6 ↦ ¬ x.val < 3).image fun x ↦ x.val - 3) ⊆
      Finset.range 3 := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_filter] at hx
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun x : Fin 6 ↦ x.val - 3)
      (S.filter fun x : Fin 6 ↦ ¬ x.val < 3 : Finset (Fin 6)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp at hab
    ext
    omega
  calc
    #(S.filter fun x : Fin 6 ↦ ¬ x.val < 3)
      = #((S.filter fun x : Fin 6 ↦ ¬ x.val < 3).image fun x ↦ x.val - 3) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.range 3) := Finset.card_le_card himg
    _ = 3 := Finset.card_range 3

/-- Every `4`-element subset of `Fin 6` contains a `2`-element independent set in
`SimpleGraph.alonSudakovSharpnessGraph`. -/
theorem alonSudakovSharpnessGraph_forall_card_four (S : Finset (Fin 6)) (hS : #S = 4) :
    ∃ I ⊆ S, #I = 2 ∧ alonSudakovSharpnessGraph.IsIndepSet (I : Set (Fin 6)) := by
  let S₀ : Finset (Fin 6) := S.filter fun x ↦ x.val < 3
  let S₁ : Finset (Fin 6) := S.filter fun x ↦ ¬ x.val < 3
  have hsplit : #S₀ + #S₁ = 4 := by
    dsimp [S₀, S₁]
    rw [Finset.card_filter_add_card_filter_not, hS]
  have h0_le : #S₀ ≤ 3 := card_filter_lt_three_le
  have h1_le : #S₁ ≤ 3 := card_filter_not_lt_three_le
  have h0_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  have h1_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := h0_ne
  obtain ⟨v, hv⟩ := h1_ne
  have hu_mem := Finset.mem_filter.mp hu
  have hv_mem := Finset.mem_filter.mp hv
  have huv : u ≠ v := by
    intro heq
    rw [heq] at hu_mem
    exact hv_mem.2 hu_mem.2
  refine ⟨{u, v}, ?_, Finset.card_pair huv, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu_mem.1
    · rw [Finset.mem_singleton.mp hx]
      exact hv_mem.1
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rw [alonSudakovSharpnessGraph_adj]
    rintro ⟨_, hdiv⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · omega
    · omega
    · exact hxy rfl

/-- The independence number of `SimpleGraph.alonSudakovSharpnessGraph` equals `2`. -/
theorem alonSudakovSharpnessGraph_indepNum : alonSudakovSharpnessGraph.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := alonSudakovSharpnessGraph.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    let I₀ : Finset (Fin 6) := I.filter fun x ↦ x.val < 3
    let I₁ : Finset (Fin 6) := I.filter fun x ↦ ¬ x.val < 3
    have hI₀_le : #I₀ ≤ 1 := by
      by_contra! hgt
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hgt
      rw [Finset.mem_filter] at ha hb
      exact hI.isIndepSet ha.1 hb.1 hab ((alonSudakovSharpnessGraph_adj a b).mpr ⟨hab, by omega⟩)
    have hI₁_le : #I₁ ≤ 1 := by
      by_contra! hgt
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hgt
      rw [Finset.mem_filter] at ha hb
      exact hI.isIndepSet ha.1 hb.1 hab ((alonSudakovSharpnessGraph_adj a b).mpr ⟨hab, by omega⟩)
    have hsplit : #I₀ + #I₁ = #I := by
      dsimp [I₀, I₁]
      exact Finset.card_filter_add_card_filter_not (s := I) (fun x : Fin 6 ↦ x.val < 3)
    omega
  · have h03 : (0 : Fin 6) ≠ 3 := by decide
    have hI : alonSudakovSharpnessGraph.IsIndepSet
        (({(0 : Fin 6), 3} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [alonSudakovSharpnessGraph_adj]
      rintro ⟨_, hdiv⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact absurd hdiv (by decide)
      · exact absurd hdiv (by decide)
      · exact hxy rfl
    have hle := hI.card_le_indepNum
    rwa [Finset.card_pair h03] at hle

/-- Sharpness of the threshold `s ≤ 2 * t - 2`: at `t = 2` and `s = 4 = 2 * t`, every
`4`-subset of `SimpleGraph.alonSudakovSharpnessGraph` has a `2`-element independent set, yet
`alonSudakovSharpnessGraph.indepNum < Fintype.card (Fin 6) - 4 + 1`. -/
theorem alonSudakovSharpnessGraph_sharpness :
    alonSudakovSharpnessGraph.indepNum < Fintype.card (Fin 6) - 4 + 1 := by
  rw [alonSudakovSharpnessGraph_indepNum, Fintype.card_fin]
  omega

end SharpnessWitness

end SimpleGraph
