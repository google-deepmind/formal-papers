module

public import PaperLib.Combinatorics.ExtremalGraphTheory.SixThreeDensity
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.Defs.Filter

import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Berge Triangle Extremal Numbers, Győri's Bound, and Ruzsa–Szemerédi–Behrend Bounds

This module develops the extremal theory of Berge triangles ($\mathrm{Berge}\text{-}C_3$) in finite
`3`-uniform hypergraphs (`TauCeti.UniformHypergraph 3 V`), proving Győri's (2006) quadratic bound,
its asymptotic and modulo-$4$ exact sharpness via the doubled complete bipartite construction, and
the Ruzsa–Szemerédi (1978) / Behrend (1946) upper and lower bounds on the linear Berge triangle
extremal number:

1. **Győri's Berge triangle theorem (`IsBergeFree.card_edges_le_cycleGraph_three`,
   `bergeExtremalNumber_three_cycleGraph_three_le`)**: every Berge-$C_3$-free `3`-uniform
   hypergraph on `V` has at most $|V|^2 / 8$ hyperedges (`8 * #H.edges ≤ |V|^2`), proved via
   pair-codegree red/blue decomposition and Mantel's theorem.
2. **Doubled complete bipartite sharpness (`doubledBipartiteThree`, `doubledBipartiteThreeFin`,
   `bergeExtremalNumber_three_cycleGraph_three_four_mul`,
   `tendsto_bergeExtremalNumber_three_cycleGraph_three_div`)**: a Berge-$C_3$-free construction on
   `2a + 2b` vertices with `2ab` hyperedges, proving exact equality `ex_3(4m, C_3) = 2m^2` and
   `ex_3(n, C_3) / (n^2 / 8) → 1`.
3. **Ruzsa–Szemerédi and Behrend linear bounds (`ruzsa_szemeredi_linear_berge_triangle`,
   `linearBergeExtremalNumber_three_cycleGraph_three_le_mul_sq`,
   `behrend_linear_berge_triangle_lower_bound`)**: combining `(6, 3)`-free extraction with
   `ruzsa_szemeredi_six_three` and Behrend's 3-AP-free construction via `Behrend.roth_lower_bound`.

## Main declarations

- `TauCeti.UniformHypergraph.containsBerge_cycleGraph_three_iff`,
  `isBergeFree_cycleGraph_three_iff`
- `TauCeti.UniformHypergraph.IsBergeFree.card_edges_le_cycleGraph_three`,
  `IsBergeFree.card_edges_le_div_eight_cycleGraph_three`,
  `bergeExtremalNumber_three_cycleGraph_three_le`
- `TauCeti.UniformHypergraph.doubledBipartiteThree`, `card_edges_doubledBipartiteThree`,
  `isBergeFree_doubledBipartiteThree`, `doubledBipartiteThreeFin`,
  `card_edges_doubledBipartiteThreeFin`, `isBergeFree_doubledBipartiteThreeFin`,
  `bergeExtremalNumber_three_cycleGraph_three_ge`,
  `bergeExtremalNumber_three_cycleGraph_three_four_mul`,
  `sq_le_eight_mul_bergeExtremalNumber_three_cycleGraph_three`,
  `tendsto_bergeExtremalNumber_three_cycleGraph_three_div`
- `TauCeti.UniformHypergraph.containsBerge_sixThreeHypergraph_cycleGraph_three`,
  `IsLinear.card_edges_induce_le_two_of_isBergeFree_cycleGraph_three`,
  `ruzsa_szemeredi_linear_berge_triangle`,
  `linearBergeExtremalNumber_three_cycleGraph_three_le_mul_sq`,
  `tendsto_linearBergeExtremalNumber_three_cycleGraph_three_div_sq`,
  `behrendLinearThreeHypergraph`, `card_edges_behrendLinearThreeHypergraph`,
  `isLinear_behrendLinearThreeHypergraph`, `isBergeFree_behrendLinearThreeHypergraph`,
  `behrend_linear_berge_triangle_lower_bound`

## References

* Debarun Ghosh, Ervin Győri, Judit Nagy-György, Addisu Paulos, Chuanqi Xiao, et al., *Book free
  3-uniform hypergraphs*, arXiv:2110.01184 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset SimpleGraph
open scoped Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Berge Triangles and Győri's Bound -/

section Gyori

variable {V : Type*}

/-- Characterization of containing a Berge triangle (`cycleGraph 3`) in a uniform hypergraph. -/
theorem containsBerge_cycleGraph_three_iff {r : ℕ} {H : UniformHypergraph r V} :
    H.ContainsBerge (cycleGraph 3) ↔
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, ∃ e₃ ∈ H.edges,
          e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
          a ∈ e₁ ∧ b ∈ e₁ ∧ b ∈ e₂ ∧ c ∈ e₂ ∧ a ∈ e₃ ∧ c ∈ e₃ := by
  classical
  rw [containsBerge_iff]
  constructor
  · rintro ⟨cp⟩
    have hadj01 : (cycleGraph 3).Adj 0 1 := by decide
    have hadj12 : (cycleGraph 3).Adj 1 2 := by decide
    have hadj02 : (cycleGraph 3).Adj 0 2 := by decide
    let s01 : (cycleGraph 3).edgeSet := ⟨s(0, 1), (cycleGraph 3).mem_edgeSet.mpr hadj01⟩
    let s12 : (cycleGraph 3).edgeSet := ⟨s(1, 2), (cycleGraph 3).mem_edgeSet.mpr hadj12⟩
    let s02 : (cycleGraph 3).edgeSet := ⟨s(0, 2), (cycleGraph 3).mem_edgeSet.mpr hadj02⟩
    have hs01_12 : s01 ≠ s12 := fun h ↦
      absurd (congrArg Subtype.val h) (by dsimp only [s01, s12]; decide)
    have hs01_02 : s01 ≠ s02 := fun h ↦
      absurd (congrArg Subtype.val h) (by dsimp only [s01, s02]; decide)
    have hs12_02 : s12 ≠ s02 := fun h ↦
      absurd (congrArg Subtype.val h) (by dsimp only [s12, s02]; decide)
    refine ⟨cp.toVert 0, cp.toVert 1, cp.toVert 2,
      fun h ↦ absurd (cp.toVert.injective h) (by decide),
      fun h ↦ absurd (cp.toVert.injective h) (by decide),
      fun h ↦ absurd (cp.toVert.injective h) (by decide),
      (cp.toEdge s01).val, (cp.toEdge s01).property,
      (cp.toEdge s12).val, (cp.toEdge s12).property,
      (cp.toEdge s02).val, (cp.toEdge s02).property,
      fun h ↦ hs01_12 (cp.toEdge.injective (Subtype.ext h)),
      fun h ↦ hs01_02 (cp.toEdge.injective (Subtype.ext h)),
      fun h ↦ hs12_02 (cp.toEdge.injective (Subtype.ext h)),
      cp.mem_toEdge s01 (Sym2.mem_mk_left 0 1), cp.mem_toEdge s01 (Sym2.mem_mk_right 0 1),
      cp.mem_toEdge s12 (Sym2.mem_mk_left 1 2), cp.mem_toEdge s12 (Sym2.mem_mk_right 1 2),
      cp.mem_toEdge s02 (Sym2.mem_mk_left 0 2), cp.mem_toEdge s02 (Sym2.mem_mk_right 0 2)⟩
  · rintro ⟨a, b, c, hab, hac, hbc, e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23,
        ha₁, hb₁, hb₂, hc₂, ha₃, hc₃⟩
    let toVertFun : Fin 3 → V := ![a, b, c]
    have htoVertInj : Function.Injective toVertFun := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [toVertFun] at hij
      · rfl
      · exact (hab hij).elim
      · exact (hac hij).elim
      · exact (hab hij.symm).elim
      · rfl
      · exact (hbc hij).elim
      · exact (hac hij.symm).elim
      · exact (hbc hij.symm).elim
      · rfl
    let e01 : Sym2 (Fin 3) := s(0, 1)
    let e12 : Sym2 (Fin 3) := s(1, 2)
    let e02 : Sym2 (Fin 3) := s(0, 2)
    have hEdgeCases : ∀ s : (cycleGraph 3).edgeSet, s.val = e01 ∨ s.val = e12 ∨ s.val = e02 := by
      rintro ⟨s, hs⟩
      induction s using Sym2.inductionOn with
      | _ u v =>
        have huv := (cycleGraph 3).mem_edgeSet.mp hs
        fin_cases u <;> fin_cases v
        all_goals first
          | exact (huv.ne rfl).elim
          | exact Or.inl rfl
          | exact Or.inl Sym2.eq_swap
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl Sym2.eq_swap)
          | exact Or.inr (Or.inr rfl)
          | exact Or.inr (Or.inr Sym2.eq_swap)
    let toEdgeFun (s : (cycleGraph 3).edgeSet) : H.edges :=
      if s.val = e01 then ⟨e₁, he₁⟩ else if s.val = e12 then ⟨e₂, he₂⟩ else ⟨e₃, he₃⟩
    have htoEdgeInj : Function.Injective toEdgeFun := by
      have h01_12 : e01 ≠ e12 := by decide
      have h01_02 : e01 ≠ e02 := by decide
      have h12_02 : e12 ≠ e02 := by decide
      intro s t hst
      rcases hEdgeCases s with hs | hs | hs <;> rcases hEdgeCases t with ht | ht | ht
      · exact Subtype.ext (hs.trans ht.symm)
      · simp only [toEdgeFun, hs, ht, ↓reduceIte, h01_12.symm] at hst
        exact (h12 (congrArg Subtype.val hst)).elim
      · simp only [toEdgeFun, hs, ht, ↓reduceIte, h01_02.symm, h12_02.symm] at hst
        exact (h13 (congrArg Subtype.val hst)).elim
      · simp only [toEdgeFun, hs, ht, ↓reduceIte, h01_12.symm] at hst
        exact (h12.symm (congrArg Subtype.val hst)).elim
      · exact Subtype.ext (hs.trans ht.symm)
      · simp only [toEdgeFun, hs, ht, ↓reduceIte, h01_12.symm, h01_02.symm, h12_02.symm] at hst
        exact (h23 (congrArg Subtype.val hst)).elim
      · simp only [toEdgeFun, hs, ht, ↓reduceIte, h01_02.symm, h12_02.symm] at hst
        exact (h13.symm (congrArg Subtype.val hst)).elim
      · simp only [toEdgeFun, hs, ht, ↓reduceIte, h01_02.symm, h12_02.symm, h01_12.symm] at hst
        exact (h23.symm (congrArg Subtype.val hst)).elim
      · exact Subtype.ext (hs.trans ht.symm)
    refine ⟨{
      toVert := ⟨toVertFun, htoVertInj⟩
      toEdge := ⟨toEdgeFun, htoEdgeInj⟩
      mem_toEdge := fun s {w} hw ↦ ?_ }⟩
    rcases hEdgeCases s with hs | hs | hs
    · have hmem : w = 0 ∨ w = 1 := by simpa [hs, e01] using hw
      have hval : (toEdgeFun s).val = e₁ := by simp [toEdgeFun, hs]
      rw [Function.Embedding.coeFn_mk, hval]
      rcases hmem with rfl | rfl <;> simpa [toVertFun]
    · have h01_12 : e12 ≠ e01 := by decide
      have hmem : w = 1 ∨ w = 2 := by simpa [hs, e12] using hw
      have hval : (toEdgeFun s).val = e₂ := by simp [toEdgeFun, hs, h01_12]
      rw [Function.Embedding.coeFn_mk, hval]
      rcases hmem with rfl | rfl <;> simpa [toVertFun]
    · have h01_02 : e02 ≠ e01 := by decide
      have h12_02 : e02 ≠ e12 := by decide
      have hmem : w = 0 ∨ w = 2 := by simpa [hs, e02] using hw
      have hval : (toEdgeFun s).val = e₃ := by simp [toEdgeFun, hs, h01_02, h12_02]
      rw [Function.Embedding.coeFn_mk, hval]
      rcases hmem with rfl | rfl <;> simpa [toVertFun]

/-- Characterization of Berge-triangle freedom (`IsBergeFree (cycleGraph 3)`). -/
theorem isBergeFree_cycleGraph_three_iff {r : ℕ} {H : UniformHypergraph r V} :
    H.IsBergeFree (cycleGraph 3) ↔
      ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
        ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, ∀ e₃ ∈ H.edges,
          e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
          a ∈ e₁ → b ∈ e₁ → b ∈ e₂ → c ∈ e₂ → a ∈ e₃ → ¬ c ∈ e₃ := by
  rw [isBergeFree_iff, containsBerge_cycleGraph_three_iff]
  push Not
  simp only [imp_forall_iff]

private lemma at_most_one_blue_pair_of_isBergeFree_cycleGraph_three [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (cycleGraph 3))
    {e : Finset V} (he : e ∈ H.edges) :
    #((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p) ≤ 1 := by
  by_contra! hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp hgt
  rcases mem_filter.mp hp₁ with ⟨hp₁_pow, hp₁_cod⟩
  rcases mem_filter.mp hp₂ with ⟨hp₂_pow, hp₂_cod⟩
  rcases mem_powersetCard.mp hp₁_pow with ⟨hp₁_sub, hp₁_card⟩
  rcases mem_powersetCard.mp hp₂_pow with ⟨hp₂_sub, hp₂_card⟩
  have hcard_union : #(p₁ ∪ p₂) ≤ 3 :=
    (card_le_card (union_subset hp₁_sub hp₂_sub)).trans_eq (H.edge_card e he)
  have hcard_inter_ge : 1 ≤ #(p₁ ∩ p₂) := by
    have h := card_union_add_card_inter p₁ p₂
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hcard_inter_ge
  rcases mem_inter.mp hb with ⟨hbp₁, hbp₂⟩
  have hp₁_diff : #(p₁.erase b) = 1 := by rw [card_erase_of_mem hbp₁, hp₁_card]
  have hp₂_diff : #(p₂.erase b) = 1 := by rw [card_erase_of_mem hbp₂, hp₂_card]
  obtain ⟨a, ha⟩ := card_eq_one.mp hp₁_diff
  obtain ⟨c, hc⟩ := card_eq_one.mp hp₂_diff
  have hap₁ : a ∈ p₁.erase b := ha ▸ mem_singleton_self a
  have hcp₂ : c ∈ p₂.erase b := hc ▸ mem_singleton_self c
  have hab : a ≠ b := (mem_erase.mp hap₁).1
  have hcb : c ≠ b := (mem_erase.mp hcp₂).1
  have hap₁' : a ∈ p₁ := (mem_erase.mp hap₁).2
  have hcp₂' : c ∈ p₂ := (mem_erase.mp hcp₂).2
  have hp₁_eq : p₁ = {a, b} := by
    rw [← insert_erase hbp₁, ha, pair_comm]
  have hp₂_eq : p₂ = {b, c} := by
    rw [← insert_erase hbp₂, hc]
  have hac : a ≠ c := by
    intro hEq
    subst hEq
    exact hp₁₂ (by rw [hp₁_eq, hp₂_eq, pair_comm])
  have he_p₁ : e ∈ H.edges.filter (p₁ ⊆ ·) := mem_filter.mpr ⟨he, hp₁_sub⟩
  have he_p₂ : e ∈ H.edges.filter (p₂ ⊆ ·) := mem_filter.mpr ⟨he, hp₂_sub⟩
  have hc₁ : 1 ≤ #((H.edges.filter (p₁ ⊆ ·)).erase e) := by
    rw [card_erase_of_mem he_p₁, ← codegree_def]; omega
  have hc₂ : 1 ≤ #((H.edges.filter (p₂ ⊆ ·)).erase e) := by
    rw [card_erase_of_mem he_p₂, ← codegree_def]; omega
  obtain ⟨e₁, he₁'⟩ := card_pos.mp hc₁
  obtain ⟨e₂, he₂'⟩ := card_pos.mp hc₂
  have he₁_ne : e₁ ≠ e := (mem_erase.mp he₁').1
  have he₂_ne : e₂ ≠ e := (mem_erase.mp he₂').1
  rcases mem_filter.mp (mem_erase.mp he₁').2 with ⟨he₁, hp₁e₁⟩
  rcases mem_filter.mp (mem_erase.mp he₂').2 with ⟨he₂, hp₂e₂⟩
  have he₁₂ : e₁ ≠ e₂ := by
    intro hEq
    subst hEq
    have hsub : ({a, b, c} : Finset V) ⊆ e₁ :=
      insert_subset (hp₁e₁ hap₁')
        (insert_subset (hp₁e₁ hbp₁) (singleton_subset_iff.mpr (hp₂e₂ hcp₂')))
    have hcard3 : #({a, b, c} : Finset V) = 3 := by
      rw [card_insert_of_notMem, card_pair hcb.symm]; simp [hab, hac]
    have hEq_e1 : ({a, b, c} : Finset V) = e₁ :=
      eq_of_subset_of_card_le hsub (by rw [H.edge_card e₁ he₁, hcard3])
    have hsub_e : ({a, b, c} : Finset V) ⊆ e :=
      insert_subset (hp₁_sub hap₁')
        (insert_subset (hp₁_sub hbp₁) (singleton_subset_iff.mpr (hp₂_sub hcp₂')))
    have hEq_e : ({a, b, c} : Finset V) = e :=
      eq_of_subset_of_card_le hsub_e (by rw [H.edge_card e he, hcard3])
    exact he₁_ne (hEq_e1.symm.trans hEq_e)
  have hs₁ : ({a, b} : Finset V) ⊆ e₁ := hp₁_eq ▸ hp₁e₁
  have hs₂ : ({b, c} : Finset V) ⊆ e₂ := hp₂_eq ▸ hp₂e₂
  have hs₃ : ({a, c} : Finset V) ⊆ e :=
    insert_subset (hp₁_sub hap₁') (singleton_subset_iff.mpr (hp₂_sub hcp₂'))
  exact isBergeFree_cycleGraph_three_iff.mp hfree a b c hab hac hcb.symm
    e₁ he₁ e₂ he₂ e he he₁₂ he₁_ne he₂_ne
    (hs₁ (mem_insert_self a _)) (hs₁ (mem_insert_of_mem (mem_singleton_self b)))
    (hs₂ (mem_insert_self b _)) (hs₂ (mem_insert_of_mem (mem_singleton_self c)))
    (hs₃ (mem_insert_self a _)) (hs₃ (mem_insert_of_mem (mem_singleton_self c)))

/-- **Győri's Berge Triangle Theorem (2006)**: every Berge-$C_3$-free `3`-uniform hypergraph on a
finite vertex type `V` satisfies `8 * #H.edges ≤ |V|^2`. -/
theorem IsBergeFree.card_edges_le_cycleGraph_three [Fintype V] {H : UniformHypergraph 3 V}
    (hfree : H.IsBergeFree (cycleGraph 3)) :
    8 * #H.edges ≤ Fintype.card V ^ 2 := by
  classical
  let redPairs (e : Finset V) : Finset (Finset V) :=
    (e.powersetCard 2).filter fun p ↦ H.codegree p = 1
  have hred_ge : ∀ e ∈ H.edges, 2 ≤ #(redPairs e) := by
    intro e he
    have hblue := at_most_one_blue_pair_of_isBergeFree_cycleGraph_three hfree he
    have hpart :
        redPairs e ∪ (e.powersetCard 2).filter (fun p ↦ 2 ≤ H.codegree p) = e.powersetCard 2 := by
      ext p
      simp only [redPairs, mem_union, mem_filter, mem_powersetCard]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · rintro ⟨hpe, hp2⟩
        have hpos : 1 ≤ H.codegree p := by
          rw [codegree_def]
          exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hpe⟩⟩
        rcases eq_or_lt_of_le hpos with h1 | h2
        · exact Or.inl ⟨⟨hpe, hp2⟩, h1.symm⟩
        · exact Or.inr ⟨⟨hpe, hp2⟩, h2⟩
    have hdisj : Disjoint (redPairs e) ((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p) :=
      disjoint_left.mpr fun p h1 h2 ↦ by
        have hc1 := (mem_filter.mp h1).2
        have hc2 := (mem_filter.mp h2).2
        omega
    have hcard_tot : #(e.powersetCard 2) = 3 := by
      rw [card_powersetCard, H.edge_card e he]; decide
    rw [← hpart, card_union_of_disjoint hdisj] at hcard_tot
    omega
  let kept (e : Finset V) : Finset (Finset V) :=
    if he : e ∈ H.edges then (Finset.exists_subset_card_eq (hred_ge e he)).choose else ∅
  have hkept_sub : ∀ e ∈ H.edges, kept e ⊆ redPairs e := fun e he ↦ by
    simp only [kept, he, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq (hred_ge e he)).choose_spec.1
  have hkept_card : ∀ e ∈ H.edges, #(kept e) = 2 := fun e he ↦ by
    simp only [kept, he, ↓reduceDIte]
    exact (Finset.exists_subset_card_eq (hred_ge e he)).choose_spec.2
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ e ∈ H.edges, ({u, v} : Finset V) ∈ kept e
      symm := ⟨fun _ _ ⟨hne, e, he, hmem⟩ ↦ ⟨hne.symm, e, he, by rwa [pair_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hunique_edge : ∀ {p : Finset V} {e₁ e₂ : Finset V},
      e₁ ∈ H.edges → e₂ ∈ H.edges → H.codegree p = 1 → p ⊆ e₁ → p ⊆ e₂ → e₁ = e₂ := by
    intro p e₁ e₂ he₁ he₂ hcod hsub₁ hsub₂
    rw [codegree_def, Finset.card_eq_one] at hcod
    rcases hcod with ⟨e₀, he₀⟩
    have hm₁ : e₁ ∈ H.edges.filter (p ⊆ ·) := mem_filter.mpr ⟨he₁, hsub₁⟩
    have hm₂ : e₂ ∈ H.edges.filter (p ⊆ ·) := mem_filter.mpr ⟨he₂, hsub₂⟩
    rw [he₀, mem_singleton] at hm₁ hm₂
    exact hm₁.trans hm₂.symm
  have hcf : G.CliqueFree 3 := by
    intro T hT
    obtain ⟨a, b, c, hadj_ab, hadj_ac, hadj_bc, _⟩ := SimpleGraph.is3Clique_iff.mp hT
    have hab : a ≠ b := hadj_ab.ne
    have hac : a ≠ c := hadj_ac.ne
    have hbc : b ≠ c := hadj_bc.ne
    rcases hadj_ab.2 with ⟨e₁, he₁, hmem₁⟩
    rcases hadj_bc.2 with ⟨e₂, he₂, hmem₂⟩
    rcases hadj_ac.2 with ⟨e₃, he₃, hmem₃⟩
    have hred₁ := mem_filter.mp (hkept_sub e₁ he₁ hmem₁)
    have hred₂ := mem_filter.mp (hkept_sub e₂ he₂ hmem₂)
    have hred₃ := mem_filter.mp (hkept_sub e₃ he₃ hmem₃)
    have hsub₁ : ({a, b} : Finset V) ⊆ e₁ := (mem_powersetCard.mp hred₁.1).1
    have hsub₂ : ({b, c} : Finset V) ⊆ e₂ := (mem_powersetCard.mp hred₂.1).1
    have hsub₃ : ({a, c} : Finset V) ⊆ e₃ := (mem_powersetCard.mp hred₃.1).1
    have hcollapse : ∀ {x y z : V} {exy eyz exz : Finset V},
        x ≠ y → x ≠ z → y ≠ z →
        exy ∈ H.edges → eyz ∈ H.edges → exz ∈ H.edges →
        H.codegree ({x, z} : Finset V) = 1 →
        ({x, y} : Finset V) ⊆ exy → ({y, z} : Finset V) ⊆ eyz → ({x, z} : Finset V) ⊆ exz →
        exy = eyz → exz = exy := by
      intro x y z exy eyz exz hxy hxz hyz hexy heyz hexz hcod h1 h2 h3 heq
      subst heq
      have hsub_tot : ({x, y, z} : Finset V) ⊆ exy :=
        insert_subset (h1 (mem_insert_self x _))
          (insert_subset (h1 (mem_insert_of_mem (mem_singleton_self y)))
            (singleton_subset_iff.mpr (h2 (mem_insert_of_mem (mem_singleton_self z)))))
      have hxz_sub : ({x, z} : Finset V) ⊆ exy :=
        insert_subset (hsub_tot (mem_insert_self x _))
          (singleton_subset_iff.mpr
            (hsub_tot (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))
      exact hunique_edge hexz hexy hcod h3 hxz_sub
    have h_all_eq : e₁ = e₂ ∧ e₁ = e₃ := by
      by_cases h12 : e₁ = e₂
      · exact ⟨h12, (hcollapse hab hac hbc he₁ he₂ he₃ hred₃.2 hsub₁ hsub₂ hsub₃ h12).symm⟩
      · by_cases h13 : e₁ = e₃
        · have he₂₃ := hcollapse hac.symm hbc.symm hab he₃ he₁ he₂
            (by rw [pair_comm]; exact hred₂.2)
            (by rw [pair_comm]; exact hsub₃) hsub₁ (by rw [pair_comm]; exact hsub₂) h13.symm
          exact (h12 (h13.trans he₂₃.symm)).elim
        · by_cases h23 : e₂ = e₃
          · have he₁₃ := hcollapse hac hab hbc.symm he₃ he₂ he₁ hred₁.2
              hsub₃ (by rw [pair_comm]; exact hsub₂) hsub₁ h23.symm
            exact (h12 (he₁₃.trans h23.symm)).elim
          · exact (isBergeFree_cycleGraph_three_iff.mp hfree a b c hab hac hbc
              e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23
              (hsub₁ (mem_insert_self a _)) (hsub₁ (mem_insert_of_mem (mem_singleton_self b)))
              (hsub₂ (mem_insert_self b _)) (hsub₂ (mem_insert_of_mem (mem_singleton_self c)))
              (hsub₃ (mem_insert_self a _))
              (hsub₃ (mem_insert_of_mem (mem_singleton_self c)))).elim
    rcases h_all_eq with ⟨h12, h13⟩
    have htri_sub : ({({a, b} : Finset V), {b, c}, {a, c}} : Finset (Finset V)) ⊆ kept e₁ := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hmem₁
      · exact h12 ▸ hmem₂
      · exact h13 ▸ hmem₃
    have hne_ab_bc : ({a, b} : Finset V) ≠ {b, c} := fun h ↦ by
      have : a ∈ ({b, c} : Finset V) := h ▸ mem_insert_self a _
      rcases mem_insert.mp this with rfl | h'
      · exact hab rfl
      · exact hac (mem_singleton.mp h')
    have hne_ab_ac : ({a, b} : Finset V) ≠ {a, c} := fun h ↦ by
      have : b ∈ ({a, c} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self b)
      rcases mem_insert.mp this with rfl | h'
      · exact hab rfl
      · exact hbc (mem_singleton.mp h')
    have hne_bc_ac : ({b, c} : Finset V) ≠ {a, c} := fun h ↦ by
      have : b ∈ ({a, c} : Finset V) := h ▸ mem_insert_self b _
      rcases mem_insert.mp this with rfl | h'
      · exact hab rfl
      · exact hbc (mem_singleton.mp h')
    have hcard3 : #({({a, b} : Finset V), {b, c}, {a, c}} : Finset (Finset V)) = 3 := by
      rw [card_insert_of_notMem, card_pair hne_bc_ac]; simp [hne_ab_bc, hne_ab_ac]
    have hle := card_le_card htri_sub
    rw [hcard3, hkept_card e₁ he₁] at hle
    omega
  have hmantel : #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
    have hle := hcf.card_edgeFinset_le
    rwa [SimpleGraph.turanNumber_two] at hle
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint kept := by
    intro e₁ he₁ e₂ he₂ hne
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have hm₁ := mem_filter.mp (hkept_sub e₁ (mem_coe.mp he₁) hp₁)
    have hm₂ := mem_filter.mp (hkept_sub e₂ (mem_coe.mp he₂) hp₂)
    exact hne (hunique_edge (mem_coe.mp he₁) (mem_coe.mp he₂) hm₁.2
      (mem_powersetCard.mp hm₁.1).1 (mem_powersetCard.mp hm₂.1).1)
  have hbi_card : #(H.edges.biUnion kept) = 2 * #H.edges := by
    rw [card_biUnion hdisj]
    rw [sum_congr rfl fun e he ↦ hkept_card e he, sum_const, smul_eq_mul, mul_comm]
  have hbi_le_G : #(H.edges.biUnion kept) ≤ #G.edgeFinset := by
    rcases H.edges.eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · simp [hemp]
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e₀ he₀]; omega)
    refine card_le_card_of_injOn (fun p ↦ if hp : #p = 2 then
        let h2 := Finset.card_eq_two.mp hp; s(h2.choose, h2.choose_spec.choose)
      else Sym2.diag v₀) ?_ ?_
    · intro p hp
      rcases mem_biUnion.mp (mem_coe.mp hp) with ⟨e, he, hpk⟩
      have hp2 : #p = 2 := (mem_powersetCard.mp (mem_filter.mp (hkept_sub e he hpk)).1).2
      rw [mem_coe, SimpleGraph.mem_edgeFinset]
      simp only [hp2, ↓reduceDIte]
      have hspec := (Finset.card_eq_two.mp hp2).choose_spec.choose_spec
      refine ⟨hspec.1, e, he, ?_⟩
      rwa [← hspec.2]
    · intro p₁ hp₁ p₂ hp₂ hEq
      rcases mem_biUnion.mp (mem_coe.mp hp₁) with ⟨e₁, he₁, hpk₁⟩
      rcases mem_biUnion.mp (mem_coe.mp hp₂) with ⟨e₂, he₂, hpk₂⟩
      have hp₁2 : #p₁ = 2 := (mem_powersetCard.mp (mem_filter.mp (hkept_sub e₁ he₁ hpk₁)).1).2
      have hp₂2 : #p₂ = 2 := (mem_powersetCard.mp (mem_filter.mp (hkept_sub e₂ he₂ hpk₂)).1).2
      simp only [hp₁2, hp₂2, ↓reduceDIte] at hEq
      have hs₁ := (Finset.card_eq_two.mp hp₁2).choose_spec.choose_spec.2
      have hs₂ := (Finset.card_eq_two.mp hp₂2).choose_spec.choose_spec.2
      have htf := congrArg Sym2.toFinset hEq
      simp only [Sym2.toFinset_mk_eq] at htf
      rw [hs₁, hs₂, htf]
  have htwo_le : 2 * #H.edges ≤ Fintype.card V ^ 2 / 4 :=
    (hbi_card.symm.trans_le hbi_le_G).trans hmantel
  omega

/-- Real-valued form of Győri's Berge triangle theorem: `#H.edges ≤ |V|^2 / 8`. -/
theorem IsBergeFree.card_edges_le_div_eight_cycleGraph_three [Fintype V]
    {H : UniformHypergraph 3 V} (hfree : H.IsBergeFree (cycleGraph 3)) :
    (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 := by
  have hnat : ((8 * #H.edges : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hfree.card_edges_le_cycleGraph_three
  push_cast at hnat
  linarith

/-- Extremal number form of Győri's Berge triangle theorem:
`bergeExtremalNumber 3 n (cycleGraph 3) ≤ n ^ 2 / 8`. -/
theorem bergeExtremalNumber_three_cycleGraph_three_le (n : ℕ) :
    bergeExtremalNumber 3 n (cycleGraph 3) ≤ n ^ 2 / 8 := by
  rw [bergeExtremalNumber_def]
  refine csSup_le' ?_
  rintro _ ⟨H, hfree, rfl⟩
  have hle := hfree.card_edges_le_cycleGraph_three
  rw [Fintype.card_fin] at hle
  omega

end Gyori

/-! ### 2. Doubled Complete Bipartite Extremal Hypergraph and Asymptotic Sharpness -/

section DoubledBipartite

private def dblEdge (a b : ℕ) (i : Fin (2 * a)) (j : Fin b) :
    Finset (Fin (2 * a) ⊕ Fin (2 * b)) :=
  {Sum.inl i, Sum.inr ⟨2 * j.val, by omega⟩, Sum.inr ⟨2 * j.val + 1, by omega⟩}

private lemma card_dblEdge (a b : ℕ) (i : Fin (2 * a)) (j : Fin b) :
    #(dblEdge a b i j) = 3 := by
  have hne1 : (Sum.inl i : Fin (2 * a) ⊕ Fin (2 * b)) ≠ Sum.inr ⟨2 * j.val, by omega⟩ := by
    simp
  have hne2 : (Sum.inl i : Fin (2 * a) ⊕ Fin (2 * b)) ≠ Sum.inr ⟨2 * j.val + 1, by omega⟩ := by
    simp
  have hne3 : (Sum.inr ⟨2 * j.val, by omega⟩ : Fin (2 * a) ⊕ Fin (2 * b)) ≠
      Sum.inr ⟨2 * j.val + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val (Sum.inr.inj h)
    dsimp at hv
    omega
  rw [dblEdge, card_insert_of_notMem, card_pair hne3]
  simp [hne1, hne2]

private lemma dblEdge_injective (a b : ℕ) :
    Function.Injective (fun p : Fin (2 * a) × Fin b ↦ dblEdge a b p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  dsimp only at hEq
  have hi : Sum.inl i₁ ∈ dblEdge a b i₂ j₂ := hEq ▸ by simp [dblEdge]
  have hj : (Sum.inr ⟨2 * j₁.val, by omega⟩ : Fin (2 * a) ⊕ Fin (2 * b)) ∈ dblEdge a b i₂ j₂ :=
    hEq ▸ by simp [dblEdge]
  simp only [dblEdge, mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, false_or, or_false] at hi hj
  rcases hj with hj | hj
  · have hv := congrArg Fin.val hj
    dsimp only at hv
    exact Prod.ext hi (Fin.ext (by dsimp only; omega))
  · have hv := congrArg Fin.val hj
    dsimp only at hv
    exact Prod.ext hi (Fin.ext (by dsimp only; omega))

/-- The doubled complete bipartite `3`-uniform hypergraph on `Fin (2 * a) ⊕ Fin (2 * b)`:
for each `i : Fin (2 * a)` and pair `j : Fin b`, add the hyperedge
`{inl i, inr (2 * j), inr (2 * j + 1)}`. It has `2 * a * b` hyperedges and is Berge-$C_3$-free. -/
def doubledBipartiteThree (a b : ℕ) : UniformHypergraph 3 (Fin (2 * a) ⊕ Fin (2 * b)) where
  edges := (univ : Finset (Fin (2 * a) × Fin b)).map
    ⟨fun p ↦ dblEdge a b p.1 p.2, dblEdge_injective a b⟩
  edge_card _ he := by
    rcases Finset.mem_map.mp he with ⟨⟨i, j⟩, _, rfl⟩
    exact card_dblEdge a b i j

/-- Number of hyperedges of `doubledBipartiteThree a b`. -/
@[simp]
theorem card_edges_doubledBipartiteThree (a b : ℕ) :
    #(doubledBipartiteThree a b).edges = 2 * a * b := by
  rw [doubledBipartiteThree, card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_assoc]

/-- The doubled complete bipartite construction is Berge-$C_3$-free. -/
theorem isBergeFree_doubledBipartiteThree (a b : ℕ) :
    (doubledBipartiteThree a b).IsBergeFree (cycleGraph 3) := by
  rw [isBergeFree_cycleGraph_three_iff]
  intro v₁ v₂ v₃ hv12 hv13 hv23 e₁ he₁ e₂ he₂ e₃ he₃ he12 he13 he23
    hv1_1 hv2_1 hv2_2 hv3_2 hv1_3 hv3_3
  rw [doubledBipartiteThree, Finset.mem_map] at he₁ he₂ he₃
  rcases he₁ with ⟨⟨i₁, j₁⟩, _, rfl⟩
  rcases he₂ with ⟨⟨i₂, j₂⟩, _, rfl⟩
  rcases he₃ with ⟨⟨i₃, j₃⟩, _, rfl⟩
  dsimp only [Function.Embedding.coeFn_mk] at hv1_1 hv2_1 hv2_2 hv3_2 hv1_3 hv3_3 he12 he13 he23
  have hmem_inl : ∀ {x : Fin (2 * a)} {i : Fin (2 * a)} {j : Fin b},
      Sum.inl x ∈ dblEdge a b i j → x = i := by
    intro x i j h
    simp only [dblEdge, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h
    exact h
  have hmem_inr : ∀ {z : Fin (2 * b)} {i : Fin (2 * a)} {j : Fin b},
      Sum.inr z ∈ dblEdge a b i j → z.val / 2 = j.val := by
    intro z i j h
    simp only [dblEdge, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
      false_or] at h
    rcases h with rfl | rfl <;> dsimp only [Fin.val_mk] <;> omega
  rcases v₁ with a₁ | z₁ <;> rcases v₂ with a₂ | z₂ <;> rcases v₃ with a₃ | z₃
  · exact hv12 (congrArg Sum.inl ((hmem_inl hv1_1).trans (hmem_inl hv2_1).symm))
  · exact hv12 (congrArg Sum.inl ((hmem_inl hv1_1).trans (hmem_inl hv2_1).symm))
  · exact hv13 (congrArg Sum.inl ((hmem_inl hv1_3).trans (hmem_inl hv3_3).symm))
  · have hi : i₁ = i₃ := (hmem_inl hv1_1).symm.trans (hmem_inl hv1_3)
    have h21 := hmem_inr hv2_1
    have h22 := hmem_inr hv2_2
    have h32 := hmem_inr hv3_2
    have h33 := hmem_inr hv3_3
    exact he13 (by rw [hi, Fin.ext (by omega : j₁.val = j₃.val)])
  · exact hv23 (congrArg Sum.inl ((hmem_inl hv2_2).trans (hmem_inl hv3_2).symm))
  · have hi : i₁ = i₂ := (hmem_inl hv2_1).symm.trans (hmem_inl hv2_2)
    have h11 := hmem_inr hv1_1
    have h13 := hmem_inr hv1_3
    have h32 := hmem_inr hv3_2
    have h33 := hmem_inr hv3_3
    exact he12 (by rw [hi, Fin.ext (by omega : j₁.val = j₂.val)])
  · have hi : i₂ = i₃ := (hmem_inl hv3_2).symm.trans (hmem_inl hv3_3)
    have h11 := hmem_inr hv1_1
    have h13 := hmem_inr hv1_3
    have h21 := hmem_inr hv2_1
    have h22 := hmem_inr hv2_2
    exact he23 (by rw [hi, Fin.ext (by omega : j₂.val = j₃.val)])
  · have h11 := hmem_inr hv1_1
    have h21 := hmem_inr hv2_1
    have h22 := hmem_inr hv2_2
    have h32 := hmem_inr hv3_2
    have h33 := hmem_inr hv3_3
    have h12_ne : z₁.val ≠ z₂.val := fun h ↦ hv12 (congrArg Sum.inr (Fin.ext h))
    have h13_ne : z₁.val ≠ z₃.val := fun h ↦ hv13 (congrArg Sum.inr (Fin.ext h))
    have h23_ne : z₂.val ≠ z₃.val := fun h ↦ hv23 (congrArg Sum.inr (Fin.ext h))
    omega

private def dblFinEmb (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n) :
    Fin (2 * a) ⊕ Fin (2 * b) ↪ Fin n :=
  finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb hab)

/-- The doubled complete bipartite construction embedded on `Fin n` whenever `2 * a + 2 * b ≤ n`. -/
def doubledBipartiteThreeFin (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n) :
    UniformHypergraph 3 (Fin n) :=
  (doubledBipartiteThree a b).map (dblFinEmb n a b hab)

/-- Number of hyperedges of `doubledBipartiteThreeFin n a b hab`. -/
@[simp]
theorem card_edges_doubledBipartiteThreeFin (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n) :
    #(doubledBipartiteThreeFin n a b hab).edges = 2 * a * b := by
  rw [doubledBipartiteThreeFin, card_edges_map, card_edges_doubledBipartiteThree]

/-- The embedded doubled complete bipartite construction on `Fin n` is Berge-$C_3$-free. -/
theorem isBergeFree_doubledBipartiteThreeFin (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n) :
    (doubledBipartiteThreeFin n a b hab).IsBergeFree (cycleGraph 3) := by
  rw [isBergeFree_cycleGraph_three_iff]
  intro v₁ v₂ v₃ hv12 hv13 hv23 e₁ he₁ e₂ he₂ e₃ he₃ he12 he13 he23
    hv1_1 hv2_1 hv2_2 hv3_2 hv1_3 hv3_3
  rw [doubledBipartiteThreeFin, mem_map_edges] at he₁ he₂ he₃
  rcases he₁ with ⟨f₁, hf₁, rfl⟩
  rcases he₂ with ⟨f₂, hf₂, rfl⟩
  rcases he₃ with ⟨f₃, hf₃, rfl⟩
  let ι := dblFinEmb n a b hab
  rcases Finset.mem_map.mp hv1_1 with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_map.mp hv2_1 with ⟨u₂, hu₂, rfl⟩
  rcases Finset.mem_map.mp hv3_2 with ⟨u₃, hu₃, rfl⟩
  exact isBergeFree_cycleGraph_three_iff.mp (isBergeFree_doubledBipartiteThree a b)
    u₁ u₂ u₃ (fun h ↦ hv12 (congrArg ι h)) (fun h ↦ hv13 (congrArg ι h))
    (fun h ↦ hv23 (congrArg ι h)) f₁ hf₁ f₂ hf₂ f₃ hf₃
    (fun h ↦ he12 (congrArg (·.map ι) h)) (fun h ↦ he13 (congrArg (·.map ι) h))
    (fun h ↦ he23 (congrArg (·.map ι) h))
    hu₁ hu₂ ((Finset.mem_map' ι).mp hv2_2) hu₃
    ((Finset.mem_map' ι).mp hv1_3) ((Finset.mem_map' ι).mp hv3_3)

/-- Lower bound on `bergeExtremalNumber 3 n (cycleGraph 3)` from `doubledBipartiteThreeFin`. -/
theorem bergeExtremalNumber_three_cycleGraph_three_ge (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n) :
    2 * a * b ≤ bergeExtremalNumber 3 n (cycleGraph 3) := by
  rw [← card_edges_doubledBipartiteThreeFin n a b hab]
  exact card_edges_le_bergeExtremalNumber (isBergeFree_doubledBipartiteThreeFin n a b hab)

/-- Exact formula for multiples of `4`: `ex_3(4 * m, Berge-C_3) = 2 * m ^ 2`. -/
theorem bergeExtremalNumber_three_cycleGraph_three_four_mul (m : ℕ) :
    bergeExtremalNumber 3 (4 * m) (cycleGraph 3) = 2 * m ^ 2 := by
  apply le_antisymm
  · have hle := bergeExtremalNumber_three_cycleGraph_three_le (4 * m)
    have hdiv : (4 * m) ^ 2 / 8 = 2 * m ^ 2 := by
      have : (4 * m) ^ 2 = 8 * (2 * m ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    omega
  · have hge := bergeExtremalNumber_three_cycleGraph_three_ge (4 * m) m m (by omega)
    have hmul : 2 * m * m = 2 * m ^ 2 := by ring
    omega

/-- Quadratic lower bound `n ^ 2 ≤ 8 * ex_3(n, Berge-C_3) + 2 * n + 3` for all `n : ℕ`. -/
theorem sq_le_eight_mul_bergeExtremalNumber_three_cycleGraph_three (n : ℕ) :
    n ^ 2 ≤ 8 * bergeExtremalNumber 3 n (cycleGraph 3) + 2 * n + 3 := by
  let a : ℕ := n / 4
  let b : ℕ := (n - 2 * a) / 2
  have hab : 2 * a + 2 * b ≤ n := by omega
  have hge := bergeExtremalNumber_three_cycleGraph_three_ge n a b hab
  have hmod : n = 4 * a + n % 4 := by
    dsimp only [a]; omega
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr
  · have hb : b = a := by dsimp only [b, a]; omega
    nlinarith
  · have hb : b = a := by dsimp only [b, a]; omega
    nlinarith
  · have hb : b = a + 1 := by dsimp only [b, a]; omega
    nlinarith
  · have hb : b = a + 1 := by dsimp only [b, a]; omega
    nlinarith

/-- Asymptotic sharpness of Győri's bound: `ex_3(n, Berge-C_3) / (n^2 / 8) → 1` as `n → ∞`. -/
theorem tendsto_bergeExtremalNumber_three_cycleGraph_three_div :
    Tendsto (fun n : ℕ ↦
      (bergeExtremalNumber 3 n (cycleGraph 3) : ℝ) / ((n : ℝ) ^ 2 / 8)) atTop (𝓝 1) := by
  have hlower : ∀ n : ℕ, 1 ≤ n →
      1 - (2 * (n : ℝ) + 3) / (n : ℝ) ^ 2 ≤
        (bergeExtremalNumber 3 n (cycleGraph 3) : ℝ) / ((n : ℝ) ^ 2 / 8) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hnat : (n : ℝ) ^ 2 ≤
        8 * (bergeExtremalNumber 3 n (cycleGraph 3) : ℝ) + 2 * (n : ℝ) + 3 := by
      exact_mod_cast sq_le_eight_mul_bergeExtremalNumber_three_cycleGraph_three n
    rw [le_div_iff₀ (by positivity)]
    have hmul : (1 - (2 * (n : ℝ) + 3) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / 8) =
        ((n : ℝ) ^ 2 - (2 * (n : ℝ) + 3)) / 8 := by
      field_simp [hn2_pos.ne']
    linarith
  have hupper : ∀ n : ℕ, 1 ≤ n →
      (bergeExtremalNumber 3 n (cycleGraph 3) : ℝ) / ((n : ℝ) ^ 2 / 8) ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnat : 8 * bergeExtremalNumber 3 n (cycleGraph 3) ≤ n ^ 2 := by
      have h := bergeExtremalNumber_three_cycleGraph_three_le n
      omega
    have hR : 8 * (bergeExtremalNumber 3 n (cycleGraph 3) : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlim_err :
      Tendsto (fun n : ℕ ↦ 1 - (2 * (n : ℝ) + 3) / (n : ℝ) ^ 2) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop (by omega) |>.comp tendsto_natCast_atTop_atTop)
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.add h3)
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_err tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, hlower⟩) (eventually_atTop.mpr ⟨1, hupper⟩)

end DoubledBipartite

/-! ### 3. Ruzsa–Szemerédi Linear Bound and Behrend Lower Bound -/

section RuzsaSzemerediBehrend

/-- The canonical `(6, 3)`-configuration `sixThreeHypergraph` contains a Berge triangle on core
vertices `{3, 4, 5}`. -/
theorem containsBerge_sixThreeHypergraph_cycleGraph_three :
    sixThreeHypergraph.ContainsBerge (cycleGraph 3) := by
  rw [containsBerge_cycleGraph_three_iff]
  refine ⟨(3 : Fin 6), 4, 5, by decide, by decide, by decide,
    {2, 3, 4}, by rw [sixThreeHypergraph_edges_def]; decide,
    {0, 4, 5}, by rw [sixThreeHypergraph_edges_def]; decide,
    {1, 3, 5}, by rw [sixThreeHypergraph_edges_def]; decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Every linear Berge-$C_3$-free `3`-uniform hypergraph has at most `2` hyperedges on every subset
of at most `6` vertices (it is `(6, 3)`-free). -/
theorem IsLinear.card_edges_induce_le_two_of_isBergeFree_cycleGraph_three {V : Type*}
    [DecidableEq V] {H : UniformHypergraph 3 V} (hlin : H.IsLinear)
    (hfree : H.IsBergeFree (cycleGraph 3)) (S : Finset V) (hS : #S ≤ 6) :
    #(H.induce S).edges ≤ 2 := by
  by_contra! h3
  obtain ⟨_, f, hf_emb, _⟩ := exists_sixThreeHypergraph_isEmbed_of_isLinear hlin hS h3
  rcases isEmbed_iff.mp hf_emb with ⟨hinj, hhom⟩
  rcases containsBerge_cycleGraph_three_iff.mp containsBerge_sixThreeHypergraph_cycleGraph_three
    with ⟨a, b, c, hab, hac, hbc, e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23,
      ha₁, hb₁, hb₂, hc₂, ha₃, hc₃⟩
  have he₁' : e₁.image f ∈ H.edges := (mem_induce_edges_iff.mp (hhom.image_mem he₁)).1
  have he₂' : e₂.image f ∈ H.edges := (mem_induce_edges_iff.mp (hhom.image_mem he₂)).1
  have he₃' : e₃.image f ∈ H.edges := (mem_induce_edges_iff.mp (hhom.image_mem he₃)).1
  exact isBergeFree_cycleGraph_three_iff.mp hfree (f a) (f b) (f c)
    (fun h ↦ hab (hinj h)) (fun h ↦ hac (hinj h)) (fun h ↦ hbc (hinj h))
    (e₁.image f) he₁' (e₂.image f) he₂' (e₃.image f) he₃'
    (fun h ↦ h12 (image_injective hinj h))
    (fun h ↦ h13 (image_injective hinj h))
    (fun h ↦ h23 (image_injective hinj h))
    (mem_image_of_mem f ha₁) (mem_image_of_mem f hb₁)
    (mem_image_of_mem f hb₂) (mem_image_of_mem f hc₂)
    (mem_image_of_mem f ha₃) (mem_image_of_mem f hc₃)

/-- **Ruzsa–Szemerédi Linear Berge Triangle Theorem**: for every `ε > 0`, there exists `N₀ : ℕ`
such that every linear Berge-$C_3$-free `3`-uniform hypergraph on `V` with `N₀ ≤ |V|` satisfies
`#H.edges ≤ ε * |V|^2`. -/
theorem ruzsa_szemeredi_linear_berge_triangle.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V →
      ∀ H : UniformHypergraph 3 V, H.IsLinear → H.IsBergeFree (cycleGraph 3) →
        (#H.edges : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, hRS⟩ := ruzsa_szemeredi_six_three.{u} hε
  exact ⟨N₀, fun {V} _ _ hN₀ H hlin hfree ↦
    hRS hN₀ H fun S hS ↦ hlin.card_edges_induce_le_two_of_isBergeFree_cycleGraph_three hfree S hS⟩

/-- Extremal number form of Ruzsa–Szemerédi: for every `ε > 0`, there exists `N₀ : ℕ` such that
`ex_3^{lin}(n, Berge-C_3) ≤ ε * n^2` for all `n ≥ N₀`. -/
theorem linearBergeExtremalNumber_three_cycleGraph_three_le_mul_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨N₀, hRS⟩ := ruzsa_szemeredi_linear_berge_triangle.{0} hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hne : (cycleGraph 3 : SimpleGraph (Fin 3)) ≠ ⊥ := by
    intro h
    have hadj : (cycleGraph 3).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  obtain ⟨H, hlin, hfree, hcard⟩ := exists_isLinear_isBergeFree_card_edges_eq 3 n hne
  rw [← hcard]
  simpa only [Fintype.card_fin] using hRS (by simpa only [Fintype.card_fin] using hn) H hlin hfree

/-- Asymptotic little-`o(n^2)` upper bound: `ex_3^{lin}(n, Berge-C_3) / n^2 → 0` as `n → ∞`. -/
theorem tendsto_linearBergeExtremalNumber_three_cycleGraph_three_div_sq :
    Tendsto (fun n : ℕ ↦
      (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := linearBergeExtremalNumber_three_cycleGraph_three_le_mul_sq (half_pos hε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_right N₀ 1).trans hn
    exact_mod_cast this
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hle := hN₀ n ((le_max_left N₀ 1).trans hn)
  have hdiv : (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) / (n : ℝ) ^ 2 ≤ ε / 2 :=
    (div_le_iff₀ hn2_pos).mpr hle
  have hnonneg : 0 ≤ (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) / (n : ℝ) ^ 2 := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

private noncomputable def behrendSet (N : ℕ) : Finset ℕ :=
  (rothNumberNat_spec N).choose

private lemma behrendSet_subset (N : ℕ) : behrendSet N ⊆ range N :=
  (rothNumberNat_spec N).choose_spec.1

private lemma card_behrendSet (N : ℕ) : #(behrendSet N) = rothNumberNat N :=
  (rothNumberNat_spec N).choose_spec.2.1

private lemma threeAPFree_behrendSet (N : ℕ) : ThreeAPFree (behrendSet N : Set ℕ) :=
  (rothNumberNat_spec N).choose_spec.2.2

private noncomputable def behrendEdge (N : ℕ) (x : Fin N) (a : {a : ℕ // a ∈ behrendSet N}) :
    Finset (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) :=
  {Sum.inl x,
   Sum.inr (Sum.inl ⟨x.val + a.val, by
     have := mem_range.mp (behrendSet_subset N a.property); omega⟩),
   Sum.inr (Sum.inr ⟨x.val + 2 * a.val, by
     have := mem_range.mp (behrendSet_subset N a.property); omega⟩)}

private lemma card_behrendEdge (N : ℕ) (x : Fin N) (a : {a : ℕ // a ∈ behrendSet N}) :
    #(behrendEdge N x a) = 3 := by
  have hne1 : (Sum.inl x : Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) ≠
      Sum.inr (Sum.inl ⟨x.val + a.val, by
        have := mem_range.mp (behrendSet_subset N a.property); omega⟩) := by simp
  have hne2 : (Sum.inl x : Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) ≠
      Sum.inr (Sum.inr ⟨x.val + 2 * a.val, by
        have := mem_range.mp (behrendSet_subset N a.property); omega⟩) := by simp
  have hne3 : (Sum.inr (Sum.inl ⟨x.val + a.val, by
        have := mem_range.mp (behrendSet_subset N a.property); omega⟩) :
        Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) ≠
      Sum.inr (Sum.inr ⟨x.val + 2 * a.val, by
        have := mem_range.mp (behrendSet_subset N a.property); omega⟩) := by simp
  rw [behrendEdge, card_insert_of_notMem, card_pair hne3]
  simp [hne1, hne2]

private lemma behrendEdge_injective (N : ℕ) :
    Function.Injective (fun p : Fin N × {a : ℕ // a ∈ behrendSet N} ↦ behrendEdge N p.1 p.2) := by
  rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ hEq
  dsimp only at hEq
  have hx : Sum.inl x₁ ∈ behrendEdge N x₂ a₂ := hEq ▸ by simp [behrendEdge]
  have hy : (Sum.inr (Sum.inl ⟨x₁.val + a₁.val, by
      have := mem_range.mp (behrendSet_subset N a₁.property); omega⟩) :
      Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) ∈ behrendEdge N x₂ a₂ := hEq ▸ by simp [behrendEdge]
  simp only [behrendEdge, mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, false_or, or_false] at hx hy
  have hy_val := congrArg Fin.val hy
  dsimp only at hy_val
  have hx_val : x₁.val = x₂.val := congrArg Fin.val hx
  exact Prod.ext hx (Subtype.ext (by dsimp only; omega))

/-- Behrend's `3`-AP-free tripartite `3`-uniform hypergraph on `Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)`
with `N * rothNumberNat N` hyperedges, which is linear and Berge-$C_3$-free. -/
noncomputable def behrendLinearThreeHypergraph (N : ℕ) :
    UniformHypergraph 3 (Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)) where
  edges := (univ : Finset (Fin N × {a : ℕ // a ∈ behrendSet N})).map
    ⟨fun p ↦ behrendEdge N p.1 p.2, behrendEdge_injective N⟩
  edge_card _ he := by
    rcases Finset.mem_map.mp he with ⟨⟨x, a⟩, _, rfl⟩
    exact card_behrendEdge N x a

/-- Number of hyperedges of `behrendLinearThreeHypergraph N`. -/
@[simp]
theorem card_edges_behrendLinearThreeHypergraph (N : ℕ) :
    #(behrendLinearThreeHypergraph N).edges = N * rothNumberNat N := by
  rw [behrendLinearThreeHypergraph, card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, card_behrendSet]

/-- `behrendLinearThreeHypergraph N` is linear. -/
theorem isLinear_behrendLinearThreeHypergraph (N : ℕ) :
    (behrendLinearThreeHypergraph N).IsLinear := by
  rw [isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
  rw [behrendLinearThreeHypergraph, Finset.mem_map] at he₁ he₂
  rcases he₁ with ⟨⟨x₁, a₁⟩, _, rfl⟩
  rcases he₂ with ⟨⟨x₂, a₂⟩, _, rfl⟩
  have hcoords : ∀ w, w ∈ behrendEdge N x₁ a₁ → w ∈ behrendEdge N x₂ a₂ →
      (∃ i : Fin N, w = Sum.inl i ∧ i = x₁ ∧ i = x₂) ∨
      (∃ j : Fin (2 * N), w = Sum.inr (Sum.inl j) ∧
        j.val = x₁.val + a₁.val ∧ j.val = x₂.val + a₂.val) ∨
      (∃ k : Fin (3 * N), w = Sum.inr (Sum.inr k) ∧
        k.val = x₁.val + 2 * a₁.val ∧ k.val = x₂.val + 2 * a₂.val) := by
    intro w hw₁ hw₂
    simp only [behrendEdge, mem_insert, mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h
    · exact Or.inl ⟨x₁, rfl, rfl, Fin.ext (congrArg Fin.val (Sum.inl.inj h))⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · have hv := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h))
      exact Or.inr (Or.inl ⟨_, rfl, rfl, by simpa using hv⟩)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · have hv := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
      exact Or.inr (Or.inr ⟨_, rfl, rfl, by simpa using hv⟩)
  rcases hcoords u hu₁ hu₂ with ⟨_, rfl, hu1, hu2⟩ | ⟨_, rfl, hu1, hu2⟩ | ⟨_, rfl, hu1, hu2⟩ <;>
    rcases hcoords v hv₁ hv₂ with ⟨_, rfl, hv1, hv2⟩ | ⟨_, rfl, hv1, hv2⟩ | ⟨_, rfl, hv1, hv2⟩
  · exact huv (by rw [hu1, hv1])
  · have hx : x₁ = x₂ := hu1.symm.trans hu2
    have ha : a₁ = a₂ := Subtype.ext (by
      have := congrArg Fin.val hx
      omega)
    exact hne (by rw [hx, ha])
  · have hx : x₁ = x₂ := hu1.symm.trans hu2
    have ha : a₁ = a₂ := Subtype.ext (by
      have := congrArg Fin.val hx
      omega)
    exact hne (by rw [hx, ha])
  · have hx : x₁ = x₂ := hv1.symm.trans hv2
    have ha : a₁ = a₂ := Subtype.ext (by
      have := congrArg Fin.val hx
      omega)
    exact hne (by rw [hx, ha])
  · exact huv (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega)))
  · have hx : x₁ = x₂ := Fin.ext (by omega)
    have ha : a₁ = a₂ := Subtype.ext (by omega)
    exact hne (by rw [hx, ha])
  · have hx : x₁ = x₂ := hv1.symm.trans hv2
    have ha : a₁ = a₂ := Subtype.ext (by
      have := congrArg Fin.val hx
      omega)
    exact hne (by rw [hx, ha])
  · have hx : x₁ = x₂ := Fin.ext (by omega)
    have ha : a₁ = a₂ := Subtype.ext (by omega)
    exact hne (by rw [hx, ha])
  · exact huv (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega)))

/-- `behrendLinearThreeHypergraph N` is Berge-$C_3$-free because a Berge triangle produces a
non-trivial `3`-term arithmetic progression inside the Behrend set. -/
theorem isBergeFree_behrendLinearThreeHypergraph (N : ℕ) :
    (behrendLinearThreeHypergraph N).IsBergeFree (cycleGraph 3) := by
  rw [isBergeFree_cycleGraph_three_iff]
  intro v₁ v₂ v₃ hv12 hv13 hv23 e₁ he₁ e₂ he₂ e₃ he₃ he12 he13 he23
    hv1_1 hv2_1 hv2_2 hv3_2 hv1_3 hv3_3
  rw [behrendLinearThreeHypergraph, Finset.mem_map] at he₁ he₂ he₃
  rcases he₁ with ⟨⟨x₁, a₁⟩, _, rfl⟩
  rcases he₂ with ⟨⟨x₂, a₂⟩, _, rfl⟩
  rcases he₃ with ⟨⟨x₃, a₃⟩, _, rfl⟩
  dsimp only [Function.Embedding.coeFn_mk] at hv1_1 hv2_1 hv2_2 hv3_2 hv1_3 hv3_3 he12 he13 he23
  have hmem₀ : ∀ {i x : Fin N} {a : {a : ℕ // a ∈ behrendSet N}},
      Sum.inl i ∈ behrendEdge N x a → i = x := by
    intro i x a h
    simp only [behrendEdge, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false] at h
    exact h
  have hmem₁ : ∀ {j : Fin (2 * N)} {x : Fin N} {a : {a : ℕ // a ∈ behrendSet N}},
      Sum.inr (Sum.inl j) ∈ behrendEdge N x a → j.val = x.val + a.val := by
    intro j x a h
    simp only [behrendEdge, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
      Sum.inl.injEq, false_or, or_false] at h
    exact congrArg Fin.val h
  have hmem₂ : ∀ {k : Fin (3 * N)} {x : Fin N} {a : {a : ℕ // a ∈ behrendSet N}},
      Sum.inr (Sum.inr k) ∈ behrendEdge N x a → k.val = x.val + 2 * a.val := by
    intro k x a h
    simp only [behrendEdge, mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq,
      false_or] at h
    exact congrArg Fin.val h
  have hAP := threeAPFree_behrendSet N
  have hno_ap : ∀ {x₀ x₁₂ x₀₂ : Fin N} {a₀ a₁₂ a₀₂ : {a : ℕ // a ∈ behrendSet N}},
      x₀ = x₀₂ → x₀.val + a₀.val = x₁₂.val + a₁₂.val →
      x₀₂.val + 2 * a₀₂.val = x₁₂.val + 2 * a₁₂.val →
      x₀ = x₀₂ ∧ a₀ = a₀₂ := by
    intro x₀ x₁₂ x₀₂ a₀ a₁₂ a₀₂ hx h1 h2
    have hx_val : x₀.val = x₀₂.val := congrArg Fin.val hx
    have hsum : a₀.val + a₁₂.val = a₀₂.val + a₀₂.val := by omega
    exact ⟨hx, Subtype.ext (hAP a₀.property a₀₂.property a₁₂.property hsum)⟩
  rcases v₁ with i₁ | (j₁ | k₁) <;> rcases v₂ with i₂ | (j₂ | k₂) <;>
    rcases v₃ with i₃ | (j₃ | k₃)
  · exact hv12 (congrArg Sum.inl ((hmem₀ hv1_1).trans (hmem₀ hv2_1).symm))
  · exact hv12 (congrArg Sum.inl ((hmem₀ hv1_1).trans (hmem₀ hv2_1).symm))
  · exact hv12 (congrArg Sum.inl ((hmem₀ hv1_1).trans (hmem₀ hv2_1).symm))
  · exact hv13 (congrArg Sum.inl ((hmem₀ hv1_3).trans (hmem₀ hv3_3).symm))
  · exact hv23 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv2_2).trans (hmem₁ hv3_2).symm)))
  · rcases hno_ap ((hmem₀ hv1_1).symm.trans (hmem₀ hv1_3))
        ((hmem₁ hv2_1).symm.trans (hmem₁ hv2_2)) ((hmem₂ hv3_3).symm.trans (hmem₂ hv3_2))
      with ⟨hx, ha⟩
    exact he13 (by rw [hx, ha])
  · exact hv13 (congrArg Sum.inl ((hmem₀ hv1_3).trans (hmem₀ hv3_3).symm))
  · rcases hno_ap ((hmem₀ hv1_3).symm.trans (hmem₀ hv1_1))
        ((hmem₁ hv3_3).symm.trans (hmem₁ hv3_2)) ((hmem₂ hv2_1).symm.trans (hmem₂ hv2_2))
      with ⟨hx, ha⟩
    exact he13 (by rw [hx, ha])
  · exact hv23 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv2_2).trans (hmem₂ hv3_2).symm)))
  · exact hv23 (congrArg Sum.inl ((hmem₀ hv2_2).trans (hmem₀ hv3_2).symm))
  · exact hv13 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv1_3).trans (hmem₁ hv3_3).symm)))
  · rcases hno_ap ((hmem₀ hv2_1).symm.trans (hmem₀ hv2_2))
        ((hmem₁ hv1_1).symm.trans (hmem₁ hv1_3)) ((hmem₂ hv3_2).symm.trans (hmem₂ hv3_3))
      with ⟨hx, ha⟩
    exact he12 (by rw [hx, ha])
  · exact hv12 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv1_1).trans (hmem₁ hv2_1).symm)))
  · exact hv12 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv1_1).trans (hmem₁ hv2_1).symm)))
  · exact hv12 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv1_1).trans (hmem₁ hv2_1).symm)))
  · rcases hno_ap ((hmem₀ hv3_3).symm.trans (hmem₀ hv3_2))
        ((hmem₁ hv1_3).symm.trans (hmem₁ hv1_1)) ((hmem₂ hv2_2).symm.trans (hmem₂ hv2_1))
      with ⟨hx, ha⟩
    exact he23 (by rw [hx, ha])
  · exact hv13 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv1_3).trans (hmem₁ hv3_3).symm)))
  · exact hv23 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv2_2).trans (hmem₂ hv3_2).symm)))
  · exact hv23 (congrArg Sum.inl ((hmem₀ hv2_2).trans (hmem₀ hv3_2).symm))
  · rcases hno_ap ((hmem₀ hv2_2).symm.trans (hmem₀ hv2_1))
        ((hmem₁ hv3_2).symm.trans (hmem₁ hv3_3)) ((hmem₂ hv1_1).symm.trans (hmem₂ hv1_3))
      with ⟨hx, ha⟩
    exact he12 (by rw [hx, ha])
  · exact hv13 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv1_3).trans (hmem₂ hv3_3).symm)))
  · rcases hno_ap ((hmem₀ hv3_2).symm.trans (hmem₀ hv3_3))
        ((hmem₁ hv2_2).symm.trans (hmem₁ hv2_1)) ((hmem₂ hv1_3).symm.trans (hmem₂ hv1_1))
      with ⟨hx, ha⟩
    exact he23 (by rw [hx, ha])
  · exact hv23 (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ((hmem₁ hv2_2).trans (hmem₁ hv3_2).symm)))
  · exact hv13 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv1_3).trans (hmem₂ hv3_3).symm)))
  · exact hv12 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv1_1).trans (hmem₂ hv2_1).symm)))
  · exact hv12 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv1_1).trans (hmem₂ hv2_1).symm)))
  · exact hv12 (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext ((hmem₂ hv1_1).trans (hmem₂ hv2_1).symm)))

private def behrendFinEmb (N n : ℕ) (hNn : 6 * N ≤ n) :
    Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N) ↪ Fin n :=
  ((Equiv.sumCongr (Equiv.refl (Fin N)) finSumFinEquiv).trans finSumFinEquiv).toEmbedding.trans
    ((finCongr (by omega : N + (2 * N + 3 * N) = 6 * N)).toEmbedding.trans (Fin.castLEEmb hNn))

/-- **Behrend Lower Bound for Linear Berge Triangles**: there exist constants `c > 0` and `N₀ : ℕ`
such that for every `n ≥ N₀`,
`n ^ (2 - c / Real.sqrt (Real.log n)) < linearBergeExtremalNumber 3 n (cycleGraph 3)`. -/
theorem behrend_linear_berge_triangle_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ (2 - c / Real.sqrt (Real.log n)) <
        (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) := by
  refine ⟨13, by norm_num, max 12 (Nat.ceil (Real.exp 2) + 1), fun n hn ↦ ?_⟩
  have hn12 : 12 ≤ n := (le_max_left _ _).trans hn
  have hn_exp : Real.exp 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
  let N : ℕ := n / 6
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hNn : 6 * N ≤ n := by dsimp only [N]; omega
  have hn_le_12N : n ≤ 12 * N := by dsimp only [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ι := behrendFinEmb N n hNn
  let H : UniformHypergraph 3 (Fin n) := (behrendLinearThreeHypergraph N).map ι
  have hlin : H.IsLinear := (isLinear_behrendLinearThreeHypergraph N).mapEmb ι
  have hfree : H.IsBergeFree (cycleGraph 3) := by
    rw [isBergeFree_cycleGraph_three_iff]
    intro v₁ v₂ v₃ hv12 hv13 hv23 e₁ he₁ e₂ he₂ e₃ he₃ he12 he13 he23
      hv1_1 hv2_1 hv2_2 hv3_2 hv1_3 hv3_3
    rw [mem_map_edges] at he₁ he₂ he₃
    rcases he₁ with ⟨f₁, hf₁, rfl⟩
    rcases he₂ with ⟨f₂, hf₂, rfl⟩
    rcases he₃ with ⟨f₃, hf₃, rfl⟩
    rcases Finset.mem_map.mp hv1_1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv2_1 with ⟨u₂, hu₂, rfl⟩
    rcases Finset.mem_map.mp hv3_2 with ⟨u₃, hu₃, rfl⟩
    exact isBergeFree_cycleGraph_three_iff.mp (isBergeFree_behrendLinearThreeHypergraph N)
      u₁ u₂ u₃ (fun h ↦ hv12 (congrArg ι h)) (fun h ↦ hv13 (congrArg ι h))
      (fun h ↦ hv23 (congrArg ι h)) f₁ hf₁ f₂ hf₂ f₃ hf₃
      (fun h ↦ he12 (congrArg (·.map ι) h)) (fun h ↦ he13 (congrArg (·.map ι) h))
      (fun h ↦ he23 (congrArg (·.map ι) h))
      hu₁ hu₂ ((Finset.mem_map' ι).mp hv2_2) hu₃
      ((Finset.mem_map' ι).mp hv1_3) ((Finset.mem_map' ι).mp hv3_3)
  have hcard_le : N * rothNumberNat N ≤ linearBergeExtremalNumber 3 n (cycleGraph 3) := by
    have h := hlin.card_edges_le_linearBergeExtremalNumber hfree
    simpa [H, card_edges_map, card_edges_behrendLinearThreeHypergraph] using h
  have hroth_lb : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤
      (rothNumberNat N : ℝ) := Behrend.roth_lower_bound (N := N)
  have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp only [N]; omega : N ≤ n)
  have hlog_N_le_n : Real.log (N : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hN_pos hN_le_n
  have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt hlog_N_le_n
  have hexp_ge : Real.exp (-4 * Real.sqrt (Real.log (n : ℝ))) ≤
      Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlog2_le : 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hn_exp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_gt_one : 1 < Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hexp1_gt_two : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero)
    linarith
  have hexp4_gt_12 : (12 : ℝ) < Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ hexp1_gt_two (by norm_num) (by norm_num)
    have heq : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    linarith [show (12 : ℝ) < (2 : ℝ) ^ 4 by norm_num]
  have hlog12_lt_4 : Real.log (12 : ℝ) < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp4_gt_12
  have harg_lt :
      2 * Real.log 12 + 4 * Real.sqrt (Real.log (n : ℝ)) < 13 * Real.sqrt (Real.log (n : ℝ)) := by
    nlinarith
  have hexp_lt : Real.exp (-13 * Real.sqrt (Real.log (n : ℝ))) <
      (1 / 12 : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (n : ℝ))) := by
    have h12 : (1 / 12 : ℝ) ^ 2 = Real.exp (-(2 * Real.log 12)) := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by norm_num), ← sq, one_div, inv_pow]
    rw [h12, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hrpow_eq : (n : ℝ) ^ (2 - 13 / Real.sqrt (Real.log (n : ℝ))) =
      (n : ℝ) ^ 2 * Real.exp (-13 * Real.sqrt (Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_sub]
    have hsne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
      (by linarith : 0 < Real.sqrt (Real.log (n : ℝ))).ne'
    have hdiv : Real.log (n : ℝ) * (13 / Real.sqrt (Real.log (n : ℝ))) =
        13 * Real.sqrt (Real.log (n : ℝ)) := by
      calc Real.log (n : ℝ) * (13 / Real.sqrt (Real.log (n : ℝ)))
          = 13 * ((Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) /
              Real.sqrt (Real.log (n : ℝ))) := by
            rw [Real.mul_self_sqrt hlog_pos.le]; ring
        _ = 13 * Real.sqrt (Real.log (n : ℝ)) := by
            rw [mul_div_cancel_right₀ _ hsne]
    rw [hdiv, neg_mul, sub_eq_add_neg, Real.exp_add,
      show Real.log (n : ℝ) * 2 = 2 * Real.log (n : ℝ) by ring,
      two_mul (Real.log (n : ℝ)), Real.exp_add, Real.exp_log hn_pos, ← sq]
  have hn_sq_le : (n : ℝ) ^ 2 / 144 ≤ (N : ℝ) ^ 2 := by
    have h12 : (n : ℝ) ≤ 12 * (N : ℝ) := by exact_mod_cast hn_le_12N
    nlinarith
  have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  calc (n : ℝ) ^ (2 - 13 / Real.sqrt (Real.log (n : ℝ)))
      = (n : ℝ) ^ 2 * Real.exp (-13 * Real.sqrt (Real.log (n : ℝ))) := hrpow_eq
    _ < (n : ℝ) ^ 2 * ((1 / 12 : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (n : ℝ)))) :=
        mul_lt_mul_of_pos_left hexp_lt hn2_pos
    _ = ((n : ℝ) ^ 2 / 144) * Real.exp (-4 * Real.sqrt (Real.log (n : ℝ))) := by ring
    _ ≤ (N : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) :=
        mul_le_mul hn_sq_le hexp_ge (Real.exp_pos _).le (sq_nonneg _)
    _ = (N : ℝ) * ((N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ)))) := by ring
    _ ≤ (N : ℝ) * (rothNumberNat N : ℝ) := mul_le_mul_of_nonneg_left hroth_lb hN_pos.le
    _ ≤ (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) := by exact_mod_cast hcard_le

end RuzsaSzemerediBehrend
end TauCeti.UniformHypergraph
