module

public import PaperLib.Combinatorics.ExtremalGraphTheory.LongCycleCliques
public import PaperLib.Combinatorics.Hypergraph.BergeCycleBound
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Positivity

/-!
# The Füredi–Kostochka–Luo Theorem for Berge-Cycle-Free Uniform Hypergraphs

This module proves the König–Hall matching reduction from Berge-`C_{≥ k}`-free `r`-uniform
hypergraphs to a pair of spanning subgraphs `G₁ ≤ G₀` with `G₀.IsLongCycleFree k`, the
Füredi–Kostochka–Luo extremal bound (`card_edges_mul_le_of_isBergeFree_cycleGraph` and its real
division form `card_edges_le_div_mul_choose_of_isBergeFree_cycleGraph`), and witnesses on
`complete 3 (Fin 5)`.

## Main declarations

* `TauCeti.UniformHypergraph.exists_subgraphs_isLongCycleFree_card_edges_le`: König–Hall matching
  reduction yielding `G₁ ≤ G₀` with `G₀.IsLongCycleFree k` and
  `#H.edges ≤ #(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset)`.
* `TauCeti.UniformHypergraph.card_edges_mul_le_of_isBergeFree_cycleGraph`: integer form
  `(k - 2) * #H.edges ≤ (Fintype.card V - 1) * (k - 1).choose r`.
* `TauCeti.UniformHypergraph.card_edges_le_div_mul_choose_of_isBergeFree_cycleGraph`: real form
  `(#H.edges : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / ((k : ℝ) - 2) * ((k - 1).choose r : ℝ)`.
* `Hypergraph.complete_three_fin5_card_edges_mul_eq`: sharpness equality on
  `complete 3 (Fin 5)` at `r = 3`, `k = 6`.

## Source correspondence

* `subsec:hg_berge_cycle_extremal`, `lem:hg_konig_hall_hypergraph_reduction`,
  `thm:hg_furedi_kostochka_luo`, `rem:hg_fkl_fin5_sharpness`.

## References

* Lihua Feng, Lu Lu, Tingzeng Wu, *Spectral extremal hypergraphs without long Berge cycles*,
  arXiv:2609.25030 (2026) (source licensed under CC0 1.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### König–Hall matching reduction to long-cycle-free graph pairs -/

section KonigHallReduction

private def finsetGraph {V : Type*} (P : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ P
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance finsetGraph_decidableRel {V : Type*} [DecidableEq V]
    (P : Finset (Sym2 V)) : DecidableRel (finsetGraph P).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma finsetGraph_adj_iff {V : Type*} {P : Finset (Sym2 V)} {u v : V} :
    (finsetGraph P).Adj u v ↔ u ≠ v ∧ s(u, v) ∈ P := by rfl

private lemma finsetGraph_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (Sym2 V)) (hnd : ∀ p ∈ P, ¬ p.IsDiag) :
    (finsetGraph P).edgeFinset = P := by
  ext p; refine Sym2.ind (fun u v ↦ ?_) p
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, finsetGraph_adj_iff]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨fun h ↦ hnd s(u, v) hp (Sym2.mk_isDiag_iff.mpr h), hp⟩⟩

private lemma finsetGraph_mono {V : Type*} {P₁ P₂ : Finset (Sym2 V)} (hsub : P₁ ⊆ P₂) :
    finsetGraph P₁ ≤ finsetGraph P₂ :=
  fun _ _ h ↦ ⟨h.1, hsub h.2⟩

private def PairIn {V : Type*} (p : Sym2 V) (e : Finset V) : Prop := ∀ x ∈ p, x ∈ e

private lemma pairIn_mk_iff {V : Type*} {u v : V} {e : Finset V} :
    PairIn s(u, v) e ↔ u ∈ e ∧ v ∈ e :=
  ⟨fun h ↦ ⟨h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)⟩,
   fun h _ hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ h.1) (· ▸ h.2)⟩

private def IsMatching {r : ℕ} {V : Type*} (H : UniformHypergraph r V)
    (M : Finset (Finset V × Sym2 V)) : Prop :=
  (∀ m ∈ M, m.1 ∈ H.edges ∧ ¬ m.2.IsDiag ∧ PairIn m.2 m.1) ∧
    (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁.1 = m₂.1 → m₁ = m₂) ∧
    (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁.2 = m₂.2 → m₁ = m₂)

private lemma isMatching_empty {r : ℕ} {V : Type*} (H : UniformHypergraph r V) :
    IsMatching H ∅ := ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
  fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

private lemma isMatching_insert_of_notMem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V × Sym2 V)} (hM : IsMatching H M)
    {e : Finset V} {p : Sym2 V} (he : e ∈ H.edges) (hnd : ¬ p.IsDiag) (hpe : PairIn p e)
    (he_not : e ∉ M.image Prod.fst) (hp_not : p ∉ M.image Prod.snd) :
    IsMatching H (insert (e, p) M) ∧ #M < #(insert (e, p) M) := by
  refine ⟨⟨fun m hm ↦ ?_, fun m₁ hm₁ m₂ hm₂ h1 ↦ ?_, fun m₁ hm₁ m₂ hm₂ h2 ↦ ?_⟩, ?_⟩
  · rcases mem_insert.mp hm with rfl | hmM
    · exact ⟨he, hnd, hpe⟩
    · exact hM.1 m hmM
  · rcases mem_insert.mp hm₁ with rfl | h1M <;> rcases mem_insert.mp hm₂ with rfl | h2M
    · rfl
    · exact absurd (mem_image.mpr ⟨m₂, h2M, h1.symm⟩) he_not
    · exact absurd (mem_image.mpr ⟨m₁, h1M, h1⟩) he_not
    · exact hM.2.1 m₁ h1M m₂ h2M h1
  · rcases mem_insert.mp hm₁ with rfl | h1M <;> rcases mem_insert.mp hm₂ with rfl | h2M
    · rfl
    · exact absurd (mem_image.mpr ⟨m₂, h2M, h2.symm⟩) hp_not
    · exact absurd (mem_image.mpr ⟨m₁, h1M, h2⟩) hp_not
    · exact hM.2.2 m₁ h1M m₂ h2M h2
  · have hnm : (e, p) ∉ M := fun h ↦ he_not (mem_image.mpr ⟨_, h, rfl⟩)
    rw [card_insert_of_notMem hnm]; omega

private lemma isMatching_replace_swap {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V × Sym2 V)} (hM : IsMatching H M)
    {e₂ : Finset V} {p₀ p₁ : Sym2 V} (hin : (e₂, p₀) ∈ M)
    (hnd : ¬ p₁.IsDiag) (hpe : PairIn p₁ e₂) (hp_not : p₁ ∉ M.image Prod.snd) :
    let M' := insert (e₂, p₁) (M.erase (e₂, p₀))
    IsMatching H M' ∧ #M' = #M ∧ M'.image Prod.fst = M.image Prod.fst ∧
      M'.image Prod.snd = insert p₁ ((M.image Prod.snd).erase p₀) := by
  intro M'
  have h1 : ∀ m ∈ M', m.1 ∈ H.edges ∧ ¬ m.2.IsDiag ∧ PairIn m.2 m.1 := fun m hm ↦ by
    rcases mem_insert.mp hm with rfl | hme
    · exact ⟨(hM.1 _ hin).1, hnd, hpe⟩
    · exact hM.1 m (mem_erase.mp hme).2
  have h2 : ∀ m₁ ∈ M', ∀ m₂ ∈ M', m₁.1 = m₂.1 → m₁ = m₂ := fun m₁ hm₁ m₂ hm₂ hEq ↦ by
    rcases mem_insert.mp hm₁ with rfl | h1e <;> rcases mem_insert.mp hm₂ with rfl | h2e
    · rfl
    · have := hM.2.1 _ hin _ (mem_erase.mp h2e).2 hEq
      exact ((mem_erase.mp h2e).1 this.symm).elim
    · have := hM.2.1 _ hin _ (mem_erase.mp h1e).2 hEq.symm
      exact ((mem_erase.mp h1e).1 this.symm).elim
    · exact hM.2.1 m₁ (mem_erase.mp h1e).2 m₂ (mem_erase.mp h2e).2 hEq
  have h3 : ∀ m₁ ∈ M', ∀ m₂ ∈ M', m₁.2 = m₂.2 → m₁ = m₂ := fun m₁ hm₁ m₂ hm₂ hEq ↦ by
    rcases mem_insert.mp hm₁ with rfl | h1e <;> rcases mem_insert.mp hm₂ with rfl | h2e
    · rfl
    · exact (hp_not (mem_image.mpr ⟨m₂, (mem_erase.mp h2e).2, hEq.symm⟩)).elim
    · exact (hp_not (mem_image.mpr ⟨m₁, (mem_erase.mp h1e).2, hEq⟩)).elim
    · exact hM.2.2 m₁ (mem_erase.mp h1e).2 m₂ (mem_erase.mp h2e).2 hEq
  have hnot_mem : (e₂, p₁) ∉ M.erase (e₂, p₀) := fun h ↦
    hp_not (mem_image.mpr ⟨_, (mem_erase.mp h).2, rfl⟩)
  have hcard : #M' = #M := by
    rw [card_insert_of_notMem hnot_mem, card_erase_of_mem hin]
    have := card_pos.mpr ⟨_, hin⟩; omega
  have hfst : M'.image Prod.fst = M.image Prod.fst := by
    ext e; simp only [M', mem_image, mem_insert, mem_erase, ne_eq]
    constructor
    · rintro ⟨m, rfl | ⟨_, hmM⟩, rfl⟩
      · exact ⟨(e₂, p₀), hin, rfl⟩
      · exact ⟨m, hmM, rfl⟩
    · rintro ⟨m, hmM, rfl⟩
      by_cases hm_eq : m = (e₂, p₀)
      · exact ⟨(e₂, p₁), Or.inl rfl, by rw [hm_eq]⟩
      · exact ⟨m, Or.inr ⟨hm_eq, hmM⟩, rfl⟩
  have hsnd : M'.image Prod.snd = insert p₁ ((M.image Prod.snd).erase p₀) := by
    ext q; simp only [M', mem_image, mem_insert, mem_erase, ne_eq]
    constructor
    · rintro ⟨m, hmem, rfl⟩
      rcases hmem with rfl | ⟨hne, hmM⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun hq ↦ hne (hM.2.2 _ hmM _ hin hq), m, hmM, rfl⟩
    · rintro (hEq | ⟨hq, m, hmM, rfl⟩)
      · exact ⟨(e₂, p₁), Or.inl rfl, hEq.symm⟩
      · exact ⟨m, Or.inr ⟨fun h ↦ hq (congrArg Prod.snd h), hmM⟩, rfl⟩
  exact ⟨⟨h1, h2, h3⟩, hcard, hfst, hsnd⟩

private inductive ReachEdgeAt {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (M : Finset (Finset V × Sym2 V)) : ℕ → Finset V → Prop
  | base {e : Finset V} (he : e ∈ H.edges) (hnot : e ∉ M.image Prod.fst) :
      ReachEdgeAt H M 0 e
  | step {n : ℕ} {e₁ e₂ : Finset V} {p : Sym2 V} (h1 : ReachEdgeAt H M n e₁)
      (hnd : ¬ p.IsDiag) (hpe1 : PairIn p e₁) (hinM : (e₂, p) ∈ M) :
      ReachEdgeAt H M (n + 1) e₂

private lemma reachEdgeAt_mem_edges {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V × Sym2 V)} (hM : IsMatching H M)
    {n : ℕ} {e : Finset V} (h : ReachEdgeAt H M n e) : e ∈ H.edges := by
  induction h with
  | base he _ => exact he
  | step _ _ _ hinM => exact (hM.1 _ hinM).1

private lemma exists_min_reachEdgeAt {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V × Sym2 V)} {n : ℕ} {e : Finset V}
    (h : ReachEdgeAt H M n e) :
    ∃ m ≤ n, ReachEdgeAt H M m e ∧
      ∀ k < m, ¬ ReachEdgeAt H M k e := by
  classical
  let m := Nat.find (⟨n, h⟩ : ∃ m, ReachEdgeAt H M m e)
  exact ⟨m, Nat.find_min' ⟨n, h⟩ h, Nat.find_spec (⟨n, h⟩ : ∃ m, ReachEdgeAt H M m e),
    fun k hk ↦ Nat.find_min (⟨n, h⟩ : ∃ m, ReachEdgeAt H M m e) hk⟩

private lemma exists_augmenting_of_reachEdgeAt {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} :
    ∀ (n : ℕ) {M : Finset (Finset V × Sym2 V)} {e : Finset V},
      IsMatching H M → ReachEdgeAt H M n e →
      ∀ p : Sym2 V, ¬ p.IsDiag → PairIn p e → p ∉ M.image Prod.snd →
      ∃ M' : Finset (Finset V × Sym2 V), IsMatching H M' ∧ #M < #M' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M e hM he p hnd hpe hp_not
    obtain ⟨m, hmn, hm_reach, hm_min⟩ := exists_min_reachEdgeAt he
    rcases hm_reach with ⟨he_mem, hnot⟩ | ⟨h1, hnd₀, hpe₁, hinM⟩
    · exact ⟨insert (e, p) M, isMatching_insert_of_notMem hM he_mem hnd hpe hnot hp_not⟩
    · rename_i m₀ e₁ p₀
      have he1_ne : ∀ l ≤ m₀, ∀ y, ReachEdgeAt H M l y → y ≠ e := fun l hl y hy heq ↦
        hm_min l (by omega) (heq ▸ hy)
      by_cases hp01 : p₀ = p
      · rw [hp01] at hinM; exact absurd (mem_image.mpr ⟨_, hinM, rfl⟩) hp_not
      · let M₁ := insert (e, p) (M.erase (e, p₀))
        have hswap := isMatching_replace_swap hM hinM hnd hpe hp_not
        have hM₁ : IsMatching H M₁ := hswap.1
        have hcard₁ : #M₁ = #M := hswap.2.1
        have hfst₁ : M₁.image Prod.fst = M.image Prod.fst := hswap.2.2.1
        have hsnd₁ : M₁.image Prod.snd = insert p ((M.image Prod.snd).erase p₀) := hswap.2.2.2
        have hlift : ∀ {k : ℕ} {x : Finset V}, k ≤ m₀ → ReachEdgeAt H M k x →
            ReachEdgeAt H M₁ k x := by
          intro k x hk hkx
          induction hkx with
          | base hx hnot =>
            exact ReachEdgeAt.base hx (hfst₁ ▸ hnot)
          | @step k₀ x₁ x₂ q hx hqnd hqx hqin ihx =>
            have hne : x₂ ≠ e := he1_ne (k₀ + 1) hk x₂ (ReachEdgeAt.step hx hqnd hqx hqin)
            have hqin₁ : (x₂, q) ∈ M₁ := mem_insert.mpr (Or.inr (mem_erase.mpr
              ⟨fun hEq ↦ hne (congrArg Prod.fst hEq), hqin⟩))
            exact ReachEdgeAt.step (ihx (by omega)) hqnd hqx hqin₁
        obtain ⟨M', hM', hlt'⟩ := ih m₀ (by omega) hM₁ (hlift le_rfl h1) p₀ hnd₀ hpe₁
          (by
            intro hmem
            rw [hsnd₁, mem_insert, mem_erase] at hmem
            rcases hmem with hEq | ⟨hne, _⟩
            · exact hp01 hEq
            · exact hne rfl)
        exact ⟨M', hM', hcard₁ ▸ hlt'⟩

/-- **König–Hall hypergraph-to-graph reduction**: if a finite `r`-uniform hypergraph `H` (`1 ≤ r`)
is Berge-`cycleGraph ℓ`-free for all `ℓ ≥ k`, then there exist simple graphs `G₁ ≤ G₀` on `V` such
that `G₀` is `k`-long-cycle-free and
`#H.edges ≤ #(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset)`. -/
theorem exists_subgraphs_isLongCycleFree_card_edges_le {r k : ℕ} (hr : 1 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (SimpleGraph.cycleGraph ℓ)) :
    ∃ (G₀ G₁ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (_ : DecidableRel G₁.Adj),
      G₁ ≤ G₀ ∧ G₀.IsLongCycleFree k ∧
        #H.edges ≤ #(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset) := by
  classical
  let matchings : Finset (Finset (Finset V × Sym2 V)) :=
    (H.edges ×ˢ (Finset.univ : Finset (Sym2 V))).powerset.filter (IsMatching H)
  have hempty : ∅ ∈ matchings :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isMatching_empty H⟩
  obtain ⟨M, hM_mem, hM_max⟩ := exists_max_image matchings Finset.card ⟨∅, hempty⟩
  have hM : IsMatching H M := (mem_filter.mp hM_mem).2
  have hmax : ∀ M' : Finset (Finset V × Sym2 V), IsMatching H M' → #M' ≤ #M := fun M' hM' ↦ by
    refine hM_max M' (mem_filter.mpr ⟨mem_powerset.mpr fun m hm ↦ ?_, hM'⟩)
    exact mem_product.mpr ⟨(hM'.1 m hm).1, mem_univ _⟩
  let P₀ : Finset (Sym2 V) := M.image Prod.snd
  let E_star : Finset (Finset V) := H.edges.filter fun e ↦ ∃ n, ReachEdgeAt H M n e
  let P_star : Finset (Sym2 V) := P₀.filter fun p ↦ ∃ e ∈ E_star, (e, p) ∈ M
  have hP₀_nd : ∀ p ∈ P₀, ¬ p.IsDiag := fun p hp ↦ by
    rcases mem_image.mp hp with ⟨m, hmM, rfl⟩
    exact (hM.1 m hmM).2.1
  have hP_star_nd : ∀ p ∈ P_star, ¬ p.IsDiag := fun p hp ↦ hP₀_nd p (mem_filter.mp hp).1
  let G₀ : SimpleGraph V := finsetGraph P₀
  let G₁ : SimpleGraph V := finsetGraph P_star
  have hle : G₁ ≤ G₀ := finsetGraph_mono (filter_subset _ _)
  have hG₀_free : G₀.IsLongCycleFree k := by
    intro u c hc
    by_contra hlen_ge
    let ℓ := c.length
    have hℓ_ge : k ≤ ℓ := by omega
    have hℓ3 : 3 ≤ ℓ := by have := hc.three_le_length; omega
    have hne0 : NeZero ℓ := ⟨by omega⟩
    let _ : NeZero ℓ := hne0
    have hinj_v : Function.Injective (fun i : Fin ℓ ↦ c.getVert i.val) := fun i j hEq ↦
      Fin.ext (hc.getVert_injOn' i.isLt j.isLt hEq)
    let v : Fin ℓ ↪ V := ⟨fun i ↦ c.getVert i.val, hinj_v⟩
    have hedge_adj : ∀ i : Fin ℓ, G₀.Adj (v i) (v (i + 1)) := fun i ↦ by
      have hi_lt : i.val < c.length := i.isLt
      change G₀.Adj (c.getVert i.val) (c.getVert (i + 1 : Fin ℓ).val)
      by_cases hlast : i.val + 1 = ℓ
      · have h1 : (i + 1 : Fin ℓ).val = 0 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ), hlast, Nat.mod_self]
        have hadj := c.adj_getVert_succ hi_lt
        rw [show i.val + 1 = c.length by exact hlast, SimpleGraph.Walk.getVert_length] at hadj
        rw [h1, SimpleGraph.Walk.getVert_zero]; exact hadj
      · have hlt1 : i.val + 1 < ℓ := by omega
        have h1 : (i + 1 : Fin ℓ).val = i.val + 1 := Fin.val_add_one_of_lt' hlt1
        rw [h1]; exact c.adj_getVert_succ hi_lt
    have hedge_mem : ∀ i : Fin ℓ, s(v i, v (i + 1)) ∈ P₀ := fun i ↦ (hedge_adj i).2
    have hex_e : ∀ i : Fin ℓ, ∃ e : Finset V, (e, s(v i, v (i + 1))) ∈ M := fun i ↦ by
      rcases mem_image.mp (hedge_mem i) with ⟨⟨e, q⟩, hmM, hEq⟩
      dsimp only at hEq; exact ⟨e, hEq ▸ hmM⟩
    choose eFun heFun using hex_e
    have he_inj :
        Function.Injective (fun i : Fin ℓ ↦ (⟨eFun i, (hM.1 _ (heFun i)).1⟩ : H.edges)) :=
      fun i j hEq ↦ by
        have h1 : eFun i = eFun j := Subtype.mk.inj hEq
        have hm := hM.2.1 _ (heFun i) _ (heFun j) h1
        have hsym : s(v i, v (i + 1)) = s(v j, v (j + 1)) := congrArg Prod.snd hm
        rcases Sym2.eq_iff.mp hsym with ⟨hij, _⟩ | ⟨hij, hji⟩
        · exact v.injective hij
        · have hi_eq : i = j + 1 := v.injective hij
          have hj_eq : i + 1 = j := v.injective hji
          have h2 : (1 : Fin ℓ) + 1 = 0 := by
            have hadd : j + ((1 : Fin ℓ) + 1) = j + 0 := by
              rw [← add_assoc, ← hi_eq, hj_eq, add_zero]
            exact add_left_cancel hadd
          have h2val := congrArg Fin.val h2
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ),
            Nat.mod_eq_of_lt (by omega : 2 < ℓ), Fin.val_zero] at h2val
          omega
    have hinc : ∀ i : Fin ℓ,
        v i ∈ (eFun i) ∧ v (i + 1) ∈ (eFun i) := fun i ↦
      pairIn_mk_iff.mp (hM.1 _ (heFun i)).2.2
    exact (isBergeFree_cycleGraph_iff hℓ3).mp (hfree ℓ hℓ_ge)
      ⟨v, ⟨fun i ↦ ⟨eFun i, (hM.1 _ (heFun i)).1⟩, he_inj⟩, hinc⟩
  have hE_star_sub : ∀ e ∈ E_star, e ∈ (G₁.cliqueFinset r) := fun e he ↦ by
    obtain ⟨heH, n, hn_reach⟩ := mem_filter.mp he
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    refine ⟨fun u hu v hv huv ↦ ⟨huv, ?_⟩, H.edge_card e heH⟩
    have hnd : ¬ s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    have hpe : PairIn s(u, v) e := pairIn_mk_iff.mpr ⟨hu, hv⟩
    have hp_mem : s(u, v) ∈ P₀ := by
      by_contra hp_not
      obtain ⟨M', hM', hlt⟩ :=
        exists_augmenting_of_reachEdgeAt n hM hn_reach s(u, v) hnd hpe hp_not
      have := hmax M' hM'; omega
    rcases mem_image.mp hp_mem with ⟨⟨e₂, q⟩, hmM, hq⟩
    dsimp only at hq; subst hq
    refine mem_filter.mpr ⟨hp_mem, e₂, mem_filter.mpr ⟨(hM.1 _ hmM).1, n + 1,
      ReachEdgeAt.step hn_reach hnd hpe hmM⟩, hmM⟩
  have hSdiff_bij : #(H.edges \ E_star) ≤ #(G₀.edgeFinset \ G₁.edgeFinset) := by
    have hG₀_ef : G₀.edgeFinset = P₀ := finsetGraph_edgeFinset P₀ hP₀_nd
    have hG₁_ef : G₁.edgeFinset = P_star := finsetGraph_edgeFinset P_star hP_star_nd
    rw [hG₀_ef, hG₁_ef]
    have hex_pair : ∀ e ∈ H.edges \ E_star, ∃ p, (e, p) ∈ M := fun e he ↦ by
      obtain ⟨heH, he_not⟩ := mem_sdiff.mp he
      have he_in_EM : e ∈ M.image Prod.fst := by
        by_contra hnot
        exact he_not (mem_filter.mpr ⟨heH, 0, ReachEdgeAt.base heH hnot⟩)
      rcases mem_image.mp he_in_EM with ⟨⟨e', p⟩, hmM, hEq⟩
      dsimp only at hEq; subst hEq; exact ⟨p, hmM⟩
    by_cases hV_ne : Nonempty V
    · obtain ⟨v₀⟩ := hV_ne
      refine card_le_card_of_injOn (fun e ↦ if he : e ∈ H.edges \ E_star then
          (hex_pair e he).choose else s(v₀, v₀))
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
      · rw [mem_coe] at he ⊢
        simp only [he, ↓reduceDIte]
        have hmM := (hex_pair e he).choose_spec
        refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_, hmM, rfl⟩, fun hp ↦ ?_⟩
        rcases (mem_filter.mp hp).2 with ⟨e', he', hmM'⟩
        have he_eq : e = e' := congrArg Prod.fst (hM.2.2 _ hmM _ hmM' rfl)
        exact (mem_sdiff.mp he).2 (he_eq ▸ he')
      · rw [mem_coe] at he₁ he₂
        simp only [he₁, he₂, ↓reduceDIte] at hEq
        exact congrArg Prod.fst (hM.2.2 _ (hex_pair e₁ he₁).choose_spec _
          (hex_pair e₂ he₂).choose_spec hEq)
    · have hemp : H.edges \ E_star = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        obtain ⟨x, _⟩ := card_pos.mp (by rw [H.edge_card e (mem_sdiff.mp he).1]; omega : 0 < #e)
        exact hV_ne ⟨x⟩
      simp [hemp]
  have hpart : #H.edges = #E_star + #(H.edges \ E_star) := by
    have hsub : E_star ⊆ H.edges := filter_subset _ _
    rw [← card_sdiff_add_card_inter H.edges E_star, inter_eq_right.mpr hsub, add_comm]
  exact ⟨G₀, G₁, inferInstance, inferInstance, hle, hG₀_free, by
    calc #H.edges = #E_star + #(H.edges \ E_star) := hpart
      _ ≤ #(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset) :=
        Nat.add_le_add (card_le_card hE_star_sub) hSdiff_bij⟩

end KonigHallReduction

/-! ### The Füredi–Kostochka–Luo theorem and Fin 5 sharpness -/

section FurediKostochkaLuo

/-- **Füredi–Kostochka–Luo theorem (integer form)**: for `3 ≤ r` and `r + 3 ≤ k`, every finite
`r`-uniform hypergraph `H` on `V` containing no Berge cycle of length at least `k` satisfies
`(k - 2) * #H.edges ≤ (Fintype.card V - 1) * (k - 1).choose r`. -/
theorem card_edges_mul_le_of_isBergeFree_cycleGraph {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    {V : Type*} [Fintype V] {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (SimpleGraph.cycleGraph ℓ)) :
    (k - 2) * #H.edges ≤ (Fintype.card V - 1) * (k - 1).choose r := by
  classical
  by_cases hn : Fintype.card V = 0
  · have hemp : H.edges = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hc : #e = r := H.edge_card e he
      obtain ⟨x, _⟩ := card_pos.mp (by omega : 0 < #e)
      have := Fintype.card_pos_iff.mpr ⟨x⟩; omega
    simp [hemp]
  · obtain ⟨G₀, G₁, _, _, hle, hG₀, hcard⟩ :=
      exists_subgraphs_isLongCycleFree_card_edges_le (by omega : 1 ≤ r) hfree
    have hbound := hG₀.card_cliqueFinset_add_sdiff_mul_le hr hrk (by omega) hle
    exact (Nat.mul_le_mul_left (k - 2) hcard).trans hbound

/-- **Füredi–Kostochka–Luo theorem (real division form)**: for `3 ≤ r`, `r + 3 ≤ k`, and
`1 ≤ Fintype.card V`, every Berge-`C_{≥ k}`-free `r`-uniform hypergraph `H` on `V` satisfies
`(#H.edges : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / ((k : ℝ) - 2) * ((k - 1).choose r : ℝ)`. -/
theorem card_edges_le_div_mul_choose_of_isBergeFree_cycleGraph {r k : ℕ} (hr : 3 ≤ r)
    (hrk : r + 3 ≤ k) {V : Type*} [Fintype V] (hn : 1 ≤ Fintype.card V)
    {H : UniformHypergraph r V}
    (hfree : ∀ ℓ : ℕ, k ≤ ℓ → H.IsBergeFree (SimpleGraph.cycleGraph ℓ)) :
    (#H.edges : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / ((k : ℝ) - 2) * ((k - 1).choose r : ℝ) := by
  have hnat := card_edges_mul_le_of_isBergeFree_cycleGraph hr hrk hfree
  have hreal : ((k : ℝ) - 2) * (#H.edges : ℝ) ≤
      ((Fintype.card V : ℝ) - 1) * ((k - 1).choose r : ℝ) := by
    have hk2 : 2 ≤ k := by omega
    have hcast : (((k - 2) * #H.edges : ℕ) : ℝ) ≤
        (((Fintype.card V - 1) * (k - 1).choose r : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [hk2, hn] at hcast
    exact hcast
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 2 < k)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hk2_pos]
  linarith

end FurediKostochkaLuo

end TauCeti.UniformHypergraph

/-! ### Sharpness witness on `Fin 5` -/

namespace Hypergraph

open Finset TauCeti.UniformHypergraph

/-- Sharpness of the Füredi–Kostochka–Luo bound on `complete 3 (Fin 5)` at `r = 3`, `k = 6`:
both sides equal `40`. -/
theorem complete_three_fin5_card_edges_mul_eq :
    (∀ ℓ : ℕ, 6 ≤ ℓ → (complete 3 (Fin 5)).IsBergeFree (SimpleGraph.cycleGraph ℓ)) ∧
      (6 - 2) * #(complete 3 (Fin 5)).edges = (Fintype.card (Fin 5) - 1) * (6 - 1).choose 3 := by
  refine ⟨complete_three_fin5_isBergeFree_cycleGraph, ?_⟩
  rw [card_edges_complete, Fintype.card_fin]

end Hypergraph
