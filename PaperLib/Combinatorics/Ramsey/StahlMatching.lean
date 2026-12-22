module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

/-!
# Stahl's Matching–Clique Ramsey Theorem and Two-Color Graph-Complement Bridge

This module establishes the graph-complement bridge for two-color edge-Ramsey arrows and numbers
`SimpleGraph.IsEdgeRamsey₂` and `SimpleGraph.edgeRamseyNumber₂`, develops the containment and
extraction API for the canonical matching graph $\ell K_2$ realized directly as
`SimpleGraph.cliqueUnion (fun _ : Fin l ↦ 2)`, proves a greedy bipartite matching lemma, and
establishes Stahl's matching–clique Ramsey theorem $R(\ell K_2, K_n) = 2\ell + n - 2$ for
$\ell \ge 1$ and $n \ge 2$ together with its boundary evaluation $R(\ell K_2, K_1) = 1$ and
induced-subgraph matching-plus-remainder extraction corollaries.

## Main declarations

- `SimpleGraph.isEdgeRamsey₂_top_iff_isContained_or_compl`,
  `SimpleGraph.edgeRamseyNumber₂_le_iff_forall_isContained_or_compl`,
  `SimpleGraph.isContained_or_compl_of_edgeRamseyNumber₂_le`,
  `SimpleGraph.top_isContained_compl_iff_exists_isNIndepSet`,
  `SimpleGraph.isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le`,
  `SimpleGraph.lt_edgeRamseyNumber₂_of_avoid`,
  `SimpleGraph.not_top_isContained_compl_iff_indepNum_lt`,
  `SimpleGraph.indepNum_le_of_not_top_isContained_compl`,
  `SimpleGraph.edgeRamseyNumber₂_eq_of_iso`:
  two-color graph-complement Ramsey bridge, independence-number characterizations, and isomorphism
  invariance of `SimpleGraph.edgeRamseyNumber₂`.
- `SimpleGraph.cliqueUnion_two_isContained_iff`,
  `SimpleGraph.cliqueUnion_two_isContained_zero`,
  `SimpleGraph.cliqueUnion_two_isContained_one_iff`,
  `SimpleGraph.cliqueUnion_two_isContained_of_le`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_mono`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_union`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_of_isClique`,
  `SimpleGraph.exists_matching_and_remainder_of_cliqueUnion_two_isContained`:
  containment, monotonicity, disjoint-union, clique, and remainder-extraction API for the
  canonical matching graph `cliqueUnion (fun _ : Fin l ↦ 2)`.
- `SimpleGraph.exists_injOn_mem_adj_of_forall_card_le`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_union_of_forall_card_le`:
  greedy bipartite matching lemma and its induced matching-graph formulation.
- `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_top_le`,
  `SimpleGraph.le_edgeRamseyNumber₂_cliqueUnion_two_top`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_top`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_top_one`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_of_not_top_compl`,
  `SimpleGraph.exists_matching_and_remainder_of_not_top_compl`,
  `SimpleGraph.cliqueUnion_two_isContained_induce_div_two_sub`:
  Stahl's matching–clique Ramsey theorem $R(\ell K_2, K_n) = 2\ell + n - 2$ and induced-subgraph
  matching extraction corollaries.
- `SimpleGraph.exists_nontrivial_stahlMatching_witness`:
  concrete nontrivial evaluations $R(2 K_2, K_3) = 5$, $R(K_2, K_6) = 6$, and matching/avoidance
  witnesses.
-/

public section

namespace SimpleGraph

/-! ### 1. Two-Color Graph-Complement Ramsey Bridge -/

section ComplementBridge

/-- Two-color edge-Ramsey arrow characterization on any complete graph via graph complements:
`(⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁` holds if and only if every graph `G` on `V`
contains a copy of `H₀` or its complement `Gᶜ` contains a copy of `H₁`. -/
theorem isEdgeRamsey₂_top_iff_isContained_or_compl {V W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁ ↔
      ∀ G : SimpleGraph V, H₀ ⊑ G ∨ H₁ ⊑ Gᶜ := by
  rw [isEdgeRamsey₂_iff]
  constructor
  · intro h G
    classical
    let C : TopEdgeLabeling V (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1) fun u v _ ↦ by
        simp [G.adj_comm]
    have h0 : C.labelGraph 0 = G := by
      ext u v
      rw [TopEdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨hne, hC⟩
        change C.get u v hne = 0 at hC
        rw [EdgeLabeling.get_mk] at hC
        by_contra hnot
        simp [hnot] at hC
      · intro hadj
        refine ⟨G.ne_of_adj hadj, ?_⟩
        rw [EdgeLabeling.get_mk]
        simp [hadj]
    have h1 : C.labelGraph 1 = Gᶜ := by
      rw [TopEdgeLabeling.labelGraph_one_eq_compl, h0]
    simpa only [h0, h1] using h C
  · intro h C
    have hG := h (C.labelGraph 0)
    rwa [← TopEdgeLabeling.labelGraph_one_eq_compl] at hG

/-- Threshold characterization of `SimpleGraph.edgeRamseyNumber₂` via graph complements:
`edgeRamseyNumber₂ H₀ H₁ ≤ N` if and only if every simple graph `G` on `Fin N` contains
`H₀` or its complement `Gᶜ` contains `H₁`. -/
theorem edgeRamseyNumber₂_le_iff_forall_isContained_or_compl {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    edgeRamseyNumber₂ H₀ H₁ ≤ N ↔
      ∀ G : SimpleGraph (Fin N), H₀ ⊑ G ∨ H₁ ⊑ Gᶜ :=
  edgeRamseyNumber₂_le_iff.trans isEdgeRamsey₂_top_iff_isContained_or_compl

/-- Any simple graph `G` on a finite vertex type `V` with
`edgeRamseyNumber₂ H₀ H₁ ≤ Nat.card V` either contains a copy of `H₀` or has a complement
`Gᶜ` containing a copy of `H₁`. -/
theorem isContained_or_compl_of_edgeRamseyNumber₂_le {V W₀ W₁ : Type*}
    [Finite V] [Finite W₀] [Finite W₁] {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hN : edgeRamseyNumber₂ H₀ H₁ ≤ Nat.card V) :
    H₀ ⊑ G ∨ H₁ ⊑ Gᶜ := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hN
  have htop : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey₂ H₀ H₁ :=
    edgeRamseyNumber₂_le_iff.mp hN
  have htopV : (⊤ : SimpleGraph V).IsEdgeRamsey₂ H₀ H₁ :=
    (Iso.completeGraph (Fintype.equivFin V)).isEdgeRamsey₂_iff.mpr htop
  exact isEdgeRamsey₂_top_iff_isContained_or_compl.mp htopV G

/-- The complement graph `Gᶜ` contains a copy of `K_n` (`⊤ : SimpleGraph (Fin n)`) if and
only if `G` has an `n`-element independent set. -/
theorem top_isContained_compl_iff_exists_isNIndepSet {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ ↔ ∃ s : Finset V, G.IsNIndepSet n s := by
  rw [← not_cliqueFree_iff_top_isContained, cliqueFree_compl]
  simp [IndepSetFree]

/-- If `edgeRamseyNumber₂ H₀ (⊤ : SimpleGraph (Fin n)) ≤ Nat.card V` for a finite graph `G`
on `V`, then `G` contains a copy of `H₀` or has an `n`-element independent set. -/
theorem isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le {V W₀ : Type*}
    [Finite V] [Finite W₀] {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {n : ℕ}
    (hN : edgeRamseyNumber₂ H₀ (⊤ : SimpleGraph (Fin n)) ≤ Nat.card V) :
    H₀ ⊑ G ∨ ∃ s : Finset V, G.IsNIndepSet n s :=
  (isContained_or_compl_of_edgeRamseyNumber₂_le hN).imp_right
    (top_isContained_compl_iff_exists_isNIndepSet G n).mp

/-- Ramsey lower-bound principle: if a graph `G` on a finite vertex type `V` avoids `H₀` and
its complement `Gᶜ` avoids `H₁`, then `Nat.card V < edgeRamseyNumber₂ H₀ H₁`. -/
theorem lt_edgeRamseyNumber₂_of_avoid {V W₀ W₁ : Type*}
    [Finite V] [Finite W₀] [Finite W₁] {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : ¬ H₀ ⊑ G) (h₁ : ¬ H₁ ⊑ Gᶜ) :
    Nat.card V < edgeRamseyNumber₂ H₀ H₁ := by
  by_contra! hle
  exact (isContained_or_compl_of_edgeRamseyNumber₂_le hle).elim h₀ h₁

/-- On a finite vertex type `V`, the complement `Gᶜ` avoids `K_n` if and only if the
independence number `G.indepNum` is strictly less than `n`. -/
theorem not_top_isContained_compl_iff_indepNum_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) (n : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ ↔ G.indepNum < n := by
  rw [top_isContained_compl_iff_exists_isNIndepSet]
  constructor
  · intro h
    by_contra! hle
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hle.trans hs.card_eq.ge)
    exact h ⟨t, hs.isIndepSet.mono (Finset.coe_subset.mpr hts), ht⟩
  · rintro hlt ⟨s, hs⟩
    have hle : s.card ≤ G.indepNum := hs.isIndepSet.card_le_indepNum
    have hscard : s.card = n := hs.card_eq
    omega

/-- If `G` is a finite graph whose complement `Gᶜ` avoids `K_n`, then
`G.indepNum ≤ n - 1`. -/
theorem indepNum_le_of_not_top_isContained_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (h : ¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ) :
    G.indepNum ≤ n - 1 := by
  have hlt : G.indepNum < n := (not_top_isContained_compl_iff_indepNum_lt G n).mp h
  omega

/-- Invariance of `SimpleGraph.edgeRamseyNumber₂` under graph isomorphisms of both target
graphs. -/
theorem edgeRamseyNumber₂_eq_of_iso {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'}
    {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    edgeRamseyNumber₂ H₀ H₁ = edgeRamseyNumber₂ H₀' H₁' := by
  rw [edgeRamseyNumber₂_def, edgeRamseyNumber₂_def]
  simp_rw [isEdgeRamsey₂_iff_of_target_iso e₀ e₁]

end ComplementBridge

/-! ### 2. Canonical Matching Graph `cliqueUnion (fun _ : Fin l ↦ 2)` API -/

section MatchingGraph

/-- Containment of the canonical `l`-edge matching graph `cliqueUnion (fun _ : Fin l ↦ 2)` in
`G` is equivalent to the existence of two injective endpoint maps `f, g : Fin l → V` with
disjoint images such that `G.Adj (f i) (g i)` for every `i : Fin l`. -/
theorem cliqueUnion_two_isContained_iff {V : Type*} {G : SimpleGraph V} {l : ℕ} :
    cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G ↔
      ∃ f g : Fin l → V, Function.Injective f ∧ Function.Injective g ∧
        (∀ i j, f i ≠ g j) ∧ (∀ i, G.Adj (f i) (g i)) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun i ↦ c ⟨i, 0⟩, fun i ↦ c ⟨i, 1⟩, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact congrArg Sigma.fst (c.injective hij)
    · intro i j hij
      exact congrArg Sigma.fst (c.injective hij)
    · intro i j hij
      have hEq : (⟨i, (0 : Fin 2)⟩ : Σ _ : Fin l, Fin 2) = ⟨j, 1⟩ := c.injective hij
      rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, h01⟩
      exact absurd (eq_of_heq h01) (by decide)
    · intro i
      exact c.toHom.map_adj (cliqueUnion_adj_mk_self.mpr (by decide))
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    let φ : (Σ _ : Fin l, Fin 2) → V := fun x ↦ if x.2 = 0 then f x.1 else g x.1
    have hφ_inj : Function.Injective φ := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hEq
      fin_cases a <;> fin_cases b
      · change f i = f j at hEq
        exact Sigma.ext (hf hEq) HEq.rfl
      · change f i = g j at hEq
        exact absurd hEq (hfg i j)
      · change g i = f j at hEq
        exact absurd hEq.symm (hfg j i)
      · change g i = g j at hEq
        exact Sigma.ext (hg hEq) HEq.rfl
    refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · simpa [φ] using hadj i
    · simpa [φ] using (hadj i).symm
    · exact absurd rfl hne

/-- Every simple graph contains the empty `0`-edge matching
`cliqueUnion (fun _ : Fin 0 ↦ 2)`. -/
theorem cliqueUnion_two_isContained_zero {V : Type*} (G : SimpleGraph V) :
    cliqueUnion (fun _ : Fin 0 ↦ 2) ⊑ G :=
  cliqueUnion_two_isContained_iff.mpr
    ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A simple graph `G` contains a `1`-edge matching `cliqueUnion (fun _ : Fin 1 ↦ 2)` if and
only if `G` has at least one edge. -/
theorem cliqueUnion_two_isContained_one_iff {V : Type*} {G : SimpleGraph V} :
    cliqueUnion (fun _ : Fin 1 ↦ 2) ⊑ G ↔ ∃ u v : V, G.Adj u v := by
  rw [cliqueUnion_two_isContained_iff]
  constructor
  · rintro ⟨f, g, -, -, -, hadj⟩
    exact ⟨f 0, g 0, hadj 0⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨fun _ ↦ u, fun _ ↦ v, fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ huv.ne, fun _ ↦ huv⟩

/-- Downward monotonicity of matching containment in the matching size: if `k ≤ l` and `G`
contains an `l`-edge matching, then `G` contains a `k`-edge matching. -/
theorem cliqueUnion_two_isContained_of_le {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) (h : cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G) :
    cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G := by
  rw [cliqueUnion_two_isContained_iff] at h ⊢
  rcases h with ⟨f, g, hf, hg, hfg, hadj⟩
  refine ⟨f ∘ Fin.castLE hkl, g ∘ Fin.castLE hkl, hf.comp (Fin.castLE_injective hkl),
    hg.comp (Fin.castLE_injective hkl), fun i j ↦ hfg _ _, fun i ↦ hadj _⟩

/-- Upward monotonicity of matching containment in the induced vertex set. -/
theorem cliqueUnion_two_isContained_induce_mono {V : Type*} {G : SimpleGraph V}
    {s t : Set V} {l : ℕ} (hst : s ⊆ t)
    (h : cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce s) :
    cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce t :=
  h.trans ⟨⟨⟨Set.inclusion hst, fun hadj ↦ hadj⟩, Set.inclusion_injective hst⟩⟩

private lemma addCases_union_injective {V : Type*} {s t : Set V} {k₁ k₂ : ℕ}
    (hdisj : Disjoint s t) {a₁ : Fin k₁ → s} {a₂ : Fin k₂ → t}
    (ha₁ : Function.Injective a₁) (ha₂ : Function.Injective a₂) :
    Function.Injective (Fin.addCases (motive := fun _ ↦ ↑(s ∪ t))
      (fun i ↦ ⟨(a₁ i).val, Or.inl (a₁ i).property⟩)
      (fun j ↦ ⟨(a₂ j).val, Or.inr (a₂ j).property⟩)) := by
  set F : Fin (k₁ + k₂) → ↑(s ∪ t) :=
    Fin.addCases (fun i ↦ ⟨(a₁ i).val, Or.inl (a₁ i).property⟩)
      (fun j ↦ ⟨(a₂ j).val, Or.inr (a₂ j).property⟩)
  intro x y hxy
  refine Fin.addCases (motive := fun x ↦ F x = F y → x = y) (fun i ↦ ?_) (fun i ↦ ?_) x hxy
  · refine Fin.addCases
      (motive := fun y ↦ F (Fin.castAdd k₂ i) = F y → Fin.castAdd k₂ i = y)
      (fun j h ↦ ?_) (fun j h ↦ ?_) y
    · have hv : (a₁ i).val = (a₁ j).val := by simpa [F] using congrArg Subtype.val h
      exact congrArg (Fin.castAdd k₂) (ha₁ (Subtype.ext hv))
    · have hv : (a₁ i).val = (a₂ j).val := by simpa [F] using congrArg Subtype.val h
      exact absurd (hv ▸ (a₂ j).property) (Set.disjoint_left.mp hdisj (a₁ i).property)
  · refine Fin.addCases
      (motive := fun y ↦ F (Fin.natAdd k₁ i) = F y → Fin.natAdd k₁ i = y)
      (fun j h ↦ ?_) (fun j h ↦ ?_) y
    · have hv : (a₂ i).val = (a₁ j).val := by simpa [F] using congrArg Subtype.val h
      exact absurd (hv.symm ▸ (a₂ i).property) (Set.disjoint_left.mp hdisj (a₁ j).property)
    · have hv : (a₂ i).val = (a₂ j).val := by simpa [F] using congrArg Subtype.val h
      exact congrArg (Fin.natAdd k₁) (ha₂ (Subtype.ext hv))

/-- Disjoint-union additivity of induced matchings: if `s` and `t` are disjoint vertex sets
whose induced subgraphs contain matchings of sizes `k₁` and `k₂`, then `G.induce (s ∪ t)`
contains a matching of size `k₁ + k₂`. -/
theorem cliqueUnion_two_isContained_induce_union {V : Type*} {G : SimpleGraph V}
    {s t : Set V} {k₁ k₂ : ℕ} (hdisj : Disjoint s t)
    (h₁ : cliqueUnion (fun _ : Fin k₁ ↦ 2) ⊑ G.induce s)
    (h₂ : cliqueUnion (fun _ : Fin k₂ ↦ 2) ⊑ G.induce t) :
    cliqueUnion (fun _ : Fin (k₁ + k₂) ↦ 2) ⊑ G.induce (s ∪ t) := by
  rw [cliqueUnion_two_isContained_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨f₁, g₁, hf₁, hg₁, hfg₁, hadj₁⟩
  rcases h₂ with ⟨f₂, g₂, hf₂, hg₂, hfg₂, hadj₂⟩
  let f : Fin (k₁ + k₂) → ↑(s ∪ t) :=
    Fin.addCases (fun i ↦ ⟨(f₁ i).val, Or.inl (f₁ i).property⟩)
      (fun j ↦ ⟨(f₂ j).val, Or.inr (f₂ j).property⟩)
  let g : Fin (k₁ + k₂) → ↑(s ∪ t) :=
    Fin.addCases (fun i ↦ ⟨(g₁ i).val, Or.inl (g₁ i).property⟩)
      (fun j ↦ ⟨(g₂ j).val, Or.inr (g₂ j).property⟩)
  refine ⟨f, g, addCases_union_injective hdisj hf₁ hf₂,
    addCases_union_injective hdisj hg₁ hg₂, ?_, ?_⟩
  · intro a b
    refine Fin.addCases (motive := fun a ↦ f a ≠ g b) (fun i ↦ ?_) (fun i ↦ ?_) a
    · refine Fin.addCases (motive := fun b ↦ f (Fin.castAdd k₂ i) ≠ g b)
        (fun j h ↦ ?_) (fun j h ↦ ?_) b
      · have hv : (f₁ i).val = (g₁ j).val := by simpa [f, g] using congrArg Subtype.val h
        exact hfg₁ i j (Subtype.ext hv)
      · have hv : (f₁ i).val = (g₂ j).val := by simpa [f, g] using congrArg Subtype.val h
        exact Set.disjoint_left.mp hdisj (f₁ i).property (hv ▸ (g₂ j).property)
    · refine Fin.addCases (motive := fun b ↦ f (Fin.natAdd k₁ i) ≠ g b)
        (fun j h ↦ ?_) (fun j h ↦ ?_) b
      · have hv : (f₂ i).val = (g₁ j).val := by simpa [f, g] using congrArg Subtype.val h
        exact Set.disjoint_left.mp hdisj (g₁ j).property (hv.symm ▸ (f₂ i).property)
      · have hv : (f₂ i).val = (g₂ j).val := by simpa [f, g] using congrArg Subtype.val h
        exact hfg₂ i j (Subtype.ext hv)
  · intro a
    refine Fin.addCases (motive := fun a ↦ (G.induce (s ∪ t)).Adj (f a) (g a))
      (fun i ↦ ?_) (fun i ↦ ?_) a
    · simpa [f, g] using hadj₁ i
    · simpa [f, g] using hadj₂ i

/-- Any clique `s : Finset V` of cardinality at least `2 * l` induces a subgraph containing an
`l`-edge matching `cliqueUnion (fun _ : Fin l ↦ 2)`. -/
theorem cliqueUnion_two_isContained_induce_of_isClique {V : Type*} {G : SimpleGraph V}
    {s : Finset V} {l : ℕ} (hs : G.IsClique (s : Set V)) (hcard : 2 * l ≤ s.card) :
    cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (s : Set V) := by
  rw [G.induce_eq_top.mpr hs, isContained_top_iff]
  refine Function.Embedding.nonempty_of_card_le ?_
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.coe_sort_coe, Fintype.card_coe]
  omega

/-- Vertex-set extraction for an induced matching: if `G.induce (s : Set V)` contains an
`l`-edge matching, then `s` splits into a `2 * l`-element matched subset `m ⊆ s` inducing an
`l`-edge matching and its complement `r = s \ m` of cardinality `s.card - 2 * l`. -/
theorem exists_matching_and_remainder_of_cliqueUnion_two_isContained {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {s : Finset V} {l : ℕ}
    (h : cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (s : Set V)) :
    ∃ m r : Finset V, m ⊆ s ∧ r = s \ m ∧ m.card = 2 * l ∧ r.card = s.card - 2 * l ∧
      cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (m : Set V) := by
  rcases h with ⟨c⟩
  let m : Finset V := Finset.univ.image fun x ↦ (c x).val
  have hm_sub : m ⊆ s := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, -, rfl⟩
    exact (c x).property
  have hval_inj : Function.Injective (fun x : Σ _ : Fin l, Fin 2 ↦ (c x).val) :=
    Subtype.val_injective.comp c.injective
  have hm_card : m.card = 2 * l := by
    rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, card_cliqueUnion_verts]
    simp [mul_comm]
  have hr_card : (s \ m).card = s.card - 2 * l := by
    rw [Finset.card_sdiff_of_subset hm_sub, hm_card]
  have hm_match : cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (m : Set V) := by
    let φ : (Σ _ : Fin l, Fin 2) → (m : Set V) :=
      fun x ↦ ⟨(c x).val, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    refine ⟨⟨⟨φ, fun {u v} huv ↦ c.toHom.map_adj huv⟩, fun x y hxy ↦ ?_⟩⟩
    exact hval_inj (congrArg (fun z : (m : Set V) ↦ z.val) hxy)
  exact ⟨m, s \ m, hm_sub, rfl, hm_card, hr_card, hm_match⟩

end MatchingGraph

/-! ### 3. Greedy Bipartite Matching Lemma -/

section GreedyBipartiteMatching

/-- Greedy bipartite matching lemma: if every vertex `a ∈ A` has at least `A.card` neighbors
in `B`, then there exists a map `f : V → V` that is injective on `A` and sends each `a ∈ A`
to an adjacent vertex `f a ∈ B`. -/
theorem exists_injOn_mem_adj_of_forall_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hdeg : ∀ a ∈ A, A.card ≤ (G.neighborFinset a ∩ B).card) :
    ∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ G.Adj a (f a) := by
  induction A using Finset.induction with
  | empty =>
    exact ⟨id, by simp, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | @insert a₀ A' ha₀ ih =>
    have hdeg' : ∀ a ∈ A', A'.card ≤ (G.neighborFinset a ∩ B).card := fun a ha ↦ by
      have h := hdeg a (Finset.mem_insert_of_mem ha)
      rw [Finset.card_insert_of_notMem ha₀] at h
      omega
    obtain ⟨f, hf_inj, hf_prop⟩ := ih hdeg'
    have hcard_lt : (A'.image f).card < (G.neighborFinset a₀ ∩ B).card := by
      have h1 : (A'.image f).card ≤ A'.card := Finset.card_image_le
      have h2 := hdeg a₀ (Finset.mem_insert_self a₀ A')
      rw [Finset.card_insert_of_notMem ha₀] at h2
      omega
    obtain ⟨b₀, hb₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    rcases Finset.mem_inter.mp hb₀.1 with ⟨hb₀_adj, hb₀_B⟩
    have hb₀_not : ∀ a ∈ A', f a ≠ b₀ := fun a ha hEq ↦
      hb₀.2 (Finset.mem_image.mpr ⟨a, ha, hEq⟩)
    refine ⟨fun x ↦ if x = a₀ then b₀ else f x, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hx0 : x = a₀
      · by_cases hy0 : y = a₀
        · exact hx0.trans hy0.symm
        · have hy' : y ∈ A' := (Finset.mem_insert.mp hy).resolve_left hy0
          simp only [hx0, ↓reduceIte, hy0] at hxy
          exact absurd hxy.symm (hb₀_not y hy')
      · by_cases hy0 : y = a₀
        · have hx' : x ∈ A' := (Finset.mem_insert.mp hx).resolve_left hx0
          simp only [hx0, ↓reduceIte, hy0] at hxy
          exact absurd hxy (hb₀_not x hx')
        · have hx' : x ∈ A' := (Finset.mem_insert.mp hx).resolve_left hx0
          have hy' : y ∈ A' := (Finset.mem_insert.mp hy).resolve_left hy0
          simp only [hx0, hy0, ↓reduceIte] at hxy
          exact hf_inj hx' hy' hxy
    · intro a ha
      by_cases ha0 : a = a₀
      · subst ha0
        simpa using ⟨hb₀_B, (mem_neighborFinset G a b₀).mp hb₀_adj⟩
      · have ha' : a ∈ A' := (Finset.mem_insert.mp ha).resolve_left ha0
        simpa [ha0] using hf_prop a ha'

/-- Induced matching-graph form of the greedy bipartite matching lemma: if `A` and `B` are
disjoint finsets and every `a ∈ A` has at least `A.card` neighbors in `B`, then
`G.induce (A ∪ B)` contains a matching of size `A.card`. -/
theorem cliqueUnion_two_isContained_induce_union_of_forall_card_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hAB : Disjoint A B) (hdeg : ∀ a ∈ A, A.card ≤ (G.neighborFinset a ∩ B).card) :
    cliqueUnion (fun _ : Fin A.card ↦ 2) ⊑ G.induce ((A ∪ B : Finset V) : Set V) := by
  obtain ⟨f, hf_inj, hf_prop⟩ := exists_injOn_mem_adj_of_forall_card_le hdeg
  let e : Fin A.card ≃ A := (Finset.equivFin A).symm
  let u : Fin A.card → ((A ∪ B : Finset V) : Set V) :=
    fun i ↦ ⟨(e i).val, Finset.mem_union_left B (e i).property⟩
  let v : Fin A.card → ((A ∪ B : Finset V) : Set V) :=
    fun i ↦ ⟨f (e i).val, Finset.mem_union_right A (hf_prop (e i).val (e i).property).1⟩
  refine cliqueUnion_two_isContained_iff.mpr ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hEq : (u i).val = (u j).val := congrArg Subtype.val hij
    exact e.injective (Subtype.ext hEq)
  · intro i j hij
    have hEq : f (e i).val = f (e j).val := congrArg Subtype.val hij
    exact e.injective (Subtype.ext (hf_inj (e i).property (e j).property hEq))
  · intro i j hij
    have hEq : (e i).val = f (e j).val := congrArg Subtype.val hij
    exact Finset.disjoint_left.mp hAB (e i).property (hEq ▸ (hf_prop (e j).val (e j).property).1)
  · intro i
    exact (hf_prop (e i).val (e i).property).2

end GreedyBipartiteMatching

/-! ### 4. Stahl's Matching–Clique Ramsey Theorem (1975) -/

section StahlMatchingRamsey

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [compl_adj]

private lemma top_isContained_compl_of_forall_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hno : ∀ u v : V, ¬ G.Adj u v) (hcard : n ≤ Nat.card V) :
    (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ := by
  have hGc : Gᶜ = ⊤ := by
    ext u v
    simp [compl_adj, hno u v]
  rw [hGc, isContained_top_iff]
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  exact Function.Embedding.nonempty_of_card_le (by simpa using hcard)

private lemma cliqueUnion_two_isContained_or_top_compl_of_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n)
    (hcard : 2 * l + n - 2 ≤ Nat.card V) :
    cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G ∨ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ := by
  induction l, hl using Nat.le_induction generalizing V with
  | base =>
    by_cases hedge : ∃ u v : V, G.Adj u v
    · exact Or.inl (cliqueUnion_two_isContained_one_iff.mpr hedge)
    · push Not at hedge
      exact Or.inr (top_isContained_compl_of_forall_not_adj hedge (by omega))
  | succ l hl ih =>
    by_cases hedge : ∃ u v : V, G.Adj u v
    · rcases hedge with ⟨u, v, huv⟩
      classical
      cases nonempty_fintype V
      let S : Finset V := (Finset.univ.erase u).erase v
      have hne : u ≠ v := G.ne_of_adj huv
      have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
      have hS_card : S.card + 2 = Fintype.card V := by
        have h1 : S.card + 1 = (Finset.univ.erase u).card :=
          Finset.card_erase_add_one hv_mem
        have h2 : (Finset.univ.erase u).card + 1 = (Finset.univ : Finset V).card :=
          Finset.card_erase_add_one (Finset.mem_univ u)
        rw [Finset.card_univ] at h2
        omega
      have hS_ge : 2 * l + n - 2 ≤ Nat.card (S : Set V) := by
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        simpa [Fintype.card_coe] using (by omega : 2 * l + n - 2 ≤ S.card)
      rcases ih (G.induce (S : Set V)) hS_ge with hM | hI
      · have hpair : cliqueUnion (fun _ : Fin 1 ↦ 2) ⊑ G.induce ({u, v} : Set V) :=
          cliqueUnion_two_isContained_one_iff.mpr ⟨⟨u, by simp⟩, ⟨v, by simp⟩, huv⟩
        have hdisj : Disjoint (S : Set V) ({u, v} : Set V) := by
          rw [Set.disjoint_left]
          intro w hwS hwuv
          have hwS' : w ≠ v ∧ w ≠ u := by simpa [S, and_comm] using hwS
          rcases hwuv with rfl | rfl
          · exact hwS'.2 rfl
          · exact hwS'.1 rfl
        have hunion :
            cliqueUnion (fun _ : Fin (l + 1) ↦ 2) ⊑ G.induce ((S : Set V) ∪ {u, v}) :=
          cliqueUnion_two_isContained_induce_union hdisj hM hpair
        exact Or.inl (hunion.trans (Copy.induce G _).isContained)
      · rw [compl_induce_eq] at hI
        exact Or.inr (hI.trans (Copy.induce Gᶜ _).isContained)
    · push Not at hedge
      exact Or.inr (top_isContained_compl_of_forall_not_adj hedge (by omega))

private lemma avoid_cliqueUnion_two_and_top_compl {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) :
    let G : SimpleGraph (Fin (2 * l - 1) ⊕ Fin (n - 2)) :=
      (⊤ : SimpleGraph (Fin (2 * l - 1))) ⊕g (⊥ : SimpleGraph (Fin (n - 2)))
    ¬ cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G ∧ ¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ := by
  intro G
  constructor
  · rintro ⟨c⟩
    have hleft : ∀ x : Σ _ : Fin l, Fin 2, ∃ a : Fin (2 * l - 1), c x = .inl a := by
      rintro ⟨i, b⟩
      cases hx : c ⟨i, b⟩ with
      | inl a => exact ⟨a, rfl⟩
      | inr d =>
        have hpartner : (cliqueUnion (fun _ : Fin l ↦ 2)).Adj ⟨i, b⟩ ⟨i, 1 - b⟩ := by
          rw [cliqueUnion_adj_mk_self]
          fin_cases b <;> decide
        have hadj : G.Adj (c ⟨i, b⟩) (c ⟨i, 1 - b⟩) := c.toHom.map_adj hpartner
        rw [hx] at hadj
        cases hy : c ⟨i, 1 - b⟩ <;> simp [G, hy] at hadj
    let φ : (Σ _ : Fin l, Fin 2) → Fin (2 * l - 1) := fun x ↦ (hleft x).choose
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      have hx : c x = .inl (φ x) := (hleft x).choose_spec
      have hy : c y = .inl (φ y) := (hleft y).choose_spec
      exact c.injective (hx.trans (congrArg Sum.inl hxy |>.trans hy.symm))
    have hle := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hle
    omega
  · rw [top_isContained_compl_iff_exists_isNIndepSet]
    rintro ⟨s, hs⟩
    have hleft_le : (s.filter (fun x ↦ x.isLeft = true)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rcases Finset.mem_filter.mp hx with ⟨hxs, hxL⟩
      rcases Finset.mem_filter.mp hy with ⟨hys, hyL⟩
      cases x with
      | inr _ => simp at hxL
      | inl a =>
        cases y with
        | inr _ => simp at hyL
        | inl b =>
          by_contra hne
          have hadj : G.Adj (.inl a) (.inl b) := by
            simp [G, show a ≠ b from fun h ↦ hne (congrArg Sum.inl h)]
          exact hs.isIndepSet hxs hys hne hadj
    have hright_le : (s.filter (fun x ↦ ¬ x.isLeft = true)).card ≤ n - 2 := by
      let img : Finset (Fin (n - 2)) := Finset.univ
      have hsub : s.filter (fun x ↦ ¬ x.isLeft = true) ⊆
          img.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨-, hxR⟩
        cases x with
        | inl _ => simp at hxR
        | inr b => exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
      calc (s.filter (fun x ↦ ¬ x.isLeft = true)).card
          ≤ (img.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_le_card hsub
        _ = n - 2 := by simp [img]
    have hpart :
        (s.filter (fun x ↦ x.isLeft = true)).card +
          (s.filter (fun x ↦ ¬ x.isLeft = true)).card = s.card :=
      Finset.card_filter_add_card_filter_not (s := s) (p := fun x ↦ x.isLeft = true)
    have hscard : s.card = n := hs.card_eq
    omega

/-- Upper bound in Stahl's matching–clique Ramsey theorem: for `1 ≤ l` and `2 ≤ n`,
`edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin n))` is at most
`2 * l + n - 2`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_top_le {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin n)) ≤
      2 * l + n - 2 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  exact cliqueUnion_two_isContained_or_top_compl_of_card_ge G hl hn (by simp)

/-- Lower bound in Stahl's matching–clique Ramsey theorem: for `1 ≤ l` and `2 ≤ n`,
`2 * l + n - 2` is at most
`edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin n))`,
witnessed by the disjoint union $K_{2\ell - 1} \sqcup \overline{K}_{n - 2}$. -/
theorem le_edgeRamseyNumber₂_cliqueUnion_two_top {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) :
    2 * l + n - 2 ≤
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin n)) := by
  obtain ⟨hM, hI⟩ := avoid_cliqueUnion_two_and_top_compl hl hn
  have hlt := lt_edgeRamseyNumber₂_of_avoid hM hI
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hlt
  omega

/-- Stahl's matching–clique Ramsey theorem (1975): for `1 ≤ l` and `2 ≤ n`,
$$R(\ell K_2, K_n) = 2\ell + n - 2.$$ -/
theorem edgeRamseyNumber₂_cliqueUnion_two_top {l n : ℕ} (hl : 1 ≤ l) (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin n)) =
      2 * l + n - 2 :=
  le_antisymm (edgeRamseyNumber₂_cliqueUnion_two_top_le hl hn)
    (le_edgeRamseyNumber₂_cliqueUnion_two_top hl hn)

/-- Boundary case $n = 1$ of Stahl's matching–clique Ramsey theorem: for every `1 ≤ l`,
`edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin 1)) = 1`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_top_one {l : ℕ} (hl : 1 ≤ l) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin l ↦ 2)) (⊤ : SimpleGraph (Fin 1)) = 1 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro G
    refine Or.inr ((top_isContained_compl_iff_exists_isNIndepSet G 1).mpr ⟨{0}, ?_⟩)
    exact ⟨by simp [IsIndepSet], by simp⟩
  · have hM : ¬ cliqueUnion (fun _ : Fin l ↦ 2) ⊑ (⊥ : SimpleGraph (Fin 0)) := by
      rintro ⟨c⟩
      exact Fin.elim0 (c ⟨⟨0, hl⟩, 0⟩)
    have hI : ¬ (⊤ : SimpleGraph (Fin 1)) ⊑ (⊥ : SimpleGraph (Fin 0))ᶜ := by
      rintro ⟨c⟩
      exact Fin.elim0 (c 0)
    have hlt := lt_edgeRamseyNumber₂_of_avoid hM hI
    rw [Nat.card_fin] at hlt
    omega

/-- Induced-subgraph matching extraction from Stahl's theorem: if `Gᶜ` avoids `K_n`
(`2 ≤ n`) and `S : Finset V` has cardinality at least `2 * k + n - 2` (`1 ≤ k`), then
`G.induce (S : Set V)` contains a `k`-edge matching. -/
theorem cliqueUnion_two_isContained_induce_of_not_top_compl {V : Type*} {G : SimpleGraph V}
    {k n : ℕ} {S : Finset V} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hG : ¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ) (hS : 2 * k + n - 2 ≤ S.card) :
    cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (S : Set V) := by
  have hle : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin k ↦ 2)) (⊤ : SimpleGraph (Fin n)) ≤
      Nat.card (S : Set V) := by
    calc edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin k ↦ 2)) (⊤ : SimpleGraph (Fin n))
        ≤ 2 * k + n - 2 := edgeRamseyNumber₂_cliqueUnion_two_top_le hk hn
      _ ≤ S.card := hS
      _ = Nat.card (S : Set V) := by simp
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G.induce (S : Set V)) hle with
    hM | hI
  · exact hM
  · rw [compl_induce_eq] at hI
    exact absurd (hI.trans (Copy.induce Gᶜ (S : Set V)).isContained) hG

/-- Induced matching-plus-remainder decomposition from Stahl's theorem: if `Gᶜ` avoids `K_n`
(`2 ≤ n`) and either `2 * k + n - 2 ≤ S.card` or `k = 0`, then `S` partitions into disjoint
finsets `M` and `R` with `M ∪ R = S`, `M.card = 2 * k`, `R.card = S.card - 2 * k`, and a
`k`-edge matching inside `G.induce (M : Set V)`. -/
theorem exists_matching_and_remainder_of_not_top_compl {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k n : ℕ} {S : Finset V} (hn : 2 ≤ n)
    (hG : ¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ) (hS : 2 * k + n - 2 ≤ S.card ∨ k = 0) :
    ∃ M R : Finset V, Disjoint M R ∧ M ∪ R = S ∧ M.card = 2 * k ∧
      R.card = S.card - 2 * k ∧
      cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (M : Set V) := by
  by_cases hk : k = 0
  · subst hk
    exact ⟨∅, S, Finset.disjoint_empty_left S, Finset.empty_union S, rfl, rfl,
      cliqueUnion_two_isContained_zero _⟩
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hcard : 2 * k + n - 2 ≤ S.card := hS.resolve_right hk
    have hM := cliqueUnion_two_isContained_induce_of_not_top_compl hk1 hn hG hcard
    obtain ⟨M, R, hMS, rfl, hMc, hRc, hMM⟩ :=
      exists_matching_and_remainder_of_cliqueUnion_two_isContained hM
    exact ⟨M, S \ M, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hMS,
      hMc, hRc, hMM⟩

/-- Maximum induced matching size forced by `¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ`: if `2 ≤ n`
and `n ≤ S.card`, then `G.induce (S : Set V)` contains a matching of size
`(S.card - (n - 2)) / 2`. -/
theorem cliqueUnion_two_isContained_induce_div_two_sub {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {S : Finset V} (hn : 2 ≤ n) (hS : n ≤ S.card)
    (hG : ¬ (⊤ : SimpleGraph (Fin n)) ⊑ Gᶜ) :
    cliqueUnion (fun _ : Fin ((S.card - (n - 2)) / 2) ↦ 2) ⊑ G.induce (S : Set V) :=
  cliqueUnion_two_isContained_induce_of_not_top_compl (by omega) hn hG (by omega)

end StahlMatchingRamsey

/-! ### 5. Concrete `[Nontrivial]` Witness -/

section Witnesses

/-- Active `[Nontrivial]` witness for Stahl's matching–clique Ramsey theorem: evaluates
$R(2 K_2, K_3) = 5$ and $R(K_2, K_6) = 6$, and exhibits both a `5`-vertex graph containing
$2 K_2$ with $K_3$-free complement and a `4`-vertex extremal graph avoiding both $2 K_2$ and
complement $K_3$. -/
theorem exists_nontrivial_stahlMatching_witness :
    Nontrivial (Fin 5) ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2)) (⊤ : SimpleGraph (Fin 3)) = 5 ∧
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 2)) (⊤ : SimpleGraph (Fin 6)) = 6 ∧
      (∃ G : SimpleGraph (Fin 5),
        cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ G ∧ ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ Gᶜ) ∧
      (∃ G : SimpleGraph (Fin 3 ⊕ Fin 1),
        ¬ cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ G ∧
          ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ Gᶜ) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using
      edgeRamseyNumber₂_cliqueUnion_two_top (l := 2) (n := 3) (by decide) (by decide)
  · simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using
      edgeRamseyNumber₂_cliqueUnion_two_top (l := 1) (n := 6) (by decide) (by decide)
  · refine ⟨⊤, ?_, ?_⟩
    · rw [isContained_top_iff]
      exact Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_sigma])
    · rw [compl_top, ← not_cliqueFree_iff_top_isContained, not_not]
      exact cliqueFree_bot (by decide)
  · exact ⟨(⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)),
      avoid_cliqueUnion_two_and_top_compl (l := 2) (n := 3) (by decide) (by decide)⟩

end Witnesses

end SimpleGraph
