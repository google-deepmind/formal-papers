module

public import PaperLib.Combinatorics.Ramsey.StahlMatching

import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Constant-Order Disjoint Clique Unions and Small Triangle–Quadruple Bounds

This module develops the containment, monotonicity, disjoint-union, and vertex-deletion API for
the uniform disjoint clique union `SimpleGraph.cliqueUnion (fun _ : Fin m ↦ r)` ($m K_r$),
together with the base-line upper bounds $R(m K_3, K_4) \le 3m + 6$ ($m \ge 1$) and
$R(K_3, 2 K_3) \le 8$, and the `5`-vertex complement cycle extraction toolkit for triangle-free
graphs avoiding complement triangles.

## Main declarations

- `SimpleGraph.cliqueUnion_const_isContained_iff`,
  `SimpleGraph.cliqueUnion_const_isContained_zero`,
  `SimpleGraph.cliqueUnion_const_isContained_one_iff`,
  `SimpleGraph.cliqueUnion_const_isContained_of_le`,
  `SimpleGraph.cliqueUnion_const_isContained_induce_mono`,
  `SimpleGraph.cliqueUnion_const_isContained_induce_union`,
  `SimpleGraph.cliqueUnion_const_isContained_of_isNClique_induce`,
  `SimpleGraph.cliqueUnion_const_isContained_of_sdiff_induce`,
  `SimpleGraph.cliqueUnion_const_two_of_disjoint_isNClique`,
  `SimpleGraph.cliqueUnion_const_two_compl_four_of_isClique_eight`:
  containment, monotonicity, disjoint-union, and vertex-deletion lemmas for `m K_r`.
- `SimpleGraph.exists_isNClique_three_compl_of_subset`,
  `SimpleGraph.exists_isNClique_three_or_compl_four`,
  `SimpleGraph.cliqueUnion_three_or_top_four_of_card_ge`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_three_top_four_le`:
  clique-Ramsey extraction helpers and the upper bound $R(m K_3, K_4) \le 3m + 6$ ($m \ge 1$).
- `SimpleGraph.exists_cycleFive_compl_of_card_five`,
  `SimpleGraph.exists_arc_of_subset_cycleFive`,
  `SimpleGraph.edgeRamseyNumber₂_top_three_cliqueUnion_three_two_le`:
  complement $C_5$ structural extraction on `5` vertices and the exact bound $R(K_3, 2 K_3) \le 8$.

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Containment and Deletion Helpers for `cliqueUnion (fun _ : Fin m ↦ r)` -/

section CliqueUnionHelpers

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [compl_adj]

private lemma isClique_compl_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (v : V) :
    Gᶜ.IsClique (G.neighborFinset v : Set V) := by
  classical
  intro x hx y hy hne
  rw [compl_adj]
  refine ⟨hne, fun hxy ↦ hG {v, x, y} (is3Clique_triple_iff.mpr ?_)⟩
  exact ⟨(mem_neighborFinset G v x).mp hx, (mem_neighborFinset G v y).mp hy, hxy⟩

private lemma exists_subset_isNClique_of_isClique {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {r : ℕ} (hS : G.IsClique (S : Set V)) (hr : r ≤ S.card) :
    ∃ T, T ⊆ S ∧ G.IsNClique r T := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  exact ⟨T, hTS, hS.subset (Finset.coe_subset.mpr hTS), hTcard⟩

/-- Containment of `cliqueUnion (fun _ : Fin m ↦ r)` in `G` is equivalent to the existence of
`m` pairwise disjoint `r`-cliques in `G`. -/
theorem cliqueUnion_const_isContained_iff {V : Type*} {G : SimpleGraph V} {m r : ℕ} :
    cliqueUnion (fun _ : Fin m ↦ r) ⊑ G ↔
      ∃ S : Fin m → Finset V, (∀ i, G.IsNClique r (S i)) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
  constructor
  · rintro ⟨c⟩
    let emb : Fin m → Fin r ↪ V := fun i ↦
      ⟨fun x ↦ c ⟨i, x⟩, fun x y hxy ↦ by
        have hEq := c.injective hxy
        exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2⟩
    refine ⟨fun i ↦ Finset.univ.map (emb i), fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · intro u hu v hv huv
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hv
      have hxy : x ≠ y := fun h ↦ huv (congrArg (emb i) h)
      exact c.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hxy)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · dsimp only
      rw [Finset.disjoint_left]
      intro u hui huj
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hui
      obtain ⟨y, -, hy⟩ := Finset.mem_map.mp huj
      have hEq : (⟨j, y⟩ : Σ _ : Fin m, Fin r) = ⟨i, x⟩ := c.injective hy
      exact hij (Sigma.mk.inj_iff.mp hEq).1.symm
  · rintro ⟨S, hcl, hdisj⟩
    classical
    have heqv : ∀ i : Fin m, Fin r ≃ S i := fun i ↦
      (Fintype.equivFinOfCardEq (by simp [(hcl i).card_eq])).symm
    let φ : (Σ _ : Fin m, Fin r) → V := fun p ↦ (heqv p.1 p.2).val
    have hφ_inj : Function.Injective φ := by
      rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      by_cases hij : i = j
      · subst hij
        exact congrArg (Sigma.mk i) ((heqv i).injective (Subtype.ext hxy))
      · have hEq : (heqv i x).val = (heqv j y).val := hxy
        exact absurd (hEq ▸ (heqv j y).property)
          (Finset.disjoint_left.mp (hdisj hij) (heqv i x).property)
    refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
    exact (hcl i).isClique (heqv i x).property (heqv i y).property
      (fun h ↦ hne (congrArg (Sigma.mk i) ((heqv i).injective (Subtype.ext h))))

/-- Every simple graph contains the empty clique union `cliqueUnion (fun _ : Fin 0 ↦ r)`. -/
theorem cliqueUnion_const_isContained_zero {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    cliqueUnion (fun _ : Fin 0 ↦ r) ⊑ G :=
  cliqueUnion_const_isContained_iff.mpr
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Containment of a single-component clique union `cliqueUnion (fun _ : Fin 1 ↦ r)` is
equivalent to containment of `⊤ : SimpleGraph (Fin r)`. -/
theorem cliqueUnion_const_isContained_one_iff {V : Type*} {G : SimpleGraph V} {r : ℕ} :
    cliqueUnion (fun _ : Fin 1 ↦ r) ⊑ G ↔ (⊤ : SimpleGraph (Fin r)) ⊑ G := by
  constructor
  · rintro ⟨c⟩
    refine ⟨⟨⟨fun x ↦ c ⟨0, x⟩, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
    · exact c.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hxy)
    · exact eq_of_heq (Sigma.mk.inj_iff.mp (c.injective hxy)).2
  · rintro ⟨c⟩
    refine ⟨⟨⟨fun p ↦ c p.2, fun {u v} huv ↦ ?_⟩, fun u v huv ↦ ?_⟩⟩
    · rcases cliqueUnion_adj.mp huv with ⟨hne, h1⟩
      exact c.toHom.map_adj fun h2 ↦ hne (Sigma.ext h1 (heq_of_eq h2))
    · exact Sigma.ext (Subsingleton.elim u.1 v.1) (heq_of_eq (c.injective huv))

/-- Downward monotonicity of `cliqueUnion (fun _ : Fin m ↦ r)` containment in `m`. -/
theorem cliqueUnion_const_isContained_of_le {V : Type*} {G : SimpleGraph V} {k l r : ℕ}
    (hkl : k ≤ l) (h : cliqueUnion (fun _ : Fin l ↦ r) ⊑ G) :
    cliqueUnion (fun _ : Fin k ↦ r) ⊑ G := by
  rw [cliqueUnion_const_isContained_iff] at h ⊢
  rcases h with ⟨S, hcl, hdisj⟩
  exact ⟨S ∘ Fin.castLE hkl, fun i ↦ hcl _,
    fun i j hij ↦ hdisj ((Fin.castLE_injective hkl).ne hij)⟩

/-- Upward monotonicity of `cliqueUnion (fun _ : Fin m ↦ r)` containment in the induced set. -/
theorem cliqueUnion_const_isContained_induce_mono {V : Type*} {G : SimpleGraph V}
    {s t : Set V} {m r : ℕ} (hst : s ⊆ t)
    (h : cliqueUnion (fun _ : Fin m ↦ r) ⊑ G.induce s) :
    cliqueUnion (fun _ : Fin m ↦ r) ⊑ G.induce t :=
  h.trans ⟨⟨⟨Set.inclusion hst, fun hadj ↦ hadj⟩, Set.inclusion_injective hst⟩⟩

/-- Disjoint-union additivity of induced clique unions: if `s` and `t` are disjoint vertex sets
inducing `k₁` and `k₂` disjoint copies of `K_r`, then `G.induce (s ∪ t)` contains `k₁ + k₂`
disjoint copies of `K_r`. -/
theorem cliqueUnion_const_isContained_induce_union {V : Type*} {G : SimpleGraph V}
    {s t : Set V} {k₁ k₂ r : ℕ} (hdisj : Disjoint s t)
    (h₁ : cliqueUnion (fun _ : Fin k₁ ↦ r) ⊑ G.induce s)
    (h₂ : cliqueUnion (fun _ : Fin k₂ ↦ r) ⊑ G.induce t) :
    cliqueUnion (fun _ : Fin (k₁ + k₂) ↦ r) ⊑ G.induce (s ∪ t) := by
  rw [cliqueUnion_const_isContained_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨S₁, hcl₁, hd₁⟩
  rcases h₂ with ⟨S₂, hcl₂, hd₂⟩
  let embL : s ↪ ↑(s ∪ t) :=
    ⟨fun x ↦ ⟨x.val, Or.inl x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg
        (fun z : ↑(s ∪ t) ↦ z.val) h)⟩
  let embR : t ↪ ↑(s ∪ t) :=
    ⟨fun x ↦ ⟨x.val, Or.inr x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg
        (fun z : ↑(s ∪ t) ↦ z.val) h)⟩
  let S : Fin (k₁ + k₂) → Finset ↑(s ∪ t) :=
    Fin.addCases (fun i ↦ (S₁ i).map embL) (fun j ↦ (S₂ j).map embR)
  refine ⟨S, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · refine Fin.addCases (motive := fun a ↦ (G.induce (s ∪ t)).IsNClique r (S a))
      (fun i ↦ ?_) (fun j ↦ ?_) a
    · refine ⟨fun u hu v hv huv ↦ ?_, by simp [S, (hcl₁ i).card_eq]⟩
      simp only [S, Fin.addCases_left] at hu hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact (hcl₁ i).isClique hu' hv' (fun h ↦ huv (congrArg embL h))
    · refine ⟨fun u hu v hv huv ↦ ?_, by simp [S, (hcl₂ j).card_eq]⟩
      simp only [S, Fin.addCases_right] at hu hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact (hcl₂ j).isClique hu' hv' (fun h ↦ huv (congrArg embR h))
  · refine Fin.addCases (motive := fun a ↦ a ≠ b → Disjoint (S a) (S b))
      (fun i ↦ ?_) (fun i ↦ ?_) a hab
    · refine Fin.addCases
        (motive := fun b ↦ Fin.castAdd k₂ i ≠ b → Disjoint (S (Fin.castAdd k₂ i)) (S b))
        (fun j hij ↦ ?_) (fun j _ ↦ ?_) b
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [S, Fin.addCases_left, Finset.mem_map] at hu₁ hu₂
        obtain ⟨u₁, hu₁', rfl⟩ := hu₁
        obtain ⟨u₂, hu₂', hEq⟩ := hu₂
        have hij' : i ≠ j := fun h ↦ hij (congrArg (Fin.castAdd k₂) h)
        exact Finset.disjoint_left.mp (hd₁ hij') hu₁' (embL.injective hEq ▸ hu₂')
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [S, Fin.addCases_left, Fin.addCases_right, Finset.mem_map] at hu₁ hu₂
        obtain ⟨u₁, _, rfl⟩ := hu₁
        obtain ⟨u₂, _, hEq⟩ := hu₂
        exact Set.disjoint_left.mp hdisj u₁.property (congrArg Subtype.val hEq ▸ u₂.property)
    · refine Fin.addCases
        (motive := fun b ↦ Fin.natAdd k₁ i ≠ b → Disjoint (S (Fin.natAdd k₁ i)) (S b))
        (fun j _ ↦ ?_) (fun j hij ↦ ?_) b
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [S, Fin.addCases_left, Fin.addCases_right, Finset.mem_map] at hu₁ hu₂
        obtain ⟨u₁, _, rfl⟩ := hu₁
        obtain ⟨u₂, _, hEq⟩ := hu₂
        exact Set.disjoint_left.mp hdisj u₂.property (congrArg Subtype.val hEq ▸ u₁.property)
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [S, Fin.addCases_right, Finset.mem_map] at hu₁ hu₂
        obtain ⟨u₁, hu₁', rfl⟩ := hu₁
        obtain ⟨u₂, hu₂', hEq⟩ := hu₂
        have hij' : i ≠ j := fun h ↦ hij (congrArg (Fin.natAdd k₁) h)
        exact Finset.disjoint_left.mp (hd₂ hij') hu₁' (embR.injective hEq ▸ hu₂')

/-- Deletion lemma for `cliqueUnion`: if `T` is an `r`-clique in `G` and `G.induce (Tᶜ)`
contains `m` disjoint `r`-cliques, then `G` contains `m + 1` disjoint `r`-cliques. -/
theorem cliqueUnion_const_isContained_of_isNClique_induce {V : Type*} {G : SimpleGraph V}
    {T : Finset V} {m r : ℕ} (hT : G.IsNClique r T)
    (hrem : cliqueUnion (fun _ : Fin m ↦ r) ⊑ G.induce ((T : Set V)ᶜ)) :
    cliqueUnion (fun _ : Fin (m + 1) ↦ r) ⊑ G := by
  have hT_ind : (G.induce (T : Set V)).IsNClique r Finset.univ :=
    ⟨fun u _ v _ huv ↦ hT.isClique u.property v.property (fun h ↦ huv
        (Subtype.ext h)), by simp [hT.card_eq]⟩
  have h1 : cliqueUnion (fun _ : Fin 1 ↦ r) ⊑ G.induce (T : Set V) :=
    cliqueUnion_const_isContained_iff.mpr
      ⟨fun _ ↦ Finset.univ, fun _ ↦ hT_ind, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hunion : cliqueUnion (fun _ : Fin (m + 1) ↦ r) ⊑
      G.induce (((T : Set V)ᶜ) ∪ (T : Set V)) :=
    cliqueUnion_const_isContained_induce_union disjoint_compl_left hrem h1
  exact hunion.trans (Copy.induce G _).isContained

/-- Set-deletion lemma for `cliqueUnion`: if `T ⊆ S` is an `r`-clique in `G` and `G.induce (Sᶜ)`
contains `m - 1` disjoint `r`-cliques (`1 ≤ m`), then `G` contains `m` disjoint `r`-cliques. -/
theorem cliqueUnion_const_isContained_of_sdiff_induce {V : Type*} {G : SimpleGraph V}
    {T S : Finset V} {m r : ℕ} (hm : 1 ≤ m) (hTS : T ⊆ S) (hT : G.IsNClique r T)
    (hrem : cliqueUnion (fun _ : Fin (m - 1) ↦ r) ⊑ G.induce ((S : Set V)ᶜ)) :
    cliqueUnion (fun _ : Fin m ↦ r) ⊑ G := by
  have hsub : (S : Set V)ᶜ ⊆ (T : Set V)ᶜ := Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hTS)
  have hrem' := cliqueUnion_const_isContained_induce_mono hsub hrem
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  exact hm_eq ▸ cliqueUnion_const_isContained_of_isNClique_induce hT hrem'

/-- Two disjoint `r`-cliques in `G` witness containment of `cliqueUnion (fun _ : Fin 2 ↦ r)`. -/
theorem cliqueUnion_const_two_of_disjoint_isNClique {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {T₁ T₂ : Finset V} (h₁ : G.IsNClique r T₁) (h₂ : G.IsNClique r T₂)
    (hdisj : Disjoint T₁ T₂) :
    cliqueUnion (fun _ : Fin 2 ↦ r) ⊑ G := by
  refine cliqueUnion_const_isContained_iff.mpr ⟨![T₁, T₂], Fin.forall_fin_two.mpr ⟨h₁, h₂⟩, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hdisj
  · exact hdisj.symm
  · exact absurd rfl hij

/-- Any `8`-element clique in `Gᶜ` yields two vertex-disjoint `4`-cliques in `Gᶜ`. -/
theorem cliqueUnion_const_two_compl_four_of_isClique_eight {V : Type*}
    {G : SimpleGraph V} {S : Finset V} (hS : Gᶜ.IsClique (S : Set V)) (hcard : 8 ≤ S.card) :
    cliqueUnion (fun _ : Fin 2 ↦ 4) ⊑ Gᶜ := by
  classical
  obtain ⟨Q₁, hQ₁S, hQ₁⟩ := exists_subset_isNClique_of_isClique hS (by omega : 4 ≤ S.card)
  have hrem_card : 4 ≤ (S \ Q₁).card := by
    rw [Finset.card_sdiff_of_subset hQ₁S, hQ₁.card_eq]
    omega
  obtain ⟨Q₂, hQ₂S, hQ₂⟩ :=
    exists_subset_isNClique_of_isClique (hS.subset (Finset.coe_subset.mpr Finset.sdiff_subset))
      hrem_card
  exact cliqueUnion_const_two_of_disjoint_isNClique hQ₁ hQ₂
    (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Finset.mem_sdiff.mp (hQ₂S hx₂)).2 hx₁)

end CliqueUnionHelpers

/-! ### 2. Small Ramsey Upper Bounds (`R(m K_3, K_4) ≤ 3m + 6` and `R(K_3, 2 K_3) ≤ 8`) -/

section SmallUpperBounds

/-- By `R(3, 3) = 6`, every `6`-element subset of a triangle-free graph `G` contains a triangle
in the complement `Gᶜ`. -/
theorem exists_isNClique_three_compl_of_subset {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hG : G.CliqueFree 3) (hcard : 6 ≤ S.card) :
    ∃ T, T ⊆ S ∧ Gᶜ.IsNClique 3 T := by
  have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) ≤
      Nat.card (S : Set V) := by
    rw [← cliqueRamsey_def, cliqueRamsey_three_three]
    simpa using hcard
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G.induce (S : Set V)) hR with
    h3 | h3c
  · exact ((not_cliqueFree_iff_top_isContained 3).mpr
      (h3.trans (Copy.induce G _).isContained) hG).elim
  · rw [compl_induce_eq] at h3c
    obtain ⟨c⟩ := h3c
    have hcl := isNClique_map_copy_top c
    rw [Fintype.card_fin, isNClique_induce_iff, Finset.map_map] at hcl
    refine ⟨Finset.univ.map (c.toEmbedding.trans (.subtype _)), fun x hx ↦ ?_, hcl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact (c i).property

/-- By `R(3, 4) = 9`, every graph on at least `9` vertices contains either a `3`-clique or a
complement `4`-clique. -/
theorem exists_isNClique_three_or_compl_four {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcard : 9 ≤ Nat.card V) :
    (∃ T : Finset V, G.IsNClique 3 T) ∨ (∃ Q : Finset V, Gᶜ.IsNClique 4 Q) := by
  have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) ≤
      Nat.card V := by
    rw [← cliqueRamsey_def, cliqueRamsey_three_four]
    exact hcard
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G) hR with h3 | h4
  · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h3
    push Not at h3
    exact Or.inl h3
  · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h4
    push Not at h4
    exact Or.inr h4

/-- Any finite graph `G` on at least `3 * m + 6` vertices (`1 ≤ m`) contains either `m K_3` or
a complement `4`-clique `K_4`. -/
theorem cliqueUnion_three_or_top_four_of_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) (hcard : 3 * m + 6 ≤ Nat.card V) :
    cliqueUnion (fun _ : Fin m ↦ 3) ⊑ G ∨ (⊤ : SimpleGraph (Fin 4)) ⊑ Gᶜ := by
  induction m, hm using Nat.le_induction generalizing V with
  | base =>
    rw [cliqueUnion_const_isContained_one_iff]
    have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) ≤
        Nat.card V := by
      rw [← cliqueRamsey_def, cliqueRamsey_three_four]
      omega
    exact isContained_or_compl_of_edgeRamseyNumber₂_le hR
  | succ m hm ih =>
    by_cases hQ : (⊤ : SimpleGraph (Fin 4)) ⊑ Gᶜ
    · exact Or.inr hQ
    · have h9 : 9 ≤ Nat.card V := by omega
      rcases exists_isNClique_three_or_compl_four G h9 with ⟨T, hT⟩ | ⟨Q, hQcl⟩
      · classical
        cases nonempty_fintype V
        have hrem_card : 3 * m + 6 ≤ Nat.card ↑((T : Set V)ᶜ) := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
            Finset.card_compl, Finset.toFinset_coe, hT.card_eq]
          rw [Nat.card_eq_fintype_card] at hcard
          omega
        rcases ih (G.induce ((T : Set V)ᶜ)) hrem_card with hm_rem | h4_rem
        · exact Or.inl (cliqueUnion_const_isContained_of_isNClique_induce hT hm_rem)
        · rw [compl_induce_eq] at h4_rem
          exact Or.inr (h4_rem.trans (Copy.induce Gᶜ _).isContained)
      · exact absurd ((not_cliqueFree_iff_top_isContained 4).mp hQcl.not_cliqueFree) hQ

/-- Linear upper bound `R(m K_3, K_4) ≤ 3 * m + 6` for `1 ≤ m`. -/
theorem edgeRamseyNumber₂_cliqueUnion_three_top_four_le {m : ℕ} (hm : 1 ≤ m) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3)) (⊤ : SimpleGraph (Fin 4)) ≤
      3 * m + 6 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  exact cliqueUnion_three_or_top_four_of_card_ge G hm (by simp)

private lemma not_isNClique_of_cliqueFree_induce {V : Type*} {G : SimpleGraph V} {W U : Finset V}
    {r : ℕ} (hW : (G.induce (W : Set V)).CliqueFree r) (hUW : U ⊆ W) :
    ¬ G.IsNClique r U := by
  intro hU
  let emb : U ↪ (W : Set V) := ⟨fun z ↦ ⟨z.val, hUW z.property⟩,
    fun a b h ↦ Subtype.ext (congrArg (fun z : (W : Set V) ↦ z.val) h)⟩
  refine hW (U.attach.map emb) ⟨?_, by simp [hU.card_eq]⟩
  rintro ⟨a, ha⟩ ham ⟨b, hb⟩ hbm hne
  obtain ⟨⟨a', ha'⟩, -, ha_eq⟩ := Finset.mem_map.mp ham
  obtain ⟨⟨b', hb'⟩, -, hb_eq⟩ := Finset.mem_map.mp hbm
  have ha_eq' : a = a' := (congrArg (fun z : (W : Set V) ↦ z.val) ha_eq).symm
  have hb_eq' : b = b' := (congrArg (fun z : (W : Set V) ↦ z.val) hb_eq).symm
  exact hU.isClique (ha_eq' ▸ ha') (hb_eq' ▸ hb') (fun h ↦ hne (Subtype.ext h))

/-- In a triangle-free graph `G`, any `5`-element subset `W` whose complement induces a
triangle-free subgraph is spanned by a `5`-cycle in `Gᶜ` with no chord edges in `Gᶜ`. -/
theorem exists_cycleFive_compl_of_card_five {V : Type*}
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {W : Finset V}
    (hW_card : W.card = 5) (hW_free : (Gᶜ.induce (W : Set V)).CliqueFree 3) :
    ∃ w : Fin 5 → V, Function.Injective w ∧ (∀ i, w i ∈ W) ∧
      (∀ i : Fin 5, Gᶜ.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, Gᶜ.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1) := by
  classical
  have hdeg : ∀ x ∈ W, (W.filter (fun u ↦ u ≠ x ∧ G.Adj x u)).card = 2 ∧
      (W.filter (fun u ↦ u ≠ x ∧ Gᶜ.Adj x u)).card = 2 := by
    intro x hx
    let A := W.filter (fun u ↦ u ≠ x ∧ G.Adj x u)
    let B := W.filter (fun u ↦ u ≠ x ∧ Gᶜ.Adj x u)
    have hsum : A.card + B.card = 4 := by
      have hpart : A ∪ B = W.erase x := by
        ext u
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, compl_adj]
        tauto
      have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun u _ hA hB ↦ hB.2.2 hA.2
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_erase_of_mem hx, hW_card]
    have hA_le : A.card ≤ 2 := by
      by_contra! hlt
      have hcl : Gᶜ.IsClique (A : Set V) := by
        intro u hu v hv hne
        rw [compl_adj]
        refine ⟨hne, fun huv ↦ hG {x, u, v} (is3Clique_triple_iff.mpr ?_)⟩
        exact ⟨(Finset.mem_filter.mp hu).2.2, (Finset.mem_filter.mp hv).2.2, huv⟩
      obtain ⟨U, hUA, hU⟩ := exists_subset_isNClique_of_isClique hcl hlt
      exact not_isNClique_of_cliqueFree_induce hW_free (hUA.trans (Finset.filter_subset _ _)) hU
    have hB_le : B.card ≤ 2 := by
      by_contra! hlt
      have hcl : G.IsClique (B : Set V) := fun u hu v hv hne ↦ by
        by_contra hnot
        have hxB := Finset.mem_filter.mp hu
        have hyB := Finset.mem_filter.mp hv
        have hUW : ({x, u, v} : Finset V) ⊆ W := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact hxB.1
            · rw [Finset.mem_singleton.mp hz'']; exact hyB.1
        exact not_isNClique_of_cliqueFree_induce hW_free hUW
          (is3Clique_triple_iff.mpr ⟨hxB.2.2, hyB.2.2, (G.compl_adj u v).mpr ⟨hne, hnot⟩⟩)
      obtain ⟨U, _, hU⟩ := exists_subset_isNClique_of_isClique hcl hlt
      exact hG U hU
    change A.card = 2 ∧ B.card = 2
    exact ⟨by omega, by omega⟩
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  obtain ⟨w₁, w₄, hw₁₄, hC₀⟩ := Finset.card_eq_two.mp (hdeg w₀ hw₀).2
  obtain ⟨w₂', w₃', hw₂₃', hG₀⟩ := Finset.card_eq_two.mp (hdeg w₀ hw₀).1
  have hmem_C₀ : ∀ {a}, a ∈ ({w₁, w₄} : Finset V) → a ∈ W ∧ a ≠ w₀ ∧ Gᶜ.Adj w₀ a := fun ha ↦
    Finset.mem_filter.mp (hC₀ ▸ ha)
  have hmem_G₀ : ∀ {a}, a ∈ ({w₂', w₃'} : Finset V) → a ∈ W ∧ a ≠ w₀ ∧ G.Adj w₀ a := fun ha ↦
    Finset.mem_filter.mp (hG₀ ▸ ha)
  obtain ⟨hw₁W, hw₁₀, hw₀₁⟩ := hmem_C₀ (Finset.mem_insert_self _ _)
  obtain ⟨hw₄W, hw₄₀, hw₀₄⟩ := hmem_C₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hW_eq' : ({w₀, w₁, w₄, w₂', w₃'} : Finset V) = W := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hw₀
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hw₁W
        · rcases Finset.mem_insert.mp hz2 with rfl | hz3
          · exact hw₄W
          · exact (hmem_G₀ hz3).1
    · have hd : ∀ x ∈ ({w₁, w₄} : Finset V), x ∉ ({w₂', w₃'} : Finset V) := fun x hx1 hx2 ↦
        ((G.compl_adj w₀ x).mp (hmem_C₀ hx1).2.2).2 (hmem_G₀ hx2).2.2
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair hw₂₃', hW_card]
      · simp [hd _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      · simp [hw₁₄, hd _ (Finset.mem_insert_self _ _)]
      · simp [hw₁₀.symm, hw₄₀.symm, (hmem_G₀ (Finset.mem_insert_self _ _)).2.1.symm,
          (hmem_G₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.1.symm]
  have hGc_adj_sub : ∀ a ∈ ({w₁, w₄} : Finset V), ∃ b ∈ ({w₂', w₃'} : Finset V),
      Gᶜ.Adj a b := by
    intro a ha
    have haW : a ∈ W := (hmem_C₀ ha).1
    by_contra! hno
    have hnot_C₀ : ¬ Gᶜ.Adj w₁ w₄ := fun hadj ↦ by
      have hUW : ({w₀, w₁, w₄} : Finset V) ⊆ W := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hw₀
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hw₁W
          · rw [Finset.mem_singleton.mp hz'']; exact hw₄W
      exact not_isNClique_of_cliqueFree_induce hW_free hUW
        (is3Clique_triple_iff.mpr ⟨hw₀₁, hw₀₄, hadj⟩)
    have hsub : W.filter (fun u ↦ u ≠ a ∧ Gᶜ.Adj a u) ⊆ {w₀} := by
      intro u hu
      obtain ⟨huW, hua, hau⟩ := Finset.mem_filter.mp hu
      have hu_mem : u ∈ ({w₀, w₁, w₄, w₂', w₃'} : Finset V) := hW_eq'.symm ▸ huW
      rcases Finset.mem_insert.mp hu_mem with rfl | hu₁
      · exact Finset.mem_singleton_self _
      · rcases Finset.mem_insert.mp hu₁ with rfl | hu₄
        · rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact absurd rfl hua
          · rw [Finset.mem_singleton.mp ha'] at hau; exact absurd hau.symm hnot_C₀
        · rcases Finset.mem_insert.mp hu₄ with rfl | hu₂
          · rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact absurd hau hnot_C₀
            · rw [Finset.mem_singleton.mp ha'] at hua; exact absurd rfl hua
          · exact absurd hau (hno u hu₂)
    have hc := Finset.card_le_card hsub
    rw [(hdeg a haW).2, Finset.card_singleton] at hc
    omega
  obtain ⟨b₁, hb₁_mem, hb₁_adj⟩ := hGc_adj_sub w₁ (Finset.mem_insert_self _ _)
  let w₂ := b₁
  let w₃ := if b₁ = w₂' then w₃' else w₂'
  have hw₂₃_pair : ({w₂, w₃} : Finset V) = {w₂', w₃'} := by
    rcases Finset.mem_insert.mp hb₁_mem with h | h
    · simp [w₂, w₃, h]
    · have h' := Finset.mem_singleton.mp h
      simp [w₂, w₃, h', hw₂₃'.symm, Finset.pair_comm]
  have hw₂₃ : w₂ ≠ w₃ := by
    rcases Finset.mem_insert.mp hb₁_mem with h | h
    · simp [w₂, w₃, h, hw₂₃']
    · have h' := Finset.mem_singleton.mp h
      simp [w₂, w₃, h', hw₂₃'.symm]
  have hw₀₂ : G.Adj w₀ w₂ := (hmem_G₀ hb₁_mem).2.2
  have hw₀₃ : G.Adj w₀ w₃ := (hmem_G₀ (hw₂₃_pair ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))).2.2
  have hw₂W : w₂ ∈ W := (hmem_G₀ hb₁_mem).1
  have hw₃W : w₃ ∈ W := (hmem_G₀ (hw₂₃_pair ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))).1
  have hw₂₃_adj : Gᶜ.Adj w₂ w₃ := by
    rw [G.compl_adj]
    refine ⟨hw₂₃, fun hadj ↦ hG {w₀, w₂, w₃} (is3Clique_triple_iff.mpr ⟨hw₀₂, hw₀₃, hadj⟩)⟩
  have hW_eq : ({w₀, w₁, w₄, w₂, w₃} : Finset V) = W := by
    rw [← hW_eq']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hp := congrArg (z ∈ ·) hw₂₃_pair
    simpa [Finset.mem_insert, Finset.mem_singleton] using
      (or_congr_right (or_congr_right (or_congr_right (iff_of_eq hp))))
  have hpair_compl_sub : ∀ {a}, a ∈ ({w₁, w₄} : Finset V) → Gᶜ.Adj a w₂ → ¬ Gᶜ.Adj a w₃ := by
    intro a ha ha2 ha3
    have haW : a ∈ W := (hmem_C₀ ha).1
    have ha0 : a ≠ w₀ := (hmem_C₀ ha).2.1
    have h0a : Gᶜ.Adj w₀ a := (hmem_C₀ ha).2.2
    have hsub : ({w₀, w₂, w₃} : Finset V) ⊆ W.filter (fun u ↦ u ≠ a ∧ Gᶜ.Adj a u) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨hw₀, ha0.symm, h0a.symm⟩
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact Finset.mem_filter.mpr ⟨hw₂W, ha2.ne.symm, ha2⟩
        · rw [Finset.mem_singleton.mp hu'']
          exact Finset.mem_filter.mpr ⟨hw₃W, ha3.ne.symm, ha3⟩
    have hc := Finset.card_le_card hsub
    rw [(hdeg a haW).2, Finset.card_insert_of_notMem, Finset.card_pair hw₂₃] at hc
    · omega
    · simp [hw₀₂.ne, hw₀₃.ne]
  have hw₁₃_not := hpair_compl_sub (Finset.mem_insert_self _ _) hb₁_adj
  have hw₄₂_not : ¬ Gᶜ.Adj w₄ w₂ := fun hadj ↦ by
    have hw₄₃_not := hpair_compl_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hadj
    have hsub3 : W.filter (fun u ↦ u ≠ w₃ ∧ Gᶜ.Adj w₃ u) ⊆ {w₂} := by
      intro u hu
      obtain ⟨huW, hu3, h3u⟩ := Finset.mem_filter.mp hu
      have hu_mem : u ∈ ({w₀, w₁, w₄, w₂, w₃} : Finset V) := hW_eq.symm ▸ huW
      rcases Finset.mem_insert.mp hu_mem with rfl | hu1
      · exact absurd h3u.symm (by rw [G.compl_adj]; exact fun h ↦ h.2 hw₀₃)
      · rcases Finset.mem_insert.mp hu1 with rfl | hu4
        · exact absurd h3u.symm hw₁₃_not
        · rcases Finset.mem_insert.mp hu4 with rfl | hu2
          · exact absurd h3u.symm hw₄₃_not
          · rcases Finset.mem_insert.mp hu2 with rfl | hu3'
            · exact Finset.mem_singleton_self _
            · rw [Finset.mem_singleton.mp hu3'] at hu3; exact absurd rfl hu3
    have hc := Finset.card_le_card hsub3
    rw [(hdeg w₃ hw₃W).2, Finset.card_singleton] at hc
    omega
  obtain ⟨b₄, hb₄_mem, hb₄_adj⟩ := hGc_adj_sub w₄ (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  rw [← hw₂₃_pair] at hb₄_mem
  have hw₄₃ : Gᶜ.Adj w₄ w₃ := by
    rcases Finset.mem_insert.mp hb₄_mem with rfl | hb₄'
    · exact absurd hb₄_adj hw₄₂_not
    · rw [Finset.mem_singleton.mp hb₄'] at hb₄_adj; exact hb₄_adj
  let w : Fin 5 → V := ![w₀, w₁, w₂, w₃, w₄]
  have hw_mem : ∀ i : Fin 5, w i ∈ W := fun i ↦ by
    fin_cases i <;> simp [w, hw₀, hw₁W, hw₂W, hw₃W, hw₄W]
  have hw_inj : Function.Injective w := by
    have hdisj_sets : ∀ x ∈ ({w₁, w₄} : Finset V), x ∉ ({w₂, w₃} : Finset V) := fun x hx1 hx2 ↦ by
      rw [hw₂₃_pair] at hx2
      exact ((G.compl_adj w₀ x).mp (hmem_C₀ hx1).2.2).2 (hmem_G₀ hx2).2.2
    have hw₁₂' : w₁ ≠ w₂ := fun h ↦ hdisj_sets w₁ (Finset.mem_insert_self _ _)
      (h ▸ Finset.mem_insert_self _ _)
    have hw₁₃' : w₁ ≠ w₃ := fun h ↦ hdisj_sets w₁ (Finset.mem_insert_self _ _)
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hw₄₂' : w₄ ≠ w₂ := fun h ↦ hdisj_sets w₄
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (h ▸ Finset.mem_insert_self _ _)
    have hw₄₃' : w₄ ≠ w₃ := fun h ↦ hdisj_sets w₄
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [w, hw₁₀.symm, hw₄₀.symm, hw₀₂.ne, hw₀₃.ne]
  have hw_cyc : ∀ i : Fin 5, Gᶜ.Adj (w i) (w (i + 1)) := fun i ↦ by
    fin_cases i
    · exact hw₀₁
    · exact hb₁_adj
    · exact hw₂₃_adj
    · exact hw₄₃.symm
    · exact hw₀₄.symm
  refine ⟨w, hw_inj, hw_mem, hw_cyc, fun i j hij ↦ ?_⟩
  have hsub : W.filter (fun u ↦ u ≠ w i ∧ Gᶜ.Adj (w i) u) = {w (i + 1), w (i + 4)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨hw_mem _, (hw_cyc i).ne.symm, hw_cyc i⟩
      · rw [Finset.mem_singleton.mp hu']
        have hi4 : i + 4 + 1 = i := by rw [add_assoc]; simp
        have hadj' : Gᶜ.Adj (w i) (w (i + 4)) := by simpa [hi4] using (hw_cyc (i + 4)).symm
        exact Finset.mem_filter.mpr ⟨hw_mem _, hadj'.ne.symm, hadj'⟩
    · rw [(hdeg (w i) (hw_mem i)).2, Finset.card_pair]
      intro h
      have h14 : ∀ k : Fin 5, k + 1 ≠ k + 4 := by decide
      exact h14 i (hw_inj h)
  have hj_mem : w j ∈ W.filter (fun u ↦ u ≠ w i ∧ Gᶜ.Adj (w i) u) :=
    Finset.mem_filter.mpr ⟨hw_mem j, hij.ne.symm, hij⟩
  rw [hsub, Finset.mem_insert, Finset.mem_singleton] at hj_mem
  rcases hj_mem with h1 | h4
  · exact Or.inl (hw_inj h1)
  · exact Or.inr (by
      have hji : j = i + 4 := hw_inj h4
      have h41 : ∀ k : Fin 5, k = k + 4 + 1 := by decide
      simpa [hji] using h41 i)

/-- Every vertex `u ∉ W` outside the complement `5`-cycle `w : Fin 5 → V` of `W` is
complement-adjacent to a `3`-vertex arc `w (a + 2), w (a + 3), w (a + 4)`. -/
theorem exists_arc_of_subset_cycleFive {V : Type*}
    {G : SimpleGraph V} (hG : G.CliqueFree 3) {W : Finset V} {w : Fin 5 → V}
    (hw_inj : Function.Injective w) (hw_mem : ∀ i, w i ∈ W)
    (hw_edge : ∀ i j : Fin 5, Gᶜ.Adj (w i) (w j) → j = i + 1 ∨ i = j + 1)
    {u : V} (hu_notW : u ∉ W) (hW_free : (Gᶜ.induce (W : Set V)).CliqueFree 3)
    (hW_card : W.card = 5) :
    ∃ a : Fin 5, ∀ k : Fin 5, k = a + 2 ∨ k = a + 3 ∨ k = a + 4 → Gᶜ.Adj u (w k) := by
  classical
  let N := W.filter (G.Adj u)
  have hN_cl : Gᶜ.IsClique (N : Set V) := by
    intro x hx y hy hne
    rw [compl_adj]
    refine ⟨hne, fun hxy ↦ hG {u, x, y} (is3Clique_triple_iff.mpr ?_)⟩
    exact ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy⟩
  have hN_le : N.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨U, hUN, hU⟩ := exists_subset_isNClique_of_isClique hN_cl hlt
    exact not_isNClique_of_cliqueFree_induce hW_free (hUN.trans (Finset.filter_subset _ _)) hU
  have hw_surj : ∀ z ∈ W, ∃ i : Fin 5, w i = z := fun z hz ↦ by
    by_contra hno
    have himg : Finset.univ.image w ⊆ W.erase z := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨fun h ↦ hno ⟨i, h⟩, hw_mem i⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem hz, hW_card] at hc
    omega
  have hex : ∃ a : Fin 5, ∀ x ∈ N, x = w a ∨ x = w (a + 1) := by
    rcases Nat.le_iff_lt_or_eq.mp hN_le with hlt | heq
    · rcases Nat.eq_zero_or_pos N.card with hcard0 | hcard1
      · exact ⟨0, fun x hx ↦ absurd (Finset.card_eq_zero.mp hcard0 ▸ hx) (Finset.notMem_empty _)⟩
      · have h1 : N.card = 1 := by omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
        obtain ⟨a, rfl⟩ :=
          hw_surj x ((Finset.filter_subset _ _) (hx_eq ▸ Finset.mem_singleton_self _))
        exact ⟨a, fun y hy ↦ Or.inl (Finset.mem_singleton.mp (hx_eq ▸ hy))⟩
    · obtain ⟨x, y, hxy, hNxy⟩ := Finset.card_eq_two.mp heq
      have hxN : x ∈ N := hNxy ▸ Finset.mem_insert_self _ _
      have hyN : y ∈ N := hNxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨i, rfl⟩ := hw_surj x (Finset.filter_subset _ _ hxN)
      obtain ⟨j, rfl⟩ := hw_surj y (Finset.filter_subset _ _ hyN)
      have hadj : Gᶜ.Adj (w i) (w j) := hN_cl hxN hyN hxy
      rcases hw_edge i j hadj with rfl | rfl
      · refine ⟨i, fun z hz ↦ ?_⟩
        have hz' : z ∈ ({w i, w (i + 1)} : Finset V) := hNxy ▸ hz
        simpa using Finset.mem_insert.mp hz'
      · refine ⟨j, fun z hz ↦ ?_⟩
        have hz' : z ∈ ({w (j + 1), w j} : Finset V) := hNxy ▸ hz
        rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp hz'')
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, fun k hk ↦ (G.compl_adj u (w k)).mpr ⟨fun h ↦ hu_notW (h ▸ hw_mem k), fun hadj ↦ ?_⟩⟩
  have hmem : w k ∈ N := Finset.mem_filter.mpr ⟨hw_mem k, hadj⟩
  have hno_k : ∀ a' k' : Fin 5, k' = a' + 2 ∨ k' = a' + 3 ∨ k' = a' + 4 →
      k' ≠ a' ∧ k' ≠ a' + 1 := by decide
  rcases ha (w k) hmem with h1 | h2
  · exact (hno_k a k hk).1 (hw_inj h1)
  · exact (hno_k a k hk).2 (hw_inj h2)

private abbrev ArcPairChoice (p q r : Fin 5) : Prop :=
  (∃ y : Fin 5, (y = q + 2 ∨ y = q + 3 ∨ y = q + 4) ∧
    (y = r + 2 ∨ y = r + 3 ∨ y = r + 4) ∧ y ≠ p + 2 ∧ y ≠ p + 3) ∨
  (∃ y : Fin 5, (y = q + 2 ∨ y = q + 3 ∨ y = q + 4) ∧
    (y = r + 2 ∨ y = r + 3 ∨ y = r + 4) ∧ y ≠ p + 3 ∧ y ≠ p + 4)

private lemma arcPairChoice_add (a p q r : Fin 5) (h : ArcPairChoice p q r) :
    ArcPairChoice (a + p) (a + q) (a + r) := by
  have shift : ∀ {u v : Fin 5}, u = v + 2 ∨ u = v + 3 ∨ u = v + 4 →
      a + u = (a + v) + 2 ∨ a + u = (a + v) + 3 ∨ a + u = (a + v) + 4 := by
    intro u v huv
    rcases huv with h2 | h3 | h4
    · left; rw [h2, add_assoc]
    · right; left; rw [h3, add_assoc]
    · right; right; rw [h4, add_assoc]
  rcases h with ⟨y, hq, hr, h2, h3⟩ | ⟨y, hq, hr, h3, h4⟩
  · exact Or.inl ⟨a + y, shift hq, shift hr,
      fun heq ↦ h2 (add_left_cancel (heq.trans (add_assoc a p 2))),
      fun heq ↦ h3 (add_left_cancel (heq.trans (add_assoc a p 3)))⟩
  · exact Or.inr ⟨a + y, shift hq, shift hr,
      fun heq ↦ h3 (add_left_cancel (heq.trans (add_assoc a p 3))),
      fun heq ↦ h4 (add_left_cancel (heq.trans (add_assoc a p 4)))⟩

private def arcPairBool (p q r : Fin 5) : Bool :=
  (List.finRange 5).any (fun y ↦
    (y == q + 2 || (y == q + 3 || y == q + 4)) &&
      (y == r + 2 || (y == r + 3 || y == r + 4)) && (y != p + 2 && y != p + 3)) ||
  (List.finRange 5).any (fun y ↦
    (y == q + 2 || (y == q + 3 || y == q + 4)) &&
      (y == r + 2 || (y == r + 3 || y == r + 4)) && (y != p + 3 && y != p + 4))

private lemma arcPairChoice_of_arcPairBool {p q r : Fin 5} (h : arcPairBool p q r = true) :
    ArcPairChoice p q r := by
  simp only [arcPairBool, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨y, ⟨⟨hyq, hyr⟩, h2, h3⟩⟩ | ⟨y, ⟨⟨hyq, hyr⟩, h3, h4⟩⟩
  · exact Or.inl ⟨y, hyq, hyr, h2, h3⟩
  · exact Or.inr ⟨y, hyq, hyr, h3, h4⟩

private lemma fin_five_arc_choice_zero_bool : ∀ b c : Fin 5,
    (arcPairBool 0 b c || arcPairBool b 0 c || arcPairBool c 0 b) = true := by
  decide

private lemma fin_five_arc_choice (a b c : Fin 5) :
    ArcPairChoice a b c ∨ ArcPairChoice b a c ∨ ArcPairChoice c a b := by
  have h := fin_five_arc_choice_zero_bool (b - a) (c - a)
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl (by
      simpa [add_zero, add_sub_cancel] using
        arcPairChoice_add a 0 (b - a) (c - a) (arcPairChoice_of_arcPairBool h))
  · exact Or.inr (Or.inl (by
      simpa [add_zero, add_sub_cancel] using
        arcPairChoice_add a (b - a) 0 (c - a) (arcPairChoice_of_arcPairBool h)))
  · exact Or.inr (Or.inr (by
      simpa [add_zero, add_sub_cancel] using
        arcPairChoice_add a (c - a) 0 (b - a) (arcPairChoice_of_arcPairBool h)))

/-- Exact two-color Ramsey bound `R(K_3, 2 K_3) ≤ 8`. -/
theorem edgeRamseyNumber₂_top_three_cliqueUnion_three_two_le :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (cliqueUnion (fun _ : Fin 2 ↦ 3)) ≤ 8 := by
  classical
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hno
  rw [not_or, ← not_cliqueFree_iff_top_isContained, not_not] at hno
  rcases hno with ⟨hG, hno_Gc⟩
  obtain ⟨T, -, hT⟩ := exists_isNClique_three_compl_of_subset hG (S := Finset.univ) (by simp)
  let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [hT.card_eq])).symm
  let t : Fin 3 → Fin 8 := fun i ↦ (eT i).val
  have ht_inj : Function.Injective t := fun i j h ↦ eT.injective (Subtype.ext h)
  have ht_mem : ∀ i, t i ∈ T := fun i ↦ (eT i).property
  have ht_adj : ∀ {i j : Fin 3}, i ≠ j → Gᶜ.Adj (t i) (t j) := fun {i j} hij ↦
    hT.isClique (ht_mem i) (ht_mem j) (ht_inj.ne hij)
  let W : Finset (Fin 8) := Finset.univ \ T
  have hW_card : W.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hT.card_eq]
  have hW_free : (Gᶜ.induce (W : Set (Fin 8))).CliqueFree 3 := by
    intro A hA
    rw [isNClique_induce_iff] at hA
    refine hno_Gc (cliqueUnion_const_two_of_disjoint_isNClique hT hA ?_)
    rw [Finset.disjoint_left]
    intro x hxT hxA
    obtain ⟨⟨x', hxW⟩, -, rfl⟩ := Finset.mem_map.mp hxA
    exact (Finset.mem_sdiff.mp hxW).2 hxT
  obtain ⟨w, hw_inj, hw_mem, hw_cyc, hw_edge⟩ :=
    exists_cycleFive_compl_of_card_five hG hW_card hW_free
  have hT_notW : ∀ i : Fin 3, t i ∉ W := fun i h ↦ (Finset.mem_sdiff.mp h).2 (ht_mem i)
  choose f hf using fun i : Fin 3 ↦
    exists_arc_of_subset_cycleFive hG hw_inj hw_mem hw_edge (hT_notW i) hW_free hW_card
  have hpair : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      ArcPairChoice (f i) (f j) (f k) → False := by
    intro i j k hij hik hjk harc
    have check : ∀ x y : Fin 5,
        (y = f j + 2 ∨ y = f j + 3 ∨ y = f j + 4) →
        (y = f k + 2 ∨ y = f k + 3 ∨ y = f k + 4) → y ≠ x → y ≠ x + 1 →
        (x = f i + 2 ∨ x = f i + 3 ∨ x = f i + 4) →
        (x + 1 = f i + 2 ∨ x + 1 = f i + 3 ∨ x + 1 = f i + 4) → False := by
      intro x y hyj hyk hyx hyx1 hxi hxi1
      have h1 : Gᶜ.IsNClique 3 {t i, w x, w (x + 1)} :=
        is3Clique_triple_iff.mpr ⟨hf i x hxi, hf i (x + 1) hxi1, hw_cyc x⟩
      have h2 : Gᶜ.IsNClique 3 {t j, t k, w y} :=
        is3Clique_triple_iff.mpr ⟨ht_adj hjk, hf j y hyj, hf k y hyk⟩
      refine hno_Gc (cliqueUnion_const_two_of_disjoint_isNClique h1 h2 ?_)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with heq | heq | heq
      · exact hij (ht_inj heq)
      · exact hik (ht_inj heq)
      · exact hT_notW i (heq ▸ hw_mem y)
      · exact hT_notW j (heq.symm ▸ hw_mem x)
      · exact hT_notW k (heq.symm ▸ hw_mem x)
      · exact hyx (hw_inj heq.symm)
      · exact hT_notW j (heq.symm ▸ hw_mem (x + 1))
      · exact hT_notW k (heq.symm ▸ hw_mem (x + 1))
      · exact hyx1 (hw_inj heq.symm)
    rcases harc with ⟨y, hyj, hyk, hy2, hy3⟩ | ⟨y, hyj, hyk, hy3, hy4⟩
    · exact check (f i + 2) y hyj hyk hy2 (by simpa [add_assoc] using hy3)
        (Or.inl rfl) (Or.inr (Or.inl (by rw [add_assoc]; rfl)))
    · exact check (f i + 3) y hyj hyk hy3 (by simpa [add_assoc] using hy4)
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by rw [add_assoc]; rfl)))
  rcases fin_five_arc_choice (f 0) (f 1) (f 2) with h0 | h1 | h2
  · exact hpair 0 1 2 (by decide) (by decide) (by decide) h0
  · exact hpair 1 0 2 (by decide) (by decide) (by decide) h1
  · exact hpair 2 0 1 (by decide) (by decide) (by decide) h2

end SmallUpperBounds

end SimpleGraph
