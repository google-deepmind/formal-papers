module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Cycle-Bipartite Path Surgery and the Gerencsér–Gyárfás Path Ramsey Theorem

This module develops surgical path-embedding lemmas from cycles, complete bipartite subgraphs, and
induced paths with complete bipartite extensions, and establishes the Gerencsér–Gyárfás two-color
path Ramsey theorem (1967):
$$R(P_m, P_n) = n + \lfloor m / 2 \rfloor - 1$$
for all integers $2 \le m \le n$, together with its symmetric and diagonal specializations,
unit-path boundary evaluations, and concrete nontrivial witnesses.

## Main declarations

- `SimpleGraph.Walk.IsCycle.pathGraph_add_one_isContained_of_adj_notMem`:
  extension of a simple cycle by an external neighbor to `pathGraph (c.length + 1)`.
- `SimpleGraph.pathGraph_two_mul_isContained_of_disjoint_adj`,
  `SimpleGraph.pathGraph_two_mul_add_one_isContained_of_disjoint_adj`,
  `SimpleGraph.pathGraph_add_two_mul_isContained_of_induce_disjoint_adj`:
  even and odd path containment across disjoint complete-bipartite vertex sets and extension of an
  induced `m`-vertex path in `A` by `2 * k` alternating vertices across `B` and `A`.
- `SimpleGraph.le_edgeRamseyNumber₂_pathGraph`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_le`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_eq_max_add_min_div_two_sub_one`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_self`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_self_eq_div`:
  lower bound, upper bound, ordered formula, symmetric `max`/`min` formula, and diagonal formulas
  for the Gerencsér–Gyárfás two-color path Ramsey theorem.
- `SimpleGraph.edgeRamseyNumber₂_pathGraph_one_left`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_one_right`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_two_two`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_three_three`,
  `SimpleGraph.edgeRamseyNumber₂_pathGraph_four_four`,
  `SimpleGraph.exists_nontrivial_pathRamsey_witness`:
  unit-path boundary values, small diagonal evaluations, and concrete nontrivial positive/extremal
  witnesses.

## References

* Matija Bucić, Amir Khamseh, *The (t-1)-chromatic Ramsey number for paths*, arXiv:2101.00779
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cycle, Complete-Bipartite, and Path Surgical Lemmas -/

section PathSurgery

/-- Rotating a simple cycle `c` to an incident vertex `u ∈ c.support` and prepending an edge from
an external vertex `w ∉ c.support` produces a copy of `pathGraph (c.length + 1)`. -/
theorem Walk.IsCycle.pathGraph_add_one_isContained_of_adj_notMem {V : Type*}
    {G : SimpleGraph V} {v u w : V} {c : G.Walk v v} (hc : c.IsCycle)
    (hu : u ∈ c.support) (hw : w ∉ c.support) (hadj : G.Adj w u) :
    pathGraph (c.length + 1) ⊑ G := by
  classical
  have hc' : (c.rotate u hu).IsCycle := hc.rotate hu
  have hp_path : (c.rotate u hu).dropLast.IsPath := hc'.isPath_dropLast
  have hw_not : w ∉ (c.rotate u hu).dropLast.support := by
    intro hmem
    rw [Walk.support_dropLast hc'.not_nil] at hmem
    have hmem_rot : w ∈ (c.rotate u hu).support := List.mem_of_mem_dropLast hmem
    exact hw ((Walk.mem_support_rotate_iff c u hu).mp hmem_rot)
  have hq_path : (Walk.cons hadj (c.rotate u hu).dropLast).IsPath := hp_path.cons hw_not
  have hlen : (Walk.cons hadj (c.rotate u hu).dropLast).length = c.length := by
    rw [Walk.length_cons, Walk.length_dropLast_add_one hc'.not_nil, Walk.length_rotate]
  have hp := hq_path.isContained_pathGraph
  rwa [hlen] at hp

private lemma pathGraph_isContained_of_disjoint_adj {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {n : ℕ} (hdisj : Disjoint A B)
    (hA : (n + 1) / 2 ≤ A.card) (hB : n / 2 ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    pathGraph n ⊑ G := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin ((n + 1) / 2)) (β := A) (by simp [hA])
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (n / 2)) (β := B) (by simp [hB])
  let φ : Fin n → V := fun x ↦
    if hx : x.val % 2 = 0 then
      (f ⟨x.val / 2, by omega⟩).val
    else
      (g ⟨x.val / 2, by omega⟩).val
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val (f.injective (Subtype.ext hxy))
      exact Fin.ext (by omega)
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      exact absurd (hxy ▸ (g _).property) (Finset.disjoint_left.mp hdisj (f _).property)
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      exact absurd (hxy.symm ▸ (g _).property) (Finset.disjoint_left.mp hdisj (f _).property)
    · simp only [φ, hx, hy, ↓reduceDIte] at hxy
      have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val (g.injective (Subtype.ext hxy))
      exact Fin.ext (by omega)
  refine ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
  rw [pathGraph_adj] at hxy
  by_cases hx : x.val % 2 = 0
  · have hy : y.val % 2 ≠ 0 := by omega
    simp only [φ, hx, hy, ↓reduceDIte]
    exact hadj _ (f _).property _ (g _).property
  · have hy : y.val % 2 = 0 := by omega
    simp only [φ, hx, hy, ↓reduceDIte]
    exact (hadj _ (f _).property _ (g _).property).symm

/-- If `A` and `B` are disjoint finsets of cardinality at least `k` with every vertex in `A`
adjacent to every vertex in `B`, then `G` contains `pathGraph (2 * k)`. -/
theorem pathGraph_two_mul_isContained_of_disjoint_adj {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {k : ℕ} (hdisj : Disjoint A B) (hA : k ≤ A.card) (hB : k ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    pathGraph (2 * k) ⊑ G :=
  pathGraph_isContained_of_disjoint_adj hdisj (by omega) (by omega) hadj

/-- If `A` and `B` are disjoint finsets with `k + 1 ≤ A.card`, `k ≤ B.card`, and every vertex in
`A` adjacent to every vertex in `B`, then `G` contains `pathGraph (2 * k + 1)`. -/
theorem pathGraph_two_mul_add_one_isContained_of_disjoint_adj {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {k : ℕ} (hdisj : Disjoint A B) (hA : k + 1 ≤ A.card) (hB : k ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    pathGraph (2 * k + 1) ⊑ G :=
  pathGraph_isContained_of_disjoint_adj hdisj (by omega) (by omega) hadj

/-- If `A` and `B` are disjoint finsets with all cross-edges present in `G`, `1 ≤ m`,
`m + k ≤ A.card`, `k ≤ B.card`, and `G.induce A` contains `pathGraph m`, then `G` contains
`pathGraph (m + 2 * k)`. -/
theorem pathGraph_add_two_mul_isContained_of_induce_disjoint_adj {V : Type*}
    {G : SimpleGraph V} {A B : Finset V} {m k : ℕ} (hdisj : Disjoint A B)
    (hm : 1 ≤ m) (hA : m + k ≤ A.card) (hB : k ≤ B.card)
    (hp : pathGraph m ⊑ G.induce (A : Set V))
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    pathGraph (m + 2 * k) ⊑ G := by
  classical
  obtain ⟨u₀, v₀, p₀, hp₀_path, hp₀_len⟩ := (pathGraph_isContained_iff_exists_isPath hm).mp hp
  have hext : ∀ r ≤ k, ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ p.length = m - 1 + 2 * r ∧ u ∈ A ∧
        (p.support.toFinset ∩ A).card ≤ m + r ∧ (p.support.toFinset ∩ B).card ≤ r := by
    intro r hr
    induction r with
    | zero =>
      let fA := (Copy.induce G (A : Set V)).toHom
      let q₀ := p₀.map fA
      have hq₀_path : q₀.IsPath := hp₀_path.map (Copy.induce G (A : Set V)).injective
      have hq₀_sub : q₀.support.toFinset ⊆ A := by
        intro x hx
        rw [List.mem_toFinset, Walk.support_map, List.mem_map] at hx
        rcases hx with ⟨y, -, rfl⟩
        exact y.property
      have hq₀_len : q₀.length = m - 1 := by
        rw [Walk.length_map, hp₀_len]
      refine ⟨fA u₀, fA v₀, q₀, hq₀_path, by rw [hq₀_len]; omega, u₀.property, ?_, ?_⟩
      · calc (q₀.support.toFinset ∩ A).card
            ≤ q₀.support.toFinset.card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ q₀.support.length := List.toFinset_card_le _
          _ = m := by rw [Walk.length_support, hq₀_len]; omega
      · have hempty : q₀.support.toFinset ∩ B = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hq₀_sub hdisj)
        simp [hempty]
    | succ r ih =>
      obtain ⟨u, v, p, hp_path, hp_len, huA, hcardA, hcardB⟩ := ih (Nat.le_of_succ_le hr)
      have hltA : (p.support.toFinset ∩ A).card < A.card := by omega
      have hltB : (p.support.toFinset ∩ B).card < B.card := by omega
      obtain ⟨a, haA, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hltA
      obtain ⟨b, hbB, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hltB
      have ha_supp : a ∉ p.support := fun h ↦
        ha_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h, haA⟩)
      have hb_supp : b ∉ p.support := fun h ↦
        hb_not (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h, hbB⟩)
      have hab_ne : a ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj haA (hEq ▸ hbB)
      have hbu : G.Adj b u := (hadj u huA b hbB).symm
      have hab : G.Adj a b := hadj a haA b hbB
      let p' : G.Walk a v := Walk.cons hab (Walk.cons hbu p)
      have hp'_path : p'.IsPath :=
        (hp_path.cons hb_supp).cons (by simp [hab_ne, ha_supp])
      have hb_notA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
      have ha_notB : a ∉ B := Finset.disjoint_left.mp hdisj haA
      have hsubA : p'.support.toFinset ∩ A ⊆ insert a (p.support.toFinset ∩ A) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx_s, hxA⟩
        simp only [p', Walk.support_cons, List.toFinset_cons, Finset.mem_insert] at hx_s
        rcases hx_s with rfl | rfl | hx_p
        · exact Finset.mem_insert_self x _
        · exact absurd hxA hb_notA
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx_p, hxA⟩)
      have hsubB : p'.support.toFinset ∩ B ⊆ insert b (p.support.toFinset ∩ B) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx_s, hxB⟩
        simp only [p', Walk.support_cons, List.toFinset_cons, Finset.mem_insert] at hx_s
        rcases hx_s with rfl | rfl | hx_p
        · exact absurd hxB ha_notB
        · exact Finset.mem_insert_self x _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx_p, hxB⟩)
      refine ⟨a, v, p', hp'_path, by simp [p', hp_len]; omega, haA, ?_, ?_⟩
      · exact (Finset.card_le_card hsubA).trans ((Finset.card_insert_le _ _).trans (by omega))
      · exact (Finset.card_le_card hsubB).trans ((Finset.card_insert_le _ _).trans (by omega))
  obtain ⟨u, v, p, hp_path, hp_len, -, -, -⟩ := hext k le_rfl
  exact (pathGraph_isContained_iff_exists_isPath (by omega)).mpr ⟨u, v, p, hp_path, by omega⟩

end PathSurgery

/-! ### 2. Gerencsér–Gyárfás Two-Color Path Ramsey Theorem (1967) -/

section GerencserGyarfas

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [compl_adj]

private lemma avoid_pathGraph_and_compl {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ¬ pathGraph m ⊑ completeBipartiteGraph (Fin (n - 1)) (Fin (m / 2 - 1)) ∧
      ¬ pathGraph n ⊑ (completeBipartiteGraph (Fin (n - 1)) (Fin (m / 2 - 1)))ᶜ := by
  set G := completeBipartiteGraph (Fin (n - 1)) (Fin (m / 2 - 1))
  constructor
  · rintro ⟨f⟩
    have hright : ∀ r : Fin (m / 2),
        ∃ b : Fin (m / 2 - 1),
          f ⟨2 * r.val, by omega⟩ = .inr b ∨ f ⟨2 * r.val + 1, by omega⟩ = .inr b := by
      intro r
      let u : Fin m := ⟨2 * r.val, by omega⟩
      let v : Fin m := ⟨2 * r.val + 1, by omega⟩
      have huv : (pathGraph m).Adj u v := by simp [u, v, pathGraph_adj]
      have hadj : G.Adj (f u) (f v) := f.toHom.map_adj huv
      cases hfu : f u with
      | inr b => exact ⟨b, Or.inl rfl⟩
      | inl a =>
        cases hfv : f v with
        | inr b => exact ⟨b, Or.inr rfl⟩
        | inl a' => simp [G, hfu, hfv] at hadj
    let ψ : Fin (m / 2) → Fin (m / 2 - 1) := fun r ↦ (hright r).choose
    have hψ_inj : Function.Injective ψ := by
      intro r₁ r₂ hEq
      rcases (hright r₁).choose_spec with h₁ | h₁ <;>
        rcases (hright r₂).choose_spec with h₂ | h₂
      · have hij := f.injective (h₁.trans (congrArg Sum.inr hEq |>.trans h₂.symm))
        have hval : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val hij
        exact Fin.ext (by omega)
      · have hij := f.injective (h₁.trans (congrArg Sum.inr hEq |>.trans h₂.symm))
        have hval : 2 * r₁.val = 2 * r₂.val + 1 := congrArg Fin.val hij
        omega
      · have hij := f.injective (h₁.trans (congrArg Sum.inr hEq |>.trans h₂.symm))
        have hval : 2 * r₁.val + 1 = 2 * r₂.val := congrArg Fin.val hij
        omega
      · have hij := f.injective (h₁.trans (congrArg Sum.inr hEq |>.trans h₂.symm))
        have hval : 2 * r₁.val + 1 = 2 * r₂.val + 1 := congrArg Fin.val hij
        exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective ψ hψ_inj
    simp only [Fintype.card_fin] at hcard
    omega
  · rintro ⟨g⟩
    have hsame : ∀ k : ℕ, (hk : k < n) →
        (g ⟨k, hk⟩).isLeft = (g ⟨0, by omega⟩).isLeft := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hadj_p : (pathGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
          simp [pathGraph_adj]
        have hadj_c : Gᶜ.Adj (g ⟨k, Nat.lt_of_succ_lt hk⟩) (g ⟨k + 1, hk⟩) :=
          g.toHom.map_adj hadj_p
        rw [compl_adj] at hadj_c
        rcases hadj_c with ⟨-, hnotG⟩
        cases hgk : g ⟨k, Nat.lt_of_succ_lt hk⟩ <;> cases hgk1 : g ⟨k + 1, hk⟩
        · simpa [hgk] using ih (Nat.lt_of_succ_lt hk)
        · exfalso; exact hnotG (by simp [G, hgk, hgk1])
        · exfalso; exact hnotG (by simp [G, hgk, hgk1])
        · simpa [hgk] using ih (Nat.lt_of_succ_lt hk)
    cases hg0 : g ⟨0, by omega⟩ with
    | inl _ =>
      have hall : ∀ x : Fin n, ∃ a : Fin (n - 1), g x = .inl a := fun x ↦ by
        have hx := hsame x.val x.isLt; rw [hg0] at hx
        cases hgx : g x <;> [exact ⟨_, rfl⟩; simp [hgx] at hx]
      have hinj : Function.Injective (fun x ↦ (hall x).choose) := fun x y hxy ↦
        g.injective ((hall x).choose_spec.trans (congrArg Sum.inl hxy |>.trans
          (hall y).choose_spec.symm))
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard; omega
    | inr _ =>
      have hall : ∀ x : Fin n, ∃ b : Fin (m / 2 - 1), g x = .inr b := fun x ↦ by
        have hx := hsame x.val x.isLt; rw [hg0] at hx
        cases hgx : g x <;> [simp [hgx] at hx; exact ⟨_, rfl⟩]
      have hinj : Function.Injective (fun x ↦ (hall x).choose) := fun x y hxy ↦
        g.injective ((hall x).choose_spec.trans (congrArg Sum.inr hxy |>.trans
          (hall y).choose_spec.symm))
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard; omega

/-- Lower bound in the Gerencsér–Gyárfás theorem: for `2 ≤ m ≤ n`,
`n + m / 2 - 1 ≤ edgeRamseyNumber₂ (pathGraph m) (pathGraph n)`, witnessed on
`n + m / 2 - 2` vertices by the complete bipartite graph $K_{n - 1, \lfloor m / 2 \rfloor - 1}$
and its complement $K_{n - 1} \sqcup K_{\lfloor m / 2 \rfloor - 1}$. -/
theorem le_edgeRamseyNumber₂_pathGraph {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    n + m / 2 - 1 ≤ edgeRamseyNumber₂ (pathGraph m) (pathGraph n) := by
  obtain ⟨h0, h1⟩ := avoid_pathGraph_and_compl hm hmn
  have hlt := lt_edgeRamseyNumber₂_of_avoid h0 h1
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hlt
  omega

private def reversePathCopy {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (p : Copy (pathGraph k) H) : Copy (pathGraph k) H where
  toHom := ⟨fun i ↦ p ⟨k - 1 - i.val, by omega⟩, fun {x y} hxy ↦ by
    rw [pathGraph_adj] at hxy
    exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)⟩
  injective' x y hxy := by
    have hEq : k - 1 - x.val = k - 1 - y.val := congrArg Fin.val (p.injective hxy)
    exact Fin.ext (by omega)

@[simp]
private lemma reversePathCopy_apply {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (p : Copy (pathGraph k) H) (i : Fin k) :
    reversePathCopy p i = p ⟨k - 1 - i.val, by omega⟩ := rfl

private def prependPathCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {w : V} (hw : ∀ i : Fin k, p i ≠ w)
    (hadj : H.Adj w (p ⟨0, hk⟩)) : Copy (pathGraph (k + 1)) H where
  toHom :=
    ⟨fun i ↦ if hi : i.val = 0 then w else p ⟨i.val - 1, by omega⟩,
      fun {x y} hxy ↦ by
        rw [pathGraph_adj] at hxy
        rcases hxy with hxy | hyx
        · by_cases hx : x.val = 0
          · have hy1 : y.val = 1 := by omega
            simp only [hx, ↓reduceDIte, hy1, Nat.one_ne_zero, Nat.sub_self]
            exact hadj
          · have hy0 : y.val ≠ 0 := by omega
            simp only [hx, hy0, ↓reduceDIte]
            exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
        · by_cases hy : y.val = 0
          · have hx1 : x.val = 1 := by omega
            simp only [hy, ↓reduceDIte, hx1, Nat.one_ne_zero, Nat.sub_self]
            exact hadj.symm
          · have hx0 : x.val ≠ 0 := by omega
            simp only [hy, hx0, ↓reduceDIte]
            exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)⟩
  injective' x y hxy := by
    dsimp at hxy
    by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
    · exact Fin.ext (hx.trans hy.symm)
    · simp only [hx, hy] at hxy
      exact absurd hxy.symm (hw _)
    · simp only [hx, hy] at hxy
      exact absurd hxy (hw _)
    · simp only [hx, hy] at hxy
      have hEq : x.val - 1 = y.val - 1 := congrArg Fin.val (p.injective hxy)
      exact Fin.ext (by omega)

@[simp]
private lemma prependPathCopy_apply {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {w : V} (hw : ∀ i : Fin k, p i ≠ w)
    (hadj : H.Adj w (p ⟨0, hk⟩)) (i : Fin (k + 1)) :
    prependPathCopy hk p hw hadj i =
      if _ : i.val = 0 then w else p ⟨i.val - 1, by omega⟩ := rfl

private lemma prependTwoPathCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {u v : V} (huv : u ≠ v)
    (hu : ∀ i : Fin k, p i ≠ u) (hv : ∀ i : Fin k, p i ≠ v)
    (hadj_uv : H.Adj u v) (hadj_v0 : H.Adj v (p ⟨0, hk⟩)) :
    pathGraph (k + 2) ⊑ H := by
  let p₁ := prependPathCopy hk p hv hadj_v0
  have hu₁ : ∀ i : Fin (k + 1), p₁ i ≠ u := fun i ↦ by
    by_cases hi : i.val = 0
    · simp [p₁, hi, huv.symm]
    · simp [p₁, hi, hu _]
  have hp₁0 : p₁ ⟨0, by omega⟩ = v := by simp [p₁]
  exact (prependPathCopy (by omega) p₁ hu₁ (hp₁0 ▸ hadj_uv)).isContained

private lemma appendEndsPathCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : Copy (pathGraph k) H) {u v : V} (huv : u ≠ v)
    (hu : ∀ i : Fin k, p i ≠ u) (hv : ∀ i : Fin k, p i ≠ v)
    (hadj0 : H.Adj u (p ⟨0, hk⟩)) (hadjk : H.Adj (p ⟨k - 1, by omega⟩) v) :
    pathGraph (k + 2) ⊑ H := by
  let p₁ := prependPathCopy hk p hu hadj0
  let p₂ := reversePathCopy p₁
  have hv₂ : ∀ j : Fin (k + 1), p₂ j ≠ v := fun j ↦ by
    simp only [p₂, reversePathCopy_apply, p₁, prependPathCopy_apply]
    split_ifs
    · exact huv
    · exact hv _
  have hp₂0 : p₂ ⟨0, by omega⟩ = p ⟨k - 1, by omega⟩ := by
    have hne0 : k + 1 - 1 - 0 ≠ 0 := by omega
    simp only [p₂, reversePathCopy_apply, p₁, prependPathCopy_apply, hne0, ↓reduceDIte]
    congr 1
  exact (prependPathCopy (by omega) p₂ hv₂ (hp₂0 ▸ hadjk.symm)).isContained

private lemma closeCycle_isContained_of_adj {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (p : Copy (pathGraph k) H) {x : V} (hx : ∀ i : Fin k, p i ≠ x)
    (h0 : H.Adj x (p ⟨0, by omega⟩)) (hk1 : H.Adj x (p ⟨k - 1, by omega⟩)) :
    cycleGraph (k + 1) ⊑ H := by
  let φ : Fin (k + 1) → V := fun i ↦ if hi : i.val < k then p ⟨i.val, hi⟩ else x
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [φ, ha, hb, ↓reduceDIte] at hab
      have hEq : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ := p.injective hab
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
    · simp only [φ, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hx _)
    · simp only [φ, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hx _)
    · exact Fin.ext (by omega)
  have hstep : ∀ {a b : Fin (k + 1)}, (b - a).val = 1 → H.Adj (φ a) (φ b) := by
    intro a b hba
    rcases Nat.lt_or_ge b.val a.val with hlt | hle
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hba
      have ha : ¬ a.val < k := by omega
      have hb : b.val < k := by omega
      have hb0 : b.val = 0 := by omega
      simp only [φ, ha, hb, ↓reduceDIte]
      simpa only [hb0] using h0
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at hba
      by_cases hb : b.val < k
      · have ha : a.val < k := by omega
        simp only [φ, ha, hb, ↓reduceDIte]
        exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
      · have ha : a.val < k := by omega
        have hak1 : a.val = k - 1 := by omega
        simp only [φ, ha, hb, ↓reduceDIte]
        have hEq : (⟨a.val, ha⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hak1
        rw [hEq]
        exact hk1.symm
  refine ⟨⟨⟨φ, fun {a b} hab ↦ ?_⟩, hφ_inj⟩⟩
  rcases cycleGraph_adj'.mp hab with h1 | h2
  · exact (hstep h1).symm
  · exact hstep h2

private def twistPathCopy {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (p : Copy (pathGraph k) H) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    (hadj : H.Adj (p ⟨k - 1, by omega⟩) (p ⟨r - 1, by omega⟩)) :
    Copy (pathGraph k) H where
  toHom :=
    ⟨fun i ↦ if hi : i.val < r then p ⟨i.val, i.isLt⟩ else p ⟨k - 1 + r - i.val, by omega⟩,
      fun {x y} hxy ↦ by
        have hstep : ∀ {u v : Fin k}, u.val + 1 = v.val →
            H.Adj (if hu : u.val < r then p ⟨u.val, u.isLt⟩ else p ⟨k - 1 + r - u.val, by omega⟩)
              (if hv : v.val < r then p ⟨v.val, v.isLt⟩
                else p ⟨k - 1 + r - v.val, by omega⟩) := by
          intro u v huv
          by_cases hv : v.val < r
          · have hu : u.val < r := by omega
            simp only [hu, hv, ↓reduceDIte]
            exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
          · by_cases hu : u.val < r
            · simp only [hu, hv, ↓reduceDIte]
              have hEq₁ : (⟨u.val, u.isLt⟩ : Fin k) = ⟨r - 1, by omega⟩ :=
                Fin.ext (by simp only; omega)
              have hEq₂ : (⟨k - 1 + r - v.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
                Fin.ext (by simp only; omega)
              rw [hEq₁, hEq₂]
              exact hadj.symm
            · simp only [hu, hv, ↓reduceDIte]
              exact p.toHom.map_adj (by rw [pathGraph_adj]; simp only; omega)
        rcases pathGraph_adj.mp hxy with h1 | h2
        · exact hstep h1
        · exact (hstep h2).symm⟩
  injective' x y hxy := by
    dsimp at hxy
    by_cases hx : x.val < r <;> by_cases hy : y.val < r <;>
      simp only [hx, hy, ↓reduceDIte] at hxy
    · exact Fin.ext (congrArg Fin.val (p.injective hxy))
    · have hv := congrArg Fin.val (p.injective hxy)
      change x.val = k - 1 + r - y.val at hv
      omega
    · have hv := congrArg Fin.val (p.injective hxy)
      change k - 1 + r - x.val = y.val at hv
      omega
    · have hv := congrArg Fin.val (p.injective hxy)
      change k - 1 + r - x.val = k - 1 + r - y.val at hv
      exact Fin.ext (by omega)

@[simp]
private lemma twistPathCopy_apply {V : Type*} {H : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (p : Copy (pathGraph k) H) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k)
    (hadj : H.Adj (p ⟨k - 1, by omega⟩) (p ⟨r - 1, by omega⟩)) (i : Fin k) :
    twistPathCopy hk p hr1 hrk hadj i =
      if hi : i.val < r then p ⟨i.val, i.isLt⟩ else p ⟨k - 1 + r - i.val, by omega⟩ := rfl

private lemma pathGraph_three_avoid_imp_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hmax : ∀ v x y : V, G.Adj v x → G.Adj v y → x = y) :
    pathGraph (Fintype.card V) ⊑ Gᶜ := by
  classical
  generalize hk : Fintype.card V = n at hn ⊢
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hk).symm
      have hne01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      have hne12 : e 1 ≠ e 2 := e.injective.ne (by decide)
      have hne02 : e 0 ≠ e 2 := e.injective.ne (by decide)
      have mk3 : ∀ a b c : V, a ≠ c → Gᶜ.Adj a b → Gᶜ.Adj b c → pathGraph 3 ⊑ Gᶜ := by
        intro a b c hac hab hbc
        have hp : (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath := by
          simp [Walk.isPath_def, hac, Gᶜ.ne_of_adj hab, Gᶜ.ne_of_adj hbc]
        exact hp.isContained_pathGraph
      by_cases h01 : G.Adj (e 0) (e 1)
      · exact mk3 (e 0) (e 2) (e 1) hne01
          ⟨hne02, fun h ↦ hne12 (hmax (e 0) (e 1) (e 2) h01 h)⟩
          ⟨hne12.symm, fun h ↦ hne02 (hmax (e 1) (e 0) (e 2) h01.symm h.symm)⟩
      · by_cases h12 : G.Adj (e 1) (e 2)
        · exact mk3 (e 1) (e 0) (e 2) hne12 ⟨hne01.symm, fun h ↦ h01 h.symm⟩
            ⟨hne02, fun h ↦ hne01 (hmax (e 2) (e 0) (e 1) h.symm h12.symm)⟩
        · exact mk3 (e 0) (e 1) (e 2) hne02 ⟨hne01, h01⟩ ⟨hne12, h12⟩
    · by_cases hiso : ∃ z : V, ∀ w : V, ¬ G.Adj z w
      · rcases hiso with ⟨z, hz⟩
        let S : Finset V := Finset.univ.erase z
        have hpS : pathGraph (n - 1) ⊑ (G.induce (S : Set V))ᶜ :=
          ih (n - 1) (by omega) (G.induce (S : Set V))
            (fun v x y hvx hvy ↦ Subtype.ext (hmax v.val x.val y.val hvx hvy))
            (by simp [S, hk]) (by omega)
        rw [compl_induce_eq] at hpS
        rcases hpS with ⟨f⟩
        let f' : Copy (pathGraph (n - 1)) Gᶜ := (Copy.induce Gᶜ (S : Set V)).comp f
        have hz_not : ∀ i : Fin (n - 1), f' i ≠ z := fun i hEq ↦
          (Finset.mem_erase.mp (f i).property).1 hEq
        have hc := (prependPathCopy (by omega) f' hz_not ⟨(hz_not _).symm, hz _⟩).isContained
        rwa [show n - 1 + 1 = n by omega] at hc
      · push Not at hiso
        obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        obtain ⟨v₀, huv⟩ := hiso u₀
        have huv_ne : u₀ ≠ v₀ := G.ne_of_adj huv
        let S : Finset V := (Finset.univ.erase u₀).erase v₀
        have hv_mem : v₀ ∈ Finset.univ.erase u₀ :=
          Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩
        have hScard : S.card = n - 2 := by
          have h1 : S.card + 1 = (Finset.univ.erase u₀).card :=
            Finset.card_erase_add_one hv_mem
          have h2 := Finset.card_erase_add_one (Finset.mem_univ u₀)
          rw [Finset.card_univ, hk] at h2; omega
        have hadj_Cross : ∀ s ∈ S, ∀ b ∈ ({u₀, v₀} : Finset V), Gᶜ.Adj s b := by
          intro s hs b hb
          have hs' : s ≠ v₀ ∧ s ≠ u₀ := by simpa [S] using hs
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact ⟨hs'.2, fun hsu ↦ hs'.1 (hmax b s v₀ hsu.symm huv)⟩
          · rw [Finset.mem_singleton.mp hb']
            exact ⟨hs'.1, fun hsv ↦ hs'.2 (hmax v₀ s u₀ hsv.symm huv.symm)⟩
        have hdisj : Disjoint S ({u₀, v₀} : Finset V) := by
          rw [Finset.disjoint_right]
          intro b hb hbS
          have hbS' : b ≠ v₀ ∧ b ≠ u₀ := by simpa [S] using hbS
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hbS'.2 rfl
          · exact hbS'.1 (Finset.mem_singleton.mp hb')
        by_cases hn4 : n = 4
        · rw [hn4] at hScard ⊢
          exact pathGraph_two_mul_isContained_of_disjoint_adj (k := 2) hdisj (by omega)
            (by simp [Finset.card_pair huv_ne]) hadj_Cross
        · have hpS : pathGraph (n - 2) ⊑ (G.induce (S : Set V))ᶜ :=
            ih (n - 2) (by omega) (G.induce (S : Set V))
              (fun w x y hwx hwy ↦ Subtype.ext (hmax w.val x.val y.val hwx hwy))
              (by simp [hScard]) (by omega)
          rw [compl_induce_eq] at hpS
          rcases hpS with ⟨f₀⟩
          let f' : Copy (pathGraph (n - 2)) Gᶜ := (Copy.induce Gᶜ (S : Set V)).comp f₀
          have hu_notS : u₀ ∉ S := Finset.disjoint_right.mp hdisj (by simp)
          have hv_notS : v₀ ∉ S := Finset.disjoint_right.mp hdisj (by simp)
          have hc := appendEndsPathCopy (by omega) f' huv_ne
            (fun i hEq ↦ hu_notS (hEq ▸ (f₀ i).property))
            (fun i hEq ↦ hv_notS (hEq ▸ (f₀ i).property))
            ((hadj_Cross _ (f₀ _).property u₀ (by simp)).symm)
            (hadj_Cross _ (f₀ _).property v₀ (by simp))
          rwa [show n - 2 + 2 = n by omega] at hc

private def PathRamseyIH (s : ℕ) : Prop :=
  ∀ a' b', 2 ≤ a' → 2 ≤ b' → a' + b' < s →
    edgeRamseyNumber₂ (pathGraph a') (pathGraph b') ≤ max a' b' + min a' b' / 2 - 1

private lemma sPred_card_and_subset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel Hᶜ.Adj] {k : ℕ} (hk : 2 ≤ k)
    (p : Copy (pathGraph k) H) (Idx : Finset (Fin k))
    (hne0 : ∀ i ∈ Idx, i.val ≠ 0)
    (hno_chord : ∀ i ∈ Idx, ¬ H.Adj (p ⟨k - 1, by omega⟩) (p ⟨i.val - 1, by omega⟩)) :
    let Spred := Idx.image (fun i ↦ p ⟨i.val - 1, by omega⟩)
    Spred.card = Idx.card ∧ Spred ⊆ Finset.univ.image (fun i ↦ p i) ∧
      Spred ⊆ Hᶜ.neighborFinset (p ⟨k - 1, by omega⟩) := by
  intro Spred
  have hinj : Set.InjOn (fun i : Fin k ↦ p ⟨i.val - 1, by omega⟩) Idx := by
    intro i hi j hj hij
    have hi0 := hne0 i hi; have hj0 := hne0 j hj
    have hEq : i.val - 1 = j.val - 1 := congrArg Fin.val (p.injective hij)
    exact Fin.ext (by omega)
  refine ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw
    rw [mem_neighborFinset]
    rcases Finset.mem_image.mp hw with ⟨i, hiIdx, rfl⟩
    have hi0 := hne0 i hiIdx
    refine ⟨fun hEq ↦ ?_, hno_chord i hiIdx⟩
    have hv := congrArg Fin.val (p.injective hEq)
    change k - 1 = i.val - 1 at hv; omega

private lemma cycle_imp_pathGraph_or_compl {V : Type*} [Fintype V]
    {H : SimpleGraph V} {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hcard : Fintype.card V = max a b + min a b / 2 - 1) (ih : PathRamseyIH (a + b))
    (hcyc : cycleGraph (a - 1) ⊑ H) :
    pathGraph a ⊑ H ∨ pathGraph b ⊑ Hᶜ := by
  classical
  obtain ⟨v₀, c, hc, hc_len⟩ :=
    (cycleGraph_isContained_iff (by omega)).mp hcyc
  let C : Finset V := c.support.toFinset
  have hC_eq : C = c.support.tail.toFinset := by
    dsimp [C]; conv_lhs => rw [← Walk.cons_tail_support c, List.toFinset_cons]
    exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil))
  have htail_len : c.support.tail.length = c.length := by simp
  have hC_card : C.card = a - 1 := by
    rw [hC_eq, List.toFinset_card_of_nodup hc.support_nodup, htail_len, hc_len]
  let Q : Finset V := Finset.univ \ C
  have hdisj : Disjoint C Q := Finset.disjoint_sdiff
  have hQ_card : C.card + Q.card = Fintype.card V := by
    have hsub : C ⊆ Finset.univ := Finset.subset_univ C
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
    have hle : C.card ≤ Fintype.card V := by rw [← Finset.card_univ]; exact Finset.card_le_card hsub
    omega
  by_cases hedge : ∃ u ∈ C, ∃ w ∈ Q, H.Adj w u
  · rcases hedge with ⟨u, huC, w, hwQ, hwu⟩
    have hp := hc.pathGraph_add_one_isContained_of_adj_notMem (List.mem_toFinset.mp huC)
      (fun hw ↦ (Finset.mem_sdiff.mp hwQ).2 (List.mem_toFinset.mpr hw)) hwu
    rw [hc_len, show a - 1 + 1 = a by omega] at hp
    exact Or.inl hp
  · push Not at hedge
    have hadj_compl : ∀ u ∈ C, ∀ w ∈ Q, Hᶜ.Adj u w := fun u huC w hwQ ↦
      ⟨fun hEq ↦ Finset.disjoint_left.mp hdisj huC (hEq ▸ hwQ),
        fun huw ↦ hedge u huC w hwQ huw.symm⟩
    set q := Q.card
    rcases lt_trichotomy (a - 1) q with hlt | heq | hgt
    · by_cases hb_small : b ≤ 2 * (a - 1) + 1
      · have hp := pathGraph_two_mul_add_one_isContained_of_disjoint_adj
          hdisj.symm (k := a - 1) (by omega) (by omega)
          (fun w hwQ u huC ↦ (hadj_compl u huC w hwQ).symm)
        exact Or.inr ((pathGraph_isContained_iff.mpr hb_small).trans hp)
      · let b' := b - 2 * (a - 1)
        have hRamsey : edgeRamseyNumber₂ (pathGraph a) (pathGraph b') ≤
            Nat.card (Q : Set V) := by
          calc edgeRamseyNumber₂ (pathGraph a) (pathGraph b')
              ≤ max a b' + min a b' / 2 - 1 := ih a b' (by omega) (by omega) (by omega)
            _ ≤ q := by omega
            _ = Nat.card (Q : Set V) := by simp [q]
        rcases isContained_or_compl_of_edgeRamseyNumber₂_le
            (G := H.induce (Q : Set V)) hRamsey with hHQ | hHcQ
        · exact Or.inl (hHQ.trans (Copy.induce H (Q : Set V)).isContained)
        · rw [compl_induce_eq] at hHcQ
          have hext := pathGraph_add_two_mul_isContained_of_induce_disjoint_adj
            hdisj.symm (m := b') (k := a - 1) (by omega) (by omega) (by omega) hHcQ
            (fun w hwQ u huC ↦ (hadj_compl u huC w hwQ).symm)
          rw [show b' + 2 * (a - 1) = b by omega] at hext
          exact Or.inr hext
    · have hp := pathGraph_two_mul_isContained_of_disjoint_adj
        hdisj (k := q) (by omega) le_rfl hadj_compl
      exact Or.inr ((pathGraph_isContained_iff.mpr (by omega : b ≤ 2 * q)).trans hp)
    · have hp := pathGraph_two_mul_add_one_isContained_of_disjoint_adj
        hdisj (k := q) (by omega) le_rfl hadj_compl
      exact Or.inr ((pathGraph_isContained_iff.mpr (by omega : b ≤ 2 * q + 1)).trans hp)

private lemma maxDegree_case1_pathGraph_or_compl {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj]
    {k b : ℕ} (hk : 2 ≤ k) (hb : 4 ≤ b)
    (hcard : Fintype.card V = max (k + 2) b + min (k + 2) b / 2 - 1)
    (ih : PathRamseyIH (k + 2 + b)) {x : V} (hdegHc : ∀ v : V, Hᶜ.degree v ≤ H.degree x)
    (p : Copy (pathGraph k) H) (hx_not : ∀ i : Fin k, p i ≠ x)
    (hxy : H.Adj x (p ⟨0, by omega⟩)) (hxz : Hᶜ.Adj x (p ⟨k - 1, by omega⟩)) :
    pathGraph (k + 2) ⊑ H ∨ pathGraph b ⊑ Hᶜ := by
  classical
  have hp_inj : Function.Injective (fun i ↦ p i) := p.injective
  let Pset : Finset V := Finset.univ.image (fun i ↦ p i)
  have hPset_card : Pset.card = k := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hx_not_Pset : x ∉ Pset := fun hxP ↦ by
    rcases Finset.mem_image.mp hxP with ⟨i, -, hi⟩; exact hx_not i hi
  by_cases hout : ∃ u : V, u ∉ Pset ∧ H.Adj x u
  · rcases hout with ⟨u, hu_notP, hxu⟩
    exact Or.inl (prependTwoPathCopy (by omega) p (H.ne_of_adj hxu).symm
      (fun i hEq ↦ hu_notP (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      hx_not hxu.symm hxy)
  · push Not at hout
    let y : V := p ⟨0, by omega⟩
    let z : V := p ⟨k - 1, by omega⟩
    let Idx : Finset (Fin k) :=
      Finset.univ.filter (fun i : Fin k ↦ i.val ≠ 0 ∧ H.Adj x (p i))
    have hIdx_img : Idx.image (fun i ↦ p i) = (H.neighborFinset x).erase y := by
      ext w
      simp only [Idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun ⟨i, ⟨hi0, hxi⟩, h⟩ ↦
        ⟨fun hEq ↦ hi0 (congrArg Fin.val (p.injective (h.trans hEq))), h ▸ hxi⟩,
        fun ⟨hwy, hxw⟩ ↦ ?_⟩
      have hwP : w ∈ Pset := by by_contra hw_notP; exact hout w hw_notP hxw
      rcases Finset.mem_image.mp hwP with ⟨i, -, rfl⟩
      exact ⟨i, ⟨fun hi0 ↦ hwy (congrArg p (Fin.ext hi0)), hxw⟩, rfl⟩
    have hIdx_card : Idx.card + 1 = H.degree x := by
      rw [← Finset.card_image_of_injective Idx hp_inj, hIdx_img,
        ← card_neighborFinset_eq_degree,
        Finset.card_erase_add_one ((mem_neighborFinset H x y).mpr hxy)]
    by_cases hchord : ∃ i ∈ Idx, H.Adj z (p ⟨i.val - 1, by omega⟩)
    · rcases hchord with ⟨i, hiIdx, hzi⟩
      rcases (Finset.mem_filter.mp hiIdx).2 with ⟨hi0, hxi⟩
      let q := twistPathCopy hk p (r := i.val) (by omega) i.isLt hzi
      have hq_not_x : ∀ j : Fin k, q j ≠ x := fun j ↦ by
        simp only [q, twistPathCopy_apply]; split_ifs <;> exact hx_not _
      have hq0 : q ⟨0, by omega⟩ = y := by simp [q, y, show (0 : ℕ) < i.val by omega]
      have hqk1 : q ⟨k - 1, by omega⟩ = p i := by
        have hnot : ¬ k - 1 < i.val := by omega
        simp only [q, twistPathCopy_apply, hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp only; omega)
      exact cycle_imp_pathGraph_or_compl (by omega) hb hcard ih
        (closeCycle_isContained_of_adj hk q hq_not_x (hq0 ▸ hxy) (hqk1 ▸ hxi))
    · push Not at hchord
      have hlt_univ : (insert x Pset).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_insert_of_notMem hx_not_Pset, hPset_card, Finset.card_univ, hcard]; omega
      obtain ⟨u, -, hu_not_ins⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      have hux : u ≠ x := fun hEq ↦ hu_not_ins (hEq ▸ Finset.mem_insert_self x Pset)
      have hu_notP : u ∉ Pset := fun hP ↦ hu_not_ins (Finset.mem_insert_of_mem hP)
      by_cases hzu : H.Adj z u
      · exact Or.inl (appendEndsPathCopy (by omega) p hux.symm hx_not
          (fun i hEq ↦ hu_notP (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) hxy hzu)
      · obtain ⟨hSpred_card, hSpred_P, hSpred_nbr⟩ := sPred_card_and_subset hk p Idx
          (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hchord
        let Spred := Idx.image (fun i : Fin k ↦ p ⟨i.val - 1, by omega⟩)
        have hz_mem_P : z ∈ Pset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hzu_c : Hᶜ.Adj z u := ⟨fun hEq ↦ hu_notP (hEq ▸ hz_mem_P), hzu⟩
        have hsub : insert x (insert u Spred) ⊆ Hᶜ.neighborFinset z := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (mem_neighborFinset Hᶜ z w).mpr hxz.symm
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · exact (mem_neighborFinset Hᶜ z w).mpr hzu_c
            · exact hSpred_nbr hw''
        have hu_not_Spred : u ∉ Spred := fun h ↦ hu_notP (hSpred_P h)
        have hx_not_ins : x ∉ insert u Spred := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hux.symm, fun h ↦ hx_not_Pset (hSpred_P h)⟩
        have hdeg_le : (insert x (insert u Spred)).card ≤ Hᶜ.degree z := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hx_not_ins,
          Finset.card_insert_of_notMem hu_not_Spred, hSpred_card] at hdeg_le
        have hmax_z := hdegHc z
        omega

private lemma maxDegree_pathGraph_or_compl {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj]
    {k b : ℕ} (hk : 2 ≤ k) (hb : 4 ≤ b)
    (hcard : Fintype.card V = max (k + 2) b + min (k + 2) b / 2 - 1)
    (ih : PathRamseyIH (k + 2 + b)) {x : V} (hdegHc : ∀ v : V, Hᶜ.degree v ≤ H.degree x)
    (p : Copy (pathGraph k) H) (hx_not : ∀ i : Fin k, p i ≠ x) :
    pathGraph (k + 2) ⊑ H ∨ pathGraph b ⊑ Hᶜ := by
  classical
  let y : V := p ⟨0, by omega⟩
  let z : V := p ⟨k - 1, by omega⟩
  have hxy_ne : x ≠ y := (hx_not _).symm
  have hxz_ne : x ≠ z := (hx_not _).symm
  by_cases hxy : H.Adj x y
  · by_cases hxz : H.Adj x z
    · exact cycle_imp_pathGraph_or_compl (by omega) hb hcard ih
        (closeCycle_isContained_of_adj hk p hx_not hxy hxz)
    · exact maxDegree_case1_pathGraph_or_compl hk hb hcard ih hdegHc p hx_not hxy ⟨hxz_ne, hxz⟩
  · by_cases hxz : H.Adj x z
    · let p' := reversePathCopy p
      have hp'0 : p' ⟨0, by omega⟩ = z := by simp [p', z]
      have hp'k : p' ⟨k - 1, by omega⟩ = y := by
        simp only [p', reversePathCopy_apply, y]; congr 1; exact Fin.ext (by simp only; omega)
      exact maxDegree_case1_pathGraph_or_compl hk hb hcard ih hdegHc p'
        (fun i ↦ by simp [p', hx_not _]) (hp'0 ▸ hxz) (hp'k ▸ ⟨hxy_ne, hxy⟩)
    · have hxy_c : Hᶜ.Adj x y := ⟨hxy_ne, hxy⟩
      have hxz_c : Hᶜ.Adj x z := ⟨hxz_ne, hxz⟩
      have hp_inj : Function.Injective (fun i ↦ p i) := p.injective
      let Pset : Finset V := Finset.univ.image (fun i ↦ p i)
      let Idx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ H.Adj x (p i))
      have hIdx_ne0 : ∀ i ∈ Idx, i.val ≠ 0 := fun i hi h0 ↦ by
        have hadj := (Finset.mem_filter.mp hi).2
        rw [show i = ⟨0, by omega⟩ from Fin.ext h0] at hadj; exact hxy hadj
      by_cases hchord : ∃ i ∈ Idx, H.Adj z (p ⟨i.val - 1, by omega⟩)
      · rcases hchord with ⟨i, hiIdx, hzi⟩
        have hi0 := hIdx_ne0 i hiIdx
        have hxi := (Finset.mem_filter.mp hiIdx).2
        let q := twistPathCopy hk p (r := i.val) (by omega) i.isLt hzi
        let q' := reversePathCopy q
        have hq'_not_x : ∀ j : Fin k, q' j ≠ x := fun j ↦ by
          simp only [q', reversePathCopy_apply, q, twistPathCopy_apply]
          split_ifs <;> exact hx_not _
        have hq'0 : q' ⟨0, by omega⟩ = p i := by
          have hnot : ¬ k - 1 - 0 < i.val := by omega
          simp only [q', reversePathCopy_apply, q, twistPathCopy_apply, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp only; omega)
        have hq'last : q' ⟨k - 1, by omega⟩ = y := by
          have hlt : k - 1 - (k - 1) < i.val := by omega
          simp only [q', reversePathCopy_apply, q, twistPathCopy_apply, hlt, ↓reduceDIte, y]
          congr 1; exact Fin.ext (by simp only; omega)
        exact maxDegree_case1_pathGraph_or_compl hk hb hcard ih hdegHc q' hq'_not_x
          (hq'0 ▸ hxi) (hq'last ▸ hxy_c)
      · push Not at hchord
        let Out : Finset V := H.neighborFinset x \ Pset
        by_cases hout_adj : ∃ u ∈ Out, H.Adj z u
        · rcases hout_adj with ⟨u, huOut, hzu⟩
          rcases Finset.mem_sdiff.mp huOut with ⟨hu_nbr, hu_notP⟩
          have hxu : H.Adj x u := (mem_neighborFinset H x u).mp hu_nbr
          let p₁ := reversePathCopy p
          have hp₁0 : p₁ ⟨0, by omega⟩ = z := by simp [p₁, z]
          exact Or.inl (prependTwoPathCopy (by omega) p₁ (H.ne_of_adj hxu)
            (fun j ↦ by simp [p₁, hx_not _])
            (fun j hEq ↦ hu_notP (by
              simp only [p₁, reversePathCopy_apply] at hEq
              exact hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            hxu (hp₁0 ▸ hzu.symm))
        · push Not at hout_adj
          have hIdx_img : Idx.image (fun i ↦ p i) = H.neighborFinset x ∩ Pset := by
            ext w
            simp only [Idx, Pset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_inter, mem_neighborFinset]
            exact ⟨fun ⟨i, hxi, h⟩ ↦ ⟨h ▸ hxi, i, h⟩, fun ⟨hxw, i, h⟩ ↦ ⟨i, h.symm ▸ hxw, h⟩⟩
          have hsum_deg : Idx.card + Out.card = H.degree x := by
            rw [← Finset.card_image_of_injective Idx hp_inj, hIdx_img,
              ← card_neighborFinset_eq_degree]
            exact Finset.card_inter_add_card_sdiff (H.neighborFinset x) Pset
          obtain ⟨hSpred_card, hSpred_P, hSpred_nbr⟩ :=
            sPred_card_and_subset hk p Idx hIdx_ne0 hchord
          let Spred := Idx.image (fun i : Fin k ↦ p ⟨i.val - 1, by omega⟩)
          have hdisj_SO : Disjoint Spred Out :=
            Disjoint.mono_left hSpred_P Finset.disjoint_sdiff
          have hx_not_Pset : x ∉ Pset := fun hxP ↦ by
            rcases Finset.mem_image.mp hxP with ⟨i, -, hi⟩; exact hx_not i hi
          have hx_not_SO : x ∉ Spred ∪ Out := by
            rw [Finset.mem_union, not_or]
            exact ⟨fun h ↦ hx_not_Pset (hSpred_P h), fun h ↦
              H.ne_of_adj ((mem_neighborFinset H x x).mp (Finset.mem_sdiff.mp h).1) rfl⟩
          have hz_mem_P : z ∈ Pset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hsub : insert x (Spred ∪ Out) ⊆ Hᶜ.neighborFinset z := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact (mem_neighborFinset Hᶜ z w).mpr hxz_c.symm
            · rcases Finset.mem_union.mp hw' with hwS | hwO
              · exact hSpred_nbr hwS
              · exact (mem_neighborFinset Hᶜ z w).mpr
                  ⟨fun hEq ↦ (Finset.mem_sdiff.mp hwO).2 (hEq ▸ hz_mem_P), hout_adj w hwO⟩
          have hdeg_le : (insert x (Spred ∪ Out)).card ≤ Hᶜ.degree z := by
            rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hx_not_SO,
            Finset.card_union_of_disjoint hdisj_SO, hSpred_card] at hdeg_le
          have hmax_z := hdegHc z
          omega

private lemma sym_step_pathGraph_or_compl {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj]
    {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hcard : Fintype.card V = max a b + min a b / 2 - 1) (ih : PathRamseyIH (a + b))
    {x : V} (hdegHc : ∀ v : V, Hᶜ.degree v ≤ H.degree x) :
    pathGraph a ⊑ H ∨ pathGraph b ⊑ Hᶜ := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  let S : Finset V := Finset.univ.erase x
  have hS_card : S.card = max (k + 2) b + min (k + 2) b / 2 - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]; omega
  have hRamsey : edgeRamseyNumber₂ (pathGraph k) (pathGraph b) ≤ Nat.card (S : Set V) := by
    calc edgeRamseyNumber₂ (pathGraph k) (pathGraph b)
        ≤ max k b + min k b / 2 - 1 := ih k b (by omega) (by omega) (by omega)
      _ ≤ S.card := by omega
      _ = Nat.card (S : Set V) := by simp
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le
      (G := H.induce (S : Set V)) hRamsey with hHS | hHcS
  · rcases hHS with ⟨p₀⟩
    let p : Copy (pathGraph k) H := (Copy.induce H (S : Set V)).comp p₀
    exact maxDegree_pathGraph_or_compl (by omega) hb hcard ih hdegHc p
      (fun i ↦ (Finset.mem_erase.mp (p₀ i).property).1)
  · rw [compl_induce_eq] at hHcS
    exact Or.inr (hHcS.trans (Copy.induce Hᶜ (S : Set V)).isContained)

private lemma edgeRamseyNumber₂_pathGraph_le_max_min :
    ∀ s : ℕ, ∀ a b : ℕ, a + b = s → 2 ≤ a → 2 ≤ b →
      edgeRamseyNumber₂ (pathGraph a) (pathGraph b) ≤ max a b + min a b / 2 - 1 := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hab ha hb
    suffices hord : ∀ m n : ℕ, m + n = s → 2 ≤ m → m ≤ n →
        edgeRamseyNumber₂ (pathGraph m) (pathGraph n) ≤ n + m / 2 - 1 by
      rcases le_total a b with hle | hge
      · rw [max_eq_right hle, min_eq_left hle]; exact hord a b hab ha hle
      · rw [edgeRamseyNumber₂_comm, max_eq_left hge, min_eq_right hge]
        exact hord b a (by omega) hb hge
    intro m n hmn_sum hm hmn
    by_cases hm2 : m = 2
    · subst hm2
      simp only [Nat.reduceDiv, Nat.add_sub_cancel]
      rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
      intro G
      by_cases hedge : ∃ u v : Fin n, G.Adj u v
      · rcases hedge with ⟨u, v, huv⟩
        have hp : (Walk.cons huv Walk.nil).IsPath := by simp [Walk.isPath_def, G.ne_of_adj huv]
        exact Or.inl hp.isContained_pathGraph
      · push Not at hedge
        have hGc : Gᶜ = ⊤ := by ext u v; simp [compl_adj, hedge u v]
        rw [hGc]; exact Or.inr (Copy.ofLE (pathGraph n) ⊤ le_top).isContained
    · by_cases hm3 : m = 3
      · subst hm3
        simp only [Nat.reduceDiv, Nat.add_sub_cancel]
        rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
        intro G
        by_cases hp3 : pathGraph 3 ⊑ G
        · exact Or.inl hp3
        · have hmax : ∀ v x y : Fin n, G.Adj v x → G.Adj v y → x = y := by
            intro v x y hvx hvy; by_contra hxy
            have hp : (Walk.cons hvx.symm (Walk.cons hvy Walk.nil)).IsPath := by
              simp [Walk.isPath_def, hxy, (G.ne_of_adj hvx).symm, G.ne_of_adj hvy]
            exact hp3 hp.isContained_pathGraph
          have hc := pathGraph_three_avoid_imp_compl G (by simp; omega) hmax
          rw [Fintype.card_fin] at hc; exact Or.inr hc
      · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
        intro G
        classical
        have hm4 : 4 ≤ m := by omega
        have hn4 : 4 ≤ n := by omega
        let N := n + m / 2 - 1
        have hN_pos : (Finset.univ : Finset (Fin N)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
        obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) hN_pos
        obtain ⟨x₁, -, hx₁⟩ := Finset.exists_max_image Finset.univ (fun v ↦ Gᶜ.degree v) hN_pos
        have ih' : PathRamseyIH (m + n) :=
          fun a' b' ha' hb' hlt ↦ ih (a' + b') (by omega) a' b' rfl ha' hb'
        by_cases hcmp : Gᶜ.degree x₁ ≤ G.degree x₀
        · have hcard : Fintype.card (Fin N) = max m n + min m n / 2 - 1 := by
            rw [Fintype.card_fin, max_eq_right hmn, min_eq_left hmn]
          exact sym_step_pathGraph_or_compl G hm4 hn4 hcard ih'
            (fun v ↦ (hx₁ v (Finset.mem_univ v)).trans hcmp)
        · have hcard : Fintype.card (Fin N) = max n m + min n m / 2 - 1 := by
            rw [Fintype.card_fin, max_eq_left hmn, min_eq_right hmn]
          have ih_sym : PathRamseyIH (n + m) :=
            fun a' b' ha' hb' hlt ↦ ih' a' b' ha' hb' (by omega)
          have hdeg_c : ∀ v : Fin N, Gᶜᶜ.degree v ≤ Gᶜ.degree x₁ := by
            intro v
            have hnb : Gᶜᶜ.neighborFinset v = G.neighborFinset v := by ext w; simp
            rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]
            exact (hx₀ v (Finset.mem_univ v)).trans (Nat.le_of_lt (not_le.mp hcmp))
          rcases sym_step_pathGraph_or_compl Gᶜ hn4 hm4 hcard ih_sym hdeg_c with h1 | h0
          · exact Or.inr h1
          · rw [compl_compl] at h0; exact Or.inl h0

/-- Upper bound in the Gerencsér–Gyárfás theorem: for `2 ≤ m ≤ n`,
`edgeRamseyNumber₂ (pathGraph m) (pathGraph n) ≤ n + m / 2 - 1`. -/
theorem edgeRamseyNumber₂_pathGraph_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    edgeRamseyNumber₂ (pathGraph m) (pathGraph n) ≤ n + m / 2 - 1 := by
  simpa only [max_eq_right hmn, min_eq_left hmn] using
    edgeRamseyNumber₂_pathGraph_le_max_min (m + n) m n rfl hm (hm.trans hmn)

/-- Gerencsér–Gyárfás two-color path Ramsey theorem (1967): for `2 ≤ m ≤ n`,
$$R(P_m, P_n) = n + \lfloor m / 2 \rfloor - 1.$$ -/
theorem edgeRamseyNumber₂_pathGraph {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    edgeRamseyNumber₂ (pathGraph m) (pathGraph n) = n + m / 2 - 1 :=
  le_antisymm (edgeRamseyNumber₂_pathGraph_le hm hmn) (le_edgeRamseyNumber₂_pathGraph hm hmn)

/-- Symmetric form of the Gerencsér–Gyárfás theorem: for `2 ≤ m` and `2 ≤ n`,
$$R(P_m, P_n) = \max(m, n) + \lfloor \min(m, n) / 2 \rfloor - 1.$$ -/
theorem edgeRamseyNumber₂_pathGraph_eq_max_add_min_div_two_sub_one {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (pathGraph m) (pathGraph n) = max m n + min m n / 2 - 1 := by
  rcases le_total m n with hmn | hnm
  · rw [max_eq_right hmn, min_eq_left hmn, edgeRamseyNumber₂_pathGraph hm hmn]
  · rw [edgeRamseyNumber₂_comm, max_eq_left hnm, min_eq_right hnm,
      edgeRamseyNumber₂_pathGraph hn hnm]

/-- Diagonal two-color path Ramsey formula: for `2 ≤ n`,
`edgeRamseyNumber₂ (pathGraph n) (pathGraph n) = n + n / 2 - 1`. -/
theorem edgeRamseyNumber₂_pathGraph_self {n : ℕ} (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (pathGraph n) (pathGraph n) = n + n / 2 - 1 :=
  edgeRamseyNumber₂_pathGraph hn le_rfl

/-- Quotient form of the diagonal two-color path Ramsey formula: for `2 ≤ n`,
`edgeRamseyNumber₂ (pathGraph n) (pathGraph n) = (3 * n - 2) / 2`. -/
theorem edgeRamseyNumber₂_pathGraph_self_eq_div {n : ℕ} (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (pathGraph n) (pathGraph n) = (3 * n - 2) / 2 := by
  rw [edgeRamseyNumber₂_pathGraph_self hn]
  omega

end GerencserGyarfas

/-! ### 3. Boundary Values, Small Diagonal Benchmarks, and Witnesses -/

section BoundaryAndWitnesses

/-- Unit-path left boundary case: for `1 ≤ n`,
`edgeRamseyNumber₂ (pathGraph 1) (pathGraph n) = 1`. -/
theorem edgeRamseyNumber₂_pathGraph_one_left {n : ℕ} (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (pathGraph 1) (pathGraph n) = 1 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro G
    refine Or.inl ⟨⟨⟨id, fun {x y} hxy ↦ ?_⟩, Function.injective_id⟩⟩
    exact absurd (Subsingleton.elim x y) ((pathGraph 1).ne_of_adj hxy)
  · have h0 : ¬ pathGraph 1 ⊑ (⊥ : SimpleGraph (Fin 0)) := by
      rintro ⟨c⟩
      exact Fin.elim0 (c 0)
    have h1 : ¬ pathGraph n ⊑ (⊥ : SimpleGraph (Fin 0))ᶜ := by
      rintro ⟨c⟩
      exact Fin.elim0 (c ⟨0, hn⟩)
    have hlt := lt_edgeRamseyNumber₂_of_avoid h0 h1
    rw [Nat.card_fin] at hlt
    omega

/-- Unit-path right boundary case: for `1 ≤ n`,
`edgeRamseyNumber₂ (pathGraph n) (pathGraph 1) = 1`. -/
theorem edgeRamseyNumber₂_pathGraph_one_right {n : ℕ} (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (pathGraph n) (pathGraph 1) = 1 := by
  rw [edgeRamseyNumber₂_comm, edgeRamseyNumber₂_pathGraph_one_left hn]

/-- Exact diagonal path Ramsey evaluation $R(P_2, P_2) = 2$. -/
theorem edgeRamseyNumber₂_pathGraph_two_two :
    edgeRamseyNumber₂ (pathGraph 2) (pathGraph 2) = 2 := by
  simpa using edgeRamseyNumber₂_pathGraph_self (n := 2) (by decide)

/-- Exact diagonal path Ramsey evaluation $R(P_3, P_3) = 3$. -/
theorem edgeRamseyNumber₂_pathGraph_three_three :
    edgeRamseyNumber₂ (pathGraph 3) (pathGraph 3) = 3 := by
  simpa using edgeRamseyNumber₂_pathGraph_self (n := 3) (by decide)

/-- Exact diagonal path Ramsey evaluation $R(P_4, P_4) = 5$. -/
theorem edgeRamseyNumber₂_pathGraph_four_four :
    edgeRamseyNumber₂ (pathGraph 4) (pathGraph 4) = 5 := by
  simpa using edgeRamseyNumber₂_pathGraph_self (n := 4) (by decide)

/-- Active `[Nontrivial]` witness for the Gerencsér–Gyárfás path Ramsey theorem: evaluates
$R(P_4, P_4) = 5$ and $R(P_4, P_5) = 6$, and exhibits both a `5`-vertex graph containing $P_4$
with $P_4$-free complement and a `4`-vertex extremal graph avoiding $P_4$ in both the graph and
its complement. -/
theorem exists_nontrivial_pathRamsey_witness :
    Nontrivial (Fin 5) ∧
      edgeRamseyNumber₂ (pathGraph 4) (pathGraph 4) = 5 ∧
      edgeRamseyNumber₂ (pathGraph 4) (pathGraph 5) = 6 ∧
      (∃ G : SimpleGraph (Fin 5), pathGraph 4 ⊑ G ∧ ¬ pathGraph 4 ⊑ Gᶜ) ∧
      (∃ G : SimpleGraph (Fin 3 ⊕ Fin 1), ¬ pathGraph 4 ⊑ G ∧ ¬ pathGraph 4 ⊑ Gᶜ) := by
  refine ⟨inferInstance, edgeRamseyNumber₂_pathGraph_four_four, ?_, ?_, ?_⟩
  · simpa using edgeRamseyNumber₂_pathGraph (m := 4) (n := 5) (by decide) (by decide)
  · refine ⟨⊤, ?_, ?_⟩
    · exact (pathGraph_isContained_iff.mpr (by decide : 4 ≤ 5)).trans
        (Copy.ofLE (pathGraph 5) ⊤ le_top).isContained
    · rw [compl_top]
      rintro ⟨c⟩
      exact c.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1)
  · exact ⟨completeBipartiteGraph (Fin 3) (Fin 1),
      avoid_pathGraph_and_compl (m := 4) (n := 4) (by decide) (by decide)⟩

end BoundaryAndWitnesses

end SimpleGraph
