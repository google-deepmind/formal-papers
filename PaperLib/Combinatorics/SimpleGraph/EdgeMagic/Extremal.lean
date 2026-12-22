module

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat

/-!
# Extremal Bounds, Triangle Forcing, and Kotzig--Rosa Finiteness for Edge-Magic Graphs

Extremal edge-density bounds and structural consequences for super edge-magic and edge-magic
simple graphs, proved under standard Lean axioms:
- the Enomoto--Lladó--Nakamigawa--Ringel (1998) linear edge bound $|E(G)| \le 2|V(G)| - 3$ for
  super edge-magic graphs on $|V(G)| \ge 2$ vertices;
- the triangle-forcing lemma for bijective $[1, |V|]$ vertex labelings whose induced edge sums
  cover $[3, |V| + 2]$, extended-girth characterizations of triangle-freeness, and the sharp
  Ichishima--Muntaner-Batle--Rius-Font (2015) extremal triangle theorem for super edge-magic
  graphs of size $2|V(G)| - 3$ ($|V(G)| \ge 3$) or $2|V(G)| - 4$ ($|V(G)| \ge 4$);
- the Kotzig--Rosa (1970) finiteness theorem showing that every finite simple graph becomes
  edge-magic after adjoining isolated vertices, together with the quantitative bound
  $n \le 2^{|V(G)| + 1} - 3 - |V(G)| - |E(G)|$ whenever $E(G) \neq \emptyset$.

All declarations are formulated universe-polymorphically on canonical Mathlib `SimpleGraph V`
carriers without extra decidability typeclasses on public signatures.

## Main declarations

- **Enomoto--Lladó--Nakamigawa--Ringel edge bound**:
  `SimpleGraph.IsSuperEdgeMagic.ncard_edgeSet_add_three_le`,
  `SimpleGraph.IsSuperEdgeMagic.ncard_edgeSet_le`,
  `SimpleGraph.IsSuperEdgeMagic.ncard_edgeSet_le_of_nonempty`.
- **Triangle-forcing lemma & Ichishima--Muntaner-Batle--Rius-Font theorem**:
  `SimpleGraph.not_cliqueFree_three_of_Icc_subset_inducedEdgeSums`,
  `SimpleGraph.cliqueFree_three_of_four_le_egirth`,
  `SimpleGraph.egirth_eq_three_of_not_cliqueFree_three`,
  `SimpleGraph.IsSuperEdgeMagic.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_three`,
  `SimpleGraph.IsSuperEdgeMagic.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_four`.
- **Kotzig--Rosa finiteness theorem**:
  `SimpleGraph.exists_isEdgeMagic_addIsolated_le_two_pow`,
  `SimpleGraph.exists_isEdgeMagic_addIsolated`.

## References

* Yukio Takahashi, Francesc A. Muntaner-Batle, Rikio Ichishima, *Some results concerning the
  valences of (super) edge-magic graphs*, arXiv:2306.15986 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Enomoto--Lladó--Nakamigawa--Ringel Edge-Count Bound -/

section ELNRBound

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

/-- **Enomoto--Lladó--Nakamigawa--Ringel (1998)** (subtraction-free form): every super edge-magic
graph on `|V| ≥ 2` vertices satisfies `|E(G)| + 3 ≤ 2|V(G)|`. -/
theorem IsSuperEdgeMagic.ncard_edgeSet_add_three_le (hG : G.IsSuperEdgeMagic)
    (hV : 2 ≤ Fintype.card V) : G.edgeSet.ncard + 3 ≤ 2 * Fintype.card V := by
  by_cases hne : G.edgeSet.Nonempty
  · obtain ⟨f, k, hf⟩ := isSuperEdgeMagic_iff.mp hG
    have hle := Set.ncard_le_ncard (G.inducedEdgeSums_subset_Icc hf.bijOn_vertex)
      (Set.finite_Icc _ _)
    rw [hf.ncard_inducedEdgeSums hne, Set.ncard_Icc_nat] at hle; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega

/-- **Enomoto--Lladó--Nakamigawa--Ringel (1998)**: every super edge-magic graph on `|V| ≥ 2`
vertices satisfies `|E(G)| ≤ 2|V(G)| - 3`. -/
theorem IsSuperEdgeMagic.ncard_edgeSet_le (hG : G.IsSuperEdgeMagic)
    (hV : 2 ≤ Fintype.card V) : G.edgeSet.ncard ≤ 2 * Fintype.card V - 3 := by
  have := hG.ncard_edgeSet_add_three_le hV; omega

/-- Every super edge-magic graph with at least one edge satisfies `|E(G)| ≤ 2|V(G)| - 3`. -/
theorem IsSuperEdgeMagic.ncard_edgeSet_le_of_nonempty (hG : G.IsSuperEdgeMagic)
    (hne : G.edgeSet.Nonempty) : G.edgeSet.ncard ≤ 2 * Fintype.card V - 3 := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have : Nontrivial V := ⟨⟨u, v, he.ne⟩⟩; exact hG.ncard_edgeSet_le Fintype.one_lt_card

end ELNRBound

/-! ### 2. Triangle-Forcing Lemma and Ichishima--Muntaner-Batle--Rius-Font Theorem -/

section TriangleForcing

variable {V : Type*} {G : SimpleGraph V}

private lemma not_cliqueFree_three_of_triangle {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : ¬ G.CliqueFree 3 := by
  classical
  refine fun hcf ↦ hcf {u, v, w} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact huv | exact huv.symm
            | exact hvw | exact hvw.symm | exact huw | exact huw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hvw.ne
    · simp [huv.ne, huw.ne]

private lemma adj_of_sum_eq_one_add [Fintype V] {f : V → ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)))
    {m : ℕ} (hm : m = 2 ∨ m = 3) (hsum : m + 1 ∈ G.inducedEdgeSums f)
    {v₁ vₘ : V} (hv₁ : f v₁ = 1) (hvₘ : f vₘ = m) : G.Adj v₁ vₘ := by
  have hinj : Function.Injective f := Set.injOn_univ.mp hf.injOn
  obtain ⟨u, v, huv, heq⟩ := (G.mem_inducedEdgeSums_iff f _).mp hsum
  have hu1 : 1 ≤ f u := (hf.mapsTo (Set.mem_univ u)).1
  have hv1 : 1 ≤ f v := (hf.mapsTo (Set.mem_univ v)).1
  have hne : f u ≠ f v := fun h ↦ huv.ne (hinj h)
  have hcases : (f u = 1 ∧ f v = m) ∨ (f u = m ∧ f v = 1) := by omega
  rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rwa [hinj (hu.trans hv₁.symm), hinj (hv.trans hvₘ.symm)] at huv
  · exact (by rwa [hinj (hu.trans hvₘ.symm), hinj (hv.trans hv₁.symm)] at huv : G.Adj vₘ v₁).symm

/-- **Triangle-forcing lemma**: if `f : V → ℕ` bijects `V` onto `{1, ..., |V|}` on a nonempty
finite vertex type `V` and its induced edge sums cover `{3, ..., |V| + 2}`, then `G` contains a
triangle (`¬ G.CliqueFree 3`). -/
theorem not_cliqueFree_three_of_Icc_subset_inducedEdgeSums [Fintype V] [Nonempty V] {f : V → ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)))
    (hcov : Set.Icc 3 (Fintype.card V + 2) ⊆ G.inducedEdgeSums f) : ¬ G.CliqueFree 3 := by
  have hinj : Function.Injective f := Set.injOn_univ.mp hf.injOn
  have hV1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hhi : Fintype.card V + 2 ≤ 2 * Fintype.card V - 1 :=
    (G.inducedEdgeSums_subset_Icc hf
      (hcov (show Fintype.card V + 2 ∈ _ from ⟨by omega, le_rfl⟩))).2
  have hV : 3 ≤ Fintype.card V := by omega
  obtain ⟨v₁, _, hv₁⟩ := hf.2.2 (show 1 ∈ Set.Icc 1 (Fintype.card V) from ⟨le_rfl, by omega⟩)
  by_contra hcf
  have hstar : ∀ m : ℕ, 2 ≤ m → m ≤ Fintype.card V → ∀ v : V, f v = m → G.Adj v₁ v := fun m ↦ by
    induction m using Nat.strongRecOn with | ind m ih =>
      intro hm2 hmn v hfv
      by_cases hm23 : m = 2 ∨ m = 3
      · exact adj_of_sum_eq_one_add hf hm23 (hcov ⟨by omega, by omega⟩) hv₁ hfv
      · obtain ⟨x, y, hxy, hsum⟩ := (G.mem_inducedEdgeSums_iff f _).mp
          (hcov (show m + 1 ∈ Set.Icc 3 (Fintype.card V + 2) from ⟨by omega, by omega⟩))
        have hx1 : 1 ≤ f x := (hf.mapsTo trivial).1; have hy1 : 1 ≤ f y := (hf.mapsTo trivial).1
        have hne : f x ≠ f y := fun h ↦ hxy.ne (hinj h)
        by_cases hfx1 : f x = 1
        · rwa [hinj (hfx1.trans hv₁.symm), hinj ((by omega : f y = m).trans hfv.symm)] at hxy
        · by_cases hfy1 : f y = 1
          · exact (by rwa [hinj ((by omega : f x = m).trans hfv.symm),
              hinj (hfy1.trans hv₁.symm)] at hxy : G.Adj v v₁).symm
          · exact (not_cliqueFree_three_of_triangle
              (ih (f x) (by omega) (by omega) (by omega) x rfl) hxy
              (ih (f y) (by omega) (by omega) (by omega) y rfl) hcf).elim
  obtain ⟨x, y, hxy, hsum⟩ := (G.mem_inducedEdgeSums_iff f _).mp
    (hcov (show Fintype.card V + 2 ∈ Set.Icc 3 (Fintype.card V + 2) from ⟨by omega, le_rfl⟩))
  obtain ⟨hx1, hx2⟩ := hf.mapsTo (x := x) trivial
  obtain ⟨hy1, hy2⟩ := hf.mapsTo (x := y) trivial
  exact not_cliqueFree_three_of_triangle
    (hstar (f x) (by omega) hx2 x rfl) hxy (hstar (f y) (by omega) hy2 y rfl) hcf

/-- A simple graph of extended girth at least `4` is triangle-free. -/
theorem cliqueFree_three_of_four_le_egirth (hg : 4 ≤ G.egirth) : G.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_uv : G.Adj u v := ht.isClique (by simp) (by simp) huv
  have hadj_vw : G.Adj v w := ht.isClique (by simp) (by simp) hvw
  have hadj_wu : G.Adj w u := ht.isClique (by simp) (by simp) huw.symm
  let c : G.Walk u u := .cons hadj_uv (.cons hadj_vw (.cons hadj_wu .nil))
  have hc : c.IsCycle :=
    ⟨⟨by simp [c, huv, huw, hvw, huv.symm, huw.symm], by simp [c]⟩,
      by simp [c, huv.symm, huw.symm, hvw]⟩
  exact absurd (hg.trans (by simpa [c] using hc.egirth_le_length : G.egirth ≤ 3)) (by decide)

/-- Every simple graph containing a triangle has extended girth `3`. -/
theorem egirth_eq_three_of_not_cliqueFree_three (h : ¬ G.CliqueFree 3) : G.egirth = 3 := by
  refine le_antisymm ?_ three_le_egirth
  by_contra hlt
  have h4 : (4 : ℕ∞) ≤ G.egirth := by
    cases hG : G.egirth with
    | top => exact le_top
    | coe n =>
      rw [hG] at hlt
      exact_mod_cast (by exact_mod_cast lt_of_not_ge hlt : 3 < n)
  exact h (cliqueFree_three_of_four_le_egirth h4)

/-- **Ichishima--Muntaner-Batle--Rius-Font (2015)** (extremal case): every super edge-magic graph
on `|V| ≥ 3` vertices with `|E(G)| = 2|V(G)| - 3` contains a triangle. -/
theorem IsSuperEdgeMagic.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_three [Fintype V]
    (hG : G.IsSuperEdgeMagic) (hV : 3 ≤ Fintype.card V)
    (hE : G.edgeSet.ncard = 2 * Fintype.card V - 3) : ¬ G.CliqueFree 3 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne : G.edgeSet.Nonempty := by rw [← Set.ncard_pos (Set.toFinite _)]; omega
  obtain ⟨f, s, hf, hsums⟩ := (G.isSuperEdgeMagic_iff_exists_consecutive hne).mp hG
  have hsub := G.inducedEdgeSums_subset_Icc hf; rw [hsums] at hsub
  have hs3 : 3 ≤ s := (hsub ⟨le_rfl, by omega⟩).1
  have hs_hi : s + G.edgeSet.ncard - 1 ≤ 2 * Fintype.card V - 1 := (hsub ⟨by omega, le_rfl⟩).2
  refine G.not_cliqueFree_three_of_Icc_subset_inducedEdgeSums hf ?_
  rw [hsums]; rintro x ⟨hx1, hx2⟩; exact ⟨by omega, by omega⟩

/-- **Ichishima--Muntaner-Batle--Rius-Font (2015)** (near-extremal case): every super edge-magic
graph on `|V| ≥ 4` vertices with `|E(G)| = 2|V(G)| - 4` contains a triangle. -/
theorem IsSuperEdgeMagic.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_four [Fintype V]
    (hG : G.IsSuperEdgeMagic) (hV : 4 ≤ Fintype.card V)
    (hE : G.edgeSet.ncard = 2 * Fintype.card V - 4) : ¬ G.CliqueFree 3 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne : G.edgeSet.Nonempty := by rw [← Set.ncard_pos (Set.toFinite _)]; omega
  obtain ⟨F, k, hF⟩ := isSuperEdgeMagic_iff.mp hG
  set s := k - (Fintype.card V + G.edgeSet.ncard)
  have hk := hF.valence_ge_card_add_ncard_add_three hne
  have hsums := hF.inducedEdgeSums_eq_Icc hne
  have hsub := G.inducedEdgeSums_subset_Icc hF.bijOn_vertex; rw [hsums] at hsub
  have hs_lo : 3 ≤ s := (hsub ⟨le_rfl, by omega⟩).1
  have hs_hi : k - (Fintype.card V + 1) ≤ 2 * Fintype.card V - 1 := (hsub ⟨by omega, le_rfl⟩).2
  rcases (by omega : s = 3 ∨ s = 4) with hs3 | hs4
  · refine G.not_cliqueFree_three_of_Icc_subset_inducedEdgeSums hF.bijOn_vertex ?_
    rw [hsums]; rintro x ⟨hx1, hx2⟩; exact ⟨by omega, by omega⟩
  · have hFc := hF.compl hne
    have hkc := hFc.valence_ge_card_add_ncard_add_three hne
    have hle4 := hF.valence_le_four_mul hne
    refine G.not_cliqueFree_three_of_Icc_subset_inducedEdgeSums hFc.bijOn_vertex ?_
    rw [hFc.inducedEdgeSums_eq_Icc hne]; rintro x ⟨hx1, hx2⟩; exact ⟨by omega, by omega⟩

end TriangleForcing

/-! ### 3. Kotzig--Rosa Finiteness Theorem and Quantitative Upper Bound -/

section KotzigRosa

variable {V : Type*} {G : SimpleGraph V}

private lemma ncard_edgeSet_sum_bot (G : SimpleGraph V) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).edgeSet.ncard = G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have : IsEmpty (⊥ : SimpleGraph W).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => exact he⟩
  exact Nat.card_congr (edgeSetSumEquiv.trans (Equiv.sumEmpty _ _))

private lemma two_pow_add_lt_of_ne {p a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    2 ^ a + 2 ^ b < 2 ^ p := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hlt
    have h2 : 2 ^ (b + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hb
    rw [Nat.pow_succ] at h2; omega
  · have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hgt
    have h2 : 2 ^ (a + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) ha
    rw [Nat.pow_succ] at h2; omega

private lemma two_pow_add_eq_iff {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.not_lt_of_ge (Nat.le_add_left (2 ^ d) (2 ^ c))
        (heq ▸ two_pow_add_lt_of_ne (lt_trans hab hlt) hlt (ne_of_lt hab))
    · exact Nat.not_lt_of_ge (Nat.le_add_left (2 ^ b) (2 ^ a))
        (heq.symm ▸ two_pow_add_lt_of_ne (lt_trans hcd hgt) hgt (ne_of_lt hcd))
  subst hbd
  exact ⟨Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ a = 2 ^ c), rfl⟩

private lemma isEdgeMagic_addIsolated_of_inj_raw [Fintype V] {k L : ℕ}
    (raw : V ⊕ G.edgeSet → ℕ) (hmem : ∀ x, raw x ∈ Set.Icc 1 L) (hinj : Function.Injective raw)
    (hsum : ∀ u v (h : G.Adj u v), raw (.inl u) + raw (.inl v) + raw (.inr ⟨s(u, v), h⟩) = k) :
    (G ⊕g (⊥ : SimpleGraph (Fin (L - Fintype.card V - G.edgeSet.ncard)))).IsEdgeMagic := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  let used : Finset ℕ := Finset.univ.image raw
  let unused : Finset ℕ := (Finset.Icc 1 L) \ used
  have hsub : used ⊆ Finset.Icc 1 L := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, -, rfl⟩; exact Finset.mem_Icc.mpr (hmem x)
  have huc : used.card = Fintype.card V + G.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum]
    have hE : Fintype.card G.edgeSet = G.edgeSet.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [hE]
  have hIc : (Finset.Icc 1 L).card = L := by simp
  set n := L - Fintype.card V - G.edgeSet.ncard
  have hun_card : unused.card = n := by
    have hs : unused.card + used.card = (Finset.Icc 1 L).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega
  have htot : Fintype.card (V ⊕ Fin n) + (G ⊕g (⊥ : SimpleGraph (Fin n))).edgeSet.ncard = L := by
    have hs : unused.card + used.card = (Finset.Icc 1 L).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Fintype.card_sum, Fintype.card_fin, ncard_edgeSet_sum_bot]; omega
  let eU : Fin n ≃ unused :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hun_card])).symm
  let eEdge : (G ⊕g (⊥ : SimpleGraph (Fin n))).edgeSet ≃ G.edgeSet :=
    have : IsEmpty (⊥ : SimpleGraph (Fin n)).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => exact he⟩
    edgeSetSumEquiv.trans (Equiv.sumEmpty _ _)
  let F : (V ⊕ Fin n) ⊕ (G ⊕g (⊥ : SimpleGraph (Fin n))).edgeSet → ℕ :=
    Sum.elim (Sum.elim (fun v ↦ raw (.inl v)) (fun i ↦ (eU i).val))
      (fun e ↦ raw (.inr (eEdge e)))
  have hdisj : ∀ (x : V ⊕ G.edgeSet) (i : Fin n), raw x ≠ (eU i).val := fun x i h ↦
    (Finset.mem_sdiff.mp (eU i).property).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
  refine isEdgeMagic_iff.mpr ⟨F, k, isEdgeMagicLabeling_iff.mpr ⟨?_, ?_⟩⟩
  · rw [htot]
    refine ⟨?_, ?_, fun y hy ↦ ?_⟩
    · rintro ((v | i) | e) _
      · exact hmem (.inl v)
      · exact Finset.mem_Icc.mp (Finset.sdiff_subset (eU i).property)
      · exact hmem (.inr (eEdge e))
    · rintro ((v₁ | i₁) | e₁) _ ((v₂ | i₂) | e₂) _ hxy
      · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl_injective (hinj hxy))
      · exact (hdisj (.inl v₁) i₂ hxy).elim
      · exact (Sum.inl_ne_inr (hinj hxy)).elim
      · exact (hdisj (.inl v₂) i₁ hxy.symm).elim
      · exact congrArg (Sum.inl ∘ Sum.inr) (eU.injective (Subtype.ext hxy))
      · exact (hdisj (.inr (eEdge e₂)) i₁ hxy.symm).elim
      · exact (Sum.inr_ne_inl (hinj hxy)).elim
      · exact (hdisj (.inr (eEdge e₁)) i₂ hxy).elim
      · exact congrArg Sum.inr (eEdge.injective (Sum.inr_injective (hinj hxy)))
    · by_cases hyu : y ∈ used
      · rcases Finset.mem_image.mp hyu with ⟨x | e, -, rfl⟩
        · exact ⟨.inl (.inl x), trivial, rfl⟩
        · exact ⟨.inr (eEdge.symm e), trivial, by
            change raw (.inr (eEdge (eEdge.symm e))) = _; rw [eEdge.apply_symm_apply]⟩
      · have hy' : y ∈ unused := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hy, hyu⟩
        exact ⟨.inl (.inr (eU.symm ⟨y, hy'⟩)), trivial, by
          change (eU (eU.symm ⟨y, hy'⟩)).val = y; rw [eU.apply_symm_apply]⟩
  · rintro (u | u) (v | v) huv
    · have heq : eEdge ⟨s(.inl u, .inl v), huv⟩ = ⟨s(u, v), huv⟩ := Subtype.ext rfl
      change raw (.inl u) + raw (.inl v) + raw (.inr (eEdge ⟨s(.inl u, .inl v), huv⟩)) = k
      rw [heq]; exact hsum u v huv
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)

/-- **Kotzig--Rosa (1970)** (quantitative upper bound): every finite simple graph `G` with at
least one edge becomes edge-magic upon adjoining `n ≤ 2 ^ (|V| + 1) - 3 - |V| - |E|` isolated
vertices. -/
theorem exists_isEdgeMagic_addIsolated_le_two_pow [Fintype V] (hne : G.edgeSet.Nonempty) :
    ∃ n ≤ 2 ^ (Fintype.card V + 1) - 3 - Fintype.card V - G.edgeSet.ncard,
      (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic := by
  obtain ⟨e₀, he₀⟩ := hne
  have hV2 : 2 ≤ Fintype.card V := by
    induction e₀ using Sym2.ind with | _ u v =>
      have : Nontrivial V := ⟨⟨u, v, he₀.ne⟩⟩; exact Fintype.one_lt_card
  set p := Fintype.card V
  let eV : V ≃ Fin p := Fintype.equivFin V
  let k : ℕ := 2 ^ (p + 1)
  let L : ℕ := 2 ^ (p + 1) - 3
  have hpow2 : 4 ≤ 2 ^ p :=
    (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by omega) hV2
  have hk_eq : k = 2 * 2 ^ p := by change 2 ^ (p + 1) = _; rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : ∀ {a b : V}, G.Adj a b → 2 ^ (eV a).val + 2 ^ (eV b).val < 2 ^ p := fun h ↦
    two_pow_add_lt_of_ne (eV _).isLt (eV _).isLt (fun he ↦ h.ne (eV.injective (Fin.ext he)))
  let raw : V ⊕ G.edgeSet → ℕ := Sum.elim (fun v ↦ 2 ^ (eV v).val)
    (fun e ↦ k - Sym2.lift ⟨fun u v ↦ 2 ^ (eV u).val + 2 ^ (eV v).val,
      fun _ _ ↦ Nat.add_comm _ _⟩ e.val)
  refine ⟨L - p - G.edgeSet.ncard, le_rfl,
    isEdgeMagic_addIsolated_of_inj_raw (k := k) (L := L) raw ?_ ?_ fun u v huv ↦ ?_⟩
  · rintro (v | ⟨e, he⟩)
    · have : 2 ^ (eV v).val < 2 ^ p := Nat.pow_lt_pow_right (by omega) (eV v).isLt
      exact ⟨Nat.one_le_pow _ _ (by omega), by change 2 ^ (eV v).val ≤ L; omega⟩
    · induction e using Sym2.ind with | _ u v =>
        have := hlt (a := u) (b := v) he
        have : 1 ≤ 2 ^ (eV u).val := Nat.one_le_pow _ _ (by omega)
        have : 1 ≤ 2 ^ (eV v).val := Nat.one_le_pow _ _ (by omega)
        have h3 : 3 ≤ 2 ^ (eV u).val + 2 ^ (eV v).val := by
          have hne_uv : (eV u).val ≠ (eV v).val := fun h ↦ he.ne (eV.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hne_uv with hlt' | hgt'
          · have : 2 ^ 1 ≤ 2 ^ (eV v).val := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · have : 2 ^ 1 ≤ 2 ^ (eV u).val := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        change k - (2 ^ (eV u).val + 2 ^ (eV v).val) ∈ Set.Icc 1 L
        exact ⟨by omega, by omega⟩
  · rintro (u | ⟨e₁, he₁⟩) (v | ⟨e₂, he₂⟩) hxy
    · exact congrArg Sum.inl (eV.injective (Fin.ext
        (Nat.pow_right_injective (by omega : 2 ≤ 2) hxy)))
    · induction e₂ using Sym2.ind with | _ a b =>
        change 2 ^ (eV u).val = k - (2 ^ (eV a).val + 2 ^ (eV b).val) at hxy
        have : 2 ^ (eV u).val < 2 ^ p := Nat.pow_lt_pow_right (by omega) (eV u).isLt
        have := hlt (a := a) (b := b) he₂; omega
    · induction e₁ using Sym2.ind with | _ a b =>
        change k - (2 ^ (eV a).val + 2 ^ (eV b).val) = 2 ^ (eV v).val at hxy
        have : 2 ^ (eV v).val < 2 ^ p := Nat.pow_lt_pow_right (by omega) (eV v).isLt
        have := hlt (a := a) (b := b) he₁; omega
    · induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
        change k - (2 ^ (eV a).val + 2 ^ (eV b).val) =
          k - (2 ^ (eV c).val + 2 ^ (eV d).val) at hxy
        have hab : (eV a).val ≠ (eV b).val := fun h ↦ he₁.ne (eV.injective (Fin.ext h))
        have hcd : (eV c).val ≠ (eV d).val := fun h ↦ he₂.ne (eV.injective (Fin.ext h))
        have := hlt (a := a) (b := b) he₁; have := hlt (a := c) (b := d) he₂
        have hseq : 2 ^ (eV a).val + 2 ^ (eV b).val = 2 ^ (eV c).val + 2 ^ (eV d).val := by omega
        apply congrArg Sum.inr; apply Subtype.ext; change s(a, b) = s(c, d)
        rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
        · obtain ⟨ha, hb⟩ := two_pow_add_eq_iff h1 h2 hseq
          rw [eV.injective (Fin.ext ha), eV.injective (Fin.ext hb)]
        · obtain ⟨ha, hb⟩ := two_pow_add_eq_iff h1 h2 (by omega)
          rw [eV.injective (Fin.ext ha), eV.injective (Fin.ext hb), Sym2.eq_swap]
        · obtain ⟨ha, hb⟩ := two_pow_add_eq_iff h1 h2 (by omega)
          rw [eV.injective (Fin.ext ha), eV.injective (Fin.ext hb), Sym2.eq_swap]
        · obtain ⟨ha, hb⟩ := two_pow_add_eq_iff h1 h2 (by omega)
          rw [eV.injective (Fin.ext ha), eV.injective (Fin.ext hb)]
  · have := hlt huv
    change 2 ^ (eV u).val + 2 ^ (eV v).val + (k - (2 ^ (eV u).val + 2 ^ (eV v).val)) = k; omega

/-- **Kotzig--Rosa (1970)**: every finite simple graph becomes edge-magic after adjoining
sufficiently many isolated vertices. -/
theorem exists_isEdgeMagic_addIsolated (G : SimpleGraph V) [Fintype V] :
    ∃ n : ℕ, (G ⊕g (⊥ : SimpleGraph (Fin n))).IsEdgeMagic := by
  by_cases hne : G.edgeSet.Nonempty
  · obtain ⟨n, -, hn⟩ := G.exists_isEdgeMagic_addIsolated_le_two_pow hne
    exact ⟨n, hn⟩
  · let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let raw : V ⊕ G.edgeSet → ℕ :=
      Sum.elim (fun v ↦ (eV v).val + 1) (fun e ↦ (hne ⟨e.val, e.property⟩).elim)
    refine ⟨_, isEdgeMagic_addIsolated_of_inj_raw (k := 0) (L := Fintype.card V) raw ?_ ?_
      fun u v huv ↦ (hne ⟨s(u, v), huv⟩).elim⟩
    · rintro (v | e)
      · have := (eV v).isLt; dsimp [raw]; exact ⟨by omega, by omega⟩
      · exact (hne ⟨e.val, e.property⟩).elim
    · rintro (u | e₁) (v | e₂) hxy
      · exact congrArg Sum.inl (eV.injective (Fin.ext (by dsimp [raw] at hxy; omega)))
      · exact (hne ⟨e₂.val, e₂.property⟩).elim
      · exact (hne ⟨e₁.val, e₁.property⟩).elim
      · exact (hne ⟨e₁.val, e₁.property⟩).elim

end KotzigRosa

end SimpleGraph
