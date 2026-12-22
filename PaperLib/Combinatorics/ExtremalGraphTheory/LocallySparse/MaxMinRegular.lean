module

public import PaperLib.Combinatorics.ExtremalGraphTheory.AlmostRegular
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

/-!
# Ratio-Bounded Almost-Regular Subgraphs

This module develops ratio-bounded almost-regularity (`SimpleGraph.IsMaxMinRegular`, requiring
`(G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)`) on finite simple graphs, the Hunter–Milojević–
Sudakov–Tomon almost-regularization lemma extracting an induced subgraph of bounded
maximum-to-minimum degree ratio retaining a quarter of the superlinear edge density, and concrete
positive (`K₃`) and negative (`K_{1, 3}`) witnesses.

## Main declarations

* `SimpleGraph.IsMaxMinRegular`, `SimpleGraph.isMaxMinRegular_def`,
  `SimpleGraph.isMaxMinRegular_iff`, `SimpleGraph.IsMaxMinRegular.maxDegree_le`,
  `SimpleGraph.IsMaxMinRegular.mono`, `SimpleGraph.Iso.isMaxMinRegular_iff`,
  `SimpleGraph.isMaxMinRegular_bot`, `SimpleGraph.IsRegularOfDegree.isMaxMinRegular`,
  `SimpleGraph.IsAlmostRegular.isMaxMinRegular`, `SimpleGraph.IsMaxMinRegular.one_le_of_edge_pos`,
  `SimpleGraph.IsMaxMinRegular.degree_le_mul_averageDegree`,
  `SimpleGraph.IsMaxMinRegular.div_le_degree`.
* `SimpleGraph.exists_nonempty_isMaxMinRegular_induce_of_edge_ge`,
  `SimpleGraph.exists_isMaxMinRegular_induce_of_edge_ge`.
* `SimpleGraph.isMaxMinRegular_completeGraph_fin_three`,
  `SimpleGraph.not_isMaxMinRegular_completeBipartiteGraph_fin_one_three`.

## References

* Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, *Induced even cycles in locally
  sparse graphs*, arXiv:2411.12659 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Ratio-Bounded Almost-Regular Graphs -/

section MaxMinRegular

variable {V W : Type*}

/-- A finite simple graph `G` is `K`-almost-regular in maximum-to-minimum degree ratio if
`(G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)`. -/
def IsMaxMinRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) : Prop :=
  (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)

/-- Definitional expansion of `SimpleGraph.IsMaxMinRegular`. -/
theorem isMaxMinRegular_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) :
    G.IsMaxMinRegular K = ((G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)) := by
  rfl

/-- Characterization of `SimpleGraph.IsMaxMinRegular` via `maxDegree` and `minDegree`. -/
@[simp, grind =]
theorem isMaxMinRegular_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) :
    G.IsMaxMinRegular K ↔ (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) := by
  rfl

/-- Projection of `(G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)` from `G.IsMaxMinRegular K`. -/
theorem IsMaxMinRegular.maxDegree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : ℝ} (h : G.IsMaxMinRegular K) : (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) := by
  exact h

/-- `SimpleGraph.IsMaxMinRegular` is monotone in the ratio parameter `K`. -/
theorem IsMaxMinRegular.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {K₁ K₂ : ℝ}
    (hK : K₁ ≤ K₂) (h : G.IsMaxMinRegular K₁) : G.IsMaxMinRegular K₂ :=
  h.maxDegree_le.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

/-- Graph isomorphisms preserve `SimpleGraph.IsMaxMinRegular`. -/
theorem Iso.isMaxMinRegular_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') {K : ℝ} :
    G.IsMaxMinRegular K ↔ G'.IsMaxMinRegular K := by
  simp only [SimpleGraph.isMaxMinRegular_iff, e.maxDegree_eq, e.minDegree_eq]

/-- The edgeless finite simple graph `⊥` is `K`-almost-regular for every `K : ℝ`. -/
theorem isMaxMinRegular_bot [Fintype V] (K : ℝ) : (⊥ : SimpleGraph V).IsMaxMinRegular K := by
  simp

/-- Every `d`-regular finite simple graph is `K`-almost-regular whenever `1 ≤ K`. -/
theorem IsRegularOfDegree.isMaxMinRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : ℝ} {d : ℕ} (hK : 1 ≤ K) (h : G.IsRegularOfDegree d) : G.IsMaxMinRegular K := by
  cases isEmpty_or_nonempty V
  · simp
  · rw [isMaxMinRegular_iff, h.maxDegree_eq, h.minDegree_eq]
    simpa using mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg d)

/-- Every `(K, d)`-almost-regular finite simple graph (`SimpleGraph.IsAlmostRegular`) is
`(K : ℝ)`-almost-regular in maximum-to-minimum degree ratio. -/
theorem IsAlmostRegular.isMaxMinRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K d : ℕ} (h : G.IsAlmostRegular K d) : G.IsMaxMinRegular (K : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · rw [isMaxMinRegular_iff]
    have hmin : d ≤ G.minDegree := G.le_minDegree_of_forall_le_degree d h.le_degree
    have hmax : G.maxDegree ≤ K * d := G.maxDegree_le_of_forall_degree_le (K * d) h.degree_le
    exact_mod_cast hmax.trans (Nat.mul_le_mul_left K hmin)

/-- If `G` is `K`-almost-regular and has at least one edge, then `1 ≤ K`. -/
theorem IsMaxMinRegular.one_le_of_edge_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : ℝ} (h : G.IsMaxMinRegular K) (he : 0 < #G.edgeFinset) : 1 ≤ K := by
  have hne_bot : G ≠ ⊥ := by rintro rfl; simp at he
  have hmax_pos : 0 < G.maxDegree :=
    Nat.pos_of_ne_zero (mt G.maxDegree_eq_zero_iff.mp hne_bot)
  have hmax_posR : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hmax_pos
  have hKmin_pos : (0 : ℝ) < K * (G.minDegree : ℝ) := hmax_posR.trans_le h.maxDegree_le
  have hmin_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    rcases Nat.eq_zero_or_pos G.minDegree with h0 | hpos
    · exfalso; simp [h0] at hKmin_pos
    · exact Nat.cast_pos.mpr hpos
  have h1 : 1 * (G.minDegree : ℝ) ≤ K * (G.minDegree : ℝ) := by
    rw [one_mul]
    exact (Nat.cast_le.mpr G.minDegree_le_maxDegree).trans h.maxDegree_le
  exact le_of_mul_le_mul_right h1 hmin_pos

private lemma minDegree_le_averageDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.minDegree : ℝ) ≤ G.averageDegree := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (G.minDegree : ℝ) * (Fintype.card V : ℝ) ≤
      G.averageDegree * (Fintype.card V : ℝ) := by
    rw [G.averageDegree_mul_card_eq_sum_degrees]
    calc (G.minDegree : ℝ) * (Fintype.card V : ℝ)
        = ∑ _v : V, (G.minDegree : ℝ) := by simp [mul_comm]
      _ ≤ ∑ v : V, (G.degree v : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree v)
  exact le_of_mul_le_mul_right hsum hn

private lemma averageDegree_le_maxDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.averageDegree ≤ (G.maxDegree : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : G.averageDegree * (Fintype.card V : ℝ) ≤
      (G.maxDegree : ℝ) * (Fintype.card V : ℝ) := by
    rw [G.averageDegree_mul_card_eq_sum_degrees]
    calc ∑ v : V, (G.degree v : ℝ)
        ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)
      _ = (G.maxDegree : ℝ) * (Fintype.card V : ℝ) := by simp [mul_comm]
  exact le_of_mul_le_mul_right hsum hn

/-- On a nonempty finite graph `G` satisfying `G.IsMaxMinRegular K`, every vertex degree is
bounded above by `K * G.averageDegree`. -/
theorem IsMaxMinRegular.degree_le_mul_averageDegree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K : ℝ} (h : G.IsMaxMinRegular K) (v : V) :
    (G.degree v : ℝ) ≤ K * G.averageDegree := by
  rcases le_or_gt 0 K with hK | hK
  · calc (G.degree v : ℝ)
        ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree v)
      _ ≤ K * (G.minDegree : ℝ) := h.maxDegree_le
      _ ≤ K * G.averageDegree := mul_le_mul_of_nonneg_left (minDegree_le_averageDegree G) hK
  · have hmax_nonpos : (G.maxDegree : ℝ) ≤ 0 :=
      h.maxDegree_le.trans (mul_nonpos_of_nonpos_of_nonneg hK.le (Nat.cast_nonneg _))
    have hmax0 : G.maxDegree = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hmax_nonpos)
    have hdeg0 : ∀ w : V, G.degree w = 0 := fun w ↦
      Nat.eq_zero_of_le_zero (hmax0 ▸ G.degree_le_maxDegree w)
    have havg0 : G.averageDegree = 0 := by rw [G.averageDegree_eq_sum_degrees_div]; simp [hdeg0]
    simp [hdeg0 v, havg0]

/-- On a nonempty finite graph `G` satisfying `G.IsMaxMinRegular K` with `0 < K`, every vertex
degree is bounded below by `G.averageDegree / K`. -/
theorem IsMaxMinRegular.div_le_degree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K : ℝ} (h : G.IsMaxMinRegular K) (hK : 0 < K) (v : V) :
    G.averageDegree / K ≤ (G.degree v : ℝ) := by
  rw [div_le_iff₀ hK]
  calc G.averageDegree
      ≤ (G.maxDegree : ℝ) := averageDegree_le_maxDegree G
    _ ≤ K * (G.minDegree : ℝ) := h.maxDegree_le
    _ ≤ K * (G.degree v : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.minDegree_le_degree v)) hK.le
    _ = (G.degree v : ℝ) * K := mul_comm _ _

end MaxMinRegular

/-! ### 2. Hunter–Milojević–Sudakov–Tomon Almost-Regularization Lemma -/

section AlmostRegularInduce

variable {V : Type*}

private lemma mem_image_sym2_induce_iff [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    s(u, v) ∈ (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) ↔
      G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hadj, heq⟩
    change s(a, b) = s(u, v) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, ha, hb⟩
    · exact ⟨hadj.symm, hb, ha⟩
  · rintro ⟨hadj, hu, hv⟩
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩

private lemma card_edgeFinset_induce_union_disjoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V} (hdisj : Disjoint B S) :
    #(G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset =
      #(G.induce (B : Set V)).edgeFinset +
      #(G.induce (S : Set V)).edgeFinset +
      #((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) := by
  let imgU := (G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgB := (G.induce (B : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgS := (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgC := ((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2)
  have hcU : #imgU = #(G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcB : #imgB = #(G.induce (B : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcS : #imgS = #(G.induce (S : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcC : #imgC = #((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) := by
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1.1 (h1 ▸ hp₂.1.2))
  have hd_BS : Disjoint imgB imgS := Finset.disjoint_left.mpr fun e heB heS ↦ by
    rcases e with ⟨u, v⟩; rw [mem_image_sym2_induce_iff] at heB heS
    exact Finset.disjoint_left.mp hdisj heB.2.1 heS.2.1
  have hd_BC : Disjoint imgB imgC := Finset.disjoint_left.mpr fun e heB heC ↦ by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp heC
    rw [mem_image_sym2_induce_iff] at heB
    exact Finset.disjoint_left.mp hdisj heB.2.2 (mem_product.mp (mem_filter.mp huv).1).2
  have hd_SC : Disjoint imgS imgC := Finset.disjoint_left.mpr fun e heS heC ↦ by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp heC
    rw [mem_image_sym2_induce_iff] at heS
    exact Finset.disjoint_left.mp hdisj (mem_product.mp (mem_filter.mp huv).1).1 heS.2.1
  have hunion : imgU = imgB ∪ imgS ∪ imgC := by
    ext e; rcases e with ⟨u, v⟩
    dsimp only [imgU, imgB, imgS, imgC]
    rw [mem_union, mem_union, mem_image_sym2_induce_iff, mem_image_sym2_induce_iff,
      mem_image_sym2_induce_iff]
    simp only [mem_union, mem_image, mem_filter, mem_product]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      rcases hu with huB | huS <;> rcases hv with hvB | hvS
      · exact Or.inl (Or.inl ⟨hadj, huB, hvB⟩)
      · exact Or.inr ⟨(u, v), ⟨⟨huB, hvS⟩, hadj⟩, rfl⟩
      · exact Or.inr ⟨(v, u), ⟨⟨hvB, huS⟩, hadj.symm⟩, Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨hadj, huS, hvS⟩)
    · rintro ((⟨hadj, hu, hv⟩ | ⟨hadj, hu, hv⟩) | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hadj⟩, heq⟩)
      · exact ⟨hadj, Or.inl hu, Or.inl hv⟩
      · exact ⟨hadj, Or.inr hu, Or.inr hv⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl ha, Or.inr hb⟩
        · exact ⟨hadj.symm, Or.inr hb, Or.inl ha⟩
  rw [← hcU, ← hcB, ← hcS, ← hcC, hunion,
    card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_BC, hd_SC⟩),
    card_union_of_disjoint hd_BS]

private lemma degree_induce_le_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v ≤ G.degree v.val := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val
    (fun w hw ↦ by simpa [mem_neighborFinset] using hw)
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma card_edgeFinset_induce_erase_add_degree [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    #(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = #(G.induce (S : Set V)).edgeFinset := by
  let e : (G.induce ((S.erase x : Finset V) : Set V)) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦
        ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1' : #(G.induce ((S.erase x : Finset V) : Set V)).edgeFinset =
      #((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset := by
    rw [e.card_edgeFinset_eq,
      ← card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩]
    exact congrArg Finset.card (by ext a; simp only [mem_edgeFinset]; rfl)
  rw [h1', card_edgeFinset_deleteIncidenceSet]
  refine Nat.sub_add_cancel ?_
  rw [← card_incidenceFinset_eq_degree]
  exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)

private lemma exists_subset_induce_degree_ge_real
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) {d : ℝ}
    (h : d * (#T : ℝ) < (#(G.induce (T : Set V)).edgeFinset : ℝ)) :
    ∃ S ⊆ T, S.Nonempty ∧
      (∀ v : S, d ≤ ((G.induce (S : Set V)).degree v : ℝ)) ∧
      (#(G.induce (T : Set V)).edgeFinset : ℝ) - ((#T - #S : ℕ) : ℝ) * d ≤
        (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
  classical
  induction hn : #T using Nat.strongRecOn generalizing T with
  | ind m ih =>
    by_cases hT : T.Nonempty
    · by_cases hall : ∀ v : T, d ≤ ((G.induce (T : Set V)).degree v : ℝ)
      · exact ⟨T, Subset.rfl, hT, hall, by simp [← hn]⟩
      · push Not at hall
        obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
        let T' : Finset V := T.erase v
        have hpos : 1 ≤ #T := card_pos.mpr hT
        have hcard : #T' = #T - 1 := card_erase_of_mem hv
        have hcardR : (#T' : ℝ) = (#T : ℝ) - 1 := by
          rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
        have hsplit : (#(G.induce (T' : Set V)).edgeFinset : ℝ) +
            ((G.induce (T : Set V)).degree ⟨v, hv⟩ : ℝ) =
            (#(G.induce (T : Set V)).edgeFinset : ℝ) := by
          exact_mod_cast card_edgeFinset_induce_erase_add_degree G T hv
        have hstrict : d * (#T' : ℝ) < (#(G.induce (T' : Set V)).edgeFinset : ℝ) := by
          rw [hcardR]; linarith
        obtain ⟨S, hST', hSne, hSdeg, hSedge⟩ := ih (#T') (by omega) T' hstrict rfl
        have hScard : #S ≤ #T' := card_le_card hST'
        have hsub : #T - #S = (#T' - #S) + 1 := by omega
        have hsubR : ((#T - #S : ℕ) : ℝ) = ((#T' - #S : ℕ) : ℝ) + 1 := by
          rw [hsub]; push_cast; rfl
        refine ⟨S, hST'.trans (erase_subset v T), hSne, hSdeg, ?_⟩
        rw [← hn, hsubR]
        linarith
    · rw [not_nonempty_iff_eq_empty] at hT
      subst hT
      have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
        ext e; rcases e with ⟨⟨_, ha⟩, _⟩; simp at ha
      simp [hempty] at h

private lemma exists_subset_powersetCard_crossing_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V}
    (hBpos : 1 ≤ #B) (hBS : #B ≤ #S) :
    ∃ T' ∈ S.powersetCard (#B),
      #B * #((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) ≤
        #S * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) := by
  classical
  let P := S.powersetCard (#B)
  let E := (B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2
  have hPpos : 0 < #P := by rw [card_powersetCard]; exact Nat.choose_pos hBS
  have hsum : ∑ T' ∈ P, #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) =
      #E * (#S - 1).choose (#B - 1) := by
    have hstep : ∀ T' ∈ P, #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) =
        ∑ p ∈ E, if p.2 ∈ T' then 1 else 0 := fun T' hT' ↦ by
      have hT'S : T' ⊆ S := (mem_powersetCard.mp hT').1
      rw [← card_filter]; congr 1; ext ⟨u, w⟩; simp only [E, mem_filter, mem_product]
      exact ⟨fun ⟨⟨hu, hw⟩, hadj⟩ ↦ ⟨⟨⟨hu, hT'S hw⟩, hadj⟩, hw⟩,
        fun ⟨⟨⟨hu, _⟩, hadj⟩, hw⟩ ↦ ⟨⟨hu, hw⟩, hadj⟩⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hcnt : ∀ p ∈ E, (∑ T' ∈ P, if p.2 ∈ T' then 1 else 0) =
        (#S - 1).choose (#B - 1) := fun p hp ↦ by
      have hpS : p.2 ∈ S := (mem_product.mp (mem_filter.mp hp).1).2
      rw [← card_filter]
      have hbij : #(P.filter fun T' ↦ p.2 ∈ T') =
          #((S.erase p.2).powersetCard (#B - 1)) :=
        card_bij (fun T' _ ↦ T'.erase p.2)
          (fun T' hT' ↦ by
            rw [mem_filter, mem_powersetCard] at hT'
            exact mem_powersetCard.mpr ⟨erase_subset_erase p.2 hT'.1.1,
              by rw [card_erase_of_mem hT'.2, hT'.1.2]⟩)
          (fun T₁ hT₁ T₂ hT₂ heq ↦ by
            rw [mem_filter] at hT₁ hT₂; rw [← insert_erase hT₁.2, ← insert_erase hT₂.2, heq])
          (fun U hU ↦ by
            rw [mem_powersetCard] at hU
            have hpU : p.2 ∉ U := fun h ↦ (mem_erase.mp (hU.1 h)).1 rfl
            refine ⟨insert p.2 U, mem_filter.mpr ⟨mem_powersetCard.mpr
              ⟨insert_subset hpS (hU.1.trans (erase_subset _ _)),
                by rw [card_insert_of_notMem hpU, hU.2, Nat.sub_add_cancel hBpos]⟩,
              mem_insert_self _ _⟩, erase_insert hpU⟩)
      rw [hbij, card_powersetCard, card_erase_of_mem hpS]
    rw [Finset.sum_congr rfl hcnt, sum_const, smul_eq_mul]
  obtain ⟨T', hT'P, hT'max⟩ :=
    exists_max_image P (fun T' ↦ #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) (card_pos.mp hPpos)
  have havg : #E * (#S - 1).choose (#B - 1) ≤
      #P * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) := by
    rw [← hsum]
    calc ∑ U ∈ P, #((B ×ˢ U).filter fun p ↦ G.Adj p.1 p.2)
        ≤ ∑ _U ∈ P, #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) :=
          Finset.sum_le_sum fun U hU ↦ hT'max U hU
      _ = #P * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2) := by simp
  have hbinom : #S * (#S - 1).choose (#B - 1) = (#S).choose (#B) * #B := by
    have h := Nat.add_one_mul_choose_eq (#S - 1) (#B - 1)
    rwa [Nat.sub_add_cancel (hBpos.trans hBS), Nat.sub_add_cancel hBpos] at h
  have hmul : (#S).choose (#B) * (#B * #E) ≤
      (#S).choose (#B) * (#S * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) := by
    calc (#S).choose (#B) * (#B * #E)
        = #E * ((#S).choose (#B) * #B) := by ring
      _ = #S * (#E * (#S - 1).choose (#B - 1)) := by rw [← hbinom]; ring
      _ ≤ #S * (#P * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) :=
          Nat.mul_le_mul_left (#S) havg
      _ = (#S).choose (#B) * (#S * #((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2)) := by
          rw [card_powersetCard]; ring
  exact ⟨T', hT'P, Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hBS)⟩

private lemma hmst_case_peel [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (he_pos : 0 < #G.edgeFinset)
    (he : C * (Fintype.card V : ℝ) ^ (1 + α) ≤ (#G.edgeFinset : ℝ))
    {Small : Finset V}
    (hSmall_deg : ∀ v ∈ Small,
      (G.degree v : ℝ) ≤
        (2 : ℝ) ^ (3 / α + 4) * ((#G.edgeFinset : ℝ) / (4 * (Fintype.card V : ℝ))))
    (he_Small : (#G.edgeFinset : ℝ) / 2 ≤ (#(G.induce (Small : Set V)).edgeFinset : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧
      (G.induce (S : Set V)).IsMaxMinRegular ((2 : ℝ) ^ (3 / α + 4)) ∧
      (C / 4) * (#S : ℝ) ^ (1 + α) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
  classical
  let n : ℕ := Fintype.card V
  let e : ℕ := #G.edgeFinset
  let K : ℝ := (2 : ℝ) ^ (3 / α + 4)
  let d_low : ℝ := (e : ℝ) / (4 * (n : ℝ))
  have he_posR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · exfalso
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      simp [edgeFinset] at he_pos
    · exact Nat.cast_pos.mpr hn_pos
  have hd_low_pos : 0 < d_low := by positivity
  have hK_pos : 0 < K := by positivity
  have hSmall_le_n : (#Small : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (card_le_univ Small)
  have hpeel_cond : d_low * (#Small : ℝ) < (#(G.induce (Small : Set V)).edgeFinset : ℝ) := by
    have h1 : d_low * (#Small : ℝ) ≤ (e : ℝ) / 4 := by
      calc d_low * (#Small : ℝ)
          ≤ d_low * (n : ℝ) := mul_le_mul_of_nonneg_left hSmall_le_n hd_low_pos.le
        _ = (e : ℝ) / 4 := by dsimp only [d_low]; field_simp [hn_pos.ne']
    linarith
  obtain ⟨S, hS_sub, hSne, hS_min, hS_edges⟩ :=
    exists_subset_induce_degree_ge_real G Small hpeel_cond
  have _ : Nonempty S := hSne.to_subtype
  have hmin_ge : d_low ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
    obtain ⟨vmin, hvmin⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
    rw [hvmin]; exact hS_min vmin
  have hmax_le : ((G.induce (S : Set V)).maxDegree : ℝ) ≤ K * d_low := by
    obtain ⟨vmax, hvmax⟩ := (G.induce (S : Set V)).exists_maximal_degree_vertex
    rw [hvmax]
    calc ((G.induce (S : Set V)).degree vmax : ℝ)
        ≤ (G.degree vmax.val : ℝ) := Nat.cast_le.mpr (degree_induce_le_degree G S vmax)
      _ ≤ K * d_low := hSmall_deg vmax.val (hS_sub vmax.property)
  have hreg : (G.induce (S : Set V)).IsMaxMinRegular K :=
    isMaxMinRegular_iff _ _ |>.mpr (hmax_le.trans (mul_le_mul_of_nonneg_left hmin_ge hK_pos.le))
  have hdel_le : ((#Small - #S : ℕ) : ℝ) * d_low ≤ (e : ℝ) / 4 := by
    have hsub_n : ((#Small - #S : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans (card_le_univ Small))
    calc ((#Small - #S : ℕ) : ℝ) * d_low
        ≤ (n : ℝ) * d_low := mul_le_mul_of_nonneg_right hsub_n hd_low_pos.le
      _ = (e : ℝ) / 4 := by dsimp only [d_low]; field_simp [hn_pos.ne']
  have heS_ge_quarter : (e : ℝ) / 4 ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := by linarith
  have hS_le_n_pow : (#S : ℝ) ^ (1 + α) ≤ (n : ℝ) ^ (1 + α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ S)) (by positivity)
  have hedge_bound : (C / 4) * (#S : ℝ) ^ (1 + α) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) :=
    calc (C / 4) * (#S : ℝ) ^ (1 + α)
        ≤ (C / 4) * (n : ℝ) ^ (1 + α) := mul_le_mul_of_nonneg_left hS_le_n_pow (by positivity)
      _ = (C * (n : ℝ) ^ (1 + α)) / 4 := by ring
      _ ≤ (e : ℝ) / 4 := by linarith
      _ ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := heS_ge_quarter
  exact ⟨S, hSne, hreg, hedge_bound⟩

private lemma hmst_exists_subsample_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (he : C * (Fintype.card V : ℝ) ^ (1 + α) ≤ (#G.edgeFinset : ℝ))
    {B Small : Finset V} (hdisj : Disjoint B Small) (hunion : B ∪ Small = Finset.univ)
    (h2B_lt_div : 2 * (#B : ℝ) < (Fintype.card V : ℝ) / (2 : ℝ) ^ (3 / α))
    (hB_lt_Small : #B < #Small)
    (hcase : (#(G.induce (Small : Set V)).edgeFinset : ℝ) < (#G.edgeFinset : ℝ) / 2) :
    ∃ U : Finset V, U.Nonempty ∧ #U < Fintype.card V ∧
      C * (#U : ℝ) ^ (1 + α) ≤ (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
  let n : ℕ := Fintype.card V
  let e : ℕ := #G.edgeFinset
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (3 / α) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / α) := by positivity
  have h2B_lt_n : 2 * (#B : ℝ) < (n : ℝ) := h2B_lt_div.trans (div_lt_self hn_pos h2pow_gt1)
  let eUniv : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have he_split : e = #(G.induce (B : Set V)).edgeFinset +
      #(G.induce (Small : Set V)).edgeFinset +
      #((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) := by
    have h := card_edgeFinset_induce_union_disjoint G hdisj
    rwa [hunion, eUniv.card_edgeFinset_eq] at h
  have he_splitR : (e : ℝ) = (#(G.induce (B : Set V)).edgeFinset : ℝ) +
      (#(G.induce (Small : Set V)).edgeFinset : ℝ) +
      (#((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by
    exact_mod_cast he_split
  have hB_cross_gt : (e : ℝ) / 2 < (#(G.induce (B : Set V)).edgeFinset : ℝ) +
      (#((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by linarith
  have hBpos : 1 ≤ #B := by
    by_contra hB0
    have hBeq : B = ∅ := card_eq_zero.mp (by omega)
    subst hBeq
    have heB0 : #(G.induce ((∅ : Finset V) : Set V)).edgeFinset = 0 := by
      rw [card_eq_zero]; ext a; rcases a with ⟨⟨_, ha⟩, _⟩; simp at ha
    simp [heB0] at hB_cross_gt
    linarith
  obtain ⟨S', hS'P, hS'avg⟩ :=
    exists_subset_powersetCard_crossing_ge G hBpos hB_lt_Small.le
  obtain ⟨hS'_sub, hS'_card⟩ := mem_powersetCard.mp hS'P
  let U : Finset V := B ∪ S'
  have hdisj_BS' : Disjoint B S' := hdisj.mono_right hS'_sub
  have hU_card : #U = 2 * #B := by
    rw [card_union_of_disjoint hdisj_BS', hS'_card, two_mul]
  have hU_cardR : (#U : ℝ) = 2 * (#B : ℝ) := by exact_mod_cast hU_card
  have hU_pos_nat : 0 < #U := by omega
  have hUne : U.Nonempty := card_pos.mp hU_pos_nat
  have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU_pos_nat
  have hU_lt_n : #U < n := by exact_mod_cast (hU_cardR ▸ h2B_lt_n)
  have hSmall_le_n : (#Small : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (card_le_univ Small)
  have hB_le_n : (#B : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (card_le_univ B)
  have hcross_avgR : ((#B : ℝ) / (n : ℝ)) *
      (#((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ) ≤
      (#((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    calc (#B : ℝ) * (#((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ)
        ≤ (#Small : ℝ) * (#((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by
          exact_mod_cast hS'avg
      _ ≤ (n : ℝ) * (#((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : ℝ) :=
          mul_le_mul_of_nonneg_right hSmall_le_n (Nat.cast_nonneg _)
      _ = (#((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : ℝ) * (n : ℝ) := mul_comm _ _
  have heB_scale : ((#B : ℝ) / (n : ℝ)) * (#(G.induce (B : Set V)).edgeFinset : ℝ) ≤
      (#(G.induce (B : Set V)).edgeFinset : ℝ) := by
    have hratio_le1 : (#B : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hB_le_n
    simpa using mul_le_mul_of_nonneg_right hratio_le1 (Nat.cast_nonneg _)
  have heU_ge_sum : (#(G.induce (B : Set V)).edgeFinset : ℝ) +
      (#((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : ℝ) ≤
      (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
    have hsplitU := card_edgeFinset_induce_union_disjoint G hdisj_BS'
    have hle_nat : #(G.induce (B : Set V)).edgeFinset +
        #((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) ≤
        #(G.induce (U : Set V)).edgeFinset := by
      change _ ≤ #(G.induce ((B ∪ S' : Finset V) : Set V)).edgeFinset
      omega
    exact_mod_cast hle_nat
  have heU_gt : ((#U : ℝ) / (4 * (n : ℝ))) * (e : ℝ) <
      (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
    have hB_posR : (0 : ℝ) < (#B : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    calc ((#U : ℝ) / (4 * (n : ℝ))) * (e : ℝ)
        = ((#B : ℝ) / (n : ℝ)) * ((e : ℝ) / 2) := by rw [hU_cardR]; ring
      _ < ((#B : ℝ) / (n : ℝ)) * ((#(G.induce (B : Set V)).edgeFinset : ℝ) +
            (#((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ)) :=
          mul_lt_mul_of_pos_left hB_cross_gt hB_posR
      _ = ((#B : ℝ) / (n : ℝ)) * (#(G.induce (B : Set V)).edgeFinset : ℝ) +
            ((#B : ℝ) / (n : ℝ)) * (#((B ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by
          ring
      _ ≤ (#(G.induce (B : Set V)).edgeFinset : ℝ) +
            (#((B ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : ℝ) :=
          add_le_add heB_scale hcross_avgR
      _ ≤ (#(G.induce (U : Set V)).edgeFinset : ℝ) := heU_ge_sum
  have hratio_gt : (2 : ℝ) ^ (3 / α) < (n : ℝ) / (#U : ℝ) := by
    have hU_lt_div : (#U : ℝ) < (n : ℝ) / (2 : ℝ) ^ (3 / α) := hU_cardR ▸ h2B_lt_div
    rw [lt_div_iff₀ h2pow_pos] at hU_lt_div
    rw [lt_div_iff₀ hU_pos]
    linarith
  have hratio_pow : (8 : ℝ) ≤ ((n : ℝ) / (#U : ℝ)) ^ α := by
    calc (8 : ℝ)
        = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ ((3 / α) * α) := by rw [div_mul_cancel₀ 3 hα.ne']
      _ = ((2 : ℝ) ^ (3 / α)) ^ α :=
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (3 / α) α
      _ ≤ ((n : ℝ) / (#U : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) hratio_gt.le hα.le
  have heU_ind : C * (#U : ℝ) ^ (1 + α) ≤ (#(G.induce (U : Set V)).edgeFinset : ℝ) := by
    have hrewrite : ((#U : ℝ) / (4 * (n : ℝ))) * (C * (n : ℝ) ^ (1 + α)) =
        (C / 4) * ((n : ℝ) / (#U : ℝ)) ^ α * (#U : ℝ) ^ (1 + α) := by
      dsimp only [n] at hn_pos ⊢
      rw [Real.rpow_add hn_pos 1 α, Real.rpow_one,
        Real.rpow_add hU_pos 1 α, Real.rpow_one,
        Real.div_rpow hn_pos.le hU_pos.le]
      have hUa_ne : (#U : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hU_pos α).ne'
      field_simp [hn_pos.ne', hUa_ne]
    calc C * (#U : ℝ) ^ (1 + α)
        ≤ 2 * C * (#U : ℝ) ^ (1 + α) := by
          have : (0 : ℝ) ≤ C * (#U : ℝ) ^ (1 + α) := by positivity
          linarith
      _ = (C / 4) * 8 * (#U : ℝ) ^ (1 + α) := by ring
      _ ≤ (C / 4) * ((n : ℝ) / (#U : ℝ)) ^ α * (#U : ℝ) ^ (1 + α) := by gcongr
      _ = ((#U : ℝ) / (4 * (n : ℝ))) * (C * (n : ℝ) ^ (1 + α)) := hrewrite.symm
      _ ≤ ((#U : ℝ) / (4 * (n : ℝ))) * (e : ℝ) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ (#(G.induce (U : Set V)).edgeFinset : ℝ) := heU_gt.le
  exact ⟨U, hUne, hU_lt_n, heU_ind⟩

/-- **Hunter–Milojević–Sudakov–Tomon Almost-Regularization Lemma** (nonempty vertex set form):
for every `α > 0`, `C : ℝ`, and nonempty finite simple graph `G` on `n` vertices with at least
`C * n ^ (1 + α)` edges, there exists a nonempty vertex subset `S` whose induced subgraph `G[S]`
is `2 ^ (3 / α + 4)`-almost-regular in maximum-to-minimum degree ratio and has at least
`(C / 4) * (#S) ^ (1 + α)` edges. -/
theorem exists_nonempty_isMaxMinRegular_induce_of_edge_ge [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α C : ℝ} (hα : 0 < α)
    (he : C * (Fintype.card V : ℝ) ^ (1 + α) ≤ (#G.edgeFinset : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧
      (G.induce (S : Set V)).IsMaxMinRegular ((2 : ℝ) ^ (3 / α + 4)) ∧
      (C / 4) * (#S : ℝ) ^ (1 + α) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
  induction hn : Fintype.card V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    classical
    let e : ℕ := #G.edgeFinset
    let K : ℝ := (2 : ℝ) ^ (3 / α + 4)
    have hn_pos_nat : 0 < n := hn ▸ Fintype.card_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    by_cases htriv : C ≤ 0 ∨ e = 0
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      let S : Finset V := {v₀}
      have hSub : Subsingleton S :=
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
          Subtype.ext ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)⟩
      have hC_nonpos : C ≤ 0 := by
        rcases htriv with hC | he0
        · exact hC
        · have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 + α) := by positivity
          have he' : C * (n : ℝ) ^ (1 + α) ≤ 0 := by simpa [hn, e, he0] using he
          exact nonpos_of_mul_nonpos_left he' hpow_pos
      refine ⟨S, singleton_nonempty v₀, ?_, ?_⟩
      · simp
      · have hcard1 : (#S : ℝ) ^ (1 + α) = 1 := by simp [S]
        rw [hcard1, mul_one]
        exact (div_nonpos_of_nonpos_of_nonneg hC_nonpos (by norm_num)).trans (Nat.cast_nonneg _)
    · push Not at htriv
      obtain ⟨hC, he_ne⟩ := htriv
      have he_pos : 0 < e := Nat.pos_of_ne_zero he_ne
      have he_posR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
      have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (3 / α) :=
        Real.one_lt_rpow (by norm_num) (by positivity)
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / α) := by positivity
      have hK_eq : K = 16 * (2 : ℝ) ^ (3 / α) := by
        dsimp only [K]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
        ring
      let d_low : ℝ := (e : ℝ) / (4 * (n : ℝ))
      let d_high : ℝ := K * d_low
      let B : Finset V := Finset.univ.filter fun v ↦ d_high < (G.degree v : ℝ)
      let Small : Finset V := Finset.univ \ B
      have hdisj : Disjoint B Small := disjoint_sdiff
      have hunion : B ∪ Small = Finset.univ := union_sdiff_of_subset (filter_subset _ _)
      have hcard_sum : #B + #Small = n := by
        rw [← card_union_of_disjoint hdisj, hunion, card_univ, hn]
      have hB_bound : (#B : ℝ) * K < 8 * (n : ℝ) := by
        by_cases hBne : B.Nonempty
        · have hsum_lt : (#B : ℝ) * d_high < 2 * (e : ℝ) :=
            calc (#B : ℝ) * d_high
                = ∑ _v ∈ B, d_high := by simp
              _ < ∑ v ∈ B, (G.degree v : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty hBne fun v hv ↦ (mem_filter.mp hv).2
              _ ≤ ∑ v : V, (G.degree v : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
              _ = 2 * (e : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
          have hmul : ((#B : ℝ) * K) * (e : ℝ) < (8 * (n : ℝ)) * (e : ℝ) := by
            have h1 : (#B : ℝ) * d_high * (4 * (n : ℝ)) < 2 * (e : ℝ) * (4 * (n : ℝ)) :=
              mul_lt_mul_of_pos_right hsum_lt (by positivity)
            have h2 : (#B : ℝ) * d_high * (4 * (n : ℝ)) = ((#B : ℝ) * K) * (e : ℝ) := by
              dsimp only [d_high, d_low]; field_simp [hn_pos.ne']
            linarith
          exact lt_of_mul_lt_mul_right hmul he_posR.le
        · rw [not_nonempty_iff_eq_empty] at hBne
          simp [hBne, hn_pos]
      have h2B_lt_div : 2 * (#B : ℝ) < (n : ℝ) / (2 : ℝ) ^ (3 / α) := by
        rw [lt_div_iff₀ h2pow_pos]
        rw [hK_eq] at hB_bound
        linarith
      have h2B_lt_n : 2 * (#B : ℝ) < (n : ℝ) :=
        h2B_lt_div.trans (div_lt_self hn_pos h2pow_gt1)
      have hB_lt_Small : #B < #Small := by
        have h2B_nat : 2 * #B < n := by exact_mod_cast h2B_lt_n
        omega
      by_cases hcase : (e : ℝ) / 2 ≤ (#(G.induce (Small : Set V)).edgeFinset : ℝ)
      · refine hmst_case_peel G hα hC he_pos he (fun v hv ↦ ?_) hcase
        by_contra hgt
        push Not at hgt
        exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, by simpa [hn] using hgt⟩)
      · push Not at hcase
        obtain ⟨U, hUne, hU_lt_card, heU_ind⟩ :=
          hmst_exists_subsample_subset G hα hC (hn ▸ hn_pos) he hdisj hunion
            (hn ▸ h2B_lt_div) hB_lt_Small hcase
        have _ : Nonempty U := hUne.to_subtype
        obtain ⟨S_sub, hS_sub_ne, hS_sub_reg, hS_sub_edge⟩ :=
          ih (#U) (hn ▸ hU_lt_card) (G.induce (U : Set V))
            (by simpa using heU_ind) (Fintype.card_coe U)
        let S : Finset V := S_sub.map (Function.Embedding.subtype _)
        have hSU : S ⊆ U := fun v hv ↦ by
          obtain ⟨u, _, rfl⟩ := mem_map.mp hv
          exact u.property
        have hmem_S_sub : ∀ y : S, (⟨y.val, hSU y.property⟩ : U) ∈ S_sub := fun y ↦ by
          obtain ⟨u, hu, heq⟩ := mem_map.mp y.property
          have hu_eq : u = ⟨y.val, hSU y.property⟩ := Subtype.ext heq
          exact hu_eq ▸ hu
        let iso : (G.induce (U : Set V)).induce (S_sub : Set U) ≃g G.induce (S : Set V) :=
          { toFun := fun x ↦ ⟨x.val.val, mem_map_of_mem (Function.Embedding.subtype _) x.property⟩
            invFun := fun y ↦ ⟨⟨y.val, hSU y.property⟩, hmem_S_sub y⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨S, hS_sub_ne.map, iso.isMaxMinRegular_iff.mp hS_sub_reg, ?_⟩
        have hcardS : #S = #S_sub := card_map _
        rw [hcardS, ← iso.card_edgeFinset_eq]
        exact hS_sub_edge

/-- **Hunter–Milojević–Sudakov–Tomon Almost-Regularization Lemma**: for every `α > 0`, `C : ℝ`,
and finite simple graph `G` on `n` vertices with at least `C * n ^ (1 + α)` edges, there exists
a vertex subset `S` whose induced subgraph `G[S]` is `2 ^ (3 / α + 4)`-almost-regular in
maximum-to-minimum degree ratio and has at least `(C / 4) * (#S) ^ (1 + α)` edges. -/
theorem exists_isMaxMinRegular_induce_of_edge_ge [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α C : ℝ} (hα : 0 < α)
    (he : C * (Fintype.card V : ℝ) ^ (1 + α) ≤ (#G.edgeFinset : ℝ)) :
    ∃ S : Finset V,
      (G.induce (S : Set V)).IsMaxMinRegular ((2 : ℝ) ^ (3 / α + 4)) ∧
      (C / 4) * (#S : ℝ) ^ (1 + α) ≤ (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
  cases isEmpty_or_nonempty V
  · refine ⟨∅, by simp, ?_⟩
    rw [card_empty, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
    exact Nat.cast_nonneg _
  · obtain ⟨S, _, hreg, hedge⟩ := exists_nonempty_isMaxMinRegular_induce_of_edge_ge G hα he
    exact ⟨S, hreg, hedge⟩

end AlmostRegularInduce

/-! ### 3. Concrete Benchmark Witnesses -/

section Witnesses

/-- Positive nontrivial witness: the complete graph `K₃` on `Fin 3` is `1`-almost-regular. -/
theorem isMaxMinRegular_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsMaxMinRegular 1 := by
  simp

/-- Negative nontrivial witness: the star `K_{1, 3}` is not `2`-almost-regular since its center
has degree `3` whereas its leaves have degree `1`. -/
theorem not_isMaxMinRegular_completeBipartiteGraph_fin_one_three
    (inst : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj) :
    ¬ @IsMaxMinRegular _ _ (completeBipartiteGraph (Fin 1) (Fin 3)) inst 2 := by
  let _ := inst
  intro h
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  have hdeg_center : G.degree (Sum.inl (0 : Fin 1)) = 3 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl (0 : Fin 1)) =
        Finset.univ.image (Sum.inr : Fin 3 → Fin 1 ⊕ Fin 3) := by
      ext x; cases x <;> simp [G, mem_neighborFinset, completeBipartiteGraph_adj]
    rw [hset, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hdeg_leaf : G.degree (Sum.inr (0 : Fin 3)) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inr (0 : Fin 3)) = {Sum.inl (0 : Fin 1)} := by
      ext x
      cases x with
      | inl a => simp [G, mem_neighborFinset, completeBipartiteGraph_adj, Subsingleton.elim a 0]
      | inr b => simp [G, mem_neighborFinset, completeBipartiteGraph_adj]
    rw [hset, card_singleton]
  have hmax : 3 ≤ G.maxDegree := hdeg_center.symm.le.trans (G.degree_le_maxDegree (Sum.inl 0))
  have hmin : G.minDegree ≤ 1 := (G.minDegree_le_degree (Sum.inr 0)).trans hdeg_leaf.le
  have hmaxR : (3 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hmax
  have hminR : (G.minDegree : ℝ) ≤ 1 := by exact_mod_cast hmin
  linarith [h.maxDegree_le]

end Witnesses

end SimpleGraph
