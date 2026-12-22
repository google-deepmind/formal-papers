module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Sequential Hall Embedding in Sparse-Regular Cliques

This module establishes the deterministic class-by-class Hall embedding theorem for bounded-degree
simple graphs equipped with a distance-three independent-set vertex partition into sparse-regular
cliques, together with the sparse-regularity low-degree exceptional-set bound and concrete four-
vertex candidate-set and subgraph-containment separation witnesses.

## Main declarations

- `SimpleGraph.IsSparseRegular.card_filter_lt_of_add_le_sparseDensity`: in an `(ε, p)`-sparse-
  regular pair `(X, Y)` with `0 < p`, `0 < d'`, `0 < ε ≤ 1`, and `d' + ε ≤ G.sparseDensity p X Y`,
  strictly fewer than `ε * #X` vertices in `X` have fewer than `d' * p * #Y` neighbors in `Y`.
- `SimpleGraph.exists_copy_of_sparseRegular_clique`: sequential Hall's marriage embedding of any
  `n`-vertex graph `H` of maximum degree at most `Δ ≥ 2` with a distance-three `k`-coloring into a
  `k`-clique of `(ε_0, p)`-sparse-regular vertex classes in `G ≤ F` under bounded-tuple expansion
  in `F` and one-sided and two-sided sparse regularity inheritance in `G`.
- `SimpleGraph.isContained_matching_bipartite_fin4`,
  `SimpleGraph.not_isContained_cherry_matching_fin4`: positive and negative candidate-set and
  subgraph-containment separation witnesses on `Fin 4`.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Low-Degree Exceptional Set Bound in Sparse-Regular Pairs -/

section SparseDegreeDrop

private lemma card_interedges_eq_sum_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    #(G.interedges X Y) = ∑ z ∈ X, #(Y.filter (G.Adj z ·)) := by
  classical
  have hinter : G.interedges X Y =
      X.biUnion fun z ↦ (Y.filter (G.Adj z ·)).map
        ⟨fun y ↦ (z, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [G.mem_interedges_iff, mem_biUnion, mem_map, mem_filter]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
    · rintro ⟨z, hz, y, ⟨hy, hzy⟩, heq⟩
      cases heq
      exact ⟨hz, hy, hzy⟩
  rw [hinter, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_map _
  · intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases mem_map.mp hp₁ with ⟨_, _, heq₁⟩
    rcases mem_map.mp hp₂ with ⟨_, _, heq₂⟩
    exact hne ((congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm)

/-- In an `(ε, p)`-sparse-regular pair `(X, Y)` with `0 < p`, `0 < d'`, `0 < ε ≤ 1`, and
`d' + ε ≤ G.sparseDensity p X Y`, strictly fewer than `ε * #X` vertices in `X` have fewer than
`d' * p * #Y` neighbors in `Y`. -/
theorem IsSparseRegular.card_filter_lt_of_add_le_sparseDensity
    {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {ε p d' : ℝ} {X Y : Finset V}
    (hreg : G.IsSparseRegular ε p X Y) (hp : 0 < p) (hd' : 0 < d')
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hdens : d' + ε ≤ G.sparseDensity p X Y) :
    (#(X.filter fun z ↦ (#(Y.filter (G.Adj z ·)) : ℝ) < d' * p * (#Y : ℝ)) : ℝ) <
      ε * (#X : ℝ) := by
  have hX_ne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [G.sparseDensity_empty_left] at hdens
    linarith
  have hY_ne : Y.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [G.sparseDensity_empty_right] at hdens
    linarith
  set X' := X.filter fun z ↦ (#(Y.filter (G.Adj z ·)) : ℝ) < d' * p * (#Y : ℝ)
  by_contra! hge
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
  have hYpos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
  have hX'pos : (0 : ℝ) < (#X' : ℝ) := lt_of_lt_of_le (mul_pos hε₀ hXpos) hge
  have hX'_ne : X'.Nonempty := card_pos.mp (Nat.cast_pos.mp hX'pos)
  have hY_sub_card : ε * (#Y : ℝ) ≤ (#Y : ℝ) := by nlinarith
  have habs := isSparseRegular_iff.mp hreg X' (filter_subset _ _) Y Subset.rfl hge hY_sub_card
  have hd'_le_dens : d' ≤ G.sparseDensity p X' Y := by linarith [(abs_sub_le_iff.mp habs).2]
  have hmul_pos : 0 < (#X' : ℝ) * (#Y : ℝ) := mul_pos hX'pos hYpos
  have hprod_le : d' * p * ((#X' : ℝ) * (#Y : ℝ)) ≤ (#(G.interedges X' Y) : ℝ) := by
    rw [G.sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, div_div, le_div_iff₀ (mul_pos hmul_pos hp)]
      at hd'_le_dens
    linarith
  have hsum_lt : (∑ z ∈ X', (#(Y.filter (G.Adj z ·)) : ℝ)) <
      ∑ _z ∈ X', (d' * p * (#Y : ℝ)) :=
    sum_lt_sum_of_nonempty hX'_ne fun z hz ↦ (mem_filter.mp hz).2
  rw [sum_const, nsmul_eq_mul] at hsum_lt
  have hinter_eq : (#(G.interedges X' Y) : ℝ) = ∑ z ∈ X', (#(Y.filter (G.Adj z ·)) : ℝ) := by
    exact_mod_cast card_interedges_eq_sum_filter G X' Y
  linarith

end SparseDegreeDrop

/-! ### Section 2: Sequential Class-by-Class Hall Embedding -/

section SequentialClassEmbedding

attribute [local instance] Classical.propDecidable

private lemma pow_anti_of_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    calc
      x ^ (m + 1) = x ^ m * x := pow_succ x m
      _ ≤ x ^ m * 1 := mul_le_mul_of_nonneg_left hx₁ (pow_nonneg hx₀ m)
      _ = x ^ m := mul_one _
      _ ≤ x ^ a := ih

private lemma exists_mem_W {n k : ℕ} (W : Fin k → Finset (Fin n))
    (hW_cov : Finset.univ.biUnion W = Finset.univ) (u : Fin n) : ∃ a : Fin k, u ∈ W a := by
  rcases mem_biUnion.mp (hW_cov.symm ▸ mem_univ u) with ⟨a, _, hua⟩
  exact ⟨a, hua⟩

private noncomputable def vertClass {n k : ℕ} (W : Fin k → Finset (Fin n))
    (hW_cov : Finset.univ.biUnion W = Finset.univ) (u : Fin n) : Fin k :=
  (exists_mem_W W hW_cov u).choose

private lemma mem_W_iff_vertClass_eq {n k : ℕ} {W : Fin k → Finset (Fin n)}
    (hW_disj : Pairwise fun a b ↦ Disjoint (W a) (W b))
    (hW_cov : Finset.univ.biUnion W = Finset.univ) (u : Fin n) (a : Fin k) :
    u ∈ W a ↔ vertClass W hW_cov u = a := by
  have hmem : u ∈ W (vertClass W hW_cov u) := (exists_mem_W W hW_cov u).choose_spec
  refine ⟨fun hua ↦ ?_, fun h ↦ h ▸ hmem⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hW_disj hne) hmem hua

private def graphNbrs {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (u : Fin n) :
    Finset (Fin n) := Finset.univ.filter (H.Adj u ·)

private lemma card_graphNbrs_le {n Δ : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ) (u : Fin n) : #(graphNbrs H u) ≤ Δ := by
  have hcoe : ((graphNbrs H u : Finset (Fin n)) : Set (Fin n)) = H.neighborSet u := by
    ext v
    simp [graphNbrs, mem_neighborSet]
  rw [← Set.ncard_coe_finset, hcoe]
  exact hdeg u

private def embNbrs {n k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (s : ℕ) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun q ↦ H.Adj u q ∧ (col q).val < s

private lemma card_embNbrs_le {n k Δ : ℕ} (col : Fin n → Fin k) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ) (s : ℕ) (u : Fin n) :
    #(embNbrs col H s u) ≤ Δ :=
  (card_le_card fun q hq ↦ mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hq).2.1⟩).trans
    (card_graphNbrs_le hdeg u)

private lemma card_embNbrs_le_sub_one {n k Δ : ℕ} (col : Fin n → Fin k) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ) (s : ℕ)
    {u y : Fin n} (huy : H.Adj u y) (hy : s ≤ (col y).val) : #(embNbrs col H s u) ≤ Δ - 1 := by
  have hy_mem : y ∈ graphNbrs H u := mem_filter.mpr ⟨mem_univ y, huy⟩
  have hsub : embNbrs col H s u ⊆ (graphNbrs H u).erase y := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨_, huq, hq_lt⟩
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ q, huq⟩⟩
    rintro rfl
    omega
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hy_mem] at hcard
  have hdeg_u := card_graphNbrs_le hdeg u
  omega

private lemma card_embNbrs_le_sub_two {n k Δ : ℕ} (col : Fin n → Fin k) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ) (s : ℕ)
    {u y₁ y₂ : Fin n} (huy₁ : H.Adj u y₁) (huy₂ : H.Adj u y₂) (hne : y₁ ≠ y₂)
    (hy₁ : s ≤ (col y₁).val) (hy₂ : s ≤ (col y₂).val) :
    #(embNbrs col H s u) ≤ Δ - 2 := by
  have hy₁_mem : y₁ ∈ graphNbrs H u := mem_filter.mpr ⟨mem_univ y₁, huy₁⟩
  have hy₂_mem : y₂ ∈ (graphNbrs H u).erase y₁ :=
    mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ y₂, huy₂⟩⟩
  have hsub : embNbrs col H s u ⊆ ((graphNbrs H u).erase y₁).erase y₂ := by
    intro q hq
    rcases mem_filter.mp hq with ⟨_, huq, hq_lt⟩
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ q, huq⟩⟩⟩
    · rintro rfl
      omega
    · rintro rfl
      omega
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hy₂_mem, card_erase_of_mem hy₁_mem] at hcard
  have hdeg_u := card_graphNbrs_le hdeg u
  omega

private def candSet {n N k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (ϕ : Fin n → Fin N) (s : ℕ) (u : Fin n) : Finset (Fin N) :=
  (V (col u)).filter fun v ↦ ∀ q ∈ embNbrs col H s u, G.Adj (ϕ q) v

private lemma candSet_subset_V {n N k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (ϕ : Fin n → Fin N) (s : ℕ) (u : Fin n) :
    candSet col H G V ϕ s u ⊆ V (col u) :=
  filter_subset _ _

private lemma candSet_zero {n N k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (ϕ : Fin n → Fin N) (u : Fin n) :
    candSet col H G V ϕ 0 u = V (col u) := by
  ext v
  simp [candSet, embNbrs]

private def edgeTouches {n k : ℕ} (W : Fin k → Finset (Fin n)) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (s : ℕ) (u w : Fin n) : ℕ :=
  #((Finset.univ : Finset (Fin k)).filter fun c ↦
    c.val < s ∧ ∃ q ∈ W c, H.Adj u q ∨ H.Adj w q)

private lemma edgeTouches_zero {n k : ℕ} (W : Fin k → Finset (Fin n)) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (u w : Fin n) :
    edgeTouches W H 0 u w = 0 := by
  simp [edgeTouches]

private lemma edgeTouches_symm {n k : ℕ} (W : Fin k → Finset (Fin n)) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (s : ℕ) (u w : Fin n) :
    edgeTouches W H s u w = edgeTouches W H s w u := by
  dsimp only [edgeTouches]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and, or_comm]

private lemma edgeTouches_le {n k Δ : ℕ} (hΔ : 2 ≤ Δ) {W : Fin k → Finset (Fin n)}
    {col : Fin n → Fin k} (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    (s : ℕ) {u w : Fin n} (huw : H.Adj u w)
    (hu : s ≤ (col u).val) (hw : s ≤ (col w).val) :
    edgeTouches W H s u w ≤ 2 * Δ - 2 := by
  set C := (Finset.univ : Finset (Fin k)).filter fun c ↦
    c.val < s ∧ ∃ q ∈ W c, H.Adj u q ∨ H.Adj w q
  set M := (graphNbrs H u).erase w ∪ (graphNbrs H w).erase u
  let pick : Fin k → Fin n := fun c ↦
    if h : ∃ q ∈ W c, H.Adj u q ∨ H.Adj w q then h.choose else u
  have hinj : Set.InjOn pick C := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h₁ : ∃ q ∈ W c₁, H.Adj u q ∨ H.Adj w q := (mem_filter.mp hc₁).2.2
    have h₂ : ∃ q ∈ W c₂, H.Adj u q ∨ H.Adj w q := (mem_filter.mp hc₂).2.2
    have hmem₁ : pick c₁ ∈ W c₁ := by simpa only [pick, dite_eq_left h₁] using h₁.choose_spec.1
    have hmem₂ : pick c₂ ∈ W c₂ := by simpa only [pick, dite_eq_left h₂] using h₂.choose_spec.1
    rw [heq] at hmem₁
    exact ((hcol_iff (pick c₂) c₁).mp hmem₁).symm.trans ((hcol_iff (pick c₂) c₂).mp hmem₂)
  have himg : C.image pick ⊆ M := by
    intro q hq
    rcases mem_image.mp hq with ⟨c, hc, rfl⟩
    rcases (mem_filter.mp hc).2 with ⟨hc_lt, hex⟩
    have hmem_c : pick c ∈ W c := by simpa only [pick, dite_eq_left hex] using hex.choose_spec.1
    have hadj_c : H.Adj u (pick c) ∨ H.Adj w (pick c) := by
      simpa only [pick, dite_eq_left hex] using hex.choose_spec.2
    have hcol_val : (col (pick c)).val < s := ((hcol_iff (pick c) c).mp hmem_c).symm ▸ hc_lt
    have hne_ge : ∀ {z : Fin n}, s ≤ (col z).val → pick c ≠ z :=
      fun hz heq ↦ lt_irrefl _ ((heq ▸ hcol_val).trans_le hz)
    rcases hadj_c with huq | hwq
    · exact mem_union_left _ (mem_erase.mpr ⟨hne_ge hw, mem_filter.mpr ⟨mem_univ _, huq⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne_ge hu, mem_filter.mpr ⟨mem_univ _, hwq⟩⟩)
  have hcard_C : #C ≤ #M := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card himg
  have hw_in_u : w ∈ graphNbrs H u := mem_filter.mpr ⟨mem_univ w, huw⟩
  have hu_in_w : u ∈ graphNbrs H w := mem_filter.mpr ⟨mem_univ u, huw.symm⟩
  have hM_le : #M ≤ #(graphNbrs H u) - 1 + (#(graphNbrs H w) - 1) := by
    simpa only [M, card_erase_of_mem hw_in_u, card_erase_of_mem hu_in_w] using
      card_union_le ((graphNbrs H u).erase w) ((graphNbrs H w).erase u)
  have hdu := card_graphNbrs_le hdeg u
  have hdw := card_graphNbrs_le hdeg w
  change #C ≤ 2 * Δ - 2
  omega

private lemma edgeTouches_succ_of_not_exists {n k : ℕ} (W : Fin k → Finset (Fin n))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {s : ℕ} (hs : s < k) {u w : Fin n}
    (hno : ¬ ∃ q ∈ W ⟨s, hs⟩, H.Adj u q ∨ H.Adj w q) :
    edgeTouches W H (s + 1) u w = edgeTouches W H s u w := by
  dsimp only [edgeTouches]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hc_lt, hex⟩
    refine ⟨?_, hex⟩
    by_contra hge
    have hcs : c = ⟨s, hs⟩ := Fin.ext (show c.val = s by omega)
    rw [hcs] at hex
    exact hno hex
  · rintro ⟨hc_lt, hex⟩
    exact ⟨by omega, hex⟩

private lemma edgeTouches_succ_of_exists {n k : ℕ} (W : Fin k → Finset (Fin n))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {s : ℕ} (hs : s < k) {u w : Fin n}
    (hex : ∃ q ∈ W ⟨s, hs⟩, H.Adj u q ∨ H.Adj w q) :
    edgeTouches W H (s + 1) u w = edgeTouches W H s u w + 1 := by
  set C := (Finset.univ : Finset (Fin k)).filter fun c ↦
    c.val < s ∧ ∃ q ∈ W c, H.Adj u q ∨ H.Adj w q
  have ha_notMem : (⟨s, hs⟩ : Fin k) ∉ C := by simp [C]
  have hEq : ((Finset.univ : Finset (Fin k)).filter fun c ↦
      c.val < s + 1 ∧ ∃ q ∈ W c, H.Adj u q ∨ H.Adj w q) = insert ⟨s, hs⟩ C := by
    ext c
    simp only [C, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hc_lt, hq⟩
      by_cases hcs : c.val = s
      · exact Or.inl (Fin.ext hcs)
      · exact Or.inr ⟨by omega, hq⟩
    · rintro (rfl | ⟨hc_lt, hq⟩)
      · exact ⟨Nat.lt_succ_self s, hex⟩
      · exact ⟨by omega, hq⟩
  dsimp only [edgeTouches]
  rw [hEq, card_insert_of_notMem ha_notMem]

private lemma eq_of_mem_W_adj {n k : ℕ} {H : SimpleGraph (Fin n)} {W : Fin k → Finset (Fin n)}
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    {a : Fin k} {x₁ x₂ y : Fin n} (hx₁ : x₁ ∈ W a) (hx₂ : x₂ ∈ W a)
    (hy₁ : H.Adj y x₁) (hy₂ : H.Adj y x₂) : x₁ = x₂ := by
  by_contra hne
  exact hW_noCommon a x₁ hx₁ x₂ hx₂ hne y ⟨hy₁.symm, hy₂.symm⟩

private lemma eq_of_mem_W_adj_or_adj {n k : ℕ} {H : SimpleGraph (Fin n)}
    {W : Fin k → Finset (Fin n)}
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    (hW_noBridge : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z₁ z₂ : Fin n, H.Adj x z₁ → H.Adj y z₂ → ¬ H.Adj z₁ z₂)
    {a : Fin k} {x₁ x₂ y w : Fin n} (hyw : H.Adj y w) (hx₁ : x₁ ∈ W a) (hx₂ : x₂ ∈ W a)
    (h₁ : H.Adj y x₁ ∨ H.Adj w x₁) (h₂ : H.Adj y x₂ ∨ H.Adj w x₂) : x₁ = x₂ := by
  by_contra hne
  rcases h₁ with hyx₁ | hwx₁
  · rcases h₂ with hyx₂ | hwx₂
    · exact hW_noCommon a x₁ hx₁ x₂ hx₂ hne y ⟨hyx₁.symm, hyx₂.symm⟩
    · exact hW_noBridge a x₁ hx₁ x₂ hx₂ hne y w hyx₁.symm hwx₂.symm hyw
  · rcases h₂ with hyx₂ | hwx₂
    · exact hW_noBridge a x₁ hx₁ x₂ hx₂ hne w y hwx₁.symm hyx₂.symm hyw.symm
    · exact hW_noCommon a x₁ hx₁ x₂ hx₂ hne w ⟨hwx₁.symm, hwx₂.symm⟩

private lemma embNbrs_succ_of_not_exists {n k : ℕ} {W : Fin k → Finset (Fin n)}
    {col : Fin n → Fin k} (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {s : ℕ} (hs : s < k) {y : Fin n}
    (hno : ¬ ∃ x ∈ W ⟨s, hs⟩, H.Adj y x) :
    embNbrs col H (s + 1) y = embNbrs col H s y := by
  ext q
  simp only [embNbrs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hyq, hlt⟩
    refine ⟨hyq, ?_⟩
    by_contra hge
    have hqW : q ∈ W ⟨s, hs⟩ :=
      (hcol_iff q ⟨s, hs⟩).mpr (Fin.ext (show (col q).val = s by omega))
    exact hno ⟨q, hqW, hyq⟩
  · rintro ⟨hyq, hlt⟩
    exact ⟨hyq, by omega⟩

private lemma candSet_succ_of_not_exists {n N k : ℕ} {W : Fin k → Finset (Fin n)}
    {col : Fin n → Fin k} (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) {ϕ ϕ' : Fin n → Fin N} {s : ℕ} (hs : s < k)
    (hagree : ∀ q : Fin n, (col q).val < s → ϕ' q = ϕ q)
    {y : Fin n} (hno : ¬ ∃ x ∈ W ⟨s, hs⟩, H.Adj y x) :
    candSet col H G V ϕ' (s + 1) y = candSet col H G V ϕ s y := by
  dsimp only [candSet]
  rw [embNbrs_succ_of_not_exists hcol_iff hs hno]
  refine filter_congr fun v _ ↦ forall₂_congr fun q hq ↦ ?_
  rw [hagree q (mem_filter.mp hq).2.2]

private lemma embNbrs_succ_of_adj {n k : ℕ} {W : Fin k → Finset (Fin n)}
    {col : Fin n → Fin k} (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    {s : ℕ} (hs : s < k) {x y : Fin n} (hx : x ∈ W ⟨s, hs⟩) (hyx : H.Adj y x) :
    embNbrs col H (s + 1) y = insert x (embNbrs col H s y) ∧
      #(embNbrs col H (s + 1) y) = #(embNbrs col H s y) + 1 := by
  have hx_col : col x = ⟨s, hs⟩ := (hcol_iff x ⟨s, hs⟩).mp hx
  have hx_notMem : x ∉ embNbrs col H s y := by simp [embNbrs, hx_col]
  have hEq : embNbrs col H (s + 1) y = insert x (embNbrs col H s y) := by
    ext q
    simp only [embNbrs, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨hyq, hlt⟩
      by_cases hqs : (col q).val = s
      · have hqW : q ∈ W ⟨s, hs⟩ := (hcol_iff q ⟨s, hs⟩).mpr (Fin.ext hqs)
        exact Or.inl (eq_of_mem_W_adj hW_noCommon hqW hx hyq hyx)
      · exact Or.inr ⟨hyq, by omega⟩
    · rintro (rfl | ⟨hyq, hlt⟩)
      · exact ⟨hyx, by simp [hx_col]⟩
      · exact ⟨hyq, by omega⟩
  exact ⟨hEq, by rw [hEq, card_insert_of_notMem hx_notMem]⟩

private lemma candSet_succ_of_adj {n N k : ℕ} {W : Fin k → Finset (Fin n)}
    {col : Fin n → Fin k} (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) {ϕ ϕ' : Fin n → Fin N} {s : ℕ} (hs : s < k)
    (hagree : ∀ q : Fin n, (col q).val < s → ϕ' q = ϕ q)
    {x y : Fin n} (hx : x ∈ W ⟨s, hs⟩) (hyx : H.Adj y x) :
    candSet col H G V ϕ' (s + 1) y =
      (candSet col H G V ϕ s y).filter (G.Adj (ϕ' x) ·) := by
  have hemb := (embNbrs_succ_of_adj hcol_iff hW_noCommon hs hx hyx).1
  ext v
  simp only [candSet, hemb, mem_filter, forall_mem_insert]
  constructor
  · rintro ⟨hvV, hxv, hrest⟩
    refine ⟨⟨hvV, fun q hq ↦ ?_⟩, hxv⟩
    rw [← hagree q (mem_filter.mp hq).2.2]
    exact hrest q hq
  · rintro ⟨⟨hvV, hrest⟩, hxv⟩
    refine ⟨hvV, hxv, fun q hq ↦ ?_⟩
    rw [hagree q (mem_filter.mp hq).2.2]
    exact hrest q hq

private def StepInv {n N Δ k : ℕ} (col : Fin n → Fin k) (W : Fin k → Finset (Fin n))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (m : ℕ) (p d' : ℝ) (ε_seq d_seq : Fin (2 * Δ - 1) → ℝ)
    (s : ℕ) (ϕ : Fin n → Fin N) : Prop :=
  (∀ u : Fin n, (col u).val < s → ϕ u ∈ V (col u)) ∧
  (∀ u v : Fin n, (col u).val < s → (col v).val < s → ϕ u = ϕ v → u = v) ∧
  (∀ u v : Fin n, (col u).val < s → (col v).val < s → H.Adj u v → G.Adj (ϕ u) (ϕ v)) ∧
  (∀ u : Fin n, s ≤ (col u).val →
    (d' * p) ^ #(embNbrs col H s u) * (m : ℝ) ≤ (#(candSet col H G V ϕ s u) : ℝ)) ∧
  (∀ u w : Fin n, H.Adj u w → s ≤ (col u).val → s ≤ (col w).val →
    ∀ ht : edgeTouches W H s u w < 2 * Δ - 1,
      G.IsSparseRegular (ε_seq ⟨edgeTouches W H s u w, ht⟩) p
        (candSet col H G V ϕ s u) (candSet col H G V ϕ s w) ∧
      d_seq ⟨edgeTouches W H s u w, ht⟩ ≤
        G.sparseDensity p (candSet col H G V ϕ s u) (candSet col H G V ϕ s w))

private def futNbrs {n k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (s : ℕ) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ H.Adj x y ∧ s < (col y).val

private def onePairs {n k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (s : ℕ) (x : Fin n) : Finset (Fin n × Fin n) :=
  (futNbrs col H s x ×ˢ Finset.univ).filter fun p_yw ↦
    H.Adj p_yw.1 p_yw.2 ∧ s < (col p_yw.2).val ∧ ¬ H.Adj x p_yw.2

private def twoPairs {n k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (s : ℕ) (x : Fin n) : Finset (Fin n × Fin n) :=
  (futNbrs col H s x ×ˢ futNbrs col H s x).filter fun p_yw ↦ H.Adj p_yw.1 p_yw.2

private noncomputable def badDeg {n N k : ℕ} (col : Fin n → Fin k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (p d' : ℝ) (ϕ : Fin n → Fin N) (s : ℕ)
    (x y : Fin n) : Finset (Fin N) :=
  (candSet col H G V ϕ s x).filter fun z ↦
    (#((candSet col H G V ϕ s y).filter (G.Adj z ·)) : ℝ) <
      d' * p * (#(candSet col H G V ϕ s y) : ℝ)

private noncomputable def badOneFilter {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p d' : ℝ) (ε_seq d_seq : Fin (2 * Δ - 1) → ℝ)
    (t : ℕ) (ht : t + 1 < 2 * Δ - 1) (Z A B : Finset (Fin N)) : Finset (Fin N) :=
  Z.filter fun z ↦
    d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
    ¬ (G.IsSparseRegular (ε_seq ⟨t + 1, ht⟩) p (A.filter (G.Adj z ·)) B ∧
      d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ ≤
        G.sparseDensity p (A.filter (G.Adj z ·)) B)

private noncomputable def badTwoFilter {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p d' : ℝ) (ε_seq d_seq : Fin (2 * Δ - 1) → ℝ)
    (t : ℕ) (ht : t + 1 < 2 * Δ - 1) (Z A B : Finset (Fin N)) : Finset (Fin N) :=
  Z.filter fun z ↦
    d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
    d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
    ¬ (G.IsSparseRegular (ε_seq ⟨t + 1, ht⟩) p
        (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
      d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ ≤
        G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))

private noncomputable def badOne {n N Δ k : ℕ} (col : Fin n → Fin k) (W : Fin k → Finset (Fin n))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (p d' : ℝ) (ε_seq d_seq : Fin (2 * Δ - 1) → ℝ)
    (ϕ : Fin n → Fin N) (s : ℕ) (x : Fin n) (p_yw : Fin n × Fin n) : Finset (Fin N) :=
  if ht : edgeTouches W H s p_yw.1 p_yw.2 + 1 < 2 * Δ - 1 then
    badOneFilter G p d' ε_seq d_seq (edgeTouches W H s p_yw.1 p_yw.2) ht
      (candSet col H G V ϕ s x) (candSet col H G V ϕ s p_yw.1) (candSet col H G V ϕ s p_yw.2)
  else ∅

private noncomputable def badTwo {n N Δ k : ℕ} (col : Fin n → Fin k) (W : Fin k → Finset (Fin n))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (p d' : ℝ) (ε_seq d_seq : Fin (2 * Δ - 1) → ℝ)
    (ϕ : Fin n → Fin N) (s : ℕ) (x : Fin n) (p_yw : Fin n × Fin n) : Finset (Fin N) :=
  if ht : edgeTouches W H s p_yw.1 p_yw.2 + 1 < 2 * Δ - 1 then
    badTwoFilter G p d' ε_seq d_seq (edgeTouches W H s p_yw.1 p_yw.2) ht
      (candSet col H G V ϕ s x) (candSet col H G V ϕ s p_yw.1) (candSet col H G V ϕ s p_yw.2)
  else ∅

private noncomputable def goodCand {n N Δ k : ℕ} (col : Fin n → Fin k)
    (W : Fin k → Finset (Fin n)) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Fin k → Finset (Fin N)) (p d' : ℝ) (ε_seq d_seq : Fin (2 * Δ - 1) → ℝ)
    (ϕ : Fin n → Fin N) (s : ℕ) (x : Fin n) : Finset (Fin N) :=
  candSet col H G V ϕ s x \
    ((futNbrs col H s x).biUnion (badDeg col H G V p d' ϕ s x) ∪
      (onePairs col H s x).biUnion (badOne col W H G V p d' ε_seq d_seq ϕ s x) ∪
      (twoPairs col H s x).biUnion (badTwo col W H G V p d' ε_seq d_seq ϕ s x))

private lemma card_futNbrs_le {n k Δ : ℕ} (col : Fin n → Fin k) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    (s : ℕ) (x : Fin n) : #(futNbrs col H s x) ≤ Δ := by
  refine (card_le_card fun y hy ↦ ?_).trans (card_graphNbrs_le hdeg x)
  exact mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩

private lemma card_onePairs_le {n k Δ : ℕ} (col : Fin n → Fin k) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    (s : ℕ) (x : Fin n) : #(onePairs col H s x) ≤ Δ ^ 2 := by
  have hsub : onePairs col H s x ⊆ (futNbrs col H s x).biUnion fun y ↦
      (graphNbrs H y).map ⟨fun w ↦ (y, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    intro ⟨y, w⟩ hp_yw
    rcases mem_filter.mp hp_yw with ⟨hprod, hyw, _, _⟩
    have hy : y ∈ futNbrs col H s x := (mem_product.mp hprod).1
    exact mem_biUnion.mpr ⟨y, hy, mem_map.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hyw⟩, rfl⟩⟩
  calc
    #(onePairs col H s x) ≤ #((futNbrs col H s x).biUnion fun y ↦
        (graphNbrs H y).map ⟨fun w ↦ (y, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩) :=
      card_le_card hsub
    _ ≤ ∑ y ∈ futNbrs col H s x, #((graphNbrs H y).map
        ⟨fun w ↦ (y, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := card_biUnion_le
    _ = ∑ y ∈ futNbrs col H s x, #(graphNbrs H y) := sum_congr rfl fun _ _ ↦ card_map _
    _ ≤ ∑ _y ∈ futNbrs col H s x, Δ := sum_le_sum fun y _ ↦ card_graphNbrs_le hdeg y
    _ = #(futNbrs col H s x) * Δ := by simp
    _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (card_futNbrs_le col hdeg s x)
    _ = Δ ^ 2 := (sq Δ).symm

private lemma card_twoPairs_le {n k Δ : ℕ} (col : Fin n → Fin k) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    (s : ℕ) (x : Fin n) : #(twoPairs col H s x) ≤ Δ ^ 2 := by
  calc
    #(twoPairs col H s x) ≤ #(futNbrs col H s x ×ˢ futNbrs col H s x) :=
      card_le_card (filter_subset _ _)
    _ = #(futNbrs col H s x) * #(futNbrs col H s x) := card_product _ _
    _ ≤ Δ * Δ := Nat.mul_le_mul (card_futNbrs_le col hdeg s x) (card_futNbrs_le col hdeg s x)
    _ = Δ ^ 2 := (sq Δ).symm

private lemma biUnion_beta_le {α : Type*} {N Δ : ℕ} (hΔ : 2 ≤ Δ) {β_z : ℝ} (hβ_z : 0 < β_z)
    (hβ_z_le : β_z ≤ 1 / (8 * (Δ : ℝ) ^ 2)) {P : Finset α} (f : α → Finset (Fin N))
    (c : ℝ) (hc : 0 ≤ c) (hP : #P ≤ Δ ^ 2)
    (hterm : ∀ p_yw ∈ P, (#(f p_yw) : ℝ) ≤ β_z * c) :
    (#(P.biUnion f) : ℝ) ≤ (1 / 8 : ℝ) * c := by
  have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hcancel : ((Δ : ℝ) ^ 2) * (1 / (8 * (Δ : ℝ) ^ 2)) = (1 / 8 : ℝ) := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  calc
    (#(P.biUnion f) : ℝ) ≤ ∑ p_yw ∈ P, (#(f p_yw) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ P, β_z * c := sum_le_sum hterm
    _ = (#P : ℝ) * (β_z * c) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Δ : ℝ) ^ 2) * (β_z * c) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hβ_z.le hc)
      exact_mod_cast hP
    _ ≤ ((Δ : ℝ) ^ 2) * ((1 / (8 * (Δ : ℝ) ^ 2)) * c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ_z_le hc) (sq_nonneg _)
    _ = (((Δ : ℝ) ^ 2) * (1 / (8 * (Δ : ℝ) ^ 2))) * c := by ring
    _ = (1 / 8 : ℝ) * c := by rw [hcancel]

section EmbeddingStep

variable {n N Δ k m s_sub s_large : ℕ}
variable {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
variable {W : Fin k → Finset (Fin n)} {col : Fin n → Fin k}
variable {F G : SimpleGraph (Fin N)} [DecidableRel F.Adj] [DecidableRel G.Adj]
variable {V : Fin k → Finset (Fin N)}
variable {p d' β_z : ℝ} {ε_seq d_seq : Fin (2 * Δ - 1) → ℝ}

private lemma card_goodCand_ge
    (hΔ : 2 ≤ Δ) (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    (hcol_ne_of_adj : ∀ {u w : Fin n}, H.Adj u w → col u ≠ col w)
    (hV_disj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 8) (hd' : 0 < d') (hd'_le : d' ≤ 1)
    (hβ_z : 0 < β_z) (hβ_z_le : β_z ≤ 1 / (8 * (Δ : ℝ) ^ 2))
    (hε_pos : ∀ t, 0 < ε_seq t) (hε_small : ∀ t, ε_seq t ≤ 1 / (8 * (Δ : ℝ) ^ 2))
    (hd'_bound : ∀ t : Fin (2 * Δ - 1), d' + ε_seq t ≤ d_seq t)
    (h_s_large : (s_large : ℝ) ≤ (d' * p) ^ (Δ - 2) * (m : ℝ))
    (h_s_sub : (s_sub : ℝ) ≤ (d' * p) ^ (Δ - 1) * (m : ℝ))
    (h_one_sided : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
        s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
        G.IsSparseRegular (ε_seq ⟨t, by omega⟩) p A B →
        d_seq ⟨t, by omega⟩ ≤ G.sparseDensity p A B →
        (#(badOneFilter G p d' ε_seq d_seq t ht Z A B) : ℝ) ≤ β_z * (#Z : ℝ))
    (h_two_sided : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
        s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
        G.IsSparseRegular (ε_seq ⟨t, by omega⟩) p A B →
        d_seq ⟨t, by omega⟩ ≤ G.sparseDensity p A B →
        (#(badTwoFilter G p d' ε_seq d_seq t ht Z A B) : ℝ) ≤ β_z * (#Z : ℝ))
    {s : ℕ} (hs_lt : s < k) {ϕ : Fin n → Fin N}
    (hinv : StepInv col W H G V m p d' ε_seq d_seq s ϕ)
    {x : Fin n} (hxW : x ∈ W ⟨s, hs_lt⟩) :
    (1 / 2 : ℝ) * (#(candSet col H G V ϕ s x) : ℝ) ≤
      (#(goodCand col W H G V p d' ε_seq d_seq ϕ s x) : ℝ) := by
  rcases hinv with ⟨_, _, _, hϕ_card, hϕ_reg⟩
  have hdp_nonneg : 0 ≤ d' * p := mul_nonneg hd'.le hp₀.le
  have hdp_le_one : d' * p ≤ 1 := by nlinarith
  have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hx_col : col x = ⟨s, hs_lt⟩ := (hcol_iff x ⟨s, hs_lt⟩).mp hxW
  have hx_val : (col x).val = s := by simpa using congrArg Fin.val hx_col
  have hcol_ne_of_gt : ∀ {u : Fin n}, s < (col u).val → col x ≠ col u :=
    fun hu h ↦ ne_of_lt (hx_val.symm ▸ hu) (congrArg Fin.val h)
  have hne_of_gt : ∀ {u : Fin n}, s < (col u).val → x ≠ u :=
    fun hu heq ↦ hcol_ne_of_gt hu (congrArg col heq)
  have hdisj_cand : ∀ {u w : Fin n}, col u ≠ col w →
      Disjoint (candSet col H G V ϕ s u) (candSet col H G V ϕ s w) := fun hne ↦
    Disjoint.mono (candSet_subset_V ..) (candSet_subset_V ..) (hV_disj hne)
  have hcand_sz : ∀ {s₀ e₀ : ℕ} {u : Fin n},
      (s₀ : ℝ) ≤ (d' * p) ^ e₀ * (m : ℝ) → #(embNbrs col H s u) ≤ e₀ → s ≤ (col u).val →
      s₀ ≤ #(candSet col H G V ϕ s u) := by
    intro s₀ e₀ u hs₀ hemb hu_ge
    have hpow := pow_anti_of_le_one hdp_nonneg hdp_le_one hemb
    have hreal : (s₀ : ℝ) ≤ (#(candSet col H G V ϕ s u) : ℝ) :=
      hs₀.trans ((mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg m)).trans (hϕ_card u hu_ge))
    exact Nat.cast_le.mp hreal
  set cZ : ℝ := (#(candSet col H G V ϕ s x) : ℝ)
  have hcZ_nn : 0 ≤ cZ := Nat.cast_nonneg _
  have hB1 : (#((futNbrs col H s x).biUnion (badDeg col H G V p d' ϕ s x)) : ℝ) ≤
      (1 / 8 : ℝ) * cZ := by
    have hterm : ∀ y ∈ futNbrs col H s x,
        (#(badDeg col H G V p d' ϕ s x y) : ℝ) ≤ (1 / (8 * (Δ : ℝ) ^ 2)) * cZ := by
      intro y hy
      rcases (mem_filter.mp hy).2 with ⟨hxy, hy_gt⟩
      have ht : edgeTouches W H s x y < 2 * Δ - 1 := by
        have hle := edgeTouches_le hΔ hcol_iff hdeg s hxy (by omega) (by omega)
        omega
      obtain ⟨hreg_xy, hdens_xy⟩ := hϕ_reg x y hxy (by omega) (by omega) ht
      have hε_t_small := hε_small ⟨edgeTouches W H s x y, ht⟩
      have hε_t_le_one : ε_seq ⟨edgeTouches W H s x y, ht⟩ ≤ 1 := by
        have hfrac : 1 / (8 * (Δ : ℝ) ^ 2) ≤ (1 : ℝ) := by
          rw [div_le_one (by positivity)]
          nlinarith
        exact hε_t_small.trans hfrac
      have hlt := hreg_xy.card_filter_lt_of_add_le_sparseDensity hp₀ hd'
        (hε_pos _) hε_t_le_one ((hd'_bound _).trans hdens_xy)
      exact hlt.le.trans (mul_le_mul_of_nonneg_right hε_t_small hcZ_nn)
    have hcoef_le : (Δ : ℝ) * (1 / (8 * (Δ : ℝ) ^ 2)) ≤ (1 / 8 : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc
      (#((futNbrs col H s x).biUnion (badDeg col H G V p d' ϕ s x)) : ℝ)
          ≤ ∑ y ∈ futNbrs col H s x, (#(badDeg col H G V p d' ϕ s x y) : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _y ∈ futNbrs col H s x, (1 / (8 * (Δ : ℝ) ^ 2)) * cZ := sum_le_sum hterm
      _ = (#(futNbrs col H s x) : ℝ) * ((1 / (8 * (Δ : ℝ) ^ 2)) * cZ) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * ((1 / (8 * (Δ : ℝ) ^ 2)) * cZ) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (div_nonneg zero_le_one (by positivity)) hcZ_nn)
        exact_mod_cast card_futNbrs_le col hdeg s x
      _ = ((Δ : ℝ) * (1 / (8 * (Δ : ℝ) ^ 2))) * cZ := by ring
      _ ≤ (1 / 8 : ℝ) * cZ := mul_le_mul_of_nonneg_right hcoef_le hcZ_nn
  have hB2 : (#((onePairs col H s x).biUnion
      (badOne col W H G V p d' ε_seq d_seq ϕ s x)) : ℝ) ≤ (1 / 8 : ℝ) * cZ := by
    refine biUnion_beta_le hΔ hβ_z hβ_z_le _ cZ hcZ_nn (card_onePairs_le col hdeg s x) ?_
    rintro ⟨y, w⟩ hp_yw
    have hp_mem := mem_filter.mp hp_yw
    dsimp only at hp_mem
    rcases hp_mem with ⟨hprod, hyw, hw_gt, _⟩
    have hy_in : y ∈ futNbrs col H s x := (mem_product.mp hprod).1
    rcases (mem_filter.mp hy_in).2 with ⟨hxy, hy_gt⟩
    have hsucc_eq : edgeTouches W H (s + 1) y w = edgeTouches W H s y w + 1 :=
      edgeTouches_succ_of_exists W H hs_lt ⟨x, hxW, Or.inl hxy.symm⟩
    have ht : edgeTouches W H s y w + 1 < 2 * Δ - 1 := by
      have hle := edgeTouches_le hΔ hcol_iff hdeg (s + 1) hyw (by omega) (by omega)
      omega
    have hZ_sz := hcand_sz h_s_sub (card_embNbrs_le_sub_one col hdeg s hxy (by omega)) (by omega)
    have hA_sz := hcand_sz h_s_large
      (card_embNbrs_le_sub_two col hdeg s hxy.symm hyw (hne_of_gt hw_gt) (by omega) (by omega))
      (by omega)
    have hB_sz := hcand_sz h_s_sub (card_embNbrs_le_sub_one col hdeg s hyw.symm (by omega))
      (by omega)
    obtain ⟨hreg_yw, hdens_yw⟩ := hϕ_reg y w hyw (by omega) (by omega) (by omega)
    dsimp only [badOne]
    rw [dite_eq_left ht]
    exact h_one_sided (edgeTouches W H s y w) ht (candSet col H G V ϕ s x)
      (candSet col H G V ϕ s y) (candSet col H G V ϕ s w)
      (hdisj_cand (hcol_ne_of_gt hy_gt)) (hdisj_cand (hcol_ne_of_gt hw_gt))
      (hdisj_cand (hcol_ne_of_adj hyw)) hZ_sz hA_sz hB_sz hreg_yw hdens_yw
  have hB3 : (#((twoPairs col H s x).biUnion
      (badTwo col W H G V p d' ε_seq d_seq ϕ s x)) : ℝ) ≤ (1 / 8 : ℝ) * cZ := by
    refine biUnion_beta_le hΔ hβ_z hβ_z_le _ cZ hcZ_nn (card_twoPairs_le col hdeg s x) ?_
    rintro ⟨y, w⟩ hp_yw
    have hp_mem := mem_filter.mp hp_yw
    dsimp only at hp_mem
    rcases hp_mem with ⟨hprod, hyw⟩
    have hy_in : y ∈ futNbrs col H s x := (mem_product.mp hprod).1
    have hw_in : w ∈ futNbrs col H s x := (mem_product.mp hprod).2
    rcases (mem_filter.mp hy_in).2 with ⟨hxy, hy_gt⟩
    rcases (mem_filter.mp hw_in).2 with ⟨hxw, hw_gt⟩
    have hsucc_eq : edgeTouches W H (s + 1) y w = edgeTouches W H s y w + 1 :=
      edgeTouches_succ_of_exists W H hs_lt ⟨x, hxW, Or.inl hxy.symm⟩
    have ht : edgeTouches W H s y w + 1 < 2 * Δ - 1 := by
      have hle := edgeTouches_le hΔ hcol_iff hdeg (s + 1) hyw (by omega) (by omega)
      omega
    have hZ_sz := hcand_sz h_s_large
      (card_embNbrs_le_sub_two col hdeg s hxy hxw (H.ne_of_adj hyw) (by omega) (by omega))
      (by omega)
    have hA_sz := hcand_sz h_s_large
      (card_embNbrs_le_sub_two col hdeg s hxy.symm hyw (hne_of_gt hw_gt) (by omega) (by omega))
      (by omega)
    have hB_sz := hcand_sz h_s_large (card_embNbrs_le_sub_two col hdeg s hxw.symm hyw.symm
      (hne_of_gt hy_gt) (by omega) (by omega)) (by omega)
    obtain ⟨hreg_yw, hdens_yw⟩ := hϕ_reg y w hyw (by omega) (by omega) (by omega)
    dsimp only [badTwo]
    rw [dite_eq_left ht]
    exact h_two_sided (edgeTouches W H s y w) ht (candSet col H G V ϕ s x)
      (candSet col H G V ϕ s y) (candSet col H G V ϕ s w)
      (hdisj_cand (hcol_ne_of_gt hy_gt)) (hdisj_cand (hcol_ne_of_gt hw_gt))
      (hdisj_cand (hcol_ne_of_adj hyw)) hZ_sz hA_sz hB_sz hreg_yw hdens_yw
  set Bad := (futNbrs col H s x).biUnion (badDeg col H G V p d' ϕ s x) ∪
    (onePairs col H s x).biUnion (badOne col W H G V p d' ε_seq d_seq ϕ s x) ∪
    (twoPairs col H s x).biUnion (badTwo col W H G V p d' ε_seq d_seq ϕ s x)
  have hBad_nat : #Bad ≤
      #((futNbrs col H s x).biUnion (badDeg col H G V p d' ϕ s x)) +
      #((onePairs col H s x).biUnion (badOne col W H G V p d' ε_seq d_seq ϕ s x)) +
      #((twoPairs col H s x).biUnion (badTwo col W H G V p d' ε_seq d_seq ϕ s x)) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hBad_real : (#Bad : ℝ) ≤ (3 / 8 : ℝ) * cZ := by
    have hcast : (#Bad : ℝ) ≤
        (#((futNbrs col H s x).biUnion (badDeg col H G V p d' ϕ s x)) : ℝ) +
        (#((onePairs col H s x).biUnion (badOne col W H G V p d' ε_seq d_seq ϕ s x)) : ℝ) +
        (#((twoPairs col H s x).biUnion (badTwo col W H G V p d' ε_seq d_seq ϕ s x)) : ℝ) := by
      exact_mod_cast hBad_nat
    linarith
  have hZ_sub : candSet col H G V ϕ s x ⊆
      goodCand col W H G V p d' ε_seq d_seq ϕ s x ∪ Bad := fun z hz ↦ by
    by_cases hzB : z ∈ Bad
    · exact mem_union_right _ hzB
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hzB⟩)
  have hZ_nat : #(candSet col H G V ϕ s x) ≤
      #(goodCand col W H G V p d' ε_seq d_seq ϕ s x) + #Bad :=
    (card_le_card hZ_sub).trans (card_union_le _ _)
  have hZ_real : cZ ≤ (#(goodCand col W H G V p d' ε_seq d_seq ϕ s x) : ℝ) + (#Bad : ℝ) := by
    dsimp only [cZ]
    exact_mod_cast hZ_nat
  linarith

private lemma hall_cond_goodCand
    (hΔ : 2 ≤ Δ) (hn : 1 ≤ n) (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    (hGF : G ≤ F) (hV_disj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 8) (hd' : 0 < d') (hd'_le : d' ≤ 1)
    (h_m_large : 16 * (Δ : ℝ) ^ 2 * (n : ℝ) ≤ d' ^ Δ * (m : ℝ))
    (h_log_scale : 16 * (Δ : ℝ) ^ 2 ≤ (d' * p) ^ Δ * (m : ℝ))
    (h_tuple_exp : ∀ j : ℕ, 1 ≤ j → j ≤ Δ → ∀ k_j : ℕ, 1 ≤ k_j →
      ∀ T : Fin k_j → Finset (Fin N),
        (Pairwise fun a b ↦ Disjoint (T a) (T b)) → (∀ a : Fin k_j, #(T a) = j) →
        ∀ U : Finset (Fin N), (∀ a : Fin k_j, Disjoint (T a) U) →
          #U ≤ n → #U ≤ Δ * k_j →
          (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, F.Adj w v) : ℝ) ≤
            4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j)
    {s : ℕ} (hs_lt : s < k) {ϕ : Fin n → Fin N}
    (hinv : StepInv col W H G V m p d' ε_seq d_seq s ϕ)
    (hgood_card : ∀ x ∈ W ⟨s, hs_lt⟩,
      (1 / 2 : ℝ) * (#(candSet col H G V ϕ s x) : ℝ) ≤
        (#(goodCand col W H G V p d' ε_seq d_seq ϕ s x) : ℝ))
    {I : Finset (Fin n)} (hIW : I ⊆ W ⟨s, hs_lt⟩) :
    #I ≤ #(I.biUnion (goodCand col W H G V p d' ε_seq d_seq ϕ s)) := by
  rcases hinv with ⟨hϕ_mem, hϕ_inj, _, hϕ_card, _⟩
  have hdp_nonneg : 0 ≤ d' * p := mul_nonneg hd'.le hp₀.le
  have hdp_le_one : d' * p ≤ 1 := by nlinarith
  have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ_sq : (4 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set L := goodCand col W H G V p d' ε_seq d_seq ϕ s
  have hgood_pos : ∀ x ∈ W ⟨s, hs_lt⟩, 1 ≤ #(L x) := by
    intro x hxW
    have hx_col : col x = ⟨s, hs_lt⟩ := (hcol_iff x ⟨s, hs_lt⟩).mp hxW
    have hx_val : (col x).val = s := by simpa using congrArg Fin.val hx_col
    have hemb_x := card_embNbrs_le col hdeg s x
    have hpow := pow_anti_of_le_one hdp_nonneg hdp_le_one hemb_x
    have hcand_ge : 16 * (Δ : ℝ) ^ 2 ≤ (#(candSet col H G V ϕ s x) : ℝ) :=
      h_log_scale.trans ((mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg m)).trans
        (hϕ_card x (by omega)))
    have hgood_ge := hgood_card x hxW
    have hreal : (1 : ℝ) ≤ (#(L x) : ℝ) := by linarith
    exact_mod_cast hreal
  by_contra! hlt
  set U := I.biUnion L
  have hI_le_n : #I ≤ n := by simpa using card_le_univ I
  have hI_ge_two : 2 ≤ #I := by
    by_cases hI0 : #I = 0
    · omega
    · by_cases hI1 : #I = 1
      · obtain ⟨x, hxI⟩ := card_eq_one.mp hI1
        have hx_pos := hgood_pos x (hIW (hxI ▸ mem_singleton_self x))
        have hle_U : #(L x) ≤ #U :=
          card_le_card (subset_biUnion_of_mem L (hxI ▸ mem_singleton_self x))
        omega
      · omega
  have hU_le_n : #U ≤ n := by omega
  have hemb_pos : ∀ x ∈ I, 1 ≤ #(embNbrs col H s x) := by
    intro x hxI
    by_contra! hzero
    have hemb0 : #(embNbrs col H s x) = 0 := by omega
    have hx_col : col x = ⟨s, hs_lt⟩ := (hcol_iff x ⟨s, hs_lt⟩).mp (hIW hxI)
    have hx_val : (col x).val = s := by simpa using congrArg Fin.val hx_col
    have hcand0 : (m : ℝ) ≤ (#(candSet col H G V ϕ s x) : ℝ) := by
      have hc := hϕ_card x (by omega)
      rwa [hemb0, pow_zero, one_mul] at hc
    have hd'Δ_le : d' ^ Δ ≤ 1 := by simpa using pow_anti_of_le_one hd'.le hd'_le (Nat.zero_le Δ)
    have hm_ge : 16 * (Δ : ℝ) ^ 2 * (n : ℝ) ≤ (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hm_ge64 : 64 * (n : ℝ) ≤ (m : ℝ) := by nlinarith
    have hgood_x := hgood_card x (hIW hxI)
    have hsub_U : (#(L x) : ℝ) ≤ (#U : ℝ) := by
      exact_mod_cast card_le_card (subset_biUnion_of_mem L hxI)
    have hU_lt_n : (#U : ℝ) < (n : ℝ) := by
      have hUn : #U < n := by omega
      exact_mod_cast hUn
    linarith
  let fib : ℕ → Finset (Fin n) := fun j ↦ I.filter fun x ↦ #(embNbrs col H s x) = j
  have hI_part : I = (Finset.Icc 1 Δ).biUnion fib := by
    ext x
    simp only [fib, mem_biUnion, mem_Icc, mem_filter]
    constructor
    · intro hxI
      exact ⟨#(embNbrs col H s x), ⟨hemb_pos x hxI, card_embNbrs_le col hdeg s x⟩, hxI, rfl⟩
    · rintro ⟨_, _, hxI, _⟩
      exact hxI
  have hfib_disj : Set.PairwiseDisjoint (Finset.Icc 1 Δ : Set ℕ) fib := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  have hsum_fib : ∑ j ∈ Finset.Icc 1 Δ, #(fib j) = #I := by
    conv_rhs => rw [hI_part]
    exact (card_biUnion hfib_disj).symm
  have hex_j : ∃ j ∈ Finset.Icc 1 Δ, #I ≤ Δ * #(fib j) := by
    by_contra! hall_lt
    have hIcc_ne : (Finset.Icc 1 Δ).Nonempty := nonempty_Icc.mpr (by omega)
    have hcard_Icc : #(Finset.Icc 1 Δ) = Δ := by
      rw [Nat.card_Icc]
      omega
    have hsum_lt : ∑ j ∈ Finset.Icc 1 Δ, Δ * #(fib j) < ∑ _j ∈ Finset.Icc 1 Δ, #I :=
      sum_lt_sum_of_nonempty hIcc_ne hall_lt
    rw [← mul_sum, hsum_fib, sum_const, hcard_Icc, smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hex_j with ⟨j, hjIcc, hI_le_Δfib⟩
  rcases mem_Icc.mp hjIcc with ⟨hj1, hjΔ⟩
  set k_j := #(fib j)
  have hkj1 : 1 ≤ k_j := by
    by_contra! hkj0
    have hk0 : k_j = 0 := by omega
    rw [hk0, mul_zero] at hI_le_Δfib
    omega
  let e : Fin k_j ≃ ↥(fib j) := (Fintype.equivFinOfCardEq (Fintype.card_coe (fib j))).symm
  let T : Fin k_j → Finset (Fin N) := fun idx ↦ (embNbrs col H s (e idx).val).image ϕ
  have hT_disj : Pairwise fun α β ↦ Disjoint (T α) (T β) := by
    intro α β hne
    rw [Finset.disjoint_left]
    intro w hwα hwβ
    rcases mem_image.mp hwα with ⟨q₁, hq₁, rfl⟩
    rcases mem_image.mp hwβ with ⟨q₂, hq₂, hϕ_eq⟩
    rcases (mem_filter.mp hq₁).2 with ⟨hx₁q₁, hq₁_lt⟩
    rcases (mem_filter.mp hq₂).2 with ⟨hx₂q₂, hq₂_lt⟩
    have hq_eq : q₁ = q₂ := hϕ_inj q₁ q₂ hq₁_lt hq₂_lt hϕ_eq.symm
    rw [← hq_eq] at hx₂q₂
    have hx₁W : (e α).val ∈ W ⟨s, hs_lt⟩ := hIW (mem_filter.mp (e α).property).1
    have hx₂W : (e β).val ∈ W ⟨s, hs_lt⟩ := hIW (mem_filter.mp (e β).property).1
    have hx_ne : (e α).val ≠ (e β).val := fun hval ↦ hne (e.injective (Subtype.ext hval))
    exact hW_noCommon ⟨s, hs_lt⟩ (e α).val hx₁W (e β).val hx₂W hx_ne q₁ ⟨hx₁q₁, hx₂q₂⟩
  have hT_card : ∀ α : Fin k_j, #(T α) = j := by
    intro α
    have hinj_on : Set.InjOn ϕ (embNbrs col H s (e α).val) := fun q₁ hq₁ q₂ hq₂ hϕ_eq ↦
      hϕ_inj q₁ q₂ (mem_filter.mp hq₁).2.2 (mem_filter.mp hq₂).2.2 hϕ_eq
    rw [card_image_of_injOn hinj_on]
    exact (mem_filter.mp (e α).property).2
  have hU_sub_Va : U ⊆ V ⟨s, hs_lt⟩ := by
    intro v hvU
    rcases mem_biUnion.mp hvU with ⟨x, hxI, hvgood⟩
    have hx_col : col x = ⟨s, hs_lt⟩ := (hcol_iff x ⟨s, hs_lt⟩).mp (hIW hxI)
    exact hx_col ▸ candSet_subset_V col H G V ϕ s x (sdiff_subset hvgood)
  have hTU_disj : ∀ α : Fin k_j, Disjoint (T α) U := by
    intro α
    rw [Finset.disjoint_left]
    intro w hwT hwU
    rcases mem_image.mp hwT with ⟨q, hq, rfl⟩
    have hq_lt : (col q).val < s := (mem_filter.mp hq).2.2
    have hqV : ϕ q ∈ V (col q) := hϕ_mem q hq_lt
    have hwVa : ϕ q ∈ V ⟨s, hs_lt⟩ := hU_sub_Va hwU
    have hne_qa : col q ≠ ⟨s, hs_lt⟩ := fun heq ↦ ne_of_lt hq_lt (congrArg Fin.val heq)
    exact Finset.disjoint_left.mp (hV_disj hne_qa) hqV hwVa
  have hupper := h_tuple_exp j hj1 hjΔ k_j hkj1 T hT_disj hT_card U hTU_disj hU_le_n (by omega)
  have hlower_each : ∀ α : Fin k_j,
      8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j ≤
        (#(U.filter fun v ↦ ∀ w ∈ T α, F.Adj w v) : ℝ) := by
    intro α
    set x := (e α).val
    have hx_fib : x ∈ fib j := (e α).property
    have hxI : x ∈ I := (mem_filter.mp hx_fib).1
    have hxW : x ∈ W ⟨s, hs_lt⟩ := hIW hxI
    have hx_col : col x = ⟨s, hs_lt⟩ := (hcol_iff x ⟨s, hs_lt⟩).mp hxW
    have hx_val : (col x).val = s := by simpa using congrArg Fin.val hx_col
    have hemb_j : #(embNbrs col H s x) = j := (mem_filter.mp hx_fib).2
    have hgood_sub : L x ⊆ U.filter fun v ↦ ∀ w ∈ T α, F.Adj w v := by
      intro v hv
      refine mem_filter.mpr ⟨subset_biUnion_of_mem L hxI hv, fun w hw ↦ ?_⟩
      rcases mem_image.mp hw with ⟨q, hq, rfl⟩
      exact hGF ((mem_filter.mp (sdiff_subset hv)).2 q hq)
    have hcard_le : (#(L x) : ℝ) ≤ (#(U.filter fun v ↦ ∀ w ∈ T α, F.Adj w v) : ℝ) := by
      exact_mod_cast card_le_card hgood_sub
    have hcand_x : (d' * p) ^ j * (m : ℝ) ≤ (#(candSet col H G V ϕ s x) : ℝ) := by
      simpa only [hemb_j] using hϕ_card x (by omega)
    have hd'_pow : d' ^ Δ ≤ d' ^ j := pow_anti_of_le_one hd'.le hd'_le hjΔ
    have hd'm : 16 * (Δ : ℝ) ^ 2 * (n : ℝ) ≤ d' ^ j * (m : ℝ) :=
      h_m_large.trans (mul_le_mul_of_nonneg_right hd'_pow (Nat.cast_nonneg m))
    have hpj_pos : 0 < p ^ j := pow_pos hp₀ j
    calc
      8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j
          = (1 / 2 : ℝ) * (16 * (Δ : ℝ) ^ 2 * (n : ℝ)) * p ^ j := by ring
      _ ≤ (1 / 2 : ℝ) * (d' ^ j * (m : ℝ)) * p ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ hpj_pos.le
        exact mul_le_mul_of_nonneg_left hd'm (by norm_num)
      _ = (1 / 2 : ℝ) * ((d' * p) ^ j * (m : ℝ)) := by
        rw [mul_pow]
        ring
      _ ≤ (1 / 2 : ℝ) * (#(candSet col H G V ϕ s x) : ℝ) :=
        mul_le_mul_of_nonneg_left hcand_x (by norm_num)
      _ ≤ (#(L x) : ℝ) := hgood_card x hxW
      _ ≤ (#(U.filter fun v ↦ ∀ w ∈ T α, F.Adj w v) : ℝ) := hcard_le
  have hsum_lower : (k_j : ℝ) * (8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j) ≤
      ∑ α : Fin k_j, (#(U.filter fun v ↦ ∀ w ∈ T α, F.Adj w v) : ℝ) := by
    calc
      (k_j : ℝ) * (8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j)
          = ∑ _α : Fin k_j, 8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin k_j, (#(U.filter fun v ↦ ∀ w ∈ T α, F.Adj w v) : ℝ) :=
        sum_le_sum fun α _ ↦ hlower_each α
  have hpj_pos : 0 < p ^ j := pow_pos hp₀ j
  have hkj_real : (1 : ℝ) ≤ (k_j : ℝ) := by exact_mod_cast hkj1
  have hstrict : 4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j <
      (k_j : ℝ) * (8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j) := by
    have hcoef : 4 * (Δ : ℝ) < 8 * (Δ : ℝ) ^ 2 := by nlinarith
    have hpos_fac : 0 < (k_j : ℝ) * (n : ℝ) * p ^ j :=
      mul_pos (mul_pos (by linarith) (by linarith)) hpj_pos
    calc
      4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j
          = (4 * (Δ : ℝ)) * ((k_j : ℝ) * (n : ℝ) * p ^ j) := by ring
      _ < (8 * (Δ : ℝ) ^ 2) * ((k_j : ℝ) * (n : ℝ) * p ^ j) :=
        mul_lt_mul_of_pos_right hcoef hpos_fac
      _ = (k_j : ℝ) * (8 * (Δ : ℝ) ^ 2 * (n : ℝ) * p ^ j) := by ring
  linarith

private lemma stepInv_succ
    (hcol_iff : ∀ u a, u ∈ W a ↔ col u = a)
    (hW_indep : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, ¬ H.Adj x y)
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    (hW_noBridge : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z₁ z₂ : Fin n, H.Adj x z₁ → H.Adj y z₂ → ¬ H.Adj z₁ z₂)
    (hV_disj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hp₀ : 0 < p) (hd' : 0 < d')
    (hd_step : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      d_seq ⟨t + 1, ht⟩ ≤ d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩)
    {s : ℕ} (hs_lt : s < k) {ϕ : Fin n → Fin N}
    (hinv : StepInv col W H G V m p d' ε_seq d_seq s ϕ)
    (hHall_sub : ∀ I ⊆ W ⟨s, hs_lt⟩,
      #I ≤ #(I.biUnion (goodCand col W H G V p d' ε_seq d_seq ϕ s))) :
    ∃ ϕ' : Fin n → Fin N, StepInv col W H G V m p d' ε_seq d_seq (s + 1) ϕ' := by
  rcases hinv with ⟨hϕ_mem, hϕ_inj, hϕ_hom, hϕ_card, hϕ_reg⟩
  have hdp_nonneg : 0 ≤ d' * p := mul_nonneg hd'.le hp₀.le
  set L := goodCand col W H G V p d' ε_seq d_seq ϕ s
  have hHall_subtype : ∀ S : Finset ↥(W ⟨s, hs_lt⟩), #S ≤ #(S.biUnion fun x ↦ L x.val) := by
    intro S
    set I := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hIW : I ⊆ W ⟨s, hs_lt⟩ := by
      intro x hx
      rcases mem_map.mp hx with ⟨x_sub, _, rfl⟩
      exact x_sub.property
    have hbiU : I.biUnion L = S.biUnion fun x ↦ L x.val := by
      ext v
      simp [I]
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, ← hbiU]
    exact hHall_sub I hIW
  obtain ⟨f_a, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun x : ↥(W ⟨s, hs_lt⟩) ↦ L x.val)).mp hHall_subtype
  let ϕ' : Fin n → Fin N := fun u ↦ if hu : u ∈ W ⟨s, hs_lt⟩ then f_a ⟨u, hu⟩ else ϕ u
  have hcol_ne_s : ∀ {q : Fin n}, (col q).val < s → col q ≠ ⟨s, hs_lt⟩ :=
    fun hq h ↦ ne_of_lt hq (congrArg Fin.val h)
  have hagree : ∀ q : Fin n, (col q).val < s → ϕ' q = ϕ q := fun q hq_lt ↦
    dite_eq_right fun hqW ↦ hcol_ne_s hq_lt ((hcol_iff q ⟨s, hs_lt⟩).mp hqW)
  have hf_cand : ∀ x (hx : x ∈ W ⟨s, hs_lt⟩), ϕ' x ∈ candSet col H G V ϕ s x := by
    intro x hx
    have hfx : ϕ' x = f_a ⟨x, hx⟩ := dite_eq_left hx
    rw [hfx]
    exact sdiff_subset (hf_mem ⟨x, hx⟩)
  have hf_deg : ∀ x (hx : x ∈ W ⟨s, hs_lt⟩) {y : Fin n}, H.Adj x y → s < (col y).val →
      d' * p * (#(candSet col H G V ϕ s y) : ℝ) ≤
        (#((candSet col H G V ϕ s y).filter (G.Adj (ϕ' x) ·)) : ℝ) := by
    intro x hx y hxy hy_gt
    have hfx_good : ϕ' x ∈ L x := by
      rw [show ϕ' x = f_a ⟨x, hx⟩ from dite_eq_left hx]
      exact hf_mem ⟨x, hx⟩
    rcases mem_sdiff.mp hfx_good with ⟨hfx_cand, hnot_bad⟩
    have hy_fut : y ∈ futNbrs col H s x := mem_filter.mpr ⟨mem_univ y, hxy, hy_gt⟩
    have hnot_deg : ϕ' x ∉ badDeg col H G V p d' ϕ s x y := fun hmem ↦
      hnot_bad (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨y, hy_fut, hmem⟩)))
    by_contra! hlt
    exact hnot_deg (mem_filter.mpr ⟨hfx_cand, hlt⟩)
  refine ⟨ϕ', ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu_lt
    by_cases hus : (col u).val = s
    · have huW : u ∈ W ⟨s, hs_lt⟩ := (hcol_iff u ⟨s, hs_lt⟩).mpr (Fin.ext hus)
      exact candSet_subset_V col H G V ϕ s u (hf_cand u huW)
    · rw [hagree u (by omega)]
      exact hϕ_mem u (by omega)
  · intro u v hu_lt hv_lt heq
    by_cases hus : (col u).val = s
    · have hu_col : col u = ⟨s, hs_lt⟩ := Fin.ext hus
      have huW : u ∈ W ⟨s, hs_lt⟩ := (hcol_iff u ⟨s, hs_lt⟩).mpr hu_col
      by_cases hvs : (col v).val = s
      · have hvW : v ∈ W ⟨s, hs_lt⟩ := (hcol_iff v ⟨s, hs_lt⟩).mpr (Fin.ext hvs)
        rw [show ϕ' u = f_a ⟨u, huW⟩ from dite_eq_left huW,
          show ϕ' v = f_a ⟨v, hvW⟩ from dite_eq_left hvW] at heq
        exact congrArg Subtype.val (hf_inj heq)
      · exfalso
        have hv_lt_s : (col v).val < s := by omega
        rw [hagree v hv_lt_s] at heq
        have huVa : ϕ' u ∈ V ⟨s, hs_lt⟩ :=
          hu_col ▸ candSet_subset_V col H G V ϕ s u (hf_cand u huW)
        have hvVv : ϕ' u ∈ V (col v) := heq ▸ hϕ_mem v hv_lt_s
        exact Finset.disjoint_left.mp (hV_disj (hcol_ne_s hv_lt_s).symm) huVa hvVv
    · have hu_lt_s : (col u).val < s := by omega
      by_cases hvs : (col v).val = s
      · exfalso
        have hv_col : col v = ⟨s, hs_lt⟩ := Fin.ext hvs
        have hvW : v ∈ W ⟨s, hs_lt⟩ := (hcol_iff v ⟨s, hs_lt⟩).mpr hv_col
        rw [hagree u hu_lt_s] at heq
        have hvVa : ϕ u ∈ V ⟨s, hs_lt⟩ :=
          heq ▸ hv_col ▸ candSet_subset_V col H G V ϕ s v (hf_cand v hvW)
        have huVu : ϕ u ∈ V (col u) := hϕ_mem u hu_lt_s
        exact Finset.disjoint_left.mp (hV_disj (hcol_ne_s hu_lt_s)) huVu hvVa
      · have hv_lt_s : (col v).val < s := by omega
        rw [hagree u hu_lt_s, hagree v hv_lt_s] at heq
        exact hϕ_inj u v hu_lt_s hv_lt_s heq
  · intro u v hu_lt hv_lt huv
    by_cases hus : (col u).val = s
    · have huW : u ∈ W ⟨s, hs_lt⟩ := (hcol_iff u ⟨s, hs_lt⟩).mpr (Fin.ext hus)
      by_cases hvs : (col v).val = s
      · have hvW : v ∈ W ⟨s, hs_lt⟩ := (hcol_iff v ⟨s, hs_lt⟩).mpr (Fin.ext hvs)
        exact absurd huv (hW_indep ⟨s, hs_lt⟩ u huW v hvW)
      · have hv_lt_s : (col v).val < s := by omega
        rw [hagree v hv_lt_s]
        have hv_emb : v ∈ embNbrs col H s u := mem_filter.mpr ⟨mem_univ v, huv, hv_lt_s⟩
        exact ((mem_filter.mp (hf_cand u huW)).2 v hv_emb).symm
    · have hu_lt_s : (col u).val < s := by omega
      by_cases hvs : (col v).val = s
      · have hvW : v ∈ W ⟨s, hs_lt⟩ := (hcol_iff v ⟨s, hs_lt⟩).mpr (Fin.ext hvs)
        rw [hagree u hu_lt_s]
        have hu_emb : u ∈ embNbrs col H s v := mem_filter.mpr ⟨mem_univ u, huv.symm, hu_lt_s⟩
        exact (mem_filter.mp (hf_cand v hvW)).2 u hu_emb
      · have hv_lt_s : (col v).val < s := by omega
        rw [hagree u hu_lt_s, hagree v hv_lt_s]
        exact hϕ_hom u v hu_lt_s hv_lt_s huv
  · intro y hy_ge
    by_cases hex : ∃ x ∈ W ⟨s, hs_lt⟩, H.Adj y x
    · rcases hex with ⟨x, hxW, hyx⟩
      rw [(embNbrs_succ_of_adj hcol_iff hW_noCommon hs_lt hxW hyx).2,
        candSet_succ_of_adj hcol_iff hW_noCommon V hs_lt hagree hxW hyx]
      have hdeg_xy := hf_deg x hxW hyx.symm (by omega)
      calc
        (d' * p) ^ (#(embNbrs col H s y) + 1) * (m : ℝ)
            = d' * p * ((d' * p) ^ #(embNbrs col H s y) * (m : ℝ)) := by
          rw [pow_succ']
          ring
        _ ≤ d' * p * (#(candSet col H G V ϕ s y) : ℝ) :=
          mul_le_mul_of_nonneg_left (hϕ_card y (by omega)) hdp_nonneg
        _ ≤ (#((candSet col H G V ϕ s y).filter (G.Adj (ϕ' x) ·)) : ℝ) := hdeg_xy
    · rw [embNbrs_succ_of_not_exists hcol_iff hs_lt hex,
        candSet_succ_of_not_exists hcol_iff V hs_lt hagree hex]
      exact hϕ_card y (by omega)
  · intro y w hyw hy_ge hw_ge ht_succ
    by_cases hex : ∃ x ∈ W ⟨s, hs_lt⟩, H.Adj y x ∨ H.Adj w x
    · rcases hex with ⟨x, hxW, hadj_yw⟩
      have htouch_succ : edgeTouches W H (s + 1) y w = edgeTouches W H s y w + 1 :=
        edgeTouches_succ_of_exists W H hs_lt ⟨x, hxW, hadj_yw⟩
      have ht : edgeTouches W H s y w + 1 < 2 * Δ - 1 := htouch_succ ▸ ht_succ
      have hfin_eq : (⟨edgeTouches W H (s + 1) y w, ht_succ⟩ : Fin (2 * Δ - 1)) =
          ⟨edgeTouches W H s y w + 1, ht⟩ := Fin.ext htouch_succ
      rw [hfin_eq]
      have hfx_good : ϕ' x ∈ L x := by
        rw [show ϕ' x = f_a ⟨x, hxW⟩ from dite_eq_left hxW]
        exact hf_mem ⟨x, hxW⟩
      rcases mem_sdiff.mp hfx_good with ⟨hfx_cand, hnot_bad⟩
      have hone_keep : ∀ {u₁ u₂ : Fin n}, H.Adj u₁ u₂ → H.Adj x u₁ → ¬ H.Adj x u₂ →
          s < (col u₁).val → s < (col u₂).val →
          ∀ ht₁ : edgeTouches W H s u₁ u₂ + 1 < 2 * Δ - 1,
            G.IsSparseRegular (ε_seq ⟨edgeTouches W H s u₁ u₂ + 1, ht₁⟩) p
              ((candSet col H G V ϕ s u₁).filter (G.Adj (ϕ' x) ·))
              (candSet col H G V ϕ s u₂) ∧
            d_seq ⟨edgeTouches W H s u₁ u₂ + 1, ht₁⟩ ≤
              G.sparseDensity p
                ((candSet col H G V ϕ s u₁).filter (G.Adj (ϕ' x) ·))
                (candSet col H G V ϕ s u₂) := by
        intro u₁ u₂ hu₁₂ hxu₁ hnxu₂ hu₁_gt hu₂_gt ht₁
        have hu₁_fut : u₁ ∈ futNbrs col H s x := mem_filter.mpr ⟨mem_univ u₁, hxu₁, hu₁_gt⟩
        have hp_one : (u₁, u₂) ∈ onePairs col H s x :=
          mem_filter.mpr ⟨mem_product.mpr ⟨hu₁_fut, mem_univ u₂⟩, hu₁₂, hu₂_gt, hnxu₂⟩
        have hnot_one : ϕ' x ∉ badOne col W H G V p d' ε_seq d_seq ϕ s x (u₁, u₂) := fun hmem ↦
          hnot_bad (mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨(u₁, u₂), hp_one, hmem⟩)))
        dsimp only [badOne] at hnot_one
        rw [dite_eq_left ht₁] at hnot_one
        have hdeg_u₁ := hf_deg x hxW hxu₁ hu₁_gt
        have hgood_pair : G.IsSparseRegular
              (ε_seq ⟨edgeTouches W H s u₁ u₂ + 1, ht₁⟩) p
              ((candSet col H G V ϕ s u₁).filter (G.Adj (ϕ' x) ·))
              (candSet col H G V ϕ s u₂) ∧
            d_seq ⟨edgeTouches W H s u₁ u₂, by omega⟩ -
              ε_seq ⟨edgeTouches W H s u₁ u₂ + 1, ht₁⟩ ≤
                G.sparseDensity p
                  ((candSet col H G V ϕ s u₁).filter (G.Adj (ϕ' x) ·))
                  (candSet col H G V ϕ s u₂) := by
          by_contra hneg
          exact hnot_one (mem_filter.mpr ⟨hfx_cand, hdeg_u₁, hneg⟩)
        exact ⟨hgood_pair.1, (hd_step _ ht₁).trans hgood_pair.2⟩
      by_cases hxy : H.Adj x y
      · by_cases hxw : H.Adj x w
        · rw [candSet_succ_of_adj hcol_iff hW_noCommon V hs_lt hagree hxW hxy.symm,
            candSet_succ_of_adj hcol_iff hW_noCommon V hs_lt hagree hxW hxw.symm]
          have hy_fut : y ∈ futNbrs col H s x := mem_filter.mpr ⟨mem_univ y, hxy, by omega⟩
          have hw_fut : w ∈ futNbrs col H s x := mem_filter.mpr ⟨mem_univ w, hxw, by omega⟩
          have hyw_two : (y, w) ∈ twoPairs col H s x :=
            mem_filter.mpr ⟨mem_product.mpr ⟨hy_fut, hw_fut⟩, hyw⟩
          have hnot_two : ϕ' x ∉ badTwo col W H G V p d' ε_seq d_seq ϕ s x (y, w) := fun hmem ↦
            hnot_bad (mem_union_right _ (mem_biUnion.mpr ⟨(y, w), hyw_two, hmem⟩))
          dsimp only [badTwo] at hnot_two
          rw [dite_eq_left ht] at hnot_two
          have hgood_pair : G.IsSparseRegular
                (ε_seq ⟨edgeTouches W H s y w + 1, ht⟩) p
                ((candSet col H G V ϕ s y).filter (G.Adj (ϕ' x) ·))
                ((candSet col H G V ϕ s w).filter (G.Adj (ϕ' x) ·)) ∧
              d_seq ⟨edgeTouches W H s y w, by omega⟩ -
                ε_seq ⟨edgeTouches W H s y w + 1, ht⟩ ≤
                  G.sparseDensity p
                    ((candSet col H G V ϕ s y).filter (G.Adj (ϕ' x) ·))
                    ((candSet col H G V ϕ s w).filter (G.Adj (ϕ' x) ·)) := by
            by_contra hneg
            exact hnot_two (mem_filter.mpr ⟨hfx_cand, hf_deg x hxW hxy (by omega),
              hf_deg x hxW hxw (by omega), hneg⟩)
          exact ⟨hgood_pair.1, (hd_step _ ht).trans hgood_pair.2⟩
        · have hno_w : ¬ ∃ x' ∈ W ⟨s, hs_lt⟩, H.Adj w x' := fun ⟨x', hx'W, hwx'⟩ ↦
            hxw ((eq_of_mem_W_adj_or_adj hW_noCommon hW_noBridge hyw hxW hx'W
              (Or.inl hxy.symm) (Or.inr hwx')) ▸ hwx'.symm)
          rw [candSet_succ_of_adj hcol_iff hW_noCommon V hs_lt hagree hxW hxy.symm,
            candSet_succ_of_not_exists hcol_iff V hs_lt hagree hno_w]
          exact hone_keep hyw hxy hxw (by omega) (by omega) ht
      · have hxw : H.Adj x w := hadj_yw.elim (fun hyx ↦ absurd hyx.symm hxy) fun hwx ↦ hwx.symm
        have hno_y : ¬ ∃ x' ∈ W ⟨s, hs_lt⟩, H.Adj y x' := fun ⟨x', hx'W, hyx'⟩ ↦
          hxy ((eq_of_mem_W_adj_or_adj hW_noCommon hW_noBridge hyw hxW hx'W
            (Or.inr hxw.symm) (Or.inl hyx')) ▸ hyx'.symm)
        rw [candSet_succ_of_not_exists hcol_iff V hs_lt hagree hno_y,
          candSet_succ_of_adj hcol_iff hW_noCommon V hs_lt hagree hxW hxw.symm]
        have htsym : edgeTouches W H s w y = edgeTouches W H s y w := edgeTouches_symm W H s w y
        have ht_wy : edgeTouches W H s w y + 1 < 2 * Δ - 1 := htsym ▸ ht
        have hgood_wy := hone_keep hyw.symm hxw hxy (by omega) (by omega) ht_wy
        have hfin_sym : (⟨edgeTouches W H s w y + 1, ht_wy⟩ : Fin (2 * Δ - 1)) =
            ⟨edgeTouches W H s y w + 1, ht⟩ := Fin.ext (congrArg (· + 1) htsym)
        rw [hfin_sym] at hgood_wy
        rw [G.sparseDensity_comm]
        exact ⟨hgood_wy.1.symm, hgood_wy.2⟩
    · have hno_y : ¬ ∃ x ∈ W ⟨s, hs_lt⟩, H.Adj y x :=
        fun ⟨x, hxW, hyx⟩ ↦ hex ⟨x, hxW, Or.inl hyx⟩
      have hno_w : ¬ ∃ x ∈ W ⟨s, hs_lt⟩, H.Adj w x :=
        fun ⟨x, hxW, hwx⟩ ↦ hex ⟨x, hxW, Or.inr hwx⟩
      rw [candSet_succ_of_not_exists hcol_iff V hs_lt hagree hno_y,
        candSet_succ_of_not_exists hcol_iff V hs_lt hagree hno_w]
      have htouch_eq : edgeTouches W H (s + 1) y w = edgeTouches W H s y w :=
        edgeTouches_succ_of_not_exists W H hs_lt hex
      have ht : edgeTouches W H s y w < 2 * Δ - 1 := htouch_eq ▸ ht_succ
      have hfin_eq : (⟨edgeTouches W H (s + 1) y w, ht_succ⟩ : Fin (2 * Δ - 1)) =
          ⟨edgeTouches W H s y w, ht⟩ := Fin.ext htouch_eq
      rw [hfin_eq]
      exact hϕ_reg y w hyw (by omega) (by omega) ht

end EmbeddingStep

/-- Sequential class-by-class Hall embedding theorem for bounded-degree graphs with a
distance-three independent-set vertex partition into a sparse-regular clique. -/
theorem exists_copy_of_sparseRegular_clique
    {n N Δ k m s_sub s_large : ℕ}
    (hΔ : 2 ≤ Δ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {H : SimpleGraph (Fin n)} (hdeg : ∀ u : Fin n, (H.neighborSet u).ncard ≤ Δ)
    {W : Fin k → Finset (Fin n)}
    (hW_disj : Pairwise fun a b ↦ Disjoint (W a) (W b))
    (hW_cov : Finset.univ.biUnion W = Finset.univ)
    (hW_indep : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, ¬ H.Adj x y)
    (hW_noCommon : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z))
    (hW_noBridge : ∀ a : Fin k, ∀ x ∈ W a, ∀ y ∈ W a, x ≠ y →
      ∀ z₁ z₂ : Fin n, H.Adj x z₁ → H.Adj y z₂ → ¬ H.Adj z₁ z₂)
    {F G : SimpleGraph (Fin N)} [DecidableRel F.Adj] [DecidableRel G.Adj] (hGF : G ≤ F)
    {V : Fin k → Finset (Fin N)}
    (hV_disj : Pairwise fun a b ↦ Disjoint (V a) (V b))
    (hV_card : ∀ a : Fin k, #(V a) = m)
    {p d' β_z : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 8)
    (hd' : 0 < d') (hd'_le : d' ≤ 1)
    (hβ_z : 0 < β_z) (hβ_z_le : β_z ≤ 1 / (8 * (Δ : ℝ) ^ 2))
    {ε_seq d_seq : Fin (2 * Δ - 1) → ℝ}
    (hε_pos : ∀ t, 0 < ε_seq t)
    (hε_small : ∀ t, ε_seq t ≤ 1 / (8 * (Δ : ℝ) ^ 2))
    (hd_step : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      d_seq ⟨t + 1, ht⟩ ≤ d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩)
    (hd'_bound : ∀ t : Fin (2 * Δ - 1), d' + ε_seq t ≤ d_seq t)
    (h_s_large : (s_large : ℝ) ≤ (d' * p) ^ (Δ - 2) * (m : ℝ))
    (h_s_sub : (s_sub : ℝ) ≤ (d' * p) ^ (Δ - 1) * (m : ℝ))
    (h_m_large : 16 * (Δ : ℝ) ^ 2 * (n : ℝ) ≤ d' ^ Δ * (m : ℝ))
    (h_log_scale : 16 * (Δ : ℝ) ^ 2 ≤ (d' * p) ^ Δ * (m : ℝ))
    (h_init_reg : ∀ a b : Fin k, a ≠ b →
      G.IsSparseRegular (ε_seq ⟨0, by omega⟩) p (V a) (V b) ∧
      d_seq ⟨0, by omega⟩ ≤ G.sparseDensity p (V a) (V b))
    (h_tuple_exp : ∀ j : ℕ, 1 ≤ j → j ≤ Δ → ∀ k_j : ℕ, 1 ≤ k_j →
      ∀ T : Fin k_j → Finset (Fin N),
        (Pairwise fun a b ↦ Disjoint (T a) (T b)) → (∀ a : Fin k_j, #(T a) = j) →
        ∀ U : Finset (Fin N), (∀ a : Fin k_j, Disjoint (T a) U) →
          #U ≤ n → #U ≤ Δ * k_j →
          (∑ a : Fin k_j, #(U.filter fun v ↦ ∀ w ∈ T a, F.Adj w v) : ℝ) ≤
            4 * (Δ : ℝ) * (k_j : ℝ) * (n : ℝ) * p ^ j)
    (h_one_sided : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
        s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
        G.IsSparseRegular (ε_seq ⟨t, by omega⟩) p A B →
        d_seq ⟨t, by omega⟩ ≤ G.sparseDensity p A B →
        (#(Z.filter fun z ↦
            d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
            ¬ (G.IsSparseRegular (ε_seq ⟨t + 1, ht⟩) p (A.filter (G.Adj z ·)) B ∧
              d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ ≤
                G.sparseDensity p (A.filter (G.Adj z ·)) B)) : ℝ) ≤
          β_z * (#Z : ℝ))
    (h_two_sided : ∀ (t : ℕ) (ht : t + 1 < 2 * Δ - 1),
      ∀ Z A B : Finset (Fin N), Disjoint Z A → Disjoint Z B → Disjoint A B →
        s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
        G.IsSparseRegular (ε_seq ⟨t, by omega⟩) p A B →
        d_seq ⟨t, by omega⟩ ≤ G.sparseDensity p A B →
        (#(Z.filter fun z ↦
            d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
            d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
            ¬ (G.IsSparseRegular (ε_seq ⟨t + 1, ht⟩) p
                (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
              d_seq ⟨t, by omega⟩ - ε_seq ⟨t + 1, ht⟩ ≤
                G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))) : ℝ) ≤
          β_z * (#Z : ℝ)) :
    H ⊑ G := by
  let col : Fin n → Fin k := vertClass W hW_cov
  have hcol_iff : ∀ u a, u ∈ W a ↔ col u = a := mem_W_iff_vertClass_eq hW_disj hW_cov
  have hcol_ne_of_adj : ∀ {u w : Fin n}, H.Adj u w → col u ≠ col w := fun huw heq ↦
    hW_indep _ _ ((hcol_iff _ _).mpr rfl) _ ((hcol_iff _ _).mpr heq.symm) huw
  have hΔ_real : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : 0 < m := by
    have hd'_pow_pos : 0 < d' ^ Δ := pow_pos hd' Δ
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by
      by_contra! hm0
      have hprod : d' ^ Δ * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd'_pow_pos.le hm0
      nlinarith
    exact Nat.cast_pos.mp hm_real_pos
  have hind : ∀ s : ℕ, s ≤ k →
      ∃ ϕ : Fin n → Fin N, StepInv col W H G V m p d' ε_seq d_seq s ϕ := by
    intro s hs_le
    induction s with
    | zero =>
      refine ⟨fun _ ↦ (card_pos.mp (hV_card ⟨0, hk⟩ ▸ hm_pos)).choose,
        fun _ hu ↦ by omega, fun _ _ hu _ _ ↦ by omega, fun _ _ hu _ _ ↦ by omega, ?_, ?_⟩
      · intro u _
        have hemb0 : embNbrs col H 0 u = ∅ := by
          ext q
          simp [embNbrs]
        rw [hemb0, card_empty, pow_zero, one_mul, candSet_zero, hV_card (col u)]
      · intro u w huw _ _ ht
        rw [candSet_zero, candSet_zero]
        have ht0 : (⟨edgeTouches W H 0 u w, ht⟩ : Fin (2 * Δ - 1)) = ⟨0, by omega⟩ :=
          Fin.ext (edgeTouches_zero W H u w)
        rw [ht0]
        exact h_init_reg (col u) (col w) (hcol_ne_of_adj huw)
    | succ s ih =>
      obtain ⟨ϕ, hinv⟩ := ih (Nat.le_of_succ_le hs_le)
      have hgood_card : ∀ x ∈ W ⟨s, hs_le⟩,
          (1 / 2 : ℝ) * (#(candSet col H G V ϕ s x) : ℝ) ≤
            (#(goodCand col W H G V p d' ε_seq d_seq ϕ s x) : ℝ) :=
        fun _ hxW ↦ card_goodCand_ge hΔ hdeg hcol_iff hcol_ne_of_adj hV_disj hp₀ hp₁ hd' hd'_le
          hβ_z hβ_z_le hε_pos hε_small hd'_bound h_s_large h_s_sub h_one_sided h_two_sided
          hs_le hinv hxW
      have hHall : ∀ I ⊆ W ⟨s, hs_le⟩,
          #I ≤ #(I.biUnion (goodCand col W H G V p d' ε_seq d_seq ϕ s)) :=
        fun _ hIW ↦ hall_cond_goodCand (F := F) hΔ hn hdeg hcol_iff hW_noCommon hGF hV_disj
          hp₀ hp₁ hd' hd'_le h_m_large h_log_scale h_tuple_exp hs_le hinv hgood_card hIW
      exact stepInv_succ hcol_iff hW_indep hW_noCommon hW_noBridge hV_disj hp₀ hd' hd_step
        hs_le hinv hHall
  obtain ⟨ϕ, _, hϕ_inj, hϕ_hom, _, _⟩ := hind k le_rfl
  exact ⟨⟨⟨ϕ, fun {u v} huv ↦ hϕ_hom u v (col u).isLt (col v).isLt huv⟩,
    fun u v heq ↦ hϕ_inj u v (col u).isLt (col v).isLt heq⟩⟩

end SequentialClassEmbedding

/-! ### Section 3: Four-Vertex Candidate-Set and Containment Separation Witnesses -/

section Fin4SeparationWitnesses

/-- Positive witness on `Fin 4`: in `K_4`, the bipartite pair `({0, 1}, {2, 3})` is
`(1 / 4, 1)`-sparse-regular of sparse density `1`, both class-`1` candidate sets have size `2`,
and `K_4` contains the two-edge matching `{s(0, 2), s(1, 3)}`. -/
theorem isContained_matching_bipartite_fin4 :
    let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(1, 3)}
    let G : SimpleGraph (Fin 4) := ⊤
    Nontrivial (Fin 4) ∧
      G.IsSparseRegular (1 / 4) 1 {0, 1} {2, 3} ∧
      #(({2, 3} : Finset (Fin 4)).filter (G.Adj 0 ·)) = 2 ∧
      #(({2, 3} : Finset (Fin 4)).filter (G.Adj 1 ·)) = 2 ∧
      H ⊑ G := by
  refine ⟨inferInstance, isSparseRegular_top_fin4.2, by decide, by decide, ?_⟩
  exact IsContained.of_le le_top

/-- Negative witness on `Fin 4`: when two vertices `2 ≠ 3` in `{2, 3}` violate the common-neighbor
hypothesis by sharing neighbor `0` in `H = {s(0, 2), s(0, 3)}`, their candidate set in the
two-edge matching `G = {s(0, 2), s(1, 3)}` under `0 ↦ 0` collapses to `{2}` of cardinality `1 < 2`,
and `G` contains no subgraph copy of `H`. -/
theorem not_isContained_cherry_matching_fin4 :
    let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(0, 3)}
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(1, 3)}
    Nontrivial (Fin 4) ∧
      #(({2, 3} : Finset (Fin 4)).filter (G.Adj 0 ·)) = 1 ∧
      ¬ H ⊑ G := by
  let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(0, 3)}
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2), s(1, 3)}
  have hcand : #(({2, 3} : Finset (Fin 4)).filter (G.Adj 0 ·)) = 1 := by
    have hset : ({2, 3} : Finset (Fin 4)).filter (G.Adj 0 ·) = {2} := by
      ext v
      fin_cases v
      · simp [G]
      · simp [G]
      · simp [G]
      · simp [G]
    rw [hset, card_singleton]
  refine ⟨inferInstance, hcand, ?_⟩
  rintro ⟨f⟩
  have hadj02 : H.Adj 0 2 := by simp [H]
  have hadj03 : H.Adj 0 3 := by simp [H]
  have hg2 : G.Adj (f 0) (f 2) := f.toHom.map_adj hadj02
  have hg3 : G.Adj (f 0) (f 3) := f.toHom.map_adj hadj03
  have hne23 : f 2 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
  have hdeg_le : ∀ u v w : Fin 4, G.Adj u v → G.Adj u w → v = w := by
    intro u v w huv huw
    simp only [G, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq,
      Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at huv huw
    omega
  exact hne23 (hdeg_le (f 0) (f 2) (f 3) hg2 hg3)

end Fin4SeparationWitnesses

end SimpleGraph
