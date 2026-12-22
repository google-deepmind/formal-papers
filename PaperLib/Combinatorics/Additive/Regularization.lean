module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative Triangle-Removal Function and Group Product-Set Saturation

This module develops a quantitative epsilon wrapper for the graph triangle removal lemma and proves
the Fox–Luo–Pham–Zhou product-set and sumset saturation theorems in arbitrary groups:

1. **Quantitative epsilon function for graph triangle removal** (`SimpleGraph.triangleRemovalEps`
   and `SimpleGraph.exists_subgraph_cliqueFree_three_of_card_le`): packages Mathlib's
   `SimpleGraph.triangle_removal` into an explicit function `ε : ℝ → ℝ` that is strictly positive
   on `(0, ∞)`, tends to `0` as `δ → 0⁺`, and bounds the number of edges deleted to eliminate all
   triangles from a graph with at most `δ * |V| ^ 3` triangles.
2. **Tripartite arithmetic removal and general group product-set saturation**
   (`Finset.exists_subsets_tripartite_mul_removal`, `Finset.exists_subsets_mul_eq_union_of_pos`,
   `Finset.exists_subsets_mul_eq_union_small`, `Finset.exists_subsets_mul_eq_union_card_le`):
   proves the sparse product-set saturation theorem `S * T = S' * T ∪ S * T'` with
   `#S' + #T' = o(#(X * S * T) ^ 2 / #X)` in arbitrary groups, together with its finite-group
   `o(|G|)` specialization.

## Main declarations

* `SimpleGraph.triangleRemovalEps`: explicit edge-deletion density function `ε(δ)` for triangle
  removal, with `SimpleGraph.triangleRemovalEps_pos` and
  `SimpleGraph.tendsto_triangleRemovalEps_nhdsWithin_zero`.
* `SimpleGraph.exists_subgraph_cliqueFree_three_of_card_le`: triangle removal lemma in `ε(δ)` form.
* `Finset.exists_subsets_tripartite_mul_removal`, `Finset.exists_subsets_tripartite_add_removal`:
  tripartite arithmetic removal lemma in arbitrary groups.
* `Finset.exists_subsets_mul_eq_union_of_pos`, `Finset.exists_subsets_add_eq_union_of_pos`:
  explicit `τ`-threshold product-set and sumset saturation bound.
* `Finset.exists_subsets_mul_eq_union_small`, `Finset.exists_subsets_add_eq_union_small`,
  `Finset.exists_subsets_mul_eq_union_card_le`, `Finset.exists_subsets_add_eq_union_card_le`:
  `o(|X * S * T| ^ 2 / |X|)` and `o(|G|)` saturation theorems in general groups.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset Pointwise

/-! ### Section 1: Graph Triangle Removal Epsilon Function -/

namespace SimpleGraph

/-- Explicit edge-deletion density bound `ε(δ)` for the graph triangle removal lemma, mapping any
`δ > 0` to a positive constant `triangleRemovalEps δ ≤ 1` tending to `0` as `δ → 0⁺`, and taking
the value `0` for `δ ≤ 0`. -/
noncomputable def triangleRemovalEps (δ : ℝ) : ℝ :=
  if 0 < δ then
    if δ < triangleRemovalBound 1 then
      ((Nat.findGreatest (fun k : ℕ ↦ δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹)) ⌈1 / δ⌉₊ : ℝ) +
        1)⁻¹
    else
      1
  else
    0

/-- Definitional unfolding of `SimpleGraph.triangleRemovalEps`. -/
theorem triangleRemovalEps_def (δ : ℝ) :
    triangleRemovalEps δ =
      if 0 < δ then
        if δ < triangleRemovalBound 1 then
          ((Nat.findGreatest
              (fun k : ℕ ↦ δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹)) ⌈1 / δ⌉₊ : ℝ) + 1)⁻¹
        else
          1
      else
        0 := by
  rfl

@[simp, grind =]
theorem triangleRemovalEps_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) : triangleRemovalEps δ = 0 := by
  have hnot : ¬ (0 < δ) := not_lt.mpr hδ
  simp [triangleRemovalEps_def, hnot]

/-- For every `δ > 0`, the triangle-removal edge-deletion bound `triangleRemovalEps δ` is strictly
positive. -/
theorem triangleRemovalEps_pos {δ : ℝ} (hδ : 0 < δ) : 0 < triangleRemovalEps δ := by
  rw [triangleRemovalEps_def]
  simp only [hδ, ↓reduceIte]
  split_ifs
  · positivity
  · exact zero_lt_one

/-- `triangleRemovalEps δ` is nonnegative for all real `δ`. -/
theorem triangleRemovalEps_nonneg (δ : ℝ) : 0 ≤ triangleRemovalEps δ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [hδ]
  · exact (triangleRemovalEps_pos hδ).le

/-- `triangleRemovalEps δ` is at most `1` for all real `δ`. -/
theorem triangleRemovalEps_le_one (δ : ℝ) : triangleRemovalEps δ ≤ 1 := by
  rw [triangleRemovalEps_def]
  split_ifs
  · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.findGreatest
      (fun k : ℕ ↦ δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹)) ⌈1 / δ⌉₊)])
  · exact le_rfl
  · exact zero_le_one

private lemma le_ceil_one_div_of_lt_triangleRemovalBound {δ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hk : δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹)) : k ≤ ⌈1 / δ⌉₊ := by
  set ε : ℝ := ((k : ℝ) + 1)⁻¹
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε : 0 < ε := by positivity
  have h4ε : (k : ℝ) + 1 ≤ (⌈4 / ε⌉₊ : ℝ) := by
    have hdiv : 4 / ε = 4 * ((k : ℝ) + 1) := by
      rw [div_eq_mul_inv, inv_inv]
    calc (k : ℝ) + 1 ≤ 4 * ((k : ℝ) + 1) := by linarith
      _ = 4 / ε := hdiv.symm
      _ ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hcube : (k : ℝ) + 1 ≤ (⌈4 / ε⌉₊ : ℝ) ^ 3 :=
    (le_self_pow₀ hk1 (by decide : 3 ≠ 0)).trans (pow_le_pow_left₀ (by positivity) h4ε 3)
  have hlt1 : triangleRemovalBound ε * ((k : ℝ) + 1) < 1 := by
    have hb_pos : 0 < triangleRemovalBound ε := triangleRemovalBound_pos hε
    calc triangleRemovalBound ε * ((k : ℝ) + 1)
        ≤ triangleRemovalBound ε * (⌈4 / ε⌉₊ : ℝ) ^ 3 := by gcongr
      _ < 1 := triangleRemovalBound_mul_cube_lt hε
  have hδk : δ * ((k : ℝ) + 1) < 1 :=
    (mul_lt_mul_of_pos_right hk (by positivity)).trans hlt1
  have hk_lt : (k : ℝ) < 1 / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  exact Nat.cast_le.mp (hk_lt.le.trans (Nat.le_ceil (1 / δ)))

/-- The triangle-removal edge-deletion bound `triangleRemovalEps δ` tends to `0` as `δ → 0⁺`. -/
theorem tendsto_triangleRemovalEps_nhdsWithin_zero :
    Filter.Tendsto triangleRemovalEps (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  refine ⟨min (triangleRemovalBound 1) (triangleRemovalBound (((m : ℝ) + 1)⁻¹)),
    lt_min (triangleRemovalBound_pos zero_lt_one) (triangleRemovalBound_pos hm_pos),
    fun δ hδ_mem hδ_dist ↦ ?_⟩
  have hδ : 0 < δ := hδ_mem
  have hδ_lt : δ < min (triangleRemovalBound 1) (triangleRemovalBound (((m : ℝ) + 1)⁻¹)) := by
    simpa [Real.dist_eq, abs_of_pos hδ] using hδ_dist
  have hδ1 : δ < triangleRemovalBound 1 := hδ_lt.trans_le (min_le_left _ _)
  have hδm : δ < triangleRemovalBound (((m : ℝ) + 1)⁻¹) := hδ_lt.trans_le (min_le_right _ _)
  let kₘ := Nat.findGreatest (fun k : ℕ ↦ δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹)) ⌈1 / δ⌉₊
  have hm_le : m ≤ kₘ :=
    Nat.le_findGreatest (le_ceil_one_div_of_lt_triangleRemovalBound hδ hδm) hδm
  have heq : triangleRemovalEps δ = ((kₘ : ℝ) + 1)⁻¹ := by
    simp [triangleRemovalEps_def, hδ, hδ1, kₘ]
  rw [Real.dist_eq, sub_zero, abs_of_pos (triangleRemovalEps_pos hδ), heq]
  calc ((kₘ : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_le 1)
    _ = 1 / ((m : ℝ) + 1) := (one_div _).symm
    _ < ε := hm

/-- **Graph Triangle Removal Lemma** (`triangleRemovalEps` form): for every finite graph `G` on `V`
and `δ > 0`, if `G` has at most `δ * |V| ^ 3` triangles, then `G` contains a triangle-free
subgraph `G' ≤ G` obtained by deleting at most `triangleRemovalEps δ * |V| ^ 2` edges. -/
theorem exists_subgraph_cliqueFree_three_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 < δ)
    (hG : (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3) :
    ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
      G'.CliqueFree 3 ∧
        (#G.edgeFinset - #G'.edgeFinset : ℝ) ≤ triangleRemovalEps δ * (Fintype.card V : ℝ) ^ 2 := by
  by_cases hδ1 : δ < triangleRemovalBound 1
  · rcases isEmpty_or_nonempty V with hV | hV
    · refine ⟨G, le_rfl, inferInstance, fun s hs ↦ ?_, by simp [Fintype.card_eq_zero]⟩
      obtain ⟨x, -⟩ := Finset.card_pos.mp (hs.card_eq.symm ▸ (by decide : 0 < 3))
      exact isEmptyElim x
    · have hspec : δ < triangleRemovalBound (triangleRemovalEps δ) := by
        have heq : triangleRemovalEps δ =
            ((Nat.findGreatest
                (fun k : ℕ ↦ δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹)) ⌈1 / δ⌉₊ : ℝ) + 1)⁻¹ := by
          simp [triangleRemovalEps_def, hδ, hδ1]
        rw [heq]
        exact Nat.findGreatest_spec
          (P := fun k : ℕ ↦ δ < triangleRemovalBound (((k : ℝ) + 1)⁻¹))
          (Nat.zero_le _) (by simpa using hδ1)
      have hlt : (#(G.cliqueFinset 3) : ℝ) <
          triangleRemovalBound (triangleRemovalEps δ) * (Fintype.card V : ℝ) ^ 3 :=
        hG.trans_lt (mul_lt_mul_of_pos_right hspec (by positivity))
      obtain ⟨G', hG'le, hdec, hedge, hcf⟩ := G.triangle_removal hlt
      exact ⟨G', hG'le, hdec, hcf, by simpa using hedge.le⟩
  · refine ⟨⊥, bot_le, inferInstance, cliqueFree_bot (by decide), ?_⟩
    rw [show triangleRemovalEps δ = 1 by simp [triangleRemovalEps_def, hδ, hδ1], one_mul]
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    have hsub : G.edgeFinset ⊆ (Finset.univ : Finset (V × V)).image (fun p ↦ s(p.1, p.2)) := by
      rintro ⟨u, v⟩ -; exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp [sq]))

end SimpleGraph

/-! ### Section 2: Tripartite Arithmetic Removal and Product-Set Saturation -/

namespace Finset

section TripartiteRemoval

variable {G : Type*} [Group G]

@[to_additive tripartiteAddEdgeTagAux]
private def tripartiteEdgeTagAux (X Y Z : Finset G)
    (u v : ↥X ⊕ ↥Y ⊕ ↥Z) : Option (G ⊕ G ⊕ G) :=
  u.elim
    (fun x : ↥X ↦ v.elim (fun _ : ↥X ↦ none)
      (fun yz : ↥Y ⊕ ↥Z ↦ yz.elim
        (fun y : ↥Y ↦ some (Sum.inl (x.val⁻¹ * y.val)))
        (fun z : ↥Z ↦ some (Sum.inr (Sum.inr (x.val⁻¹ * z.val))))))
    (fun yz : ↥Y ⊕ ↥Z ↦ yz.elim
      (fun y : ↥Y ↦ v.elim
        (fun x : ↥X ↦ some (Sum.inl (x.val⁻¹ * y.val)))
        (fun yz' : ↥Y ⊕ ↥Z ↦ yz'.elim (fun _ : ↥Y ↦ none)
          (fun z : ↥Z ↦ some (Sum.inr (Sum.inl (y.val⁻¹ * z.val))))))
      (fun z : ↥Z ↦ v.elim
        (fun x : ↥X ↦ some (Sum.inr (Sum.inr (x.val⁻¹ * z.val))))
        (fun yz' : ↥Y ⊕ ↥Z ↦ yz'.elim
          (fun y : ↥Y ↦ some (Sum.inr (Sum.inl (y.val⁻¹ * z.val))))
          (fun _ : ↥Z ↦ none))))

@[to_additive tripartiteAddEdgeTagAux_symm]
private lemma tripartiteEdgeTagAux_symm (X Y Z : Finset G) (u v : ↥X ⊕ ↥Y ⊕ ↥Z) :
    tripartiteEdgeTagAux X Y Z u v = tripartiteEdgeTagAux X Y Z v u := by
  rcases u with x | y | z <;> rcases v with x' | y' | z' <;> rfl

@[to_additive tripartiteAddEdgeTagAux_self]
private lemma tripartiteEdgeTagAux_self (X Y Z : Finset G) (u : ↥X ⊕ ↥Y ⊕ ↥Z) :
    tripartiteEdgeTagAux X Y Z u u = none := by
  rcases u with x | y | z <;> rfl

@[to_additive tripartiteAddEdgeTag]
private def tripartiteEdgeTag (X Y Z : Finset G) :
    Sym2 (↥X ⊕ ↥Y ⊕ ↥Z) → Option (G ⊕ G ⊕ G) :=
  Sym2.lift ⟨tripartiteEdgeTagAux X Y Z, tripartiteEdgeTagAux_symm X Y Z⟩

@[to_additive tripartiteAddTagPred]
private def tripartiteTagPred (A B C : Finset G) (o : Option (G ⊕ G ⊕ G)) : Prop :=
  o.elim False fun s ↦ s.elim (· ∈ A) fun t ↦ t.elim (· ∈ B) (· ∈ C)

variable [DecidableEq G]

@[to_additive instDecidableTripartiteAddTagPred]
private instance instDecidableTripartiteTagPred (A B C : Finset G) (o : Option (G ⊕ G ⊕ G)) :
    Decidable (tripartiteTagPred A B C o) := by
  rcases o with _ | (a | b | c) <;> dsimp [tripartiteTagPred] <;> infer_instance

@[to_additive]
private def tripartiteMulGraph (X Y Z A B C : Finset G) : SimpleGraph (↥X ⊕ ↥Y ⊕ ↥Z) where
  Adj u v := tripartiteTagPred A B C (tripartiteEdgeTagAux X Y Z u v)
  symm := ⟨fun {u v} h ↦ by rwa [tripartiteEdgeTagAux_symm]⟩
  loopless := ⟨fun u h ↦ by rw [tripartiteEdgeTagAux_self] at h; exact h⟩

@[to_additive]
private instance instDecidableRelTripartiteMulGraph (X Y Z A B C : Finset G) :
    DecidableRel (tripartiteMulGraph X Y Z A B C).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (tripartiteTagPred A B C (tripartiteEdgeTagAux X Y Z u v)))

@[to_additive]
private lemma tripartiteMulGraph_triple {X Y Z A B C : Finset G}
    {u v w : ↥X ⊕ ↥Y ⊕ ↥Z}
    (huv : (tripartiteMulGraph X Y Z A B C).Adj u v)
    (huw : (tripartiteMulGraph X Y Z A B C).Adj u w)
    (hvw : (tripartiteMulGraph X Y Z A B C).Adj v w) :
    ∃ (x : ↥X) (y : ↥Y) (z : ↥Z),
      ({u, v, w} : Finset (↥X ⊕ ↥Y ⊕ ↥Z)) =
        {Sum.inl x, Sum.inr (Sum.inl y), Sum.inr (Sum.inr z)} ∧
      (x : G)⁻¹ * (y : G) ∈ A ∧ (y : G)⁻¹ * (z : G) ∈ B ∧ (x : G)⁻¹ * (z : G) ∈ C :=
  match u, v, w, huv, huw, hvw with
  | Sum.inl x₁, Sum.inr (Sum.inl y₂), Sum.inr (Sum.inr z₃), h1, h2, h3 =>
      ⟨x₁, y₂, z₃, rfl, h1, h3, h2⟩
  | Sum.inl x₁, Sum.inr (Sum.inr z₂), Sum.inr (Sum.inl y₃), h1, h2, h3 =>
      ⟨x₁, y₃, z₂, by ext t; simp only [mem_insert, mem_singleton]; tauto, h2, h3, h1⟩
  | Sum.inr (Sum.inl y₁), Sum.inl x₂, Sum.inr (Sum.inr z₃), h1, h2, h3 =>
      ⟨x₂, y₁, z₃, by ext t; simp only [mem_insert, mem_singleton]; tauto, h1, h2, h3⟩
  | Sum.inr (Sum.inl y₁), Sum.inr (Sum.inr z₂), Sum.inl x₃, h1, h2, h3 =>
      ⟨x₃, y₁, z₂, by ext t; simp only [mem_insert, mem_singleton]; tauto, h2, h1, h3⟩
  | Sum.inr (Sum.inr z₁), Sum.inl x₂, Sum.inr (Sum.inl y₃), h1, h2, h3 =>
      ⟨x₂, y₃, z₁, by ext t; simp only [mem_insert, mem_singleton]; tauto, h3, h2, h1⟩
  | Sum.inr (Sum.inr z₁), Sum.inr (Sum.inl y₂), Sum.inl x₃, h1, h2, h3 =>
      ⟨x₃, y₂, z₁, by ext t; simp only [mem_insert, mem_singleton]; tauto, h3, h1, h2⟩
  | Sum.inl _, Sum.inl _, _, h1, _, _ => False.elim h1
  | Sum.inl _, _, Sum.inl _, _, h2, _ => False.elim h2
  | _, Sum.inl _, Sum.inl _, _, _, h3 => False.elim h3
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), _, h1, _, _ => False.elim h1
  | Sum.inr (Sum.inl _), _, Sum.inr (Sum.inl _), _, h2, _ => False.elim h2
  | _, Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), _, _, h3 => False.elim h3
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _), _, h1, _, _ => False.elim h1
  | Sum.inr (Sum.inr _), _, Sum.inr (Sum.inr _), _, h2, _ => False.elim h2
  | _, Sum.inr (Sum.inr _), Sum.inr (Sum.inr _), _, _, h3 => False.elim h3

@[to_additive]
private lemma card_cliqueFinset_tripartiteMulGraph_le (X Y Z A B C : Finset G) :
    #((tripartiteMulGraph X Y Z A B C).cliqueFinset 3) ≤
      #{p ∈ X ×ˢ A ×ˢ B | p.2.1 * p.2.2 ∈ C} := by
  let T := {p ∈ X ×ˢ A ×ˢ B | p.1 * p.2.1 ∈ Y ∧ p.1 * p.2.1 * p.2.2 ∈ Z ∧ p.2.1 * p.2.2 ∈ C}
  let φ : G × G × G → Finset (↥X ⊕ ↥Y ⊕ ↥Z) := fun p ↦
    if h : p.1 ∈ X ∧ p.1 * p.2.1 ∈ Y ∧ p.1 * p.2.1 * p.2.2 ∈ Z then
      {Sum.inl ⟨p.1, h.1⟩, Sum.inr (Sum.inl ⟨p.1 * p.2.1, h.2.1⟩),
        Sum.inr (Sum.inr ⟨p.1 * p.2.1 * p.2.2, h.2.2⟩)}
    else
      ∅
  have hsub : (tripartiteMulGraph X Y Z A B C).cliqueFinset 3 ⊆ T.image φ := by
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hs
    obtain ⟨x, y, z, hset, ha, hb, hc⟩ := tripartiteMulGraph_triple huv huw hvw
    set a : G := (x : G)⁻¹ * (y : G)
    set b : G := (y : G)⁻¹ * (z : G)
    have hxa : (x : G) * a = (y : G) := mul_inv_cancel_left (x : G) (y : G)
    have hxab : (x : G) * a * b = (z : G) := by
      rw [hxa, mul_inv_cancel_left]
    have hab : a * b = (x : G)⁻¹ * (z : G) := by
      dsimp [a, b]
      rw [mul_assoc, mul_inv_cancel_left]
    refine mem_image.mpr ⟨((x : G), a, b), ?_, ?_⟩
    · simp only [T, mem_filter, mem_product]
      exact ⟨⟨x.property, ha, hb⟩, hxa.symm ▸ y.property, hxab.symm ▸ z.property, hab.symm ▸ hc⟩
    · have hh : (x : G) ∈ X ∧ (x : G) * a ∈ Y ∧ (x : G) * a * b ∈ Z :=
        ⟨x.property, hxa.symm ▸ y.property, hxab.symm ▸ z.property⟩
      dsimp [φ]
      simp only [hh, and_self, ↓reduceDIte]
      rw [hset]
      have hy_eq : (⟨(x : G) * a, hh.2.1⟩ : ↥Y) = y := Subtype.ext hxa
      have hz_eq : (⟨(x : G) * a * b, hh.2.2⟩ : ↥Z) = z := Subtype.ext hxab
      rw [hy_eq, hz_eq]
  have hT_sub : T ⊆ {p ∈ X ×ˢ A ×ˢ B | p.2.1 * p.2.2 ∈ C} := by
    intro p hp
    simp only [T, mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2.2⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_le_card hT_sub))

/-- **Tripartite Arithmetic Removal Lemma** in an arbitrary group: given finite subsets
`X, Y, Z, A, B, C` of a group `G` with `X` nonempty, `X * A ⊆ Y`, and `Y * B ⊆ Z`, if the number
of triples `(x, a, b) ∈ X × A × B` with `a * b ∈ C` is at most `δ * (#X + #Y + #Z) ^ 3` (`δ > 0`),
then there exist `A' ⊆ A`, `B' ⊆ B`, `C' ⊆ C` covering all pairs `(a, b) ∈ A × B` with `a * b ∈ C`
(`a ∈ A' ∨ b ∈ B' ∨ a * b ∈ C'`) and satisfying
`#A' + #B' + #C' ≤ 3 * SimpleGraph.triangleRemovalEps δ * (#X + #Y + #Z) ^ 2 / #X`. -/
@[to_additive /-- **Tripartite Arithmetic Removal Lemma** in an arbitrary additive group: given
finite subsets `X, Y, Z, A, B, C` of an additive group `G` with `X` nonempty, `X + A ⊆ Y`, and
`Y + B ⊆ Z`, if the number of triples `(x, a, b) ∈ X × A × B` with `a + b ∈ C` is at most
`δ * (#X + #Y + #Z) ^ 3` (`δ > 0`), then there exist `A' ⊆ A`, `B' ⊆ B`, `C' ⊆ C` covering all
pairs `(a, b) ∈ A × B` with `a + b ∈ C` (`a ∈ A' ∨ b ∈ B' ∨ a + b ∈ C'`) and satisfying
`#A' + #B' + #C' ≤ 3 * SimpleGraph.triangleRemovalEps δ * (#X + #Y + #Z) ^ 2 / #X`. -/]
theorem exists_subsets_tripartite_mul_removal
    {X Y Z : Finset G} (hX : X.Nonempty) (A B C : Finset G)
    (hXY : X * A ⊆ Y) (hYZ : Y * B ⊆ Z) {δ : ℝ} (hδ : 0 < δ)
    (htri : (#{p ∈ X ×ˢ A ×ˢ B | p.2.1 * p.2.2 ∈ C} : ℝ) ≤ δ * (#X + #Y + #Z : ℝ) ^ 3) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C,
      (∀ a ∈ A, ∀ b ∈ B, a * b ∈ C → a ∈ A' ∨ b ∈ B' ∨ a * b ∈ C') ∧
        (#A' + #B' + #C' : ℝ) ≤
          3 * SimpleGraph.triangleRemovalEps δ * (#X + #Y + #Z : ℝ) ^ 2 / (#X : ℝ) := by
  classical
  let Γ := tripartiteMulGraph X Y Z A B C
  have hcardV : (Fintype.card (↥X ⊕ ↥Y ⊕ ↥Z) : ℝ) = (#X + #Y + #Z : ℝ) := by
    simp [Fintype.card_sum, add_assoc]
  have hclique : (#(Γ.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card (↥X ⊕ ↥Y ⊕ ↥Z) : ℝ) ^ 3 := by
    rw [hcardV]
    exact (Nat.cast_le.mpr (card_cliqueFinset_tripartiteMulGraph_le X Y Z A B C)).trans htri
  obtain ⟨G', hG'le, hdec, hcf, hedge⟩ :=
    Γ.exists_subgraph_cliqueFree_three_of_card_le hδ hclique
  rw [hcardV] at hedge
  let D : Finset (Sym2 (↥X ⊕ ↥Y ⊕ ↥Z)) := Γ.edgeFinset \ G'.edgeFinset
  have hD_card : (#D : ℝ) ≤ SimpleGraph.triangleRemovalEps δ * (#X + #Y + #Z : ℝ) ^ 2 := by
    have hsub_edge : G'.edgeFinset ⊆ Γ.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
    have hD_eq : (#D : ℝ) = (#Γ.edgeFinset - #G'.edgeFinset : ℝ) := by
      rw [card_sdiff_of_subset hsub_edge, Nat.cast_sub (card_le_card hsub_edge)]
    exact hD_eq.trans_le hedge
  let fiber (o : Option (G ⊕ G ⊕ G)) : Finset (Sym2 (↥X ⊕ ↥Y ⊕ ↥Z)) :=
    {e ∈ D | tripartiteEdgeTag X Y Z e = o}
  let A' : Finset G := {a ∈ A | (#X : ℝ) / 3 ≤ (#(fiber (some (Sum.inl a))) : ℝ)}
  let B' : Finset G := {b ∈ B | (#X : ℝ) / 3 ≤ (#(fiber (some (Sum.inr (Sum.inl b)))) : ℝ)}
  let C' : Finset G := {c ∈ C | (#X : ℝ) / 3 ≤ (#(fiber (some (Sum.inr (Sum.inr c)))) : ℝ)}
  refine ⟨A', filter_subset _ _, B', filter_subset _ _, C', filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb hc
    by_contra! hnot
    obtain ⟨ha', hb', hc'⟩ := hnot
    have ha_lt : (#(fiber (some (Sum.inl a))) : ℝ) < (#X : ℝ) / 3 := by
      by_contra hge; exact ha' (mem_filter.mpr ⟨ha, not_lt.mp hge⟩)
    have hb_lt : (#(fiber (some (Sum.inr (Sum.inl b)))) : ℝ) < (#X : ℝ) / 3 := by
      by_contra hge; exact hb' (mem_filter.mpr ⟨hb, not_lt.mp hge⟩)
    have hc_lt : (#(fiber (some (Sum.inr (Sum.inr (a * b))))) : ℝ) < (#X : ℝ) / 3 := by
      by_contra hge; exact hc' (mem_filter.mpr ⟨hc, not_lt.mp hge⟩)
    let yOf (x : ↥X) : ↥Y := ⟨(x : G) * a, hXY (mul_mem_mul x.property ha)⟩
    let zOf (x : ↥X) : ↥Z := ⟨(yOf x : G) * b, hYZ (mul_mem_mul (yOf x).property hb)⟩
    let e₀₁ (x : ↥X) : Sym2 (↥X ⊕ ↥Y ⊕ ↥Z) := s(Sum.inl x, Sum.inr (Sum.inl (yOf x)))
    let e₁₂ (x : ↥X) : Sym2 (↥X ⊕ ↥Y ⊕ ↥Z) :=
      s(Sum.inr (Sum.inl (yOf x)), Sum.inr (Sum.inr (zOf x)))
    let e₀₂ (x : ↥X) : Sym2 (↥X ⊕ ↥Y ⊕ ↥Z) := s(Sum.inl x, Sum.inr (Sum.inr (zOf x)))
    let X₀₁ : Finset ↥X := {x ∈ univ | e₀₁ x ∈ D}
    let X₁₂ : Finset ↥X := {x ∈ univ | e₁₂ x ∈ D}
    let X₀₂ : Finset ↥X := {x ∈ univ | e₀₂ x ∈ D}
    have hcov : (univ : Finset ↥X) ⊆ X₀₁ ∪ X₁₂ ∪ X₀₂ := by
      intro x _
      simp only [X₀₁, X₁₂, X₀₂, D, mem_union, mem_filter, mem_univ, true_and, mem_sdiff,
        SimpleGraph.mem_edgeFinset]
      have h1 : Γ.Adj (Sum.inl x) (Sum.inr (Sum.inl (yOf x))) := by
        dsimp [Γ, tripartiteMulGraph, tripartiteEdgeTagAux, tripartiteTagPred, yOf]
        rwa [inv_mul_cancel_left]
      have h2 : Γ.Adj (Sum.inr (Sum.inl (yOf x))) (Sum.inr (Sum.inr (zOf x))) := by
        dsimp [Γ, tripartiteMulGraph, tripartiteEdgeTagAux, tripartiteTagPred, zOf]
        rwa [inv_mul_cancel_left]
      have h3 : Γ.Adj (Sum.inl x) (Sum.inr (Sum.inr (zOf x))) := by
        dsimp [Γ, tripartiteMulGraph, tripartiteEdgeTagAux, tripartiteTagPred, yOf, zOf]
        rwa [mul_assoc, inv_mul_cancel_left]
      by_contra! hall
      have hg1 : G'.Adj (Sum.inl x) (Sum.inr (Sum.inl (yOf x))) := hall.1.1 h1
      have hg2 : G'.Adj (Sum.inr (Sum.inl (yOf x))) (Sum.inr (Sum.inr (zOf x))) := hall.1.2 h2
      have hg3 : G'.Adj (Sum.inl x) (Sum.inr (Sum.inr (zOf x))) := hall.2 h3
      exact hcf ({Sum.inl x, Sum.inr (Sum.inl (yOf x)), Sum.inr (Sum.inr (zOf x))} :
          Finset (↥X ⊕ ↥Y ⊕ ↥Z))
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hg1, hg3, hg2⟩)
    have hc1 : #X₀₁ ≤ #(fiber (some (Sum.inl a))) := by
      refine card_le_card_of_injOn e₀₁ (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_)
      · rw [mem_coe, mem_filter] at hx ⊢
        refine ⟨hx.2, ?_⟩
        dsimp [e₀₁, tripartiteEdgeTag, tripartiteEdgeTagAux, yOf]; rw [inv_mul_cancel_left]
      · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Sum.inl.inj h
        · cases h
    have hc2 : #X₁₂ ≤ #(fiber (some (Sum.inr (Sum.inl b)))) := by
      refine card_le_card_of_injOn e₁₂ (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_)
      · rw [mem_coe, mem_filter] at hx ⊢
        refine ⟨hx.2, ?_⟩
        dsimp [e₁₂, tripartiteEdgeTag, tripartiteEdgeTagAux, zOf]; rw [inv_mul_cancel_left]
      · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Subtype.ext (mul_right_cancel (Subtype.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))))
        · cases Sum.inr.inj h
    have hc3 : #X₀₂ ≤ #(fiber (some (Sum.inr (Sum.inr (a * b))))) := by
      refine card_le_card_of_injOn e₀₂ (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_)
      · rw [mem_coe, mem_filter] at hx ⊢
        refine ⟨hx.2, ?_⟩
        dsimp [e₀₂, tripartiteEdgeTag, tripartiteEdgeTagAux, yOf, zOf]
        rw [mul_assoc, inv_mul_cancel_left]
      · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Sum.inl.inj h
        · cases h
    have hX_le : #X ≤ #X₀₁ + #X₁₂ + #X₀₂ :=
      (Fintype.card_coe X).symm.trans_le ((card_le_card hcov).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    have hX_real : (#X : ℝ) ≤ (#X₀₁ : ℝ) + (#X₁₂ : ℝ) + (#X₀₂ : ℝ) := by exact_mod_cast hX_le
    have hc1' : (#X₀₁ : ℝ) ≤ (#(fiber (some (Sum.inl a))) : ℝ) := by exact_mod_cast hc1
    have hc2' : (#X₁₂ : ℝ) ≤ (#(fiber (some (Sum.inr (Sum.inl b)))) : ℝ) := by exact_mod_cast hc2
    have hc3' : (#X₀₂ : ℝ) ≤ (#(fiber (some (Sum.inr (Sum.inr (a * b))))) : ℝ) := by
      exact_mod_cast hc3
    linarith
  · let tags : Finset (Option (G ⊕ G ⊕ G)) :=
      A'.image (fun a : G ↦ (some (Sum.inl a) : Option (G ⊕ G ⊕ G))) ∪
        B'.image (fun b : G ↦ (some (Sum.inr (Sum.inl b)) : Option (G ⊕ G ⊕ G))) ∪
        C'.image (fun c : G ↦ (some (Sum.inr (Sum.inr c)) : Option (G ⊕ G ⊕ G)))
    have hdisj_AB : Disjoint (A'.image fun a : G ↦ (some (Sum.inl a) : Option (G ⊕ G ⊕ G)))
        (B'.image fun b : G ↦ (some (Sum.inr (Sum.inl b)) : Option (G ⊕ G ⊕ G))) := by
      rw [disjoint_left]
      rintro _ ha hb
      obtain ⟨a, -, rfl⟩ := mem_image.mp ha
      obtain ⟨b, -, h⟩ := mem_image.mp hb
      cases h
    have hdisj_ABC : Disjoint
        (A'.image (fun a : G ↦ (some (Sum.inl a) : Option (G ⊕ G ⊕ G))) ∪
          B'.image (fun b : G ↦ (some (Sum.inr (Sum.inl b)) : Option (G ⊕ G ⊕ G))))
        (C'.image (fun c : G ↦ (some (Sum.inr (Sum.inr c)) : Option (G ⊕ G ⊕ G)))) := by
      rw [disjoint_left]
      rintro _ hab hc
      obtain ⟨c, -, rfl⟩ := mem_image.mp hc
      rcases mem_union.mp hab with ha | hb
      · obtain ⟨a, -, h⟩ := mem_image.mp ha; cases h
      · obtain ⟨b, -, h⟩ := mem_image.mp hb; cases h
    have htags_card : #tags = #A' + #B' + #C' := by
      dsimp [tags]
      rw [card_union_of_disjoint hdisj_ABC, card_union_of_disjoint hdisj_AB,
        card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)),
        card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Option.some.inj h))),
        card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Option.some.inj h)))]
    have htags_ge : ∀ o ∈ tags, (#X : ℝ) / 3 ≤ (#(fiber o) : ℝ) := by
      intro o ho
      rcases mem_union.mp ho with hab | hc
      · rcases mem_union.mp hab with ha | hb
        · obtain ⟨a, ha', rfl⟩ := mem_image.mp ha; exact (mem_filter.mp ha').2
        · obtain ⟨b, hb', rfl⟩ := mem_image.mp hb; exact (mem_filter.mp hb').2
      · obtain ⟨c, hc', rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hc').2
    have hfib_disj : (tags : Set (Option (G ⊕ G ⊕ G))).PairwiseDisjoint fiber := by
      intro o₁ _ o₂ _ hne
      change Disjoint (fiber o₁) (fiber o₂)
      rw [disjoint_left]
      intro e he₁ he₂
      exact hne ((mem_filter.mp he₁).2.symm.trans (mem_filter.mp he₂).2)
    have hbiUnion_sub : tags.biUnion fiber ⊆ D := by
      intro e he
      obtain ⟨o, -, heo⟩ := mem_biUnion.mp he
      exact (mem_filter.mp heo).1
    have hsum_le_D : (∑ o ∈ tags, #(fiber o) : ℝ) ≤ (#D : ℝ) := by
      have hnat : ∑ o ∈ tags, #(fiber o) ≤ #D := by
        rw [← card_biUnion hfib_disj]
        exact card_le_card hbiUnion_sub
      exact_mod_cast hnat
    have hmul_le : (#A' + #B' + #C' : ℝ) * ((#X : ℝ) / 3) ≤ (#D : ℝ) := by
      calc (#A' + #B' + #C' : ℝ) * ((#X : ℝ) / 3)
          = (#tags : ℝ) * ((#X : ℝ) / 3) := by
            exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) * _) htags_card.symm
        _ = ∑ _ ∈ tags, (#X : ℝ) / 3 := by simp
        _ ≤ ∑ o ∈ tags, (#(fiber o) : ℝ) := sum_le_sum htags_ge
        _ ≤ (#D : ℝ) := by exact_mod_cast hsum_le_D
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
    rw [le_div_iff₀ hX_pos]
    linarith [hmul_le.trans hD_card]

end TripartiteRemoval

section ProductSaturation

variable {G : Type*} [Group G] [DecidableEq G]

@[to_additive]
private lemma card_le_card_mul_of_nonempty {A B : Finset G} (hB : B.Nonempty) :
    #A ≤ #(A * B) := by
  obtain ⟨b, hb⟩ := hB
  refine (card_image_of_injective A (mul_left_injective b)).symm.trans_le (card_le_card ?_)
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  exact mul_mem_mul ha hb

@[to_additive]
private lemma card_le_mul_card_of_nonempty {A B : Finset G} (hA : A.Nonempty) :
    #B ≤ #(A * B) := by
  obtain ⟨a, ha⟩ := hA
  refine (card_image_of_injective B (mul_right_injective a)).symm.trans_le (card_le_card ?_)
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  exact mul_mem_mul ha hb

/-- Explicit `τ`-threshold product-set saturation in an arbitrary group (Fox–Luo–Pham–Zhou):
for any nonempty finite subsets `S, T, X` of a group `G` and `τ > 0`, there exist `S' ⊆ S` and
`T' ⊆ T` such that `S * T = S' * T ∪ S * T'` and
`#S' + #T' ≤ #(S * T) / τ + 27 * triangleRemovalEps (τ / #(X * S * T)) * #(X * S * T) ^ 2 / #X`.
-/
@[to_additive /-- Explicit `τ`-threshold sumset saturation in an arbitrary additive group
(Fox–Luo–Pham–Zhou): for any nonempty finite subsets `S, T, X` of an additive group `G` and
`τ > 0`, there exist `S' ⊆ S` and `T' ⊆ T` such that `S + T = S' + T ∪ S + T'` and
`#S' + #T' ≤ #(S + T) / τ + 27 * triangleRemovalEps (τ / #(X + S + T)) * #(X + S + T) ^ 2 / #X`.
-/]
theorem exists_subsets_mul_eq_union_of_pos
    {S T X : Finset G} (hS : S.Nonempty) (hT : T.Nonempty) (hX : X.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      S * T = S' * T ∪ S * T' ∧
        (#S' + #T' : ℝ) ≤
          (#(S * T) : ℝ) / τ +
            27 * SimpleGraph.triangleRemovalEps (τ / (#(X * S * T) : ℝ)) *
              (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := by
  classical
  have hpow_ne : S.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset S)⟩
  let score : Finset G → ℝ := fun S₀ ↦ (#(S₀ * T) : ℝ) - τ * (#S₀ : ℝ)
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := exists_max_image S.powerset score hpow_ne
  have hS₀_sub : S₀ ⊆ S := mem_powerset.mp hS₀_mem
  have hS₀_card : (#S₀ : ℝ) ≤ (#(S * T) : ℝ) / τ := by
    have h0 : score ∅ ≤ score S₀ := hS₀_max ∅ (mem_powerset.mpr (empty_subset S))
    simp only [score, empty_mul, card_empty, Nat.cast_zero, mul_zero, sub_self] at h0
    have hS₀_mul : (#(S₀ * T) : ℝ) ≤ (#(S * T) : ℝ) := by
      exact_mod_cast card_le_card (mul_subset_mul_right hS₀_sub)
    rw [le_div_iff₀ hτ]
    linarith
  have h_diff_le : ∀ s ∈ S \ S₀, (#(({s} * T) \ (S₀ * T)) : ℝ) ≤ τ := by
    intro s hs
    rw [mem_sdiff] at hs
    have hins_mem : insert s S₀ ∈ S.powerset :=
      mem_powerset.mpr (insert_subset_iff.mpr ⟨hs.1, hS₀_sub⟩)
    have hle := hS₀_max (insert s S₀) hins_mem
    have hcard_ins : #(insert s S₀) = #S₀ + 1 := card_insert_of_notMem hs.2
    have hmul_ins : (insert s S₀) * T = ({s} * T) ∪ (S₀ * T) := by
      rw [insert_eq, union_mul]
    have hcard_union : #((insert s S₀) * T) = #(S₀ * T) + #(({s} * T) \ (S₀ * T)) := by
      rw [hmul_ins, ← sdiff_union_self_eq_union,
        card_union_of_disjoint disjoint_sdiff_self_left, add_comm]
    dsimp [score] at hle
    rw [hcard_ins, hcard_union] at hle
    push_cast at hle
    linarith
  let Y : Finset G := X * S
  let Z : Finset G := X * S * T
  let A : Finset G := S \ S₀
  let C : Finset G := (S * T) \ (S₀ * T)
  have hXY : X * A ⊆ Y := mul_subset_mul_left sdiff_subset
  have hYZ : Y * T ⊆ Z := Subset.rfl
  have hX_le_Z : #X ≤ #Z := by
    calc #X ≤ #(X * (S * T)) := card_le_card_mul_of_nonempty (hS.mul hT)
      _ = #Z := by dsimp [Z]; rw [mul_assoc]
  have hY_le_Z : #Y ≤ #Z := card_le_card_mul_of_nonempty hT
  have hS_le_Z : #S ≤ #Z := by
    calc #S ≤ #(X * S) := card_le_mul_card_of_nonempty hX
      _ ≤ #(X * S * T) := card_le_card_mul_of_nonempty hT
  have hZ_pos : (0 : ℝ) < (#Z : ℝ) := Nat.cast_pos.mpr ((hX.mul hS).mul hT).card_pos
  have htri_count : (#{p ∈ X ×ˢ A ×ˢ T | p.2.1 * p.2.2 ∈ C} : ℝ) ≤
      (τ / (#Z : ℝ)) * (#X + #Y + #Z : ℝ) ^ 3 := by
    have hsub_tri : {p ∈ X ×ˢ A ×ˢ T | p.2.1 * p.2.2 ∈ C} ⊆
        (X ×ˢ A).biUnion fun xa ↦
          ({t ∈ T | xa.2 * t ∈ C}).image (fun t ↦ (xa.1, xa.2, t)) := by
      intro p hp
      rw [mem_filter, mem_product, mem_product] at hp
      refine mem_biUnion.mpr ⟨(p.1, p.2.1), mem_product.mpr ⟨hp.1.1, hp.1.2.1⟩, ?_⟩
      exact mem_image.mpr ⟨p.2.2, mem_filter.mpr ⟨hp.1.2.2, hp.2⟩, rfl⟩
    have hcard_fiber : ∀ s ∈ A, #{t ∈ T | s * t ∈ C} ≤ #(({s} * T) \ (S₀ * T)) := by
      intro s _
      refine card_le_card_of_injOn (fun t ↦ s * t) (fun t ht ↦ ?_)
        (fun t₁ _ t₂ _ heq ↦ mul_right_injective s heq)
      rw [mem_coe, mem_filter] at ht
      rw [mem_coe, mem_sdiff]
      exact ⟨mul_mem_mul (mem_singleton_self s) ht.1, (mem_sdiff.mp ht.2).2⟩
    have hnat_bound : (#{p ∈ X ×ˢ A ×ˢ T | p.2.1 * p.2.2 ∈ C} : ℝ) ≤
        τ * (#X : ℝ) * (#A : ℝ) := by
      calc (#{p ∈ X ×ˢ A ×ˢ T | p.2.1 * p.2.2 ∈ C} : ℝ)
          ≤ (#((X ×ˢ A).biUnion fun xa ↦
              ({t ∈ T | xa.2 * t ∈ C}).image (fun t ↦ (xa.1, xa.2, t))) : ℝ) := by
            exact_mod_cast card_le_card hsub_tri
        _ ≤ ∑ xa ∈ X ×ˢ A,
              (#(({t ∈ T | xa.2 * t ∈ C}).image (fun t ↦ (xa.1, xa.2, t))) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ xa ∈ X ×ˢ A, (#{t ∈ T | xa.2 * t ∈ C} : ℝ) := by
            refine sum_le_sum fun xa _ ↦ ?_
            exact_mod_cast card_image_le
        _ ≤ ∑ xa ∈ X ×ˢ A, (#(({xa.2} * T) \ (S₀ * T)) : ℝ) := by
            refine sum_le_sum fun xa hxa ↦ ?_
            exact_mod_cast hcard_fiber xa.2 (mem_product.mp hxa).2
        _ ≤ ∑ _ ∈ X ×ˢ A, τ := by
            refine sum_le_sum fun xa hxa ↦ h_diff_le xa.2 (mem_product.mp hxa).2
        _ = (#(X ×ˢ A) : ℝ) * τ := by simp
        _ = τ * (#X : ℝ) * (#A : ℝ) := by rw [card_product]; push_cast; ring
    have hA_le_Z : (#A : ℝ) ≤ (#Z : ℝ) := by
      exact_mod_cast (card_le_card (sdiff_subset : A ⊆ S)).trans hS_le_Z
    have hX_le_Z' : (#X : ℝ) ≤ (#Z : ℝ) := by exact_mod_cast hX_le_Z
    have hZ_le_sum : (#Z : ℝ) ≤ (#X + #Y + #Z : ℝ) := by
      have hx0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
      have hy0 : (0 : ℝ) ≤ #Y := Nat.cast_nonneg _
      linarith
    calc (#{p ∈ X ×ˢ A ×ˢ T | p.2.1 * p.2.2 ∈ C} : ℝ)
        ≤ τ * (#X : ℝ) * (#A : ℝ) := hnat_bound
      _ ≤ τ * (#Z : ℝ) * (#Z : ℝ) := by gcongr
      _ = (τ / (#Z : ℝ)) * (#Z : ℝ) ^ 3 := by field_simp
      _ ≤ (τ / (#Z : ℝ)) * (#X + #Y + #Z : ℝ) ^ 3 := by gcongr
  obtain ⟨A', hA'_sub, T', hT'_sub, C', hC'_sub, hcov, hbound⟩ :=
    exists_subsets_tripartite_mul_removal hX A T C hXY hYZ (div_pos hτ hZ_pos) htri_count
  let witnessS : G → G := fun u ↦ if h : u ∈ S * T then (mem_mul.mp h).choose else 1
  have hwitnessS_spec : ∀ u ∈ C', witnessS u ∈ S ∧ ∃ t ∈ T, witnessS u * t = u := by
    intro u hu
    have huST : u ∈ S * T := (mem_sdiff.mp (hC'_sub hu)).1
    dsimp [witnessS]
    simp only [huST, ↓reduceDIte]
    have hsp := (mem_mul.mp huST).choose_spec
    exact ⟨hsp.1, hsp.2.choose, hsp.2.choose_spec.1, hsp.2.choose_spec.2⟩
  let S' : Finset G := S₀ ∪ A' ∪ C'.image witnessS
  refine ⟨S', ?_, T', hT'_sub, ?_, ?_⟩
  · refine union_subset (union_subset hS₀_sub (hA'_sub.trans sdiff_subset)) ?_
    intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact (hwitnessS_spec u hu).1
  · refine Subset.antisymm ?_ (union_subset (mul_subset_mul_right ?_) (mul_subset_mul_left hT'_sub))
    · intro w hw
      by_cases hw₀ : w ∈ S₀ * T
      · exact mem_union_left _
          (mul_subset_mul_right (subset_union_left.trans subset_union_left) hw₀)
      · obtain ⟨s, hs, t, ht, rfl⟩ := mem_mul.mp hw
        have hsA : s ∈ A := mem_sdiff.mpr ⟨hs, fun hs₀ ↦ hw₀ (mul_mem_mul hs₀ ht)⟩
        have hstC : s * t ∈ C := mem_sdiff.mpr ⟨hw, hw₀⟩
        rcases hcov s hsA t ht hstC with hsA' | htT' | hstC'
        · exact mem_union_left _
            (mul_mem_mul (mem_union_left _ (mem_union_right _ hsA')) ht)
        · exact mem_union_right _ (mul_mem_mul hs htT')
        · obtain ⟨_, t', ht', hwt'⟩ := hwitnessS_spec (s * t) hstC'
          refine mem_union_left _ ?_
          rw [← hwt']
          exact mul_mem_mul (mem_union_right _ (mem_image_of_mem _ hstC')) ht'
    · refine union_subset (union_subset hS₀_sub (hA'_sub.trans sdiff_subset)) ?_
      intro s hs
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
      exact (hwitnessS_spec u hu).1
  · have hS'_card : (#S' : ℝ) ≤ (#S₀ : ℝ) + (#A' : ℝ) + (#C' : ℝ) := by
      have hnat : #S' ≤ #S₀ + #A' + #C' := by
        calc #S' ≤ #(S₀ ∪ A') + #(C'.image witnessS) := card_union_le _ _
          _ ≤ #S₀ + #A' + #C' := Nat.add_le_add (card_union_le _ _) card_image_le
      exact_mod_cast hnat
    have hsum_XYZ : (#X + #Y + #Z : ℝ) ≤ 3 * (#Z : ℝ) := by
      have hX' : (#X : ℝ) ≤ #Z := by exact_mod_cast hX_le_Z
      have hY' : (#Y : ℝ) ≤ #Z := by exact_mod_cast hY_le_Z
      linarith
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
    have heps_nonneg : 0 ≤ SimpleGraph.triangleRemovalEps (τ / (#Z : ℝ)) :=
      SimpleGraph.triangleRemovalEps_nonneg _
    have hbound' : (#A' + #T' + #C' : ℝ) ≤
        27 * SimpleGraph.triangleRemovalEps (τ / (#Z : ℝ)) * (#Z : ℝ) ^ 2 / (#X : ℝ) := by
      calc (#A' + #T' + #C' : ℝ)
          ≤ 3 * SimpleGraph.triangleRemovalEps (τ / (#Z : ℝ)) * (#X + #Y + #Z : ℝ) ^ 2 /
              (#X : ℝ) := hbound
        _ ≤ 3 * SimpleGraph.triangleRemovalEps (τ / (#Z : ℝ)) * (3 * (#Z : ℝ)) ^ 2 /
              (#X : ℝ) := by gcongr
        _ = 27 * SimpleGraph.triangleRemovalEps (τ / (#Z : ℝ)) * (#Z : ℝ) ^ 2 / (#X : ℝ) := by
            ring
    linarith

/-- **General Group Product-Set Saturation** (`o(|X * S * T| ^ 2 / |X|)` bound, Fox–Luo–Pham–Zhou):
for every `η > 0`, there exists `N₀ ≥ 1` such that for any group `G` and finite subsets
`S, T, X ⊆ G` with `N₀ ≤ #(X * S * T)`, there exist `S' ⊆ S` and `T' ⊆ T` satisfying
`S * T = S' * T ∪ S * T'` and `(#S' + #T' : ℝ) ≤ η * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ)`. -/
@[to_additive /-- **General Additive Group Sumset Saturation** (`o(|X + S + T| ^ 2 / |X|)` bound,
Fox–Luo–Pham–Zhou): for every `η > 0`, there exists `N₀ ≥ 1` such that for any additive group `G`
and finite subsets `S, T, X ⊆ G` with `N₀ ≤ #(X + S + T)`, there exist `S' ⊆ S` and `T' ⊆ T`
satisfying `S + T = S' + T ∪ S + T'` and
`(#S' + #T' : ℝ) ≤ η * (#(X + S + T) : ℝ) ^ 2 / (#X : ℝ)`. -/]
theorem exists_subsets_mul_eq_union_small {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (S T X : Finset G),
        N₀ ≤ #(X * S * T) →
          ∃ S' ⊆ S, ∃ T' ⊆ T,
            S * T = S' * T ∪ S * T' ∧
              (#S' + #T' : ℝ) ≤ η * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := by
  have htend := SimpleGraph.tendsto_triangleRemovalEps_nhdsWithin_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₀, hδ₀, hδ_spec⟩ := htend (η / 54) (by positivity)
  let τ : ℝ := max 1 (2 / η)
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ_inv : 1 / τ ≤ η / 2 := by
    have h2η : 2 / η ≤ τ := le_max_right _ _
    calc 1 / τ ≤ 1 / (2 / η) := one_div_le_one_div_of_le (by positivity) h2η
      _ = η / 2 := by field_simp
  refine ⟨max 1 (⌊τ / δ₀⌋₊ + 1), le_max_left _ _, fun {G} _ _ S T X hN ↦ ?_⟩
  have hZ_pos_nat : 1 ≤ #(X * S * T) := (le_max_left _ _).trans hN
  obtain ⟨z, hz⟩ := card_pos.mp hZ_pos_nat
  obtain ⟨xs, hxs, t₀, ht₀, _⟩ := mem_mul.mp hz
  obtain ⟨x₀, hx₀, s₀, hs₀, _⟩ := mem_mul.mp hxs
  have hX : X.Nonempty := ⟨x₀, hx₀⟩
  have hS : S.Nonempty := ⟨s₀, hs₀⟩
  have hT : T.Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨S', hS'_sub, T', hT'_sub, heq, hbound⟩ :=
    exists_subsets_mul_eq_union_of_pos hS hT hX hτ_pos
  have hZ_pos : (0 : ℝ) < (#(X * S * T) : ℝ) := Nat.cast_pos.mpr hZ_pos_nat
  have hZ_gt : τ / δ₀ < (#(X * S * T) : ℝ) := by
    have hfl : ⌊τ / δ₀⌋₊ + 1 ≤ #(X * S * T) := (le_max_right _ _).trans hN
    have h1 : τ / δ₀ < ((⌊τ / δ₀⌋₊ + 1 : ℕ) : ℝ) := Nat.lt_succ_floor _
    exact h1.trans_le (by exact_mod_cast hfl)
  have hδ_pos : 0 < τ / (#(X * S * T) : ℝ) := div_pos hτ_pos hZ_pos
  have hδ_lt : τ / (#(X * S * T) : ℝ) < δ₀ := by
    rw [div_lt_iff₀ hZ_pos]
    rw [div_lt_iff₀ hδ₀] at hZ_gt
    linarith
  have heps_lt : SimpleGraph.triangleRemovalEps (τ / (#(X * S * T) : ℝ)) < η / 54 := by
    have hdist := hδ_spec hδ_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt)
    have heps_pos : 0 < SimpleGraph.triangleRemovalEps (τ / (#(X * S * T) : ℝ)) :=
      SimpleGraph.triangleRemovalEps_pos hδ_pos
    simpa [Real.dist_eq, abs_of_pos heps_pos] using hdist
  have hX_le_Z : (#X : ℝ) ≤ (#(X * S * T) : ℝ) := by
    exact_mod_cast (show #X ≤ #(X * S * T) from by
      rw [mul_assoc]; exact card_le_card_mul_of_nonempty (hS.mul hT))
  have hST_le_Z : (#(S * T) : ℝ) ≤ (#(X * S * T) : ℝ) := by
    exact_mod_cast (show #(S * T) ≤ #(X * S * T) from by
      rw [mul_assoc]; exact card_le_mul_card_of_nonempty hX)
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hterm1 : (#(S * T) : ℝ) / τ ≤ (η / 2) * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := by
    calc (#(S * T) : ℝ) / τ
        = (1 / τ) * (#(S * T) : ℝ) := by ring
      _ ≤ (η / 2) * (#(X * S * T) : ℝ) := by gcongr
      _ = (η / 2) * (#(X * S * T) : ℝ) * (#X : ℝ) / (#X : ℝ) := by field_simp
      _ ≤ (η / 2) * (#(X * S * T) : ℝ) * (#(X * S * T) : ℝ) / (#X : ℝ) := by gcongr
      _ = (η / 2) * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := by ring
  have hterm2 : 27 * SimpleGraph.triangleRemovalEps (τ / (#(X * S * T) : ℝ)) *
      (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) ≤ (η / 2) * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := by
    have hle : 27 * SimpleGraph.triangleRemovalEps (τ / (#(X * S * T) : ℝ)) ≤ η / 2 := by linarith
    gcongr
  refine ⟨S', hS'_sub, T', hT'_sub, heq, ?_⟩
  calc (#S' + #T' : ℝ)
      ≤ (#(S * T) : ℝ) / τ +
          27 * SimpleGraph.triangleRemovalEps (τ / (#(X * S * T) : ℝ)) *
            (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := hbound
    _ ≤ (η / 2) * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) +
          (η / 2) * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := add_le_add hterm1 hterm2
    _ = η * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) := by ring

/-- **Finite-Group Product-Set Saturation** (`o(|G|)` bound): for every `η > 0`, there exists
`N₀ ≥ 1` such that for any finite group `G` of order at least `N₀` and any subsets `S, T ⊆ G`,
there exist `S' ⊆ S` and `T' ⊆ T` satisfying `S * T = S' * T ∪ S * T'` and
`#S' + #T' ≤ η * Fintype.card G`. -/
@[to_additive /-- **Finite-Group Sumset Saturation** (`o(|G|)` bound): for every `η > 0`, there
exists `N₀ ≥ 1` such that for any finite additive group `G` of order at least `N₀` and any subsets
`S, T ⊆ G`, there exist `S' ⊆ S` and `T' ⊆ T` satisfying `S + T = S' + T ∪ S + T'` and
`#S' + #T' ≤ η * Fintype.card G`. -/]
theorem exists_subsets_mul_eq_union_card_le {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S T : Finset G),
        N₀ ≤ Fintype.card G →
          ∃ S' ⊆ S, ∃ T' ⊆ T,
            S * T = S' * T ∪ S * T' ∧
              (#S' + #T' : ℝ) ≤ η * (Fintype.card G : ℝ) := by
  obtain ⟨N₀, hN₀, hmain⟩ := exists_subsets_mul_eq_union_small hη
  refine ⟨N₀, hN₀, fun {G} _ _ _ S T hcard ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, Subset.rfl, ∅, empty_subset T, by simp,
      by simp only [card_empty, Nat.cast_zero, add_zero]; positivity⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨∅, empty_subset S, ∅, Subset.rfl, by simp,
      by simp only [card_empty, Nat.cast_zero, add_zero]; positivity⟩
  have huniv : (Finset.univ : Finset G) * S * T = Finset.univ := by
    refine eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht⟩ := hT
    have hg : (g * t⁻¹ * s⁻¹) * s * t = g := by group
    rw [← hg]
    exact mul_mem_mul (mul_mem_mul (mem_univ _) hs) ht
  have hN : N₀ ≤ #((Finset.univ : Finset G) * S * T) := by simpa [huniv] using hcard
  obtain ⟨S', hS', T', hT', heq, hbound⟩ := hmain S T Finset.univ hN
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (hN₀.trans hcard)
  rw [huniv, card_univ] at hbound
  have hbound' : (#S' + #T' : ℝ) ≤ η * (Fintype.card G : ℝ) := by
    calc (#S' + #T' : ℝ)
        ≤ η * (Fintype.card G : ℝ) ^ 2 / (Fintype.card G : ℝ) := hbound
      _ = η * (Fintype.card G : ℝ) := by field_simp
  exact ⟨S', hS', T', hT', heq, hbound'⟩

end ProductSaturation

end Finset
