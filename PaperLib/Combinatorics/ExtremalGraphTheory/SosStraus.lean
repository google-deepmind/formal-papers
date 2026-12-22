/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module


public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import PaperLib.Analysis.Convex.NewtonMaclaurin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# The Sós–Straus Theorem and Clique-Lagrangians

This module develops clique polynomials, clique-Lagrangians, and the Sós–Straus (1982) theory
for finite simple graphs:

1. **Clique polynomials and clique-Lagrangians (`SimpleGraph`)**: `SimpleGraph.cliquePoly` and
   `SimpleGraph.cliqueLagrangian`, basic evaluations at `t = 0, 1, 2`, isomorphism invariance
   (`SimpleGraph.Iso.cliquePoly_eq`, `SimpleGraph.Iso.cliqueLagrangian_eq`), and existence of
   simplex maximizers (`SimpleGraph.exists_maximizer_cliquePoly`).
2. **The Sós–Straus theorem (`SimpleGraph`)**: exact evaluation
   `SimpleGraph.cliqueLagrangian_eq` (`λ_t(G) = C(ω(G), t) / ω(G)^t`), uniform maximum-clique
   achievers (`SimpleGraph.cliquePoly_uniform_maximumClique`), and characterization of
   clique-supported maximizers
   (`SimpleGraph.isMaximumClique_and_uniform_of_cliquePoly_eq_cliqueLagrangian`).
3. **Sós–Straus (1982) clique-counting, Zykov, Turán, and sharpness (`SimpleGraph`)**:
   - The **Sós–Straus weighted and counting inequalities**
     (`SimpleGraph.CliqueFree.cliquePoly_div_choose_pow_le`,
     `SimpleGraph.CliqueFree.cliquePoly_div_choose_rpow_le`,
     `SimpleGraph.CliqueFree.cliqueFinset_card_div_choose_rpow_le`): for any `K_{r+1}`-free
     graph and `1 ≤ s ≤ t ≤ r`, `(#C_t(G) / C(r, t))^(1/t) ≤ (#C_s(G) / C(r, s))^(1/s)`.
   - Simplex bound (`SimpleGraph.sos_straus_clique_bound`), **Zykov's theorem**
     (`SimpleGraph.card_cliqueFinset_le_of_cliqueFree`), **Turán's theorem**
     (`SimpleGraph.turan_card_edgeFinset_le_real`), exact equipartite/Turán sharpness
     (`SimpleGraph.card_cliqueFinset_completeEquipartiteGraph`,
     `SimpleGraph.cliqueLagrangian_turanGraph`), normalized Lagrangian monotonicity
     (`SimpleGraph.cliqueLagrangian_rpow_le`, `SimpleGraph.card_cliqueFinset_rpow_le`), and
     concrete non-vacuous witnesses (`SimpleGraph.cliqueLagrangian_top_fin_three_three`,
     `SimpleGraph.cliqueLagrangian_cycleGraph_five_two`,
     `SimpleGraph.card_cliqueFinset_turanGraph_six_three_three`,
     `SimpleGraph.cliqueFinset_card_div_choose_rpow_turanGraph_six_three`).

## Main declarations

- `SimpleGraph.cliquePoly`, `SimpleGraph.cliquePoly_def`, `SimpleGraph.cliquePoly_zero`,
  `SimpleGraph.cliquePoly_one`, `SimpleGraph.cliquePoly_two_eq_sum_edgeFinset`,
  `SimpleGraph.two_mul_cliquePoly_two`,
  `SimpleGraph.cliquePoly_of_cliqueFree`, `SimpleGraph.cliquePoly_bot`,
  `SimpleGraph.cliquePoly_smul`, `SimpleGraph.cliquePoly_nonneg`, `SimpleGraph.cliquePoly_mono`,
  `SimpleGraph.cliquePoly_eq_esymmSum_of_isClique`, `SimpleGraph.continuous_cliquePoly`,
  `SimpleGraph.Iso.cliquePoly_eq`
- `SimpleGraph.cliqueLagrangian`, `SimpleGraph.cliqueLagrangian_def`,
  `SimpleGraph.bddAbove_cliquePoly_simplex`, `SimpleGraph.cliquePoly_le_cliqueLagrangian`,
  `SimpleGraph.cliqueLagrangian_of_isEmpty`, `SimpleGraph.cliqueLagrangian_nonneg`,
  `SimpleGraph.cliqueLagrangian_zero`, `SimpleGraph.cliqueLagrangian_one`,
  `SimpleGraph.cliqueLagrangian_of_cliqueFree`, `SimpleGraph.cliqueLagrangian_bot`,
  `SimpleGraph.cliqueLagrangian_mono`, `SimpleGraph.Iso.cliqueLagrangian_eq`
- `SimpleGraph.exists_maximizer_cliquePoly`, `SimpleGraph.cliqueLagrangian_eq_of_nonempty`,
  `SimpleGraph.cliqueLagrangian_eq`, `SimpleGraph.cliquePoly_uniform_maximumClique`,
  `SimpleGraph.isMaximumClique_and_uniform_of_cliquePoly_eq_cliqueLagrangian`
- `SimpleGraph.CliqueFree.cliquePoly_div_choose_pow_le`,
  `SimpleGraph.CliqueFree.cliquePoly_div_choose_rpow_le`,
  `SimpleGraph.CliqueFree.cliqueFinset_card_div_choose_rpow_le`,
  `SimpleGraph.sos_straus_clique_bound`, `SimpleGraph.sos_straus_clique_bound_of_nonempty`,
  `SimpleGraph.card_cliqueFinset_le_cliqueLagrangian_mul_pow`,
  `SimpleGraph.card_cliqueFinset_le_of_cliqueFree`, `SimpleGraph.turan_card_edgeFinset_le_real`
- `SimpleGraph.cliqueFree_succ_completeEquipartiteGraph`,
  `SimpleGraph.card_cliqueFinset_completeEquipartiteGraph`,
  `SimpleGraph.card_cliqueFinset_completeEquipartiteGraph_real`,
  `SimpleGraph.cliqueNum_completeEquipartiteGraph`,
  `SimpleGraph.cliqueLagrangian_completeEquipartiteGraph`, `SimpleGraph.cliqueNum_turanGraph`,
  `SimpleGraph.cliqueLagrangian_turanGraph`, `SimpleGraph.cliqueLagrangian_rpow_le`,
  `SimpleGraph.card_cliqueFinset_rpow_le`
- Concrete witnesses: `SimpleGraph.cliqueLagrangian_top_fin_three_three`,
  `SimpleGraph.cliqueLagrangian_cycleGraph_five_two`,
  `SimpleGraph.card_cliqueFinset_turanGraph_six_three_three`,
  `SimpleGraph.cliqueFinset_card_div_choose_rpow_turanGraph_six_three`

## References

* Chunmeng Liu, Changjiang Bu, *A tensor's spectral bound on the clique number*,
  arXiv:2412.19481 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace SimpleGraph

/-! ### 1. Clique Polynomials and Clique-Lagrangians -/

section CliquePoly

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `t`-clique polynomial $\sum_{S \in \mathcal{K}_t(G)} \prod_{v \in S} x_v$ of a finite
simple graph `G`. -/
def cliquePoly (t : ℕ) (x : V → ℝ) : ℝ :=
  ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v

/-- Definitional unfolding of `SimpleGraph.cliquePoly`. -/
theorem cliquePoly_def (t : ℕ) (x : V → ℝ) :
    G.cliquePoly t x = ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v := rfl

/-- The `0`-clique polynomial equals `1` identically. -/
@[simp, grind =]
theorem cliquePoly_zero (x : V → ℝ) : G.cliquePoly 0 x = 1 := by
  have h0 : G.cliqueFinset 0 = {∅} :=
    Finset.coe_injective (by simp [coe_cliqueFinset, cliqueSet_zero])
  rw [cliquePoly_def, h0, Finset.sum_singleton, Finset.prod_empty]

/-- The `1`-clique polynomial equals the linear sum `∑ v, x v`. -/
@[simp, grind =]
theorem cliquePoly_one (x : V → ℝ) : G.cliquePoly 1 x = ∑ v : V, x v := by
  have h1 : G.cliqueFinset 1 = Finset.univ.map ⟨singleton, Finset.singleton_injective⟩ := by
    ext s
    simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, Finset.card_eq_one]
    exact ⟨fun ⟨_, v, h⟩ ↦ ⟨v, h.symm⟩, fun ⟨v, h⟩ ↦ ⟨by simp [← h], v, h.symm⟩⟩
  rw [cliquePoly_def, h1, Finset.sum_map]; simp

/-- Representation of `G.cliquePoly 2 x` as a sum over `G.edgeFinset`. -/
theorem cliquePoly_two_eq_sum_edgeFinset (x : V → ℝ) :
    G.cliquePoly 2 x =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ x u * x v, fun _ _ ↦ mul_comm _ _⟩ e := by
  rw [cliquePoly_def]
  refine (Finset.sum_nbij
    (fun e ↦ Sym2.lift ⟨fun u v ↦ ({u, v} : Finset V), fun _ _ ↦ Finset.pair_comm _ _⟩ e)
    ?_ ?_ ?_ ?_).symm
  · intro e he
    induction e with | _ u v
    rw [mem_edgeFinset, mem_edgeSet] at he
    refine mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ ?_, by simp [Finset.card_pair he.ne]⟩
    simp only [Sym2.lift_mk, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab, he, he.symm, absurd rfl hab]
  · intro e₁ _ e₂ _
    induction e₁ with | _ a b
    induction e₂ with | _ c d
    intro heq
    have hset : ({a, b} : Finset V) = {c, d} := heq
    have ha : a ∈ ({c, d} : Finset V) := hset ▸ by simp
    have hb : b ∈ ({c, d} : Finset V) := hset ▸ by simp
    have hc : c ∈ ({a, b} : Finset V) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Sym2.eq_swap]
  · intro s hs
    have hs' := mem_cliqueFinset_iff.mp (Finset.mem_coe.mp hs)
    rcases Finset.card_eq_two.mp hs'.card_eq with ⟨u, v, huv, rfl⟩
    refine ⟨s(u, v), ?_, rfl⟩
    rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
    exact hs'.isClique (by simp) (by simp) huv
  · intro e he
    induction e with | _ u v
    rw [mem_edgeFinset, mem_edgeSet] at he; simp [Finset.prod_pair he.ne]

/-- Twice `G.cliquePoly 2 x` equals the sum over ordered adjacent pairs `(u, v)`. -/
theorem two_mul_cliquePoly_two (x : V → ℝ) :
    2 * G.cliquePoly 2 x = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  rw [cliquePoly_two_eq_sum_edgeFinset]
  let E : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
      ∑ p ∈ E, x p.1 * x p.2 := by rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [h1, Finset.mul_sum]
  calc ∑ e ∈ G.edgeFinset,
        2 * Sym2.lift ⟨fun u v ↦ x u * x v, fun _ _ ↦ mul_comm _ _⟩ e
      = ∑ e ∈ G.edgeFinset, ∑ p ∈ E with s(p.1, p.2) = e, x p.1 * x p.2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e with | _ u v
        have huv : G.Adj u v := by simpa [mem_edgeFinset, mem_edgeSet] using he
        have hne : (u, v) ≠ (v, u) := fun h ↦ huv.ne (congrArg Prod.fst h)
        have hfib : E.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)
            fun ⟨rfl, rfl⟩ ↦ ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hfib, Finset.sum_pair hne]; simp only [Sym2.lift_mk]; ring
    _ = ∑ p ∈ E, x p.1 * x p.2 :=
        Finset.sum_fiberwise_of_maps_to (s := E) (t := G.edgeFinset)
          (g := fun p : V × V ↦ s(p.1, p.2))
          (fun p hp ↦ by simpa [E, mem_edgeFinset, mem_edgeSet] using (Finset.mem_filter.mp hp).2)
          (fun p ↦ x p.1 * x p.2)

/-- If `G` is `K_t`-free, its `t`-clique polynomial vanishes identically. -/
@[simp, grind =]
theorem cliquePoly_of_cliqueFree {t : ℕ} (hG : G.CliqueFree t) (x : V → ℝ) :
    G.cliquePoly t x = 0 := by simp [cliquePoly_def, hG.cliqueFinset]

/-- On the edgeless graph `⊥`, `cliquePoly t` vanishes for every `t ≥ 2`. -/
theorem cliquePoly_bot {t : ℕ} (ht : 2 ≤ t) (x : V → ℝ) :
    (⊥ : SimpleGraph V).cliquePoly t x = 0 := cliquePoly_of_cliqueFree _ (cliqueFree_bot ht) x

/-- Homogeneity of degree `t` for `SimpleGraph.cliquePoly`. -/
theorem cliquePoly_smul (t : ℕ) (c : ℝ) (x : V → ℝ) :
    G.cliquePoly t (c • x) = c ^ t * G.cliquePoly t x := by
  rw [cliquePoly_def, cliquePoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      (mem_cliqueFinset_iff.mp hs).card_eq]

/-- Nonnegativity of `G.cliquePoly t x` on nonnegative weights `x`. -/
theorem cliquePoly_nonneg (t : ℕ) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ G.cliquePoly t x :=
  Finset.sum_nonneg fun _s _ ↦ Finset.prod_nonneg fun v _ ↦ hx v

/-- Subgraph monotonicity of `cliquePoly t` on nonnegative weights. -/
theorem cliquePoly_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hGH : G ≤ H) (t : ℕ)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : G.cliquePoly t x ≤ H.cliquePoly t x := by
  rw [cliquePoly_def, cliquePoly_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hs ↦ mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hs).mono hGH))
    fun _ _ _ ↦ Finset.prod_nonneg fun v _ ↦ hx v

/-- When `x` is supported on a clique `A`, `G.cliquePoly t x` reduces to `A.esymmSum t x`. -/
theorem cliquePoly_eq_esymmSum_of_isClique {A : Finset V} (hA : G.IsClique (A : Set V)) (t : ℕ)
    {x : V → ℝ} (hx : ∀ v ∉ A, x v = 0) : G.cliquePoly t x = A.esymmSum t x := by
  rw [cliquePoly_def, Finset.esymmSum_def]
  have hsub : A.powersetCard t ⊆ G.cliqueFinset t := fun s hs ↦ by
    rw [Finset.mem_powersetCard] at hs
    exact mem_cliqueFinset_iff.mpr ⟨hA.subset (Finset.coe_subset.mpr hs.1), hs.2⟩
  refine (Finset.sum_subset hsub fun s hs hnot ↦ ?_).symm
  have hnsub : ¬ s ⊆ A := fun hsub' ↦
    hnot (Finset.mem_powersetCard.mpr ⟨hsub', (mem_cliqueFinset_iff.mp hs).card_eq⟩)
  rcases Finset.not_subset.mp hnsub with ⟨v, hvs, hvA⟩
  exact Finset.prod_eq_zero hvs (hx v hvA)

/-- Continuity of `x ↦ G.cliquePoly t x` on `V → ℝ`. -/
theorem continuous_cliquePoly (t : ℕ) : Continuous (fun x : V → ℝ ↦ G.cliquePoly t x) := by
  unfold cliquePoly; fun_prop

end CliquePoly

/-- Invariance of `SimpleGraph.cliquePoly` under graph isomorphisms. -/
theorem Iso.cliquePoly_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (t : ℕ) (x : W → ℝ) :
    G.cliquePoly t (x ∘ e) = H.cliquePoly t x := by
  rw [cliquePoly_def, cliquePoly_def]
  refine Finset.sum_nbij (Finset.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    have hs' := mem_cliqueFinset_iff.mp hs
    refine mem_cliqueFinset_iff.mpr
      ⟨fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, by rw [Finset.card_map, hs'.card_eq]⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hw₁) with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hw₂) with ⟨v₂, hv₂, rfl⟩
    exact e.map_rel_iff.mpr (hs'.isClique hv₁ hv₂ fun heq ↦ hne (congrArg e heq))
  · intro s₁ _ s₂ _ h; exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro s' hs'
    have hs'' := mem_cliqueFinset_iff.mp (Finset.mem_coe.mp hs')
    refine ⟨s'.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · refine mem_cliqueFinset_iff.mpr
        ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, by rw [Finset.card_map, hs''.card_eq]⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hv₁) with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hv₂) with ⟨w₂, hw₂, rfl⟩
      exact e.symm.map_rel_iff.mpr (hs''.isClique hw₁ hw₂ fun heq ↦ hne (congrArg e.symm heq))
    · ext w
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨w', hw', rfl⟩, h⟩ ↦ by simpa [← h] using hw',
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
  · intro s _; simp

section CliqueLagrangian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `t`-clique Lagrangian $\lambda_t(G) = \sup_{x \in \Delta_V} P_{G, t}(x)$ over the
standard simplex $\Delta_V$. -/
def cliqueLagrangian (t : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ y = G.cliquePoly t x}

/-- Definitional unfolding of `SimpleGraph.cliqueLagrangian`. -/
theorem cliqueLagrangian_def (t : ℕ) :
    G.cliqueLagrangian t =
      sSup {y : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ y = G.cliquePoly t x} := rfl

private lemma dirac_simplex (v₀ : V) :
    let x₀ : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
    (∀ v, 0 ≤ x₀ v) ∧ ∑ v, x₀ v = 1 :=
  ⟨fun v ↦ by dsimp; split_ifs <;> norm_num, by simp⟩

/-- Boundedness above of the `t`-clique polynomial on the standard simplex. -/
theorem bddAbove_cliquePoly_simplex (t : ℕ) :
    BddAbove {y : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ y = G.cliquePoly t x} := by
  refine ⟨((G.cliqueFinset t).card : ℝ), ?_⟩
  rintro y ⟨x, hx0, hx1, rfl⟩
  have hle : ∀ v, x v ≤ 1 := fun v ↦
    (Finset.single_le_sum (fun w _ ↦ hx0 w) (Finset.mem_univ v)).trans_eq hx1
  rw [cliquePoly_def]
  calc ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v
      ≤ ∑ _s ∈ G.cliqueFinset t, (1 : ℝ) :=
        Finset.sum_le_sum fun s _ ↦ Finset.prod_le_one₀ (fun v _ ↦ hx0 v) fun v _ ↦ hle v
    _ = ((G.cliqueFinset t).card : ℝ) := by simp

/-- Every simplex evaluation `G.cliquePoly t x` is bounded above by `G.cliqueLagrangian t`. -/
theorem cliquePoly_le_cliqueLagrangian (t : ℕ) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∑ v, x v = 1) : G.cliquePoly t x ≤ G.cliqueLagrangian t :=
  le_csSup (G.bddAbove_cliquePoly_simplex t) ⟨x, hx0, hx1, rfl⟩

/-- On an empty vertex type, `G.cliqueLagrangian t = 0`. -/
@[simp, grind =]
theorem cliqueLagrangian_of_isEmpty [IsEmpty V] (t : ℕ) : G.cliqueLagrangian t = 0 := by
  have hset : {y : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ y = G.cliquePoly t x} = ∅ := by
    ext y; simp [Finset.univ_eq_empty]
  rw [cliqueLagrangian_def, hset]; simp

/-- Nonnegativity of `G.cliqueLagrangian t` for every `G` and `t`. -/
theorem cliqueLagrangian_nonneg (t : ℕ) : 0 ≤ G.cliqueLagrangian t := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    obtain ⟨hx0, hx1⟩ := dirac_simplex v₀
    exact (G.cliquePoly_nonneg t hx0).trans (G.cliquePoly_le_cliqueLagrangian t hx0 hx1)
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp

/-- On a nonempty vertex type, `G.cliqueLagrangian 0 = 1`. -/
@[simp, grind =]
theorem cliqueLagrangian_zero [Nonempty V] : G.cliqueLagrangian 0 = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨hx0, hx1⟩ := dirac_simplex v₀
  exact le_antisymm
    (csSup_le ⟨1, _, hx0, hx1, by simp⟩ fun y ⟨x, _, _, hy⟩ ↦ by rw [hy]; simp)
    (by simpa using G.cliquePoly_le_cliqueLagrangian 0 hx0 hx1)

/-- On a nonempty vertex type, `G.cliqueLagrangian 1 = 1`. -/
@[simp, grind =]
theorem cliqueLagrangian_one [Nonempty V] : G.cliqueLagrangian 1 = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨hx0, hx1⟩ := dirac_simplex v₀
  exact le_antisymm
    (csSup_le ⟨1, _, hx0, hx1, by simp [hx1]⟩ fun y ⟨x, _, hx1', hy⟩ ↦ by rw [hy]; simp [hx1'])
    (by simpa [hx1] using G.cliquePoly_le_cliqueLagrangian 1 hx0 hx1)

/-- If `G` is `K_t`-free, then `G.cliqueLagrangian t = 0`. -/
@[simp, grind =]
theorem cliqueLagrangian_of_cliqueFree {t : ℕ} (hG : G.CliqueFree t) :
    G.cliqueLagrangian t = 0 := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    obtain ⟨hx0, hx1⟩ := dirac_simplex v₀
    exact le_antisymm
      (csSup_le ⟨0, _, hx0, hx1, by simp [hG]⟩ fun y ⟨x, _, _, hy⟩ ↦ by rw [hy]; simp [hG])
      (G.cliqueLagrangian_nonneg t)
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp

/-- For `t ≥ 2`, the edgeless graph `⊥` has `cliqueLagrangian t = 0`. -/
theorem cliqueLagrangian_bot {t : ℕ} (ht : 2 ≤ t) : (⊥ : SimpleGraph V).cliqueLagrangian t = 0 :=
  cliqueLagrangian_of_cliqueFree _ (cliqueFree_bot ht)

/-- Subgraph monotonicity of `cliqueLagrangian t`. -/
theorem cliqueLagrangian_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hGH : G ≤ H) (t : ℕ) :
    G.cliqueLagrangian t ≤ H.cliqueLagrangian t := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    obtain ⟨hx0, hx1⟩ := dirac_simplex v₀
    refine csSup_le ⟨G.cliquePoly t _, _, hx0, hx1, rfl⟩ ?_
    rintro y ⟨x, hx0', hx1', rfl⟩
    exact (G.cliquePoly_mono hGH t hx0').trans (H.cliquePoly_le_cliqueLagrangian t hx0' hx1')
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp

end CliqueLagrangian

/-- Invariance of `SimpleGraph.cliqueLagrangian` under graph isomorphisms. -/
theorem Iso.cliqueLagrangian_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (t : ℕ) :
    G.cliqueLagrangian t = H.cliqueLagrangian t := by
  have hset : {y : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ y = G.cliquePoly t x} =
      {y : ℝ | ∃ z : W → ℝ, (∀ w, 0 ≤ z w) ∧ ∑ w, z w = 1 ∧ y = H.cliquePoly t z} := by
    ext y
    constructor
    · rintro ⟨x, hx0, hx1, rfl⟩
      exact ⟨x ∘ e.symm, fun w ↦ hx0 _,
        by simpa [Function.comp_def] using (Equiv.sum_comp e.symm.toEquiv x).trans hx1,
        by simpa [Function.comp_def] using (Iso.cliquePoly_eq e.symm t x).symm⟩
    · rintro ⟨z, hz0, hz1, rfl⟩
      exact ⟨z ∘ e, fun v ↦ hz0 _,
        by simpa [Function.comp_def] using (Equiv.sum_comp e.toEquiv z).trans hz1,
        (Iso.cliquePoly_eq e t z).symm⟩
  simp only [cliqueLagrangian_def, hset]

/-! ### 2. The Sós–Straus Theorem and Simplex Maximizers -/

section SosStrausProof

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma isCompact_simplex {W : Type*} [Fintype W] :
    IsCompact {x : W → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : W ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed1 : IsClosed {x : W → ℝ | ∀ v, 0 ≤ x v} := by
    rw [show {x : W → ℝ | ∀ v, 0 ≤ x v} = ⋂ v : W, {x : W → ℝ | 0 ≤ x v} by ext x; simp]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
  have hclosed2 : IsClosed {x : W → ℝ | ∑ v : W, x v = 1} := by
    refine isClosed_eq ?_ continuous_const; fun_prop
  refine hbox.of_isClosed_subset (hclosed1.inter hclosed2) ?_
  rintro x ⟨hx0, hx1⟩ v _
  exact ⟨hx0 v, (Finset.single_le_sum (fun w _ ↦ hx0 w) (Finset.mem_univ v)).trans_eq hx1⟩

/-- Every nonempty finite simple graph admits a simplex maximizer for `G.cliquePoly t`. -/
theorem exists_maximizer_cliquePoly [Nonempty V] (t : ℕ) :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ G.cliquePoly t x = G.cliqueLagrangian t := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨hx₀0, hx₀1⟩ := dirac_simplex v₀
  obtain ⟨x, hxS, hmax⟩ := (isCompact_simplex (W := V)).exists_isMaxOn ⟨_, ⟨hx₀0, hx₀1⟩⟩
    (G.continuous_cliquePoly t).continuousOn
  refine ⟨x, hxS.1, hxS.2, le_antisymm (G.cliquePoly_le_cliqueLagrangian t hxS.1 hxS.2) ?_⟩
  exact csSup_le ⟨G.cliquePoly t _, _, hx₀0, hx₀1, rfl⟩ fun _ ⟨z, hz0, hz1, hz⟩ ↦
    hz ▸ hmax ⟨hz0, hz1⟩

private lemma simplex_shift {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    {u v : V} (huv : u ≠ v) (δ : ℝ) (huδ : 0 ≤ x u + δ) (hvδ : 0 ≤ x v - δ) :
    let x' := Function.update (Function.update x u (x u + δ)) v (x v - δ)
    (∀ w, 0 ≤ x' w) ∧ ∑ w, x' w = 1 := by
  intro x'
  refine ⟨fun w ↦ ?_, ?_⟩
  · by_cases hwv : w = v
    · subst hwv; simpa [x'] using hvδ
    · by_cases hwu : w = u
      · subst hwu; simpa [x', Function.update_of_ne huv] using huδ
      · simpa [x', Function.update_of_ne hwv, Function.update_of_ne hwu] using hx0 w
  · have hsum_u : ∑ w, Function.update x u (x u + δ) w = 1 + δ := by
      have h1 := Finset.add_sum_erase Finset.univ (Function.update x u (x u + δ))
        (Finset.mem_univ u)
      have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ u)
      have hcongr : ∑ w ∈ Finset.univ.erase u, Function.update x u (x u + δ) w =
          ∑ w ∈ Finset.univ.erase u, x w :=
        Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
      simp only [Function.update_self] at h1; linarith
    have h1 := Finset.add_sum_erase Finset.univ x' (Finset.mem_univ v)
    have h2 := Finset.add_sum_erase Finset.univ (Function.update x u (x u + δ))
      (Finset.mem_univ v)
    have hcongr : ∑ w ∈ Finset.univ.erase v, x' w =
        ∑ w ∈ Finset.univ.erase v, Function.update x u (x u + δ) w :=
      Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
    have hxv : Function.update x u (x u + δ) v = x v := Function.update_of_ne huv.symm _ _
    have hxv' : x' v = x v - δ := Function.update_self _ _ _
    linarith

private lemma cliquePoly_update₂_not_adj {t : ℕ} {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    (x : V → ℝ) (a b : ℝ) :
    G.cliquePoly t (Function.update (Function.update x u a) v b) - G.cliquePoly t x =
      (a - x u) * (∑ s ∈ (G.cliqueFinset t).filter (u ∈ ·), ∏ w ∈ s.erase u, x w) +
      (b - x v) * (∑ s ∈ (G.cliqueFinset t).filter (v ∈ ·), ∏ w ∈ s.erase v, x w) := by
  let x' : V → ℝ := Function.update (Function.update x u a) v b
  have hx'u : x' u = a := by simp [x', Function.update_of_ne huv]
  have hx'v : x' v = b := by simp [x']
  have hx'w : ∀ w, w ≠ u → w ≠ v → x' w = x w := fun w hwu hwv ↦ by
    simp [x', Function.update_of_ne hwu, Function.update_of_ne hwv]
  let Pu := (G.cliqueFinset t).filter (u ∈ ·)
  let Pv := (G.cliqueFinset t).filter (v ∈ ·)
  let P0 := (G.cliqueFinset t).filter fun s ↦ u ∉ s ∧ v ∉ s
  have hdisj_uv : Disjoint Pu Pv := Finset.disjoint_left.mpr fun s hsu hsv ↦
    hadj ((mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hsu).1).isClique
      (Finset.mem_filter.mp hsu).2 (Finset.mem_filter.mp hsv).2 huv)
  have hdisj_uv0 : Disjoint (Pu ∪ Pv) P0 := Finset.disjoint_left.mpr fun s hs1 hs0 ↦ by
    have h0 := (Finset.mem_filter.mp hs0).2
    rcases Finset.mem_union.mp hs1 with h | h
    · exact h0.1 (Finset.mem_filter.mp h).2
    · exact h0.2 (Finset.mem_filter.mp h).2
  have hunion : Pu ∪ Pv ∪ P0 = G.cliqueFinset t := by
    ext s; simp only [Pu, Pv, P0, Finset.mem_union, Finset.mem_filter]; tauto
  have hsplit : ∀ f : V → ℝ, G.cliquePoly t f =
      (∑ s ∈ Pu, ∏ w ∈ s, f w) + (∑ s ∈ Pv, ∏ w ∈ s, f w) + ∑ s ∈ P0, ∏ w ∈ s, f w := fun f ↦ by
    rw [cliquePoly_def, ← hunion, Finset.sum_union hdisj_uv0, Finset.sum_union hdisj_uv]
  have hPu : ∑ s ∈ Pu, ∏ w ∈ s, x' w = a * ∑ s ∈ Pu, ∏ w ∈ s.erase u, x w := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsv : v ∉ s := fun hv ↦ (Finset.disjoint_left.mp hdisj_uv hs)
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hv⟩)
    rw [← Finset.mul_prod_erase s x' (Finset.mem_filter.mp hs).2, hx'u]
    exact congrArg _ (Finset.prod_congr rfl fun w hw ↦ hx'w w (Finset.mem_erase.mp hw).1
      fun heq ↦ hsv (heq ▸ Finset.erase_subset u s hw))
  have hPv : ∑ s ∈ Pv, ∏ w ∈ s, x' w = b * ∑ s ∈ Pv, ∏ w ∈ s.erase v, x w := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsu : u ∉ s := fun hu ↦ (Finset.disjoint_right.mp hdisj_uv hs)
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hu⟩)
    rw [← Finset.mul_prod_erase s x' (Finset.mem_filter.mp hs).2, hx'v]
    exact congrArg _ (Finset.prod_congr rfl fun w hw ↦ hx'w w
      (fun heq ↦ hsu (heq ▸ Finset.erase_subset v s hw)) (Finset.mem_erase.mp hw).1)
  have hP0 : ∑ s ∈ P0, ∏ w ∈ s, x' w = ∑ s ∈ P0, ∏ w ∈ s, x w :=
    Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun w hw ↦
      have h := (Finset.mem_filter.mp hs).2
      hx'w w (fun heq ↦ h.1 (heq ▸ hw)) (fun heq ↦ h.2 (heq ▸ hw))
  have hPu0 : ∑ s ∈ Pu, ∏ w ∈ s, x w = x u * ∑ s ∈ Pu, ∏ w ∈ s.erase u, x w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦
      (Finset.mul_prod_erase s x (Finset.mem_filter.mp hs).2).symm
  have hPv0 : ∑ s ∈ Pv, ∏ w ∈ s, x w = x v * ∑ s ∈ Pv, ∏ w ∈ s.erase v, x w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦
      (Finset.mul_prod_erase s x (Finset.mem_filter.mp hs).2).symm
  rw [hsplit x', hsplit x, hPu, hPv, hP0, hPu0, hPv0]; ring

private lemma choose_div_pow_eq_prod {r t : ℕ} (hr : 1 ≤ r) :
    (r.choose t : ℝ) / (r : ℝ) ^ t =
      (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have hdesc : (r.descFactorial t : ℝ) = ∏ i ∈ Finset.range t, ((r : ℝ) - (i : ℝ)) := by
    by_cases htr : t ≤ r
    · rw [Nat.descFactorial_eq_prod_range]; push_cast
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)).symm
  have hmul : (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r : ℝ))) * (r : ℝ) ^ t =
      ∏ i ∈ Finset.range t, ((r : ℝ) - (i : ℝ)) := by
    rw [show (r : ℝ) ^ t = ∏ _i ∈ Finset.range t, (r : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hr_ne]
  have hch : (r.choose t : ℝ) * (t.factorial : ℝ) = (r.descFactorial t : ℝ) := by
    exact_mod_cast (mul_comm (r.choose t) t.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose r t).symm
  have hprod : (r.choose t : ℝ) * (t.factorial : ℝ) =
      (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r : ℝ))) * (r : ℝ) ^ t := by rw [hch, hdesc, hmul]
  calc (r.choose t : ℝ) / (r : ℝ) ^ t
      = ((r.choose t : ℝ) * (t.factorial : ℝ)) / ((t.factorial : ℝ) * (r : ℝ) ^ t) := by
          field_simp [hr_ne, hfac_ne]
    _ = ((∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r : ℝ))) * (r : ℝ) ^ t) /
          ((t.factorial : ℝ) * (r : ℝ) ^ t) := by rw [hprod]
    _ = (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r : ℝ)) := by
          field_simp [hr_ne, hfac_ne]

private lemma choose_div_pow_mono {r r' t : ℕ} (hr1 : 1 ≤ r) (hrr' : r ≤ r') :
    (r.choose t : ℝ) / (r : ℝ) ^ t ≤ (r'.choose t : ℝ) / (r' : ℝ) ^ t := by
  by_cases htr : t ≤ r
  · rw [choose_div_pow_eq_prod hr1, choose_div_pow_eq_prod (hr1.trans hrr')]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (by positivity)
    · intro i hi
      have hir : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le.trans htr
      linarith [div_le_one_of_le₀ hir (Nat.cast_pos.mpr hr1).le]
    · intro i _; gcongr
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]; positivity

private lemma choose_div_pow_strictMono {r r' t : ℕ} (ht2 : 2 ≤ t) (htr : t ≤ r) (hrr' : r < r') :
    (r.choose t : ℝ) / (r : ℝ) ^ t < (r'.choose t : ℝ) / (r' : ℝ) ^ t := by
  have hr1 : 1 ≤ r := by omega
  rw [choose_div_pow_eq_prod hr1, choose_div_pow_eq_prod (hr1.trans hrr'.le)]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hpos : ∀ i ∈ Finset.range t, 0 < 1 - (i : ℝ) / (r : ℝ) := fun i hi ↦ by
    have hir : (i : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).trans_le htr
    linarith [(div_lt_one (Nat.cast_pos.mpr hr1)).mpr hir]
  have h1mem : 1 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hrr'_r : (r : ℝ) < (r' : ℝ) := by exact_mod_cast hrr'
  have h1pos : 0 ≤ 1 - (1 : ℝ) / (r : ℝ) := by
    have h := hpos 1 h1mem; simpa using h.le
  have h1lt : 1 - (1 : ℝ) / (r : ℝ) < 1 - (1 : ℝ) / (r' : ℝ) := by gcongr
  have hprod_le : ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r : ℝ)) ≤
      ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r' : ℝ)) :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hpos i (Finset.erase_subset 1 _ hi)).le)
      (fun i _ ↦ by gcongr)
  have hprod_pos : 0 < ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r' : ℝ)) :=
    Finset.prod_pos fun i hi ↦ (hpos i (Finset.erase_subset 1 _ hi)).trans_le (by gcongr)
  have hsplit_r : ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r : ℝ)) =
      (1 - (1 : ℝ) / (r : ℝ)) * ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r : ℝ)) := by
    simpa using (Finset.mul_prod_erase (Finset.range t)
      (fun i ↦ 1 - (i : ℝ) / (r : ℝ)) h1mem).symm
  have hsplit_r' : ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (r' : ℝ)) =
      (1 - (1 : ℝ) / (r' : ℝ)) * ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r' : ℝ)) := by
    simpa using (Finset.mul_prod_erase (Finset.range t)
      (fun i ↦ 1 - (i : ℝ) / (r' : ℝ)) h1mem).symm
  rw [hsplit_r, hsplit_r']
  calc (1 - (1 : ℝ) / (r : ℝ)) *
        ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r : ℝ))
      ≤ (1 - (1 : ℝ) / (r : ℝ)) *
          ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r' : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le h1pos
    _ < (1 - (1 : ℝ) / (r' : ℝ)) *
          ∏ i ∈ (Finset.range t).erase 1, (1 - (i : ℝ) / (r' : ℝ)) :=
        mul_lt_mul_of_pos_right h1lt hprod_pos

private lemma cliquePoly_uniform_isClique {K : Finset V} (hK : G.IsClique (K : Set V))
    (hKne : K.Nonempty) (t : ℕ) :
    let x₀ : V → ℝ := fun v ↦ if v ∈ K then 1 / (K.card : ℝ) else 0
    (∀ v, 0 ≤ x₀ v) ∧ ∑ v, x₀ v = 1 ∧
      G.cliquePoly t x₀ = (K.card.choose t : ℝ) / (K.card : ℝ) ^ t := by
  intro x₀
  have hK_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr hKne.card_pos
  refine ⟨fun v ↦ by dsimp [x₀]; split_ifs <;> positivity, ?_, ?_⟩
  · simp [x₀, hK_pos.ne']
  · rw [G.cliquePoly_eq_esymmSum_of_isClique hK t fun v hv ↦ by simp [x₀, hv],
      Finset.esymmSum_congr K t (y := fun _ ↦ 1 / (K.card : ℝ)) fun v hv ↦ by simp [x₀, hv],
      Finset.esymmSum_const, one_div, inv_pow, div_eq_mul_inv]

/-- **The Sós–Straus Theorem** (nonempty vertex type):
`G.cliqueLagrangian t = (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t`. -/
theorem cliqueLagrangian_eq_of_nonempty [Nonempty V] (t : ℕ) :
    G.cliqueLagrangian t = (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t := by
  rcases lt_trichotomy t 1 with ht0 | rfl | _
  · have ht : t = 0 := by omega
    subst ht; simp
  · have hpos : (G.cliqueNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.cliqueNum_ne_zero_of_finite
    simp [div_self hpos]
  · have hlower : (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t ≤ G.cliqueLagrangian t := by
      obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
      have hKne : K.Nonempty := Finset.card_pos.mp (hK.card_eq.symm ▸
        Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
      obtain ⟨hx0, hx1, hpoly⟩ := G.cliquePoly_uniform_isClique hK.isClique hKne t
      rw [← hK.card_eq]
      exact hpoly ▸ G.cliquePoly_le_cliqueLagrangian t hx0 hx1
    have hupper : G.cliqueLagrangian t ≤ (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t := by
      let P : ℕ → Prop := fun n ↦ ∃ x : V → ℝ,
        (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ G.cliquePoly t x = G.cliqueLagrangian t ∧
          (Finset.univ.filter fun v ↦ 0 < x v).card = n
      have hP : ∃ n, P n := by
        obtain ⟨x, hx0, hx1, hmax⟩ := G.exists_maximizer_cliquePoly t
        exact ⟨_, x, hx0, hx1, hmax, rfl⟩
      classical
      obtain ⟨x, hx0, hx1, hmax, hcard⟩ := Nat.find_spec hP
      have hmin : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → ∑ v, y v = 1 →
          G.cliquePoly t y = G.cliqueLagrangian t →
          (Finset.univ.filter fun v ↦ 0 < x v).card ≤ (Finset.univ.filter fun v ↦ 0 < y v).card :=
        fun y hy0 hy1 hymax ↦ hcard ▸ Nat.find_min' hP ⟨y, hy0, hy1, hymax, rfl⟩
      let A : Finset V := Finset.univ.filter fun v ↦ 0 < x v
      have hA_clique : G.IsClique (A : Set V) := by
        intro u hu v hv huv
        by_contra hadj
        let C : V → ℝ := fun w ↦ ∑ s ∈ (G.cliqueFinset t).filter (w ∈ ·), ∏ z ∈ s.erase w, x z
        have hstep : ∀ a b : V, a ∈ A → b ∈ A → a ≠ b → ¬ G.Adj a b → C a ≤ C b → False := by
          intro a b ha hb hab hadj_ab hle
          have ha_pos : 0 < x a := (Finset.mem_filter.mp ha).2
          rcases lt_or_eq_of_le hle with hlt | heq
          · obtain ⟨hx'0, hx'1⟩ :=
              simplex_shift hx0 hx1 hab (-x a) (by linarith) (by linarith [hx0 b])
            have hdiff :=
              G.cliquePoly_update₂_not_adj (t := t) hab hadj_ab x (x a + -x a) (x b - -x a)
            have hpos : 0 < G.cliquePoly t
                (Function.update (Function.update x a (x a + -x a)) b (x b - -x a)) -
                G.cliquePoly t x := by
              rw [hdiff]
              exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha_pos) (sub_neg.mpr hlt) |> fun h ↦ by
                linarith
            linarith [G.cliquePoly_le_cliqueLagrangian t hx'0 hx'1]
          · obtain ⟨hx'0, hx'1⟩ :=
              simplex_shift hx0 hx1 hab (x b) (by linarith [hx0 b]) (by linarith)
            let x' := Function.update (Function.update x a (x a + x b)) b (x b - x b)
            have hpoly_eq : G.cliquePoly t x' = G.cliqueLagrangian t := by
              have hdiff :=
                G.cliquePoly_update₂_not_adj (t := t) hab hadj_ab x (x a + x b) (x b - x b)
              change G.cliquePoly t x' - G.cliquePoly t x = (x a + x b - x a) * C a +
                (x b - x b - x b) * C b at hdiff
              rw [heq] at hdiff; rw [← hmax]; linarith
            have hsupp_sub : (Finset.univ.filter fun w ↦ 0 < x' w) ⊆ A.erase b := by
              intro w hw
              have hw_pos : 0 < x' w := (Finset.mem_filter.mp hw).2
              have hwb : w ≠ b := fun heq' ↦ by subst heq'; simp [x'] at hw_pos
              refine Finset.mem_erase.mpr ⟨hwb, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
              by_cases hwa : w = a
              · subst hwa; exact ha_pos
              · simpa [x', Function.update_of_ne hwb, Function.update_of_ne hwa] using hw_pos
            have hlt_card : (Finset.univ.filter fun w ↦ 0 < x' w).card < A.card :=
              (Finset.card_le_card hsupp_sub).trans_lt (Finset.card_erase_lt_of_mem hb)
            exact absurd (hmin x' hx'0 hx'1 hpoly_eq) (not_le_of_gt hlt_card)
        rcases le_total (C u) (C v) with hle | hle
        · exact hstep u v (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) huv hadj hle
        · exact hstep v u (Finset.mem_coe.mp hv) (Finset.mem_coe.mp hu) huv.symm
            (fun h ↦ hadj h.symm) hle
      have hx_out : ∀ v ∉ A, x v = 0 := fun v hv ↦
        le_antisymm (le_of_not_gt fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩))
          (hx0 v)
      have hsumA : ∑ v ∈ A, x v = 1 :=
        hx1 ▸ Finset.sum_subset (Finset.subset_univ A) fun v _ hv ↦ hx_out v hv
      have hA_pos : 1 ≤ A.card := by
        by_contra h0; simp [Finset.card_eq_zero.mp (by omega : A.card = 0)] at hsumA
      rw [← hmax, G.cliquePoly_eq_esymmSum_of_isClique hA_clique t hx_out]
      by_cases htA : t ≤ A.card
      · have hmac := Finset.esymmSum_le_choose_mul_avg_pow A (by omega) htA fun v _ ↦ hx0 v
        rw [hsumA, one_div, inv_pow, ← div_eq_mul_inv] at hmac
        exact hmac.trans (choose_div_pow_mono hA_pos (IsClique.card_le_cliqueNum hA_clique))
      · rw [Finset.esymmSum_of_gt A (by omega)]; positivity
    exact le_antisymm hupper hlower

/-- **The Sós–Straus Theorem**: for every finite simple graph `G` and every `t ≥ 1`,
`G.cliqueLagrangian t = (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t`. -/
theorem cliqueLagrangian_eq {t : ℕ} (ht : 1 ≤ t) :
    G.cliqueLagrangian t = (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t := by
  by_cases hV : Nonempty V
  · exact G.cliqueLagrangian_eq_of_nonempty t
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp [zero_pow (by omega : t ≠ 0)]

/-- Uniform simplex weightings supported on a maximum clique achieve `G.cliqueLagrangian t`. -/
theorem cliquePoly_uniform_maximumClique [Nonempty V] {K : Finset V} (hK : G.IsMaximumClique K)
    (t : ℕ) :
    let x : V → ℝ := fun v ↦ if v ∈ K then 1 / (G.cliqueNum : ℝ) else 0
    (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ G.cliquePoly t x = G.cliqueLagrangian t := by
  have hK_card : K.card = G.cliqueNum := G.maximumClique_card_eq_cliqueNum K hK
  have hKne : K.Nonempty := Finset.card_pos.mp (hK_card.symm ▸
    Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
  obtain ⟨hx0, hx1, hpoly⟩ := G.cliquePoly_uniform_isClique hK.isClique hKne t
  rw [hK_card] at hx0 hx1 hpoly
  exact ⟨hx0, hx1, hpoly.trans (G.cliqueLagrangian_eq_of_nonempty t).symm⟩

/-- Any simplex maximizer of `G.cliquePoly t` (`2 ≤ t ≤ G.cliqueNum`) whose positive support is
a clique must be uniform on a maximum clique. -/
theorem isMaximumClique_and_uniform_of_cliquePoly_eq_cliqueLagrangian {t : ℕ} (ht2 : 2 ≤ t)
    (htw : t ≤ G.cliqueNum) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hclique : G.IsClique ((Finset.univ.filter fun v ↦ 0 < x v : Finset V) : Set V))
    (hmax : G.cliquePoly t x = G.cliqueLagrangian t) :
    let A := Finset.univ.filter fun v ↦ 0 < x v
    G.IsMaximumClique A ∧ ∀ v, x v = if v ∈ A then 1 / (G.cliqueNum : ℝ) else 0 := by
  intro A
  have hV : Nonempty V := by
    by_contra hne; have : IsEmpty V := not_nonempty_iff.mp hne; simp at hx1
  have hx_out : ∀ v ∉ A, x v = 0 := fun v hv ↦
    le_antisymm (le_of_not_gt fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩))
      (hx0 v)
  have hpoly : G.cliquePoly t x = A.esymmSum t x :=
    G.cliquePoly_eq_esymmSum_of_isClique hclique t hx_out
  have hsumA : ∑ v ∈ A, x v = 1 :=
    hx1 ▸ Finset.sum_subset (Finset.subset_univ A) fun v _ hv ↦ hx_out v hv
  have hlag_pos : 0 < G.cliqueLagrangian t := by
    rw [G.cliqueLagrangian_eq_of_nonempty t]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos htw)) (pow_pos (Nat.cast_pos.mpr (by omega)) t)
  have htA : t ≤ A.card := by
    by_contra! hlt; linarith [hmax, hpoly, Finset.esymmSum_of_gt A hlt x, hlag_pos]
  have hA_le : A.card ≤ G.cliqueNum := IsClique.card_le_cliqueNum hclique
  have hmac := Finset.esymmSum_le_choose_mul_avg_pow A (by omega) htA fun v _ ↦ hx0 v
  rw [hsumA, one_div, inv_pow, ← div_eq_mul_inv] at hmac
  have hmono := choose_div_pow_mono (t := t) (by omega : 1 ≤ A.card) hA_le
  have heq_mono : (A.card.choose t : ℝ) / (A.card : ℝ) ^ t =
      (G.cliqueNum.choose t : ℝ) / (G.cliqueNum : ℝ) ^ t := by
    linarith [hmax, hpoly, G.cliqueLagrangian_eq_of_nonempty t, hmac, hmono]
  have hA_card : A.card = G.cliqueNum := by
    by_contra hne
    exact (choose_div_pow_strictMono ht2 htA (lt_of_le_of_ne hA_le hne)).ne heq_mono
  have heq_mac : A.esymmSum t x = (A.card.choose t : ℝ) * ((∑ v ∈ A, x v) / (A.card : ℝ)) ^ t := by
    rw [hsumA, one_div, inv_pow, ← div_eq_mul_inv, ← hpoly, hmax,
      G.cliqueLagrangian_eq_of_nonempty t, hA_card]
  have hconst :=
    (Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg A ht2 htA fun v _ ↦ hx0 v).mp heq_mac
  refine ⟨⟨hclique, fun K hK ↦ hA_card ▸ IsClique.card_le_cliqueNum hK⟩, fun v ↦ ?_⟩
  by_cases hv : v ∈ A
  · simp only [hv, ↓reduceIte]
    have hsum_eq : ∑ _w ∈ A, x v = ∑ w ∈ A, x w := Finset.sum_congr rfl fun w hw ↦ hconst v hv w hw
    rw [Finset.sum_const, nsmul_eq_mul, hsumA, hA_card] at hsum_eq
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm]; exact hsum_eq
  · simp [hv, hx_out v hv]

end SosStrausProof

/-! ### 3. Sós–Straus (1982) Clique-Counting, Zykov, Turán, and Sharpness -/

section SosStrausCounting

private lemma cliqueNum_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hG : G.CliqueFree (r + 1)) : G.cliqueNum ≤ r := by
  by_contra! hgt
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨S, hSK, hScard⟩ :=
    Finset.exists_subset_card_eq (by rw [hK.card_eq]; omega : r + 1 ≤ K.card)
  exact hG S ⟨hK.isClique.subset (Finset.coe_subset.mpr hSK), hScard⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma cliquePoly_update_zero (m : ℕ) (w : V) (x : V → ℝ) :
    G.cliquePoly m (Function.update x w 0) - G.cliquePoly m x =
      (-x w) * ∑ s ∈ (G.cliqueFinset m).filter (w ∈ ·), ∏ z ∈ s.erase w, x z := by
  let Pw := (G.cliqueFinset m).filter (w ∈ ·)
  let P0 := (G.cliqueFinset m).filter (w ∉ ·)
  have hdisj : Disjoint Pw P0 := Finset.disjoint_left.mpr fun s h1 h0 ↦
    (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hunion : Pw ∪ P0 = G.cliqueFinset m := by
    ext s; simp only [Pw, P0, Finset.mem_union, Finset.mem_filter]; tauto
  have hsplit : ∀ f : V → ℝ, G.cliquePoly m f =
      (∑ s ∈ Pw, ∏ z ∈ s, f z) + ∑ s ∈ P0, ∏ z ∈ s, f z := fun f ↦ by
    rw [cliquePoly_def, ← hunion, Finset.sum_union hdisj]
  have hPw' : ∑ s ∈ Pw, ∏ z ∈ s, Function.update x w 0 z = 0 :=
    Finset.sum_eq_zero fun s hs ↦ Finset.prod_eq_zero (Finset.mem_filter.mp hs).2 (by simp)
  have hP0 : ∑ s ∈ P0, ∏ z ∈ s, Function.update x w 0 z = ∑ s ∈ P0, ∏ z ∈ s, x z :=
    Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun z hz ↦ by
      by_cases hzw : z = w
      · subst hzw; exact absurd hz (Finset.mem_filter.mp hs).2
      · simp [hzw]
  have hPw : ∑ s ∈ Pw, ∏ z ∈ s, x z = x w * ∑ s ∈ Pw, ∏ z ∈ s.erase w, x z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦
      (Finset.mul_prod_erase s x (Finset.mem_filter.mp hs).2).symm
  rw [hsplit _, hsplit _, hPw', hP0, hPw]; ring

/-- **Weighted Sós–Straus (1982) Inequality** (natural-power form): for every `K_{r+1}`-free
graph `G`, `1 ≤ s ≤ t ≤ r`, and nonnegative `x : V → ℝ`,
`(G.cliquePoly t x / C(r, t)) ^ s ≤ (G.cliquePoly s x / C(r, s)) ^ t`. -/
theorem CliqueFree.cliquePoly_div_choose_pow_le {r s t : ℕ} (hG : G.CliqueFree (r + 1))
    (hs : 1 ≤ s) (hst : s ≤ t) (htr : t ≤ r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (G.cliquePoly t x / (r.choose t : ℝ)) ^ s ≤ (G.cliquePoly s x / (r.choose s : ℝ)) ^ t := by
  let P : ℕ → Prop := fun k ↦ ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
    (Finset.univ.filter fun v ↦ 0 < x v).card ≤ k →
    (G.cliquePoly t x / (r.choose t : ℝ)) ^ s ≤ (G.cliquePoly s x / (r.choose s : ℝ)) ^ t
  suffices hP : ∀ k, P k from hP (Finset.univ.filter fun v ↦ 0 < x v).card x hx le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx hcard
    let A : Finset V := Finset.univ.filter fun v ↦ 0 < x v
    have hx_out : ∀ v ∉ A, x v = 0 := fun v hv ↦
      le_antisymm (le_of_not_gt fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩))
        (hx v)
    by_cases hA : G.IsClique (A : Set V)
    · have hAr : A.card ≤ r := (IsClique.card_le_cliqueNum hA).trans (cliqueNum_le_of_cliqueFree hG)
      rw [G.cliquePoly_eq_esymmSum_of_isClique hA t hx_out,
        G.cliquePoly_eq_esymmSum_of_isClique hA s hx_out]
      by_cases hAt : A.card < t
      · rw [Finset.esymmSum_of_gt A hAt, zero_div, zero_pow (by omega)]
        exact pow_nonneg
          (div_nonneg (Finset.esymmSum_nonneg A s fun v _ ↦ hx v) (Nat.cast_nonneg _)) t
      · have htA : t ≤ A.card := by omega
        let W := ↥A ⊕ Fin (r - A.card)
        let z : W → ℝ := Sum.elim (fun a ↦ x a.val) (fun _ ↦ 0)
        have hz_nn : ∀ w ∈ (Finset.univ : Finset W), 0 ≤ z w := by
          rintro (a | _) _; exacts [hx a.val, le_rfl]
        have hWcard : (Finset.univ : Finset W).card = r := by
          simp [W, Fintype.card_sum, Nat.add_sub_of_le hAr]
        have hesymm_eq :
            ∀ m, A.esymmSum m x = (Finset.univ : Finset W).esymmSum m z := fun m ↦ by
          let embA : ↥A ↪ V := Function.Embedding.subtype _
          let embW : ↥A ↪ W := ⟨Sum.inl, Sum.inl_injective⟩
          have hA_map : A = (Finset.univ : Finset ↥A).map embA := by
            ext v; simp [embA]
          let U₀ : Finset W := (Finset.univ : Finset ↥A).map embW
          have hsub : (Finset.univ : Finset W).esymmSum m z = U₀.esymmSum m z :=
            Finset.esymmSum_subset_of_zero (Finset.subset_univ U₀) m fun w hw ↦ by
              rcases Finset.mem_sdiff.mp hw with ⟨_, hwU⟩
              rcases w with a | b
              · exact absurd (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩) hwU
              · rfl
          rw [hsub, hA_map, Finset.esymmSum_map, Finset.esymmSum_map]; rfl
        have hmac :=
          Finset.maclaurin_ineq_esymmSum (Finset.univ : Finset W) hs hst (hWcard.symm ▸ htr) hz_nn
        rw [hesymm_eq t, hesymm_eq s]
        rwa [hWcard] at hmac
    · simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hA
      rcases hA with ⟨u, hu, v, hv, huv, hadj⟩
      let C : ℕ → V → ℝ := fun m w ↦
        ∑ S ∈ (G.cliqueFinset m).filter (w ∈ ·), ∏ z ∈ S.erase w, x z
      have hC_nn : ∀ m w, 0 ≤ C m w := fun m w ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun z _ ↦ hx z
      have hC_zero : ∀ w, C s w = 0 → C t w = 0 := fun w hCw ↦ by
        have hS0 : ∀ S ∈ (G.cliqueFinset s).filter (w ∈ ·), ∏ z ∈ S.erase w, x z = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun z _ ↦ hx z).mp hCw
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rcases Finset.mem_filter.mp hT with ⟨hTc, hwT⟩
        have hTc' := mem_cliqueFinset_iff.mp hTc
        have hcard_er : s - 1 ≤ (T.erase w).card := by
          rw [Finset.card_erase_of_mem hwT, hTc'.card_eq]; omega
        obtain ⟨S₀, hS₀T, hS₀c⟩ := Finset.exists_subset_card_eq hcard_er
        have hwS₀ : w ∉ S₀ := fun hw ↦ Finset.notMem_erase w T (hS₀T hw)
        let S := insert w S₀
        have hST : S ⊆ T := Finset.insert_subset hwT (hS₀T.trans (Finset.erase_subset w T))
        have hS_cl : S ∈ (G.cliqueFinset s).filter (w ∈ ·) := Finset.mem_filter.mpr
          ⟨mem_cliqueFinset_iff.mpr ⟨hTc'.isClique.subset (Finset.coe_subset.mpr hST), by
            rw [Finset.card_insert_of_notMem hwS₀, hS₀c]; omega⟩, Finset.mem_insert_self w S₀⟩
        have hS₀_prod : ∏ z ∈ S₀, x z = 0 := by
          simpa [S, Finset.erase_insert hwS₀] using hS0 S hS_cl
        rw [← Finset.prod_sdiff hS₀T, hS₀_prod, mul_zero]
      have hdrop : ∀ w ∈ A, C s w = 0 →
          (G.cliquePoly t x / (r.choose t : ℝ)) ^ s ≤
            (G.cliquePoly s x / (r.choose s : ℝ)) ^ t := by
        intro w hw hCw
        let x' := Function.update x w 0
        have hx'0 : ∀ z, 0 ≤ x' z := fun z ↦ by
          by_cases hzw : z = w <;> simp [x', hzw, hx z]
        have hsupp : Finset.univ.filter (fun z ↦ 0 < x' z) ⊆ A.erase w := by
          intro z hz
          have hzp : 0 < x' z := (Finset.mem_filter.mp hz).2
          have hzw : z ≠ w := fun heq ↦ by subst heq; simp [x'] at hzp
          refine Finset.mem_erase.mpr ⟨hzw, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
          simpa [x', Function.update_of_ne hzw] using hzp
        have hk' : (Finset.univ.filter fun z ↦ 0 < x' z).card < k :=
          ((Finset.card_le_card hsupp).trans_lt (Finset.card_erase_lt_of_mem hw)).trans_le hcard
        have hps : G.cliquePoly s x' = G.cliquePoly s x := by
          have hd := cliquePoly_update_zero (G := G) s w x
          change G.cliquePoly s x' - G.cliquePoly s x = (-x w) * C s w at hd
          rw [hCw, mul_zero, sub_eq_zero] at hd; exact hd
        have hpt : G.cliquePoly t x' = G.cliquePoly t x := by
          have hd := cliquePoly_update_zero (G := G) t w x
          change G.cliquePoly t x' - G.cliquePoly t x = (-x w) * C t w at hd
          rw [hC_zero w hCw, mul_zero, sub_eq_zero] at hd; exact hd
        simpa [hps, hpt] using ih _ hk' x' hx'0 le_rfl
      by_cases hCu : C s u = 0
      · exact hdrop u hu hCu
      by_cases hCv : C s v = 0
      · exact hdrop v hv hCv
      have hCu_pos : 0 < C s u := lt_of_le_of_ne (hC_nn s u) (Ne.symm hCu)
      have hCv_pos : 0 < C s v := lt_of_le_of_ne (hC_nn s v) (Ne.symm hCv)
      have hstep : ∀ a b : V, a ∈ A → b ∈ A → a ≠ b → ¬ G.Adj a b →
          0 < C s a → 0 < C s b → C t a * C s b ≤ C t b * C s a →
          (G.cliquePoly t x / (r.choose t : ℝ)) ^ s ≤
            (G.cliquePoly s x / (r.choose s : ℝ)) ^ t := by
        intro a b ha hb hab hadj_ab hCa_pos hCb_pos hle
        have ha_pos : 0 < x a := (Finset.mem_filter.mp ha).2
        let α : ℝ := C s a / C s b
        have hα_nn : 0 ≤ α := div_nonneg hCa_pos.le hCb_pos.le
        let x' : V → ℝ := Function.update (Function.update x a 0) b (x b + α * x a)
        have hx'0 : ∀ z, 0 ≤ x' z := fun z ↦ by
          by_cases hzb : z = b
          · rw [hzb]; simp only [x', Function.update_self]
            exact add_nonneg (hx b) (mul_nonneg hα_nn ha_pos.le)
          · by_cases hza : z = a
            · rw [hza]; simp [x', Function.update_of_ne hab]
            · simp [x', Function.update_of_ne hzb, Function.update_of_ne hza, hx z]
        have hsupp : Finset.univ.filter (fun z ↦ 0 < x' z) ⊆ A.erase a := by
          intro z hz
          have hzp : 0 < x' z := (Finset.mem_filter.mp hz).2
          have hza : z ≠ a := fun heq ↦ by subst heq; simp [x', Function.update_of_ne hab] at hzp
          refine Finset.mem_erase.mpr ⟨hza, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
          by_cases hzb : z = b
          · rw [hzb]; exact (Finset.mem_filter.mp hb).2
          · simpa [x', Function.update_of_ne hzb, Function.update_of_ne hza] using hzp
        have hk' : (Finset.univ.filter fun z ↦ 0 < x' z).card < k :=
          ((Finset.card_le_card hsupp).trans_lt (Finset.card_erase_lt_of_mem ha)).trans_le hcard
        have hps : G.cliquePoly s x' = G.cliquePoly s x := by
          have hd := G.cliquePoly_update₂_not_adj (t := s) hab hadj_ab x 0 (x b + α * x a)
          change G.cliquePoly s x' - G.cliquePoly s x = (0 - x a) * C s a +
            (x b + α * x a - x b) * C s b at hd
          have h0 : (0 - x a) * C s a + (x b + α * x a - x b) * C s b = 0 := by
            dsimp [α]; field_simp [hCb_pos.ne']; ring
          linarith
        have hpt : G.cliquePoly t x ≤ G.cliquePoly t x' := by
          have hd := G.cliquePoly_update₂_not_adj (t := t) hab hadj_ab x 0 (x b + α * x a)
          change G.cliquePoly t x' - G.cliquePoly t x = (0 - x a) * C t a +
            (x b + α * x a - x b) * C t b at hd
          have hdiff_nn : 0 ≤ (0 - x a) * C t a + (x b + α * x a - x b) * C t b := by
            have hrw : (0 - x a) * C t a + (x b + α * x a - x b) * C t b =
                (x a / C s b) * (C t b * C s a - C t a * C s b) := by
              dsimp [α]; field_simp [hCb_pos.ne']; ring
            rw [hrw]
            exact mul_nonneg (div_nonneg ha_pos.le hCb_pos.le) (sub_nonneg.mpr hle)
          linarith
        have hih := ih _ hk' x' hx'0 le_rfl
        have hpow_pt : (G.cliquePoly t x / (r.choose t : ℝ)) ^ s ≤
            (G.cliquePoly t x' / (r.choose t : ℝ)) ^ s :=
          pow_le_pow_left₀ (div_nonneg (G.cliquePoly_nonneg t hx) (Nat.cast_nonneg _))
            (div_le_div_of_nonneg_right hpt (Nat.cast_nonneg _)) s
        exact hpow_pt.trans (by simpa [hps] using hih)
      rcases le_total (C t u * C s v) (C t v * C s u) with hle | hle
      · exact hstep u v hu hv huv hadj hCu_pos hCv_pos hle
      · exact hstep v u hv hu huv.symm (fun h ↦ hadj h.symm) hCv_pos hCu_pos hle

/-- **Weighted Sós–Straus (1982) Inequality** (real-root form): for every `K_{r+1}`-free
graph `G`, `1 ≤ s ≤ t ≤ r`, and nonnegative `x : V → ℝ`,
`(G.cliquePoly t x / C(r, t)) ^ (1 / t : ℝ) ≤ (G.cliquePoly s x / C(r, s)) ^ (1 / s : ℝ)`. -/
theorem CliqueFree.cliquePoly_div_choose_rpow_le {r s t : ℕ} (hG : G.CliqueFree (r + 1))
    (hs : 1 ≤ s) (hst : s ≤ t) (htr : t ≤ r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (G.cliquePoly t x / (r.choose t : ℝ)) ^ (1 / (t : ℝ)) ≤
      (G.cliquePoly s x / (r.choose s : ℝ)) ^ (1 / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hs.trans hst)
  have hPt_nn : 0 ≤ G.cliquePoly t x / (r.choose t : ℝ) :=
    div_nonneg (G.cliquePoly_nonneg t hx) (Nat.cast_nonneg _)
  have hPs_nn : 0 ≤ G.cliquePoly s x / (r.choose s : ℝ) :=
    div_nonneg (G.cliquePoly_nonneg s hx) (Nat.cast_nonneg _)
  have hr := Real.rpow_le_rpow (pow_nonneg hPt_nn s)
    (hG.cliquePoly_div_choose_pow_le hs hst htr hx) (by positivity : (0 : ℝ) ≤ 1 / ((s : ℝ) * t))
  rwa [← Real.rpow_natCast _ s, ← Real.rpow_mul hPt_nn, ← Real.rpow_natCast _ t,
    ← Real.rpow_mul hPs_nn,
    show (s : ℝ) * (1 / ((s : ℝ) * (t : ℝ))) = 1 / (t : ℝ) by field_simp [hs_pos.ne', ht_pos.ne'],
    show (t : ℝ) * (1 / ((s : ℝ) * (t : ℝ))) = 1 / (s : ℝ) by field_simp [hs_pos.ne', ht_pos.ne']]
    at hr

/-- **Sós–Straus (1982) Clique-Counting Inequality**: if `G` is `K_{r+1}`-free and
`1 ≤ s ≤ t ≤ r`, then
`(#(G.cliqueFinset t) / C(r, t)) ^ (1 / t : ℝ) ≤ (#(G.cliqueFinset s) / C(r, s)) ^ (1 / s : ℝ)`. -/
theorem CliqueFree.cliqueFinset_card_div_choose_rpow_le {r s t : ℕ} (hG : G.CliqueFree (r + 1))
    (hs : 1 ≤ s) (hst : s ≤ t) (htr : t ≤ r) :
    (((G.cliqueFinset t).card : ℝ) / (r.choose t : ℝ)) ^ (1 / (t : ℝ)) ≤
      (((G.cliqueFinset s).card : ℝ) / (r.choose s : ℝ)) ^ (1 / (s : ℝ)) := by
  have h1 : ∀ m, G.cliquePoly m (fun _ ↦ (1 : ℝ)) = ((G.cliqueFinset m).card : ℝ) := fun m ↦ by
    simp [cliquePoly_def]
  simpa [h1] using hG.cliquePoly_div_choose_rpow_le hs hst htr (fun _ ↦ zero_le_one)

end SosStrausCounting

section ZykovTuran

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Sós–Straus Simplex Clique-Density Bound**: if `G` is `K_{r+1}`-free and `1 ≤ t`, then for
every simplex weighting `x`, `G.cliquePoly t x ≤ (r.choose t : ℝ) / (r : ℝ) ^ t`. -/
theorem sos_straus_clique_bound {r t : ℕ} (hG : G.CliqueFree (r + 1)) (ht : 1 ≤ t)
    {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    G.cliquePoly t x ≤ (r.choose t : ℝ) / (r : ℝ) ^ t := by
  have hV : Nonempty V := by
    by_contra hne; have : IsEmpty V := not_nonempty_iff.mp hne; simp at hx1
  have h1 : G.cliquePoly t x ≤ G.cliqueLagrangian t := G.cliquePoly_le_cliqueLagrangian t hx0 hx1
  rw [G.cliqueLagrangian_eq ht] at h1
  exact h1.trans (choose_div_pow_mono (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
    (cliqueNum_le_of_cliqueFree hG))

/-- Nonempty-vertex version of `SimpleGraph.sos_straus_clique_bound`, valid for all `t : ℕ`. -/
theorem sos_straus_clique_bound_of_nonempty [Nonempty V] {r : ℕ} (hG : G.CliqueFree (r + 1))
    (t : ℕ) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    G.cliquePoly t x ≤ (r.choose t : ℝ) / (r : ℝ) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by
      subst hr0; exact hG {Classical.arbitrary V} (by simp)
    simp
  · exact G.sos_straus_clique_bound hG ht hx0 hx1

/-- Uniform simplex weighting upper bound: `#(G.cliqueFinset t) ≤ G.cliqueLagrangian t * |V| ^ t`
for every `t ≥ 1`. -/
theorem card_cliqueFinset_le_cliqueLagrangian_mul_pow {t : ℕ} (ht : 1 ≤ t) :
    ((G.cliqueFinset t).card : ℝ) ≤ G.cliqueLagrangian t * (Fintype.card V : ℝ) ^ t := by
  by_cases hV : Nonempty V
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    let x : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
    have hx0 : ∀ v, 0 ≤ x v := fun _ ↦ by positivity
    have hx1 : ∑ v, x v = 1 := by simp [x, hn_pos.ne']
    have hpoly : G.cliquePoly t x = ((G.cliqueFinset t).card : ℝ) / (Fintype.card V : ℝ) ^ t := by
      rw [cliquePoly_def]
      trans ∑ _s ∈ G.cliqueFinset t, (1 / (Fintype.card V : ℝ)) ^ t
      · exact Finset.sum_congr rfl fun s hs ↦ by
          rw [Finset.prod_const, (mem_cliqueFinset_iff.mp hs).card_eq]
      · rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]
    have hle := G.cliquePoly_le_cliqueLagrangian t hx0 hx1
    rwa [hpoly, div_le_iff₀ (pow_pos hn_pos t)] at hle
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hcf : G.CliqueFree t := fun s hs ↦ by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (hs.card_eq.symm ▸ ht)
      exact IsEmpty.false v
    simp [hcf.cliqueFinset, Fintype.card_eq_zero, zero_pow (by omega : t ≠ 0)]

/-- **Zykov's Theorem (Uniform Clique-Density Turán Bound)**: if `G` is `K_{r+1}`-free and
`1 ≤ t`, then `#(G.cliqueFinset t) ≤ C(r, t) * (|V| / r) ^ t`. -/
theorem card_cliqueFinset_le_of_cliqueFree {r t : ℕ} (hG : G.CliqueFree (r + 1)) (ht : 1 ≤ t) :
    ((G.cliqueFinset t).card : ℝ) ≤ (r.choose t : ℝ) * ((Fintype.card V : ℝ) / (r : ℝ)) ^ t := by
  by_cases hV : Nonempty V
  · have h1 := G.card_cliqueFinset_le_cliqueLagrangian_mul_pow ht
    rw [G.cliqueLagrangian_eq ht] at h1
    have h2 := choose_div_pow_mono (t := t) (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
      (cliqueNum_le_of_cliqueFree hG)
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg _) t))
    calc ((G.cliqueFinset t).card : ℝ)
        ≤ (r.choose t : ℝ) / (r : ℝ) ^ t * (Fintype.card V : ℝ) ^ t := h3
      _ = (r.choose t : ℝ) * ((Fintype.card V : ℝ) / (r : ℝ)) ^ t := by rw [div_pow]; ring
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hcf : G.CliqueFree t := fun s hs ↦ by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (hs.card_eq.symm ▸ ht)
      exact IsEmpty.false v
    simp [hcf.cliqueFinset, Fintype.card_eq_zero, zero_pow (by omega : t ≠ 0)]

end ZykovTuran

/-- **Turán's Theorem** (real density form): for `1 ≤ r`, any `K_{r+1}`-free finite simple graph
has at most `(1 - 1 / r) * |V| ^ 2 / 2` edges. -/
theorem turan_card_edgeFinset_le_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hG : G.CliqueFree (r + 1)) :
    (G.edgeFinset.card : ℝ) ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  have hz := G.card_cliqueFinset_le_of_cliqueFree hG (t := 2) (by omega)
  rw [G.card_cliqueFinset_two] at hz
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hch : (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div r.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]; norm_num
  have hrw : (r.choose 2 : ℝ) * ((Fintype.card V : ℝ) / (r : ℝ)) ^ 2 =
      (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
    rw [hch]; field_simp [hr_pos.ne']
  linarith

section EquipartiteSharpness

/-- `completeEquipartiteGraph r m` is `K_{r+1}`-free for all `r, m : ℕ`. -/
theorem cliqueFree_succ_completeEquipartiteGraph (r m : ℕ) :
    (completeEquipartiteGraph r m).CliqueFree (r + 1) := by
  intro s hs
  have hinj : Set.InjOn Prod.fst (s : Set (Fin r × Fin m)) := fun a ha b hb heq ↦
    by_contra fun hne ↦ hs.isClique ha hb hne heq
  have hle : (s.image Prod.fst).card ≤ r := by simpa using Finset.card_le_univ (s.image Prod.fst)
  rw [Finset.card_image_of_injOn hinj, hs.card_eq] at hle; omega

/-- Exact `t`-clique count of `completeEquipartiteGraph r m`: `r.choose t * m ^ t`. -/
theorem card_cliqueFinset_completeEquipartiteGraph (r m t : ℕ) :
    ((completeEquipartiteGraph r m).cliqueFinset t).card = r.choose t * m ^ t := by
  classical
  let proj : Finset (Fin r × Fin m) → Finset (Fin r) := Finset.image Prod.fst
  have hmaps : ∀ s ∈ (completeEquipartiteGraph r m).cliqueFinset t,
      proj s ∈ (Finset.univ : Finset (Fin r)).powersetCard t := fun s hs ↦ by
    have hs' := mem_cliqueFinset_iff.mp hs
    have hci : (proj s).card = s.card := Finset.card_image_of_injOn fun a ha b hb heq ↦
      by_contra fun hne ↦ hs'.isClique ha hb hne heq
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs'.card_eq ▸ hci⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  trans ∑ _S ∈ (Finset.univ : Finset (Fin r)).powersetCard t, m ^ t
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.mp hS
    have hbij : {s ∈ (completeEquipartiteGraph r m).cliqueFinset t | proj s = S}.card =
        (Finset.univ : Finset (S → Fin m)).card := by
      refine (Finset.card_bij (fun (f : S → Fin m) _ ↦ S.attach.image fun a ↦ (a.val, f a))
        ?_ ?_ ?_).symm
      · intro f _
        have hinj : Function.Injective (fun a : S ↦ (a.val, f a)) := fun a b hab ↦
          Subtype.ext (congrArg Prod.fst hab)
        refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx y hy hne heq
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
          exact hne (congrArg (fun c : S ↦ (c.val, f c)) (Subtype.ext heq))
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hSc]
        · ext i
          simp only [proj, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ ha, fun hi ↦ ⟨(i, f ⟨i, hi⟩), ⟨i, hi, rfl⟩, rfl⟩⟩
      · intro f _ g _ heq
        funext a
        have hmem : (a.val, f a) ∈ S.attach.image (fun b ↦ (b.val, g b)) :=
          heq ▸ Finset.mem_image_of_mem _ (Finset.mem_attach S a)
        rcases Finset.mem_image.mp hmem with ⟨b, _, hpair⟩
        obtain ⟨hba, hfg⟩ := (Prod.mk.injEq ..).mp hpair
        have : b = a := Subtype.ext hba; subst this; exact hfg.symm
      · intro s hs
        rw [Finset.mem_filter, mem_cliqueFinset_iff] at hs
        obtain ⟨hs', hproj⟩ := hs
        have hex : ∀ a : S, ∃ j : Fin m, (a.val, j) ∈ s := fun a ↦ by
          have ha : a.val ∈ proj s := hproj ▸ a.property
          rcases Finset.mem_image.mp ha with ⟨p, hp, hp1⟩; exact ⟨p.2, hp1 ▸ hp⟩
        choose f hf using hex
        refine ⟨f, Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_ ?_⟩
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩; exact hf a
        · have hinj : Function.Injective (fun a : S ↦ (a.val, f a)) := fun a b hab ↦
            Subtype.ext (congrArg Prod.fst hab)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hSc, hs'.card_eq]
    simpa [Fintype.card_fun, hSc] using hbij
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact Zykov equality on `completeEquipartiteGraph r m` for `1 ≤ r`. -/
theorem card_cliqueFinset_completeEquipartiteGraph_real {r : ℕ} (hr : 1 ≤ r) (m t : ℕ) :
    (((completeEquipartiteGraph r m).cliqueFinset t).card : ℝ) =
      (r.choose t : ℝ) * ((Fintype.card (Fin r × Fin m) : ℝ) / (r : ℝ)) ^ t := by
  rw [card_cliqueFinset_completeEquipartiteGraph, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hr).ne']

/-- The clique number of `completeEquipartiteGraph r m` is `r` whenever `1 ≤ m`. -/
theorem cliqueNum_completeEquipartiteGraph (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph r m).cliqueNum = r := by
  refine le_antisymm (cliqueNum_le_of_cliqueFree (cliqueFree_succ_completeEquipartiteGraph r m)) ?_
  let K : Finset (Fin r × Fin m) := Finset.univ.image fun i : Fin r ↦ (i, ⟨0, hm⟩)
  have hK : (completeEquipartiteGraph r m).IsClique (K : Set (Fin r × Fin m)) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨j, _, rfl⟩
    exact fun heq ↦ hab (Prod.ext heq rfl)
  have hKc : K.card = r := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ ((Prod.mk.injEq ..).mp h).1),
      Finset.card_univ, Fintype.card_fin]
  calc r = K.card := hKc.symm
    _ ≤ (completeEquipartiteGraph r m).cliqueNum := IsClique.card_le_cliqueNum hK

/-- Exact `t`-clique Lagrangian of `completeEquipartiteGraph r m` for `1 ≤ r` and `1 ≤ m`. -/
theorem cliqueLagrangian_completeEquipartiteGraph {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (t : ℕ) :
    (completeEquipartiteGraph r m).cliqueLagrangian t = (r.choose t : ℝ) / (r : ℝ) ^ t := by
  have : Nonempty (Fin r × Fin m) := ⟨⟨⟨0, hr⟩, ⟨0, hm⟩⟩⟩
  rw [(completeEquipartiteGraph r m).cliqueLagrangian_eq_of_nonempty t,
    cliqueNum_completeEquipartiteGraph r hm]

/-- The clique number of `turanGraph n r` is `r` whenever `1 ≤ r ≤ n`. -/
theorem cliqueNum_turanGraph {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r).cliqueNum = r := by
  refine le_antisymm (cliqueNum_le_of_cliqueFree (turanGraph_cliqueFree hr)) ?_
  let K : Finset (Fin n) := Finset.univ.image fun i : Fin r ↦ ⟨i.val, i.isLt.trans_le hrn⟩
  have hinj : Function.Injective (fun i : Fin r ↦ (⟨i.val, i.isLt.trans_le hrn⟩ : Fin n)) :=
    fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hK : (turanGraph n r).IsClique (K : Set (Fin n)) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨j, _, rfl⟩
    rw [turanGraph_adj, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    exact fun h ↦ hab (Fin.ext h)
  have hKc : K.card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  calc r = K.card := hKc.symm
    _ ≤ (turanGraph n r).cliqueNum := IsClique.card_le_cliqueNum hK

/-- Exact `t`-clique Lagrangian of `turanGraph n r` for `1 ≤ r ≤ n`. -/
theorem cliqueLagrangian_turanGraph {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (t : ℕ) :
    (turanGraph n r).cliqueLagrangian t = (r.choose t : ℝ) / (r : ℝ) ^ t := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [(turanGraph n r).cliqueLagrangian_eq_of_nonempty t, cliqueNum_turanGraph hr hrn]

end EquipartiteSharpness

section LagrangianComparison

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Monotonicity of normalized `t`-clique Lagrangians**: for every `1 ≤ j ≤ t`,
`(G.cliqueLagrangian t) ^ (1 / t) ≤ (G.cliqueLagrangian j) ^ (1 / j)`. -/
theorem cliqueLagrangian_rpow_le {j t : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    (G.cliqueLagrangian t) ^ (1 / (t : ℝ)) ≤ (G.cliqueLagrangian j) ^ (1 / (j : ℝ)) := by
  by_cases hV : Nonempty V
  · rw [G.cliqueLagrangian_eq_of_nonempty t, G.cliqueLagrangian_eq_of_nonempty j]
    by_cases htw : t ≤ G.cliqueNum
    · set ω := G.cliqueNum
      have hω1 : 1 ≤ ω := hj1.trans (hjt.trans htw)
      have hω_pos : (0 : ℝ) < ω := Nat.cast_pos.mpr hω1
      let b : ℕ → ℝ := fun i ↦ (ω - i : ℝ) / ((ω : ℝ) * (i + 1 : ℝ))
      have hb_repr : ∀ k ≤ ω, (ω.choose k : ℝ) / (ω : ℝ) ^ k = ∏ i ∈ Finset.range k, b i := by
        intro k _
        rw [choose_div_pow_eq_prod hω1]
        have hfac : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((i : ℝ) + 1) := by
          rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
        rw [hfac, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by dsimp [b]; field_simp [hω_pos.ne']
      have hb_nn : ∀ i ∈ Finset.range t, 0 ≤ b i := fun i hi ↦ by
        have hir : (i : ℝ) ≤ ω := by exact_mod_cast (Finset.mem_range.mp hi).le.trans htw
        dsimp [b]; positivity
      have hb_anti : ∀ a c, a ≤ c → c < ω → b c ≤ b a := fun a c hac hcω ↦ by
        have hacR : (a : ℝ) ≤ c := by exact_mod_cast hac
        have hcωR : (c : ℝ) ≤ ω := by exact_mod_cast hcω.le
        dsimp [b]
        exact div_le_div₀ (by linarith) (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hω_pos.le)
      have hpow_le : (∏ i ∈ Finset.range t, b i) ^ j ≤ (∏ i ∈ Finset.range j, b i) ^ t := by
        rcases eq_or_lt_of_le hjt with rfl | hj_lt
        · exact le_rfl
        · have hj1_lt : j - 1 < ω := by omega
          have hbj1_nn : 0 ≤ b (j - 1) := hb_nn (j - 1) (Finset.mem_range.mpr (by omega))
          have hbj_le : b (j - 1) ^ j ≤ ∏ i ∈ Finset.range j, b i := by
            have h1 := Finset.prod_le_prod₀ (s := Finset.range j) (f := fun _ ↦ b (j - 1))
              (g := b) (fun _ _ ↦ hbj1_nn)
              fun i hi ↦ hb_anti i (j - 1) (by have := Finset.mem_range.mp hi; omega) hj1_lt
            simpa using h1
          have hIco_le :
              (∏ i ∈ Finset.Ico j t, b i) ^ j ≤ (∏ i ∈ Finset.range j, b i) ^ (t - j) := by
            have h1 : ∏ i ∈ Finset.Ico j t, b i ≤ ∏ _i ∈ Finset.Ico j t, b (j - 1) :=
              Finset.prod_le_prod₀
                (fun i hi ↦ hb_nn i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))
                fun i hi ↦ hb_anti (j - 1) i (by have := Finset.mem_Ico.mp hi; omega)
                  (by have := Finset.mem_Ico.mp hi; omega)
            simp only [Finset.prod_const, Nat.card_Ico] at h1
            have h2 := pow_le_pow_left₀ (Finset.prod_nonneg fun i hi ↦
              hb_nn i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)) h1 j
            rw [← pow_mul, mul_comm (t - j) j] at h2
            exact h2.trans (by
              rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hbj1_nn j) hbj_le (t - j))
          have hsplit : ∏ i ∈ Finset.range t, b i =
              (∏ i ∈ Finset.range j, b i) * ∏ i ∈ Finset.Ico j t, b i :=
            (Finset.prod_range_mul_prod_Ico b hjt).symm
          rw [hsplit, mul_pow]
          calc (∏ i ∈ Finset.range j, b i) ^ j * (∏ i ∈ Finset.Ico j t, b i) ^ j
              ≤ (∏ i ∈ Finset.range j, b i) ^ j * (∏ i ∈ Finset.range j, b i) ^ (t - j) :=
                mul_le_mul_of_nonneg_left hIco_le (pow_nonneg (Finset.prod_nonneg fun i hi ↦
                  hb_nn i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hjt))) j)
            _ = (∏ i ∈ Finset.range j, b i) ^ t := by rw [← pow_add, Nat.add_sub_of_le hjt]
      rw [hb_repr t htw, hb_repr j (hjt.trans htw)]
      have hL_nn : 0 ≤ ∏ i ∈ Finset.range t, b i := Finset.prod_nonneg fun i hi ↦ hb_nn i hi
      have hR_nn : 0 ≤ ∏ i ∈ Finset.range j, b i :=
        Finset.prod_nonneg fun i hi ↦
          hb_nn i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hjt))
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hj1.trans hjt)
      have hr := Real.rpow_le_rpow (pow_nonneg hL_nn j) hpow_le
        (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) * (t : ℝ)))
      rwa [← Real.rpow_natCast _ j, ← Real.rpow_mul hL_nn, ← Real.rpow_natCast _ t,
        ← Real.rpow_mul hR_nn,
        show (j : ℝ) * (1 / ((j : ℝ) * (t : ℝ))) = 1 / (t : ℝ) by
          field_simp [hj_pos.ne', ht_pos.ne'],
        show (t : ℝ) * (1 / ((j : ℝ) * (t : ℝ))) = 1 / (j : ℝ) by
          field_simp [hj_pos.ne', ht_pos.ne']]
        at hr
    · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hj1.trans hjt)
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div,
        Real.zero_rpow (one_div_ne_zero ht_pos.ne')]
      exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hj1.trans hjt)
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    rw [cliqueLagrangian_of_isEmpty, cliqueLagrangian_of_isEmpty,
      Real.zero_rpow (one_div_ne_zero ht_pos.ne'), Real.zero_rpow (one_div_ne_zero hj_pos.ne')]

/-- Normalized clique-count comparison: for `1 ≤ j ≤ t`,
`(#(G.cliqueFinset t)) ^ (1 / t) ≤ |V| * (G.cliqueLagrangian j) ^ (1 / j)`. -/
theorem card_cliqueFinset_rpow_le {j t : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    ((G.cliqueFinset t).card : ℝ) ^ (1 / (t : ℝ)) ≤
      (Fintype.card V : ℝ) * (G.cliqueLagrangian j) ^ (1 / (j : ℝ)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (hj1.trans hjt)
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (G.card_cliqueFinset_le_cliqueLagrangian_mul_pow (hj1.trans hjt))
    (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
  rw [Real.mul_rpow (G.cliqueLagrangian_nonneg t) (pow_nonneg (Nat.cast_nonneg _) t),
    ← Real.rpow_natCast (Fintype.card V : ℝ) t, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel ht_pos.ne', Real.rpow_one, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (G.cliqueLagrangian_rpow_le hj1 hjt)
    (Nat.cast_nonneg _))

end LagrangianComparison

section ConcreteWitnesses

/-- Concrete witness: the triangle `K_3` has `3`-clique Lagrangian `1 / 27`. -/
theorem cliqueLagrangian_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).cliqueLagrangian 3 = 1 / 27 := by
  rw [(⊤ : SimpleGraph (Fin 3)).cliqueLagrangian_eq (by omega)]; norm_num

/-- Concrete witness: the `5`-cycle `C_5` has clique number `2` and `2`-clique Lagrangian
`1 / 4`. -/
theorem cliqueLagrangian_cycleGraph_five_two :
    (cycleGraph 5).cliqueLagrangian 2 = 1 / 4 := by
  have hω : (cycleGraph 5).cliqueNum = 2 := by
    refine le_antisymm ?_ ?_
    · refine cliqueNum_le_of_cliqueFree fun s hs ↦ ?_
      have hdec : ¬ (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (cycleGraph 5).Adj a b) ∨ s.card ≠ 3 := by
        revert s; decide
      exact hdec.elim (fun hn ↦ hn fun a ha b hb ↦ hs.isClique ha hb) (fun hn ↦ hn hs.card_eq)
    · let K : Finset (Fin 5) := {0, 1}
      have hK : (cycleGraph 5).IsClique (K : Set (Fin 5)) := by decide
      have hKc : K.card = 2 := by decide
      exact hKc ▸ IsClique.card_le_cliqueNum hK
  rw [(cycleGraph 5).cliqueLagrangian_eq (by omega), hω]; norm_num

/-- Concrete Zykov sharpness witness: `turanGraph 6 3` achieves equality in Zykov's theorem at
`t = 3`, having `8 = C(3, 3) * (6 / 3) ^ 3` triangles. -/
theorem card_cliqueFinset_turanGraph_six_three_three :
    ((turanGraph 6 3).cliqueFinset 3).card = 8 := by
  have e := completeEquipartiteGraph.turanGraph (r := 3) (t := 2)
  have hpoly := Iso.cliquePoly_eq e 3 (fun _ ↦ (1 : ℝ))
  simp only [cliquePoly_def, Function.comp_def, Finset.prod_const_one, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hpoly
  have hcard : ((turanGraph (3 * 2) 3).cliqueFinset 3).card =
      ((completeEquipartiteGraph 3 2).cliqueFinset 3).card := by exact_mod_cast hpoly.symm
  simpa [card_cliqueFinset_completeEquipartiteGraph] using hcard

/-- Concrete Sós–Straus clique-counting equality witness: on `turanGraph 6 3` (`K_4`-free),
both `(#C_3 / C(3, 3)) ^ (1 / 3)` and `(#C_2 / C(3, 2)) ^ (1 / 2)` equal `2`. -/
theorem cliqueFinset_card_div_choose_rpow_turanGraph_six_three :
    ((((turanGraph 6 3).cliqueFinset 3).card : ℝ) / ((3 : ℕ).choose 3 : ℝ)) ^ (1 / (3 : ℝ)) = 2 ∧
    ((((turanGraph 6 3).cliqueFinset 2).card : ℝ) / ((3 : ℕ).choose 2 : ℝ)) ^ (1 / (2 : ℝ)) =
      2 := by
  have e := completeEquipartiteGraph.turanGraph (r := 3) (t := 2)
  have hcard : ∀ m, ((turanGraph (3 * 2) 3).cliqueFinset m).card =
      ((completeEquipartiteGraph 3 2).cliqueFinset m).card := fun m ↦ by
    have hpoly := Iso.cliquePoly_eq e m (fun _ ↦ (1 : ℝ))
    simp only [cliquePoly_def, Function.comp_def, Finset.prod_const_one, Finset.sum_const,
      nsmul_eq_mul, mul_one] at hpoly
    exact_mod_cast hpoly.symm
  rw [show (6 : ℕ) = 3 * 2 from rfl, hcard 3, hcard 2,
    card_cliqueFinset_completeEquipartiteGraph, card_cliqueFinset_completeEquipartiteGraph]
  norm_num [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
    ← Real.rpow_natCast]

end ConcreteWitnesses

end SimpleGraph
