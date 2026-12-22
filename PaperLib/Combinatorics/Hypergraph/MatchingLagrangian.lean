module

public import PaperLib.Combinatorics.Hypergraph.HypergraphLagrangian

import PaperLib.Combinatorics.SetFamily.ErdosMatching
import PaperLib.Combinatorics.SetFamily.Shifting
import PaperLib.Combinatorics.SetFamily.SunflowerShift
import PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lagrangian Densities of Uniform Matchings and the Jiang–Peng–Wu Theorem

This module defines the `r`-uniform `t`-edge matching `uniformMatching r t` (`M_t^{(r)}`) on
`Fin t × Fin r` over `TauCeti.UniformHypergraph`, develops its combinatorial API and Lagrangian
density base cases and lower bounds, proves the Jiang–Peng–Wu theorem (2018, Corollary 3.4) for
`3`-uniform matchings unconditionally under standard Lean axioms, and derives threshold embedding
and matching-existence criteria:

1. **Uniform matchings (`def:hg-uniform-matching`, `prop:hg-uniform-matching-basic`)**:
   - `uniformMatching r t`, with definitional unfolding `uniformMatching_def`,
     `edges_uniformMatching`, `@[simp]` membership `mem_edges_uniformMatching_iff`, empty-matching
     simp `uniformMatching_zero_edges`, `@[simp]` edge count `card_edges_uniformMatching` for
     `1 ≤ r`, pairwise disjointness `pairwise_disjoint_uniformMatching_edges`, and the matching
     embedding equivalence `embeds_uniformMatching_iff_exists_pairwise_disjoint`.
2. **Lagrangian base cases and lower bounds (`prop:hg-uniform-matching-base`)**:
   - `simplexLagrangian_uniformMatching_zero` and `lagrangianDensity_uniformMatching_zero`
     (`t = 0`), `uniformMatching_one_iso_complete`, `simplexLagrangian_uniformMatching_one`, and
     `lagrangianDensity_uniformMatching_one` (`t = 1`), non-embedding into
     `complete r (Fin (r * t - 1))` (`not_embeds_uniformMatching_complete_pred`), and the general
     lower bound `factorial_mul_choose_div_pow_le_lagrangianDensity_uniformMatching` (`1 ≤ r`,
     `1 ≤ t`, `2 ≤ r * t`).
3. **Sharpness and non-vacuity witness (`prop:hg-matching-lagrangian-witness`)**:
   - `complete_three_six_embeds_uniformMatching_two_and_exceeds`, showing that `complete 3 (Fin 6)`
     embeds `uniformMatching 3 2` and satisfies `12 / 25 < 3! * λ(K_6^{(3)}) = 5 / 9`, so
     `uniformMatching 3 2`-freeness cannot be dropped from the Jiang–Peng–Wu bound.
4. **Jiang–Peng–Wu theorem and threshold criteria
   (`thm:hg-jiang-peng-wu-matching-lagrangian`, `cor:hg-matching-lagrangian-embedding`)**:
   - `jiang_peng_wu_matching_lagrangianDensity` (`t ≥ 2`), giving
     `π_λ(M_t^{(3)}) = 3! * choose (3 * t - 1) 3 / (3 * t - 1) ^ 3`, proved via coordinate
     left-compression, induction on the matching bound after deleting the highest-weight vertex,
     and vertex-collapse to `K_{3t - 1}^{(3)}`.
   - Threshold embedding and matching criteria
     `embeds_uniformMatching_three_of_factorial_mul_simplexLagrangian_gt`,
     `embeds_uniformMatching_three_of_simplexLagrangian_gt`, and
     `exists_pairwise_disjoint_three_of_simplexLagrangian_gt`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `TauCeti.UniformHypergraph.uniformMatching`, `uniformMatching_def`, `edges_uniformMatching`,
  `mem_edges_uniformMatching_iff`, `uniformMatching_zero_edges`, `card_edges_uniformMatching`,
  `pairwise_disjoint_uniformMatching_edges`, `embeds_uniformMatching_iff_exists_pairwise_disjoint`
- `TauCeti.UniformHypergraph.simplexLagrangian_uniformMatching_zero`,
  `lagrangianDensity_uniformMatching_zero`, `uniformMatching_one_iso_complete`,
  `simplexLagrangian_uniformMatching_one`, `lagrangianDensity_uniformMatching_one`,
  `not_embeds_uniformMatching_complete_pred`,
  `factorial_mul_choose_div_pow_le_lagrangianDensity_uniformMatching`
- `TauCeti.UniformHypergraph.complete_three_six_embeds_uniformMatching_two_and_exceeds`
- `TauCeti.UniformHypergraph.jiang_peng_wu_matching_lagrangianDensity`
- `TauCeti.UniformHypergraph.embeds_uniformMatching_three_of_factorial_mul_simplexLagrangian_gt`,
  `embeds_uniformMatching_three_of_simplexLagrangian_gt`,
  `exists_pairwise_disjoint_three_of_simplexLagrangian_gt`

## References

* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Uniform matching hypergraphs and combinatorial characterization -/

section UniformMatching

/-- The `r`-uniform `t`-edge matching `M_t^{(r)}` on vertex type `Fin t × Fin r`, whose edges are
the `t` pairwise disjoint slices `{i} × Fin r` for `i : Fin t`. -/
def uniformMatching (r t : ℕ) : UniformHypergraph r (Fin t × Fin r) where
  edges :=
    (Finset.univ : Finset (Fin t)).image fun i : Fin t ↦
      (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ (i, j)
  edge_card _ he := by
    rcases mem_image.mp he with ⟨i, _, rfl⟩
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2, card_univ,
      Fintype.card_fin]

/-- Definitional unfolding of `uniformMatching r t`. -/
lemma uniformMatching_def (r t : ℕ) :
    uniformMatching r t =
      ⟨(Finset.univ : Finset (Fin t)).image fun i : Fin t ↦
        (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ (i, j), fun _ he ↦ by
        rcases mem_image.mp he with ⟨i, _, rfl⟩
        rw [card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2, card_univ,
          Fintype.card_fin]⟩ := by
  rfl

/-- The hyperedge finset of `uniformMatching r t`. -/
lemma edges_uniformMatching (r t : ℕ) :
    (uniformMatching r t).edges =
      (Finset.univ : Finset (Fin t)).image fun i : Fin t ↦
        (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ (i, j) := by
  rfl

/-- Membership characterization of `(uniformMatching r t).edges`. -/
@[simp] theorem mem_edges_uniformMatching_iff {r t : ℕ} {e : Finset (Fin t × Fin r)} :
    e ∈ (uniformMatching r t).edges ↔
      ∃ i : Fin t, e = (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ (i, j) := by
  rw [edges_uniformMatching, mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, mem_univ i, hi.symm⟩⟩

/-- The `0`-edge matching `uniformMatching r 0` has no hyperedges. -/
@[simp] theorem uniformMatching_zero_edges (r : ℕ) : (uniformMatching r 0).edges = ∅ := by
  rw [edges_uniformMatching, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, image_empty]

/-- For `1 ≤ r`, the `r`-uniform `t`-edge matching `uniformMatching r t` has `t` hyperedges. -/
@[simp] theorem card_edges_uniformMatching {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    #(uniformMatching r t).edges = t := by
  rw [edges_uniformMatching, card_image_of_injective]
  · rw [card_univ, Fintype.card_fin]
  · intro i₁ i₂ hEq
    dsimp only at hEq
    let j₀ : Fin r := ⟨0, hr⟩
    have hmem : (i₁, j₀) ∈ (Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ (i₂, j) := by
      rw [← hEq]
      exact mem_image_of_mem _ (mem_univ j₀)
    rcases mem_image.mp hmem with ⟨_, _, hj⟩
    exact (Prod.ext_iff.mp hj).1.symm

/-- The hyperedges of `uniformMatching r t` are pairwise disjoint. -/
theorem pairwise_disjoint_uniformMatching_edges (r t : ℕ) :
    ((uniformMatching r t).edges : Set (Finset (Fin t × Fin r))).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_uniformMatching_iff.mp (mem_coe.mp he₁) with ⟨i₁, rfl⟩
  rcases mem_edges_uniformMatching_iff.mp (mem_coe.mp he₂) with ⟨i₂, rfl⟩
  have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ hab₁ hab₂
  rcases mem_image.mp hab₁ with ⟨_, _, hj₁⟩
  rcases mem_image.mp hab₂ with ⟨_, _, hj₂⟩
  exact hi ((Prod.ext_iff.mp hj₁).1.trans (Prod.ext_iff.mp hj₂).1.symm)

/-- For `1 ≤ r`, `uniformMatching r t` embeds into `H` if and only if `H` has a matching of `t`
pairwise disjoint hyperedges. -/
theorem embeds_uniformMatching_iff_exists_pairwise_disjoint {r t : ℕ} (hr : 1 ≤ r)
    {V : Type*} [DecidableEq V] {H : UniformHypergraph r V} :
    (uniformMatching r t).Embeds H ↔
      ∃ S : Finset (Finset V),
        S ⊆ H.edges ∧ #S = t ∧ (S : Set (Finset V)).PairwiseDisjoint id := by
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨(uniformMatching r t).edges.image (Finset.image f), ?_, ?_, ?_⟩
    · intro e' he'
      rcases mem_image.mp he' with ⟨e, he, rfl⟩
      exact (isHom_iff.mp hfhom) e he
    · rw [card_image_of_injective _ (Finset.image_injective hfinj),
        card_edges_uniformMatching hr]
    · intro e₁' he₁' e₂' he₂' hne
      rcases mem_image.mp (mem_coe.mp he₁') with ⟨e₁, he₁, rfl⟩
      rcases mem_image.mp (mem_coe.mp he₂') with ⟨e₂, he₂, rfl⟩
      have hene : e₁ ≠ e₂ := fun h ↦ hne (congrArg (Finset.image f) h)
      have hdisj := pairwise_disjoint_uniformMatching_edges r t (mem_coe.mpr he₁)
        (mem_coe.mpr he₂) hene
      change Disjoint (e₁.image f) (e₂.image f)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases mem_image.mp hv₂ with ⟨x₂, hx₂, hx_eq⟩
      obtain rfl : x₂ = x₁ := hfinj hx_eq
      exact Finset.disjoint_left.mp hdisj hx₁ hx₂
  · rintro ⟨S, hSub, hCard, hDisj⟩
    let eS : Fin t ≃ ↥S := (S.equivFinOfCardEq hCard).symm
    let eEdge : ∀ i : Fin t, Fin r ≃ ↥(eS i).val := fun i ↦
      ((eS i).val.equivFinOfCardEq (H.edge_card _ (hSub (eS i).property))).symm
    let f : Fin t × Fin r → V := fun p ↦ (eEdge p.1 p.2).val
    have hfinj : Function.Injective f := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      have hi : i₁ = i₂ := by
        by_contra hne
        have hene : (eS i₁).val ≠ (eS i₂).val := fun h ↦ hne (eS.injective (Subtype.ext h))
        have hdisj := hDisj (mem_coe.mpr (eS i₁).property) (mem_coe.mpr (eS i₂).property) hene
        have hmem₁ : f (i₁, j₁) ∈ (eS i₁).val := (eEdge i₁ j₁).property
        have hmem₂ : f (i₁, j₁) ∈ (eS i₂).val := hEq ▸ (eEdge i₂ j₂).property
        exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂
      subst hi
      have hj : j₁ = j₂ := (eEdge i₁).injective (Subtype.ext hEq)
      subst hj
      rfl
    have hfhom : (uniformMatching r t).IsHom H f := isHom_iff.mpr fun e he ↦ by
      rcases mem_edges_uniformMatching_iff.mp he with ⟨i, rfl⟩
      have himg : ((Finset.univ : Finset (Fin r)).image fun j : Fin r ↦ (i, j)).image f =
          (eS i).val := by
        ext v
        simp only [mem_image, mem_univ, true_and, exists_exists_eq_and]
        refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eEdge i j).property, fun hv ↦ ?_⟩
        refine ⟨(eEdge i).symm ⟨v, hv⟩, ?_⟩
        dsimp only [f]
        rw [(eEdge i).apply_symm_apply ⟨v, hv⟩]
      rw [himg]
      exact hSub (eS i).property
    exact embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, hfhom⟩⟩

end UniformMatching

/-! ### 2. Unmarked Lagrangian base cases, lower bounds, and sharpness witness -/

section BaseAndSharpness

/-- The `0`-edge matching `uniformMatching r 0` has hypergraph Lagrangian `0`. -/
theorem simplexLagrangian_uniformMatching_zero (r : ℕ) :
    (uniformMatching r 0).simplexLagrangian = 0 :=
  simplexLagrangian_eq_zero_of_edges_empty (uniformMatching_zero_edges r)

/-- The `0`-edge matching `uniformMatching r 0` has Lagrangian density `0`. -/
theorem lagrangianDensity_uniformMatching_zero (r : ℕ) :
    (uniformMatching r 0).lagrangianDensity = 0 := by
  refine le_antisymm ?_ (uniformMatching r 0).lagrangianDensity_nonneg
  rw [lagrangianDensity_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨n, H, hfree, rfl⟩
  exfalso
  refine hfree (embeds_iff.mpr ⟨fun p ↦ Fin.elim0 p.1, isEmbed_iff.mpr
    ⟨fun p ↦ Fin.elim0 p.1, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  rw [uniformMatching_zero_edges] at he
  exact absurd he (notMem_empty _)

/-- The single-edge matching `uniformMatching r 1` is isomorphic to `complete r (Fin r)`. -/
theorem uniformMatching_one_iso_complete (r : ℕ) :
    (uniformMatching r 1).IsIso (complete r (Fin r)) := by
  let φ : Fin 1 × Fin r ≃ Fin r :=
    { toFun := fun p ↦ p.2
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl }
  refine isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  have he_univ : e = Finset.univ := eq_univ_of_card e (by
    simpa [Fintype.card_prod, Fintype.card_fin] using he)
  have hlhs : e ∈ (uniformMatching r 1).edges := by
    rw [he_univ, mem_edges_uniformMatching_iff]
    refine ⟨0, ?_⟩
    ext ⟨i, j⟩
    simp only [mem_univ, mem_image, true_and, Prod.mk.injEq, exists_eq_right, true_iff]
    exact Subsingleton.elim (0 : Fin 1) i
  have hrhs : e.map φ.toEmbedding ∈ (complete r (Fin r)).edges := by
    rw [mem_edges_complete, card_map]
    exact he
  exact iff_of_true hlhs hrhs

/-- For `1 ≤ r`, the single-edge matching `uniformMatching r 1` has Lagrangian `(r : ℝ)⁻¹ ^ r`. -/
theorem simplexLagrangian_uniformMatching_one {r : ℕ} (hr : 1 ≤ r) :
    (uniformMatching r 1).simplexLagrangian = (r : ℝ)⁻¹ ^ r :=
  (uniformMatching_one_iso_complete r).simplexLagrangian_eq.trans
    (simplexLagrangian_complete_self hr)

/-- The single-edge matching `uniformMatching r 1` has Lagrangian density `0`. -/
theorem lagrangianDensity_uniformMatching_one (r : ℕ) :
    (uniformMatching r 1).lagrangianDensity = 0 :=
  (uniformMatching_one_iso_complete r).lagrangianDensity_eq.trans
    (lagrangianDensity_complete_self r)

/-- For `1 ≤ r` and `1 ≤ t`, `uniformMatching r t` does not embed into the complete `r`-uniform
hypergraph on `r * t - 1` vertices. -/
theorem not_embeds_uniformMatching_complete_pred {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ¬ (uniformMatching r t).Embeds (complete r (Fin (r * t - 1))) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hfinj : Function.Injective f := (isEmbed_iff.mp hf).1
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  have hpos : 0 < r * t := Nat.mul_pos hr ht
  rw [mul_comm t r] at hle
  omega

/-- Lower bound from `complete r (Fin (r * t - 1))`: for `1 ≤ r`, `1 ≤ t`, and `2 ≤ r * t`,
`r! * choose (r * t - 1) r / (r * t - 1) ^ r ≤ (uniformMatching r t).lagrangianDensity`. -/
theorem factorial_mul_choose_div_pow_le_lagrangianDensity_uniformMatching {r t : ℕ} (hr : 1 ≤ r)
    (ht : 1 ≤ t) (hrt : 2 ≤ r * t) :
    (r.factorial : ℝ) * (((r * t - 1).choose r : ℕ) : ℝ) / ((r * t - 1 : ℕ) : ℝ) ^ r ≤
      (uniformMatching r t).lagrangianDensity := by
  have hpos : 1 ≤ r * t - 1 := by omega
  have hbound := factorial_mul_simplexLagrangian_le_lagrangianDensity
    (not_embeds_uniformMatching_complete_pred hr ht)
  rw [simplexLagrangian_complete_fin r hpos, inv_pow, ← mul_assoc, ← div_eq_mul_inv] at hbound
  exact hbound

/-- Sharpness and non-vacuity witness: `complete 3 (Fin 6)` embeds `uniformMatching 3 2` and has
normalized Lagrangian `3! * λ(K_6^{(3)}) = 5 / 9 > 12 / 25`, showing that
`uniformMatching 3 2`-freeness cannot be omitted from the Jiang–Peng–Wu threshold. -/
theorem complete_three_six_embeds_uniformMatching_two_and_exceeds :
    (uniformMatching 3 2).Embeds (complete 3 (Fin 6)) ∧
      (12 : ℝ) / 25 < (Nat.factorial 3 : ℝ) * (complete 3 (Fin 6)).simplexLagrangian ∧
      (Nat.factorial 3 : ℝ) * (complete 3 (Fin 6)).simplexLagrangian = 5 / 9 := by
  refine ⟨?_, ?_, ?_⟩
  · let f : Fin 2 × Fin 3 → Fin 6 := fun p ↦ ⟨3 * p.1.val + p.2.val, by omega⟩
    have hfinj : Function.Injective f := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      have hval : 3 * i₁.val + j₁.val = 3 * i₂.val + j₂.val := congrArg Fin.val hEq
      have hi : i₁ = i₂ := Fin.ext (by omega)
      have hj : j₁ = j₂ := Fin.ext (by omega)
      simp [hi, hj]
    exact embeds_iff.mpr
      ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_complete_right_of_injective hfinj⟩⟩
  · rw [simplexLagrangian_complete_fin 3 (by omega : 1 ≤ 6)]
    norm_num [Nat.factorial, Nat.choose]
  · rw [simplexLagrangian_complete_fin 3 (by omega : 1 ≤ 6)]
    norm_num [Nat.factorial, Nat.choose]

end BaseAndSharpness

/-! ### 3. Proof of the Jiang–Peng–Wu theorem and threshold criteria -/

section JiangPengWu

private lemma sum_prod_le_coordShift {n : ℕ} {i j : Fin n} (hij : i < j)
    {y : Fin n → ℝ} (hy_nn : ∀ v, 0 ≤ y v) (hy_anti : Antitone y)
    (𝒜 : Finset (Finset (Fin n))) :
    ∑ e ∈ 𝒜, ∏ v ∈ e, y v ≤ ∑ e ∈ Finset.coordShift i j 𝒜, ∏ v ∈ e, y v := by
  let f : Finset (Fin n) → Finset (Fin n) := fun e ↦
    if i ∉ e ∧ j ∈ e ∧ insert i (e.erase j) ∉ 𝒜 then insert i (e.erase j) else e
  have hbij : ∑ e ∈ 𝒜, ∏ v ∈ f e, y v = ∑ e ∈ Finset.coordShift i j 𝒜, ∏ v ∈ e, y v := by
    refine Finset.sum_bij (fun e _ ↦ f e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      dsimp only [f]
      split_ifs with h
      · refine Finset.mem_coordShift.mpr (Or.inr ⟨h.2.2, mem_insert_self _ _, ?_, ?_⟩)
        · simp [hij.ne.symm]
        · rwa [erase_insert (mt mem_of_mem_erase h.1), insert_erase h.2.1]
      · refine Finset.mem_coordShift.mpr (Or.inl ⟨he, fun hi hj ↦ ?_⟩)
        by_contra hnot
        exact h ⟨hi, hj, hnot⟩
    · intro e₁ he₁ e₂ he₂ hEq
      dsimp only [f] at hEq
      by_cases h₁ : i ∉ e₁ ∧ j ∈ e₁ ∧ insert i (e₁.erase j) ∉ 𝒜 <;>
        by_cases h₂ : i ∉ e₂ ∧ j ∈ e₂ ∧ insert i (e₂.erase j) ∉ 𝒜
      · rw [ite_eq_left h₁, ite_eq_left h₂] at hEq
        have hback := congrArg (fun S : Finset (Fin n) ↦ insert j (S.erase i)) hEq
        rwa [erase_insert (mt mem_of_mem_erase h₁.1), insert_erase h₁.2.1,
          erase_insert (mt mem_of_mem_erase h₂.1), insert_erase h₂.2.1] at hback
      · rw [ite_eq_left h₁, ite_eq_right h₂] at hEq
        exact absurd (hEq ▸ he₂) h₁.2.2
      · rw [ite_eq_right h₁, ite_eq_left h₂] at hEq
        exact absurd (hEq.symm ▸ he₁) h₂.2.2
      · rw [ite_eq_right h₁, ite_eq_right h₂] at hEq
        exact hEq
    · intro b hb
      rcases Finset.mem_coordShift.mp hb with ⟨hb𝒜, hfix⟩ | ⟨hbnot, hi, hj, hins⟩
      · refine ⟨b, hb𝒜, ?_⟩
        dsimp only [f]
        split_ifs with h
        · exact absurd (hfix h.1 h.2.1) h.2.2
        · rfl
      · refine ⟨insert j (b.erase i), hins, ?_⟩
        dsimp only [f]
        have hi' : i ∉ insert j (b.erase i) := by simp [hij.ne]
        have hj' : j ∈ insert j (b.erase i) := mem_insert_self _ _
        have hback : insert i ((insert j (b.erase i)).erase j) = b := by
          rw [erase_insert (mt mem_of_mem_erase hj), insert_erase hi]
        have hnot' : insert i ((insert j (b.erase i)).erase j) ∉ 𝒜 := by rwa [hback]
        rw [ite_eq_left ⟨hi', hj', hnot'⟩, hback]
  rw [← hbij]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  dsimp only [f]
  split_ifs with h
  · have hi_erase : i ∉ e.erase j := mt mem_of_mem_erase h.1
    rw [← Finset.mul_prod_erase e y h.2.1, Finset.prod_insert hi_erase]
    exact mul_le_mul_of_nonneg_right (hy_anti hij.le) (Finset.prod_nonneg fun v _ ↦ hy_nn v)
  · exact le_rfl

private lemma sum_prod_le_of_isCoordShiftReachable {n : ℕ}
    {y : Fin n → ℝ} (hy_nn : ∀ v, 0 ≤ y v) (hy_anti : Antitone y)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hreach : Finset.IsCoordShiftReachable 𝒜 ℬ) :
    ∑ e ∈ 𝒜, ∏ v ∈ e, y v ≤ ∑ e ∈ ℬ, ∏ v ∈ e, y v :=
  hreach.preserve (P := fun 𝒞 ↦ ∑ e ∈ 𝒜, ∏ v ∈ e, y v ≤ ∑ e ∈ 𝒞, ∏ v ∈ e, y v) le_rfl
    fun _ hle _ _ hij ↦ hle.trans (sum_prod_le_coordShift hij hy_nn hy_anti _)

private lemma choose_three_real_eq {m : ℕ} (hm : 2 ≤ m) :
    ((m.choose 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  have hdesc : m.descFactorial 3 = Nat.factorial 3 * m.choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose m 3
  have hnat : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
    have hfac : Nat.factorial 3 = 6 := by decide
    have hdf : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    rw [← hfac, ← hdesc, hdf]
  have hreal : (6 : ℝ) * ((m.choose 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    have hcast : ((6 * m.choose 3 : ℕ) : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hm] at hcast
    norm_num at hcast
    exact hcast
  linarith

private lemma matching_lagrangian_step_bound {t : ℕ} (ht : 2 ≤ t) {a : ℝ} (ha1 : a ≤ 1) :
    (1 / 2 : ℝ) * a * (1 - a) ^ 2 +
      (((3 * (t - 1) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t - 1) - 1 : ℕ) : ℝ) ^ 3 * (1 - a) ^ 3 ≤
      (((3 * t - 1).choose 3 : ℕ) : ℝ) / ((3 * t - 1 : ℕ) : ℝ) ^ 3 := by
  let k : ℕ := 3 * t - 4
  have hk2 : 2 ≤ k := by omega
  have hprev : 3 * (t - 1) - 1 = k := by omega
  have hcurr : 3 * t - 1 = k + 3 := by omega
  rw [hprev, hcurr, choose_three_real_eq hk2, choose_three_real_eq (by omega : 2 ≤ k + 3)]
  have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  set kr : ℝ := (k : ℝ)
  have hkr_pos : 0 < kr := by linarith
  have hkr3_pos : 0 < kr + 3 := by linarith
  have h2k_pos : 0 < 2 * kr - 1 := by linarith
  have hk2_pos : 0 < kr + 2 := by linarith
  set c : ℝ := (kr - 1) * (kr - 2) / (6 * kr ^ 2)
  have hc_eq : kr * (kr - 1) * (kr - 2) / 6 / kr ^ 3 = c := by
    dsimp only [c]; field_simp [hkr_pos.ne']
  have hrhs_eq :
      ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2) / 6 /
        ((k + 3 : ℕ) : ℝ) ^ 3 = (kr + 2) * (kr + 1) / (6 * (kr + 3) ^ 2) := by
    push_cast
    have : kr + 3 ≠ 0 := hkr3_pos.ne'
    field_simp [this]
    ring
  rw [hc_eq, hrhs_eq]
  have h1m2c : 1 - 2 * c = (2 * kr - 1) * (kr + 2) / (3 * kr ^ 2) := by
    dsimp only [c]; field_simp [hkr_pos.ne']; ring
  have h1m2c_pos : 0 < 1 - 2 * c := by
    rw [h1m2c]
    exact div_pos (mul_pos h2k_pos hk2_pos) (by positivity)
  set u : ℝ := 1 - a
  have hu0 : 0 ≤ u := by linarith
  set z : ℝ := (1 - 2 * c) * u
  have hz0 : 0 ≤ z := mul_nonneg h1m2c_pos.le hu0
  have hcubic : (1 / 2 : ℝ) * a * u ^ 2 + c * u ^ 3 ≤ 2 / (27 * (1 - 2 * c) ^ 2) := by
    have hident :
        2 / (27 * (1 - 2 * c) ^ 2) - ((1 / 2 : ℝ) * a * u ^ 2 + c * u ^ 3) =
          (3 * z + 1) * (3 * z - 2) ^ 2 / (54 * (1 - 2 * c) ^ 2) := by
      have ha_eq : a = 1 - u := by dsimp only [u]; ring
      rw [ha_eq]
      dsimp only [z]
      field_simp [h1m2c_pos.ne']
      ring
    have hnonneg : 0 ≤ (3 * z + 1) * (3 * z - 2) ^ 2 / (54 * (1 - 2 * c) ^ 2) := by
      positivity
    linarith
  have hpeak : 2 / (27 * (1 - 2 * c) ^ 2) ≤ (kr + 2) * (kr + 1) / (6 * (kr + 3) ^ 2) := by
    rw [h1m2c]
    have hsimp :
        2 / (27 * ((2 * kr - 1) * (kr + 2) / (3 * kr ^ 2)) ^ 2) =
          2 * kr ^ 4 / (3 * (2 * kr - 1) ^ 2 * (kr + 2) ^ 2) := by
      field_simp [hkr_pos.ne', h2k_pos.ne', hk2_pos.ne']
      ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    set d : ℝ := kr - 2
    have hd0 : 0 ≤ d := by linarith
    have hpoly :
        (kr + 2) * (kr + 1) * (3 * (2 * kr - 1) ^ 2 * (kr + 2) ^ 2) -
          2 * kr ^ 4 * (6 * (kr + 3) ^ 2) =
          3 * (9 * d ^ 4 + 87 * d ^ 3 + 276 * d ^ 2 + 336 * d + 128) := by
      have hkr_d : kr = d + 2 := by dsimp only [d]; ring
      rw [hkr_d]
      ring
    have hpos : 0 ≤ 3 * (9 * d ^ 4 + 87 * d ^ 3 + 276 * d ^ 2 + 336 * d + 128) := by positivity
    linarith
  exact hcubic.trans hpeak

private lemma lagrangianEval_le_complete_of_injOn {r : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq W]
    (H : UniformHypergraph r V) (φ : V → W)
    (hinj : ∀ e ∈ H.edges, Set.InjOn φ (e : Set V))
    {y : V → ℝ} (hy_nn : ∀ v, 0 ≤ y v) :
    H.lagrangianEval y ≤
      (complete r W).lagrangianEval (fun w ↦ ∑ v ∈ univ.filter (fun v ↦ φ v = w), y v) := by
  classical
  let fib : W → Finset V := fun w ↦ univ.filter fun v ↦ φ v = w
  let y' : W → ℝ := fun w ↦ ∑ v ∈ fib w, y v
  have hmaps : ∀ e ∈ H.edges, e.image φ ∈ (complete r W).edges := fun e he ↦ by
    rw [mem_edges_complete, Finset.card_image_of_injOn (hinj e he), H.edge_card e he]
  rw [lagrangianEval_def, lagrangianEval_def]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  let Sf : Finset (Finset V) := H.edges.filter fun e ↦ e.image φ = f
  have hex : ∀ (e : Finset V) (_ : e ∈ Sf) (w : W) (_ : w ∈ f), ∃ v ∈ e, φ v = w :=
    fun e he w hw ↦ mem_image.mp ((mem_filter.mp he).2.symm ▸ hw)
  let sec : ↥Sf → (w : W) → w ∈ f → V := fun e w hw ↦ (hex e.val e.property w hw).choose
  have hsec_mem : ∀ (e : ↥Sf) (w : W) (hw : w ∈ f), sec e w hw ∈ e.val := fun e w hw ↦
    (hex e.val e.property w hw).choose_spec.1
  have hsec_φ : ∀ (e : ↥Sf) (w : W) (hw : w ∈ f), φ (sec e w hw) = w := fun e w hw ↦
    (hex e.val e.property w hw).choose_spec.2
  have hsec_img : ∀ e : ↥Sf, f.attach.image (fun x ↦ sec e x.val x.property) = e.val := fun e ↦ by
    ext v
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hsec_mem e w hw
    · intro hv
      have hφv : φ v ∈ f := (mem_filter.mp e.property).2 ▸ mem_image_of_mem φ hv
      exact ⟨φ v, hφv, hinj e.val (mem_filter.mp e.property).1 (hsec_mem e (φ v) hφv) hv
        (hsec_φ e (φ v) hφv)⟩
  have hsec_inj : Function.Injective sec := fun e₁ e₂ hEq ↦ by
    apply Subtype.ext
    rw [← hsec_img e₁, ← hsec_img e₂, hEq]
  have hsec_pi : ∀ e : ↥Sf, sec e ∈ f.pi fib := fun e ↦
    Finset.mem_pi.mpr fun w hw ↦ mem_filter.mpr ⟨mem_univ _, hsec_φ e w hw⟩
  have hprod_eq : ∀ e : ↥Sf, ∏ v ∈ e.val, y v = ∏ x ∈ f.attach, y (sec e x.val x.property) :=
      fun e ↦ by
    conv_lhs => rw [← hsec_img e]
    rw [Finset.prod_image]
    intro x₁ _ x₂ _ hEq
    apply Subtype.ext
    exact (hsec_φ e x₁.val x₁.property).symm.trans ((congrArg φ hEq).trans
        (hsec_φ e x₂.val x₂.property))
  calc ∑ e ∈ Sf, ∏ v ∈ e, y v
      = ∑ e ∈ Sf.attach, ∏ x ∈ f.attach, y (sec e x.val x.property) := by
          rw [← Finset.sum_attach Sf (fun e ↦ ∏ v ∈ e, y v)]
          exact Finset.sum_congr rfl fun e _ ↦ hprod_eq e
    _ = ∑ p ∈ Sf.attach.image sec, ∏ x ∈ f.attach, y (p x.val x.property) := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hsec_inj h]
    _ ≤ ∑ p ∈ f.pi fib, ∏ x ∈ f.attach, y (p x.val x.property) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp ↦ by rcases mem_image.mp hp with ⟨e, _, rfl⟩; exact hsec_pi e)
            (fun p _ _ ↦ Finset.prod_nonneg fun x _ ↦ hy_nn (p x.val x.property))
    _ = ∏ w ∈ f, ∑ v ∈ fib w, y v := (Finset.prod_sum f fib fun _ v ↦ y v).symm
    _ = ∏ w ∈ f, y' w := rfl

private lemma exists_matching_biUnion_eq_Ico {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : Finset.IsLeftCompressed ℱ)
    (hmatch : Finset.setMatchingNum (ℱ.filter fun e ↦ (⟨0, hn⟩ : Fin n) ∉ e) = t - 1) :
    ∃ M : Finset (Finset (Fin n)),
      Finset.IsSetMatching M (ℱ.filter fun e ↦ (⟨0, hn⟩ : Fin n) ∉ e) ∧
        #M = t - 1 ∧
        M.biUnion id = (univ : Finset (Fin n)).filter fun v ↦ 0 < v.val ∧ v.val < 3 * t - 2 := by
  classical
  let zero : Fin n := ⟨0, hn⟩
  let ℱ₀ : Finset (Finset (Fin n)) := ℱ.filter fun e ↦ zero ∉ e
  let ℳ : Finset (Finset (Finset (Fin n))) :=
    ℱ₀.powerset.filter fun M ↦ #M = t - 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id
  have hℳ_ne : ℳ.Nonempty := by
    rcases Finset.exists_isSetMatching_card_eq_setMatchingNum ℱ₀ with ⟨M₀, hM₀, hcard₀⟩
    rw [hmatch] at hcard₀
    rcases (Finset.isSetMatching_def M₀ ℱ₀).mp hM₀ with ⟨hsub₀, hdisj₀⟩
    exact ⟨M₀, mem_filter.mpr ⟨mem_powerset.mpr hsub₀, hcard₀, hdisj₀⟩⟩
  let weight : Finset (Finset (Fin n)) → ℕ := fun M ↦ ∑ e ∈ M, ∑ v ∈ e, v.val
  rcases Finset.exists_min_image ℳ weight hℳ_ne with ⟨M, hM, hMmin⟩
  rcases mem_filter.mp hM with ⟨hMsub_pow, hMcard, hMdisj⟩
  have hMsub : M ⊆ ℱ₀ := mem_powerset.mp hMsub_pow
  have hMedge_card : ∀ e ∈ M, #e = 3 := fun e he ↦ hsz (mem_filter.mp (hMsub he)).1
  have hUcard : #(M.biUnion id) = 3 * t - 3 := by
    rw [Finset.card_biUnion (fun a ha b hb hab ↦ hMdisj (mem_coe.mpr ha) (mem_coe.mpr hb) hab)]
    calc ∑ e ∈ M, #e = ∑ _e ∈ M, 3 := Finset.sum_congr rfl hMedge_card
      _ = #M * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 3 * t - 3 := by rw [hMcard]; omega
  let I : Finset (Fin n) := univ.filter fun v ↦ 0 < v.val ∧ v.val < 3 * t - 2
  have hU_sub_I : M.biUnion id ⊆ I := by
    intro w hw
    by_contra hwI
    rcases mem_biUnion.mp hw with ⟨e, heM, hwe⟩
    have h0_not_e : zero ∉ e := (mem_filter.mp (hMsub heM)).2
    have hw_pos : 0 < w.val := by
      by_contra h0
      have hw0 : w = zero := Fin.ext (by change w.val = 0; omega)
      exact h0_not_e (hw0 ▸ hwe)
    have hw_ge : 3 * t - 2 ≤ w.val := by
      simp only [I, mem_filter, mem_univ, true_and, not_and, not_lt] at hwI
      exact hwI hw_pos
    have hIcard : #I = 3 * t - 3 := by
      have himg : I.image Fin.val = Finset.Ico 1 (3 * t - 2) := by
        ext k
        simp only [I, mem_image, mem_filter, mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨hv1, hv2⟩
        · rintro ⟨hk1, hk2⟩
          exact ⟨⟨k, by omega⟩, ⟨hk1, hk2⟩, rfl⟩
      rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ico]
      omega
    have hlt_inter : #(M.biUnion id ∩ I) < #I := by
      have hsub : M.biUnion id ∩ I ⊆ (M.biUnion id).erase w := fun v hv ↦
        mem_erase.mpr ⟨fun hvw ↦ hwI (hvw ▸ (mem_inter.mp hv).2), (mem_inter.mp hv).1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw, hUcard] at hle
      omega
    have hsdiff_ne : (I \ M.biUnion id).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter I (M.biUnion id)
      rw [Finset.inter_comm] at h1
      omega
    rcases hsdiff_ne with ⟨u, hu⟩
    rcases mem_sdiff.mp hu with ⟨huI, huU⟩
    rcases (mem_filter.mp huI).2 with ⟨hu_pos, hu_lt⟩
    have hu_lt_w : u < w := Fin.lt_def.mpr (by omega)
    have hu_not_any : ∀ f ∈ M, u ∉ f := fun f hf huf ↦
      huU (mem_biUnion.mpr ⟨f, hf, huf⟩)
    have hu_not_e : u ∉ e := hu_not_any e heM
    let e' : Finset (Fin n) := insert u (e.erase w)
    have he'_mem_ℱ : e' ∈ ℱ :=
      (Finset.isLeftCompressed_iff_forall_mem_insert_erase.mp hlc) u w hu_lt_w e
        (mem_filter.mp (hMsub heM)).1 hwe hu_not_e
    have he'_mem_ℱ₀ : e' ∈ ℱ₀ := by
      refine mem_filter.mpr ⟨he'_mem_ℱ, fun h0 ↦ ?_⟩
      rcases mem_insert.mp h0 with h0u | h0e
      · have : u.val = 0 := congrArg Fin.val h0u.symm
        omega
      · exact h0_not_e (mem_of_mem_erase h0e)
    have he'_not_erase : e' ∉ M.erase e := fun hmem ↦
      hu_not_any e' (mem_of_mem_erase hmem) (mem_insert_self u _)
    let M' : Finset (Finset (Fin n)) := insert e' (M.erase e)
    have hM'_mem : M' ∈ ℳ := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hfer
        · exact he'_mem_ℱ₀
        · exact hMsub (mem_of_mem_erase hfer)
      · rw [Finset.card_insert_of_notMem he'_not_erase, Finset.card_erase_of_mem heM, hMcard]
        omega
      · intro f₁ hf₁ f₂ hf₂ hne
        have hf₁' : f₁ ∈ M' := mem_coe.mp hf₁
        have hf₂' : f₂ ∈ M' := mem_coe.mp hf₂
        rcases mem_insert.mp hf₁' with rfl | h1 <;> rcases mem_insert.mp hf₂' with rfl | h2
        · exact absurd rfl hne
        · change Disjoint e' f₂
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases mem_insert.mp hv1 with rfl | hve
          · exact hu_not_any f₂ (mem_of_mem_erase h2) hv2
          · exact Finset.disjoint_left.mp
              (hMdisj (mem_coe.mpr heM) (mem_coe.mpr (mem_of_mem_erase h2))
                (ne_of_mem_erase h2).symm)
              (mem_of_mem_erase hve) hv2
        · change Disjoint f₁ e'
          rw [Finset.disjoint_right]
          intro v hv2 hv1
          rcases mem_insert.mp hv2 with rfl | hve
          · exact hu_not_any f₁ (mem_of_mem_erase h1) hv1
          · exact Finset.disjoint_left.mp
              (hMdisj (mem_coe.mpr (mem_of_mem_erase h1)) (mem_coe.mpr heM) (ne_of_mem_erase h1))
              hv1 (mem_of_mem_erase hve)
        · exact hMdisj (mem_coe.mpr (mem_of_mem_erase h1))
            (mem_coe.mpr (mem_of_mem_erase h2)) hne
    have hweight_lt : weight M' < weight M := by
      dsimp only [weight, M']
      rw [Finset.sum_insert he'_not_erase, ← Finset.add_sum_erase M _ heM]
      have hu_not_er : u ∉ e.erase w := mt mem_of_mem_erase hu_not_e
      have he_sum : ∑ v ∈ e', v.val < ∑ v ∈ e, v.val := by
        dsimp only [e']
        rw [Finset.sum_insert hu_not_er, ← Finset.add_sum_erase e _ hwe]
        omega
      omega
    exact not_lt_of_ge (hMmin M' hM'_mem) hweight_lt
  have h3t_le_n : 3 * t - 2 ≤ n := by
    have hsub_er : M.biUnion id ⊆ univ.erase zero := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨e, heM, hve⟩
      exact mem_erase.mpr ⟨fun hv0 ↦ (mem_filter.mp (hMsub heM)).2 (hv0 ▸ hve), mem_univ v⟩
    have hle := Finset.card_le_card hsub_er
    rw [hUcard, Finset.card_erase_of_mem (mem_univ zero), Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hIcard : #I = 3 * t - 3 := by
    have himg : I.image Fin.val = Finset.Ico 1 (3 * t - 2) := by
      ext k
      simp only [I, mem_image, mem_filter, mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨hv1, hv2⟩
      · rintro ⟨hk1, hk2⟩
        exact ⟨⟨k, by omega⟩, ⟨hk1, hk2⟩, rfl⟩
    rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ico]
    omega
  have hU_eq_I : M.biUnion id = I := Finset.eq_of_subset_of_card_le hU_sub_I (by omega)
  exact ⟨M, (Finset.isSetMatching_def M ℱ₀).mpr ⟨hMsub, hMdisj⟩, hMcard, hU_eq_I⟩

private lemma two_le_card_inter_initial_of_isLeftCompressed {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : Finset.IsLeftCompressed ℱ) (hm : Finset.setMatchingNum ℱ ≤ t - 1)
    (hmatch : Finset.setMatchingNum (ℱ.filter fun e ↦ (⟨0, hn⟩ : Fin n) ∉ e) = t - 1) :
    ∀ e ∈ ℱ, 2 ≤ #(e ∩ (univ : Finset (Fin n)).filter fun v ↦ v.val < 3 * t - 2) := by
  classical
  let zero : Fin n := ⟨0, hn⟩
  let ℱ₀ : Finset (Finset (Fin n)) := ℱ.filter fun e ↦ zero ∉ e
  let S : Finset (Fin n) := univ.filter fun v ↦ v.val < 3 * t - 2
  let I : Finset (Fin n) := univ.filter fun v ↦ 0 < v.val ∧ v.val < 3 * t - 2
  rcases exists_matching_biUnion_eq_Ico ht hn hsz hlc hmatch with ⟨M, hM, hMcard, hUeq⟩
  change M.biUnion id = I at hUeq
  rcases (Finset.isSetMatching_def M ℱ₀).mp hM with ⟨hMsub, hMdisj⟩
  have hMsub_ℱ : M ⊆ ℱ := fun f hf ↦ (mem_filter.mp (hMsub hf)).1
  intro e he
  by_contra hlt
  change ¬ 2 ≤ #(e ∩ S) at hlt
  have hle1 : #(e ∩ S) ≤ 1 := by omega
  have hI_sub_S : I ⊆ S := fun v hv ↦
    mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.2⟩
  have hcard_eI : #(e ∩ I) ≤ 1 :=
    (Finset.card_le_card (Finset.inter_subset_inter_left hI_sub_S)).trans hle1
  by_cases hemp : e ∩ I = ∅
  · have hdisj_e : ∀ f ∈ M, Disjoint e f := fun f hf ↦ by
      rw [Finset.disjoint_left]
      intro v hve hvf
      have hvI : v ∈ I := hUeq ▸ mem_biUnion.mpr ⟨f, hf, hvf⟩
      have : v ∈ e ∩ I := mem_inter.mpr ⟨hve, hvI⟩
      rw [hemp] at this
      exact notMem_empty v this
    have he_not_M : e ∉ M := fun heM ↦ by
      have hd := hdisj_e e heM
      rw [disjoint_self, Finset.bot_eq_empty] at hd
      have hc := hsz he
      rw [hd, card_empty] at hc
      omega
    have hM'_match : Finset.IsSetMatching (insert e M) ℱ := by
      refine (Finset.isSetMatching_def _ _).mpr ⟨Finset.insert_subset he hMsub_ℱ, ?_⟩
      intro f₁ hf₁ f₂ hf₂ hne
      rcases mem_insert.mp (mem_coe.mp hf₁) with rfl | h1 <;>
        rcases mem_insert.mp (mem_coe.mp hf₂) with rfl | h2
      · exact absurd rfl hne
      · exact hdisj_e f₂ h2
      · exact (hdisj_e f₁ h1).symm
      · exact hMdisj (mem_coe.mpr h1) (mem_coe.mpr h2) hne
    have hle := Finset.le_setMatchingNum_of_isSetMatching hM'_match
    rw [Finset.card_insert_of_notMem he_not_M, hMcard] at hle
    omega
  · rcases Finset.ne_empty_iff_nonempty.mp hemp with ⟨a, ha⟩
    have ha_eq : e ∩ I = {a} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ ?_⟩
      by_contra hba
      have h2 : 2 ≤ #(e ∩ I) := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ e ∩ I := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hxb
          · exact ha
          · exact (mem_singleton.mp hxb) ▸ hb
        calc 2 = #({a, b} : Finset (Fin n)) := (Finset.card_pair (Ne.symm hba)).symm
          _ ≤ #(e ∩ I) := Finset.card_le_card hsub
      omega
    have hae : a ∈ e := (mem_inter.mp ha).1
    have haI : a ∈ I := (mem_inter.mp ha).2
    have h0_not_e : zero ∉ e := fun h0e ↦ by
      have h0S : zero ∈ S := mem_filter.mpr ⟨mem_univ zero, by change 0 < 3 * t - 2; omega⟩
      have h0_ne_a : zero ≠ a := fun hEq ↦ by
        have hpos : 0 < a.val := (mem_filter.mp haI).2.1
        have h0val : a.val = 0 := congrArg Fin.val hEq.symm
        omega
      have hsub : ({zero, a} : Finset (Fin n)) ⊆ e ∩ S := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxa
        · exact mem_inter.mpr ⟨h0e, h0S⟩
        · exact (mem_singleton.mp hxa) ▸ mem_inter.mpr ⟨hae, hI_sub_S haI⟩
      have h2 : 2 ≤ #(e ∩ S) := by
        calc 2 = #({zero, a} : Finset (Fin n)) := (Finset.card_pair h0_ne_a).symm
          _ ≤ #(e ∩ S) := Finset.card_le_card hsub
      omega
    have haU : a ∈ M.biUnion id := hUeq.symm ▸ haI
    rcases mem_biUnion.mp haU with ⟨f, hfM, haf⟩
    have h0_not_f : zero ∉ f := (mem_filter.mp (hMsub hfM)).2
    have h0_lt_a : zero < a := Fin.lt_def.mpr (mem_filter.mp haI).2.1
    let f' : Finset (Fin n) := insert zero (f.erase a)
    have hf'_mem_ℱ : f' ∈ ℱ :=
      (Finset.isLeftCompressed_iff_forall_mem_insert_erase.mp hlc) zero a h0_lt_a f
        (hMsub_ℱ hfM) haf h0_not_f
    have hdisj_e_f' : Disjoint e f' := by
      rw [Finset.disjoint_left]
      intro v hve hvf'
      rcases mem_insert.mp hvf' with rfl | hvf_er
      · exact h0_not_e hve
      · have hvf : v ∈ f := mem_of_mem_erase hvf_er
        have hvI : v ∈ I := hUeq ▸ mem_biUnion.mpr ⟨f, hfM, hvf⟩
        have hva : v = a := mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨hve, hvI⟩)
        exact (ne_of_mem_erase hvf_er) hva
    have hdisj_e_g : ∀ g ∈ M.erase f, Disjoint e g := fun g hg ↦ by
      rw [Finset.disjoint_left]
      intro v hve hvg
      have hvI : v ∈ I := hUeq ▸ mem_biUnion.mpr ⟨g, mem_of_mem_erase hg, hvg⟩
      have hva : v = a := mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨hve, hvI⟩)
      exact Finset.disjoint_left.mp
        (hMdisj (mem_coe.mpr (mem_of_mem_erase hg)) (mem_coe.mpr hfM) (ne_of_mem_erase hg))
        hvg (hva ▸ haf)
    have hdisj_f'_g : ∀ g ∈ M.erase f, Disjoint f' g := fun g hg ↦ by
      rw [Finset.disjoint_left]
      intro v hvf' hvg
      rcases mem_insert.mp hvf' with rfl | hvf_er
      · exact (mem_filter.mp (hMsub (mem_of_mem_erase hg))).2 hvg
      · exact Finset.disjoint_left.mp
          (hMdisj (mem_coe.mpr hfM) (mem_coe.mpr (mem_of_mem_erase hg)) (ne_of_mem_erase hg).symm)
          (mem_of_mem_erase hvf_er) hvg
    have hne_of_disj : ∀ {A B : Finset (Fin n)}, A ∈ ℱ → Disjoint A B → A ≠ B := fun hA hd hEq ↦ by
      subst hEq
      rw [disjoint_self, Finset.bot_eq_empty] at hd
      have hc := hsz hA
      rw [hd, card_empty] at hc
      omega
    have hf'_not_er : f' ∉ M.erase f := fun hmem ↦
      hne_of_disj hf'_mem_ℱ (hdisj_f'_g f' hmem) rfl
    have he_not_ins : e ∉ insert f' (M.erase f) := fun hmem ↦ by
      rcases mem_insert.mp hmem with rfl | hger
      · exact hne_of_disj he hdisj_e_f' rfl
      · exact hne_of_disj he (hdisj_e_g e hger) rfl
    let M' : Finset (Finset (Fin n)) := insert e (insert f' (M.erase f))
    have hM'_match : Finset.IsSetMatching M' ℱ := by
      refine (Finset.isSetMatching_def M' ℱ).mpr ⟨?_, ?_⟩
      · intro g hg
        rcases mem_insert.mp hg with rfl | hg1
        · exact he
        · rcases mem_insert.mp hg1 with rfl | hg2
          · exact hf'_mem_ℱ
          · exact hMsub_ℱ (mem_of_mem_erase hg2)
      · intro g₁ hg₁ g₂ hg₂ hne
        rcases mem_insert.mp (mem_coe.mp hg₁) with rfl | h1 <;>
          rcases mem_insert.mp (mem_coe.mp hg₂) with rfl | h2
        · exact absurd rfl hne
        · rcases mem_insert.mp h2 with rfl | h2'
          · exact hdisj_e_f'
          · exact hdisj_e_g g₂ h2'
        · rcases mem_insert.mp h1 with rfl | h1'
          · exact hdisj_e_f'.symm
          · exact (hdisj_e_g g₁ h1').symm
        · rcases mem_insert.mp h1 with rfl | h1' <;>
            rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_f'_g g₂ h2'
          · exact (hdisj_f'_g g₁ h1').symm
          · exact hMdisj (mem_coe.mpr (mem_of_mem_erase h1'))
              (mem_coe.mpr (mem_of_mem_erase h2')) hne
    have hle := Finset.le_setMatchingNum_of_isSetMatching hM'_match
    have hcard_M' : #M' = t := by
      dsimp only [M']
      rw [Finset.card_insert_of_notMem he_not_ins, Finset.card_insert_of_notMem hf'_not_er,
        Finset.card_erase_of_mem hfM, hMcard]
      omega
    omega

private lemma simplexLagrangian_le_choose_div_pow_of_setMatchingNum_le :
    ∀ {t : ℕ}, 1 ≤ t → ∀ {n : ℕ} (H : UniformHypergraph 3 (Fin n)),
      Finset.setMatchingNum H.edges ≤ t - 1 →
        H.simplexLagrangian ≤ (((3 * t - 1).choose 3 : ℕ) : ℝ) / ((3 * t - 1 : ℕ) : ℝ) ^ 3
  | 0, ht, _, _, _ => by omega
  | 1, _, n, H, hm => by
      have hm0 : Finset.setMatchingNum H.edges = 0 := by omega
      have hemp : H.edges = ∅ := Finset.setMatchingNum_eq_zero_iff.mp hm0
      rw [simplexLagrangian_eq_zero_of_edges_empty hemp]
      positivity
  | t + 2, _, n, H, hm => by
      classical
      by_cases hn0 : n = 0
      · subst hn0
        have hemp : H.edges = ∅ := by
          ext e
          simp only [notMem_empty, iff_false]
          intro he
          have hcard := H.edge_card e he
          have he0 : e = ∅ := Finset.eq_empty_of_isEmpty e
          rw [he0, card_empty] at hcard
          omega
        rw [simplexLagrangian_eq_zero_of_edges_empty hemp]
        positivity
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        rcases H.exists_probSimplex_lagrangianEval_eq with ⟨x, hx_prob, hx_eq⟩
        let σ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ x)
        let y : Fin n → ℝ := x ∘ σ
        have hy_anti : Antitone y := fun i j hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ x) hij
        rcases Hypermatrix.mem_probSimplex.mp hx_prob with ⟨hx_nn, hx_sum⟩
        have hy_nn : ∀ v : Fin n, 0 ≤ y v := fun v ↦ hx_nn (σ v)
        have hy_sum : ∑ v : Fin n, y v = 1 := by
          simpa [y, Function.comp_apply] using (Equiv.sum_comp σ x).trans hx_sum
        let H₁ : UniformHypergraph 3 (Fin n) := H.mapEquiv σ.symm
        have hH₁_eval : H₁.lagrangianEval y = H.simplexLagrangian := by
          rw [← hx_eq, lagrangianEval_mapEquiv]
          have hcomp : y ∘ σ.symm = x := by ext v; simp [y]
          rw [hcomp]
        have hH₁_match : Finset.setMatchingNum H₁.edges ≤ t + 1 := by
          have hedges : H₁.edges = H.edges.image (Finset.map σ.symm.toEmbedding) := by
            ext e
            simp [H₁, edges_mapEquiv]
          rw [hedges, Finset.setMatchingNum_image_equiv]
          exact hm
        rcases Finset.exists_isCoordShiftReachable_isLeftCompressed H₁.edges with
          ⟨ℱ, hreach, hlc, _, _, hsz_imp⟩
        have hℱ_sz : (ℱ : Set (Finset (Fin n))).Sized 3 :=
          hsz_imp 3 fun e he ↦ H₁.edge_card e he
        have hℱ_match : Finset.setMatchingNum ℱ ≤ t + 1 :=
          hreach.setMatchingNum_le.trans hH₁_match
        have hℱ_eval : H.simplexLagrangian ≤ ∑ e ∈ ℱ, ∏ v ∈ e, y v := by
          rw [← hH₁_eval, lagrangianEval_def]
          exact sum_prod_le_of_isCoordShiftReachable hy_nn hy_anti hreach
        let zero : Fin n := ⟨0, hn⟩
        let ℱ₀ : Finset (Finset (Fin n)) := ℱ.filter fun e ↦ zero ∉ e
        have hℱ₀_match_le : Finset.setMatchingNum ℱ₀ ≤ t + 1 :=
          (Finset.setMatchingNum_mono (Finset.filter_subset _ _)).trans hℱ_match
        by_cases hcase : Finset.setMatchingNum ℱ₀ ≤ t
        · let ℱ₁ : Finset (Finset (Fin n)) := ℱ.filter fun e ↦ zero ∈ e
          let y₀ : Fin n → ℝ := fun v ↦ if v = zero then 0 else y v
          have hy₀_nn : ∀ v : Fin n, 0 ≤ y₀ v := fun v ↦ by
            dsimp only [y₀]; split_ifs
            · exact le_rfl
            · exact hy_nn v
          have hy₀_sum : ∑ v : Fin n, y₀ v = 1 - y zero := by
            have h1 : (∑ v : Fin n, y₀ v) + y zero = ∑ v : Fin n, y v := by
              rw [← Finset.add_sum_erase univ y (mem_univ zero),
                ← Finset.add_sum_erase univ y₀ (mem_univ zero)]
              have h0 : y₀ zero = 0 := by simp [y₀]
              have hrest : ∑ v ∈ univ.erase zero, y₀ v = ∑ v ∈ univ.erase zero, y v :=
                Finset.sum_congr rfl fun v hv ↦ by simp [y₀, ne_of_mem_erase hv]
              rw [h0, hrest]; ring
            linarith
          have hy_zero_le : y zero ≤ 1 := by
            have h := Finset.single_le_sum (fun v _ ↦ hy_nn v) (mem_univ zero)
            linarith
          let H₀ : UniformHypergraph 3 (Fin n) := ⟨ℱ₀, fun e he ↦ hℱ_sz (mem_filter.mp he).1⟩
          have hIH : H₀.simplexLagrangian ≤
              (((3 * (t + 1) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 1) - 1 : ℕ) : ℝ) ^ 3 :=
            simplexLagrangian_le_choose_div_pow_of_setMatchingNum_le (by omega) H₀ hcase
          have hbound₀ : ∑ e ∈ ℱ₀, ∏ v ∈ e, y v ≤
              (((3 * (t + 1) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 1) - 1 : ℕ) : ℝ) ^ 3 *
                (1 - y zero) ^ 3 := by
            have heq₀ : ∑ e ∈ ℱ₀, ∏ v ∈ e, y v = H₀.lagrangianEval y₀ := by
              rw [lagrangianEval_def]
              refine Finset.sum_congr rfl fun e he ↦ Finset.prod_congr rfl fun v hv ↦ ?_
              have hv0 : v ≠ zero := fun hEq ↦ (mem_filter.mp he).2 (hEq ▸ hv)
              simp [y₀, hv0]
            rw [heq₀]
            calc H₀.lagrangianEval y₀
                ≤ H₀.simplexLagrangian * (∑ v : Fin n, y₀ v) ^ 3 :=
                    H₀.lagrangianEval_le_simplexLagrangian_mul_pow hy₀_nn
              _ = H₀.simplexLagrangian * (1 - y zero) ^ 3 := by rw [hy₀_sum]
              _ ≤ (((3 * (t + 1) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 1) - 1 : ℕ) : ℝ) ^ 3 *
                    (1 - y zero) ^ 3 :=
                    mul_le_mul_of_nonneg_right hIH (pow_nonneg (by linarith) 3)
          let G₁ : UniformHypergraph 2 (Fin n) :=
            ⟨ℱ₁.image fun e ↦ e.erase zero, fun f hf ↦ by
              rcases mem_image.mp hf with ⟨e, he, rfl⟩
              rcases mem_filter.mp he with ⟨heℱ, h0e⟩
              rw [Finset.card_erase_of_mem h0e, hℱ_sz heℱ]⟩
          have hbound₁ : ∑ e ∈ ℱ₁, ∏ v ∈ e, y v ≤ (1 / 2 : ℝ) * y zero * (1 - y zero) ^ 2 := by
            have heq₁ : ∑ e ∈ ℱ₁, ∏ v ∈ e, y v = y zero * G₁.lagrangianEval y₀ := by
              rw [lagrangianEval_def, Finset.mul_sum]
              have hinj_er : Set.InjOn (fun e : Finset (Fin n) ↦ e.erase zero) (ℱ₁ : Set _) := by
                intro e₁ he₁ e₂ he₂ hEq
                dsimp only at hEq
                have h1 : zero ∈ e₁ := (mem_filter.mp he₁).2
                have h2 : zero ∈ e₂ := (mem_filter.mp he₂).2
                rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
              change ∑ e ∈ ℱ₁, ∏ v ∈ e, y v =
                ∑ f ∈ ℱ₁.image (fun e ↦ e.erase zero), y zero * ∏ v ∈ f, y₀ v
              rw [Finset.sum_image hinj_er]
              refine Finset.sum_congr rfl fun e he ↦ ?_
              have h0e : zero ∈ e := (mem_filter.mp he).2
              rw [← Finset.mul_prod_erase e y h0e]
              congr 1
              refine Finset.prod_congr rfl fun v hv ↦ ?_
              simp [y₀, ne_of_mem_erase hv]
            have hG₁ := G₁.factorial_mul_lagrangianEval_le_pow hy₀_nn
            rw [hy₀_sum] at hG₁
            have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
            rw [hfac2] at hG₁
            have hG₁_half : G₁.lagrangianEval y₀ ≤ (1 / 2 : ℝ) * (1 - y zero) ^ 2 := by linarith
            rw [heq₁]
            calc y zero * G₁.lagrangianEval y₀
                ≤ y zero * ((1 / 2 : ℝ) * (1 - y zero) ^ 2) :=
                    mul_le_mul_of_nonneg_left hG₁_half (hy_nn zero)
              _ = (1 / 2 : ℝ) * y zero * (1 - y zero) ^ 2 := by ring
          have hsplit : ∑ e ∈ ℱ, ∏ v ∈ e, y v =
              (∑ e ∈ ℱ₁, ∏ v ∈ e, y v) + ∑ e ∈ ℱ₀, ∏ v ∈ e, y v :=
            (Finset.sum_filter_add_sum_filter_not ℱ (fun e ↦ zero ∈ e) _).symm
          have hstep := matching_lagrangian_step_bound (t := t + 2) (by omega) hy_zero_le
          have hstep' :
              (1 / 2 : ℝ) * y zero * (1 - y zero) ^ 2 +
                (((3 * (t + 1) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 1) - 1 : ℕ) : ℝ) ^ 3 *
                  (1 - y zero) ^ 3 ≤
                (((3 * (t + 2) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 2) - 1 : ℕ) : ℝ) ^ 3 := by
            simpa using hstep
          linarith
        · have hmatch_eq : Finset.setMatchingNum ℱ₀ = t + 1 := by omega
          have hinter := two_le_card_inter_initial_of_isLeftCompressed (t := t + 2) (by omega) hn
            hℱ_sz hlc hℱ_match hmatch_eq
          let m : ℕ := 3 * (t + 2) - 1
          have hm_ge : 5 ≤ m := by omega
          let φ : Fin n → Fin m := fun v ↦
            if h : v.val < m - 1 then ⟨v.val, by omega⟩ else ⟨m - 1, by omega⟩
          let H₂ : UniformHypergraph 3 (Fin n) := ⟨ℱ, fun e he ↦ hℱ_sz he⟩
          have hinj : ∀ e ∈ H₂.edges, Set.InjOn φ (e : Set (Fin n)) := by
            intro e he v₁ hv₁ v₂ hv₂ hEq
            have hv₁e : v₁ ∈ e := hv₁
            have hv₂e : v₂ ∈ e := hv₂
            by_cases h1 : v₁.val < m - 1 <;> by_cases h2 : v₂.val < m - 1
            · have hval : (φ v₁).val = (φ v₂).val := congrArg Fin.val hEq
              simp only [φ, dite_eq_left h1, dite_eq_left h2] at hval
              exact Fin.ext hval
            · have hval : (φ v₁).val = (φ v₂).val := congrArg Fin.val hEq
              simp only [φ, dite_eq_left h1, dite_eq_right h2] at hval
              omega
            · have hval : (φ v₁).val = (φ v₂).val := congrArg Fin.val hEq
              simp only [φ, dite_eq_right h1, dite_eq_left h2] at hval
              omega
            · by_contra hne
              let S : Finset (Fin n) := univ.filter fun v ↦ v.val < 3 * (t + 2) - 2
              have h2e : 2 ≤ #(e ∩ S) := hinter e he
              have hv₁_sdiff : v₁ ∈ e \ S :=
                mem_sdiff.mpr ⟨hv₁e, fun hS ↦ h1 (by
                  have := (mem_filter.mp hS).2
                  omega)⟩
              have hv₂_sdiff : v₂ ∈ e \ S :=
                mem_sdiff.mpr ⟨hv₂e, fun hS ↦ h2 (by
                  have := (mem_filter.mp hS).2
                  omega)⟩
              have hpair_sub : ({v₁, v₂} : Finset (Fin n)) ⊆ e \ S := by
                intro x hx
                rcases mem_insert.mp hx with rfl | hx2
                · exact hv₁_sdiff
                · exact (mem_singleton.mp hx2) ▸ hv₂_sdiff
              have h2_sdiff : 2 ≤ #(e \ S) := by
                calc 2 = #({v₁, v₂} : Finset (Fin n)) := (Finset.card_pair hne).symm
                  _ ≤ #(e \ S) := Finset.card_le_card hpair_sub
              have hsum_card := Finset.card_sdiff_add_card_inter e S
              have he3 : #e = 3 := hℱ_sz he
              omega
          let y' : Fin m → ℝ := fun w ↦ ∑ v ∈ univ.filter (fun v ↦ φ v = w), y v
          have hy'_prob : y' ∈ Hypermatrix.probSimplex (Fin m) := by
            refine Hypermatrix.mem_probSimplex.mpr ⟨fun w ↦ Finset.sum_nonneg fun v _ ↦ hy_nn v, ?_⟩
            dsimp only [y']
            rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _), hy_sum]
          have hcollapse : ∑ e ∈ ℱ, ∏ v ∈ e, y v ≤ (complete 3 (Fin m)).lagrangianEval y' := by
            simpa only [lagrangianEval_def] using
              lagrangianEval_le_complete_of_injOn H₂ φ hinj hy_nn
          have hcomp_le : (complete 3 (Fin m)).lagrangianEval y' ≤
              (((3 * (t + 2) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 2) - 1 : ℕ) : ℝ) ^ 3 := by
            calc (complete 3 (Fin m)).lagrangianEval y'
                ≤ (complete 3 (Fin m)).simplexLagrangian :=
                    (complete 3 (Fin m)).lagrangianEval_le_simplexLagrangian hy'_prob
              _ = (m.choose 3 : ℝ) * (m : ℝ)⁻¹ ^ 3 := simplexLagrangian_complete_fin 3 (by omega)
              _ = (((3 * (t + 2) - 1).choose 3 : ℕ) : ℝ) / ((3 * (t + 2) - 1 : ℕ) : ℝ) ^ 3 := by
                    rw [inv_pow, div_eq_mul_inv]
          exact hℱ_eval.trans (hcollapse.trans hcomp_le)

/-- **Jiang–Peng–Wu Matching Lagrangian Density Theorem**: for every `t ≥ 2`, the Lagrangian
density of the `3`-uniform `t`-edge matching `uniformMatching 3 t` equals
`3! * ((3 * t - 1).choose 3) / (3 * t - 1) ^ 3`.

Citation: T. Jiang, Y. Peng, and B. Wu (2018), *Lagrangian densities of some sparse hypergraphs and
Turán numbers of their extensions*, European J. Combin. 73, 20-36, Corollary 3.4. -/
theorem jiang_peng_wu_matching_lagrangianDensity (t : ℕ) (ht : 2 ≤ t) :
    (uniformMatching 3 t).lagrangianDensity =
      (Nat.factorial 3 : ℝ) * (((3 * t - 1).choose 3 : ℕ) : ℝ) / ((3 * t - 1 : ℕ) : ℝ) ^ 3 := by
  refine le_antisymm ?_
    (factorial_mul_choose_div_pow_le_lagrangianDensity_uniformMatching
      (by omega) (by omega) (by omega))
  rw [lagrangianDensity_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨n, H, hfree, rfl⟩
  have hm : Finset.setMatchingNum H.edges ≤ t - 1 := by
    rw [Finset.setMatchingNum_le_iff]
    intro M hM
    by_contra hlt
    have ht_le : t ≤ #M := by omega
    rcases Finset.exists_subset_card_eq ht_le with ⟨S, hSM, hScard⟩
    rcases (Finset.isSetMatching_def M H.edges).mp hM with ⟨hMsub, hMdisj⟩
    refine hfree ((embeds_uniformMatching_iff_exists_pairwise_disjoint (by omega : 1 ≤ 3)).mpr
      ⟨S, hSM.trans hMsub, hScard, hMdisj.subset (Finset.coe_subset.mpr hSM)⟩)
  have hle := simplexLagrangian_le_choose_div_pow_of_setMatchingNum_le (by omega) H hm
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (Nat.factorial 3 : ℝ))
  simpa [mul_div_assoc] using hmul

/-- Normalized Jiang–Peng–Wu embedding criterion: if `t ≥ 2` and
`3! * choose (3 * t - 1) 3 / (3 * t - 1) ^ 3 < 3! * H.simplexLagrangian`, then `H` contains `t`
pairwise disjoint hyperedges (`(uniformMatching 3 t).Embeds H`). -/
theorem embeds_uniformMatching_three_of_factorial_mul_simplexLagrangian_gt
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {t : ℕ} (ht : 2 ≤ t)
    (hlt :
      (Nat.factorial 3 : ℝ) * (((3 * t - 1).choose 3 : ℕ) : ℝ) / ((3 * t - 1 : ℕ) : ℝ) ^ 3 <
        (Nat.factorial 3 : ℝ) * H.simplexLagrangian) :
    (uniformMatching 3 t).Embeds H := by
  rw [← jiang_peng_wu_matching_lagrangianDensity t ht] at hlt
  exact embeds_of_lagrangianDensity_lt hlt

/-- Jiang–Peng–Wu Lagrangian threshold criterion: if `t ≥ 2` and
`choose (3 * t - 1) 3 / (3 * t - 1) ^ 3 < H.simplexLagrangian`, then
`(uniformMatching 3 t).Embeds H`. -/
theorem embeds_uniformMatching_three_of_simplexLagrangian_gt
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {t : ℕ} (ht : 2 ≤ t)
    (hlt : (((3 * t - 1).choose 3 : ℕ) : ℝ) / ((3 * t - 1 : ℕ) : ℝ) ^ 3 < H.simplexLagrangian) :
    (uniformMatching 3 t).Embeds H := by
  refine embeds_uniformMatching_three_of_factorial_mul_simplexLagrangian_gt ht ?_
  have hfac : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by positivity
  simpa [mul_div_assoc] using mul_lt_mul_of_pos_left hlt hfac

/-- Matching-existence form of the Jiang–Peng–Wu threshold: if `t ≥ 2` and
`choose (3 * t - 1) 3 / (3 * t - 1) ^ 3 < H.simplexLagrangian`, then `H` has a matching of `t`
pairwise disjoint hyperedges. -/
theorem exists_pairwise_disjoint_three_of_simplexLagrangian_gt
    {V : Type*} [Fintype V] {H : UniformHypergraph 3 V} {t : ℕ} (ht : 2 ≤ t)
    (hlt : (((3 * t - 1).choose 3 : ℕ) : ℝ) / ((3 * t - 1 : ℕ) : ℝ) ^ 3 < H.simplexLagrangian) :
    ∃ S : Finset (Finset V), S ⊆ H.edges ∧ #S = t ∧ (S : Set (Finset V)).PairwiseDisjoint id := by
  classical
  exact (embeds_uniformMatching_iff_exists_pairwise_disjoint (by omega : 1 ≤ 3)).mp
    (embeds_uniformMatching_three_of_simplexLagrangian_gt ht hlt)

end JiangPengWu

end TauCeti.UniformHypergraph
