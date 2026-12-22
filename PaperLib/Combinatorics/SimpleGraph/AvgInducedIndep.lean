module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Independence Number of Uniform Random Induced Subgraphs

This module develops the expected independence number `SimpleGraph.avgInducedIndepNum` and the
normalized average random induced independence ratio `SimpleGraph.avgInducedIndepRatio` over
`Mathlib`'s `SimpleGraph`, proved under standard Lean axioms, together with the canonical `Prop`
formulation of the Friedgut–Kalai–Kindler average induced independence conjecture:

1. **Expected random induced independence (`SimpleGraph.avgInducedIndepNum`,
   `SimpleGraph.avgInducedIndepRatio`)**: uniform expectation over `Finset V`, isomorphism
   invariance, sharp upper bounds by `G.indepNum / |V|` and `1 / 2`, and exact evaluation on
   edgeless graphs.
2. **Disjoint-union linearity and blowup invariance (`SimpleGraph.avgInducedIndepNum_disjointUnion`,
   `SimpleGraph.avgInducedIndepRatio_disjointUnion_const`)**: additivity over finite indexed
   `SimpleGraph.disjointUnion` and exact invariance of `avgInducedIndepRatio` under `M`-fold
   vertex-disjoint blowups.
3. **Friedgut–Kalai–Kindler average induced independence conjecture
   (`SimpleGraph.FriedgutKalaiKindlerAvgIndepConjectureFor`,
   `SimpleGraph.FriedgutKalaiKindlerAvgIndepConjecture`)**: canonical `Prop` definitions, universe
   polymorphic `Fintype` characterization, and conditional gap corollary.

## Main declarations

* `SimpleGraph.avgInducedIndepNum`, `SimpleGraph.avgInducedIndepRatio`,
  `SimpleGraph.avgInducedIndepRatio_mul_card`, `SimpleGraph.avgInducedIndepNum_eq_of_iso`,
  `SimpleGraph.avgInducedIndepRatio_eq_of_iso`.
* `SimpleGraph.avgInducedIndepNum_le_indepNum`, `SimpleGraph.avgInducedIndepRatio_le`,
  `SimpleGraph.avgInducedIndepNum_le_card_div_two`, `SimpleGraph.avgInducedIndepRatio_le_half`,
  `SimpleGraph.avgInducedIndepNum_bot`, `SimpleGraph.avgInducedIndepRatio_bot`.
* `SimpleGraph.avgInducedIndepNum_disjointUnion`,
  `SimpleGraph.avgInducedIndepRatio_disjointUnion_const`.
* `SimpleGraph.FriedgutKalaiKindlerAvgIndepConjectureFor`,
  `SimpleGraph.friedgutKalaiKindlerAvgIndepConjectureFor_iff_forall_fintype`,
  `SimpleGraph.FriedgutKalaiKindlerAvgIndepConjecture`,
  `SimpleGraph.FriedgutKalaiKindlerAvgIndepConjecture.avgInducedIndepRatio_lt`.

## References

* Noga Alon, *Hitting all maximum independent sets*, arXiv:2103.05998 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Expected Random Induced Independence and Elementary Bounds -/

section AvgInducedIndep

/-- Average independence number of `G.induce W` over uniform random subsets `W ⊆ V`. -/
noncomputable def avgInducedIndepNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ W : Finset V, ((G.induce (W : Set V)).indepNum : ℝ)) / (2 : ℝ) ^ Fintype.card V

theorem avgInducedIndepNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.avgInducedIndepNum =
      (∑ W : Finset V, ((G.induce (W : Set V)).indepNum : ℝ)) / (2 : ℝ) ^ Fintype.card V := by rfl

/-- Normalized average random induced independence ratio `α'(G) = G.avgInducedIndepNum / |V|`. -/
noncomputable def avgInducedIndepRatio {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  G.avgInducedIndepNum / (Fintype.card V : ℝ)

theorem avgInducedIndepRatio_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.avgInducedIndepRatio = G.avgInducedIndepNum / (Fintype.card V : ℝ) := by rfl

/-- On a nonempty finite vertex type, `G.avgInducedIndepRatio * |V| = G.avgInducedIndepNum`. -/
theorem avgInducedIndepRatio_mul_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.avgInducedIndepRatio * (Fintype.card V : ℝ) = G.avgInducedIndepNum := by
  rw [avgInducedIndepRatio_def]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma indepNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum :=
  indepNum_mono_embedding (Embedding.induce S)

private lemma indepNum_induce_finset_le_card {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    (G.induce (W : Set V)).indepNum ≤ W.card := by
  classical
  obtain ⟨I, hI⟩ := (G.induce (W : Set V)).exists_isNIndepSet_indepNum
  exact hI.card_eq ▸ I.card_le_univ.trans_eq (by simp)

private lemma sum_card_finset_eq (V : Type*) [Fintype V] :
    (∑ W : Finset V, (W.card : ℝ)) = (Fintype.card V : ℝ) * (2 : ℝ) ^ Fintype.card V / 2 := by
  classical
  let complEquiv : Finset V ≃ Finset V :=
    ⟨fun W ↦ Finset.univ \ W, fun W ↦ Finset.univ \ W, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have h1 : (∑ W : Finset V, (W.card : ℝ)) = ∑ W : Finset V, ((Finset.univ \ W).card : ℝ) :=
    (Fintype.sum_equiv complEquiv _ _ fun _ ↦ rfl).symm
  have h2 : (∑ W : Finset V, (W.card : ℝ)) + ∑ W : Finset V, ((Finset.univ \ W).card : ℝ) =
      (Fintype.card V : ℝ) * (2 : ℝ) ^ Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    have hpair (W : Finset V) : (W.card : ℝ) + ((Finset.univ \ W).card : ℝ) = Fintype.card V := by
      exact_mod_cast (add_comm W.card _).trans
        (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W))
    simp [hpair, mul_comm]
  linarith

/-- Graph isomorphisms preserve `avgInducedIndepNum`. -/
theorem avgInducedIndepNum_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.avgInducedIndepNum = G'.avgInducedIndepNum := by
  let Φ : Finset V ≃ Finset W :=
    { toFun := fun S ↦ S.map e.toEquiv.toEmbedding
      invFun := fun T ↦ T.map e.toEquiv.symm.toEmbedding
      left_inv := fun S ↦ by
        ext v; simp only [Finset.mem_map_equiv]; exact Iff.of_eq (congrArg (· ∈ S) (e.left_inv v))
      right_inv := fun T ↦ by ext w; simp }
  have hterm (S : Finset V) :
      (G.induce (S : Set V)).indepNum = (G'.induce (Φ S : Set W)).indepNum :=
    indepNum_eq_of_iso <| e.induce
      ⟨fun _ hv ↦ Finset.mem_map_of_mem _ hv, e.injective.injOn, fun _ hw ↦
        let ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw; ⟨v, hv, hvw⟩⟩
  rw [avgInducedIndepNum_def, avgInducedIndepNum_def, Fintype.card_congr e.toEquiv]
  congr 1; exact Fintype.sum_equiv Φ _ _ fun S ↦ by exact_mod_cast hterm S

/-- Graph isomorphisms preserve `avgInducedIndepRatio`. -/
theorem avgInducedIndepRatio_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.avgInducedIndepRatio = G'.avgInducedIndepRatio := by
  rw [avgInducedIndepRatio_def, avgInducedIndepRatio_def, avgInducedIndepNum_eq_of_iso e,
    Fintype.card_congr e.toEquiv]

/-- `G.avgInducedIndepNum` is nonnegative. -/
theorem avgInducedIndepNum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.avgInducedIndepNum := by rw [avgInducedIndepNum_def]; positivity

/-- `G.avgInducedIndepNum` never exceeds `G.indepNum`. -/
theorem avgInducedIndepNum_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.avgInducedIndepNum ≤ G.indepNum := by
  rw [avgInducedIndepNum_def, div_le_iff₀ (by positivity)]
  calc (∑ W : Finset V, ((G.induce (W : Set V)).indepNum : ℝ))
      ≤ ∑ _W : Finset V, (G.indepNum : ℝ) :=
        Finset.sum_le_sum fun W _ ↦ Nat.cast_le.mpr (indepNum_induce_le G W)
    _ = (G.indepNum : ℝ) * (2 : ℝ) ^ Fintype.card V := by simp [mul_comm]

/-- `G.avgInducedIndepRatio` is nonnegative. -/
theorem avgInducedIndepRatio_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.avgInducedIndepRatio := by
  rw [avgInducedIndepRatio_def]
  exact div_nonneg G.avgInducedIndepNum_nonneg (Nat.cast_nonneg _)

/-- `G.avgInducedIndepRatio` never exceeds `G.indepNum / Fintype.card V`. -/
theorem avgInducedIndepRatio_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.avgInducedIndepRatio ≤ (G.indepNum : ℝ) / (Fintype.card V : ℝ) := by
  rw [avgInducedIndepRatio_def]
  exact div_le_div_of_nonneg_right G.avgInducedIndepNum_le_indepNum (Nat.cast_nonneg _)

/-- For every finite simple graph `G`, `G.avgInducedIndepNum ≤ Fintype.card V / 2`. -/
theorem avgInducedIndepNum_le_card_div_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.avgInducedIndepNum ≤ (Fintype.card V : ℝ) / 2 := by
  rw [avgInducedIndepNum_def, div_le_iff₀ (by positivity)]
  calc (∑ W : Finset V, ((G.induce (W : Set V)).indepNum : ℝ))
      ≤ ∑ W : Finset V, (W.card : ℝ) :=
        Finset.sum_le_sum fun W _ ↦ Nat.cast_le.mpr (indepNum_induce_finset_le_card G W)
    _ = (Fintype.card V : ℝ) / 2 * (2 : ℝ) ^ Fintype.card V := by rw [sum_card_finset_eq]; ring

/-- For every finite simple graph `G`, `G.avgInducedIndepRatio ≤ 1 / 2`. -/
theorem avgInducedIndepRatio_le_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.avgInducedIndepRatio ≤ 1 / 2 := by
  by_cases hV : Fintype.card V = 0
  · rw [avgInducedIndepRatio_def, hV]; norm_num
  · rw [avgInducedIndepRatio_def, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV))]
    linarith [G.avgInducedIndepNum_le_card_div_two]

/-- The edgeless graph on `V` has `avgInducedIndepNum ⊥ = Fintype.card V / 2`. -/
theorem avgInducedIndepNum_bot (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).avgInducedIndepNum = (Fintype.card V : ℝ) / 2 := by
  classical
  rw [avgInducedIndepNum_def]
  have hterm (W : Finset V) : ((⊥ : SimpleGraph V).induce (W : Set V)).indepNum = W.card := by
    rw [show (⊥ : SimpleGraph V).induce (W : Set V) = ⊥ by ext x y; simp,
      indepNum_bot, Nat.card_eq_fintype_card]; simp
  simp_rw [hterm, sum_card_finset_eq]
  have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  rw [div_right_comm, mul_div_cancel_right₀ _ hpow]

/-- On a nonempty finite vertex type, the edgeless graph attains `avgInducedIndepRatio ⊥ = 1 / 2`.
-/
theorem avgInducedIndepRatio_bot (V : Type*) [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).avgInducedIndepRatio = 1 / 2 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgInducedIndepRatio_def, avgInducedIndepNum_bot, div_right_comm, div_self hne]

/-- **Linearity of `avgInducedIndepNum` over finite indexed disjoint unions**: the average random
induced independence number of `SimpleGraph.disjointUnion G` equals `∑ i, (G i).avgInducedIndepNum`.
-/
theorem avgInducedIndepNum_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (disjointUnion G).avgInducedIndepNum = ∑ i : ι, (G i).avgInducedIndepNum := by
  classical
  let Ψ : (∀ i : ι, Finset (W i)) ≃ Finset (Σ i, W i) :=
    ⟨fun F ↦ Finset.univ.sigma F, fun S i ↦ S.preimage (Sigma.mk i) sigma_mk_injective.injOn,
      fun F ↦ by ext i u; simp, fun S ↦ by ext ⟨i, u⟩; simp⟩
  have hiso (F : ∀ i : ι, Finset (W i)) :
      ((disjointUnion G).induce (Ψ F : Set (Σ i, W i))).indepNum =
        ∑ i : ι, ((G i).induce (F i : Set (W i))).indepNum := by
    let e : (disjointUnion G).induce (Ψ F : Set (Σ i, W i)) ≃g
        disjointUnion (fun i ↦ (G i).induce (F i : Set (W i))) :=
      { toFun := fun x ↦ ⟨x.val.1, ⟨x.val.2, (Finset.mem_sigma.mp x.property).2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.val⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ y.1, y.2.property⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨⟨i, u⟩, _⟩; rcases b with ⟨⟨j, v⟩, _⟩
          simp only [Equiv.coe_fn_mk, disjointUnion_adj, comap_adj, Function.Embedding.coe_subtype]
          exact exists_congr fun h ↦ by subst h; rfl }
    rw [indepNum_eq_of_iso e, indepNum_disjointUnion]
  have hsum :
      (∑ S : Finset (Σ i, W i),
          (((disjointUnion G).induce (S : Set (Σ i, W i))).indepNum : ℝ)) =
        ∑ i : ι, ∑ F : (∀ j : ι, Finset (W j)),
          (((G i).induce (F i : Set (W i))).indepNum : ℝ) := by
    rw [← Fintype.sum_equiv Ψ _ _ fun _ ↦ rfl]
    simp_rw [fun F ↦ (by exact_mod_cast hiso F :
      (((disjointUnion G).induce (Ψ F : Set (Σ i, W i))).indepNum : ℝ) =
        ∑ i : ι, (((G i).induce (F i : Set (W i))).indepNum : ℝ))]
    exact Finset.sum_comm
  rw [avgInducedIndepNum_def, hsum, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let Rest := ∀ j : {j : ι // j ≠ i}, Finset (W j)
  let splitEquiv := Equiv.piSplitAt i (fun j ↦ Finset (W j))
  have hsplit_sum :
      (∑ F : (∀ j : ι, Finset (W j)), (((G i).induce (F i : Set (W i))).indepNum : ℝ)) =
        (Fintype.card Rest : ℝ) *
          ∑ A : Finset (W i), (((G i).induce (A : Set (W i))).indepNum : ℝ) := by
    trans (∑ p : Finset (W i) × Rest, (((G i).induce (p.1 : Set (W i))).indepNum : ℝ))
    · exact Fintype.sum_equiv splitEquiv _ _ fun _ ↦ rfl
    · rw [Fintype.sum_prod_type]; simp [Finset.sum_const, ← Finset.sum_mul, mul_comm]
  have hsplit_card :
      (2 : ℝ) ^ Fintype.card (Σ j, W j) =
        (Fintype.card Rest : ℝ) * (2 : ℝ) ^ Fintype.card (W i) := by
    exact_mod_cast calc
      2 ^ Fintype.card (Σ j, W j) = Fintype.card (Finset (Σ j, W j)) := Fintype.card_finset.symm
      _ = Fintype.card (∀ j : ι, Finset (W j)) := Fintype.card_congr Ψ.symm
      _ = Fintype.card (Finset (W i) × Rest) := Fintype.card_congr splitEquiv
      _ = Fintype.card Rest * 2 ^ Fintype.card (W i) := by
        rw [Fintype.card_prod, Fintype.card_finset, mul_comm]
  have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 :=
    have : Nonempty Rest := ⟨fun _ ↦ ∅⟩; Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsplit_sum, hsplit_card, mul_div_mul_left _ _ hRest_ne, avgInducedIndepNum_def]

/-- **Disjoint-copy invariance of `avgInducedIndepRatio`**: for `1 ≤ M`, the disjoint union of `M`
copies of `G` has the exact same average random induced independence ratio as `G`. -/
theorem avgInducedIndepRatio_disjointUnion_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    {M : ℕ} (hM : 1 ≤ M) :
    (disjointUnion (fun _ : Fin M ↦ G)).avgInducedIndepRatio = G.avgInducedIndepRatio := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgInducedIndepRatio_def, avgInducedIndepNum_disjointUnion, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, mul_div_mul_left _ _ hM_ne,
    avgInducedIndepRatio_def]

end AvgInducedIndep

/-! ### 2. The Friedgut–Kalai–Kindler Average Induced Independence Conjecture -/

section FKKAvgIndepConjecture

/-- The **Friedgut–Kalai–Kindler Average Induced Independence Conjecture** at density `α`
(E. Friedgut, G. Kalai, and G. Kindler, *Israel J. Math.* 252 (2022), 889–912): there exists
`ε > 0` such that every `n`-vertex graph (`1 ≤ n`) with `(G.indepNum : ℝ) = α * n` satisfies
`G.avgInducedIndepRatio ≤ α - ε`. -/
def FriedgutKalaiKindlerAvgIndepConjectureFor (α : ℝ) : Prop :=
  ∃ ε > 0, ∀ (n : ℕ), 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    (G.indepNum : ℝ) = α * (n : ℝ) → G.avgInducedIndepRatio ≤ α - ε

theorem friedgutKalaiKindlerAvgIndepConjectureFor_def (α : ℝ) :
    FriedgutKalaiKindlerAvgIndepConjectureFor α =
      ∃ ε > 0, ∀ (n : ℕ), 1 ≤ n → ∀ G : SimpleGraph (Fin n),
        (G.indepNum : ℝ) = α * (n : ℝ) → G.avgInducedIndepRatio ≤ α - ε := by rfl

@[simp, grind =] theorem friedgutKalaiKindlerAvgIndepConjectureFor_iff {α : ℝ} :
    FriedgutKalaiKindlerAvgIndepConjectureFor α ↔
      ∃ ε > 0, ∀ (n : ℕ), 1 ≤ n → ∀ G : SimpleGraph (Fin n),
        (G.indepNum : ℝ) = α * (n : ℝ) → G.avgInducedIndepRatio ≤ α - ε := by rfl

/-- Universe-polymorphic characterization of `FriedgutKalaiKindlerAvgIndepConjectureFor α` over
arbitrary nonempty finite vertex types `V : Type u`. -/
theorem friedgutKalaiKindlerAvgIndepConjectureFor_iff_forall_fintype.{u} {α : ℝ} :
    FriedgutKalaiKindlerAvgIndepConjectureFor α ↔
      ∃ ε > 0, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (G.indepNum : ℝ) = α * (Fintype.card V : ℝ) → G.avgInducedIndepRatio ≤ α - ε := by
  rw [friedgutKalaiKindlerAvgIndepConjectureFor_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · intro V _ _ G hG
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ : G ≃g G.map e.toEmbedding := Iso.map e G
    rw [avgInducedIndepRatio_eq_of_iso φ]
    exact h (Fintype.card V) Fintype.card_pos (G.map e.toEmbedding)
      (by rw [← indepNum_eq_of_iso φ, hG])
  · intro n hn G hG
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ : G ≃g G.map e.toEmbedding := Iso.map e G
    have : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0, hn⟩⟩⟩
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hind : (G.map e.toEmbedding).indepNum = G.indepNum := (indepNum_eq_of_iso φ).symm
    rw [avgInducedIndepRatio_eq_of_iso φ]
    exact h (ULift.{u} (Fin n)) (G.map e.toEmbedding) (by rw [hind, hcard]; exact hG)

/-- The full **Friedgut–Kalai–Kindler Average Induced Independence Conjecture** across all
independence densities `α ∈ (0, 1 / 2)` (E. Friedgut, G. Kalai, and G. Kindler, *Israel J. Math.*
252 (2022), 889–912). -/
def FriedgutKalaiKindlerAvgIndepConjecture : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → FriedgutKalaiKindlerAvgIndepConjectureFor α

theorem friedgutKalaiKindlerAvgIndepConjecture_def :
    FriedgutKalaiKindlerAvgIndepConjecture =
      ∀ α : ℝ, 0 < α → α < 1 / 2 → FriedgutKalaiKindlerAvgIndepConjectureFor α := by rfl

@[simp, grind =] theorem friedgutKalaiKindlerAvgIndepConjecture_iff :
    FriedgutKalaiKindlerAvgIndepConjecture ↔
      ∀ α : ℝ, 0 < α → α < 1 / 2 → FriedgutKalaiKindlerAvgIndepConjectureFor α := by rfl

/-- Conditional corollary of `FriedgutKalaiKindlerAvgIndepConjecture`: every nonempty finite graph
with independence number `α * |V|` for `0 < α < 1 / 2` satisfies `G.avgInducedIndepRatio < α`. -/
theorem FriedgutKalaiKindlerAvgIndepConjecture.avgInducedIndepRatio_lt.{u}
    (hconj : FriedgutKalaiKindlerAvgIndepConjecture) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : (G.indepNum : ℝ) = α * (Fintype.card V : ℝ)) :
    G.avgInducedIndepRatio < α := by
  have hfor := friedgutKalaiKindlerAvgIndepConjecture_iff.mp hconj α hα0 hα2
  obtain ⟨ε, hε, hbound⟩ :=
    friedgutKalaiKindlerAvgIndepConjectureFor_iff_forall_fintype.{u}.mp hfor
  linarith [hbound V G hG]

end FKKAvgIndepConjecture

end SimpleGraph
