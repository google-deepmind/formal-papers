/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import PaperLib.Combinatorics.SpectralGraph.GabberGalil
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander-Walk Hitting Sets for Combinatorial Rectangles

This module develops deterministic polynomial-size hitting sets for combinatorial rectangles in
product spaces `Fin d → V` via lazy walks and order-preserving walk subsequences on bounded-degree
vertex expanders, following Linial, Luby, Saks, and Zuckerman (*Combinatorica* 17 (1997),
215–234), Margulis (*Problemy Peredachi Informatsii* 9 (1973), 71–80), Gabber and Galil (*J.
Comput. System Sci.* 22 (1981), 407–420), and Tanner (*SIAM J. Algebraic Discrete Methods* 5
(1984), 287–293).

1. **Combinatorial rectangles and normalized volume**: `Set.IsCombinatorialRectangle R` asserts
   `R = Set.univ.pi S` for coordinate subsets `S : Fin d → Set V`, and `Set.rectVolume R` is the
   normalized density `|R| / |V| ^ d ∈ [0, 1]`, factoring as `∏ i, |S i| / |V|`.
2. **Vertex expanders, lazy walks, and walk subsequences**: `SimpleGraph.IsVertexExpander G Δ α`
   encodes maximum degree `≤ Δ` and two-sided exterior vertex expansion
   `α * |A| * |Aᶜ| ≤ |∂G(A)| * |V|`. We bound `SimpleGraph.lazyWalkSet G r` and
   `SimpleGraph.walkSubseqSet G r d` by `|V| * (2 * (Δ + 1)) ^ r`.
3. **Linial–Luby–Saks–Zuckerman hitting theorem**: on any `(Δ, α)`-vertex expander with
   `0 < α < 1 / 2`, walk subsequences of length `r ≥ ⌊1 + (4 / α) * (d + log₂(1 / vol(R)))⌋₊`
   intersect every combinatorial rectangle `R` of positive volume.
4. **Gabber–Galil vertex expanders and explicit hitting sets**: Cauchy–Schwarz on the 1-step lazy
   operator combined with `SimpleGraph.ggOp_norm_sq_le` shows `SimpleGraph.gabberGalilGraph k` is
   an `(8, 799 / 160000)`-vertex expander on `ZMod k × ZMod k` for all `k ≥ 1`. Square-padding `V`
   into `ZMod k × ZMod k` yields `SimpleGraph.rectangleHittingFinset V d ν` of cardinality at most
   `|V| * 2 ^ (C * (d + log₂(1 / ν)))` under standard Lean axioms.

## Main declarations

* `Set.IsCombinatorialRectangle`, `Set.rectVolume`, `Set.rectVolume_univ_pi`: combinatorial
  rectangles in `Fin d → V` and their normalized volume.
* `SimpleGraph.IsVertexExpander`, `SimpleGraph.lazyWalkSet`, `SimpleGraph.walkSubseqSet`:
  two-sided vertex expansion, lazy walks, and order-preserving walk subsequences.
* `SimpleGraph.ncard_lazyWalkSet_le`, `SimpleGraph.ncard_walkSubseqSet_lt`,
  `SimpleGraph.ncard_walkSubseqSet_le`: cardinality bounds on lazy walks and walk subsequences.
* `SimpleGraph.IsVertexExpander.walkSubseqSet_inter_nonempty`,
  `SimpleGraph.IsVertexExpander.isHittingSet_walkSubseqSet`: the Linial–Luby–Saks–Zuckerman
  expander-walk rectangle hitting theorem.
* `SimpleGraph.gabberGalilGraph`, `SimpleGraph.gabberGalilAlpha`,
  `SimpleGraph.isVertexExpander_gabberGalilGraph`: explicit vertex expansion of the Gabber–Galil
  graph on `ZMod k × ZMod k`.
* `SimpleGraph.rectangleHittingConst`, `SimpleGraph.rectangleHittingFinset`,
  `SimpleGraph.isHittingSet_rectangleHittingFinset`, `SimpleGraph.card_rectangleHittingFinset_le`,
  `SimpleGraph.exists_rectangle_hittingSet`: unconditional explicit hitting sets for all
  combinatorial rectangles of volume at least `ν`.
* `SimpleGraph.isVertexExpander_gabberGalilGraph_five`,
  `SimpleGraph.not_isVertexExpander_bot_fin_two`: concrete positive and negative witnesses.

## References

* Jakub Kozik, *Improving Gebauer's construction of 3-chromatic hypergraphs with few edges*,
  arXiv:2102.11674 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### 1. Combinatorial Rectangles and Normalized Volume -/

namespace Set

section CombinatorialRectangles

variable {V : Type*} {d : ℕ}

/-- A subset `R` of `Fin d → V` is a *combinatorial rectangle* if `R = Set.univ.pi S` for some
coordinate subsets `S : Fin d → Set V`. -/
def IsCombinatorialRectangle (R : Set (Fin d → V)) : Prop :=
  ∃ S : Fin d → Set V, R = Set.univ.pi S

/-- Definitional unfolding of `Set.IsCombinatorialRectangle`. -/
theorem isCombinatorialRectangle_def (R : Set (Fin d → V)) :
    IsCombinatorialRectangle R = (∃ S : Fin d → Set V, R = Set.univ.pi S) := by
  rfl

@[simp, grind =]
theorem isCombinatorialRectangle_iff {R : Set (Fin d → V)} :
    IsCombinatorialRectangle R ↔ ∃ S : Fin d → Set V, R = Set.univ.pi S := by
  rfl

/-- Every coordinate product `Set.univ.pi S` is a combinatorial rectangle. -/
theorem isCombinatorialRectangle_univ_pi (S : Fin d → Set V) :
    IsCombinatorialRectangle (Set.univ.pi S) :=
  ⟨S, rfl⟩

private lemma ncard_univ_pi [Finite V] (S : Fin d → Set V) :
    (Set.univ.pi S).ncard = ∏ i : Fin d, (S i).ncard := by
  classical
  cases nonempty_fintype V
  have hfin : (Set.univ.pi S).toFinset = Fintype.piFinset (fun i ↦ (S i).toFinset) := by
    ext x; simp [Fintype.mem_piFinset]
  rw [Set.ncard_eq_toFinset_card', hfin, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card' (S i)).symm

end CombinatorialRectangles

section RectVolume

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Normalized volume `|R| / |V| ^ d` of a subset `R : Set (Fin d → V)` over a finite alphabet. -/
noncomputable def rectVolume (R : Set (Fin d → V)) : ℝ :=
  (R.ncard : ℝ) / ((Fintype.card V : ℝ) ^ d)

/-- Definitional unfolding of `Set.rectVolume`. -/
theorem rectVolume_def (R : Set (Fin d → V)) :
    rectVolume R = (R.ncard : ℝ) / ((Fintype.card V : ℝ) ^ d) := by
  rfl

/-- Normalized volume of `Set.univ.pi S` factors into the product of coordinate densities. -/
theorem rectVolume_univ_pi (S : Fin d → Set V) :
    rectVolume (Set.univ.pi S) =
      ∏ i : Fin d, ((S i).ncard : ℝ) / (Fintype.card V : ℝ) := by
  rw [rectVolume_def, ncard_univ_pi, Nat.cast_prod, Finset.prod_div_distrib]
  simp [Finset.prod_const, Finset.card_univ]

/-- Normalized rectangle volume is always nonnegative. -/
theorem rectVolume_nonneg (R : Set (Fin d → V)) : 0 ≤ rectVolume R := by
  rw [rectVolume_def]; positivity

/-- Normalized rectangle volume never exceeds `1`. -/
theorem rectVolume_le_one (R : Set (Fin d → V)) : rectVolume R ≤ 1 := by
  rw [rectVolume_def]
  rcases eq_or_ne ((Fintype.card V : ℝ) ^ d) 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hpos))]
    have hcard : R.ncard ≤ (Fintype.card V) ^ d := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ R)
    simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcard

/-- On a nonempty finite alphabet `V`, `0 < rectVolume R` holds iff `R` is nonempty. -/
theorem rectVolume_pos_iff [Nonempty V] {R : Set (Fin d → V)} :
    0 < rectVolume R ↔ R.Nonempty := by
  rw [rectVolume_def]
  have hpos : 0 < (Fintype.card V : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) d
  rw [div_pos_iff_of_pos_right hpos, Nat.cast_pos, Set.ncard_pos]

end RectVolume

end Set

/-! ### 2. Vertex Expanders, Lazy Walks, and Walk Subsequences -/

namespace SimpleGraph

section VertexExpandersAndWalks

private lemma ncard_compl_eq {V : Type*} [Fintype V] (A : Set V) :
    A.ncard + (Aᶜ : Set V).ncard = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl A

/-- A finite simple graph `G` on `V` is a `(Δ, α)`-*vertex expander* if every vertex has at most
`Δ` neighbors and every subset `A ⊆ V` has exterior vertex boundary `(⋃ u ∈ A, N(u)) \ A` of
size at least `α * |A| * |Aᶜ| / |V|`, written in division-free form. -/
def IsVertexExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) (α : ℝ) : Prop :=
  (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧
    ∀ A : Set V,
      α * (A.ncard : ℝ) * ((Aᶜ : Set V).ncard : ℝ) ≤
        (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsVertexExpander`. -/
theorem isVertexExpander_def {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) (α : ℝ) :
    G.IsVertexExpander Δ α =
      ((∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧
        ∀ A : Set V,
          α * (A.ncard : ℝ) * ((Aᶜ : Set V).ncard : ℝ) ≤
            (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ)) := by
  rfl

@[simp, grind =]
theorem isVertexExpander_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {α : ℝ} :
    G.IsVertexExpander Δ α ↔
      (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ∧
        ∀ A : Set V,
          α * (A.ncard : ℝ) * ((Aᶜ : Set V).ncard : ℝ) ≤
            (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ) := by
  rfl

/-- Every vertex in a `(Δ, α)`-vertex expander has neighborhood cardinality at most `Δ`. -/
theorem IsVertexExpander.degree_le {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {α : ℝ}
    (hG : G.IsVertexExpander Δ α) (v : V) : (G.neighborSet v).ncard ≤ Δ :=
  hG.1 v

/-- Fractional form of two-sided vertex expansion for proper subsets `A ≠ Set.univ`. -/
theorem IsVertexExpander.boundary_fraction_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Δ : ℕ} {α : ℝ} (hG : G.IsVertexExpander Δ α) {A : Set V} (hA : A ≠ Set.univ) :
    α * (A.ncard : ℝ) / (Fintype.card V : ℝ) ≤
      (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) / ((Aᶜ : Set V).ncard : ℝ) := by
  have hne : (Aᶜ : Set V).Nonempty := Set.ne_empty_iff_nonempty.mp (by simpa using hA)
  have hcompl_pos : 0 < ((Aᶜ : Set V).ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos).mpr hne)
  have hV_pos : 0 < (Fintype.card V : ℝ) := by
    have : Nonempty V := ⟨hne.some⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hV_pos hcompl_pos]
  exact hG.2 A

/-- The set of `r`-vertex *lazy walks* in `G`: sequences `w : Fin r → V` in which each step
either repeats the current vertex or traverses an edge of `G`. -/
def lazyWalkSet {V : Type*} (G : SimpleGraph V) (r : ℕ) : Set (Fin r → V) :=
  {w : Fin r → V |
    ∀ (i : Fin r) (h : i.val + 1 < r), w ⟨i.val + 1, h⟩ = w i ∨ G.Adj (w i) (w ⟨i.val + 1, h⟩)}

/-- Definitional unfolding of `SimpleGraph.lazyWalkSet`. -/
theorem lazyWalkSet_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    G.lazyWalkSet r =
      {w : Fin r → V |
        ∀ (i : Fin r) (h : i.val + 1 < r), w ⟨i.val + 1, h⟩ = w i ∨
            G.Adj (w i) (w ⟨i.val + 1, h⟩)} := by
  rfl

@[simp, grind =]
theorem mem_lazyWalkSet_iff {V : Type*} {G : SimpleGraph V} {r : ℕ} {w : Fin r → V} :
    w ∈ G.lazyWalkSet r ↔
      ∀ (i : Fin r) (h : i.val + 1 < r), w ⟨i.val + 1, h⟩ = w i ∨
          G.Adj (w i) (w ⟨i.val + 1, h⟩) := by
  rfl

/-- Length-`d` order-preserving *walk subsequences* extracted from `r`-vertex lazy walks in `G`. -/
def walkSubseqSet {V : Type*} (G : SimpleGraph V) (r d : ℕ) : Set (Fin d → V) :=
  {u : Fin d → V | ∃ w ∈ G.lazyWalkSet r, ∃ φ : Fin d ↪o Fin r, u = w ∘ φ}

/-- Definitional unfolding of `SimpleGraph.walkSubseqSet`. -/
theorem walkSubseqSet_def {V : Type*} (G : SimpleGraph V) (r d : ℕ) :
    G.walkSubseqSet r d =
      {u : Fin d → V | ∃ w ∈ G.lazyWalkSet r, ∃ φ : Fin d ↪o Fin r, u = w ∘ φ} := by
  rfl

@[simp, grind =]
theorem mem_walkSubseqSet_iff {V : Type*} {G : SimpleGraph V} {r d : ℕ} {u : Fin d → V} :
    u ∈ G.walkSubseqSet r d ↔ ∃ w ∈ G.lazyWalkSet r, ∃ φ : Fin d ↪o Fin r, u = w ∘ φ := by
  rfl

private lemma ncard_lazyWalkSet_le_pred {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) :
    ∀ {r : ℕ}, 1 ≤ r → (G.lazyWalkSet r).ncard ≤ Fintype.card V * (Δ + 1) ^ (r - 1)
  | 0, hr => by omega
  | 1, _ => by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (G.lazyWalkSet 1))
  | r + 2, _ => by
      classical
      have ih := ncard_lazyWalkSet_le_pred G hΔ (r := r + 1) (by omega)
      let S : Finset (Fin (r + 1) → V) := (G.lazyWalkSet (r + 1)).toFinset
      let stepF : (Fin (r + 1) → V) → Finset (Fin (r + 2) → V) := fun w' ↦
        (insert (w' (Fin.last r)) (G.neighborSet (w' (Fin.last r)))).toFinset.image
          (fun x ↦ Fin.snoc w' x)
      have hsub : (G.lazyWalkSet (r + 2)).toFinset ⊆ S.biUnion stepF := by
        intro w hw
        rw [Set.mem_toFinset, mem_lazyWalkSet_iff] at hw
        refine Finset.mem_biUnion.mpr ⟨Fin.init w, ?_, ?_⟩
        · simp only [S, Set.mem_toFinset, mem_lazyWalkSet_iff]
          intro i hi
          exact hw i.castSucc (by simp [Fin.val_castSucc]; omega)
        · simp only [stepF, Finset.mem_image, Set.mem_toFinset, Set.mem_insert_iff,
            mem_neighborSet]
          refine ⟨w (Fin.last (r + 1)), ?_, Fin.snoc_init_self w⟩
          exact hw ⟨r, by omega⟩ (by simp)
      have hstep_le : ∀ w' ∈ S, #(stepF w') ≤ Δ + 1 := fun w' _ ↦
        Finset.card_image_le.trans <| by
          rw [← Set.ncard_eq_toFinset_card']
          exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (hΔ _) 1)
      rw [Set.ncard_eq_toFinset_card']
      calc
        #((G.lazyWalkSet (r + 2)).toFinset)
            ≤ ∑ w' ∈ S, #(stepF w') := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _w' ∈ S, (Δ + 1) := Finset.sum_le_sum hstep_le
        _ = (G.lazyWalkSet (r + 1)).ncard * (Δ + 1) := by
          simp [S, Set.ncard_eq_toFinset_card']
        _ ≤ (Fintype.card V * (Δ + 1) ^ r) * (Δ + 1) :=
          Nat.mul_le_mul_right _ (by simpa using ih)
        _ = Fintype.card V * (Δ + 1) ^ (r + 1) := by ring

/-- If every vertex in `G` has at most `Δ` neighbors and `1 ≤ r`, there are at most
`|V| * (Δ + 1) ^ r` lazy walks of length `r` in `G`. -/
theorem ncard_lazyWalkSet_le {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ r : ℕ}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) (hr : 1 ≤ r) :
    (G.lazyWalkSet r).ncard ≤ Fintype.card V * (Δ + 1) ^ r :=
  (ncard_lazyWalkSet_le_pred G hΔ hr).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1)))

private lemma card_orderEmbedding_fin_lt_two_pow {r d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Fin d ↪o Fin r) < 2 ^ r := by
  classical
  let Φ : (Fin d ↪o Fin r) → Finset (Fin r) := fun φ ↦ Finset.univ.image φ
  have hΦ_inj : Function.Injective Φ := by
    intro φ₁ φ₂ hEq
    by_contra hne
    have hex : ∃ i : Fin d, φ₁ i ≠ φ₂ i := by
      by_contra hall; push Not at hall; exact hne (DFunLike.ext _ _ hall)
    let bad : Finset (Fin d) := Finset.univ.filter (fun i ↦ φ₁ i ≠ φ₂ i)
    have hbad : bad.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    let i₀ := bad.min' hbad
    have hi₀_ne : φ₁ i₀ ≠ φ₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem bad hbad)).2
    have hlt_eq : ∀ j < i₀, φ₁ j = φ₂ j := fun j hj ↦ by
      by_contra hj_ne
      exact not_le_of_gt hj (Finset.min'_le bad j (Finset.mem_filter.mpr ⟨mem_univ j, hj_ne⟩))
    rcases lt_or_gt_of_ne hi₀_ne with h12 | h21
    · have hmem : φ₁ i₀ ∈ Φ φ₂ := hEq ▸ Finset.mem_image_of_mem φ₁ (mem_univ i₀)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
      rcases lt_or_ge j i₀ with hj_lt | hj_ge
      · have := hlt_eq j hj_lt; have := φ₁.strictMono hj_lt; omega
      · have := φ₂.monotone hj_ge; omega
    · have hmem : φ₂ i₀ ∈ Φ φ₁ := hEq.symm ▸ Finset.mem_image_of_mem φ₂ (mem_univ i₀)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
      rcases lt_or_ge j i₀ with hj_lt | hj_ge
      · have := hlt_eq j hj_lt; have := φ₂.strictMono hj_lt; omega
      · have := φ₁.monotone hj_ge; omega
  have hsub : (Finset.univ : Finset (Fin d ↪o Fin r)).image Φ ⊆
      (Finset.univ : Finset (Finset (Fin r))).erase ∅ := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨φ, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun hemp ↦ ?_, mem_univ _⟩
    exact Finset.notMem_empty (φ ⟨0, hd⟩) (hemp ▸ Finset.mem_image_of_mem φ (mem_univ _))
  have h1 : Fintype.card (Fin d ↪o Fin r) = #((Finset.univ : Finset (Fin d ↪o Fin r)).image Φ) :=
    by rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ]
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at h2
  have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  omega

/-- On a nonempty finite vertex set `V` with `1 ≤ r` and `1 ≤ d`, the number of length-`d` walk
subsequences is strictly less than `2 ^ r * (G.lazyWalkSet r).ncard`. -/
theorem ncard_walkSubseqSet_lt {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {r d : ℕ} (_hr : 1 ≤ r) (hd : 1 ≤ d) :
    (G.walkSubseqSet r d).ncard < 2 ^ r * (G.lazyWalkSet r).ncard := by
  classical
  cases nonempty_fintype V
  have hwalk_pos : 0 < (G.lazyWalkSet r).ncard :=
    (Set.ncard_pos).mpr ⟨fun _ ↦ Classical.arbitrary V, fun _ _ ↦ Or.inl rfl⟩
  let P := (G.lazyWalkSet r).toFinset ×ˢ (Finset.univ : Finset (Fin d ↪o Fin r))
  have hsub : (G.walkSubseqSet r d).toFinset ⊆ P.image (fun p ↦ p.1 ∘ p.2) := by
    intro u hu
    rcases (mem_walkSubseqSet_iff.mp (Set.mem_toFinset.mp hu)) with ⟨w, hw, φ, rfl⟩
    exact Finset.mem_image.mpr ⟨(w, φ),
      Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hw, mem_univ φ⟩, rfl⟩
  have hle : (G.walkSubseqSet r d).ncard ≤
      Fintype.card (Fin d ↪o Fin r) * (G.lazyWalkSet r).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    calc
      #((G.walkSubseqSet r d).toFinset) ≤ #P :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = Fintype.card (Fin d ↪o Fin r) * (G.lazyWalkSet r).ncard := by
        simp [P, Set.ncard_eq_toFinset_card', mul_comm]
  exact lt_of_le_of_lt hle
    (Nat.mul_lt_mul_of_pos_right (card_orderEmbedding_fin_lt_two_pow hd) hwalk_pos)

/-- If every vertex in `G` has at most `Δ` neighbors, `1 ≤ r`, and `1 ≤ d`, then `G.walkSubseqSet`
has cardinality at most `|V| * (2 * (Δ + 1)) ^ r`. -/
theorem ncard_walkSubseqSet_le {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ r d : ℕ}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (G.walkSubseqSet r d).ncard ≤ Fintype.card V * (2 * (Δ + 1)) ^ r := by
  rcases isEmpty_or_nonempty V with hEmp | hNe
  · have : IsEmpty (Fin d → V) := ⟨fun f ↦ isEmptyElim (f ⟨0, hd⟩)⟩
    simp [Set.eq_empty_of_isEmpty (G.walkSubseqSet r d), Fintype.card_eq_zero]
  · calc
      (G.walkSubseqSet r d).ncard
          ≤ 2 ^ r * (G.lazyWalkSet r).ncard := (ncard_walkSubseqSet_lt G hr hd).le
      _ ≤ 2 ^ r * (Fintype.card V * (Δ + 1) ^ r) :=
        Nat.mul_le_mul_left _ (ncard_lazyWalkSet_le G hΔ hr)
      _ = Fintype.card V * (2 * (Δ + 1)) ^ r := by rw [Nat.mul_pow]; ring

end VertexExpandersAndWalks

/-! ### 3. Linial–Luby–Saks–Zuckerman Expander-Walk Hitting Theorem -/

section ExpanderWalkHitting

private def lazyStep {V : Type*} (G : SimpleGraph V) (A : Set V) : Set V :=
  A ∪ ⋃ u ∈ A, G.neighborSet u

private lemma iterate_lazyStep_mono_steps {V : Type*} (G : SimpleGraph V) (A : Set V) :
    ∀ {s t : ℕ}, s ≤ t → (lazyStep G)^[s] A ⊆ (lazyStep G)^[t] A := by
  intro s t hst
  induction hst with
  | refl => exact Set.Subset.rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans Set.subset_union_left

private lemma lazyStep_ncard_eq {V : Type*} [Finite V] (G : SimpleGraph V) (A : Set V) :
    (lazyStep G A).ncard = A.ncard + ((⋃ u ∈ A, G.neighborSet u) \ A).ncard := by
  have heq : lazyStep G A = A ∪ ((⋃ u ∈ A, G.neighborSet u) \ A) := by simp [lazyStep]
  rw [heq, Set.ncard_union_eq disjoint_sdiff_self_right]

private lemma ncard_lazyStep_ge_of_small {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Δ : ℕ} {α : ℝ} (hG : G.IsVertexExpander Δ α) (hα : 0 ≤ α) {A : Set V}
    (hA : 2 * (A.ncard : ℝ) ≤ (Fintype.card V : ℝ)) :
    (1 + α / 2) * (A.ncard : ℝ) ≤ ((lazyStep G A).ncard : ℝ) := by
  rcases isEmpty_or_nonempty V with hEmp | hNe
  · simp [Set.eq_empty_of_isEmpty A, lazyStep]
  · have hV_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (A.ncard : ℝ) + ((Aᶜ : Set V).ncard : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast ncard_compl_eq A
    have hstep : ((lazyStep G A).ncard : ℝ) =
        (A.ncard : ℝ) + (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) := by
      exact_mod_cast lazyStep_ncard_eq G A
    have hmul : (α / 2) * (A.ncard : ℝ) * (Fintype.card V : ℝ) ≤
        (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ) := by
      calc
        (α / 2) * (A.ncard : ℝ) * (Fintype.card V : ℝ)
            = α * (A.ncard : ℝ) * ((Fintype.card V : ℝ) / 2) := by ring
        _ ≤ α * (A.ncard : ℝ) * ((Aᶜ : Set V).ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ) := hG.2 A
    have := le_of_mul_le_mul_right hmul hV_pos
    linarith

private lemma ncard_compl_lazyStep_le_of_large {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Δ : ℕ} {α : ℝ} (hG : G.IsVertexExpander Δ α) (hα : 0 ≤ α) {A : Set V}
    (hA : (Fintype.card V : ℝ) ≤ 2 * (A.ncard : ℝ)) :
    (((lazyStep G A)ᶜ : Set V).ncard : ℝ) ≤ (1 - α / 2) * ((Aᶜ : Set V).ncard : ℝ) := by
  rcases isEmpty_or_nonempty V with hEmp | hNe
  · simp [Set.eq_empty_of_isEmpty ((lazyStep G A)ᶜ), Set.eq_empty_of_isEmpty (Aᶜ : Set V)]
  · have hV_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum1 : (A.ncard : ℝ) + ((Aᶜ : Set V).ncard : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast ncard_compl_eq A
    have hsum2 : ((lazyStep G A).ncard : ℝ) + (((lazyStep G A)ᶜ : Set V).ncard : ℝ) =
        (Fintype.card V : ℝ) := by
      exact_mod_cast ncard_compl_eq (lazyStep G A)
    have hstep : ((lazyStep G A).ncard : ℝ) =
        (A.ncard : ℝ) + (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) := by
      exact_mod_cast lazyStep_ncard_eq G A
    have hmul : (α / 2) * ((Aᶜ : Set V).ncard : ℝ) * (Fintype.card V : ℝ) ≤
        (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ) := by
      calc
        (α / 2) * ((Aᶜ : Set V).ncard : ℝ) * (Fintype.card V : ℝ)
            = α * ((Fintype.card V : ℝ) / 2) * ((Aᶜ : Set V).ncard : ℝ) := by ring
        _ ≤ α * (A.ncard : ℝ) * ((Aᶜ : Set V).ncard : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα)
            (Nat.cast_nonneg _)
        _ ≤ (((⋃ u ∈ A, G.neighborSet u) \ A).ncard : ℝ) * (Fintype.card V : ℝ) := hG.2 A
    have := le_of_mul_le_mul_right hmul hV_pos
    linarith

private lemma two_rpow_le_one_add {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 4) :
    (2 : ℝ) ^ u ≤ 1 + u := by
  have h1u_pos : 0 < 1 + u := by linarith
  have hexp_inv : (1 + u)⁻¹ ≤ Real.exp (-u / (1 + u)) := by
    have hEq : -u / (1 + u) + 1 = (1 + u)⁻¹ := by field_simp; ring
    simpa [hEq] using Real.add_one_le_exp (-u / (1 + u))
  have hexp_le : Real.exp (u / (1 + u)) ≤ 1 + u := by
    rw [show -u / (1 + u) = -(u / (1 + u)) by ring, Real.exp_neg] at hexp_inv
    exact (inv_le_inv₀ h1u_pos (Real.exp_pos _)).mp hexp_inv
  have hlog2 : Real.log 2 < 4 / 5 := by linarith [Real.log_two_lt_d9]
  have hlin : Real.log 2 * u < u / (1 + u) := by
    refine (mul_lt_mul_of_pos_right hlog2 hu0).trans ?_
    rw [lt_div_iff₀ h1u_pos]; nlinarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (Real.exp_le_exp.mpr hlin.le).trans hexp_le

private lemma one_sub_le_two_rpow_neg {u : ℝ} (hu0 : 0 < u) : 1 - u ≤ (2 : ℝ) ^ (-u) := by
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  calc
    1 - u = -u + 1 := by ring
    _ ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
    _ ≤ Real.exp (Real.log 2 * (-u)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2 : ℝ) ^ (-u) := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (-u)).symm

private lemma phase_one_half_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Δ : ℕ} {α : ℝ} (hG : G.IsVertexExpander Δ α) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {A : Set V} {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ (Fintype.card V : ℝ))
    (hA : s / 2 ≤ (A.ncard : ℝ)) :
    (Fintype.card V : ℝ) / 2 ≤
      (((lazyStep G)^[⌈(2 / α) * Real.logb 2 ((Fintype.card V : ℝ) / s)⌉₊] A).ncard : ℝ) := by
  set m : ℝ := (Fintype.card V : ℝ)
  set k₁ : ℕ := ⌈(2 / α) * Real.logb 2 (m / s)⌉₊
  have hu0 : 0 < α / 2 := by positivity
  have hu1 : α / 2 < 1 / 4 := by linarith
  by_contra hlt
  push Not at hlt
  have hpow_growth : ∀ t ≤ k₁,
      (1 + α / 2) ^ t * (A.ncard : ℝ) ≤ (((lazyStep G)^[t] A).ncard : ℝ) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have ht_le : t ≤ k₁ := Nat.le_of_succ_le ht
        have hsub := Set.ncard_le_ncard (iterate_lazyStep_mono_steps G A ht_le)
        have ht_small : 2 * (((lazyStep G)^[t] A).ncard : ℝ) ≤ m := by
          have : (((lazyStep G)^[t] A).ncard : ℝ) ≤ (((lazyStep G)^[k₁] A).ncard : ℝ) :=
            Nat.cast_le.mpr hsub
          linarith
        rw [Function.iterate_succ_apply']
        calc
          (1 + α / 2) ^ (t + 1) * (A.ncard : ℝ)
              = (1 + α / 2) * ((1 + α / 2) ^ t * (A.ncard : ℝ)) := by ring
          _ ≤ (1 + α / 2) * (((lazyStep G)^[t] A).ncard : ℝ) :=
            mul_le_mul_of_nonneg_left (ih ht_le) (by positivity)
          _ ≤ ((lazyStep G ((lazyStep G)^[t] A)).ncard : ℝ) :=
            ncard_lazyStep_ge_of_small hG hα0.le ht_small
  have hexp_le : Real.logb 2 (m / s) ≤ (α / 2) * (k₁ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2 / α) * Real.logb 2 (m / s))) hu0.le
    have hEq : (α / 2) * ((2 / α) * Real.logb 2 (m / s)) = Real.logb 2 (m / s) := by field_simp
    simpa [hEq] using hmul
  have hms_pos : 0 < m / s := div_pos (by linarith) hs_pos
  have hrpow : m / s ≤ (1 + α / 2) ^ k₁ := by
    calc
      m / s = (2 : ℝ) ^ (Real.logb 2 (m / s)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hms_pos).symm
      _ ≤ (2 : ℝ) ^ ((α / 2) * (k₁ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ (α / 2)) ^ k₁ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (α / 2)) k₁, ← Real.rpow_mul (by norm_num)]
      _ ≤ (1 + α / 2) ^ k₁ := pow_le_pow_left₀ (by positivity) (two_rpow_le_one_add hu0 hu1) k₁
  have hfinal : m / 2 ≤ (((lazyStep G)^[k₁] A).ncard : ℝ) := by
    calc
      m / 2 = (m / s) * (s / 2) := by field_simp
      _ ≤ (1 + α / 2) ^ k₁ * (A.ncard : ℝ) :=
        mul_le_mul hrpow hA (by positivity) (by positivity)
      _ ≤ (((lazyStep G)^[k₁] A).ncard : ℝ) := hpow_growth k₁ le_rfl
  linarith

private lemma phase_two_compl_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {Δ : ℕ} {α : ℝ} (hG : G.IsVertexExpander Δ α) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {B : Set V} (hB : (Fintype.card V : ℝ) / 2 ≤ (B.ncard : ℝ))
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ (Fintype.card V : ℝ)) :
    ((((lazyStep G)^[⌈(2 / α) * Real.logb 2 ((Fintype.card V : ℝ) / s)⌉₊] B)ᶜ : Set V).ncard : ℝ) ≤
      s / 2 := by
  set m : ℝ := (Fintype.card V : ℝ) with hm_def
  set k₂ : ℕ := ⌈(2 / α) * Real.logb 2 (m / s)⌉₊
  have hu0 : 0 < α / 2 := by positivity
  have hm_pos : 0 < m := by linarith
  have hdecay : ∀ t : ℕ,
      ((((lazyStep G)^[t] B)ᶜ : Set V).ncard : ℝ) ≤
        (1 - α / 2) ^ t * ((Bᶜ : Set V).ncard : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hcard : (B.ncard : ℝ) ≤ (((lazyStep G)^[t] B).ncard : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard (iterate_lazyStep_mono_steps G B (Nat.zero_le t)))
        calc
          (((lazyStep G ((lazyStep G)^[t] B))ᶜ : Set V).ncard : ℝ)
              ≤ (1 - α / 2) * ((((lazyStep G)^[t] B)ᶜ : Set V).ncard : ℝ) :=
            ncard_compl_lazyStep_le_of_large hG hα0.le (by linarith)
          _ ≤ (1 - α / 2) * ((1 - α / 2) ^ t * ((Bᶜ : Set V).ncard : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - α / 2) ^ (t + 1) * ((Bᶜ : Set V).ncard : ℝ) := by ring
  have hB_compl : ((Bᶜ : Set V).ncard : ℝ) ≤ m / 2 := by
    have hsum : (B.ncard : ℝ) + ((Bᶜ : Set V).ncard : ℝ) = m := by
      rw [hm_def, ← Nat.cast_add, ncard_compl_eq]
    linarith
  have hexp_le : Real.logb 2 (m / s) ≤ (α / 2) * (k₂ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2 / α) * Real.logb 2 (m / s))) hu0.le
    have hEq : (α / 2) * ((2 / α) * Real.logb 2 (m / s)) = Real.logb 2 (m / s) := by field_simp
    simpa [hEq] using hmul
  have hms_pos : 0 < m / s := div_pos hm_pos hs_pos
  have hrpow_ge : m / s ≤ (2 : ℝ) ^ ((α / 2) * (k₂ : ℝ)) := by
    calc
      m / s = (2 : ℝ) ^ (Real.logb 2 (m / s)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hms_pos).symm
      _ ≤ (2 : ℝ) ^ ((α / 2) * (k₂ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hrpow_inv : (1 - α / 2) ^ k₂ ≤ s / m := by
    calc
      (1 - α / 2) ^ k₂ ≤ ((2 : ℝ) ^ (-(α / 2))) ^ k₂ :=
        pow_le_pow_left₀ (by linarith) (one_sub_le_two_rpow_neg hu0) k₂
      _ = ((2 : ℝ) ^ ((α / 2) * (k₂ : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α / 2))) k₂, ← Real.rpow_mul (by norm_num),
          show -(α / 2) * (k₂ : ℝ) = -((α / 2) * (k₂ : ℝ)) by ring, Real.rpow_neg (by norm_num)]
      _ ≤ (m / s)⁻¹ := inv_anti₀ hms_pos hrpow_ge
      _ = s / m := inv_div m s
  calc
    ((((lazyStep G)^[k₂] B)ᶜ : Set V).ncard : ℝ)
        ≤ (1 - α / 2) ^ k₂ * ((Bᶜ : Set V).ncard : ℝ) := hdecay k₂
    _ ≤ (s / m) * (m / 2) := mul_le_mul hrpow_inv hB_compl (Nat.cast_nonneg _) (by positivity)
    _ = s / 2 := by field_simp

private lemma exists_nat_lazy_walk_of_iterate {V : Type*} (G : SimpleGraph V) (A : Set V) :
    ∀ (k : ℕ) {y : V}, y ∈ (lazyStep G)^[k] A →
      ∃ f : ℕ → V, f 0 ∈ A ∧ f k = y ∧ ∀ t < k, f (t + 1) = f t ∨ G.Adj (f t) (f (t + 1))
  | 0, y, hy => ⟨fun _ ↦ y, hy, rfl, fun _ ht ↦ by omega⟩
  | k + 1, y, hy => by
      rw [Function.iterate_succ_apply'] at hy
      have hstep : ∃ x ∈ (lazyStep G)^[k] A, y = x ∨ G.Adj x y := by
        rcases hy with hyA | hyN
        · exact ⟨y, hyA, Or.inl rfl⟩
        · rcases Set.mem_iUnion₂.mp hyN with ⟨x, hx, hxy⟩
          exact ⟨x, hx, Or.inr hxy⟩
      rcases hstep with ⟨x, hx, hxy⟩
      rcases exists_nat_lazy_walk_of_iterate G A k hx with ⟨f₀, hf₀0, hf₀k, hf₀_step⟩
      refine ⟨fun t ↦ if t ≤ k then f₀ t else y, by simp [hf₀0], by simp, fun t ht ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · simp [show t + 1 ≤ k by omega, show t ≤ k by omega, hf₀_step t hlt]
      · simp [hf₀k, hxy]

private def reachFactor {V : Type*} {d : ℕ} (G : SimpleGraph V) (S : Fin d → Set V)
    (stepLen : ℕ → ℕ) : (j : ℕ) → j < d → Set V
  | 0, hj => S ⟨0, hj⟩
  | j + 1, hj => (lazyStep G)^[stepLen j] (reachFactor G S stepLen j (Nat.lt_of_succ_lt hj)) ∩
      S ⟨j + 1, hj⟩

private lemma reachFactor_exists_walk {V : Type*} {d : ℕ} (G : SimpleGraph V) (S : Fin d → Set V)
    (stepLen : ℕ → ℕ) (hstepLen_pos : ∀ j : ℕ, 1 ≤ stepLen j) :
    ∀ (j : ℕ) (hj : j < d) (y : V), y ∈ reachFactor G S stepLen j hj →
      ∃ (w : ℕ → V) (ψ : ℕ → ℕ),
        (∀ t, w (t + 1) = w t ∨ G.Adj (w t) (w (t + 1))) ∧
        (∀ a b, a < b → b ≤ j → ψ a < ψ b) ∧
        ψ j = (∑ t ∈ Finset.range j, stepLen t) ∧
        w (∑ t ∈ Finset.range j, stepLen t) = y ∧
        ∀ i : ℕ, (hi : i ≤ j) → w (ψ i) ∈ S ⟨i, Nat.lt_of_le_of_lt hi hj⟩ := by
  let cumTime : ℕ → ℕ := fun j ↦ ∑ t ∈ Finset.range j, stepLen t
  have hcum_succ : ∀ j : ℕ, cumTime (j + 1) = cumTime j + stepLen j :=
    Finset.sum_range_succ stepLen
  intro j
  induction j with
  | zero =>
      intro hj y hy
      refine ⟨fun _ ↦ y, fun _ ↦ 0, fun _ ↦ Or.inl rfl, fun _ _ _ hb ↦ by omega,
        by simp, rfl, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; simpa [reachFactor] using hy
  | succ j ih =>
      intro hj y ⟨hy_step, hy_S⟩
      have hj0 : j < d := Nat.lt_of_succ_lt hj
      rcases exists_nat_lazy_walk_of_iterate G _ (stepLen j) hy_step with
        ⟨w₂, hw₂0, hw₂end, hw₂_step⟩
      rcases ih hj0 (w₂ 0) hw₂0 with ⟨w₁, ψ₁, hw₁_step, hψ₁_mono, hψ₁_end, hw₁_end, hw₁_mem⟩
      change ψ₁ j = cumTime j at hψ₁_end
      change w₁ (cumTime j) = w₂ 0 at hw₁_end
      have hk_pos : 1 ≤ stepLen j := hstepLen_pos j
      have hcum := hcum_succ j
      let w : ℕ → V := fun t ↦
        if t ≤ cumTime j then w₁ t
        else if t ≤ cumTime (j + 1) then w₂ (t - cumTime j)
        else y
      let ψ : ℕ → ℕ := fun i ↦ if i ≤ j then ψ₁ i else cumTime (j + 1)
      have hw_at_end : w (cumTime (j + 1)) = y := by
        dsimp [w]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        simp [hcum, hw₂end]
      refine ⟨w, ψ, ?_, ?_, by simp [ψ, cumTime], hw_at_end, ?_⟩
      · intro t
        by_cases ht1 : t < cumTime j
        · simp [w, show t + 1 ≤ cumTime j by omega, show t ≤ cumTime j by omega, hw₁_step t]
        · by_cases ht2 : t = cumTime j
          · subst ht2
            have h1 : w (cumTime j + 1) = w₂ 1 := by
              dsimp [w]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
              simp
            have h2 : w (cumTime j) = w₂ 0 := by simp [w, hw₁_end]
            rw [h1, h2]; exact hw₂_step 0 hk_pos
          · by_cases ht3 : t < cumTime (j + 1)
            · have h1 : w (t + 1) = w₂ (t - cumTime j + 1) := by
                dsimp [w]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
                congr 1; omega
              have h2 : w t = w₂ (t - cumTime j) := by
                dsimp [w]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
              rw [h1, h2]; exact hw₂_step (t - cumTime j) (by omega)
            · left
              by_cases ht4 : t = cumTime (j + 1)
              · subst ht4
                rw [hw_at_end]; dsimp [w]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
              · dsimp [w]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      · intro a b hab hb
        by_cases hb0 : b ≤ j
        · simp [ψ, show a ≤ j by omega, hb0, hψ₁_mono a b hab hb0]
        · have ha0 : a ≤ j := by omega
          simp only [ψ, ha0, hb0, ↓reduceIte]
          rcases lt_or_eq_of_le ha0 with halt | rfl
          · exact (hψ₁_mono a j halt le_rfl).trans_le (by omega)
          · omega
      · intro i hi
        by_cases hi0 : i ≤ j
        · have hψ_eq : ψ i = ψ₁ i := by simp [ψ, hi0]
          have hψ₁_le : ψ₁ i ≤ cumTime j := by
            rcases lt_or_eq_of_le hi0 with hilt | rfl
            · exact (hψ₁_mono i j hilt le_rfl).le.trans_eq hψ₁_end
            · exact hψ₁_end.le
          have hwi : w (ψ i) = w₁ (ψ₁ i) := by rw [hψ_eq]; simp [w, hψ₁_le]
          rw [hwi]; exact hw₁_mem i hi0
        · have hi_eq : i = j + 1 := by omega
          subst hi_eq
          have hψ_eq : ψ (j + 1) = cumTime (j + 1) := by simp [ψ]
          simpa [hψ_eq, hw_at_end] using hy_S

/-- **Linial–Luby–Saks–Zuckerman Expander-Walk Hitting Theorem**: on any `(Δ, α)`-vertex expander
`G` with `0 < α < 1 / 2` over a nonempty finite vertex set `V`, if `1 ≤ d` and
`r ≥ ⌊1 + (4 / α) * (d + log₂(1 / vol(R)))⌋₊`, then `G.walkSubseqSet r d` intersects every
combinatorial rectangle `R ⊆ Fin d → V` of positive volume. -/
theorem IsVertexExpander.walkSubseqSet_inter_nonempty {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {Δ d r : ℕ} {α : ℝ} (hd : 1 ≤ d) (hG : G.IsVertexExpander Δ α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) {R : Set (Fin d → V)} (hR : Set.IsCombinatorialRectangle R)
    (hvol : 0 < Set.rectVolume R)
    (hr : ⌊1 + (4 / α) * ((d : ℝ) + Real.logb 2 (1 / Set.rectVolume R))⌋₊ ≤ r) :
    (G.walkSubseqSet r d ∩ R).Nonempty := by
  rcases hR with ⟨S, rfl⟩
  rcases Set.rectVolume_pos_iff.mp hvol with ⟨x₀, hx₀⟩
  have hm_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : ∀ i : Fin d, 0 < ((S i).ncard : ℝ) := fun i ↦
    Nat.cast_pos.mpr ((Set.ncard_pos).mpr ⟨x₀ i, hx₀ i (Set.mem_univ i)⟩)
  have hS_le : ∀ i : Fin d, ((S i).ncard : ℝ) ≤ (Fintype.card V : ℝ) := fun i ↦
    Nat.cast_le.mpr (by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (S i)))
  let stepLen : ℕ → ℕ := fun j ↦
    if hj : j + 1 < d then
      max 1 (⌈(2 / α) * Real.logb 2 ((Fintype.card V : ℝ) / ((S ⟨j, by omega⟩).ncard : ℝ))⌉₊ +
        ⌈(2 / α) * Real.logb 2 ((Fintype.card V : ℝ) / ((S ⟨j + 1, hj⟩).ncard : ℝ))⌉₊)
    else 1
  have hstepLen_pos : ∀ j : ℕ, 1 ≤ stepLen j := fun j ↦ by dsimp [stepLen]; split_ifs <;> omega
  let cumTime : ℕ → ℕ := fun j ↦ ∑ t ∈ Finset.range j, stepLen t
  have hreach_half : ∀ (j : ℕ) (hj : j < d),
      (((S ⟨j, hj⟩).ncard : ℝ) / 2) ≤ ((reachFactor G S stepLen j hj).ncard : ℝ) := by
    intro j
    induction j with
    | zero =>
        intro hj
        have : (0 : ℝ) ≤ ((S ⟨0, hj⟩).ncard : ℝ) := Nat.cast_nonneg _
        dsimp [reachFactor]; linarith
    | succ j ih =>
        intro hj
        have hj0 : j < d := Nat.lt_of_succ_lt hj
        set k₁ := ⌈(2 / α) * Real.logb 2 ((Fintype.card V : ℝ) / ((S ⟨j, hj0⟩).ncard : ℝ))⌉₊
        set k₂ := ⌈(2 / α) * Real.logb 2 ((Fintype.card V : ℝ) / ((S ⟨j + 1, hj⟩).ncard : ℝ))⌉₊
        have hB₁ := phase_one_half_card hG hα0 hα1 (hS_pos ⟨j, hj0⟩) (hS_le ⟨j, hj0⟩) (ih hj0)
        have hB₂ := phase_two_compl_le hG hα0 hα1 hB₁ (hS_pos ⟨j + 1, hj⟩) (hS_le ⟨j + 1, hj⟩)
        rw [← Function.iterate_add_apply (lazyStep G) k₂ k₁] at hB₂
        have hk_ge : k₂ + k₁ ≤ stepLen j := by
          dsimp [stepLen]; split_ifs; omega
        have hcompl_sub :
            ((lazyStep G)^[stepLen j] (reachFactor G S stepLen j hj0))ᶜ ⊆
              ((lazyStep G)^[k₂ + k₁] (reachFactor G S stepLen j hj0))ᶜ :=
          Set.compl_subset_compl.mpr (iterate_lazyStep_mono_steps G _ hk_ge)
        have hcompl_le :
            ((((lazyStep G)^[stepLen j] (reachFactor G S stepLen j hj0))ᶜ : Set V).ncard : ℝ) ≤
              ((S ⟨j + 1, hj⟩).ncard : ℝ) / 2 :=
          (Nat.cast_le.mpr (Set.ncard_le_ncard hcompl_sub)).trans hB₂
        set B := (lazyStep G)^[stepLen j] (reachFactor G S stepLen j hj0)
        set T := S ⟨j + 1, hj⟩
        have hT_union : T = (B ∩ T) ∪ (Bᶜ ∩ T) := by ext v; by_cases hv : v ∈ B <;> simp [hv]
        have hT_nat : T.ncard ≤ (B ∩ T).ncard + (Bᶜ : Set V).ncard := by
          calc
            T.ncard = ((B ∩ T) ∪ (Bᶜ ∩ T)).ncard := by rw [← hT_union]
            _ ≤ (B ∩ T).ncard + (Bᶜ ∩ T).ncard := Set.ncard_union_le _ _
            _ ≤ (B ∩ T).ncard + (Bᶜ : Set V).ncard :=
              Nat.add_le_add_left (Set.ncard_le_ncard Set.inter_subset_left) _
        have hT_real : (T.ncard : ℝ) ≤ ((B ∩ T).ncard : ℝ) + ((Bᶜ : Set V).ncard : ℝ) := by
          simpa [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hT_nat
        dsimp [reachFactor]; linarith
  have hlog_nn : 0 ≤ Real.logb 2 (1 / Set.rectVolume (Set.univ.pi S)) :=
    Real.logb_nonneg (by norm_num) (one_le_one_div hvol (Set.rectVolume_le_one _))
  have htime_le_r : cumTime (d - 1) + 1 ≤ r := by
    refine (Nat.le_floor ?_).trans hr
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simp only [Nat.sub_self, cumTime, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.cast_one]
      have : 0 ≤ (4 / α) * (((1 : ℕ) : ℝ) + Real.logb 2 (1 / Set.rectVolume (Set.univ.pi S))) :=
        by positivity
      linarith
    · let f : Fin d → ℝ := fun i ↦ Real.logb 2 ((Fintype.card V : ℝ) / ((S i).ncard : ℝ))
      have hf_nn : ∀ i : Fin d, 0 ≤ f i := fun i ↦
        Real.logb_nonneg (by norm_num) ((one_le_div (hS_pos i)).mpr (hS_le i))
      let fNat : ℕ → ℝ := fun j ↦ if hj : j < d then f ⟨j, hj⟩ else 0
      have hstep_bd : ∀ j ∈ Finset.range (d - 1),
          (stepLen j : ℝ) ≤ (2 / α) * fNat j + (2 / α) * fNat (j + 1) + 2 := by
        intro j hj
        have hj1 : j + 1 < d := by rw [Finset.mem_range] at hj; omega
        have hj0 : j < d := by omega
        have hx1 : 0 ≤ (2 / α) * f ⟨j, hj0⟩ := mul_nonneg (by positivity) (hf_nn ⟨j, hj0⟩)
        have hx2 : 0 ≤ (2 / α) * f ⟨j + 1, hj1⟩ := mul_nonneg (by positivity) (hf_nn ⟨j + 1, hj1⟩)
        have hc1 : (⌈(2 / α) * f ⟨j, hj0⟩⌉₊ : ℝ) ≤ (2 / α) * f ⟨j, hj0⟩ + 1 :=
          (Nat.ceil_lt_add_one hx1).le
        have hc2 : (⌈(2 / α) * f ⟨j + 1, hj1⟩⌉₊ : ℝ) ≤ (2 / α) * f ⟨j + 1, hj1⟩ + 1 :=
          (Nat.ceil_lt_add_one hx2).le
        have hf1 : fNat j = f ⟨j, hj0⟩ := by simp [fNat, hj0]
        have hf2 : fNat (j + 1) = f ⟨j + 1, hj1⟩ := by simp [fNat, hj1]
        rw [hf1, hf2]
        dsimp [stepLen]
        split_ifs
        rw [Nat.cast_max, Nat.cast_one, Nat.cast_add]
        exact max_le (by linarith) (by dsimp [f] at hc1 hc2 ⊢; linarith)
      have hsum_step : (cumTime (d - 1) : ℝ) ≤
          (2 / α) * (∑ j ∈ Finset.range (d - 1), fNat j +
            ∑ j ∈ Finset.range (d - 1), fNat (j + 1)) + 2 * ((d - 1 : ℕ) : ℝ) := by
        dsimp [cumTime]; rw [Nat.cast_sum]
        calc
          ∑ j ∈ Finset.range (d - 1), (stepLen j : ℝ)
              ≤ ∑ j ∈ Finset.range (d - 1), ((2 / α) * fNat j + (2 / α) * fNat (j + 1) + 2) :=
            Finset.sum_le_sum hstep_bd
          _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hsum_left : ∑ j ∈ Finset.range (d - 1), fNat j ≤ ∑ i : Fin d, f i := by
        let emb1 : ℕ → Fin d := fun j ↦ if hj : j < d then ⟨j, hj⟩ else ⟨0, by omega⟩
        have heq : ∑ j ∈ Finset.range (d - 1), fNat j =
            ∑ j ∈ Finset.range (d - 1), f (emb1 j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj; simp [fNat, emb1, show j < d by omega]
        have hinj : Set.InjOn emb1 (Finset.range (d - 1)) := fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          simpa [emb1, show a < d by omega, show b < d by omega] using hab
        rw [heq, ← Finset.sum_image hinj]
        exact Finset.sum_le_univ_sum_of_nonneg hf_nn
      have hsum_right : ∑ j ∈ Finset.range (d - 1), fNat (j + 1) ≤ ∑ i : Fin d, f i := by
        let emb2 : ℕ → Fin d := fun j ↦ if hj : j + 1 < d then ⟨j + 1, hj⟩ else ⟨0, by omega⟩
        have heq : ∑ j ∈ Finset.range (d - 1), fNat (j + 1) =
            ∑ j ∈ Finset.range (d - 1), f (emb2 j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj; simp [fNat, emb2, show j + 1 < d by omega]
        have hinj : Set.InjOn emb2 (Finset.range (d - 1)) := fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          have h := congr_arg Fin.val hab
          simp only [emb2, show a + 1 < d by omega, show b + 1 < d by omega, ↓reduceDIte] at h
          omega
        rw [heq, ← Finset.sum_image hinj]
        exact Finset.sum_le_univ_sum_of_nonneg hf_nn
      have hsum_f : ∑ i : Fin d, f i = Real.logb 2 (1 / Set.rectVolume (Set.univ.pi S)) := by
        rw [Set.rectVolume_univ_pi, one_div, ← Finset.prod_inv_distrib]
        have hinv : (∏ i : Fin d, (((S i).ncard : ℝ) / (Fintype.card V : ℝ))⁻¹) =
            ∏ i : Fin d, ((Fintype.card V : ℝ) / ((S i).ncard : ℝ)) :=
          Finset.prod_congr rfl fun i _ ↦ inv_div _ _
        rw [hinv, Real.logb_prod _ _ (fun i _ ↦ ne_of_gt (div_pos hm_pos (hS_pos i)))]
      have h4alpha : 8 < 4 / α := by rw [lt_div_iff₀ hα0]; linarith
      have hd_cast : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
      have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2d_le : 2 * ((d - 1 : ℕ) : ℝ) ≤ (4 / α) * (d : ℝ) := by nlinarith
      have hcomb : (2 / α) * (∑ j ∈ Finset.range (d - 1), fNat j +
          ∑ j ∈ Finset.range (d - 1), fNat (j + 1)) ≤
          (4 / α) * Real.logb 2 (1 / Set.rectVolume (Set.univ.pi S)) := by
        calc
          _ ≤ (2 / α) * (2 * ∑ i : Fin d, f i) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by rw [hsum_f]; ring
      push_cast; linarith
  have hd_last : d - 1 < d := by omega
  have hreach_pos : 0 < (reachFactor G S stepLen (d - 1) hd_last).ncard := by
    have h1 := hreach_half (d - 1) hd_last
    have h2 := hS_pos ⟨d - 1, hd_last⟩
    exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
  rcases (Set.ncard_pos).mp hreach_pos with ⟨y_end, hy_end⟩
  rcases reachFactor_exists_walk G S stepLen hstepLen_pos (d - 1) hd_last y_end hy_end with
    ⟨w, ψ, hw_step, hψ_mono, hψ_end, _, hw_mem⟩
  change ψ (d - 1) = cumTime (d - 1) at hψ_end
  let w_fin : Fin r → V := fun t ↦ w t.val
  have hw_fin : w_fin ∈ G.lazyWalkSet r := fun t _ ↦ hw_step t.val
  let φ_fun : Fin d → Fin r := fun i ↦
    ⟨ψ i.val, by
      rcases lt_or_eq_of_le (show i.val ≤ d - 1 by omega) with hilt | hieq
      · have := hψ_mono i.val (d - 1) hilt le_rfl; omega
      · rw [hieq, hψ_end]; omega⟩
  let φ : Fin d ↪o Fin r := OrderEmbedding.ofStrictMono φ_fun fun a b hab ↦
    hψ_mono a.val b.val hab (by omega)
  exact ⟨w_fin ∘ φ, ⟨w_fin, hw_fin, φ, rfl⟩, fun i _ ↦ hw_mem i.val (by omega)⟩

/-- Walk subsequences of length `r ≥ 1 + (4 / α) * (d + log₂(1 / ν))` on a `(Δ, α)`-vertex expander
form a hitting set for all combinatorial rectangles of volume at least `ν`. -/
theorem IsVertexExpander.isHittingSet_walkSubseqSet {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {Δ d r : ℕ} {α ν : ℝ} (hd : 1 ≤ d) (hG : G.IsVertexExpander Δ α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hν : 0 < ν)
    (hr : 1 + (4 / α) * ((d : ℝ) + Real.logb 2 (1 / ν)) ≤ (r : ℝ)) :
    Set.IsHittingSet
      {R : Set (Fin d → V) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
      (G.walkSubseqSet r d) := by
  rw [Set.isHittingSet_iff]
  rintro R ⟨hR, hvol_ge⟩
  have hvol_pos : 0 < Set.rectVolume R := lt_of_lt_of_le hν hvol_ge
  have hlog_le : Real.logb 2 (1 / Set.rectVolume R) ≤ Real.logb 2 (1 / ν) :=
    Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hvol_pos)
      (one_div_le_one_div_of_le hν hvol_ge)
  have hr_floor : ⌊1 + (4 / α) * ((d : ℝ) + Real.logb 2 (1 / Set.rectVolume R))⌋₊ ≤ r := by
    refine Nat.floor_le_of_le ?_
    have := mul_le_mul_of_nonneg_left (show (d : ℝ) + Real.logb 2 (1 / Set.rectVolume R) ≤
      (d : ℝ) + Real.logb 2 (1 / ν) by linarith) (show 0 ≤ 4 / α by positivity)
    linarith
  rw [Set.inter_comm]
  exact hG.walkSubseqSet_inter_nonempty hd hα0 hα1 hR hvol_pos hr_floor

end ExpanderWalkHitting

/-! ### 4. Gabber–Galil Vertex Expander and Explicit Polynomial-Size Rectangle Hitting Sets -/

section GabberGalilHittingSet

/-- The simple graph underlying the 8-generator Margulis–Gabber–Galil permutation family on
`ZMod k × ZMod k`, obtained by discarding self-loops and parallel edges. -/
def gabberGalilGraph (k : ℕ) : SimpleGraph (ZMod k × ZMod k) where
  Adj p q := p ≠ q ∧ ∃ i : Fin 8, ggPerm k i p = q
  symm := ⟨fun {_ _} ⟨hne, i, h⟩ ↦
    ⟨hne.symm, ggInv i, by rw [← h, ggPerm_ggInv]; exact Equiv.symm_apply_apply _ _⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `(gabberGalilGraph k).Adj`. -/
theorem gabberGalilGraph_adj_def (k : ℕ) (p q : ZMod k × ZMod k) :
    (gabberGalilGraph k).Adj p q = (p ≠ q ∧ ∃ i : Fin 8, ggPerm k i p = q) := by
  rfl

@[simp, grind =]
theorem gabberGalilGraph_adj {k : ℕ} {p q : ZMod k × ZMod k} :
    (gabberGalilGraph k).Adj p q ↔ p ≠ q ∧ ∃ i : Fin 8, ggPerm k i p = q := by
  rfl

/-- Explicit vertex-expansion constant `1 - (399 / 400) ^ 2 = 799 / 160000` of
`SimpleGraph.gabberGalilGraph`. -/
noncomputable def gabberGalilAlpha : ℝ := 799 / 160000

/-- Definitional unfolding of `SimpleGraph.gabberGalilAlpha`. -/
theorem gabberGalilAlpha_def : gabberGalilAlpha = 799 / 160000 := by rfl

/-- `SimpleGraph.gabberGalilAlpha` is strictly positive. -/
theorem gabberGalilAlpha_pos : 0 < gabberGalilAlpha := by rw [gabberGalilAlpha_def]; norm_num

/-- `SimpleGraph.gabberGalilAlpha` is strictly less than `1 / 2`. -/
theorem gabberGalilAlpha_lt_half : gabberGalilAlpha < 1 / 2 := by
  rw [gabberGalilAlpha_def]; norm_num

/-- For every `k ≥ 1`, `SimpleGraph.gabberGalilGraph k` is an `(8, 799 / 160000)`-vertex expander
on `ZMod k × ZMod k`. -/
theorem isVertexExpander_gabberGalilGraph (k : ℕ) [NeZero k] :
    (gabberGalilGraph k).IsVertexExpander 8 gabberGalilAlpha := by
  classical
  rw [isVertexExpander_iff]
  refine ⟨fun p ↦ ?_, fun A ↦ ?_⟩
  · have hsub : ((gabberGalilGraph k).neighborSet p).toFinset ⊆
        Finset.univ.image (fun i : Fin 8 ↦ ggPerm k i p) := by
      intro q hq
      rw [Set.mem_toFinset, mem_neighborSet, gabberGalilGraph_adj] at hq
      rcases hq.2 with ⟨i, rfl⟩
      exact Finset.mem_image_of_mem _ (mem_univ i)
    rw [Set.ncard_eq_toFinset_card']
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · simp
    · let Vk := ZMod k × ZMod k
      set N : ℝ := (Fintype.card Vk : ℝ) with hN_def
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      set a : ℝ := (A.ncard : ℝ) with ha_def
      have ha_pos : 0 < a := Nat.cast_pos.mpr ((Set.ncard_pos).mpr hA_ne)
      have ha_le_N : a ≤ N := Nat.cast_le.mpr (by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ A))
      have hcompl_eq : ((Aᶜ : Set Vk).ncard : ℝ) = N - a := by
        have hsum : (A.ncard : ℝ) + ((Aᶜ : Set Vk).ncard : ℝ) = N := by
          rw [hN_def, ← Nat.cast_add, ncard_compl_eq]
        linarith
      let B : Set Vk := A ∪ ((⋃ u ∈ A, (gabberGalilGraph k).neighborSet u) \ A)
      set b : ℝ := (B.ncard : ℝ) with hb_def
      have hb_diff : (((⋃ u ∈ A, (gabberGalilGraph k).neighborSet u) \ A).ncard : ℝ) = b - a := by
        have hEq : b = a + (((⋃ u ∈ A, (gabberGalilGraph k).neighborSet u) \ A).ncard : ℝ) := by
          rw [hb_def, ha_def, Set.ncard_union_eq disjoint_sdiff_self_right, Nat.cast_add]
        linarith
      have ha_le_b : a ≤ b := by
        have : 0 ≤ (((⋃ u ∈ A, (gabberGalilGraph k).neighborSet u) \ A).ncard : ℝ) :=
          Nat.cast_nonneg _
        linarith
      let indR : Vk → ℝ := fun p ↦ if p ∈ A then 1 else 0
      have hsum_indR : ∑ p : Vk, indR p = a := by
        have hfilt : (Finset.univ.filter (fun p : Vk ↦ p ∈ A)) = A.toFinset := by ext; simp
        simp only [indR, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero,
          add_zero, hfilt, ha_def, ← Set.ncard_eq_toFinset_card']
      have hsum_indR_sq : ∑ p : Vk, indR p ^ 2 = a := by
        have hsq : ∀ p : Vk, indR p ^ 2 = indR p := fun p ↦ by dsimp [indR]; split_ifs <;> norm_num
        simp [hsq, hsum_indR]
      let c : ℝ := a / N
      let fR : Vk → ℝ := fun p ↦ indR p - c
      have hsum_fR : ∑ p : Vk, fR p = 0 := by
        simp only [fR, Finset.sum_sub_distrib, hsum_indR, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, c, ← hN_def]
        field_simp; ring
      have hsum_fR_sq : ∑ p : Vk, fR p ^ 2 = a * (N - a) / N := by
        have hexp : ∀ p : Vk, fR p ^ 2 = indR p ^ 2 - 2 * c * indR p + c ^ 2 := fun p ↦ by
          dsimp [fR]; ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsum_indR_sq, hsum_indR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, ← hN_def]
        field_simp; ring
      let gR : Vk → ℝ := fun p ↦ ∑ i : Fin 8, fR (ggPerm k i p)
      have hsum_gR : ∑ p : Vk, gR p = 0 := by
        dsimp [gR]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [Equiv.sum_comp (ggPerm k i), hsum_fR]
      let fC : Vk → ℂ := fun p ↦ (fR p : ℂ)
      have hsum_fC : ∑ p : Vk, fC p = 0 := by
        dsimp [fC]; rw [← Complex.ofReal_sum, hsum_fR, Complex.ofReal_zero]
      have hgg := ggOp_norm_sq_le (m := k) hsum_fC
      have hsum_gR_sq : ∑ p : Vk, gR p ^ 2 ≤ (199 / 25 : ℝ) ^ 2 * ∑ p : Vk, fR p ^ 2 := by
        have hf_eq : ∀ p : Vk, ‖fC p‖ ^ 2 = fR p ^ 2 := fun p ↦ by
          simp [fC, Real.norm_eq_abs, sq_abs]
        have hg_eq : ∀ p : Vk, ‖ggOp k fC p‖ ^ 2 = gR p ^ 2 := fun p ↦ by
          have hEq : ggOp k fC p = (gR p : ℂ) := by
            rw [ggOp_def]; dsimp [fC, gR]; rw [Complex.ofReal_sum]
          rw [hEq]; simp [Real.norm_eq_abs, sq_abs]
        simpa [hf_eq, hg_eq] using hgg
      let TR : Vk → ℝ := fun p ↦ 8 * indR p + ∑ i : Fin 8, indR (ggPerm k i p)
      have hTR_decomp : ∀ p : Vk, TR p = 16 * c + (8 * fR p + gR p) := fun p ↦ by
        have hind : ∀ q : Vk, indR q = c + fR q := fun q ↦ by dsimp [fR]; ring
        simp only [TR, gR, hind, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      have hTR_zero_out : ∀ p : Vk, p ∉ B → TR p = 0 := fun p hpB ↦ by
        have hpA : p ∉ A := fun hp ↦ hpB (Or.inl hp)
        have hind_p : indR p = 0 := ite_eq_right_iff.mpr fun h ↦ (hpA h).elim
        have hind_perm : ∀ i : Fin 8, indR (ggPerm k i p) = 0 := fun i ↦
          ite_eq_right_iff.mpr fun hmem ↦ by
            by_cases heq : p = ggPerm k i p
            · exact (hpA (heq ▸ hmem)).elim
            · have hadj : (gabberGalilGraph k).Adj (ggPerm k i p) p :=
                gabberGalilGraph_adj.mpr ⟨Ne.symm heq, ggInv i,
                  by rw [ggPerm_ggInv]; exact Equiv.symm_apply_apply _ _⟩
              exact (hpB (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨_, hmem, hadj⟩, hpA⟩)).elim
        simp [TR, hind_p, hind_perm]
      have hTR_sum_B : ∑ p ∈ B.toFinset, TR p = 16 * a := by
        rw [Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦
          hTR_zero_out p (fun hpB ↦ hp (Set.mem_toFinset.mpr hpB))]
        simp only [TR, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_indR]
        rw [Finset.sum_comm]
        have hperm : ∀ i : Fin 8, ∑ p : Vk, indR (ggPerm k i p) = a := fun i ↦ by
          rw [Equiv.sum_comp (ggPerm k i), hsum_indR]
        simp [hperm]; ring
      have hsum_Tf_sq :
          ∑ p : Vk, (8 * fR p + gR p) ^ 2 ≤ (399 / 25 : ℝ) ^ 2 * ∑ p : Vk, fR p ^ 2 := by
        have hpt : ∀ p : Vk, (8 * fR p + gR p) ^ 2 ≤
            (399 / 25 : ℝ) * (8 * fR p ^ 2 + (25 / 199 : ℝ) * gR p ^ 2) := fun p ↦ by
          have : 0 ≤ (200 / 199 : ℝ) * ((199 / 25 : ℝ) * fR p - gR p) ^ 2 := by positivity
          linarith [show (399 / 25 : ℝ) * (8 * fR p ^ 2 + (25 / 199 : ℝ) * gR p ^ 2) -
            (8 * fR p + gR p) ^ 2 = (200 / 199 : ℝ) * ((199 / 25 : ℝ) * fR p - gR p) ^ 2 by ring]
        calc
          ∑ p : Vk, (8 * fR p + gR p) ^ 2
              ≤ ∑ p : Vk, (399 / 25 : ℝ) * (8 * fR p ^ 2 + (25 / 199 : ℝ) * gR p ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ hpt p
          _ = (399 / 25 : ℝ) * (8 * ∑ p : Vk, fR p ^ 2 + (25 / 199 : ℝ) * ∑ p : Vk, gR p ^ 2) := by
            simp [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (399 / 25 : ℝ) * (8 * ∑ p : Vk, fR p ^ 2 +
                (25 / 199 : ℝ) * ((199 / 25 : ℝ) ^ 2 * ∑ p : Vk, fR p ^ 2)) := by gcongr
          _ = (399 / 25 : ℝ) ^ 2 * ∑ p : Vk, fR p ^ 2 := by ring
      have hTR_sq_sum : ∑ p : Vk, TR p ^ 2 ≤
          256 * a ^ 2 / N + (399 / 25 : ℝ) ^ 2 * (a * (N - a) / N) := by
        have horth : ∑ p : Vk, TR p ^ 2 =
            N * (16 * c) ^ 2 + ∑ p : Vk, (8 * fR p + gR p) ^ 2 := by
          have hexp : ∀ p : Vk, TR p ^ 2 =
              (16 * c) ^ 2 + 32 * c * (8 * fR p + gR p) + (8 * fR p + gR p) ^ 2 := fun p ↦ by
            rw [hTR_decomp p]; ring
          have hmean0 : ∑ p : Vk, (8 * fR p + gR p) = 0 := by
            simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fR, hsum_gR]
          simp [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean0, ← hN_def]
        have hc_eq : N * (16 * c) ^ 2 = 256 * a ^ 2 / N := by dsimp [c]; field_simp; ring
        rw [horth, hc_eq, ← hsum_fR_sq]; linarith
      have hcs : (16 * a) ^ 2 ≤ b * ∑ p : Vk, TR p ^ 2 := by
        rw [← hTR_sum_B]
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        rw [hb_def, Set.ncard_eq_toFinset_card']
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun p ↦ sq_nonneg (TR p)) (Nat.cast_nonneg _)
      have hmain : a * N ≤ b * ((399 / 400 : ℝ) ^ 2 * N + (799 / 160000 : ℝ) * a) := by
        have hcomb : (16 * a) ^ 2 * N ≤ b * (256 * a ^ 2 + (399 / 25 : ℝ) ^ 2 * a * (N - a)) := by
          have hmulN := mul_le_mul_of_nonneg_right
            (hcs.trans (mul_le_mul_of_nonneg_left hTR_sq_sum (Nat.cast_nonneg _))) hN_pos.le
          have hRHS : b * (256 * a ^ 2 / N + (399 / 25 : ℝ) ^ 2 * (a * (N - a) / N)) * N =
              b * (256 * a ^ 2 + (399 / 25 : ℝ) ^ 2 * a * (N - a)) := by field_simp
          linarith
        have hdiv : 0 ≤ (b * ((399 / 400 : ℝ) ^ 2 * N + (799 / 160000 : ℝ) * a) - a * N) *
            (256 * a) := by
          linarith [show (b * ((399 / 400 : ℝ) ^ 2 * N + (799 / 160000 : ℝ) * a) - a * N) *
              (256 * a) =
              b * (256 * a ^ 2 + (399 / 25 : ℝ) ^ 2 * a * (N - a)) - (16 * a) ^ 2 * N by ring]
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiv (by positivity))
      rw [hcompl_eq, hb_diff, gabberGalilAlpha_def]; nlinarith

private lemma exists_sq_between_two_mul {m : ℕ} (hm : 1 ≤ m) :
    m ≤ (Nat.sqrt (m - 1) + 1) ^ 2 ∧ (Nat.sqrt (m - 1) + 1) ^ 2 ≤ 2 * m := by
  set q := Nat.sqrt (m - 1)
  have hlt : m - 1 < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (m - 1)
  have hle : q * q ≤ m - 1 := Nat.sqrt_le (m - 1)
  have hsq1 : (q + 1) ^ 2 = (q + 1) * (q + 1) := sq (q + 1)
  have hsq2 : (q + 1) ^ 2 = q * q + 2 * q + 1 := by ring
  refine ⟨by omega, ?_⟩
  rcases eq_or_ne q 0 with hq0 | hq_pos
  · omega
  · have h2q : 2 * q ≤ q * q + 1 := by
      have h1 : 1 ≤ q := Nat.pos_of_ne_zero hq_pos
      zify [h1]; nlinarith
    omega

/-- Explicit universal exponent constant `6 + 40 / gabberGalilAlpha` governing the size of
`SimpleGraph.rectangleHittingFinset`. -/
noncomputable def rectangleHittingConst : ℝ :=
  6 + 40 / gabberGalilAlpha

/-- Definitional unfolding of `SimpleGraph.rectangleHittingConst`. -/
theorem rectangleHittingConst_def : rectangleHittingConst = 6 + 40 / gabberGalilAlpha := by rfl

/-- `SimpleGraph.rectangleHittingConst` is strictly positive. -/
theorem rectangleHittingConst_pos : 0 < rectangleHittingConst := by
  rw [rectangleHittingConst_def]; have := gabberGalilAlpha_pos; positivity

private noncomputable def sqPadEmbedding (V : Type*) [Fintype V] (hm : 1 ≤ Fintype.card V) :
    V ↪ ZMod (Nat.sqrt (Fintype.card V - 1) + 1) ×
      ZMod (Nat.sqrt (Fintype.card V - 1) + 1) := by
  let k := Nat.sqrt (Fintype.card V - 1) + 1
  let _ : NeZero k := ⟨by omega⟩
  have hcard : Fintype.card V ≤ Fintype.card (ZMod k × ZMod k) := by
    simpa [Fintype.card_prod, ZMod.card k, sq] using (exists_sq_between_two_mul hm).1
  exact (Function.Embedding.nonempty_of_card_le hcard).some

/-- Explicit polynomial-size hitting set in `Fin d → V` for all combinatorial rectangles of
normalized volume at least `ν`, constructed by square-padding `V` into `ZMod k × ZMod k` and
pulling back order-preserving walk subsequences of `SimpleGraph.gabberGalilGraph k`. -/
noncomputable def rectangleHittingFinset (V : Type*) [Fintype V] (d : ℕ) (ν : ℝ) :
    Finset (Fin d → V) := by
  classical
  exact
    if h : 1 ≤ Fintype.card V ∧ 1 ≤ d ∧ 0 < ν ∧ ν ≤ 1 then
      let k := Nat.sqrt (Fintype.card V - 1) + 1
      let r := ⌊1 + (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν))⌋₊
      let emb := sqPadEmbedding V h.1
      ((fun u : Fin d → V ↦ emb ∘ u) ⁻¹' ((gabberGalilGraph k).walkSubseqSet r d)).toFinset
    else ∅

/-- For every nonempty finite alphabet `V`, dimension `d ≥ 1`, and threshold `ν > 0`,
`SimpleGraph.rectangleHittingFinset V d ν` hits every combinatorial rectangle in `Fin d → V` of
normalized volume at least `ν`. -/
theorem isHittingSet_rectangleHittingFinset (V : Type*) [Fintype V] [Nonempty V] {d : ℕ}
    (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) :
    Set.IsHittingSet
      {R : Set (Fin d → V) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
      (rectangleHittingFinset V d ν : Set (Fin d → V)) := by
  classical
  rw [Set.isHittingSet_iff]
  rintro R ⟨hR, hvol_ge⟩
  have hν_le : ν ≤ 1 := hvol_ge.trans (Set.rectVolume_le_one R)
  have hm : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcond : 1 ≤ Fintype.card V ∧ 1 ≤ d ∧ 0 < ν ∧ ν ≤ 1 := ⟨hm, hd, hν, hν_le⟩
  have hdef : rectangleHittingFinset V d ν =
      (let k := Nat.sqrt (Fintype.card V - 1) + 1
       let r := ⌊1 + (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν))⌋₊
       let emb := sqPadEmbedding V hm
       ((fun u : Fin d → V ↦ emb ∘ u) ⁻¹'
         ((gabberGalilGraph k).walkSubseqSet r d)).toFinset) := by
    unfold rectangleHittingFinset; split_ifs; rfl
  rw [hdef, Set.coe_toFinset]
  set k := Nat.sqrt (Fintype.card V - 1) + 1
  have : NeZero k := ⟨by omega⟩
  set r := ⌊1 + (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν))⌋₊
  set emb := sqPadEmbedding V hm
  rcases hR with ⟨S, rfl⟩
  let S' : Fin d → Set (ZMod k × ZMod k) := fun i ↦ emb '' S i
  let R' : Set (Fin d → ZMod k × ZMod k) := Set.univ.pi S'
  have hk_le_2m : (Fintype.card (ZMod k × ZMod k) : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    have hk2 : Fintype.card (ZMod k × ZMod k) ≤ 2 * Fintype.card V := by
      simpa [Fintype.card_prod, ZMod.card k, sq] using (exists_sq_between_two_mul hm).2
    exact_mod_cast hk2
  have hk_pos : 0 < (Fintype.card (ZMod k × ZMod k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvol_R' : ν / (2 : ℝ) ^ d ≤ Set.rectVolume R' := by
    have hfactor : ∀ i : Fin d,
        (((S i).ncard : ℝ) / (Fintype.card V : ℝ)) / 2 ≤
          ((S' i).ncard : ℝ) / (Fintype.card (ZMod k × ZMod k) : ℝ) := fun i ↦ by
      rw [Set.ncard_image_of_injective (S i) emb.injective, div_div, mul_comm _ (2 : ℝ)]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos hk_le_2m
    calc
      ν / (2 : ℝ) ^ d ≤ Set.rectVolume (Set.univ.pi S) / (2 : ℝ) ^ d :=
        div_le_div_of_nonneg_right hvol_ge (by positivity)
      _ = ∏ i : Fin d, ((((S i).ncard : ℝ) / (Fintype.card V : ℝ)) / 2) := by
        rw [Set.rectVolume_univ_pi, Finset.prod_div_distrib]
        simp [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i : Fin d, (((S' i).ncard : ℝ) / (Fintype.card (ZMod k × ZMod k) : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hfactor i)
      _ = Set.rectVolume R' := (Set.rectVolume_univ_pi S').symm
  have hvol_R'_pos : 0 < Set.rectVolume R' := lt_of_lt_of_le (div_pos hν (by positivity)) hvol_R'
  have hlog_R' : Real.logb 2 (1 / Set.rectVolume R') ≤ (d : ℝ) + Real.logb 2 (1 / ν) := by
    have hinv_le : 1 / Set.rectVolume R' ≤ (2 : ℝ) ^ d * (1 / ν) := by
      simpa [div_eq_mul_inv, mul_comm] using
        one_div_le_one_div_of_le (div_pos hν (by positivity)) hvol_R'
    calc
      Real.logb 2 (1 / Set.rectVolume R') ≤ Real.logb 2 ((2 : ℝ) ^ d * (1 / ν)) :=
        Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hvol_R'_pos) hinv_le
      _ = Real.logb 2 ((2 : ℝ) ^ d) + Real.logb 2 (1 / ν) :=
        Real.logb_mul (by positivity) (ne_of_gt (one_div_pos.mpr hν))
      _ = (d : ℝ) + Real.logb 2 (1 / ν) := by
        rw [← Real.rpow_natCast 2 d, Real.logb_rpow (by norm_num) (by norm_num)]
  have hr_ge :
      ⌊1 + (4 / gabberGalilAlpha) * ((d : ℝ) + Real.logb 2 (1 / Set.rectVolume R'))⌋₊ ≤ r := by
    refine Nat.floor_mono ?_
    have := gabberGalilAlpha_pos
    have hmul := mul_le_mul_of_nonneg_left
      (show (d : ℝ) + Real.logb 2 (1 / Set.rectVolume R') ≤ 2 * (d : ℝ) + Real.logb 2 (1 / ν) by
        linarith) (show 0 ≤ 4 / gabberGalilAlpha by positivity)
    linarith
  rcases (isVertexExpander_gabberGalilGraph k).walkSubseqSet_inter_nonempty hd
    gabberGalilAlpha_pos gabberGalilAlpha_lt_half (Set.isCombinatorialRectangle_univ_pi S')
    hvol_R'_pos hr_ge with ⟨w_vec, hw_walk, hw_R'⟩
  have hex_u : ∀ i : Fin d, ∃ v ∈ S i, emb v = w_vec i := fun i ↦ hw_R' i (Set.mem_univ i)
  let u : Fin d → V := fun i ↦ Classical.choose (hex_u i)
  have hu_emb : emb ∘ u = w_vec := funext fun i ↦ (Classical.choose_spec (hex_u i)).2
  exact ⟨u, fun i _ ↦ (Classical.choose_spec (hex_u i)).1,
    by simpa [Set.mem_preimage, hu_emb] using hw_walk⟩

/-- Upper bound on the cardinality of `SimpleGraph.rectangleHittingFinset V d ν`:
`#(rectangleHittingFinset V d ν) ≤ |V| * 2 ^ (rectangleHittingConst * (d + log₂(1 / ν)))`. -/
theorem card_rectangleHittingFinset_le (V : Type*) [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    {ν : ℝ} (hν : 0 < ν) :
    (#(rectangleHittingFinset V d ν) : ℝ) ≤
      (Fintype.card V : ℝ) *
        (2 : ℝ) ^ (rectangleHittingConst * ((d : ℝ) + Real.logb 2 (1 / ν))) := by
  classical
  unfold rectangleHittingFinset
  split_ifs with hcond
  · rcases hcond with ⟨hm, _, _, hν_le⟩
    set k := Nat.sqrt (Fintype.card V - 1) + 1
    have : NeZero k := ⟨by omega⟩
    set r := ⌊1 + (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν))⌋₊
    set emb := sqPadEmbedding V hm
    have hlog_nn : 0 ≤ Real.logb 2 (1 / ν) :=
      Real.logb_nonneg (by norm_num) (one_le_one_div hν hν_le)
    have hα_pos := gabberGalilAlpha_pos
    have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have harg_ge : ((1 : ℕ) : ℝ) ≤
        1 + (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν)) := by
      push_cast
      have : 0 ≤ (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν)) := by positivity
      linarith
    have hr_pos : 1 ≤ r := Nat.le_floor harg_ge
    have hr_le : (r : ℝ) ≤ 1 + (4 / gabberGalilAlpha) * (2 * (d : ℝ) + Real.logb 2 (1 / ν)) :=
      Nat.floor_le (by positivity)
    let embVec : (Fin d → V) → (Fin d → ZMod k × ZMod k) := fun u ↦ emb ∘ u
    have hembVec_inj : Function.Injective embVec := fun _ _ hEq ↦
      funext fun i ↦ emb.injective (congr_fun hEq i)
    set H_V : Set (Fin d → V) := embVec ⁻¹' ((gabberGalilGraph k).walkSubseqSet r d)
    have hcard_pre : H_V.ncard ≤ ((gabberGalilGraph k).walkSubseqSet r d).ncard := by
      rw [← Set.ncard_image_of_injective H_V hembVec_inj]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)
    have hwalk_le := ncard_walkSubseqSet_le (gabberGalilGraph k)
      (isVertexExpander_gabberGalilGraph k).1 hr_pos hd
    have hk_le_2m : Fintype.card (ZMod k × ZMod k) ≤ 2 * Fintype.card V := by
      simpa [Fintype.card_prod, ZMod.card k, sq] using (exists_sq_between_two_mul hm).2
    have hnat_bound : H_V.ncard ≤ Fintype.card V * 2 ^ (1 + 5 * r) := by
      calc
        H_V.ncard ≤ Fintype.card (ZMod k × ZMod k) * (2 * (8 + 1)) ^ r := hcard_pre.trans hwalk_le
        _ ≤ (2 * Fintype.card V) * (2 ^ 5) ^ r :=
          Nat.mul_le_mul hk_le_2m (Nat.pow_le_pow_left (by decide) r)
        _ = Fintype.card V * 2 ^ (1 + 5 * r) := by rw [← Nat.pow_mul, pow_add, pow_one]; ring
    have hexp_le : ((1 + 5 * r : ℕ) : ℝ) ≤
        rectangleHittingConst * ((d : ℝ) + Real.logb 2 (1 / ν)) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, rectangleHittingConst_def]
      rw [gabberGalilAlpha_def] at hr_le ⊢
      linarith
    rw [← Set.ncard_eq_toFinset_card']
    calc
      (H_V.ncard : ℝ) ≤ ((Fintype.card V * 2 ^ (1 + 5 * r) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_bound
      _ = (Fintype.card V : ℝ) * (2 : ℝ) ^ ((1 + 5 * r : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (Fintype.card V : ℝ) *
            (2 : ℝ) ^ (rectangleHittingConst * ((d : ℝ) + Real.logb 2 (1 / ν))) := by
        gcongr; norm_num
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity

/-- Existence of a universal constant `C > 0` such that for every nonempty finite alphabet `V`,
dimension `d ≥ 1`, and volume threshold `ν > 0`, there is a finite hitting set of size at most
`|V| * 2 ^ (C * (d + log₂(1 / ν)))` for all combinatorial rectangles in `Fin d → V` of volume at
least `ν`. -/
theorem exists_rectangle_hittingSet :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type*) [Fintype V] [Nonempty V] (d : ℕ), 1 ≤ d →
        ∀ ν : ℝ, 0 < ν →
          ∃ HS : Finset (Fin d → V),
            (#HS : ℝ) ≤ (Fintype.card V : ℝ) * (2 : ℝ) ^ (C * ((d : ℝ) + Real.logb 2 (1 / ν))) ∧
              Set.IsHittingSet
                {R : Set (Fin d → V) | Set.IsCombinatorialRectangle R ∧ ν ≤ Set.rectVolume R}
                (HS : Set (Fin d → V)) :=
  ⟨rectangleHittingConst, rectangleHittingConst_pos, fun V _ _ d hd ν hν ↦
    ⟨rectangleHittingFinset V d ν, card_rectangleHittingFinset_le V hd hν,
      isHittingSet_rectangleHittingFinset V hd hν⟩⟩

/-- Concrete positive witness: on `ZMod 5 × ZMod 5` (25 vertices), `gabberGalilGraph 5` is an
`(8, 799 / 160000)`-vertex expander. -/
theorem isVertexExpander_gabberGalilGraph_five :
    (gabberGalilGraph 5).IsVertexExpander 8 gabberGalilAlpha :=
  isVertexExpander_gabberGalilGraph 5

/-- Concrete negative witness: the edgeless graph `⊥` on `Fin 2` fails `IsVertexExpander Δ α` for
every degree bound `Δ` and every positive expansion parameter `α > 0`. -/
theorem not_isVertexExpander_bot_fin_two (Δ : ℕ) {α : ℝ} (hα : 0 < α) :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsVertexExpander Δ α := by
  intro hG
  have hexp := hG.2 ({0} : Set (Fin 2))
  have hA : ({0} : Set (Fin 2)).ncard = 1 := Set.ncard_singleton 0
  have hcompl : (({0} : Set (Fin 2))ᶜ).ncard = 1 := by
    have hsum := ncard_compl_eq ({0} : Set (Fin 2))
    rw [hA, Fintype.card_fin] at hsum; omega
  have hbnd : ((⋃ u ∈ ({0} : Set (Fin 2)), (⊥ : SimpleGraph (Fin 2)).neighborSet u) \
      ({0} : Set (Fin 2))) = ∅ := by ext; simp
  rw [hA, hcompl, hbnd, Set.ncard_empty, Fintype.card_fin] at hexp
  norm_num at hexp; linarith

end GabberGalilHittingSet

end SimpleGraph
