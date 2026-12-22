module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Partition.Equitabilise
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Order.Partition.Finpartition

/-!
# One-Sided Regularity Partitions

This module formalizes Conlon and Fox's quantitative one-sided regularity lemma for finite simple
graphs (Conlon & Fox, *Bounds for graph regularity and removal lemmas*, *Geom. Funct. Anal.* 22
(2012), 1191–1256, Lemma 8.1) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the strict-interval regularity predicate `SimpleGraph.IsEpsRegular` and
its equivalence with Mathlib's centered `SimpleGraph.IsUniform`.

For every `0 < ε < 1 / 2` and every finite simple graph `G` on `V`, there exists an equipartition
`P` of `V` into fewer than `exp (ε ^ (-C))` parts (with explicit constant `C = 60`) such that for
each part `X ∈ P.parts`, there exists a second partition `Q` of `V` into at most `C / ε` parts
(depending on `X`, not necessarily equitable) such that `(X, Y)` is `ε`-regular for every
`Y ∈ Q.parts`.

## Main declarations

- `SimpleGraph.IsEpsRegular`: strict-interval `ε`-regularity of a pair `(X, Y)` of vertex finsets,
  with unfolding lemmas `SimpleGraph.isEpsRegular_def`, `SimpleGraph.isEpsRegular_iff`, projection
  and monotonicity API (`nonempty_left`, `nonempty_right`, `pos`, `symm`, `mono`), singleton case
  `SimpleGraph.isEpsRegular_singleton`, equivalence with `SimpleGraph.IsUniform`
  (`SimpleGraph.isEpsRegular_of_isUniform`, `SimpleGraph.isUniform_of_isEpsRegular`), and concrete
  witnesses on `Fin 2` and `Fin 4`.
- `SimpleGraph.conlonFoxConst`: explicit exponent constant `60` (`conlonFoxConst_pos`).
- `SimpleGraph.conlonFox_oneSided_regularity`: quantitative one-sided regularity lemma with
  explicit constant `SimpleGraph.conlonFoxConst`.
- `SimpleGraph.exists_conlonFox_oneSided_regularity_bound`: universe-polymorphic existential
  statement of Conlon–Fox one-sided regularity.

## References

- D. Conlon and J. Fox, *Bounds for graph regularity and removal lemmas*, Geom. Funct. Anal. **22**
  (2012), 1191–1256, Lemma 8.1.
* Ema Skottova, Raphael Steiner, *Critical edge sets in vertex-critical graphs*,
  arXiv:2508.08703 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Finpartition

namespace SimpleGraph

/-! ### 1. Strict-Interval `ε`-Regularity -/

section IsEpsRegular

variable {V : Type*}

/-- A pair `(X, Y)` of vertex finsets in `G` is `ε`-regular in the strict-interval sense if `X`
and `Y` are nonempty and there exists `α : ℝ` such that every `A ⊆ X`, `B ⊆ Y` with `|A| ≥ ε |X|`
and `|B| ≥ ε |Y|` satisfies `α < d(A, B) < α + ε`. -/
def IsEpsRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (X Y : Finset V) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ ∃ α : ℝ, ∀ A ⊆ X, ∀ B ⊆ Y,
    ε * (#X : ℝ) ≤ #A → ε * (#Y : ℝ) ≤ #B →
    α < (G.edgeDensity A B : ℝ) ∧ (G.edgeDensity A B : ℝ) < α + ε

/-- Definitional unfolding of `SimpleGraph.IsEpsRegular`. -/
theorem isEpsRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (X Y : Finset V) :
    G.IsEpsRegular ε X Y = (X.Nonempty ∧ Y.Nonempty ∧ ∃ α : ℝ, ∀ A ⊆ X, ∀ B ⊆ Y,
      ε * (#X : ℝ) ≤ #A → ε * (#Y : ℝ) ≤ #B →
      α < (G.edgeDensity A B : ℝ) ∧ (G.edgeDensity A B : ℝ) < α + ε) :=
  rfl

/-- Characterization of `SimpleGraph.IsEpsRegular`. -/
@[simp, grind =]
theorem isEpsRegular_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (X Y : Finset V) :
    G.IsEpsRegular ε X Y ↔ X.Nonempty ∧ Y.Nonempty ∧ ∃ α : ℝ, ∀ A ⊆ X, ∀ B ⊆ Y,
      ε * (#X : ℝ) ≤ #A → ε * (#Y : ℝ) ≤ #B →
      α < (G.edgeDensity A B : ℝ) ∧ (G.edgeDensity A B : ℝ) < α + ε :=
  Iff.rfl

/-- The left set of an `ε`-regular pair is nonempty. -/
theorem IsEpsRegular.nonempty_left {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (h : G.IsEpsRegular ε X Y) : X.Nonempty :=
  h.1

/-- The right set of an `ε`-regular pair is nonempty. -/
theorem IsEpsRegular.nonempty_right {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (h : G.IsEpsRegular ε X Y) : Y.Nonempty :=
  h.2.1

/-- Strict-interval `ε`-regularity requires `0 < ε`. -/
theorem IsEpsRegular.pos {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (h : G.IsEpsRegular ε X Y) : 0 < ε := by
  by_contra! hε
  obtain ⟨-, -, α, hα⟩ := h
  have hX : ε * (#X : ℝ) ≤ (#X : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ #X from Nat.cast_nonneg _]
  have hY : ε * (#Y : ℝ) ≤ (#Y : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ #Y from Nat.cast_nonneg _]
  obtain ⟨h1, h2⟩ := hα X Subset.rfl Y Subset.rfl hX hY
  linarith

/-- Strict-interval `ε`-regularity is symmetric in the two vertex sets. -/
theorem IsEpsRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (h : G.IsEpsRegular ε X Y) : G.IsEpsRegular ε Y X := by
  obtain ⟨hX, hY, α, hα⟩ := h
  refine ⟨hY, hX, α, fun B hBY A hAX hB hA ↦ ?_⟩
  rw [G.edgeDensity_comm B A]
  exact hα A hAX B hBY hA hB

/-- Increasing the parameter `ε` preserves `SimpleGraph.IsEpsRegular`. -/
theorem IsEpsRegular.mono {G : SimpleGraph V} [DecidableRel G.Adj] {ε₁ ε₂ : ℝ}
    {X Y : Finset V} (hε : ε₁ ≤ ε₂) (h : G.IsEpsRegular ε₁ X Y) : G.IsEpsRegular ε₂ X Y := by
  obtain ⟨hX, hY, α, hα⟩ := h
  refine ⟨hX, hY, α, fun A hAX B hBY hA hB ↦ ?_⟩
  have hA₁ : ε₁ * (#X : ℝ) ≤ #A := le_trans (by gcongr) hA
  have hB₁ : ε₁ * (#Y : ℝ) ≤ #B := le_trans (by gcongr) hB
  obtain ⟨h1, h2⟩ := hα A hAX B hBY hA₁ hB₁
  exact ⟨h1, h2.trans_le (by linarith)⟩

/-- Any pair of singleton vertex sets is `ε`-regular whenever `0 < ε`. -/
theorem isEpsRegular_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ}
    (hε : 0 < ε) (a b : V) : G.IsEpsRegular ε {a} {b} := by
  refine ⟨singleton_nonempty a, singleton_nonempty b,
    (G.edgeDensity {a} {b} : ℝ) - ε / 2, fun A hA B hB hAc hBc ↦ ?_⟩
  rw [card_singleton, Nat.cast_one, mul_one] at hAc hBc
  obtain rfl | rfl := subset_singleton_iff.mp hA
  · exfalso; simp only [card_empty, Nat.cast_zero] at hAc; linarith
  obtain rfl | rfl := subset_singleton_iff.mp hB
  · exfalso; simp only [card_empty, Nat.cast_zero] at hBc; linarith
  constructor <;> linarith

/-- Centered `(ε / 2)`-uniformity on nonempty sets implies strict-interval `ε`-regularity. -/
theorem isEpsRegular_of_isUniform {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) (hε : 0 < ε)
    (hU : G.IsUniform (ε / 2 : ℝ) X Y) : G.IsEpsRegular ε X Y := by
  refine ⟨hX, hY, (G.edgeDensity X Y : ℝ) - ε / 2, fun A hAX B hBY hA hB ↦ ?_⟩
  have hhalf : ε / 2 ≤ ε := (half_lt_self hε).le
  have hA' : (#X : ℝ) * (ε / 2) ≤ #A := by
    nlinarith [hhalf, show (0 : ℝ) ≤ #X from Nat.cast_nonneg _]
  have hB' : (#Y : ℝ) * (ε / 2) ≤ #B := by
    nlinarith [hhalf, show (0 : ℝ) ≤ #Y from Nat.cast_nonneg _]
  have hdiff := abs_sub_lt_iff.mp (hU hAX hBY hA' hB')
  constructor <;> linarith

/-- For `ε ≤ 1`, strict-interval `ε`-regularity implies centered `ε`-uniformity. -/
theorem isUniform_of_isEpsRegular {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {X Y : Finset V} (hε : ε ≤ 1) (h : G.IsEpsRegular ε X Y) : G.IsUniform ε X Y := by
  obtain ⟨-, -, α, hα⟩ := h
  have hX : ε * (#X : ℝ) ≤ #X := by nlinarith [show (0 : ℝ) ≤ #X from Nat.cast_nonneg _]
  have hY : ε * (#Y : ℝ) ≤ #Y := by nlinarith [show (0 : ℝ) ≤ #Y from Nat.cast_nonneg _]
  obtain ⟨hXY₁, hXY₂⟩ := hα X Subset.rfl Y Subset.rfl hX hY
  intro A hAX B hBY hA hB
  obtain ⟨hAB₁, hAB₂⟩ := hα A hAX B hBY (by linarith) (by linarith)
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- Positive witness: in `K₂` (`⊤ : SimpleGraph (Fin 2)`), `{0}` and `{1}` are `(1 / 2)`-regular.
-/
theorem isEpsRegular_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsEpsRegular (1 / 2) {0} {1} :=
  isEpsRegular_singleton (⊤ : SimpleGraph (Fin 2)) (by norm_num) 0 1

/-- Negative witness: the unbalanced split bipartite graph on `Fin 4` with vertex `0` adjacent to
`{2, 3}` and vertex `1` isolated is not `(1 / 3)`-regular on `({0, 1}, {2, 3})`. -/
theorem not_isEpsRegular_splitBipartite_fin_four :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3))
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun u h ↦ by rcases h with ⟨h0, h2 | h3⟩ | ⟨h0, h2 | h3⟩ <;> omega⟩ }
    ∀ [DecidableRel G.Adj], ¬ G.IsEpsRegular (1 / 3) {0, 1} {2, 3} := by
  intro G _ hreg
  obtain ⟨-, -, α, hα⟩ := hreg
  have hd1 : G.edgeDensity {0} {2, 3} = 1 := by
    rw [edgeDensity_def]
    have hinter : G.interedges {0} {2, 3} = ({0} : Finset (Fin 4)) ×ˢ {2, 3} := by
      ext ⟨x, y⟩
      simp only [mem_interedges_iff, mem_product, mem_singleton, mem_insert]
      refine ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, ?_⟩⟩
      subst hx; rcases hy with rfl | rfl <;> simp [G]
    rw [hinter, card_product]; norm_num
  have hd0 : G.edgeDensity {1} {2, 3} = 0 := by
    rw [edgeDensity_def]
    have hinter : G.interedges {1} {2, 3} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      rw [mem_interedges_iff, mem_singleton] at hxy
      rcases hxy with ⟨rfl, hy, hadj⟩
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [G] at hadj
    rw [hinter, card_empty]; norm_num
  have h1 := hα {0} (by decide) {2, 3} Subset.rfl (by norm_num) (by norm_num)
  have h0 := hα {1} (by decide) {2, 3} Subset.rfl (by norm_num) (by norm_num)
  rw [hd1, Rat.cast_one] at h1
  rw [hd0, Rat.cast_zero] at h0
  linarith

end IsEpsRegular

/-! ### 2. Single-Sided Energy and Refinement Defect -/

section DensityHelpers

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_edgeDensity_singleton_eq (A B : Finset V) :
    ∑ y ∈ B, (G.edgeDensity {y} A : ℝ) = #B * (G.edgeDensity A B : ℝ) := by
  classical
  have hB : B.biUnion (fun y ↦ ({y} : Finset V)) = B := by ext; simp
  have hdisj : (B : Set V).PairwiseDisjoint (fun y ↦ ({y} : Finset V)) :=
    fun _ _ _ _ h ↦ disjoint_singleton.mpr h
  have hinter : ∑ y ∈ B, (#(G.interedges {y} A) : ℝ) = #(G.interedges B A) := by
    exact_mod_cast (G.card_interedges_biUnion_left B A (fun y ↦ {y}) hdisj).symm.trans
      (by rw [hB])
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hA_ne : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have h1 (y : V) : (#A : ℝ) * (G.edgeDensity {y} A : ℝ) = #(G.interedges {y} A) := by
    simpa only [card_singleton, Nat.cast_one, one_mul] using
      G.card_mul_card_mul_edgeDensity_real {y} A
  rw [G.edgeDensity_comm A B]
  apply mul_left_cancel₀ hA_ne
  calc (#A : ℝ) * ∑ y ∈ B, (G.edgeDensity {y} A : ℝ)
      = ∑ y ∈ B, (#A : ℝ) * (G.edgeDensity {y} A : ℝ) := mul_sum _ _ _
    _ = ∑ y ∈ B, (#(G.interedges {y} A) : ℝ) := sum_congr rfl fun y _ ↦ h1 y
    _ = #(G.interedges B A) := hinter
    _ = (#B * #A : ℝ) * (G.edgeDensity B A : ℝ) :=
      (G.card_mul_card_mul_edgeDensity_real B A).symm
    _ = (#A : ℝ) * (#B * (G.edgeDensity B A : ℝ)) := by ring

private lemma card_interedges_sdiff_add [DecidableEq V] {A A' B : Finset V} (hA : A ⊆ A') :
    #(G.interedges A' B) = #(G.interedges A B) + #(G.interedges (A' \ A) B) := by
  have hunion : G.interedges A' B = G.interedges A B ∪ G.interedges (A' \ A) B := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hx, hy, hadj⟩
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hy, hadj⟩
      · exact Or.inr ⟨⟨hx, hxA⟩, hy, hadj⟩
    · rintro (⟨hx, hy, hadj⟩ | ⟨⟨hx, _⟩, hy, hadj⟩)
      · exact ⟨hA hx, hy, hadj⟩
      · exact ⟨hx, hy, hadj⟩
  rw [hunion, card_union_of_disjoint (G.interedges_disjoint_left disjoint_sdiff_self_right B)]

private lemma abs_edgeDensity_sub_left_le [DecidableEq V] {A A' B : Finset V}
    (hAA' : A ⊆ A') (hA : A.Nonempty) (hB : B.Nonempty) :
    |(G.edgeDensity A' B : ℝ) - (G.edgeDensity A B : ℝ)| ≤ (#(A' \ A) : ℝ) / #A' := by
  have hA' : A'.Nonempty := hA.mono hAA'
  have ha : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have ha' : (0 : ℝ) < #A' := Nat.cast_pos.mpr hA'.card_pos
  have hb : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hcard : (#A' : ℝ) = #A + #(A' \ A) := by
    have := card_sdiff_add_card_inter A' A
    rw [inter_eq_right.mpr hAA'] at this
    exact_mod_cast (by linarith : #A' = #A + #(A' \ A))
  have he : (#(G.interedges A' B) : ℝ) =
      #(G.interedges A B) + #(G.interedges (A' \ A) B) := by
    exact_mod_cast G.card_interedges_sdiff_add hAA'
  have hdA' : (G.edgeDensity A' B : ℝ) =
      (#(G.interedges A B) + #(G.interedges (A' \ A) B)) / (#A' * #B) := by
    have h := G.card_mul_card_mul_edgeDensity_real A' B
    rw [he] at h
    exact (eq_div_iff (mul_ne_zero ha'.ne' hb.ne')).mpr (by linarith)
  have hdA : (G.edgeDensity A B : ℝ) = #(G.interedges A B) / (#A * #B) :=
    (eq_div_iff (mul_ne_zero ha.ne' hb.ne')).mpr
      (by linarith [G.card_mul_card_mul_edgeDensity_real A B])
  have hdiff : (G.edgeDensity A' B : ℝ) - (G.edgeDensity A B : ℝ) =
      ((#A : ℝ) * #(G.interedges (A' \ A) B) - #(A' \ A) * #(G.interedges A B)) /
        (#A' * #A * #B) := by
    rw [hdA', hdA]; field_simp; rw [hcard]; ring
  have heA_le : (#(G.interedges A B) : ℝ) ≤ #A * #B := mod_cast G.card_interedges_le_mul A B
  have heR_le : (#(G.interedges (A' \ A) B) : ℝ) ≤ #(A' \ A) * #B :=
    mod_cast G.card_interedges_le_mul (A' \ A) B
  have hnum_le :
      |(#A : ℝ) * #(G.interedges (A' \ A) B) - #(A' \ A) * #(G.interedges A B)| ≤
        (#(A' \ A) : ℝ) * (#A * #B) := by
    rw [abs_le]
    constructor
    · nlinarith [show (0 : ℝ) ≤ #A * #(G.interedges (A' \ A) B) by positivity]
    · nlinarith [show (0 : ℝ) ≤ #(A' \ A) * #(G.interedges A B) by positivity]
  rw [hdiff, abs_div, abs_of_pos (mul_pos (mul_pos ha' ha) hb)]
  calc _ ≤ (#(A' \ A) : ℝ) * (#A * #B) / (#A' * #A * #B) := by gcongr
    _ = (#(A' \ A) : ℝ) / #A' := by field_simp

private lemma abs_edgeDensity_sub_right_le [DecidableEq V] {A B B' : Finset V}
    (hBB' : B ⊆ B') (hA : A.Nonempty) (hB : B.Nonempty) :
    |(G.edgeDensity A B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤ (#(B' \ B) : ℝ) / #B' := by
  rw [G.edgeDensity_comm A B', G.edgeDensity_comm A B]
  exact G.abs_edgeDensity_sub_left_le hBB' hB hA

private noncomputable def bucketIdx (M : ℕ) (hM : 0 < M) (X : Finset V) (y : V) : Fin M :=
  ⟨min ⌊(G.edgeDensity {y} X : ℝ) * M⌋₊ (M - 1), by omega⟩

private lemma bucketIdx_bounds {M : ℕ} (hM : 0 < M) (X : Finset V) (y : V) :
    ((bucketIdx G M hM X y).val : ℝ) / M ≤ (G.edgeDensity {y} X : ℝ) ∧
      (G.edgeDensity {y} X : ℝ) ≤ (((bucketIdx G M hM X y).val : ℝ) + 1) / M := by
  set d : ℝ := (G.edgeDensity {y} X : ℝ)
  have hd0 : 0 ≤ d := Rat.cast_nonneg.mpr (G.edgeDensity_nonneg _ _)
  have hd1 : d ≤ 1 := by dsimp [d]; exact_mod_cast G.edgeDensity_le_one {y} X
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hprod0 : 0 ≤ d * M := mul_nonneg hd0 hM_pos.le
  have hprodM : d * M ≤ M := mul_le_of_le_one_left hM_pos.le hd1
  rw [div_le_iff₀ hM_pos, le_div_iff₀ hM_pos]
  simp only [bucketIdx]
  by_cases hk : ⌊d * M⌋₊ < M - 1
  · rw [min_eq_left hk.le]
    exact ⟨Nat.floor_le hprod0, (Nat.lt_floor_add_one (d * M)).le⟩
  · rw [min_eq_right (not_lt.mp hk)]
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
    have hle : ((M - 1 : ℕ) : ℝ) ≤ d * M :=
      (Nat.cast_le.mpr (not_lt.mp hk)).trans (Nat.floor_le hprod0)
    exact ⟨hle, by linarith⟩

end DensityHelpers

section OneSidedEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def oneSidedEnergy (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ y : V, ∑ X ∈ P.parts, (#X / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} X : ℝ) ^ 2

private lemma oneSidedEnergy_nonneg (P : Finpartition (univ : Finset V)) :
    0 ≤ G.oneSidedEnergy P :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity

private lemma oneSidedEnergy_le_one (P : Finpartition (univ : Finset V)) :
    G.oneSidedEnergy P ≤ 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [oneSidedEnergy]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h_row (y : V) :
      ∑ X ∈ P.parts, (#X / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} X : ℝ) ^ 2 ≤
        1 / (Fintype.card V : ℝ) := by
    calc _ ≤ ∑ X ∈ P.parts, (#X / (Fintype.card V : ℝ) ^ 2) * 1 := by
          gcongr with X _
          exact pow_le_one₀ (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg _ _))
            (by exact_mod_cast G.edgeDensity_le_one {y} X)
      _ = (∑ X ∈ P.parts, (#X : ℝ)) / (Fintype.card V : ℝ) ^ 2 := by
          simp_rw [mul_one, ← sum_div]
      _ = (Fintype.card V : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
          rw [← Nat.cast_sum, P.sum_card_parts, card_univ]
      _ = 1 / (Fintype.card V : ℝ) := by field_simp
  calc G.oneSidedEnergy P
      ≤ ∑ _y : V, (1 / (Fintype.card V : ℝ)) := sum_le_sum fun y _ ↦ h_row y
    _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

private lemma sum_edgeDensity_fiber {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) (y : V) :
    ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} B.val : ℝ) *
        G.edgeDensity {y} (refinementParent h B).val =
      ∑ A : P.parts, (#A.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} A.val : ℝ) ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ (refinementParent h)]
  refine sum_congr rfl fun A _ ↦ ?_
  have hinter :
      ∑ B with refinementParent h B = A, (#(G.interedges {y} B.val) : ℝ) =
        #(G.interedges {y} A.val) := by
    have hdisj := Q.pairwiseDisjoint_subtype_val (Set.univ : Set Q.parts)
    exact_mod_cast (G.card_interedges_biUnion_right {y} _ Subtype.val
      (fun a _ b _ hab ↦ hdisj (Set.mem_univ a) (Set.mem_univ b) hab)).symm.trans
      (by rw [biUnion_filter_refinementParent_eq h A])
  calc
    ∑ B with refinementParent h B = A,
        (#B.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} B.val : ℝ) *
          G.edgeDensity {y} (refinementParent h B).val
        = (∑ B with refinementParent h B = A, (#(G.interedges {y} B.val) : ℝ)) *
            ((G.edgeDensity {y} A.val : ℝ) / (Fintype.card V : ℝ) ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun B hB ↦ ?_
          have hcard := G.card_mul_card_mul_edgeDensity_real {y} B.val
          simp only [card_singleton, Nat.cast_one, one_mul] at hcard
          rw [(mem_filter.mp hB).2, ← hcard]; ring
    _ = (#A.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} A.val : ℝ) ^ 2 := by
          rw [hinter]
          have hcard := G.card_mul_card_mul_edgeDensity_real {y} A.val
          simp only [card_singleton, Nat.cast_one, one_mul] at hcard
          rw [← hcard]; ring

private lemma sum_edgeDensity_parent_sq {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) (y : V) :
    ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) *
        (G.edgeDensity {y} (refinementParent h B).val : ℝ) ^ 2 =
      ∑ A : P.parts, (#A.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} A.val : ℝ) ^ 2 := by
  rw [← Finset.sum_fiberwise Finset.univ (refinementParent h)]
  refine sum_congr rfl fun A _ ↦ ?_
  calc
    ∑ B with refinementParent h B = A,
        (#B.val / (Fintype.card V : ℝ) ^ 2) *
          (G.edgeDensity {y} (refinementParent h B).val : ℝ) ^ 2
        = (∑ B with refinementParent h B = A, (#B.val : ℝ)) *
            ((G.edgeDensity {y} A.val : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun B hB ↦ ?_
          rw [(mem_filter.mp hB).2]; ring
    _ = (#A.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} A.val : ℝ) ^ 2 := by
          rw [← Nat.cast_sum, sum_card_filter_refinementParent_eq h A]; ring

private lemma oneSidedEnergy_defect_sq {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) :
    ∑ y : V, ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) *
        ((G.edgeDensity {y} B.val : ℝ) -
          G.edgeDensity {y} (refinementParent h B).val) ^ 2 =
      G.oneSidedEnergy Q - G.oneSidedEnergy P := by
  have hrow (y : V) :
      ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) *
          ((G.edgeDensity {y} B.val : ℝ) -
            G.edgeDensity {y} (refinementParent h B).val) ^ 2 =
        (∑ B ∈ Q.parts, (#B / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} B : ℝ) ^ 2) -
        (∑ A ∈ P.parts, (#A / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} A : ℝ) ^ 2) := by
    have hexp :
        ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) *
            ((G.edgeDensity {y} B.val : ℝ) -
              G.edgeDensity {y} (refinementParent h B).val) ^ 2 =
          (∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) * (G.edgeDensity {y} B.val : ℝ) ^ 2) -
            2 * ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) *
              (G.edgeDensity {y} B.val : ℝ) * G.edgeDensity {y} (refinementParent h B).val +
            ∑ B : Q.parts, (#B.val / (Fintype.card V : ℝ) ^ 2) *
              (G.edgeDensity {y} (refinementParent h B).val : ℝ) ^ 2 := by
      simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, sum_edgeDensity_fiber G h y, sum_edgeDensity_parent_sq G h y,
      ← sum_coe_sort Q.parts, ← sum_coe_sort P.parts]
    ring
  simp_rw [hrow, sum_sub_distrib]; rfl

private lemma oneSidedEnergy_mono_of_refines {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) :
    G.oneSidedEnergy P ≤ G.oneSidedEnergy Q := by
  rw [← sub_nonneg, ← G.oneSidedEnergy_defect_sq h]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity

private lemma oneSidedEnergy_inf_sub_le (P' Q : Finpartition (univ : Finset V)) :
    G.oneSidedEnergy (P' ⊓ Q) - G.oneSidedEnergy Q ≤
      (#{x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x} : ℝ) / Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [oneSidedEnergy]
  set R := P' ⊓ Q
  have hRQ : R ≤ Q := inf_le_right
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  classical
  let badR : Finset (Finset V) := R.parts.filter (fun Z ↦ ∀ x ∈ Z, ¬ Q.part x ⊆ P'.part x)
  have hdiff_le (y : V) (Z : R.parts) :
      ((G.edgeDensity {y} Z.val : ℝ) -
          G.edgeDensity {y} (refinementParent hRQ Z).val) ^ 2 ≤
        if Z.val ∈ badR then 1 else 0 := by
    by_cases hZ : Z.val = (refinementParent hRQ Z).val
    · rw [hZ, sub_self, sq, mul_zero]; split_ifs <;> norm_num
    · have hmem : Z.val ∈ badR := by
        refine mem_filter.mpr ⟨Z.property, fun x hxZ hsub ↦ hZ ?_⟩
        rw [← R.part_eq_of_mem Z.property hxZ, part_inf, inter_eq_right.mpr hsub,
          part_eq_refinementParent hRQ Z hxZ]
      rw [ite_eq_left hmem, ← sq_abs]
      have h0Z : (0 : ℝ) ≤ G.edgeDensity {y} Z.val := by exact_mod_cast G.edgeDensity_nonneg _ _
      have h1Z : (G.edgeDensity {y} Z.val : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one _ _
      have h0P : (0 : ℝ) ≤ G.edgeDensity {y} (refinementParent hRQ Z).val := by
        exact_mod_cast G.edgeDensity_nonneg _ _
      have h1P : (G.edgeDensity {y} (refinementParent hRQ Z).val : ℝ) ≤ 1 := by
        exact_mod_cast G.edgeDensity_le_one _ _
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hsub_univ : badR.biUnion id ⊆ {x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x} := by
    intro x hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hZ).2 x hxZ⟩
  have hcard_bad :
      ∑ Z : R.parts, (if Z.val ∈ badR then (#Z.val : ℝ) else 0) ≤
        #{x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x} := by
    have hdisj : (badR : Set (Finset V)).PairwiseDisjoint id :=
      fun _ hA _ hB hAB ↦ R.disjoint (mem_filter.mp hA).1 (mem_filter.mp hB).1 hAB
    calc ∑ Z : R.parts, (if Z.val ∈ badR then (#Z.val : ℝ) else 0)
        = ∑ Z ∈ R.parts, (if Z ∈ badR then (#Z : ℝ) else 0) :=
          sum_coe_sort R.parts (fun Z ↦ if Z ∈ badR then (#Z : ℝ) else 0)
      _ = ∑ Z ∈ R.parts with Z ∈ badR, (#Z : ℝ) := (sum_filter _ _).symm
      _ = ∑ Z ∈ badR, (#Z : ℝ) := by
          congr 1; ext Z
          simp only [mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_filter.mp h).1, h⟩⟩
      _ = (#(badR.biUnion id) : ℝ) := by exact_mod_cast (card_biUnion hdisj).symm
      _ ≤ #{x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x} :=
          Nat.cast_le.mpr (card_le_card hsub_univ)
  rw [← G.oneSidedEnergy_defect_sq hRQ]
  calc
    ∑ y : V, ∑ Z : R.parts, (#Z.val / (Fintype.card V : ℝ) ^ 2) *
        ((G.edgeDensity {y} Z.val : ℝ) - G.edgeDensity {y} (refinementParent hRQ Z).val) ^ 2
        ≤ ∑ _y : V, ∑ Z : R.parts, (#Z.val / (Fintype.card V : ℝ) ^ 2) *
            (if Z.val ∈ badR then (1 : ℝ) else 0) := by
          gcongr with y _ Z _; exact hdiff_le y Z
    _ = ((Fintype.card V : ℝ) * ∑ Z : R.parts, if Z.val ∈ badR then (#Z.val : ℝ) else 0) /
          (Fintype.card V : ℝ) ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_sum, mul_sum, sum_div]
          refine sum_congr rfl fun Z _ ↦ ?_
          split_ifs <;> ring
    _ ≤ ((Fintype.card V : ℝ) *
          #{x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x}) / (Fintype.card V : ℝ) ^ 2 := by
          gcongr
    _ = _ := by field_simp

end OneSidedEnergy

/-! ### 3. Good Parts and Density Bucketing Partition -/

section Bucketing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A vertex subset `X` is `(ε, γ)`-good if every large subset `A ⊆ X` (`|A| ≥ (ε / 2) |X|`) and
every `B ⊆ V` (`|B| ≥ γ |V|`) satisfy `|d(A, B) - d(X, B)| ≤ ε / 8`. -/
private def IsGoodPart (ε γ : ℝ) (X : Finset V) : Prop :=
  ∀ A ⊆ X, ∀ B : Finset V,
    (ε / 2) * (#X : ℝ) ≤ #A → γ * (Fintype.card V : ℝ) ≤ #B →
    |(G.edgeDensity A B : ℝ) - (G.edgeDensity X B : ℝ)| ≤ ε / 8

private lemma isEpsRegular_of_isGoodPart_extension {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {X X' : Finset V} (hX : X.Nonempty) (hXX' : X ⊆ X')
    (hgrow : (#(X' \ X) : ℝ) ≤ (ε ^ 2 / 16) * #X')
    (hgood : G.IsGoodPart ε (ε ^ 5 / 1000) X) :
    ∃ Q : Finpartition (univ : Finset V),
      (#Q.parts : ℝ) ≤ 60 / ε ∧ ∀ Y ∈ Q.parts, G.IsEpsRegular ε X' Y := by
  have : Nonempty V := ⟨hX.choose⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set M : ℕ := Nat.ceil (8 / ε)
  have hM_ge : 8 / ε ≤ M := Nat.le_ceil (8 / ε)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_lt : (M : ℝ) < 8 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_le9 : (M : ℝ) ≤ 9 / ε := by
    have h1 : (1 : ℝ) < 1 / ε := one_lt_one_div hε₀ (by linarith)
    have h9 : 8 / ε + 1 / ε = 9 / ε := by ring
    linarith
  have hM_inv : 1 / (M : ℝ) ≤ ε / 8 := by
    rw [div_le_div_iff₀ hM_real_pos (by norm_num)]
    have := (div_le_iff₀ hε₀).mp hM_ge
    linarith
  set idx : V → Fin M := bucketIdx G M hM_pos X
  let B : Fin M → Finset V := fun j ↦ univ.filter (fun y ↦ idx y = j)
  have hsum_B : ∑ j : Fin M, #(B j) = Fintype.card V := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := idx) (s := (univ : Finset V))
      (t := (univ : Finset (Fin M))) (fun y _ ↦ mem_univ (idx y))).symm
  obtain ⟨jmax, -, hjmax⟩ := Finset.exists_max_image (univ : Finset (Fin M)) (fun j ↦ #(B j))
    ⟨⟨0, hM_pos⟩, mem_univ _⟩
  have hn_le_M : Fintype.card V ≤ M * #(B jmax) := by
    calc Fintype.card V = ∑ j : Fin M, #(B j) := hsum_B.symm
      _ ≤ ∑ _j : Fin M, #(B jmax) := sum_le_sum fun j _ ↦ hjmax j (mem_univ j)
      _ = M * #(B jmax) := by rw [sum_const, card_fin, smul_eq_mul]
  set θ : ℝ := ε ^ 4 / 1000
  set γ : ℝ := ε ^ 5 / 1000
  have hMθ_lt : (M : ℝ) * θ < 1 := by
    calc (M : ℝ) * θ ≤ (9 / ε) * (ε ^ 4 / 1000) := by gcongr
      _ = 9 * ε ^ 3 / 1000 := by field_simp
      _ < 9 * (1 / 2 : ℝ) ^ 3 / 1000 := by gcongr
      _ < 1 := by norm_num
  have hM2θ_le : (M : ℝ) ^ 2 * θ ≤ ε ^ 2 / 10 := by
    calc (M : ℝ) ^ 2 * θ ≤ (9 / ε) ^ 2 * (ε ^ 4 / 1000) := by gcongr
      _ = 81 / 1000 * ε ^ 2 := by field_simp; norm_num
      _ ≤ ε ^ 2 / 10 := by nlinarith [sq_nonneg ε]
  have hjmax_big : θ * Fintype.card V ≤ #(B jmax) := by
    have h1 : (M : ℝ) * (θ * Fintype.card V) ≤ Fintype.card V := by
      nlinarith [show 0 ≤ (Fintype.card V : ℝ) from hn_pos.le]
    have h2 : (Fintype.card V : ℝ) ≤ (M : ℝ) * #(B jmax) := by exact_mod_cast hn_le_M
    nlinarith
  let cls : V → Fin M := fun y ↦ if (#(B (idx y)) : ℝ) < θ * Fintype.card V then jmax else idx y
  let fiber : Fin M → Finset V := fun j ↦ univ.filter (fun y ↦ cls y = j)
  let Qparts : Finset (Finset V) := (univ : Finset (Fin M)).image fiber
  have hQ_supIndep : Qparts.SupIndep id := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro S hS T hT hST
    obtain ⟨j₁, -, rfl⟩ := mem_image.mp (mem_coe.mp hS)
    obtain ⟨j₂, -, rfl⟩ := mem_image.mp (mem_coe.mp hT)
    dsimp [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hST (by rw [← (mem_filter.mp hy₁).2, ← (mem_filter.mp hy₂).2])
  have hQ_sup : Qparts.sup id = univ := by
    ext y
    simp only [mem_sup, id, mem_univ, iff_true]
    exact ⟨fiber (cls y), mem_image_of_mem fiber (mem_univ _), mem_filter.mpr ⟨mem_univ y, rfl⟩⟩
  let Q : Finpartition (univ : Finset V) := Finpartition.ofErase Qparts hQ_supIndep hQ_sup
  refine ⟨Q, ?_, fun Y hY ↦ ?_⟩
  · have hQ_le : #Q.parts ≤ M := by
      calc #Q.parts = #(Qparts.erase ∅) := by rw [ofErase_parts, bot_eq_empty]
        _ ≤ #Qparts := card_erase_le
        _ ≤ #(univ : Finset (Fin M)) := card_image_le
        _ = M := card_fin M
    calc (#Q.parts : ℝ) ≤ M := Nat.cast_le.mpr hQ_le
      _ ≤ 9 / ε := hM_le9
      _ ≤ 60 / ε := by gcongr; norm_num
  · have hY_ne : Y.Nonempty := Q.nonempty_of_mem_parts hY
    have hY_mem : Y ∈ Qparts := by rw [ofErase_parts, bot_eq_empty] at hY; exact (mem_erase.mp hY).2
    obtain ⟨j, -, rfl⟩ := mem_image.mp hY_mem
    have hj_big : θ * Fintype.card V ≤ #(fiber j) := by
      by_cases hj : j = jmax
      · rw [hj]
        refine hjmax_big.trans (Nat.cast_le.mpr (card_le_card fun y hy ↦ ?_))
        refine mem_filter.mpr ⟨mem_univ y, ?_⟩
        dsimp [cls]
        rw [(mem_filter.mp hy).2, ite_eq_right (not_lt.mpr hjmax_big)]
      · obtain ⟨y₀, hy₀⟩ := hY_ne
        have hy₀_cls : cls y₀ = j := (mem_filter.mp hy₀).2
        have hnot_tiny : ¬ (#(B (idx y₀)) : ℝ) < θ * Fintype.card V := fun hlt ↦ by
          dsimp [cls] at hy₀_cls; rw [ite_eq_left hlt] at hy₀_cls; exact hj hy₀_cls.symm
        have hidx_eq : idx y₀ = j := by
          dsimp [cls] at hy₀_cls; rwa [ite_eq_right hnot_tiny] at hy₀_cls
        refine (not_lt.mp (hidx_eq ▸ hnot_tiny)).trans
          (Nat.cast_le.mpr (card_le_card fun y hy ↦ ?_))
        refine mem_filter.mpr ⟨mem_univ y, ?_⟩
        dsimp [cls]
        rw [(mem_filter.mp hy).2, ite_eq_right (hidx_eq ▸ hnot_tiny)]
    have hYsdiff : (#(fiber j \ B j) : ℝ) ≤ (ε ^ 2 / 10) * #(fiber j) := by
      by_cases hj : j = jmax
      · rw [hj]
        let tinyIdx : Finset (Fin M) := univ.filter (fun k ↦ (#(B k) : ℝ) < θ * Fintype.card V)
        have hsub : fiber jmax \ B jmax ⊆ tinyIdx.biUnion B := fun y hy ↦ by
          rw [mem_sdiff, mem_filter, mem_filter] at hy
          refine mem_biUnion.mpr
            ⟨idx y, mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ y, rfl⟩⟩
          by_contra hnot
          have hy_cls : cls y = jmax := hy.1.2
          dsimp [cls] at hy_cls
          rw [ite_eq_right hnot] at hy_cls
          exact hy.2 ⟨mem_univ y, hy_cls⟩
        have hB_le_Y : #(B jmax) ≤ #(fiber jmax) := card_le_card fun y hy ↦ by
          refine mem_filter.mpr ⟨mem_univ y, ?_⟩
          dsimp [cls]; rw [(mem_filter.mp hy).2, ite_eq_right (not_lt.mpr hjmax_big)]
        calc (#(fiber jmax \ B jmax) : ℝ)
            ≤ #(tinyIdx.biUnion B) := Nat.cast_le.mpr (card_le_card hsub)
          _ ≤ ∑ k ∈ tinyIdx, (#(B k) : ℝ) := by exact_mod_cast card_biUnion_le
          _ ≤ ∑ _k ∈ tinyIdx, (θ * Fintype.card V) := sum_le_sum fun k hk ↦ (mem_filter.mp hk).2.le
          _ = #tinyIdx * (θ * Fintype.card V) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ M * (θ * Fintype.card V) := by
              gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin M)
          _ ≤ M * (θ * (M * #(B jmax))) := by gcongr; exact_mod_cast hn_le_M
          _ = (M : ℝ) ^ 2 * θ * #(B jmax) := by ring
          _ ≤ (ε ^ 2 / 10) * #(B jmax) := by gcongr
          _ ≤ (ε ^ 2 / 10) * #(fiber jmax) := by gcongr
      · have hempty : fiber j \ B j = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
          rw [mem_sdiff, mem_filter, mem_filter] at hy
          have hy_cls : cls y = j := hy.1.2
          dsimp [cls] at hy_cls
          split_ifs at hy_cls with htiny
          · exact hj hy_cls.symm
          · exact hy.2 ⟨mem_univ y, hy_cls⟩
        rw [hempty, card_empty, Nat.cast_zero]; positivity
    have hX'_ne : X'.Nonempty := hX.mono hXX'
    set c : ℝ := (j.val : ℝ) / M + ε / 16
    refine ⟨hX'_ne, hY_ne, c - ε / 2, fun A' hA'X' B' hB'Y hA'_card hB'_card ↦ ?_⟩
    set A : Finset V := A' ∩ X
    set B₀ : Finset V := B' ∩ B j
    have hAsdiff_le : (#(A' \ A) : ℝ) ≤ (ε ^ 2 / 16) * #X' := by
      refine (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_)).trans hgrow
      rw [mem_sdiff, mem_inter] at hx
      exact mem_sdiff.mpr ⟨hA'X' hx.1, fun hxX ↦ hx.2 ⟨hx.1, hxX⟩⟩
    have hA'_pos : (0 : ℝ) < #A' :=
      lt_of_lt_of_le (mul_pos hε₀ (Nat.cast_pos.mpr hX'_ne.card_pos)) hA'_card
    have hA_card : (ε / 2) * (#X : ℝ) ≤ #A := by
      have hnat : #A + #(A' \ A) = #A' := by
        have := card_sdiff_add_card_inter A' A
        rw [inter_eq_right.mpr inter_subset_left] at this; linarith
      have hcast : (#A : ℝ) + #(A' \ A) = #A' := by exact_mod_cast hnat
      have hXX'_le : (#X : ℝ) ≤ #X' := Nat.cast_le.mpr (card_le_card hXX')
      nlinarith [sq_nonneg ε, show (0 : ℝ) ≤ #X' from Nat.cast_nonneg _]
    have hA_ne : A.Nonempty := by
      rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
      nlinarith [show (0 : ℝ) < #X from Nat.cast_pos.mpr hX.card_pos]
    have hB'_pos : (0 : ℝ) < #B' :=
      lt_of_lt_of_le (mul_pos hε₀ (Nat.cast_pos.mpr hY_ne.card_pos)) hB'_card
    have hB'_ne : B'.Nonempty := by rwa [← card_pos, ← Nat.cast_pos (α := ℝ)]
    have hBsdiff_le : (#(B' \ B₀) : ℝ) ≤ (ε / 10) * #B' := by
      have hsub : B' \ B₀ ⊆ fiber j \ B j := fun y hy ↦ by
        rw [mem_sdiff, mem_inter] at hy
        exact mem_sdiff.mpr ⟨hB'Y hy.1, fun hyB ↦ hy.2 ⟨hy.1, hyB⟩⟩
      calc (#(B' \ B₀) : ℝ) ≤ #(fiber j \ B j) := Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ (ε ^ 2 / 10) * #(fiber j) := hYsdiff
        _ = (ε / 10) * (ε * #(fiber j)) := by ring
        _ ≤ (ε / 10) * #B' := by gcongr
    have hB₀_ne : B₀.Nonempty := by
      rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
      have hnat : #B₀ + #(B' \ B₀) = #B' := by
        have := card_sdiff_add_card_inter B' B₀
        rw [inter_eq_right.mpr inter_subset_left] at this; linarith
      have hcast : (#B₀ : ℝ) + #(B' \ B₀) = #B' := by exact_mod_cast hnat
      nlinarith
    have herr1 : |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B' : ℝ)| ≤ ε / 16 := by
      refine (G.abs_edgeDensity_sub_left_le inter_subset_left hA_ne hB'_ne).trans ?_
      rw [div_le_iff₀ hA'_pos]
      nlinarith
    have herr2 : |(G.edgeDensity A B' : ℝ) - (G.edgeDensity X B' : ℝ)| ≤ ε / 8 := by
      refine hgood A inter_subset_right B' hA_card ?_
      calc γ * Fintype.card V = ε * (θ * Fintype.card V) := by dsimp [γ, θ]; ring
        _ ≤ ε * #(fiber j) := by gcongr
        _ ≤ #B' := hB'_card
    have herr3 : |(G.edgeDensity X B' : ℝ) - (G.edgeDensity X B₀ : ℝ)| ≤ ε / 10 :=
      (G.abs_edgeDensity_sub_right_le inter_subset_left hX hB₀_ne).trans
        ((div_le_iff₀ hB'_pos).mpr hBsdiff_le)
    have herr4 : |(G.edgeDensity X B₀ : ℝ) - c| ≤ ε / 16 := by
      have hB₀_pos : (0 : ℝ) < #B₀ := Nat.cast_pos.mpr hB₀_ne.card_pos
      have hsum_lo : (#B₀ : ℝ) * ((j.val : ℝ) / M) ≤ ∑ y ∈ B₀, (G.edgeDensity {y} X : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun y hy ↦ ?_
        have hidx : G.bucketIdx M hM_pos X y = j := (mem_filter.mp (mem_inter.mp hy).2).2
        simpa only [hidx] using (G.bucketIdx_bounds hM_pos X y).1
      have hsum_hi : ∑ y ∈ B₀, (G.edgeDensity {y} X : ℝ) ≤
          (#B₀ : ℝ) * ((j.val : ℝ) / M + 1 / M) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun y hy ↦ ?_
        have hidx : G.bucketIdx M hM_pos X y = j := (mem_filter.mp (mem_inter.mp hy).2).2
        have hbd := (G.bucketIdx_bounds hM_pos X y).2
        rw [hidx] at hbd
        linarith [show ((j.val : ℝ) + 1) / M = (j.val : ℝ) / M + 1 / M by ring]
      rw [G.sum_edgeDensity_singleton_eq X B₀] at hsum_lo hsum_hi
      have hd_lo : (j.val : ℝ) / M ≤ (G.edgeDensity X B₀ : ℝ) :=
        le_of_mul_le_mul_left hsum_lo hB₀_pos
      have hd_hi : (G.edgeDensity X B₀ : ℝ) ≤ (j.val : ℝ) / M + 1 / M :=
        le_of_mul_le_mul_left hsum_hi hB₀_pos
      dsimp [c]
      rw [abs_le]; constructor <;> linarith
    have htotal : |(G.edgeDensity A' B' : ℝ) - c| ≤ (7 / 20 : ℝ) * ε := by
      calc |(G.edgeDensity A' B' : ℝ) - c|
          = |((G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B' : ℝ)) +
              ((G.edgeDensity A B' : ℝ) - (G.edgeDensity X B' : ℝ)) +
              (((G.edgeDensity X B' : ℝ) - (G.edgeDensity X B₀ : ℝ)) +
                ((G.edgeDensity X B₀ : ℝ) - c))| := by ring_nf
        _ ≤ |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B' : ℝ)| +
              |(G.edgeDensity A B' : ℝ) - (G.edgeDensity X B' : ℝ)| +
              (|(G.edgeDensity X B' : ℝ) - (G.edgeDensity X B₀ : ℝ)| +
                |(G.edgeDensity X B₀ : ℝ) - c|) :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        _ ≤ ε / 16 + ε / 8 + (ε / 10 + ε / 16) := by gcongr
        _ = (7 / 20 : ℝ) * ε := by ring
    rw [abs_le] at htotal
    constructor <;> linarith

end Bucketing

/-! ### 4. Bad-Part Splitting and Equitabilisation Step -/

section EnergyStep

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma card_part_ge_div_two_mul {P : Finpartition (univ : Finset V)}
    (hP : P.IsEquipartition) [Nonempty V] {X : Finset V} (hX : X ∈ P.parts) :
    (Fintype.card V : ℝ) ≤ 2 * #P.parts * #X := by
  have hP_pos : 0 < #P.parts := card_pos.mpr (P.parts_nonempty univ_nonempty.ne_empty)
  have hX_pos : 1 ≤ #X := (P.nonempty_of_mem_parts hX).card_pos
  have havg : Fintype.card V / #P.parts ≤ #X := by
    simpa only [card_univ] using hP.average_le_card_part hX
  have hlt : Fintype.card V < #P.parts * (Fintype.card V / #P.parts + 1) :=
    Nat.lt_mul_div_succ _ hP_pos
  exact_mod_cast (by nlinarith [Nat.mul_le_mul_left #P.parts havg,
    Nat.mul_le_mul_left #P.parts hX_pos] : Fintype.card V ≤ 2 * #P.parts * #X)

omit [DecidableEq V] in
private lemma oneSidedEnergy_part_gain [Nonempty V] {ε γ t : ℝ} (hε₀ : 0 < ε)
    (hγ : 0 < γ) (ht : 0 < t) {X A B : Finset V}
    (hX_lb : (Fintype.card V : ℝ) ≤ 2 * t * #X) (hA_card : (ε / 2) * #X ≤ #A)
    (hB_card : γ * Fintype.card V ≤ #B)
    (hdiff : ε / 8 < |(G.edgeDensity A B : ℝ) - (G.edgeDensity X B : ℝ)|) :
    (1 / (2 * t)) * (ε ^ 3 * γ / 128) ≤
      (#A / (Fintype.card V : ℝ) ^ 2) *
        ∑ y : V, ((G.edgeDensity {y} A : ℝ) - G.edgeDensity {y} X) ^ 2 := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : (0 : ℝ) < #B := by linarith [mul_pos hγ hn_pos]
  have hcs := sq_sum_le_card_mul_sum_sq (s := B)
    (f := fun y ↦ (G.edgeDensity {y} A : ℝ) - G.edgeDensity {y} X)
  have hsum_diff :
      ∑ y ∈ B, ((G.edgeDensity {y} A : ℝ) - G.edgeDensity {y} X) =
        #B * ((G.edgeDensity A B : ℝ) - G.edgeDensity X B) := by
    rw [sum_sub_distrib, G.sum_edgeDensity_singleton_eq, G.sum_edgeDensity_singleton_eq]; ring
  rw [hsum_diff, mul_pow] at hcs
  have hrow_ge : #B * ((G.edgeDensity A B : ℝ) - G.edgeDensity X B) ^ 2 ≤
      ∑ y ∈ B, ((G.edgeDensity {y} A : ℝ) - G.edgeDensity {y} X) ^ 2 :=
    le_of_mul_le_mul_left (by nlinarith [hcs]) hB_pos
  have hsq_diff : (ε / 8) ^ 2 ≤ ((G.edgeDensity A B : ℝ) - G.edgeDensity X B) ^ 2 := by
    rw [← sq_abs ((G.edgeDensity A B : ℝ) - G.edgeDensity X B)]
    exact (sq_lt_sq' (by linarith) hdiff).le
  have hX_frac : 1 / (2 * t) ≤ (#X : ℝ) / Fintype.card V := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have hsub_u := sum_le_univ_sum_of_nonneg (s := B)
    (f := fun y ↦ ((G.edgeDensity {y} A : ℝ) - G.edgeDensity {y} X) ^ 2) (fun _ ↦ sq_nonneg _)
  have hε_nn : 0 ≤ ε := hε₀.le
  calc (1 / (2 * t)) * (ε ^ 3 * γ / 128)
      = (1 / (2 * t)) * ((ε / 2) * γ * (ε / 8) ^ 2) := by ring
    _ ≤ ((#X : ℝ) / Fintype.card V) * ((ε / 2) * γ * (ε / 8) ^ 2) := by gcongr
    _ = ((ε / 2 * #X) * (γ * Fintype.card V) / (Fintype.card V : ℝ) ^ 2) * (ε / 8) ^ 2 := by
        field_simp
    _ ≤ (#A * #B / (Fintype.card V : ℝ) ^ 2) *
          ((G.edgeDensity A B : ℝ) - G.edgeDensity X B) ^ 2 := by gcongr
    _ = (#A / (Fintype.card V : ℝ) ^ 2) *
          (#B * ((G.edgeDensity A B : ℝ) - G.edgeDensity X B) ^ 2) := by ring
    _ ≤ (#A / (Fintype.card V : ℝ) ^ 2) *
          ∑ y : V, ((G.edgeDensity {y} A : ℝ) - G.edgeDensity {y} X) ^ 2 := by
        gcongr; exact hrow_ge.trans hsub_u

private lemma oneSidedEnergy_split_bad_parts {P : Finpartition (univ : Finset V)}
    (hP : P.IsEquipartition) [Nonempty V] {ε : ℝ} (hε₀ : 0 < ε)
    (badParts : Finset (Finset V)) (hsub : badParts ⊆ P.parts)
    (hbad_spec : ∀ X ∈ badParts, ¬ G.IsGoodPart ε (ε ^ 5 / 1000) X)
    (hbad_card : (ε ^ 2 / 32 : ℝ) * #P.parts ≤ #badParts) :
    ∃ P' : Finpartition (univ : Finset V),
      P' ≤ P ∧ #P'.parts ≤ 2 * #P.parts ∧
      G.oneSidedEnergy P + (ε ^ 2 / 32 : ℝ) * ε ^ 3 * (ε ^ 5 / 1000) / 256 ≤
        G.oneSidedEnergy P' := by
  set γ : ℝ := ε ^ 5 / 1000
  set η : ℝ := ε ^ 2 / 32
  set Δ : ℝ := η * ε ^ 3 * γ / 256
  have hγ_pos : 0 < γ := by positivity
  have hw_ex : ∀ X ∈ badParts,
      ∃ AB : Finset V × Finset V, AB.1 ⊆ X ∧ (ε / 2) * (#X : ℝ) ≤ #AB.1 ∧
        γ * Fintype.card V ≤ #AB.2 ∧
        ε / 8 < |(G.edgeDensity AB.1 AB.2 : ℝ) - (G.edgeDensity X AB.2 : ℝ)| := by
    intro X hX
    have hng := hbad_spec X hX
    dsimp [IsGoodPart] at hng
    push Not at hng
    obtain ⟨A, hAX, B, hAc, hBc, hdiff⟩ := hng
    exact ⟨(A, B), hAX, hAc, hBc, hdiff⟩
  classical
  let witnessA : Finset V → Finset V :=
    fun X ↦ if h : X ∈ badParts then (hw_ex X h).choose.1 else X
  let witnessB : Finset V → Finset V :=
    fun X ↦ if h : X ∈ badParts then (hw_ex X h).choose.2 else univ
  have hwA_sub {X : Finset V} (hb : X ∈ badParts) : witnessA X ⊆ X := by
    dsimp [witnessA]; rw [dite_eq_left hb]; exact (hw_ex X hb).choose_spec.1
  have hwA_card {X : Finset V} (hb : X ∈ badParts) : (ε / 2) * (#X : ℝ) ≤ #(witnessA X) := by
    dsimp [witnessA]; rw [dite_eq_left hb]; exact (hw_ex X hb).choose_spec.2.1
  have hwB_card {X : Finset V} (hb : X ∈ badParts) : γ * Fintype.card V ≤ #(witnessB X) := by
    dsimp [witnessB]; rw [dite_eq_left hb]; exact (hw_ex X hb).choose_spec.2.2.1
  have hw_diff {X : Finset V} (hb : X ∈ badParts) :
      ε / 8 < |(G.edgeDensity (witnessA X) (witnessB X) : ℝ) -
        (G.edgeDensity X (witnessB X) : ℝ)| := by
    dsimp [witnessA, witnessB]; rw [dite_eq_left hb, dite_eq_left hb]
    exact (hw_ex X hb).choose_spec.2.2.2
  have hwA_ne {X : Finset V} (hb : X ∈ badParts) : (witnessA X).Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    have hXp : (0 : ℝ) < #X := Nat.cast_pos.mpr (P.nonempty_of_mem_parts (hsub hb)).card_pos
    nlinarith [hwA_card hb]
  let splitTwo : ∀ (X A : Finset V), A ⊆ X → Finpartition X := fun X A hAX ↦
    Finpartition.ofErase {A, X \ A}
      (supIndep_iff_pairwiseDisjoint.mpr fun S hS T hT hST ↦ by
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hS hT
        rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;>
          first | exact (hST rfl).elim | exact disjoint_sdiff_self_right |
            exact disjoint_sdiff_self_left)
      (by rw [Finset.sup_insert, Finset.sup_singleton]; exact union_sdiff_of_subset hAX)
  let piece : ∀ X ∈ P.parts, Finpartition X := fun X _ ↦
    if hb : X ∈ badParts then splitTwo X (witnessA X) (hwA_sub hb) else ⊤
  have hpiece_card (X : Finset V) (hX : X ∈ P.parts) : #(piece X hX).parts ≤ 2 := by
    dsimp [piece]
    split_ifs with hb
    · dsimp [splitTwo]
      rw [ofErase_parts, bot_eq_empty]
      exact card_erase_le.trans ((card_insert_le _ _).trans_eq (by rw [card_singleton]))
    · exact (card_le_one.mpr (parts_top_subsingleton _)).trans (by norm_num)
  let P' : Finpartition (univ : Finset V) := P.bind piece
  have hP'P : P' ≤ P := bind_le P piece
  have hP'_card : #P'.parts ≤ 2 * #P.parts := by
    rw [card_bind]
    calc ∑ X ∈ P.parts.attach, #(piece X.val X.property).parts
        ≤ ∑ _X ∈ P.parts.attach, 2 := sum_le_sum fun X _ ↦ hpiece_card X.val X.property
      _ = 2 * #P.parts := by rw [sum_const, card_attach, smul_eq_mul, mul_comm]
  refine ⟨P', hP'P, hP'_card, ?_⟩
  have hwA_mem {X : Finset V} (hb : X ∈ badParts) : witnessA X ∈ P'.parts := by
    rw [mem_bind]
    refine ⟨X, hsub hb, ?_⟩
    dsimp [piece, splitTwo]; rw [dite_eq_left hb, ofErase_parts, bot_eq_empty]
    exact mem_erase.mpr ⟨(hwA_ne hb).ne_empty, mem_insert_self _ _⟩
  have hwA_inj : Set.InjOn witnessA badParts := by
    intro X₁ hX₁ X₂ hX₂ heq
    obtain ⟨z, hz⟩ := hwA_ne hX₁
    exact P.eq_of_mem_parts (hsub hX₁) (hsub hX₂) (hwA_sub hX₁ hz) (hwA_sub hX₂ (heq ▸ hz))
  let contrib : Finset V → ℝ := fun Z ↦
    if hZ : Z ∈ P'.parts then (#Z / (Fintype.card V : ℝ) ^ 2) *
      ∑ y : V, ((G.edgeDensity {y} Z : ℝ) -
        G.edgeDensity {y} (refinementParent hP'P ⟨Z, hZ⟩).val) ^ 2 else 0
  have hcontrib_val {Z : Finset V} (hZ : Z ∈ P'.parts) :
      contrib Z = (#Z / (Fintype.card V : ℝ) ^ 2) *
        ∑ y : V, ((G.edgeDensity {y} Z : ℝ) -
          G.edgeDensity {y} (refinementParent hP'P ⟨Z, hZ⟩).val) ^ 2 := by
    dsimp [contrib]; split_ifs; rfl
  have hdefect_eq : G.oneSidedEnergy P' - G.oneSidedEnergy P = ∑ Z ∈ P'.parts, contrib Z := by
    rw [← G.oneSidedEnergy_defect_sq hP'P, sum_comm, ← sum_coe_sort P'.parts]
    refine sum_congr rfl fun Z _ ↦ ?_
    simp only [contrib, Z.property, ↓reduceDIte, mul_sum]
  have hP_pos : (0 : ℝ) < #P.parts :=
    Nat.cast_pos.mpr (card_pos.mpr (P.parts_nonempty univ_nonempty.ne_empty))
  have hX_gain {X : Finset V} (hb : X ∈ badParts) :
      (1 / (2 * (#P.parts : ℝ))) * (ε ^ 3 * γ / 128) ≤ contrib (witnessA X) := by
    have hAmem : witnessA X ∈ P'.parts := hwA_mem hb
    have hpar : (refinementParent hP'P ⟨witnessA X, hAmem⟩).val = X :=
      congrArg Subtype.val
        ((refinementParent_eq_iff (A := ⟨X, hsub hb⟩) hP'P).mpr (hwA_sub hb))
    rw [hcontrib_val hAmem, hpar]
    exact G.oneSidedEnergy_part_gain hε₀ hγ_pos hP_pos
      (card_part_ge_div_two_mul hP (hsub hb)) (hwA_card hb) (hwB_card hb) (hw_diff hb)
  have hsub_parts : badParts.image witnessA ⊆ P'.parts := by
    intro Z hZ; obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ; exact hwA_mem hX
  have hcontrib_nonneg (Z : Finset V) : 0 ≤ contrib Z := by
    dsimp [contrib]; split_ifs
    · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    · exact le_rfl
  have hgain_total : Δ ≤ G.oneSidedEnergy P' - G.oneSidedEnergy P := by
    have hΔ_eq :
        (η * #P.parts) * ((1 / (2 * (#P.parts : ℝ))) * (ε ^ 3 * γ / 128)) = Δ := by
      dsimp [Δ]
      rw [show η * (#P.parts : ℝ) * (1 / (2 * (#P.parts : ℝ)) * (ε ^ 3 * γ / 128)) =
        ((#P.parts : ℝ) / #P.parts) * (η * ε ^ 3 * γ / 256) by ring,
        div_self hP_pos.ne', one_mul]
    calc Δ = (η * #P.parts) * ((1 / (2 * (#P.parts : ℝ))) * (ε ^ 3 * γ / 128)) := hΔ_eq.symm
      _ ≤ (#badParts : ℝ) * ((1 / (2 * (#P.parts : ℝ))) * (ε ^ 3 * γ / 128)) := by gcongr
      _ = ∑ _X ∈ badParts, (1 / (2 * (#P.parts : ℝ))) * (ε ^ 3 * γ / 128) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ X ∈ badParts.attach, contrib (witnessA X.val) := by
          rw [← sum_attach badParts]; exact sum_le_sum fun X _ ↦ hX_gain X.property
      _ = ∑ Z ∈ badParts.image witnessA, contrib Z :=
          (sum_attach badParts (fun X ↦ contrib (witnessA X))).trans
            (sum_image (f := contrib) hwA_inj).symm
      _ ≤ ∑ Z ∈ P'.parts, contrib Z :=
          sum_le_sum_of_subset_of_nonneg hsub_parts fun Z _ _ ↦ hcontrib_nonneg Z
      _ = G.oneSidedEnergy P' - G.oneSidedEnergy P := hdefect_eq.symm
  linarith

private lemma oneSidedEnergy_equitabilised_step {P : Finpartition (univ : Finset V)}
    (hP : P.IsEquipartition) [Nonempty V] {ε : ℝ} (hε₀ : 0 < ε)
    (badParts : Finset (Finset V)) (hsub : badParts ⊆ P.parts)
    (hbad_spec : ∀ X ∈ badParts, ¬ G.IsGoodPart ε (ε ^ 5 / 1000) X)
    (hbad_card : (ε ^ 2 / 32 : ℝ) * #P.parts ≤ #badParts)
    (hs : Nat.ceil (4 / ((ε ^ 2 / 32 : ℝ) * ε ^ 3 * (ε ^ 5 / 1000) / 256)) * #P.parts ≤
      Fintype.card V) :
    ∃ Q : Finpartition (univ : Finset V),
      Q.IsEquipartition ∧
      #Q.parts = Nat.ceil (4 / ((ε ^ 2 / 32 : ℝ) * ε ^ 3 * (ε ^ 5 / 1000) / 256)) * #P.parts ∧
      G.oneSidedEnergy P + ((ε ^ 2 / 32 : ℝ) * ε ^ 3 * (ε ^ 5 / 1000) / 256) / 2 ≤
        G.oneSidedEnergy Q := by
  set Δ : ℝ := (ε ^ 2 / 32 : ℝ) * ε ^ 3 * (ε ^ 5 / 1000) / 256
  set a : ℕ := Nat.ceil (4 / Δ)
  have hΔ_pos : 0 < Δ := by positivity
  have ha_ge : 4 / Δ ≤ a := Nat.le_ceil (4 / Δ)
  have ha_pos : 0 < a := Nat.ceil_pos.mpr (by positivity)
  have hP_pos : 0 < #P.parts := card_pos.mpr (P.parts_nonempty univ_nonempty.ne_empty)
  obtain ⟨P', -, hP'_card, hP'_energy⟩ :=
    G.oneSidedEnergy_split_bad_parts hP hε₀ badParts hsub hbad_spec hbad_card
  obtain ⟨Q, hQ_eq, hQ_card, hQ_moved⟩ :=
    P'.exists_equipartition_card_eq_card_filter_not_part_subset_le
      (mul_ne_zero ha_pos.ne' hP_pos.ne') (by simpa [card_univ] using hs)
  refine ⟨Q, hQ_eq, hQ_card, ?_⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have ha_real_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
  have hloss :
      (#{x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x} : ℝ) / Fintype.card V ≤ Δ / 2 := by
    have h1 : (#{x ∈ (univ : Finset V) | ¬ Q.part x ⊆ P'.part x} : ℝ) ≤
        (#P'.parts : ℝ) * (Fintype.card V / (a * #P.parts : ℕ) : ℕ) := by exact_mod_cast hQ_moved
    have h2 : ((Fintype.card V / (a * #P.parts : ℕ) : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) / ((a : ℝ) * #P.parts) := by
      simpa [Nat.cast_mul] using Nat.cast_div_le (m := Fintype.card V) (n := a * #P.parts) (α := ℝ)
    have hP'_real : (#P'.parts : ℝ) ≤ 2 * #P.parts := by exact_mod_cast hP'_card
    have hdiv_le : 2 / (a : ℝ) ≤ Δ / 2 := by
      rw [div_le_iff₀ ha_real_pos]; have := (div_le_iff₀ hΔ_pos).mp ha_ge; linarith
    calc _ ≤ (#P'.parts : ℝ) * ((Fintype.card V : ℝ) / ((a : ℝ) * #P.parts)) / Fintype.card V := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      _ ≤ (2 * #P.parts) * ((Fintype.card V : ℝ) / ((a : ℝ) * #P.parts)) / Fintype.card V := by
          gcongr
      _ = 2 / (a : ℝ) := by
          have hP_ne : (#P.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
          field_simp
      _ ≤ Δ / 2 := hdiv_le
  have hR_ge := G.oneSidedEnergy_mono_of_refines (inf_le_left : P' ⊓ Q ≤ P')
  have hRQ_le := (G.oneSidedEnergy_inf_sub_le P' Q).trans hloss
  have hE1 : G.oneSidedEnergy P + Δ ≤ G.oneSidedEnergy P' := hP'_energy
  linarith

end EnergyStep

/-! ### 5. Bad-Part Absorption, Quantitative Bound, and Main Theorem -/

section Main

private lemma exists_partition_of_sum_eq_card {α ι : Type*} [DecidableEq α]
    (D : Finset α) (I : Finset ι) (d : ι → ℕ) (hd : ∑ i ∈ I, d i = #D) :
    ∃ f : ι → Finset α,
      (∀ i ∈ I, #(f i) = d i) ∧ (∀ i ∈ I, f i ⊆ D) ∧
      (I : Set ι).PairwiseDisjoint f ∧ I.biUnion f = D := by
  classical
  induction I using Finset.induction_on generalizing D with
  | empty =>
    simp only [sum_empty, eq_comm, card_eq_zero] at hd; subst hd
    exact ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hd
    obtain ⟨S, hSD, hScard⟩ := exists_subset_card_eq (by omega : d i ≤ #D)
    obtain ⟨f₀, hf₀_card, hf₀_sub, hf₀_disj, hf₀_union⟩ :=
      ih (D \ S) (by rw [card_sdiff_of_subset hSD, hScard]; omega)
    refine ⟨fun j ↦ if j = i then S else f₀ j, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [hScard]
      · simp [ne_of_mem_of_not_mem hj hi, hf₀_card j hj]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hSD
      · simp only [ne_of_mem_of_not_mem hj hi, ↓reduceIte]; exact (hf₀_sub j hj).trans sdiff_subset
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hf₀_disj.mono_on fun j hj ↦ ?_, fun j hj _ ↦ ?_⟩
      · simp [ne_of_mem_of_not_mem hj hi]
      · simp only [↓reduceIte, ne_of_mem_of_not_mem hj hi]
        exact disjoint_sdiff_self_right.mono_right (hf₀_sub j hj)
    · rw [biUnion_insert, ite_eq_left rfl]
      have hrest : I.biUnion (fun j ↦ if j = i then S else f₀ j) = I.biUnion f₀ :=
        biUnion_congr rfl fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
      rw [hrest, hf₀_union, union_sdiff_of_subset hSD]

private lemma absorb_bad_parts_partition {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (hP : P.IsEquipartition)
    (goodParts : Finset (Finset V)) (hsub : goodParts ⊆ P.parts)
    (hg_pos : 0 < #goodParts)
    (hdiv_le : Fintype.card V / #P.parts + 1 ≤ Fintype.card V / #goodParts) :
    ∃ P' : Finpartition (univ : Finset V),
      P'.IsEquipartition ∧ #P'.parts = #goodParts ∧
      ∀ X' ∈ P'.parts, ∃ X ∈ goodParts,
        X ⊆ X' ∧ #X' ≤ Fintype.card V / #goodParts + 1 := by
  classical
  set n : ℕ := Fintype.card V
  set g : ℕ := #goodParts
  set badParts := P.parts \ goodParts
  have hX_le_div {X : Finset V} (hX : X ∈ P.parts) : #X ≤ n / g := by
    have h1 : #X ≤ n / #P.parts + 1 := by
      simpa [n, card_univ] using hP.card_part_le_average_add_one hX
    exact h1.trans hdiv_le
  have hrem_lt : n % g < g := Nat.mod_lt n hg_pos
  obtain ⟨bigParts, hbig_sub, hbig_card⟩ := exists_subset_card_eq hrem_lt.le
  let target : Finset V → ℕ := fun X ↦ if X ∈ bigParts then n / g + 1 else n / g
  have hsum_target : ∑ X ∈ goodParts, target X = n := by
    have hfilt : goodParts.filter (· ∈ bigParts) = bigParts :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr hbig_sub)
    have hfilt_not : goodParts.filter (· ∉ bigParts) = goodParts \ bigParts := by
      ext; simp [mem_sdiff]
    simp only [target, sum_ite, sum_const, smul_eq_mul, hfilt, hfilt_not, hbig_card,
      card_sdiff_of_subset hbig_sub]
    change n % g * (n / g + 1) + (g - n % g) * (n / g) = n
    rw [Nat.mul_add_one, add_right_comm, ← Nat.add_mul, Nat.add_sub_cancel' hrem_lt.le,
      add_comm, Nat.mod_add_div]
  let D : Finset V := badParts.biUnion id
  have hD_card : #D + ∑ X ∈ goodParts, #X = n := by
    have hsum_all : ∑ X ∈ P.parts, #X = n := by simpa [n, card_univ] using P.sum_card_parts
    have hsplit : ∑ X ∈ badParts, #X + ∑ X ∈ goodParts, #X = ∑ X ∈ P.parts, #X := by
      rw [← sum_sdiff hsub]
    have hD_eq : #D = ∑ X ∈ badParts, #X :=
      card_biUnion fun A hA B hB hAB ↦ P.disjoint (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1 hAB
    omega
  let deficit : Finset V → ℕ := fun X ↦ target X - #X
  have hX_le_target {X : Finset V} (hX : X ∈ goodParts) : #X ≤ target X := by
    have hle := hX_le_div (hsub hX); dsimp [target]; split_ifs <;> omega
  have hsum_deficit : ∑ X ∈ goodParts, deficit X = #D := by
    have h1 : ∑ X ∈ goodParts, (deficit X + #X) = ∑ X ∈ goodParts, target X :=
      sum_congr rfl fun X hX ↦ Nat.sub_add_cancel (hX_le_target hX)
    rw [sum_add_distrib, hsum_target] at h1; omega
  obtain ⟨f, hf_card, hf_sub, hf_disj, hf_union⟩ :=
    exists_partition_of_sum_eq_card D goodParts deficit hsum_deficit
  let newPart : Finset V → Finset V := fun X ↦ X ∪ f X
  have hdisj_XD (X : Finset V) (hX : X ∈ goodParts) : Disjoint X (f X) := by
    rw [Finset.disjoint_left]
    intro v hvX hvf
    obtain ⟨Y, hY, hvY⟩ := mem_biUnion.mp (hf_sub X hX hvf)
    have hne : X ≠ Y := fun heq ↦ (mem_sdiff.mp hY).2 (heq ▸ hX)
    exact Finset.disjoint_left.mp (P.disjoint (hsub hX) (mem_sdiff.mp hY).1 hne) hvX hvY
  have hnew_card {X : Finset V} (hX : X ∈ goodParts) : #(newPart X) = target X := by
    dsimp [newPart]
    rw [card_union_of_disjoint (hdisj_XD X hX), hf_card X hX]
    exact Nat.add_sub_cancel' (hX_le_target hX)
  have hnew_inj : Set.InjOn newPart goodParts := by
    intro X₁ hX₁ X₂ hX₂ heq
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts (hsub hX₁)
    have hv₁ : v ∈ newPart X₁ := mem_union_left (f X₁) hv
    rw [heq] at hv₁
    rcases mem_union.mp hv₁ with hv₂ | hvf₂
    · exact P.eq_of_mem_parts (hsub hX₁) (hsub hX₂) hv hv₂
    · obtain ⟨Y, hY, hvY⟩ := mem_biUnion.mp (hf_sub X₂ hX₂ hvf₂)
      exact False.elim ((mem_sdiff.mp hY).2
        (P.eq_of_mem_parts (hsub hX₁) (mem_sdiff.mp hY).1 hv hvY ▸ hX₁))
  let P'parts := goodParts.image newPart
  have hP'_supIndep : P'parts.SupIndep id := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨X₁, hX₁, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨X₂, hX₂, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    have hne : X₁ ≠ X₂ := fun h ↦ hAB (congrArg newPart h)
    simp only [Function.onFun, id, newPart, Finset.disjoint_left, mem_union]
    rintro v (hv₁ | hv₁) (hv₂ | hv₂)
    · exact Finset.disjoint_left.mp (P.disjoint (hsub hX₁) (hsub hX₂) hne) hv₁ hv₂
    · obtain ⟨Y, hY, hvY⟩ := mem_biUnion.mp (hf_sub X₂ hX₂ hv₂)
      exact (mem_sdiff.mp hY).2 (P.eq_of_mem_parts (hsub hX₁) (mem_sdiff.mp hY).1 hv₁ hvY ▸ hX₁)
    · obtain ⟨Y, hY, hvY⟩ := mem_biUnion.mp (hf_sub X₁ hX₁ hv₁)
      exact (mem_sdiff.mp hY).2 (P.eq_of_mem_parts (hsub hX₂) (mem_sdiff.mp hY).1 hv₂ hvY ▸ hX₂)
    · exact Finset.disjoint_left.mp (hf_disj hX₁ hX₂ hne) hv₁ hv₂
  have hP'_sup : P'parts.sup id = univ := by
    ext v
    simp only [mem_sup, id, mem_univ, iff_true]
    obtain ⟨X, hXP, hvX⟩ := P.exists_mem (mem_univ v)
    by_cases hgX : X ∈ goodParts
    · exact ⟨newPart X, mem_image_of_mem newPart hgX, mem_union_left _ hvX⟩
    · have hvD : v ∈ D := mem_biUnion.mpr ⟨X, mem_sdiff.mpr ⟨hXP, hgX⟩, hvX⟩
      rw [← hf_union] at hvD
      obtain ⟨Y, hYg, hvY⟩ := mem_biUnion.mp hvD
      exact ⟨newPart Y, mem_image_of_mem newPart hYg, mem_union_right _ hvY⟩
  have hP'_bot : ∅ ∉ P'parts := fun hmem ↦ by
    obtain ⟨X, hX, hXe⟩ := mem_image.mp hmem
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts (hsub hX)
    exact notMem_empty v (hXe ▸ mem_union_left (f X) hv)
  let P' : Finpartition (univ : Finset V) := ⟨P'parts, hP'_supIndep, hP'_sup, hP'_bot⟩
  have hP'_card : #P'.parts = g := card_image_of_injOn hnew_inj
  have hP'_eq : P'.IsEquipartition := by
    rw [isEquipartition_iff_card_parts_eq_average]
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := mem_image.mp (hX' : X' ∈ P'parts)
    rw [hnew_card hX, card_univ, hP'_card]
    dsimp [target]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  refine ⟨P', hP'_eq, hP'_card, fun X' hX' ↦ ?_⟩
  obtain ⟨X, hX, rfl⟩ := mem_image.mp (hX' : X' ∈ P'parts)
  refine ⟨X, hX, subset_union_left, ?_⟩
  rw [hnew_card hX]; dsimp [target]; split_ifs <;> omega

private lemma absorb_bad_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (P : Finpartition (univ : Finset V)) (hP : P.IsEquipartition)
    (goodParts : Finset (Finset V)) (hsub : goodParts ⊆ P.parts)
    (hgood_spec : ∀ X ∈ goodParts, G.IsGoodPart ε (ε ^ 5 / 1000) X)
    (hbad_lt : (#(P.parts \ goodParts) : ℝ) < (ε ^ 2 / 32 : ℝ) * #P.parts)
    (hn_big : 100 * #P.parts ^ 2 ≤ Fintype.card V) :
    ∃ P' : Finpartition (univ : Finset V),
      P'.IsEquipartition ∧ #P'.parts ≤ #P.parts ∧
      ∀ X' ∈ P'.parts, ∃ X ∈ P.parts,
        G.IsGoodPart ε (ε ^ 5 / 1000) X ∧ X ⊆ X' ∧
        (#(X' \ X) : ℝ) ≤ (ε ^ 2 / 16) * #X' := by
  set η : ℝ := ε ^ 2 / 32
  set badParts := P.parts \ goodParts
  by_cases hb0 : #badParts = 0
  · refine ⟨P, hP, le_rfl, fun X hX ↦ ⟨X, hX, ?_, Subset.rfl, ?_⟩⟩
    · by_contra hng
      have : 0 < #badParts := card_pos.mpr ⟨X, mem_sdiff.mpr ⟨hX, fun hg ↦ hng (hgood_spec X hg)⟩⟩
      omega
    · simp only [sdiff_self, bot_eq_empty, card_empty, CharP.cast_eq_zero]; positivity
  set t : ℕ := #P.parts
  set b : ℕ := #badParts
  set g : ℕ := #goodParts
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hbt : b + g = t := by
    have := card_sdiff_add_card_inter P.parts goodParts
    rw [inter_eq_right.mpr hsub] at this; exact this
  have ht_pos : 0 < t := by omega
  have hη_lt : η < 1 := by dsimp [η]; nlinarith
  have hg_pos : 0 < g := by
    by_contra hg0
    have hbg : b = t := by omega
    have : (t : ℝ) < η * t := by simpa [b, hbg] using hbad_lt
    nlinarith [show (0 : ℝ) < t from Nat.cast_pos.mpr ht_pos]
  have hg_lt_t : g ≤ t - 1 := by omega
  set n : ℕ := Fintype.card V
  have hdiv_le : n / t + 1 ≤ n / g := by
    rw [Nat.le_div_iff_mul_le hg_pos]
    have ht_le_div : t ≤ n / t := (Nat.le_div_iff_mul_le ht_pos).mpr (by nlinarith)
    have hdiv_mul : n / t * t ≤ n := Nat.div_mul_le_self n t
    have hstep : (n / t + 1) * (t - 1) + n / t = n / t * t + (t - 1) := by
      cases t with | zero => omega | succ t' => simp [Nat.add_mul, Nat.mul_add]; ring
    exact (Nat.mul_le_mul_left _ hg_lt_t).trans (by omega)
  obtain ⟨P', hP'_eq, hP'_card, hP'_parts⟩ :=
    absorb_bad_parts_partition P hP goodParts hsub hg_pos hdiv_le
  refine ⟨P', hP'_eq, hP'_card.le.trans (by omega), fun X' hX' ↦ ?_⟩
  obtain ⟨X, hX, hXX', hX'_nat_le⟩ := hP'_parts X' hX'
  have hXP : X ∈ P.parts := hsub hX
  refine ⟨X, hXP, hgood_spec X hX, hXX', ?_⟩
  have hX'_sdiff : (X' \ X).card = #X' - #X := card_sdiff_of_subset hXX'
  have hX'_le : (#X' : ℝ) ≤ (n : ℝ) / g + 1 := by
    have hdiv : ((n / g : ℕ) : ℝ) ≤ (n : ℝ) / g := Nat.cast_div_le
    linarith [show (#X' : ℝ) ≤ ((n / g : ℕ) : ℝ) + 1 by exact_mod_cast hX'_nat_le]
  have hX_lb_real : (n : ℝ) / t - 1 < #X := by
    have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have havg : n / t ≤ #X := by simpa [n, t, card_univ] using hP.average_le_card_part hXP
    have hlt' : (n : ℝ) < t * (#X + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n ht_pos).trans_le (Nat.mul_le_mul_left t (by omega))
    rw [div_sub_one ht_real_pos.ne', div_lt_iff₀ ht_real_pos]; linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have ht_gt_inv_eta : 1 / η < t := by
    have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb_pos
    rw [div_lt_iff₀ hη_pos]; linarith
  have hnt_ge : 100 * (t : ℝ) ≤ (n : ℝ) / t := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr ht_pos)]
    exact_mod_cast (by simpa [sq, mul_assoc] using hn_big : 100 * t * t ≤ n)
  have hnt_gt : 100 / η < (n : ℝ) / t := by
    have h100 : 100 / η < 100 * (t : ℝ) := by
      rw [show (100 : ℝ) / η = 100 * (1 / η) by ring]; linarith
    exact h100.trans_le hnt_ge
  have hX'_ge_frac : (99 / 100 : ℝ) * ((n : ℝ) / t) ≤ #X' := by
    have hXX'_real : (#X : ℝ) ≤ #X' := Nat.cast_le.mpr (card_le_card hXX')
    linarith [show (100 : ℝ) ≤ (n : ℝ) / t by
      linarith [show (1 : ℝ) ≤ t from by exact_mod_cast ht_pos]]
  have hg_gt : (1 - η) * t < g := by
    have hbg : (b : ℝ) + g = t := by exact_mod_cast hbt
    linarith
  have hη_le_half : η ≤ 1 / 128 := by dsimp [η]; nlinarith
  have hng_sub_nt : (n : ℝ) / g - (n : ℝ) / t ≤ (128 / 127 : ℝ) * η * ((n : ℝ) / t) := by
    have hg_real_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have h1η_pos : (0 : ℝ) < 1 - η := by linarith
    have hnum : (n : ℝ) / g - (n : ℝ) / t = (n : ℝ) * b / ((g : ℝ) * t) := by
      have hbg : (b : ℝ) + g = t := by exact_mod_cast hbt
      field_simp; rw [← hbg]; ring
    have hdiv_eta : η / (1 - η) ≤ (128 / 127 : ℝ) * η := by
      rw [show η / (1 - η) = (1 / (1 - η)) * η by ring]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ h1η_pos).mpr (by linarith)) hη_pos.le
    have h1 : (n : ℝ) * b / ((g : ℝ) * t) ≤ (n : ℝ) * (η * t) / (((1 - η) * t) * t) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbad_lt.le (Nat.cast_nonneg _))
        (by positivity) (mul_le_mul_of_nonneg_right hg_gt.le (Nat.cast_nonneg _))
    have h2 : (n : ℝ) * (η * t) / (((1 - η) * t) * t) = (η / (1 - η)) * ((n : ℝ) / t) := by
      field_simp
    rw [hnum]
    exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_right hdiv_eta (by positivity))
  have h2_le : (2 : ℝ) ≤ (1 / 50 : ℝ) * η * ((n : ℝ) / t) := by
    have hprod : 100 < η * ((n : ℝ) / t) := by
      calc (100 : ℝ) = η * (100 / η) := by field_simp
        _ < η * ((n : ℝ) / t) := mul_lt_mul_of_pos_left hnt_gt hη_pos
    linarith
  have hnt_le_X' : (n : ℝ) / t ≤ (100 / 99 : ℝ) * #X' := by linarith
  calc (#(X' \ X) : ℝ) = (#X' : ℝ) - #X := by
        rw [hX'_sdiff, Nat.cast_sub (card_le_card hXX')]
    _ ≤ ((n : ℝ) / g - (n : ℝ) / t) + 2 := by linarith
    _ ≤ (128 / 127 : ℝ) * η * ((n : ℝ) / t) + (1 / 50 : ℝ) * η * ((n : ℝ) / t) := by linarith
    _ = (128 / 127 + 1 / 50 : ℝ) * η * ((n : ℝ) / t) := by ring
    _ ≤ (128 / 127 + 1 / 50 : ℝ) * η * ((100 / 99 : ℝ) * #X') := by gcongr
    _ ≤ (ε ^ 2 / 16) * #X' := by
        have hX'_nonneg : 0 ≤ (#X' : ℝ) := Nat.cast_nonneg _
        dsimp [η]; nlinarith [mul_nonneg (sq_nonneg ε) hX'_nonneg]

private lemma conlonFox_numeric_bound {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    let Δ : ℝ := (ε ^ 2 / 32 : ℝ) * ε ^ 3 * (ε ^ 5 / 1000) / 256
    let a : ℕ := Nat.ceil (4 / Δ)
    let K : ℕ := Nat.floor (2 / Δ) + 1
    100 * ((a : ℝ) ^ K) ^ 2 < Real.exp (ε ^ (-(60 : ℝ))) := by
  intro Δ a K
  set x : ℝ := ε⁻¹
  have hx2 : 2 < x := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ hε₀ hε₁
  have hx0 : 0 < x := by linarith
  have hpow_ge (m : ℕ) {c : ℝ} (hc : c ≤ 2 ^ m) : c ≤ x ^ m :=
    hc.trans (pow_le_pow_left₀ (by norm_num) hx2.le m)
  have hΔ_eq : 1 / Δ = 8192000 * x ^ 10 := by dsimp [Δ, x]; field_simp; norm_num
  have h1Δ_le : 1 / Δ ≤ x ^ 33 := by
    have hc1 : (8192000 : ℝ) ≤ x ^ 23 := hpow_ge 23 (by norm_num)
    rw [hΔ_eq]; exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans_eq (by ring)
  have ha_le : (a : ℝ) ≤ x ^ 36 := by
    have hΔ_pos : 0 < Δ := by positivity
    have h4 : 4 / Δ + 1 ≤ 5 * x ^ 33 := by
      have : 1 ≤ x ^ 33 := one_le_pow₀ (by linarith); linarith [show 4 / Δ = 4 * (1 / Δ) by ring]
    have h5 : (5 : ℝ) ≤ x ^ 3 := hpow_ge 3 (by norm_num)
    exact ((Nat.ceil_lt_add_one (by positivity)).le.trans h4).trans
      ((mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by ring))
  have hK_le : (K : ℝ) ≤ x ^ 35 := by
    have hΔ_pos : 0 < Δ := by positivity
    have h3 : 2 / Δ + 1 ≤ 3 * x ^ 33 := by
      have : 1 ≤ x ^ 33 := one_le_pow₀ (by linarith); linarith [show 2 / Δ = 2 * (1 / Δ) by ring]
    have h3' : (3 : ℝ) ≤ x ^ 2 := hpow_ge 2 (by norm_num)
    have hK_eq : (K : ℝ) = (Nat.floor (2 / Δ) : ℝ) + 1 := by push_cast [K]; rfl
    have hK1 : (K : ℝ) ≤ 2 / Δ + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ 2 / Δ)]
    exact (hK1.trans h3).trans ((mul_le_mul_of_nonneg_right h3' (by positivity)).trans_eq (by ring))
  have ha_exp : (a : ℝ) ≤ Real.exp (36 * x) := by
    calc (a : ℝ) ≤ x ^ 36 := ha_le
      _ ≤ (Real.exp x) ^ 36 := pow_le_pow_left₀ hx0.le (by linarith [Real.add_one_le_exp x]) 36
      _ = Real.exp (36 * x) := by rw [← Real.exp_natCast_mul]; norm_num
  have haK_exp : (a : ℝ) ^ K ≤ Real.exp (x ^ 42) := by
    have h36 : (36 : ℝ) ≤ x ^ 6 := hpow_ge 6 (by norm_num)
    calc (a : ℝ) ^ K ≤ (Real.exp (36 * x)) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_exp K
      _ = Real.exp ((K : ℕ) * (36 * x)) := (Real.exp_natCast_mul K (36 * x)).symm
      _ ≤ Real.exp (x ^ 35 * (36 * x)) := by rw [Real.exp_le_exp]; gcongr
      _ ≤ Real.exp (x ^ 42) := by
          rw [Real.exp_le_exp]; calc x ^ 35 * (36 * x) = 36 * x ^ 36 := by ring
            _ ≤ x ^ 6 * x ^ 36 := by gcongr
            _ = x ^ 42 := by ring
  have h100_exp : (100 : ℝ) ≤ Real.exp (x ^ 7) := by
    linarith [hpow_ge 7 (by norm_num : (100 : ℝ) ≤ 2 ^ 7), Real.add_one_le_exp (x ^ 7)]
  have hpow60 : x ^ 7 + 2 * x ^ 42 < x ^ 60 := by
    have h1 : x ^ 7 ≤ x ^ 42 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (3 : ℝ) * x ^ 42 < x ^ 2 * x ^ 42 := by gcongr; nlinarith
    have h3 : x ^ 44 < x ^ 60 := pow_lt_pow_right₀ (by linarith) (by norm_num)
    linarith [show x ^ 2 * x ^ 42 = x ^ 44 by ring]
  have hrpow : ε ^ (-(60 : ℝ)) = x ^ 60 := by
    rw [show (-(60 : ℝ)) = -((60 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε₀.le,
      Real.rpow_natCast]
    dsimp [x]; field_simp
  rw [hrpow]
  calc 100 * ((a : ℝ) ^ K) ^ 2
      ≤ Real.exp (x ^ 7) * (Real.exp (x ^ 42)) ^ 2 := by gcongr
    _ = Real.exp (x ^ 7 + (2 : ℕ) * x ^ 42) := by rw [← Real.exp_natCast_mul, ← Real.exp_add]
    _ < Real.exp (x ^ 60) := by exact_mod_cast Real.exp_lt_exp.mpr hpow60

end Main

/-- The explicit exponent constant `60` appearing in Conlon and Fox's quantitative one-sided
regularity lemma. -/
def conlonFoxConst : ℝ := 60

/-- The Conlon–Fox regularity constant is strictly positive. -/
theorem conlonFoxConst_pos : 0 < conlonFoxConst := by
  norm_num [conlonFoxConst]

private lemma isEpsRegular_singleton_of_const_adj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε₀ : 0 < ε) (u : V) {Y : Finset V} (hY : Y.Nonempty)
    (hconst : (∀ y ∈ Y, G.Adj u y) ∨ (∀ y ∈ Y, ¬ G.Adj u y)) :
    G.IsEpsRegular ε {u} Y := by
  rcases hconst with h_all | h_none
  · refine ⟨singleton_nonempty u, hY, 1 - ε / 2, fun A hA B hB hAc hBc ↦ ?_⟩
    rw [card_singleton, Nat.cast_one, mul_one] at hAc
    obtain rfl | rfl := subset_singleton_iff.mp hA
    · exfalso; simp only [card_empty, Nat.cast_zero] at hAc; linarith
    have hB_ne : B.Nonempty := by
      rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
      nlinarith [show (0 : ℝ) < #Y from Nat.cast_pos.mpr hY.card_pos]
    have hinter : G.interedges {u} B = ({u} : Finset V) ×ˢ B := by
      ext ⟨x, y⟩; simp only [mem_interedges_iff, mem_product, mem_singleton]
      exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, hx ▸ h_all y (hB hy)⟩⟩
    have hd : G.edgeDensity {u} B = 1 := by
      rw [edgeDensity_def, hinter, card_product, card_singleton, one_mul]
      simp [Nat.cast_ne_zero.mpr hB_ne.card_pos.ne']
    rw [hd, Rat.cast_one]; constructor <;> linarith
  · refine ⟨singleton_nonempty u, hY, -(ε / 2), fun A hA B hB hAc _ ↦ ?_⟩
    rw [card_singleton, Nat.cast_one, mul_one] at hAc
    obtain rfl | rfl := subset_singleton_iff.mp hA
    · exfalso; simp only [card_empty, Nat.cast_zero] at hAc; linarith
    have hinter : G.interedges {u} B = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hxy ↦ by
      rw [mem_interedges_iff, mem_singleton] at hxy
      exact h_none y (hB hxy.2.1) (hxy.1 ▸ hxy.2.2)
    have hd : G.edgeDensity {u} B = 0 := by rw [edgeDensity_def, hinter, card_empty]; norm_num
    rw [hd, Rat.cast_zero]; constructor <;> linarith

/-- **Conlon–Fox One-Sided Regularity Lemma** with explicit constant `conlonFoxConst = 60`: for
every `0 < ε < 1 / 2` and every finite simple graph `G` on `V`, there exists an equipartition `P`
of `V` into fewer than `exp (ε ^ (-conlonFoxConst))` parts such that for every `X ∈ P.parts`, there
exists a partition `Q` of `V` into at most `conlonFoxConst / ε` parts such that `(X, Y)` is
`ε`-regular for every `Y ∈ Q.parts`. -/
theorem conlonFox_oneSided_regularity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition ∧ (#P.parts : ℝ) < Real.exp (ε ^ (-conlonFoxConst)) ∧
      ∀ X ∈ P.parts, ∃ Q : Finpartition (Finset.univ : Finset V),
        (#Q.parts : ℝ) ≤ conlonFoxConst / ε ∧ ∀ Y ∈ Q.parts, G.IsEpsRegular ε X Y := by
  by_cases hsmall : (Fintype.card V : ℝ) < Real.exp (ε ^ (-conlonFoxConst))
  · refine ⟨⊥, bot_isEquipartition _, by simpa only [card_bot, card_univ] using hsmall,
        fun X hX ↦ ?_⟩
    obtain ⟨u, -, rfl⟩ := mem_bot_iff.mp hX
    let nbr : Finset V := univ.filter (G.Adj u)
    let Q : Finpartition (univ : Finset V) := Finpartition.splitPartition univ nbr
    refine ⟨Q, ?_, fun Y hY ↦ ?_⟩
    · have h2 : (2 : ℝ) ≤ conlonFoxConst / ε := by
        rw [le_div_iff₀ hε₀, conlonFoxConst]; linarith
      exact (Nat.cast_le.mpr (card_parts_splitPartition_le univ nbr)).trans h2
    · have hY_ne := Q.nonempty_of_mem_parts hY
      have hY_mem : Y ∈ ({nbr, univ \ nbr} : Finset (Finset V)) := by
        dsimp [Q] at hY
        rw [parts_splitPartition, inf_eq_right.mpr (subset_univ nbr)] at hY
        exact (mem_erase.mp hY).2
      rcases mem_insert.mp hY_mem with rfl | hYc
      · exact isEpsRegular_singleton_of_const_adj G hε₀ u hY_ne
          (Or.inl fun y hy ↦ (mem_filter.mp hy).2)
      · rw [mem_singleton.mp hYc] at hY_ne ⊢
        exact isEpsRegular_singleton_of_const_adj G hε₀ u hY_ne
          (Or.inr fun y hy ↦ by simpa [nbr] using (mem_sdiff.mp hy).2)
  · push Not at hsmall
    classical
    have hV_nonempty : Nonempty V := by
      by_contra h_empty; rw [not_nonempty_iff] at h_empty
      simp only [Fintype.card_eq_zero, Nat.cast_zero] at hsmall
      linarith [Real.exp_pos (ε ^ (-conlonFoxConst))]
    set γ : ℝ := ε ^ 5 / 1000
    set η : ℝ := ε ^ 2 / 32
    set Δ : ℝ := η * ε ^ 3 * γ / 256
    set a : ℕ := Nat.ceil (4 / Δ)
    set N : ℕ := Nat.floor (2 / Δ)
    set K : ℕ := N + 1
    have hΔ_pos : 0 < Δ := by positivity
    have hbound : 100 * ((a : ℝ) ^ K) ^ 2 < Real.exp (ε ^ (-conlonFoxConst)) := by
      simpa only [conlonFoxConst] using conlonFox_numeric_bound hε₀ hε₁
    have haK_le_n : a ^ K ≤ Fintype.card V := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) ^ K := by
        exact_mod_cast Nat.one_le_pow K a (Nat.ceil_pos.mpr (by positivity))
      have haK_real : ((a ^ K : ℕ) : ℝ) ≤ 100 * ((a : ℝ) ^ K) ^ 2 := by push_cast; nlinarith
      exact_mod_cast (haK_real.trans hbound.le).trans hsmall
    have hiter : ∀ k ≤ N, ∃ P : Finpartition (univ : Finset V),
        P.IsEquipartition ∧ #P.parts ≤ a ^ k ∧
        ((#(P.parts \ P.parts.filter (G.IsGoodPart ε γ)) : ℝ) < η * #P.parts ∨
          (k : ℝ) * (Δ / 2) ≤ G.oneSidedEnergy P) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨⊤, top_isEquipartition _, ?_, Or.inr ?_⟩
        · simp only [pow_zero]; exact card_le_one.mpr (parts_top_subsingleton _)
        · simp only [Nat.cast_zero, zero_mul]; exact G.oneSidedEnergy_nonneg ⊤
      | succ k ih =>
        obtain ⟨P, hP_eq, hP_card, h_state⟩ := ih (Nat.le_of_succ_le hk)
        let good := P.parts.filter (G.IsGoodPart ε γ)
        by_cases hgood : (#(P.parts \ good) : ℝ) < η * #P.parts
        · exact ⟨P, hP_eq, hP_card.trans (Nat.pow_le_pow_right
            (Nat.ceil_pos.mpr (by positivity)) (Nat.le_succ k)), Or.inl hgood⟩
        · have h_energy := h_state.resolve_left hgood
          have hs_le_n : a * #P.parts ≤ Fintype.card V := by
            calc a * #P.parts ≤ a * a ^ k := Nat.mul_le_mul_left a hP_card
              _ = a ^ (k + 1) := (pow_succ' a k).symm
              _ ≤ a ^ K := Nat.pow_le_pow_right (Nat.ceil_pos.mpr (by positivity))
                  (hk.trans (Nat.le_succ N))
              _ ≤ Fintype.card V := haK_le_n
          obtain ⟨Q, hQ_eq, hQ_card, hQ_energy⟩ := G.oneSidedEnergy_equitabilised_step hP_eq hε₀
            (P.parts \ good) sdiff_subset
            (fun X hX hg ↦ (mem_sdiff.mp hX).2 (mem_filter.mpr ⟨(mem_sdiff.mp hX).1, hg⟩))
            (not_lt.mp hgood) hs_le_n
          refine ⟨Q, hQ_eq, ?_, Or.inr ?_⟩
          · rw [pow_succ']; exact hQ_card.trans_le (Nat.mul_le_mul_left _ hP_card)
          · have hE : G.oneSidedEnergy P + Δ / 2 ≤ G.oneSidedEnergy Q := hQ_energy
            rw [Nat.cast_succ, add_mul, one_mul]; linarith
    obtain ⟨P, hP_eq, hP_card, h_state⟩ := hiter N le_rfl
    let good := P.parts.filter (G.IsGoodPart ε γ)
    have h_few_bad : (#(P.parts \ good) : ℝ) < η * #P.parts := by
      rcases h_state with h | hE
      · exact h
      · by_contra hnot
        have hs_le_n : a * #P.parts ≤ Fintype.card V := by
          calc a * #P.parts ≤ a * a ^ N := Nat.mul_le_mul_left a hP_card
            _ = a ^ K := (pow_succ' a N).symm
            _ ≤ Fintype.card V := haK_le_n
        obtain ⟨Q, -, -, hQ_energy⟩ := G.oneSidedEnergy_equitabilised_step hP_eq hε₀
          (P.parts \ good) sdiff_subset
          (fun X hX hg ↦ (mem_sdiff.mp hX).2 (mem_filter.mpr ⟨(mem_sdiff.mp hX).1, hg⟩))
          (not_lt.mp hnot) hs_le_n
        have hE : G.oneSidedEnergy P + Δ / 2 ≤ G.oneSidedEnergy Q := hQ_energy
        have h1_lt : 1 < ((N : ℝ) + 1) * (Δ / 2) := by
          linarith [(div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (2 / Δ))]
        linarith [G.oneSidedEnergy_le_one Q]
    have ha_pos : 1 ≤ a := Nat.ceil_pos.mpr (by positivity)
    have hP_K : (#P.parts : ℝ) ≤ (a : ℝ) ^ K := by
      exact_mod_cast hP_card.trans (Nat.pow_le_pow_right ha_pos (Nat.le_succ N))
    have hP_lt_exp : (#P.parts : ℝ) < Real.exp (ε ^ (-conlonFoxConst)) := by
      have : (1 : ℝ) ≤ (a : ℝ) ^ K := by exact_mod_cast Nat.one_le_pow K a ha_pos
      nlinarith
    have h100_le_n : 100 * #P.parts ^ 2 ≤ Fintype.card V := by
      have h1 : (100 * #P.parts ^ 2 : ℝ) ≤ 100 * ((a : ℝ) ^ K) ^ 2 := by gcongr
      exact_mod_cast (h1.trans hbound.le).trans hsmall
    obtain ⟨P', hP'_eq, hP'_card, hP'_parts⟩ :=
      absorb_bad_parts G hε₀ hε₁ P hP_eq good (filter_subset _ _)
        (fun X hX ↦ (mem_filter.mp hX).2) h_few_bad h100_le_n
    refine ⟨P', hP'_eq, lt_of_le_of_lt (Nat.cast_le.mpr hP'_card) hP_lt_exp, fun X' hX' ↦ ?_⟩
    obtain ⟨X, hXP, hXgood, hXX', hgrow⟩ := hP'_parts X' hX'
    obtain ⟨Q, hQ_card, hQ_reg⟩ := G.isEpsRegular_of_isGoodPart_extension hε₀ hε₁
      (P.nonempty_of_mem_parts hXP) hXX' hgrow hXgood
    exact ⟨Q, by simpa only [conlonFoxConst] using hQ_card, hQ_reg⟩

universe u in
/-- Existential form of the Conlon–Fox one-sided regularity lemma: there exists an absolute
constant `C > 0` satisfying the one-sided regularity statement across all finite vertex types in
universe `u`. -/
theorem exists_conlonFox_oneSided_regularity_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.IsEquipartition ∧ (#P.parts : ℝ) < Real.exp (ε ^ (-C)) ∧
          ∀ X ∈ P.parts, ∃ Q : Finpartition (Finset.univ : Finset V),
            (#Q.parts : ℝ) ≤ C / ε ∧ ∀ Y ∈ Q.parts, G.IsEpsRegular ε X Y :=
  by
    refine ⟨conlonFoxConst, conlonFoxConst_pos, ?_⟩
    intro V _ _ G _ ε hε₀ hε₁
    exact conlonFox_oneSided_regularity G hε₀ hε₁

end SimpleGraph
