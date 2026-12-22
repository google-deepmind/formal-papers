module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.RandomRamseyRado
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.HypergraphRegularity.KlrContainerProof
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise

/-!
# Sparse Regularity, Kohayakawa–Rödl Lemma, and the Probabilistic KŁR Theorem

This module develops sparse `(ε, p)`-regularity and `(η, b, p)`-upper-uniformity on `SimpleGraph`,
proves the Kohayakawa–Rödl sparse regularity lemma directly under standard Lean axioms via
off-diagonal
size-weighted sparse energy increments and `Finpartition.equitabilise`, proves the canonical
deletion-resilient probabilistic KŁR theorem (Balogh–Morris–Samotij / Saxton–Thomason /
Conlon–Gowers–Samotij–Schacht) directly under standard Lean axioms together with its triangle
specialization,
and establishes base cases under standard Lean axioms and hypothesis-sharpness counterexamples.

## Main declarations

- Sparse regularity & upper-uniformity: `SimpleGraph.sparseDensity`, `SimpleGraph.IsSparseRegular`,
  `SimpleGraph.IsUpperUniform`, `SimpleGraph.irregularSparsePairs`,
  `SimpleGraph.IsUniform.isSparseRegular_one`, `SimpleGraph.IsSparseRegular.isUniform_of_lt`,
  `SimpleGraph.kohayakawa_rodl_sparse_regularity`.
- Probabilistic KŁR theorem: `SimpleGraph.IsKlrGoodOutcome`, `SimpleGraph.klrGoodProb`,
  `SimpleGraph.probabilistic_klr`, `SimpleGraph.probabilistic_klr_triangle`.
- Base cases (under standard Lean axioms) & sharpness: `SimpleGraph.isKlrGoodOutcome_of_n_eq_one`,
  `SimpleGraph.isKlrGoodOutcome_starGraph_fin3`,
  `SimpleGraph.not_isKlrGoodOutcome_of_one_le_beta`,
  `SimpleGraph.not_isKlrGoodOutcome_of_d_le_beta`,
  `SimpleGraph.not_probabilistic_klr_forall_beta`, `SimpleGraph.not_isKlrGoodOutcome_zero_d`,
  `SimpleGraph.klrGoodProb_zero_d_eq_zero`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Sparse Density, `(ε, p)`-Regularity, and `(η, b, p)`-Upper-Uniformity -/

section SparseDefinitions

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `p`-normalized sparse edge density `d_{G, p}(X, Y) = d_G(X, Y) / p`. -/
noncomputable def sparseDensity (p : ℝ) (X Y : Finset V) : ℝ := (G.edgeDensity X Y : ℝ) / p

/-- Definitional equality unfolding `G.sparseDensity p X Y`. -/
lemma sparseDensity_def (p : ℝ) (X Y : Finset V) :
    G.sparseDensity p X Y = (G.edgeDensity X Y : ℝ) / p := by rfl

/-- At `p = 1`, sparse edge density agrees with `G.edgeDensity X Y`. -/
@[simp, grind =] lemma sparseDensity_one (X Y : Finset V) :
    G.sparseDensity 1 X Y = (G.edgeDensity X Y : ℝ) := by simp [sparseDensity_def]

/-- Sparse edge density is symmetric in the vertex sets `X` and `Y`. -/
lemma sparseDensity_comm (p : ℝ) (X Y : Finset V) :
    G.sparseDensity p X Y = G.sparseDensity p Y X := by simp [sparseDensity_def, G.edgeDensity_comm]

/-- Sparse edge density is nonnegative whenever `0 ≤ p`. -/
lemma sparseDensity_nonneg {p : ℝ} (hp : 0 ≤ p) (X Y : Finset V) : 0 ≤ G.sparseDensity p X Y :=
  div_nonneg (Rat.cast_nonneg.mpr (G.edgeDensity_nonneg X Y)) hp

/-- The empty graph has zero sparse density on every pair `(X, Y)`. -/
@[simp, grind =] lemma sparseDensity_bot (p : ℝ) (X Y : Finset V) :
    (⊥ : SimpleGraph V).sparseDensity p X Y = 0 := by
  have h : (⊥ : SimpleGraph V).interedges X Y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx ↦ ((⊥ : SimpleGraph V).mem_interedges_iff.mp hx).2.2
  simp [sparseDensity_def, edgeDensity_def, h]

/-- Sparse density vanishes when the left vertex set is empty. -/
@[simp, grind =] lemma sparseDensity_empty_left (p : ℝ) (Y : Finset V) :
    G.sparseDensity p ∅ Y = 0 := by simp [sparseDensity_def]

/-- Sparse density vanishes when the right vertex set is empty. -/
@[simp, grind =] lemma sparseDensity_empty_right (p : ℝ) (X : Finset V) :
    G.sparseDensity p X ∅ = 0 := by simp [sparseDensity_def]

/-- A pair `(X, Y)` is `(ε, p)`-sparse-regular in `G` if every `X' ⊆ X`, `Y' ⊆ Y` with
`|X'| ≥ ε |X|` and `|Y'| ≥ ε |Y|` satisfies `|d_{G, p}(X', Y') - d_{G, p}(X, Y)| ≤ ε`. -/
def IsSparseRegular (ε p : ℝ) (X Y : Finset V) : Prop :=
  ∀ X' ⊆ X, ∀ Y' ⊆ Y, ε * (#X : ℝ) ≤ (#X' : ℝ) → ε * (#Y : ℝ) ≤ (#Y' : ℝ) →
    |G.sparseDensity p X' Y' - G.sparseDensity p X Y| ≤ ε

/-- Definitional equality unfolding `G.IsSparseRegular ε p X Y`. -/
lemma isSparseRegular_def (ε p : ℝ) (X Y : Finset V) :
    G.IsSparseRegular ε p X Y =
      (∀ X' ⊆ X, ∀ Y' ⊆ Y, ε * (#X : ℝ) ≤ (#X' : ℝ) → ε * (#Y : ℝ) ≤ (#Y' : ℝ) →
        |G.sparseDensity p X' Y' - G.sparseDensity p X Y| ≤ ε) := by rfl

/-- `(ε, p)`-sparse-regularity is symmetric in `(X, Y)`. -/
lemma isSparseRegular_comm (ε p : ℝ) (X Y : Finset V) :
    G.IsSparseRegular ε p X Y ↔ G.IsSparseRegular ε p Y X :=
  ⟨fun h Y' hY' X' hX' hcY hcX ↦ by
      rw [G.sparseDensity_comm p Y' X', G.sparseDensity_comm p Y X]; exact h X' hX' Y' hY' hcX hcY,
    fun h X' hX' Y' hY' hcX hcY ↦ by
      rw [G.sparseDensity_comm p X' Y', G.sparseDensity_comm p X Y]; exact h Y' hY' X' hX' hcY hcX⟩

/-- In the empty graph, every pair `(X, Y)` is `(ε, p)`-sparse-regular for `0 ≤ ε`. -/
lemma isSparseRegular_bot {ε p : ℝ} (hε : 0 ≤ ε) (X Y : Finset V) :
    (⊥ : SimpleGraph V).IsSparseRegular ε p X Y := fun _ _ _ _ _ _ ↦ by simp [hε]

/-- Every pair `(X, Y)` is `(ε, p)`-sparse-regular when `1 ≤ ε`. -/
lemma isSparseRegular_of_one_le {ε p : ℝ} (hε : 1 ≤ ε) (X Y : Finset V) :
    G.IsSparseRegular ε p X Y := fun X' hX' Y' hY' hcX hcY ↦ by
  have h1X : (#X : ℝ) ≤ (#X' : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) #X]
  have h1Y : (#Y : ℝ) ≤ (#Y' : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) #Y]
  rw [eq_of_subset_of_card_le hX' (Nat.cast_le.mp h1X),
    eq_of_subset_of_card_le hY' (Nat.cast_le.mp h1Y), sub_self, abs_zero]; linarith

/-- A finite simple graph `G` is `(η, b, p)`-upper-uniform if every pair of disjoint vertex sets
`U, W` of size at least `η * |V|` has edge density at most `b * p`. -/
def IsUpperUniform [Fintype V] (η b p : ℝ) : Prop :=
  ∀ U W : Finset V, Disjoint U W →
    η * (Fintype.card V : ℝ) ≤ (#U : ℝ) → η * (Fintype.card V : ℝ) ≤ (#W : ℝ) →
    (G.edgeDensity U W : ℝ) ≤ b * p

/-- Definitional equality unfolding `G.IsUpperUniform η b p`. -/
lemma isUpperUniform_def [Fintype V] (η b p : ℝ) :
    G.IsUpperUniform η b p =
      (∀ U W : Finset V, Disjoint U W →
        η * (Fintype.card V : ℝ) ≤ (#U : ℝ) → η * (Fintype.card V : ℝ) ≤ (#W : ℝ) →
        (G.edgeDensity U W : ℝ) ≤ b * p) := by rfl

/-- Every graph is `(η, b, 1)`-upper-uniform whenever `1 ≤ b`. -/
lemma isUpperUniform_one_of_one_le [Fintype V] {η b : ℝ} (hb : 1 ≤ b) :
    G.IsUpperUniform η b 1 := fun U W _ _ _ ↦ by
  rw [mul_one]; exact (Rat.cast_le.mpr (G.edgeDensity_le_one U W)).trans (by simpa using hb)

/-- The empty graph is `(η, b, p)`-upper-uniform whenever `0 ≤ b` and `0 ≤ p`. -/
lemma isUpperUniform_bot [Fintype V] {η b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (⊥ : SimpleGraph V).IsUpperUniform η b p := fun U W _ _ _ ↦ by
  have h : (⊥ : SimpleGraph V).interedges U W = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx ↦ ((⊥ : SimpleGraph V).mem_interedges_iff.mp hx).2.2
  simp [edgeDensity_def, h, mul_nonneg hb hp]

/-- Ordered pairs `(U, W) ∈ P.parts.offDiag` failing `(ε, p)`-sparse-regularity in `G`. -/
noncomputable def irregularSparsePairs [Fintype V] [DecidableEq V] (ε p : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : Finset (Finset V × Finset V) := by
  classical exact P.parts.offDiag.filter fun x ↦ ¬ G.IsSparseRegular ε p x.1 x.2

/-- The empty graph has no `(ε, p)`-irregular off-diagonal pairs for `0 ≤ ε`. -/
lemma irregularSparsePairs_bot [Fintype V] [DecidableEq V] {ε p : ℝ} (hε : 0 ≤ ε)
    (P : Finpartition (Finset.univ : Finset V)) :
    (⊥ : SimpleGraph V).irregularSparsePairs ε p P = ∅ := by
  classical
  exact eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (mem_filter.mp hx).2 (isSparseRegular_bot hε x.1 x.2)

variable {G}

/-- Equivalence characterization of `G.IsSparseRegular ε p X Y`. -/
@[simp, grind =] lemma isSparseRegular_iff {ε p : ℝ} {X Y : Finset V} :
    G.IsSparseRegular ε p X Y ↔
      ∀ X' ⊆ X, ∀ Y' ⊆ Y, ε * (#X : ℝ) ≤ (#X' : ℝ) → ε * (#Y : ℝ) ≤ (#Y' : ℝ) →
        |G.sparseDensity p X' Y' - G.sparseDensity p X Y| ≤ ε := Iff.rfl

/-- Symmetry of `G.IsSparseRegular ε p X Y` in `X` and `Y`. -/
lemma IsSparseRegular.symm {ε p : ℝ} {X Y : Finset V} (h : G.IsSparseRegular ε p X Y) :
    G.IsSparseRegular ε p Y X := (G.isSparseRegular_comm ε p X Y).mp h

/-- Monotonicity of `G.IsSparseRegular ε p X Y` in the tolerance `ε`. -/
lemma IsSparseRegular.mono_eps {ε ε' p : ℝ} {X Y : Finset V} (h : G.IsSparseRegular ε p X Y)
    (hε : ε ≤ ε') : G.IsSparseRegular ε' p X Y := fun X' hX' Y' hY' hcX hcY ↦
  (h X' hX' Y' hY' ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcX)
    ((mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hcY)).trans hε

/-- Bridge from Mathlib's `SimpleGraph.IsUniform` to `SimpleGraph.IsSparseRegular` at `p = 1`. -/
theorem IsUniform.isSparseRegular_one {ε : ℝ} {X Y : Finset V} (h : G.IsUniform ε X Y) :
    G.IsSparseRegular ε 1 X Y := fun _ hX' _ hY' hcX hcY ↦ by
  rw [G.sparseDensity_one, G.sparseDensity_one]
  exact (h hX' hY' (by rwa [mul_comm]) (by rwa [mul_comm])).le

/-- Bridge from `SimpleGraph.IsSparseRegular` at `p = 1` to Mathlib's strict `SimpleGraph.IsUniform`
at any strictly larger tolerance `ε' > ε`. -/
theorem IsSparseRegular.isUniform_of_lt {ε ε' : ℝ} {X Y : Finset V}
    (h : G.IsSparseRegular ε 1 X Y) (hε : ε < ε') : G.IsUniform ε' X Y :=
  fun X' hX' Y' hY' hcX hcY ↦ by
    have hle := h X' hX' Y' hY'
      ((mul_le_mul_of_nonneg_right hε.le (Nat.cast_nonneg _)).trans (by rwa [mul_comm]))
      ((mul_le_mul_of_nonneg_right hε.le (Nat.cast_nonneg _)).trans (by rwa [mul_comm]))
    rw [G.sparseDensity_one, G.sparseDensity_one] at hle; exact hle.trans_lt hε

/-- Equivalence characterization of `G.IsUpperUniform η b p`. -/
@[simp, grind =] lemma isUpperUniform_iff [Fintype V] {η b p : ℝ} :
    G.IsUpperUniform η b p ↔
      ∀ U W : Finset V, Disjoint U W →
        η * (Fintype.card V : ℝ) ≤ (#U : ℝ) → η * (Fintype.card V : ℝ) ≤ (#W : ℝ) →
        (G.edgeDensity U W : ℝ) ≤ b * p := Iff.rfl

/-- Upper-uniformity bounds `G.sparseDensity p U W ≤ b` on large disjoint pairs for `0 < p`. -/
lemma IsUpperUniform.sparseDensity_le [Fintype V] {η b p : ℝ} (h : G.IsUpperUniform η b p)
    (hp : 0 < p) {U W : Finset V} (hd : Disjoint U W) (hU : η * (Fintype.card V : ℝ) ≤ (#U : ℝ))
    (hW : η * (Fintype.card V : ℝ) ≤ (#W : ℝ)) : G.sparseDensity p U W ≤ b := by
  rw [G.sparseDensity_def, div_le_iff₀ hp]; exact h U W hd hU hW

/-- Membership characterization for `G.irregularSparsePairs ε p P`. -/
@[simp, grind =] lemma mem_irregularSparsePairs_iff [Fintype V] [DecidableEq V] {ε p : ℝ}
    {P : Finpartition (Finset.univ : Finset V)} {x : Finset V × Finset V} :
    x ∈ G.irregularSparsePairs ε p P ↔
      x ∈ P.parts.offDiag ∧ ¬ G.IsSparseRegular ε p x.1 x.2 := by
  classical simp [irregularSparsePairs]

/-! #### Nontrivial separation witnesses on `Fin 4` -/

private lemma edgeDensity_top_of_disjoint [DecidableEq V] {A B : Finset V} (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) : (⊤ : SimpleGraph V).edgeDensity A B = 1 := by
  have hinter : (⊤ : SimpleGraph V).interedges A B = A ×ˢ B := by
    ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product, top_adj, ne_eq]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hd.forall_ne_finset ha hb⟩⟩
  rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne') (Nat.cast_ne_zero.mpr hB.card_pos.ne')

/-- Positive witness on `Fin 4`: the complete graph `K_4` is `(1 / 4, 1)`-sparse-regular on
`({0, 1}, {2, 3})`. -/
theorem isSparseRegular_top_fin4 :
    Nontrivial (Fin 4) ∧ (⊤ : SimpleGraph (Fin 4)).IsSparseRegular (1 / 4) 1 {0, 1} {2, 3} := by
  refine ⟨inferInstance, fun X' hX' Y' hY' hcX hcY ↦ ?_⟩
  have hXpos : (0 : ℝ) < (#X' : ℝ) := by
    rw [show #({0, 1} : Finset (Fin 4)) = 2 by decide] at hcX; push_cast at hcX; linarith
  have hYpos : (0 : ℝ) < (#Y' : ℝ) := by
    rw [show #({2, 3} : Finset (Fin 4)) = 2 by decide] at hcY; push_cast at hcY; linarith
  have hd : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
  rw [sparseDensity_one, sparseDensity_one, edgeDensity_top_of_disjoint (Disjoint.mono hX' hY' hd)
    (card_pos.mp (Nat.cast_pos.mp hXpos)) (card_pos.mp (Nat.cast_pos.mp hYpos)),
    edgeDensity_top_of_disjoint hd (by decide) (by decide)]; norm_num

/-- Negative witness on `Fin 4`: the single-edge graph `{0, 2}` fails `(1 / 2, 1)`-sparse-regularity
on `({0, 1}, {2, 3})`. -/
theorem not_isSparseRegular_singleEdge_fin4 :
    Nontrivial (Fin 4) ∧
      ¬ (SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 2)} : Set (Sym2 (Fin 4)))).IsSparseRegular
        (1 / 2) 1 {0, 1} {2, 3} := by
  refine ⟨inferInstance, fun hreg ↦ ?_⟩
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2)}
  have hstep := hreg {0} (by decide) {2} (by decide) (by norm_num) (by norm_num)
  rw [sparseDensity_one, sparseDensity_one, edgeDensity_def, edgeDensity_def,
    show G.interedges {0} {2} = {(0, 2)} by decide,
    show G.interedges {0, 1} {2, 3} = {(0, 2)} by decide,
    show #({0, 1} : Finset (Fin 4)) = 2 by decide,
    show #({2, 3} : Finset (Fin 4)) = 2 by decide] at hstep
  norm_num at hstep

/-- Positive witness on `Fin 4`: the empty graph is `(1 / 4, 1, 1 / 2)`-upper-uniform. -/
theorem isUpperUniform_bot_fin4 :
    Nontrivial (Fin 4) ∧ (⊥ : SimpleGraph (Fin 4)).IsUpperUniform (1 / 4) 1 (1 / 2) :=
  ⟨inferInstance, isUpperUniform_bot (by norm_num) (by norm_num)⟩

/-- Negative witness on `Fin 4`: the complete graph `K_4` fails `(1 / 4, 1, 1 / 2)`-upper-uniformity
(witnessed by `{0}` and `{1}`). -/
theorem not_isUpperUniform_top_fin4 :
    Nontrivial (Fin 4) ∧ ¬ (⊤ : SimpleGraph (Fin 4)).IsUpperUniform (1 / 4) 1 (1 / 2) := by
  refine ⟨inferInstance, fun hu ↦ ?_⟩
  have hstep := hu {0} {1} (by decide) (by norm_num) (by norm_num)
  rw [edgeDensity_def, show (⊤ : SimpleGraph (Fin 4)).interedges {0} {1} = {(0, 1)} by decide]
    at hstep
  norm_num at hstep

end SparseDefinitions

/-! ### Section 2: standard Lean axioms Kohayakawa–Rödl Sparse Regularity Lemma -/

section KohayakawaRodlHelpers

variable {V : Type*}

private lemma mul_sparseDensity_eq (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    (#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B = (#(G.interedges A B) : ℝ) / p := by
  have hA0 : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hB0 : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  rw [G.sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast]; field_simp

private lemma sum_mul_sparseDensity_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (PU : Finpartition U) (PW : Finpartition W) :
    ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B =
      (#U : ℝ) * (#W : ℝ) * G.sparseDensity p U W := by
  have hlhs : ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B =
      (∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#(G.interedges A B) : ℝ)) / p := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ by
      rw [← div_eq_mul_inv]
      exact mul_sparseDensity_eq G p (PU.nonempty_of_mem_parts hA) (PW.nonempty_of_mem_parts hB)
  have hinter : ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, #(G.interedges A B) = #(G.interedges U W) := by
    rw [← sum_product']
    simpa only [SimpleGraph.interedges] using (Rel.card_interedges_finpartition G.Adj PU PW).symm
  rw [hlhs, mul_sparseDensity_eq G p hU hW]; congr 1; exact_mod_cast hinter

private lemma sum_mul_sparseDensity_sq_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (PU : Finpartition U) (PW : Finpartition W) :
    ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 =
      (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 +
        ∑ A ∈ PU.parts, ∑ B ∈ PW.parts,
          (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - G.sparseDensity p U W) ^ 2 := by
  set d := G.sparseDensity p U W
  have hsum_card : ∑ A ∈ PU.parts, (#A : ℝ) * ∑ B ∈ PW.parts, (#B : ℝ) = (#U : ℝ) * (#W : ℝ) := by
    rw [← sum_mul, show ∑ A ∈ PU.parts, (#A : ℝ) = (#U : ℝ) by exact_mod_cast PU.sum_card_parts,
      show ∑ B ∈ PW.parts, (#B : ℝ) = (#W : ℝ) by exact_mod_cast PW.sum_card_parts]
  have hterm : ∀ A B : Finset V, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - d) ^ 2 =
      (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 -
        2 * d * ((#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B) +
        d ^ 2 * ((#A : ℝ) * (#B : ℝ)) := fun _ _ ↦ by ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_mul_sparseDensity_eq G p hU hW PU PW, hsum_card]; ring

private lemma mul_sparseDensity_sq_le_sum [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (PU : Finpartition U) (PW : Finpartition W) :
    (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 ≤
      ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 := by
  rw [sum_mul_sparseDensity_sq_eq G p hU hW PU PW]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)

private lemma mul_sparseDensity_sq_add_bump_le_sum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (PU : Finpartition U) (PW : Finpartition W)
    {SU SW : Finset (Finset V)} (hSU : SU ⊆ PU.parts) (hSW : SW ⊆ PW.parts)
    (hUs : (SU.biUnion id).Nonempty) (hWs : (SW.biUnion id).Nonempty) :
    (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 +
      (#(SU.biUnion id) : ℝ) * (#(SW.biUnion id) : ℝ) *
        (G.sparseDensity p (SU.biUnion id) (SW.biUnion id) - G.sparseDensity p U W) ^ 2 ≤
      ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 := by
  rw [sum_mul_sparseDensity_sq_eq G p hU hW PU PW]; gcongr
  set Us := SU.biUnion id; set Ws := SW.biUnion id
  set d := G.sparseDensity p U W; set ds := G.sparseDensity p Us Ws
  let PU' : Finpartition Us :=
    ⟨SU, PU.supIndep.subset hSU, sup_eq_biUnion _ _, fun h ↦ PU.bot_notMem (hSU h)⟩
  let PW' : Finpartition Ws :=
    ⟨SW, PW.supIndep.subset hSW, sup_eq_biUnion _ _, fun h ↦ PW.bot_notMem (hSW h)⟩
  have hsub : ∑ A ∈ SU, ∑ B ∈ SW, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - d) ^ 2 ≤
      ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - d) ^ 2 :=
    (sum_le_sum fun _ _ ↦ sum_le_sum_of_subset_of_nonneg hSW fun _ _ _ ↦ by positivity).trans
      (sum_le_sum_of_subset_of_nonneg hSU fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
  have hsum_card : ∑ A ∈ SU, (#A : ℝ) * ∑ B ∈ SW, (#B : ℝ) = (#Us : ℝ) * (#Ws : ℝ) := by
    rw [← sum_mul, show ∑ A ∈ SU, (#A : ℝ) = (#Us : ℝ) by exact_mod_cast PU'.sum_card_parts,
      show ∑ B ∈ SW, (#B : ℝ) = (#Ws : ℝ) by exact_mod_cast PW'.sum_card_parts]
  have hsplit : ∑ A ∈ SU, ∑ B ∈ SW, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - d) ^ 2 =
      (#Us : ℝ) * (#Ws : ℝ) * (ds - d) ^ 2 +
        ∑ A ∈ SU, ∑ B ∈ SW, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - ds) ^ 2 := by
    have hterm : ∀ A B : Finset V, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - d) ^ 2 =
        (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - ds) ^ 2 +
          2 * (ds - d) * ((#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B) +
          ((ds - d) ^ 2 - 2 * (ds - d) * ds) * ((#A : ℝ) * (#B : ℝ)) := fun _ _ ↦ by ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
    rw [sum_mul_sparseDensity_eq G p hUs hWs PU' PW', hsum_card]; ring
  have hnn : 0 ≤ ∑ A ∈ SU, ∑ B ∈ SW, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - ds) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  linarith

private noncomputable def sparseWitnessPair (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε p : ℝ) (U W : Finset V) : Finset V × Finset V := by
  classical
  exact if h : ¬ G.IsSparseRegular ε p U W then
    have hex : ∃ U' ⊆ U, ∃ W' ⊆ W, ε * (#U : ℝ) ≤ (#U' : ℝ) ∧ ε * (#W : ℝ) ≤ (#W' : ℝ) ∧
        ε < |G.sparseDensity p U' W' - G.sparseDensity p U W| := by simpa [IsSparseRegular] using h
    (hex.choose, hex.choose_spec.2.choose)
  else (U, W)

private lemma sparseWitnessPair_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε p : ℝ} {U W : Finset V} (h : ¬ G.IsSparseRegular ε p U W) :
    (sparseWitnessPair G ε p U W).1 ⊆ U ∧ (sparseWitnessPair G ε p U W).2 ⊆ W ∧
      ε * (#U : ℝ) ≤ (#(sparseWitnessPair G ε p U W).1 : ℝ) ∧
      ε * (#W : ℝ) ≤ (#(sparseWitnessPair G ε p U W).2 : ℝ) ∧
      ε < |G.sparseDensity p (sparseWitnessPair G ε p U W).1 (sparseWitnessPair G ε p U W).2 -
        G.sparseDensity p U W| := by
  classical
  have hex : ∃ U' ⊆ U, ∃ W' ⊆ W, ε * (#U : ℝ) ≤ (#U' : ℝ) ∧ ε * (#W : ℝ) ≤ (#W' : ℝ) ∧
      ε < |G.sparseDensity p U' W' - G.sparseDensity p U W| := by simpa [IsSparseRegular] using h
  simp only [sparseWitnessPair, dite_eq_left h]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2.1,
    hex.choose_spec.2.choose_spec.2.2.1, hex.choose_spec.2.choose_spec.2.2.2⟩

private noncomputable def sparseWitness (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε p : ℝ) (U W : Finset V) : Finset V := by
  classical
  exact if WellOrderingRel U W then (sparseWitnessPair G ε p U W).1
    else (sparseWitnessPair G ε p W U).2

private lemma sparseWitness_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε p : ℝ} {U W : Finset V} (hne : U ≠ W) (h : ¬ G.IsSparseRegular ε p U W) :
    sparseWitness G ε p U W ⊆ U ∧ ε * (#U : ℝ) ≤ (#(sparseWitness G ε p U W) : ℝ) ∧
      ε < |G.sparseDensity p (sparseWitness G ε p U W) (sparseWitness G ε p W U) -
        G.sparseDensity p U W| := by
  classical dsimp only [sparseWitness]
  rcases trichotomous_of WellOrderingRel U W with hlt | rfl | hgt
  · rw [ite_eq_left hlt, ite_eq_right (asymm hlt)]
    have hs := sparseWitnessPair_spec G h; exact ⟨hs.1, hs.2.2.1, hs.2.2.2.2⟩
  · exact absurd rfl hne
  · rw [ite_eq_right (asymm hgt), ite_eq_left hgt,
      G.sparseDensity_comm p _ _, G.sparseDensity_comm p U W]
    have hs := sparseWitnessPair_spec G (fun h0 ↦ h h0.symm); exact ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

private lemma exists_superset_card_max {D U : Finset V} (hDU : D ⊆ U) {k : ℕ} (hk : k ≤ #U) :
    ∃ D' : Finset V, D ⊆ D' ∧ D' ⊆ U ∧ #D' = max #D k := by
  classical
  by_cases hle : k ≤ #D
  · exact ⟨D, Subset.rfl, hDU, by omega⟩
  · obtain ⟨E, hEU, hEk⟩ := exists_subset_card_eq (show k - #D ≤ #(U \ D) by
      rw [card_sdiff_of_subset hDU]; omega)
    refine ⟨D ∪ E, subset_union_left, union_subset hDU (hEU.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint (Disjoint.mono_right hEU disjoint_sdiff_self_right), hEk]; omega

end KohayakawaRodlHelpers

section KohayakawaRodl

variable {V : Type*} [Fintype V]

/-- Off-diagonal size-weighted sparse energy of a partition `P`: monotone under arbitrary
refinements and bounded by `b ^ 2` directly from `(η, b, p)`-upper-uniformity on disjoint parts. -/
private noncomputable def sparseEnergy [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  (∑ U ∈ P.parts, ∑ W ∈ P.parts,
    if U ≠ W then (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 else 0) /
    (Fintype.card V : ℝ) ^ 2

private lemma sparseEnergy_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : 0 ≤ sparseEnergy G p P :=
  div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (sq_nonneg _)

private lemma sparseEnergy_le_sq_of_upperUniform [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {η b p : ℝ} (hU : G.IsUpperUniform η b p) (hp : 0 < p)
    {P : Finpartition (Finset.univ : Finset V)}
    (hsize : ∀ U ∈ P.parts, η * (Fintype.card V : ℝ) ≤ (#U : ℝ)) :
    sparseEnergy G p P ≤ b ^ 2 := by
  by_cases hV : Fintype.card V = 0
  · simp [sparseEnergy, hV, sq_nonneg b]
  rw [sparseEnergy, div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)))]
  have hsum_card : ∑ U ∈ P.parts, (#U : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast P.sum_card_parts.trans card_univ
  calc ∑ U ∈ P.parts, ∑ W ∈ P.parts,
        (if U ≠ W then (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 else 0)
      ≤ ∑ U ∈ P.parts, ∑ W ∈ P.parts, (#U : ℝ) * (#W : ℝ) * b ^ 2 :=
        sum_le_sum fun U hU' ↦ sum_le_sum fun W hW' ↦ by
          split_ifs with hne
          · have hd : G.sparseDensity p U W ≤ b :=
              hU.sparseDensity_le hp (P.disjoint hU' hW' hne) (hsize U hU') (hsize W hW')
            exact mul_le_mul_of_nonneg_left
              (by nlinarith only [G.sparseDensity_nonneg hp.le U W, hd]) (by positivity)
          · positivity
    _ = ((∑ U ∈ P.parts, (#U : ℝ)) * (∑ W ∈ P.parts, (#W : ℝ))) * b ^ 2 := by
        simp_rw [← sum_mul, ← mul_sum, ← sum_mul]
    _ = b ^ 2 * (Fintype.card V : ℝ) ^ 2 := by rw [hsum_card]; ring

private lemma interedges_sdiff_div_p_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {η b p ε : ℝ} (hU_unif : G.IsUpperUniform η b p) (hp : 0 < p) (hb : 1 ≤ b) (hε0 : 0 < ε)
    {U W A B D : Finset V} (hdisj : Disjoint U W) (hDA : D ⊆ A) (hAU : A ⊆ U) (hBW : B ⊆ W)
    (hB_ne : B.Nonempty) (hη_ge : 2 ≤ η * (Fintype.card V : ℝ))
    (hηA : 2 * η * (Fintype.card V : ℝ) ≤ (ε / (16 * b)) * (#A : ℝ))
    (hB_η : η * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hD : (#D : ℝ) ≤ (ε / (32 * b)) * (#A : ℝ)) (hceil : ⌈η * (Fintype.card V : ℝ)⌉₊ ≤ #U) :
    (#(G.interedges D B) : ℝ) / p ≤ (ε / 16) * ((#A : ℝ) * (#B : ℝ)) := by
  obtain ⟨D', hDD', hD'U, hD'card⟩ := exists_superset_card_max (hDA.trans hAU) hceil
  have hD'_η : η * (Fintype.card V : ℝ) ≤ (#D' : ℝ) := by
    rw [hD'card]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right #D _)
  have hD'_pos : (0 : ℝ) < (#D' : ℝ) := by linarith only [hη_ge, hD'_η]
  have hD'_le : (#D' : ℝ) ≤ (ε / (16 * b)) * (#A : ℝ) := by
    have hcl : (⌈η * (Fintype.card V : ℝ)⌉₊ : ℝ) ≤ 2 * η * (Fintype.card V : ℝ) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ η * (Fintype.card V : ℝ) by linarith only [hη_ge])
      linarith only [this, hη_ge]
    rw [hD'card, Nat.cast_max]
    exact max_le (hD.trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Nat.cast_nonneg _)))
      (hcl.trans hηA)
  have he_le : (#(G.interedges D B) : ℝ) / p ≤ (#(G.interedges D' B) : ℝ) / p :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (G.interedges_mono hDD' Subset.rfl)) hp.le
  have he_D' : (#(G.interedges D' B) : ℝ) / p ≤ b * (#D' : ℝ) * (#B : ℝ) := by
    rw [← mul_sparseDensity_eq G p (card_pos.mp (Nat.cast_pos.mp hD'_pos)) hB_ne]
    nlinarith only [hU_unif.sparseDensity_le hp (Disjoint.mono hD'U hBW hdisj) hD'_η hB_η,
      mul_nonneg hD'_pos.le (Nat.cast_nonneg (α := ℝ) #B)]
  have hbD' : b * (#D' : ℝ) ≤ (ε / 16) * (#A : ℝ) :=
    (mul_le_mul_of_nonneg_left hD'_le (by linarith only [hb])).trans_eq (by field_simp)
  linarith only [he_le, he_D', mul_le_mul_of_nonneg_right hbD' (Nat.cast_nonneg (α := ℝ) #B)]

private lemma abs_sparseDensity_sub_le_of_upperUniform [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {η b p ε : ℝ} (hU_unif : G.IsUpperUniform η b p) (hp : 0 < p) (hb : 1 ≤ b)
    (hε0 : 0 < ε) {U W U' W' Us Ws : Finset V} (hdisj : Disjoint U W)
    (hUs_sub : Us ⊆ U') (hU'_sub : U' ⊆ U) (hWs_sub : Ws ⊆ W') (hW'_sub : W' ⊆ W)
    (hUs_ne : Us.Nonempty) (hWs_ne : Ws.Nonempty) (hη_ge : 2 ≤ η * (Fintype.card V : ℝ))
    (hηU : 2 * η * (Fintype.card V : ℝ) ≤ (ε / (16 * b)) * (#U' : ℝ))
    (hηW : 2 * η * (Fintype.card V : ℝ) ≤ (ε / (16 * b)) * (#W' : ℝ))
    (hW'_η : η * (Fintype.card V : ℝ) ≤ (#W' : ℝ))
    (hUs_η : η * (Fintype.card V : ℝ) ≤ (#Us : ℝ)) (hWs_η : η * (Fintype.card V : ℝ) ≤ (#Ws : ℝ))
    (hΔU : (#(U' \ Us) : ℝ) ≤ (ε / (32 * b)) * (#U' : ℝ))
    (hΔW : (#(W' \ Ws) : ℝ) ≤ (ε / (32 * b)) * (#W' : ℝ))
    (hceilU : ⌈η * (Fintype.card V : ℝ)⌉₊ ≤ #U) (hceilW : ⌈η * (Fintype.card V : ℝ)⌉₊ ≤ #W) :
    |G.sparseDensity p U' W' - G.sparseDensity p Us Ws| ≤ ε / 2 := by
  have hU'_ne := hUs_ne.mono hUs_sub; have hW'_ne := hWs_ne.mono hWs_sub
  have hU'pos : (0 : ℝ) < (#U' : ℝ) := Nat.cast_pos.mpr hU'_ne.card_pos
  have hW'pos : (0 : ℝ) < (#W' : ℝ) := Nat.cast_pos.mpr hW'_ne.card_pos
  have hUspos : (0 : ℝ) < (#Us : ℝ) := Nat.cast_pos.mpr hUs_ne.card_pos
  have hWspos : (0 : ℝ) < (#Ws : ℝ) := Nat.cast_pos.mpr hWs_ne.card_pos
  have hUs_le : (#Us : ℝ) ≤ (#U' : ℝ) := by exact_mod_cast card_le_card hUs_sub
  have hWs_le : (#Ws : ℝ) ≤ (#W' : ℝ) := by exact_mod_cast card_le_card hWs_sub
  have hds_le := hU_unif.sparseDensity_le hp
    (Disjoint.mono (hUs_sub.trans hU'_sub) (hWs_sub.trans hW'_sub) hdisj) hUs_η hWs_η
  have he_1 := interedges_sdiff_div_p_le G hU_unif hp hb hε0 hdisj sdiff_subset hU'_sub hW'_sub
    hW'_ne hη_ge hηU hW'_η hΔU hceilU
  have he_2 : (#(G.interedges Us (W' \ Ws)) : ℝ) / p ≤ (ε / 16) * ((#U' : ℝ) * (#W' : ℝ)) := by
    have : Std.Symm G.Adj := G.symm
    rw [show #(G.interedges Us (W' \ Ws)) = #(G.interedges (W' \ Ws) Us) by
      simpa only [SimpleGraph.interedges] using Rel.card_interedges_comm (r := G.Adj) Us (W' \ Ws)]
    exact (interedges_sdiff_div_p_le G hU_unif hp hb hε0 hdisj.symm sdiff_subset hW'_sub
      (hUs_sub.trans hU'_sub) hUs_ne hη_ge hηW hUs_η hΔW hceilW).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hUs_le, hW'pos]) (by positivity))
  set e' := (#(G.interedges U' W') : ℝ) / p; set es := (#(G.interedges Us Ws) : ℝ) / p
  have he_diff : e' - es ≤ (ε / 8) * ((#U' : ℝ) * (#W' : ℝ)) := by
    have he_sub : G.interedges U' W' ⊆
        G.interedges Us Ws ∪ (G.interedges (U' \ Us) W' ∪ G.interedges Us (W' \ Ws)) := by
      intro ⟨x, y⟩ hxy; rcases G.mem_interedges_iff.mp hxy with ⟨hx, hy, hadj⟩
      by_cases hx' : x ∈ Us
      · by_cases hy' : y ∈ Ws
        · exact mem_union_left _ (G.mem_interedges_iff.mpr ⟨hx', hy', hadj⟩)
        · exact mem_union_right _ (mem_union_right _
            (G.mem_interedges_iff.mpr ⟨hx', mem_sdiff.mpr ⟨hy, hy'⟩, hadj⟩))
      · exact mem_union_right _ (mem_union_left _
          (G.mem_interedges_iff.mpr ⟨mem_sdiff.mpr ⟨hx, hx'⟩, hy, hadj⟩))
    have hnat : #(G.interedges U' W') ≤
        #(G.interedges Us Ws) + #(G.interedges (U' \ Us) W') + #(G.interedges Us (W' \ Ws)) := by
      have h1 := (card_le_card he_sub).trans (card_union_le _ _)
      have h2 := card_union_le (G.interedges (U' \ Us) W') (G.interedges Us (W' \ Ws)); omega
    have hdiv := div_le_div_of_nonneg_right (show (#(G.interedges U' W') : ℝ) ≤
      (#(G.interedges Us Ws) : ℝ) + (#(G.interedges (U' \ Us) W') : ℝ) +
        (#(G.interedges Us (W' \ Ws)) : ℝ) by exact_mod_cast hnat) hp.le
    rw [add_div, add_div] at hdiv; linarith only [hdiv, he_1, he_2]
  have hd'_eq : G.sparseDensity p U' W' = e' / ((#U' : ℝ) * (#W' : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hU'pos.ne' hW'pos.ne'), mul_comm]
    exact mul_sparseDensity_eq G p hU'_ne hW'_ne
  have hds_eq : G.sparseDensity p Us Ws = es / ((#Us : ℝ) * (#Ws : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hUspos.ne' hWspos.ne'), mul_comm]
    exact mul_sparseDensity_eq G p hUs_ne hWs_ne
  have hterm1 : |e' / ((#U' : ℝ) * (#W' : ℝ)) - es / ((#U' : ℝ) * (#W' : ℝ))| ≤ ε / 8 := by
    have he_ge : es ≤ e' := div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (G.interedges_mono hUs_sub hWs_sub)) hp.le
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith only [he_ge]) (mul_pos hU'pos hW'pos).le),
      div_le_iff₀ (mul_pos hU'pos hW'pos)]; exact he_diff
  have hterm2 : |es / ((#U' : ℝ) * (#W' : ℝ)) - es / ((#Us : ℝ) * (#Ws : ℝ))| ≤ ε / 16 := by
    have hprod_le : (#Us : ℝ) * (#Ws : ℝ) ≤ (#U' : ℝ) * (#W' : ℝ) :=
      mul_le_mul hUs_le hWs_le hWspos.le hU'pos.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left
        (div_nonneg (Nat.cast_nonneg _) hp.le) (mul_pos hUspos hWspos) hprod_le)),
      show es / ((#Us : ℝ) * (#Ws : ℝ)) - es / ((#U' : ℝ) * (#W' : ℝ)) = G.sparseDensity p Us Ws *
        (((#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ)) / ((#U' : ℝ) * (#W' : ℝ))) by
          rw [hds_eq]; field_simp]
    have hnum_le : (#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ) ≤
        (ε / (16 * b)) * ((#U' : ℝ) * (#W' : ℝ)) := by
      have hU_s : (#(U' \ Us) : ℝ) + (#Us : ℝ) = (#U' : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hUs_sub
      have hW_s : (#(W' \ Ws) : ℝ) + (#Ws : ℝ) = (#W' : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hWs_sub
      rw [show (#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ) =
        (#(U' \ Us) : ℝ) * (#W' : ℝ) + (#Us : ℝ) * (#(W' \ Ws) : ℝ) by rw [← hU_s, ← hW_s]; ring]
      linarith only [mul_le_mul_of_nonneg_right hΔU hW'pos.le,
        mul_le_mul hUs_le hΔW (Nat.cast_nonneg _) hU'pos.le,
        show (ε / (32 * b) + ε / (32 * b)) * ((#U' : ℝ) * (#W' : ℝ)) =
          (ε / (16 * b)) * ((#U' : ℝ) * (#W' : ℝ)) by ring]
    calc G.sparseDensity p Us Ws *
          (((#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ)) / ((#U' : ℝ) * (#W' : ℝ)))
        ≤ b * (ε / (16 * b)) := mul_le_mul hds_le
          ((div_le_iff₀ (mul_pos hU'pos hW'pos)).mpr hnum_le)
          (div_nonneg (by linarith only [hprod_le]) (mul_pos hU'pos hW'pos).le)
          (by linarith only [hb])
      _ = ε / 16 := by field_simp
  rw [hd'_eq, hds_eq]
  linarith only [abs_sub_le (e' / ((#U' : ℝ) * (#W' : ℝ)))
    (es / ((#U' : ℝ) * (#W' : ℝ))) (es / ((#Us : ℝ) * (#Ws : ℝ))), hterm1, hterm2, hε0]

/-- One refinement-equitabilisation step for Kohayakawa–Rödl: increases `sparseEnergy` by at least
`ε ^ 5 / 128` while preserving equipartition and controlling `#R.parts = t * (M * 2 ^ t)`. -/
private lemma exists_sparse_energy_increment [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε b p η : ℝ} {M T : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hb : 1 ≤ b)
    (hp : 0 < p) (hM : 32 * b / ε ^ 2 ≤ (M : ℝ)) (hM1 : 1 ≤ M)
    (hη_eq : η = ε ^ 2 / (64 * b * (T : ℝ))) (hT1 : 1 ≤ T)
    (hcard_low : 4 * T ≤ Fintype.card V) (hcard_η : 2 / η ≤ (Fintype.card V : ℝ))
    (hU_unif : G.IsUpperUniform η b p) {P : Finpartition (Finset.univ : Finset V)}
    (hPeq : P.IsEquipartition) (ht2 : 2 ≤ #P.parts)
    (hstep_le : #P.parts * (M * 2 ^ #P.parts) ≤ T)
    (hirr : ε * (#P.parts.offDiag : ℝ) < (#(G.irregularSparsePairs ε p P) : ℝ)) :
    ∃ R : Finpartition (Finset.univ : Finset V),
      R.IsEquipartition ∧ #R.parts = #P.parts * (M * 2 ^ #P.parts) ∧
        sparseEnergy G p P + ε ^ 5 / 128 ≤ sparseEnergy G p R := by
  classical
  set n := Fintype.card V; set t := #P.parts; set L := M * 2 ^ t
  have hLpos : 0 < L := mul_pos (by omega) (by positivity)
  have htT : t ≤ T := (Nat.le_mul_of_pos_right t hLpos).trans hstep_le
  set c := n / t; set m := c / L; set r := c % L
  have hc4 : 4 ≤ c := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have := (Nat.mul_le_mul_left 4 htT).trans hcard_low; linarith)
  have hm4 : 4 ≤ m := by
    change 4 ≤ n / t / L; rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (mul_pos (by omega) hLpos)).mpr (by
      have := (Nat.mul_le_mul_left 4 hstep_le).trans hcard_low; linarith)
  have hcard_part : ∀ U ∈ P.parts, #U = c ∨ #U = c + 1 := fun U hU ↦ by
    simpa only [card_univ] using hPeq.card_parts_eq_average hU
  let Wfam : Finset V → Finset (Finset V) := fun U ↦
    (P.parts.filter fun W ↦ U ≠ W ∧ ¬ G.IsSparseRegular ε p U W).image (sparseWitness G ε p U)
  have hchunk_exists : ∀ U ∈ P.parts, ∃ RU : Finpartition U,
      (∀ A ∈ RU.parts, #A = m ∨ #A = m + 1) ∧ #RU.parts = L ∧
      (∀ B ∈ (Finpartition.atomise U (Wfam U)).parts,
        #(B \ {A ∈ RU.parts | A ⊆ B}.biUnion id) ≤ m) := fun U hU ↦ by
    have hr_lt : r < L := Nat.mod_lt c hLpos; have hdm : L * m + r = c := Nat.div_add_mod c L
    let beq := if #U = c then r else r + 1
    have hbeq_le : beq ≤ L := by dsimp [beq]; split_ifs <;> omega
    have hsum : (L - beq) * m + beq * (m + 1) = #U := by
      rw [Nat.sub_mul, mul_add, mul_one, ← add_assoc,
        Nat.sub_add_cancel (Nat.mul_le_mul_right m hbeq_le)]
      rcases hcard_part U hU with hUc | hUc1
      · simp [beq, hUc, hdm]
      · simp [beq, hUc1, ← add_assoc, hdm]
    refine ⟨(Finpartition.atomise U (Wfam U)).equitabilise hsum,
      fun _ hA ↦ Finpartition.card_eq_of_mem_parts_equitabilise hA, ?_,
      fun _ hB ↦ Finpartition.card_parts_equitabilise_subset_le _ hsum hB⟩
    rw [Finpartition.card_parts_equitabilise _ hsum (by omega)]; omega
  let Rpart : ∀ U ∈ P.parts, Finpartition U := fun U hU ↦ (hchunk_exists U hU).choose
  let R : Finpartition (Finset.univ : Finset V) := P.bind Rpart
  have hReq : R.IsEquipartition := by
    rw [Finpartition.IsEquipartition, Set.equitableOn_iff_exists_eq_eq_add_one]
    exact ⟨m, fun A hA ↦ let ⟨U, hU, hAU⟩ := Finpartition.mem_bind.mp hA
      (hchunk_exists U hU).choose_spec.1 A hAU⟩
  have hRcard : #R.parts = t * L := by
    rw [Finpartition.card_bind, sum_congr rfl fun U _ ↦
        (hchunk_exists U.val U.property).choose_spec.2.1,
      sum_const, card_attach, smul_eq_mul]
  have hR_sum : ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach,
        (if U.val ≠ W.val then ∑ A ∈ (Rpart U.val U.property).parts, ∑ B ∈
            (Rpart W.val W.property).parts,
            (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0) ≤
      ∑ A ∈ R.parts, ∑ B ∈ R.parts,
        if A ≠ B then (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0 := by
    have hdisj : Set.PairwiseDisjoint (P.parts.attach : Set {U // U ∈ P.parts})
        (fun U ↦ (Rpart U.val U.property).parts) := fun U _ W _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro A hAU hAW
      obtain ⟨x, hxA⟩ := (Rpart U.val U.property).nonempty_of_mem_parts hAU
      exact hne (Subtype.ext (P.eq_of_mem_parts U.property W.property
        ((Rpart U.val U.property).le hAU hxA) ((Rpart W.val W.property).le hAW hxA)))
    rw [show ∑ A ∈ R.parts, ∑ B ∈ R.parts,
          (if A ≠ B then (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0) =
        ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach,
          ∑ A ∈ (Rpart U.val U.property).parts, ∑ B ∈ (Rpart W.val W.property).parts,
            if A ≠ B then (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0 by
      change ∑ A ∈ P.parts.attach.biUnion fun U ↦ (Rpart U.val U.property).parts,
        ∑ B ∈ P.parts.attach.biUnion fun U ↦ (Rpart U.val U.property).parts, _ = _
      rw [sum_biUnion hdisj]
      exact sum_congr rfl fun U _ ↦ by rw [sum_congr rfl fun A _ ↦ sum_biUnion hdisj, sum_comm]]
    refine sum_le_sum fun U _ ↦ sum_le_sum fun W _ ↦ ?_
    split_ifs with hne
    · refine sum_le_sum fun A hA ↦ sum_le_sum fun B hB ↦ ?_
      rw [ite_eq_left fun hEq ↦ by
        obtain ⟨x, hx⟩ := (Rpart U.val U.property).nonempty_of_mem_parts hA
        exact Finset.disjoint_left.mp (P.disjoint U.property W.property hne)
          ((Rpart U.val U.property).le hA hx) ((Rpart W.val W.property).le (hEq ▸ hB) hx)]
    · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hηpos : 0 < η := by rw [hη_eq]; positivity
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ge : (n : ℝ) / (2 * (t : ℝ)) ≤ (c : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show n ≤ c * (2 * t) by
      have h1 : t * c + n % t = n := Nat.div_add_mod n t
      have h2 := Nat.mod_lt n (show 0 < t by omega)
      have h3 : t ≤ t * c := Nat.le_mul_of_pos_right t (by omega); nlinarith only [h1, h2, h3])
  have hm_le : (m : ℝ) ≤ (c : ℝ) / ((M : ℝ) * (2 : ℝ) ^ t) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast (Nat.div_mul_le_self c L)
  have hU_ge_c : ∀ X ∈ P.parts, (c : ℝ) ≤ (#X : ℝ) := fun X hX ↦ by
    rcases hcard_part X hX with h | h <;> exact_mod_cast (by omega : c ≤ #X)
  have hη_ge : 2 ≤ η * (n : ℝ) := by have := (div_le_iff₀ hηpos).mp hcard_η; linarith only [this]
  have hη_part : ∀ X ∈ P.parts, 2 * η * (n : ℝ) ≤ (ε ^ 2 / (16 * b)) * (#X : ℝ) := fun X hX ↦
    calc 2 * η * (n : ℝ) = (ε ^ 2 / (32 * b)) * ((n : ℝ) / (T : ℝ)) := by
          rw [hη_eq]; field_simp; ring
      _ ≤ (ε ^ 2 / (32 * b)) * ((n : ℝ) / (t : ℝ)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hnpos.le htpos (by exact_mod_cast htT)) (by positivity)
      _ = (ε ^ 2 / (16 * b)) * ((n : ℝ) / (2 * (t : ℝ))) := by ring
      _ ≤ (ε ^ 2 / (16 * b)) * (#X : ℝ) :=
          mul_le_mul_of_nonneg_left (hc_ge.trans (hU_ge_c X hX)) (by positivity)
  have hsdiff_bound : ∀ {X Y : Finset V} (hX : X ∈ P.parts) (hY : Y ∈ P.parts),
      X ≠ Y → ¬ G.IsSparseRegular ε p X Y →
        (#(sparseWitness G ε p X Y \
          ({A ∈ (Rpart X hX).parts | A ⊆ sparseWitness G ε p X Y}.biUnion id)) : ℝ) ≤
          (ε / (32 * b)) * (#(sparseWitness G ε p X Y) : ℝ) := fun {X Y} hX hY hXY hirrXY ↦ by
    set X' := sparseWitness G ε p X Y; have hsp := sparseWitness_spec G hXY hirrXY
    have hX'_mem : X' ∈ Wfam X := mem_image.mpr ⟨Y, mem_filter.mpr ⟨hY, hXY, hirrXY⟩, rfl⟩
    have hcov : X' \ ({A ∈ (Rpart X hX).parts | A ⊆ X'}.biUnion id) ⊆
        {B ∈ (Finpartition.atomise X (Wfam X)).parts | B ⊆ X' ∧ B.Nonempty}.biUnion
          fun B ↦ B \ {A ∈ (Rpart X hX).parts | A ⊆ B}.biUnion id := fun x hx ↦ by
      rcases mem_sdiff.mp hx with ⟨hxX', hnot⟩
      rw [← Finpartition.biUnion_filter_atomise hX'_mem hsp.1] at hxX'
      rcases mem_biUnion.mp hxX' with ⟨B, hB, hxB⟩
      refine mem_biUnion.mpr ⟨B, hB, mem_sdiff.mpr ⟨hxB, fun hxA ↦ hnot ?_⟩⟩
      rcases mem_biUnion.mp hxA with ⟨A, hA, hxA'⟩
      exact mem_biUnion.mpr ⟨A, mem_filter.mpr
        ⟨(mem_filter.mp hA).1, (mem_filter.mp hA).2.trans (mem_filter.mp hB).2.1⟩, hxA'⟩
    have hcard_nat : #(X' \ ({A ∈ (Rpart X hX).parts | A ⊆ X'}.biUnion id)) ≤ 2 ^ t * m := by
      refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
      calc ∑ B ∈ {B ∈ (Finpartition.atomise X (Wfam X)).parts | B ⊆ X' ∧ B.Nonempty},
            #(B \ {A ∈ (Rpart X hX).parts | A ⊆ B}.biUnion id)
          ≤ #{B ∈ (Finpartition.atomise X (Wfam X)).parts | B ⊆ X' ∧ B.Nonempty} * m := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun B hB ↦
              (hchunk_exists X hX).choose_spec.2.2 B (filter_subset _ _ hB)
        _ ≤ 2 ^ t * m := Nat.mul_le_mul_right m <| (card_filter_le _ _).trans <|
            Finpartition.card_atomise_le.trans
              (Nat.pow_le_pow_right (by decide) (card_image_le.trans (card_filter_le _ _)))
    have h1M : (1 : ℝ) / (M : ℝ) ≤ ε ^ 2 / (32 * b) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < M by omega)) (by positivity), one_mul]
      linarith only [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hM]
    calc (#(X' \ ({A ∈ (Rpart X hX).parts | A ⊆ X'}.biUnion id)) : ℝ)
        ≤ (2 : ℝ) ^ t * (m : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (2 : ℝ) ^ t * ((c : ℝ) / ((M : ℝ) * (2 : ℝ) ^ t)) := by gcongr
      _ = (1 / (M : ℝ)) * (c : ℝ) := by field_simp
      _ ≤ (ε ^ 2 / (32 * b)) * (#X : ℝ) :=
          mul_le_mul h1M (hU_ge_c X hX) (Nat.cast_nonneg _) (by positivity)
      _ = (ε / (32 * b)) * (ε * (#X : ℝ)) := by ring
      _ ≤ (ε / (32 * b)) * (#X' : ℝ) := mul_le_mul_of_nonneg_left hsp.2.1 (by positivity)
  have hpair_bump : ∀ (U : Finset V) (hU : U ∈ P.parts) (W : Finset V) (hW : W ∈ P.parts),
      U ≠ W → ¬ G.IsSparseRegular ε p U W →
        (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 +
          (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ)) ≤
        ∑ A ∈ (Rpart U hU).parts, ∑ B ∈ (Rpart W hW).parts,
          (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 := fun U hU W hW hne hirrUW ↦ by
    set U' := sparseWitness G ε p U W; set W' := sparseWitness G ε p W U
    set Us := ({A ∈ (Rpart U hU).parts | A ⊆ U'}).biUnion id
    set Ws := ({B ∈ (Rpart W hW).parts | B ⊆ W'}).biUnion id
    have hUs_sub : Us ⊆ U' := biUnion_subset_iff_forall_subset.mpr fun _ hA ↦ (mem_filter.mp hA).2
    have hWs_sub : Ws ⊆ W' := biUnion_subset_iff_forall_subset.mpr fun _ hB ↦ (mem_filter.mp hB).2
    have hU'_s := sparseWitness_spec G hne hirrUW
    have hW'_s := sparseWitness_spec G hne.symm (fun h ↦ hirrUW h.symm)
    have hΔU := hsdiff_bound hU hW hne hirrUW
    have hΔW := hsdiff_bound hW hU hne.symm (fun h ↦ hirrUW h.symm)
    have hhalf : ∀ {A As : Finset V}, As ⊆ A → (#(A \ As) : ℝ) ≤ (ε / (32 * b)) * (#A : ℝ) →
        (1 / 2 : ℝ) * (#A : ℝ) ≤ (#As : ℝ) := fun {A As} hsub hΔ ↦ by
      have hadd : (#(A \ As) : ℝ) + (#As : ℝ) = (#A : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have hc32 : ε / (32 * b) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hε1, hb]
      linarith only [hadd, hΔ, mul_le_mul_of_nonneg_right hc32 (Nat.cast_nonneg (α := ℝ) #A)]
    have hUs_half := hhalf hUs_sub hΔU; have hWs_half := hhalf hWs_sub hΔW
    have hpart_pos : ∀ X ∈ P.parts, (0 : ℝ) < (#X : ℝ) := fun X hX ↦ by
      linarith only [show (0 : ℝ) < (n : ℝ) / (2 * (t : ℝ)) by positivity, hc_ge, hU_ge_c X hX]
    have hUs_ne := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#Us : ℝ) by
      nlinarith only [hε0, hpart_pos U hU, hU'_s.2.1, hUs_half]))
    have hWs_ne := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#Ws : ℝ) by
      nlinarith only [hε0, hpart_pos W hW, hW'_s.2.1, hWs_half]))
    have hη_wit : ∀ {X X' : Finset V}, X ∈ P.parts → ε * (#X : ℝ) ≤ (#X' : ℝ) →
        2 * η * (n : ℝ) ≤ (ε / (16 * b)) * (#X' : ℝ) := fun {X X'} hX hX' ↦
      (hη_part X hX).trans <| (by ring : (ε ^ 2 / (16 * b)) * (#X : ℝ) =
        (ε / (16 * b)) * (ε * (#X : ℝ))) ▸ mul_le_mul_of_nonneg_left hX' (by positivity)
    have hηU := hη_wit hU hU'_s.2.1; have hηW := hη_wit hW hW'_s.2.1
    have hc16 : ε / (16 * b) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hε1, hb]
    have hηU' := hηU.trans (mul_le_mul_of_nonneg_right hc16 (Nat.cast_nonneg _))
    have hηW' := hηW.trans (mul_le_mul_of_nonneg_right hc16 (Nat.cast_nonneg _))
    have hceil_part : ∀ X ∈ P.parts, ⌈η * (n : ℝ)⌉₊ ≤ #X := fun X hX ↦ Nat.ceil_le.mpr <| by
      have hsq : ε ^ 2 / (16 * b) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hε0, hε1, hb]
      linarith only [(hη_part X hX).trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)),
        hη_ge]
    have hclose := abs_sparseDensity_sub_le_of_upperUniform G hU_unif hp hb hε0
      (P.disjoint hU hW hne) hUs_sub hU'_s.1 hWs_sub hW'_s.1 hUs_ne hWs_ne hη_ge hηU hηW
      (by linarith only [hηW', hη_ge]) (by linarith only [hηU', hUs_half, hη_ge])
      (by linarith only [hηW', hWs_half, hη_ge]) hΔU hΔW (hceil_part U hU) (hceil_part W hW)
    have hsq_gap : (ε / 2) ^ 2 ≤ (G.sparseDensity p Us Ws - G.sparseDensity p U W) ^ 2 := by
      rw [← sq_abs (G.sparseDensity p Us Ws - G.sparseDensity p U W)]
      exact pow_le_pow_left₀ (by positivity) (by
        linarith only [hU'_s.2.2, abs_sub_le (G.sparseDensity p U' W')
          (G.sparseDensity p Us Ws) (G.sparseDensity p U W), hclose]) 2
    have hbump := mul_sparseDensity_sq_add_bump_le_sum G p
      (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hW)
      (Rpart U hU) (Rpart W hW) (filter_subset _ _) (filter_subset _ _) hUs_ne hWs_ne
    have hprod_ge : (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ)) ≤
        (#Us : ℝ) * (#Ws : ℝ) * (G.sparseDensity p Us Ws - G.sparseDensity p U W) ^ 2 := by
      have h3 := mul_le_mul
        (show (ε / 2) * (#U : ℝ) ≤ (#Us : ℝ) by linarith only [hU'_s.2.1, hUs_half])
        (show (ε / 2) * (#W : ℝ) ≤ (#Ws : ℝ) by linarith only [hW'_s.2.1, hWs_half])
        (by positivity) (Nat.cast_nonneg _)
      calc (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ))
          = ((ε / 2) * (#U : ℝ)) * ((ε / 2) * (#W : ℝ)) * (ε / 2) ^ 2 := by ring
        _ ≤ (#Us : ℝ) * (#Ws : ℝ) * (G.sparseDensity p Us Ws - G.sparseDensity p U W) ^ 2 :=
            mul_le_mul h3 hsq_gap (by positivity) (by positivity)
    linarith only [hbump, hprod_ge]
  refine ⟨R, hReq, hRcard, ?_⟩
  rw [sparseEnergy, sparseEnergy, le_div_iff₀ (sq_pos_of_pos hnpos), add_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos hnpos).ne']
  let g : Finset V → Finset V → ℝ := fun U W ↦
    if U ≠ W then (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 else 0
  let f : Finset V → Finset V → ℝ := fun U W ↦
    if (U, W) ∈ G.irregularSparsePairs ε p P then (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ)) else 0
  have hsum_P : ∑ U ∈ P.parts, ∑ W ∈ P.parts, g U W =
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, g U.val W.val := by
    rw [← sum_attach P.parts]; exact sum_congr rfl fun _ _ ↦ (sum_attach P.parts _).symm
  have hsum_all : (∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, g U.val W.val) +
      (∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, f U.val W.val) ≤
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach,
        (if U.val ≠ W.val then ∑ A ∈ (Rpart U.val U.property).parts, ∑ B ∈
            (Rpart W.val W.property).parts,
            (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0) := by
    simp_rw [← sum_add_distrib]; refine sum_le_sum fun U _ ↦ sum_le_sum fun W _ ↦ ?_
    dsimp only [g, f]; by_cases hne : U.val ≠ W.val
    · rw [ite_eq_left hne, ite_eq_left hne]; split_ifs with hm
      · exact hpair_bump U.val U.property W.val W.property hne
          (mem_irregularSparsePairs_iff.mp hm).2
      · rw [add_zero]
        exact mul_sparseDensity_sq_le_sum G p (P.nonempty_of_mem_parts U.property)
          (P.nonempty_of_mem_parts W.property) (Rpart U.val U.property) (Rpart W.val W.property)
    · have hnot : (U.val, W.val) ∉ G.irregularSparsePairs ε p P := fun hm ↦
        hne (mem_offDiag.mp (mem_irregularSparsePairs_iff.mp hm).1).2.2
      rw [ite_eq_right hne, ite_eq_right hnot, ite_eq_right hne, add_zero]
  have hsum_bump : (ε ^ 5 / 128) * (n : ℝ) ^ 2 ≤
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, f U.val W.val := by
    rw [show ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, f U.val W.val =
        ∑ x ∈ G.irregularSparsePairs ε p P, (ε ^ 4 / 16) * ((#x.1 : ℝ) * (#x.2 : ℝ)) by
      rw [sum_congr rfl fun U _ ↦ sum_attach P.parts (f U.val),
        sum_attach P.parts (fun U ↦ ∑ W ∈ P.parts, f U W), ← sum_product', ← sum_filter]
      refine sum_congr (Finset.ext fun ⟨U, W⟩ ↦ ?_) fun _ _ ↦ rfl
      rw [mem_filter, mem_product, mem_irregularSparsePairs_iff, mem_offDiag]; tauto]
    have hoff_ge : (t : ℝ) ^ 2 / 2 ≤ (#P.parts.offDiag : ℝ) := by
      rw [offDiag_card]
      have hreal : ((t * t : ℕ) : ℝ) ≤ ((2 * (t * t - t) : ℕ) : ℝ) := by
        exact_mod_cast (show t * t ≤ 2 * (t * t - t) by
          have : 2 * t ≤ t * t := Nat.mul_le_mul_right t ht2; omega)
      push_cast at hreal; linarith only [hreal]
    calc (ε ^ 5 / 128) * (n : ℝ) ^ 2
        = (ε * ((t : ℝ) ^ 2 / 2)) * ((ε ^ 4 / 64) * ((n : ℝ) ^ 2 / (t : ℝ) ^ 2)) := by
          field_simp; ring
      _ ≤ (#(G.irregularSparsePairs ε p P) : ℝ) *
            ((ε ^ 4 / 64) * ((n : ℝ) ^ 2 / (t : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hoff_ge hε0.le).trans hirr.le) (by positivity)
      _ = ∑ _x ∈ G.irregularSparsePairs ε p P, (ε ^ 4 / 64) * ((n : ℝ) ^ 2 / (t : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ G.irregularSparsePairs ε p P, (ε ^ 4 / 16) * ((#x.1 : ℝ) * (#x.2 : ℝ)) :=
          sum_le_sum fun x hx ↦ by
            have hoff := mem_offDiag.mp (mem_irregularSparsePairs_iff.mp hx).1
            have hmul := mul_le_mul (hc_ge.trans (hU_ge_c x.1 hoff.1))
              (hc_ge.trans (hU_ge_c x.2 hoff.2.1)) (by positivity) (Nat.cast_nonneg _)
            calc (ε ^ 4 / 64) * ((n : ℝ) ^ 2 / (t : ℝ) ^ 2)
                = (ε ^ 4 / 16) * (((n : ℝ) / (2 * (t : ℝ))) * ((n : ℝ) / (2 * (t : ℝ)))) := by ring
              _ ≤ (ε ^ 4 / 16) * ((#x.1 : ℝ) * (#x.2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hmul (by positivity)
  rw [hsum_P]; linarith only [hsum_all, hsum_bump, hR_sum]

/-- **Kohayakawa–Rödl Sparse Regularity Lemma** (under standard Lean axioms): for every `ε > 0`,
`1 ≤ b`, and
`1 ≤ t₀`, there exist `η > 0` and `T₁ ≥ t₀` such that every `(η, b, p)`-upper-uniform graph `G`
on `|V| ≥ T₁` vertices (`0 < p ≤ 1`) admits an equipartition `P` with `t₀ ≤ #P.parts ≤ T₁` having
at most `ε * #P.parts.offDiag` irregular ordered pairs. -/
theorem kohayakawa_rodl_sparse_regularity.{u} {ε b : ℝ} {t₀ : ℕ}
    (hε : 0 < ε) (hb : 1 ≤ b) (ht₀ : 1 ≤ t₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ T₁ : ℕ, t₀ ≤ T₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {p : ℝ}, 0 < p → p ≤ 1 → T₁ ≤ Fintype.card V → G.IsUpperUniform η b p →
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.IsEquipartition ∧ t₀ ≤ #P.parts ∧ #P.parts ≤ T₁ ∧
          (#(G.irregularSparsePairs ε p P) : ℝ) ≤ ε * (#P.parts.offDiag : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, t₀, le_rfl, fun {V} _ _ G _ {p} _ _ hcard _ ↦ ?_⟩
    obtain ⟨P, hPeq, hPcard⟩ := Finpartition.exists_equipartition_card_eq
      (Finset.univ : Finset V) (by omega : t₀ ≠ 0) (by rwa [card_univ])
    refine ⟨P, hPeq, hPcard.ge, hPcard.le, ?_⟩
    rw [show G.irregularSparsePairs ε p P = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (mem_irregularSparsePairs_iff.mp hx).2 (G.isSparseRegular_of_one_le hε1 x.1 x.2),
      card_empty, Nat.cast_zero]; positivity
  push Not at hε1
  let M : ℕ := max 1 ⌈32 * b / ε ^ 2⌉₊; let step : ℕ → ℕ := fun t ↦ t * (M * 2 ^ t)
  let K : ℕ := ⌊128 * b ^ 2 / ε ^ 5⌋₊ + 1; let tInit : ℕ := max t₀ 2
  let Tparts : ℕ := step^[K] tInit
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_real : 32 * b / ε ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hstep_ge : ∀ t, t ≤ step t := fun t ↦
    Nat.le_mul_of_pos_right t (mul_pos (by omega) (by positivity))
  have hstep_mono : Monotone step := fun _ _ hab ↦
    Nat.mul_le_mul hab (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) hab))
  have hiter_mono : ∀ {a b}, a ≤ b → step^[a] tInit ≤ step^[b] tInit := fun {a b} hab ↦ by
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rw [Function.iterate_succ_apply']; exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hstep_ge _)
  have hTparts_ge : tInit ≤ Tparts := hiter_mono (Nat.zero_le K)
  have hTpos : (0 : ℝ) < (Tparts : ℝ) := Nat.cast_pos.mpr (by omega)
  let η : ℝ := ε ^ 2 / (64 * b * (Tparts : ℝ))
  have hηpos : 0 < η := by positivity
  let T₁ : ℕ := max Tparts (⌈2 / η⌉₊ + 4 * Tparts)
  refine ⟨η, hηpos, T₁, by omega, fun {V} _ _ G _ {p} hp _ hcard hU_unif ↦ ?_⟩
  have hcard_4T : 4 * Tparts ≤ Fintype.card V :=
    (Nat.le_add_left _ _).trans ((le_max_right _ _).trans hcard)
  have hcard_η : 2 / η ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_add_right _ _).trans ((le_max_right _ _).trans hcard))
  have henergy_le : ∀ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition → #P.parts ≤ Tparts → sparseEnergy G p P ≤ b ^ 2 := fun P hPeq hPsize ↦ by
    refine sparseEnergy_le_sq_of_upperUniform G hU_unif hp fun U hU ↦ ?_
    have hPpos : 0 < #P.parts := card_pos.mpr ⟨U, hU⟩; set c := Fintype.card V / #P.parts
    have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le hPpos).mpr (by
      have := (Nat.mul_le_mul_left 4 hPsize).trans hcard_4T; linarith)
    have hreal : (Fintype.card V : ℝ) ≤ 2 * (#P.parts : ℝ) * (c : ℝ) := by
      exact_mod_cast (show Fintype.card V ≤ 2 * #P.parts * c by
        have h1 : #P.parts * c + Fintype.card V % #P.parts = Fintype.card V := Nat.div_add_mod _ _
        have h2 := Nat.mod_lt (Fintype.card V) hPpos
        have h3 : #P.parts ≤ #P.parts * c := Nat.le_mul_of_pos_right _ hc1
        nlinarith only [h1, h2, h3])
    have hcoef : η * (2 * (#P.parts : ℝ)) ≤ 1 := by
      have hPT : (#P.parts : ℝ) ≤ (Tparts : ℝ) := by exact_mod_cast hPsize
      change (ε ^ 2 / (64 * b * (Tparts : ℝ))) * (2 * (#P.parts : ℝ)) ≤ 1
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith only [mul_le_mul (show ε ^ 2 ≤ 1 by nlinarith only [hε, hε1])
        (show 2 * (#P.parts : ℝ) ≤ 2 * (Tparts : ℝ) by linarith only [hPT]) (by positivity)
        zero_le_one, mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 64 * b by linarith only [hb])
        hTpos.le]
    have hUge : (c : ℝ) ≤ (#U : ℝ) := by
      exact_mod_cast (by simpa only [card_univ] using hPeq.average_le_card_part hU : c ≤ #U)
    linarith only [mul_le_mul_of_nonneg_left hreal hηpos.le,
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) c), hUge]
  have hind : ∀ i ≤ K, ∃ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition ∧ tInit ≤ #P.parts ∧ #P.parts ≤ step^[i] tInit ∧
      ((#(G.irregularSparsePairs ε p P) : ℝ) ≤ ε * (#P.parts.offDiag : ℝ) ∨
        (i : ℝ) * (ε ^ 5 / 128) ≤ sparseEnergy G p P) := fun i hiK ↦ by
    induction i with
    | zero =>
      obtain ⟨P₀, hP₀eq, hP₀card⟩ := Finpartition.exists_equipartition_card_eq
        (Finset.univ : Finset V) (by omega : tInit ≠ 0)
        (by rw [card_univ]; exact hTparts_ge.trans ((le_max_left _ _).trans hcard))
      exact ⟨P₀, hP₀eq, hP₀card.ge, hP₀card.le, Or.inr (by simpa using sparseEnergy_nonneg G p P₀)⟩
    | succ i ih =>
      obtain ⟨P, hPeq, hPlow, hPhigh, hPcase⟩ := ih (Nat.le_of_succ_le hiK)
      by_cases hreg : (#(G.irregularSparsePairs ε p P) : ℝ) ≤ ε * (#P.parts.offDiag : ℝ)
      · exact ⟨P, hPeq, hPlow,
          hPhigh.trans (by rw [Function.iterate_succ_apply']; exact hstep_ge _), Or.inl hreg⟩
      push Not at hreg
      have hstep_le : #P.parts * (M * 2 ^ #P.parts) ≤ Tparts :=
        (hstep_mono hPhigh).trans <| (Function.iterate_succ_apply' step i tInit) ▸ hiter_mono hiK
      obtain ⟨R, hReq, hRcard, hRenergy⟩ := exists_sparse_energy_increment G hε hε1 hb hp
        hM_real hM1 rfl (by omega) hcard_4T hcard_η hU_unif hPeq (by omega) hstep_le hreg
      exact ⟨R, hReq, hPlow.trans (hRcard ▸ hstep_ge _),
        by rw [hRcard, Function.iterate_succ_apply']; exact hstep_mono hPhigh,
        Or.inr (by push_cast; linarith only [hPcase.resolve_left (not_le.mpr hreg), hRenergy])⟩
  obtain ⟨P, hPeq, hPlow, hPhigh, hPcase⟩ := hind K le_rfl
  refine ⟨P, hPeq, (le_max_left t₀ 2).trans hPlow, hPhigh.trans (le_max_left _ _),
    hPcase.resolve_right fun hE ↦ ?_⟩
  have h1 : 128 * b ^ 2 / ε ^ 5 < (K : ℝ) := by
    simpa [K, Nat.cast_add] using Nat.lt_floor_add_one (128 * b ^ 2 / ε ^ 5)
  linarith only [hE, henergy_le P hPeq hPhigh,
    mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < ε ^ 5 / 128 by positivity),
    show (128 * b ^ 2 / ε ^ 5) * (ε ^ 5 / 128) = b ^ 2 by field_simp]

end KohayakawaRodl

/-! ### Section 3: Deletion-Resilient KŁR Property, Megatheorem, and Triangle Corollary -/

section ProbabilisticKlr

/-- Deletion-resilient KŁR canonical embedding property for `F` on `Fin m` inside a host graph `G`
on `Fin (m * n)` at parameters `(ε, d, β, p)`. -/
def IsKlrGoodOutcome {m : ℕ} (F : SimpleGraph (Fin m)) (ε d β : ℝ) (n : ℕ) (p : ℝ)
    (G : SimpleGraph (Fin (m * n))) : Prop :=
  ∀ (V : Fin m → Finset (Fin (m * n))),
    Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
    ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ G →
      (∀ i j : Fin m, F.Adj i j →
        H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) →
      ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
        (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
        ∃ f : Fin m → Fin (m * n),
          (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)

/-- Definitional equality unfolding `F.IsKlrGoodOutcome ε d β n p G`. -/
lemma isKlrGoodOutcome_def {m : ℕ} (F : SimpleGraph (Fin m)) (ε d β : ℝ) (n : ℕ) (p : ℝ)
    (G : SimpleGraph (Fin (m * n))) :
    F.IsKlrGoodOutcome ε d β n p G =
      (∀ (V : Fin m → Finset (Fin (m * n))),
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
        ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ G →
          (∀ i j : Fin m, F.Adj i j →
            H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) →
          ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
            (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
            ∃ f : Fin m → Fin (m * n),
              (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)) := by rfl

/-- Equivalence characterization of `F.IsKlrGoodOutcome ε d β n p G`. -/
@[simp, grind =] lemma isKlrGoodOutcome_iff {m : ℕ} {F : SimpleGraph (Fin m)} {ε d β : ℝ}
    {n : ℕ} {p : ℝ} {G : SimpleGraph (Fin (m * n))} :
    F.IsKlrGoodOutcome ε d β n p G ↔
      ∀ (V : Fin m → Finset (Fin (m * n))),
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
        ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ G →
          (∀ i j : Fin m, F.Adj i j →
            H.IsSparseRegular ε p (V i) (V j) ∧ d ≤ H.sparseDensity p (V i) (V j)) →
          ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
            (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
            ∃ f : Fin m → Fin (m * n),
              (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j) := Iff.rfl

/-- Binomial probability in `G(m * n, p)` that the deletion-resilient KŁR property holds for `F`. -/
noncomputable def klrGoodProb {m : ℕ} (F : SimpleGraph (Fin m)) (ε d β : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
    Set.indicator {E | F.IsKlrGoodOutcome ε d β n p (edgeSampleGraph E)}
      (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset) E

/-- Definitional equality unfolding `F.klrGoodProb ε d β n p`. -/
lemma klrGoodProb_def {m : ℕ} (F : SimpleGraph (Fin m)) (ε d β : ℝ) (n : ℕ) (p : ℝ) :
    F.klrGoodProb ε d β n p =
      ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
        Set.indicator {E | F.IsKlrGoodOutcome ε d β n p (edgeSampleGraph E)}
          (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset) E := by rfl

/-- The KŁR success probability in `G(m * n, p)` is nonnegative for `p ∈ [0, 1]`. -/
theorem klrGoodProb_nonneg {m : ℕ} (F : SimpleGraph (Fin m)) (ε d β : ℝ) (n : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ F.klrGoodProb ε d β n p :=
  sum_nonneg fun E _ ↦ by
    by_cases hE : F.IsKlrGoodOutcome ε d β n p (edgeSampleGraph E)
    · rw [Set.indicator_of_mem hE]; exact Finset.bernoulliWeight_nonneg hp₀ hp₁ _ _
    · rw [Set.indicator_of_notMem hE]

/-- The KŁR success probability in `G(m * n, p)` is at most `1` for `p ∈ [0, 1]`. -/
theorem klrGoodProb_le_one {m : ℕ} (F : SimpleGraph (Fin m)) (ε d β : ℝ) (n : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : F.klrGoodProb ε d β n p ≤ 1 := by
  calc F.klrGoodProb ε d β n p
      ≤ ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
          Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset E :=
        sum_le_sum fun E _ ↦ by
          by_cases hE : F.IsKlrGoodOutcome ε d β n p (edgeSampleGraph E)
          · rw [Set.indicator_of_mem hE]
          · rw [Set.indicator_of_notMem hE]; exact Finset.bernoulliWeight_nonneg hp₀ hp₁ _ _
    _ = 1 := Finset.sum_bernoulliWeight_powerset p _

private lemma edgeSampleGraph_top_edgeFinset (V : Type*) [Fintype V] [DecidableEq V] :
    edgeSampleGraph (⊤ : SimpleGraph V).edgeFinset = (⊤ : SimpleGraph V) := by
  ext u v; simp [edgeSampleGraph_adj]

private lemma bernoulliWeight_one_ne_ground {α : Type*} [DecidableEq α] {ground E : Finset α}
    (hsub : E ∈ ground.powerset) (hne : E ≠ ground) : Finset.bernoulliWeight 1 ground E = 0 := by
  have hdiff : (ground \ E).Nonempty :=
    sdiff_nonempty.mpr fun h ↦ hne (Subset.antisymm (mem_powerset.mp hsub) h)
  rw [Finset.bernoulliWeight_def, sub_self, zero_pow (card_ne_zero.mpr hdiff), mul_zero]

/-- At `p = 1`, `klrGoodProb` equals `1` whenever the complete host graph `⊤` satisfies the
deletion-resilient KŁR property. -/
theorem klrGoodProb_one_eq_one_of_isKlrGoodOutcome {m : ℕ} {F : SimpleGraph (Fin m)}
    {ε d β : ℝ} {n : ℕ} (h : F.IsKlrGoodOutcome ε d β n 1 ⊤) : F.klrGoodProb ε d β n 1 = 1 := by
  rw [klrGoodProb_def, sum_eq_single (⊤ : SimpleGraph (Fin (m * n))).edgeFinset]
  · rw [Set.indicator_of_mem (by rwa [Set.mem_ofPred_eq, edgeSampleGraph_top_edgeFinset]),
      Finset.bernoulliWeight_self, one_pow]
  · intro E hE hne
    by_cases hm : E ∈ {E | F.IsKlrGoodOutcome ε d β n 1 (edgeSampleGraph E)}
    · rw [Set.indicator_of_mem hm, bernoulliWeight_one_ne_ground hE hne]
    · exact Set.indicator_of_notMem hm _
  · exact fun hnot ↦ absurd (mem_powerset_self _) hnot

/-- At `p = 1`, `klrGoodProb` equals `0` whenever the complete host graph `⊤` fails the
deletion-resilient KŁR property. -/
theorem klrGoodProb_one_eq_zero_of_not_isKlrGoodOutcome {m : ℕ} {F : SimpleGraph (Fin m)}
    {ε d β : ℝ} {n : ℕ} (h : ¬ F.IsKlrGoodOutcome ε d β n 1 ⊤) :
    F.klrGoodProb ε d β n 1 = 0 := by
  rw [klrGoodProb_def]; refine sum_eq_zero fun E hE ↦ ?_
  by_cases hEq : E = (⊤ : SimpleGraph (Fin (m * n))).edgeFinset
  · subst hEq
    exact Set.indicator_of_notMem (by rwa [Set.mem_ofPred_eq, edgeSampleGraph_top_edgeFinset]) _
  · by_cases hm : E ∈ {E | F.IsKlrGoodOutcome ε d β n 1 (edgeSampleGraph E)}
    · rw [Set.indicator_of_mem hm, bernoulliWeight_one_ne_ground hE hEq]
    · exact Set.indicator_of_notMem hm _

/-- **Probabilistic KŁR Theorem** (Balogh–Morris–Samotij / Saxton–Thomason /
Conlon–Gowers–Samotij–Schacht): for every pattern graph `F` on `Fin m` with `3 ≤ m` and
`2 ≤ #F.edgeFinset` and every `0 < d ≤ 1`, there exist `β > 0`, `ε > 0`, `C > 0`, and `c₁ > 0`
such that for all `1 ≤ n` and `0 < p ≤ 1` with `C * n ^ (-(1 / m_2(F))) ≤ p`, the random graph
`G(m * n, p)` satisfies the deletion-resilient KŁR property with probability at least
`1 - exp (-c₁ * p * n ^ 2)`. -/
theorem probabilistic_klr {m : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (hF : 2 ≤ #F.edgeFinset)
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ β > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        C * (n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤ F.klrGoodProb ε d β n p := by
  simpa only [klrGoodProb_def, isKlrGoodOutcome_def, isSparseRegular_def, sparseDensity_def] using
    probabilistic_klr_aux hm F hF hd₀ hd₁

/-- The complete graph `⊤` on `Fin 3` converts to `TauCeti.UniformHypergraph.complete 2 (Fin 3)`. -/
lemma toUniformHypergraph_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph =
      TauCeti.UniformHypergraph.complete 2 (Fin 3) := by
  ext e; simp only [mem_toUniformHypergraph_edges, TauCeti.UniformHypergraph.mem_edges_complete,
    isNClique_iff, isClique_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ _ _ hne ↦ hne, h⟩⟩

/-- **Probabilistic KŁR Theorem for Triangles**: specialization of `SimpleGraph.probabilistic_klr`
to `K_3` (`⊤ : SimpleGraph (Fin 3)`), with threshold `C * n ^ (-(1 / 2))`. -/
theorem probabilistic_klr_triangle {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ β > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤
          (⊤ : SimpleGraph (Fin 3)).klrGoodProb ε d β n p := by
  have hm2 : (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph.maxDensity = 2 := by
    rw [toUniformHypergraph_top_fin_three,
      TauCeti.UniformHypergraph.maxDensity_complete_two_fin_three]
  simpa [hm2] using probabilistic_klr (le_rfl : 3 ≤ 3) (⊤ : SimpleGraph (Fin 3))
    (by decide : 2 ≤ #(⊤ : SimpleGraph (Fin 3)).edgeFinset) hd₀ hd₁

end ProbabilisticKlr

/-! ### Section 4: Base Cases (under standard Lean axioms) -/

section BaseCases

/-- Base case (under standard Lean axioms) 1 (`n = 1`): for any `F`, `0 < d`, and `β * p < 1`, every
host graph `G` on
`Fin (m * 1)` satisfies `F.IsKlrGoodOutcome ε d β 1 p G`. -/
theorem isKlrGoodOutcome_of_n_eq_one {m : ℕ} (F : SimpleGraph (Fin m)) {ε d β p : ℝ}
    (hd : 0 < d) (hβp : β * p < 1) (G : SimpleGraph (Fin (m * 1))) :
    F.IsKlrGoodOutcome ε d β 1 p G := by
  intro V _ hcard H _ _ hreg H' _ _ hdel
  have hne : ∀ i, (V i).Nonempty := fun i ↦ card_pos.mp ((hcard i).symm ▸ Nat.one_pos)
  let f : Fin m → Fin (m * 1) := fun i ↦ (hne i).choose
  have hf : ∀ i, f i ∈ V i := fun i ↦ (hne i).choose_spec
  have hEq : H.edgeFinset ⊆ H'.edgeFinset := sdiff_eq_empty_iff_subset.mp <| by
    by_contra h0
    have h1 : (1 : ℝ) ≤ (#(H.edgeFinset \ H'.edgeFinset) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr (ne_empty_iff_nonempty.mp h0))
    simp only [Nat.cast_one, one_pow, mul_one] at hdel; linarith only [h1, hdel, hβp]
  refine ⟨f, hf, fun i j hij ↦ ?_⟩
  have hdens := (hreg i j hij).2
  rw [H.sparseDensity_def, edgeDensity_def, hcard i, hcard j] at hdens
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp (show 0 < #(H.interedges (V i) (V j)) by
    by_contra! h0; simp only [Nat.le_zero.mp h0, Nat.cast_zero, zero_div, Rat.cast_zero] at hdens
    linarith only [hd, hdens])
  rcases H.mem_interedges_iff.mp hxy with ⟨hx, hy, hadj⟩
  have hxEq : x = f i := card_le_one.mp (by rw [hcard i]) x hx (f i) (hf i)
  have hyEq : y = f j := card_le_one.mp (by rw [hcard j]) y hy (f j) (hf j)
  exact mem_edgeFinset.mp (hEq (mem_edgeFinset.mpr
    (show s(f i, f j) ∈ H.edgeSet from hxEq ▸ hyEq ▸ hadj)))

/-- Base case (under standard Lean axioms) 1b: the triangle `K_3` satisfies
`IsKlrGoodOutcome 1 (1 / 2) (1 / 2) 1 1 ⊤`. -/
theorem isKlrGoodOutcome_complete_fin3 :
    (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome 1 (1 / 2) (1 / 2) 1 1 ⊤ :=
  isKlrGoodOutcome_of_n_eq_one (⊤ : SimpleGraph (Fin 3)) (by norm_num) (by norm_num) ⊤

/-- Base case (under standard Lean axioms) 1c: the triangle `K_3` has `klrGoodProb 1 (1 / 2) (1 / 2)
1 1 = 1`. -/
theorem klrGoodProb_complete_fin3_one :
    (⊤ : SimpleGraph (Fin 3)).klrGoodProb 1 (1 / 2) (1 / 2) 1 1 = 1 :=
  klrGoodProb_one_eq_one_of_isKlrGoodOutcome isKlrGoodOutcome_complete_fin3

/-- The 2-edge star `starGraph (0 : Fin 3)` has exactly `2` edges. -/
lemma card_edgeFinset_starGraph_fin3 : #(starGraph (0 : Fin 3)).edgeFinset = 2 := by
  have h := (isTree_starGraph (0 : Fin 3)).card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

/-- Base case (under standard Lean axioms) 2 (deterministic KŁR theorem for `K_{1, 2}`): for all `1
  ≤
n`, `0 < p`,
`ε ≤ 1 / 2`, `β < (d - ε) / 2`, and every host graph `G`, `(starGraph (0 : Fin 3)).IsKlrGoodOutcome`
holds. -/
theorem isKlrGoodOutcome_starGraph_fin3 {ε d β p : ℝ} {n : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (hε_half : ε ≤ 1 / 2) (hβ : β < (d - ε) / 2) (G : SimpleGraph (Fin (3 * n))) :
    (starGraph (0 : Fin 3)).IsKlrGoodOutcome ε d β n p G := by
  classical
  intro V hdisj hcard H _ _ hreg H' _ _ hdel
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn2 : 0 < p * (n : ℝ) ^ 2 := mul_pos hp (sq_pos_of_pos hnpos)
  by_cases hde_nn : 0 ≤ d - ε
  swap
  · nlinarith only [hdel, show β < 0 by linarith only [hβ, hde_nn], hpn2,
      Nat.cast_nonneg (α := ℝ) #(H.edgeFinset \ H'.edgeFinset)]
  by_contra hno
  have hcover : ∀ v ∈ V 0, (∀ w ∈ V 1, ¬ H'.Adj v w) ∨ (∀ w ∈ V 2, ¬ H'.Adj v w) := fun v hv ↦ by
    by_contra hboth; push Not at hboth; obtain ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩ := hboth
    refine hno ⟨![v, w₁, w₂], fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    rcases starGraph_adj.mp hij with ⟨hne, rfl | rfl⟩
    · fin_cases j
      · exact absurd rfl hne
      · exact h1
      · exact h2
    · fin_cases i
      · exact absurd rfl hne
      · exact h1.symm
      · exact h2.symm
  let A₁ := (V 0).filter fun v ↦ ∀ w ∈ V 1, ¬ H'.Adj v w
  let A₂ := (V 0).filter fun v ↦ ∀ w ∈ V 2, ¬ H'.Adj v w
  have hsum_real : (n : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ) := by
    exact_mod_cast (calc n = #(V 0) := (hcard 0).symm
      _ ≤ #(A₁ ∪ A₂) := card_le_card fun v hv ↦ (hcover v hv).elim
          (fun h1 ↦ mem_union_left _ (mem_filter.mpr ⟨hv, h1⟩))
          (fun h2 ↦ mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩))
      _ ≤ #A₁ + #A₂ := card_union_le A₁ A₂)
  have hcontra : ∀ {k : Fin 3} (hk : (starGraph (0 : Fin 3)).Adj 0 k) {A : Finset (Fin (3 * n))},
      A ⊆ V 0 → (n : ℝ) / 2 ≤ (#A : ℝ) → (∀ v ∈ A, ∀ w ∈ V k, ¬ H'.Adj v w) → False := by
    intro k hk A hA_sub hA_ge hno_adj; obtain ⟨hsp, hdens⟩ := hreg 0 k hk
    have hd_ge : d - ε ≤ H.sparseDensity p A (V k) := by
      have hA_e : ε * (#(V 0) : ℝ) ≤ (#A : ℝ) := by
        rw [hcard 0]; linarith only [mul_le_mul_of_nonneg_right hε_half hnpos.le, hA_ge]
      have hVk_e : ε * (#(V k) : ℝ) ≤ (#(V k) : ℝ) := by
        linarith only [mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith only [hε_half])
          (Nat.cast_nonneg #(V k))]
      linarith only [(abs_sub_le_iff.mp (hsp A hA_sub (V k) Subset.rfl hA_e hVk_e)).2, hdens]
    have hAne : A.Nonempty :=
      card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#A : ℝ) by linarith only [hnpos, hA_ge]))
    have hVkne : (V k).Nonempty := card_pos.mp (by rw [hcard k]; omega)
    have hcard_inter : ((d - ε) / 2) * p * (n : ℝ) ^ 2 ≤ (#(H.interedges A (V k)) : ℝ) := by
      have h1 : (d - ε) * ((#A : ℝ) * (#(V k) : ℝ)) ≤ (#(H.interedges A (V k)) : ℝ) / p := by
        rw [← mul_sparseDensity_eq H p hAne hVkne, mul_comm (d - ε)]
        exact mul_le_mul_of_nonneg_left hd_ge (by positivity)
      have h2 : (d - ε) * ((n : ℝ) / 2 * (n : ℝ)) ≤ (d - ε) * ((#A : ℝ) * (#(V k) : ℝ)) := by
        rw [hcard k]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_ge hnpos.le) hde_nn
      linarith only [(le_div_iff₀ hp).mp (h2.trans h1)]
    have hinj : #(H.interedges A (V k)) ≤ #(H.edgeFinset \ H'.edgeFinset) :=
      card_le_card_of_injOn (fun e ↦ s(e.1, e.2))
        (fun ⟨v, w⟩ hvw ↦ let ⟨hvA, hwV, hadjH⟩ := H.mem_interedges_iff.mp hvw
          mem_sdiff.mpr ⟨mem_edgeFinset.mpr hadjH,
            fun h ↦ hno_adj v hvA w hwV (mem_edgeFinset.mp h)⟩)
        (fun ⟨v₁, w₁⟩ h₁ ⟨v₂, w₂⟩ h₂ hEq ↦ by
          rcases H.mem_interedges_iff.mp h₁ with ⟨hv₁, _, _⟩
          rcases H.mem_interedges_iff.mp h₂ with ⟨_, hw₂, _⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd hv₁ (disjoint_right.mp (Disjoint.mono_left hA_sub (hdisj hk.ne)) hw₂))
    have hinj_real : (#(H.interedges A (V k)) : ℝ) ≤ (#(H.edgeFinset \ H'.edgeFinset) : ℝ) := by
      exact_mod_cast hinj
    nlinarith only [hcard_inter, hinj_real, hdel, hβ, hpn2]
  rcases le_or_gt ((n : ℝ) / 2) (#A₁ : ℝ) with h1 | h1
  · exact hcontra (k := 1) (starGraph_center_adj (by decide))
      (filter_subset _ _) h1 fun v hv ↦ (mem_filter.mp hv).2
  · exact hcontra (k := 2) (starGraph_center_adj (by decide))
      (filter_subset _ _) (by linarith only [hsum_real, h1]) fun v hv ↦ (mem_filter.mp hv).2

/-- Base case (under standard Lean axioms) 2b: the 2-edge star `K_{1, 2}` has `klrGoodProb = 1` for
all `1 ≤ n`,
`0 < p`, `ε ≤ 1 / 2`, and `β < (d - ε) / 2`. -/
theorem klrGoodProb_starGraph_fin3_eq_one {ε d β p : ℝ} {n : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (hε_half : ε ≤ 1 / 2) (hβ : β < (d - ε) / 2) :
    (starGraph (0 : Fin 3)).klrGoodProb ε d β n p = 1 := by
  rw [klrGoodProb_def, sum_congr rfl fun E _ ↦
    Set.indicator_of_mem (isKlrGoodOutcome_starGraph_fin3 hn hp hε_half hβ (edgeSampleGraph E)) _,
    Finset.sum_bernoulliWeight_powerset]

end BaseCases

/-! ### Section 5: Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

private def canonicalBlocks (m n : ℕ) (i : Fin m) : Finset (Fin (m * n)) :=
  (Finset.univ : Finset (Fin n)).map
    ⟨fun k ↦ ⟨i.val * n + k.val, by nlinarith [i.isLt, k.isLt]⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma canonicalBlocks_card (m n : ℕ) (i : Fin m) : #(canonicalBlocks m n i) = n := by
  simp [canonicalBlocks]

private lemma canonicalBlocks_pairwise_disjoint (m n : ℕ) :
    Pairwise (fun i j ↦ Disjoint (canonicalBlocks m n i) (canonicalBlocks m n j)) := by
  intro i j hij; rw [Finset.disjoint_left]; intro x hx hx'
  rcases mem_map.mp hx with ⟨a, _, rfl⟩; rcases mem_map.mp hx' with ⟨b, _, hEq⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Nat.not_lt_zero _ a.isLt
  have h1 := congrArg (· / n) (show j.val * n + b.val = i.val * n + a.val from congrArg Fin.val hEq)
  rw [mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero,
    mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt a.isLt, add_zero] at h1
  exact hij (Fin.ext h1.symm)

/-- Sharpness 1a: whenever `F` has an edge `F.Adj i₀ j₀`, `1 ≤ n`, `0 < ε`, `d ≤ 1`, and `1 ≤ β`,
`⊤` fails `IsKlrGoodOutcome ε d β n 1 ⊤`. -/
theorem not_isKlrGoodOutcome_of_one_le_beta {m n : ℕ} {F : SimpleGraph (Fin m)}
    {i₀ j₀ : Fin m} (hedge : F.Adj i₀ j₀) (hn : 1 ≤ n) {ε d β : ℝ}
    (hε : 0 < ε) (hd : d ≤ 1) (hβ : 1 ≤ β) :
    ¬ F.IsKlrGoodOutcome ε d β n 1 ⊤ := by
  classical
  intro hgood
  let V := canonicalBlocks m n
  let badEdges : Set (Sym2 (Fin (m * n))) := {e | ∃ u ∈ V i₀, ∃ v ∈ V j₀, e = s(u, v)}
  let H' : SimpleGraph (Fin (m * n)) := (⊤ : SimpleGraph (Fin (m * n))).deleteEdges badEdges
  have hreg : ∀ i j : Fin m, F.Adj i j →
      (⊤ : SimpleGraph (Fin (m * n))).IsSparseRegular ε 1 (V i) (V j) ∧
        d ≤ (⊤ : SimpleGraph (Fin (m * n))).sparseDensity 1 (V i) (V j) := fun i j hij ↦ by
    have hdisj := canonicalBlocks_pairwise_disjoint m n hij.ne
    have hVine : (V i).Nonempty := card_pos.mp (by rw [canonicalBlocks_card]; omega)
    have hVjne : (V j).Nonempty := card_pos.mp (by rw [canonicalBlocks_card]; omega)
    refine ⟨fun X' hX' Y' hY' hcX hcY ↦ ?_,
      by rw [sparseDensity_one, edgeDensity_top_of_disjoint hdisj hVine hVjne]; simpa using hd⟩
    have hXne : X'.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hε (Nat.cast_pos.mpr hVine.card_pos)).trans_le hcX))
    have hYne : Y'.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hε (Nat.cast_pos.mpr hVjne.card_pos)).trans_le hcY))
    rw [sparseDensity_one, sparseDensity_one,
      edgeDensity_top_of_disjoint (Disjoint.mono hX' hY' hdisj) hXne hYne,
      edgeDensity_top_of_disjoint hdisj hVine hVjne, sub_self, abs_zero]; exact hε.le
  have hdel_sub : (⊤ : SimpleGraph (Fin (m * n))).edgeFinset \ H'.edgeFinset ⊆
      (V i₀ ×ˢ V j₀).image (fun p ↦ s(p.1, p.2)) := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨heTop, heNot⟩; rw [mem_edgeFinset] at heTop heNot
    have heBad : e ∈ badEdges := by
      by_contra hnb; exact heNot (by rw [edgeSet_deleteEdges]; exact ⟨heTop, hnb⟩)
    rcases heBad with ⟨u, hu, v, hv, rfl⟩
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hdel_card : (#((⊤ : SimpleGraph (Fin (m * n))).edgeFinset \ H'.edgeFinset) : ℝ) ≤
      β * 1 * (n : ℝ) ^ 2 := by
    have hreal : (#((⊤ : SimpleGraph (Fin (m * n))).edgeFinset \ H'.edgeFinset) : ℝ) ≤
        ((n * n : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hdel_sub).trans <| card_image_le.trans <| by
        rw [card_product, canonicalBlocks_card, canonicalBlocks_card]
    push_cast at hreal; nlinarith only [hreal, hβ, sq_nonneg (n : ℝ)]
  obtain ⟨f, hfV, hfAdj⟩ := hgood V (canonicalBlocks_pairwise_disjoint m n)
    (canonicalBlocks_card m n) ⊤ le_rfl hreg H' (deleteEdges_le _) hdel_card
  exact (deleteEdges_adj.mp (hfAdj i₀ j₀ hedge)).2 ⟨f i₀, hfV i₀, f j₀, hfV j₀, rfl⟩

/-- Sharpness 1b (exact `d ≤ β` obstruction at `d = 1 / 2` on `K_3`, `n = 2`, `p = 1`, `ε = 1 / 2`):
deleting the `2 = (1 / 2) * 2 ^ 2` edges of a `(1 / 2, 1)`-regular density-`1 / 2` matching
between `V 0` and `V 1` destroys every canonical triangle. -/
theorem not_isKlrGoodOutcome_of_d_le_beta {β : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsKlrGoodOutcome (1 / 2) (1 / 2) β 2 1 ⊤ := by
  classical
  intro hgood
  let V : Fin 3 → Finset (Fin (3 * 2)) := canonicalBlocks 3 2
  let H : SimpleGraph (Fin (3 * 2)) :=
    { Adj := fun u v ↦ u.val / 2 ≠ v.val / 2 ∧ u.val % 2 = v.val % 2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hmem_V : ∀ (i : Fin 3) (x : Fin (3 * 2)), x ∈ V i ↔ x.val / 2 = i.val := fun i x ↦ by
    simp only [V, canonicalBlocks, mem_map, mem_univ, true_and]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨⟨x.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
    · have := congrArg Fin.val hk; change i.val * 2 + k.val = x.val at this; omega
    · exact Fin.ext (show i.val * 2 + x.val % 2 = x.val by omega)
  have hreg : ∀ i j : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj i j →
      H.IsSparseRegular (1 / 2) 1 (V i) (V j) ∧ 1 / 2 ≤ H.sparseDensity 1 (V i) (V j) := by
    intro i j hij
    have hcard_inter : #(H.interedges (V i) (V j)) = 2 := by
      have hbij : #(H.interedges (V i) (V j)) = #(Finset.univ : Finset (Fin 2)) :=
        card_bij (fun e _ ↦ ⟨e.1.val % 2, Nat.mod_lt _ (by decide)⟩) (fun _ _ ↦ mem_univ _)
          (fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq ↦ by
            rcases H.mem_interedges_iff.mp h₁ with ⟨hu₁, hv₁, _, hm₁⟩
            rcases H.mem_interedges_iff.mp h₂ with ⟨hu₂, hv₂, _, hm₂⟩
            change u₁.val % 2 = v₁.val % 2 at hm₁; change u₂.val % 2 = v₂.val % 2 at hm₂
            have hmod : u₁.val % 2 = u₂.val % 2 := congrArg Fin.val hEq
            exact Prod.ext
              (Fin.ext (by rw [← Nat.div_add_mod u₁.val 2, ← Nat.div_add_mod u₂.val 2,
                (hmem_V i u₁).mp hu₁, (hmem_V i u₂).mp hu₂, hmod]))
              (Fin.ext (by rw [← Nat.div_add_mod v₁.val 2, ← Nat.div_add_mod v₂.val 2,
                (hmem_V j v₁).mp hv₁, (hmem_V j v₂).mp hv₂, ← hm₁, ← hm₂, hmod])))
          (fun k _ ↦ ⟨(⟨i.val * 2 + k.val, by omega⟩, ⟨j.val * 2 + k.val, by omega⟩),
            H.mem_interedges_iff.mpr ⟨(hmem_V i _).mpr (by dsimp; omega),
              (hmem_V j _).mpr (by dsimp; omega),
              by dsimp [H]; have : i.val ≠ j.val := Fin.val_ne_of_ne hij; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      simpa using hbij
    have hd_full : (H.edgeDensity (V i) (V j) : ℝ) = 1 / 2 := by
      rw [edgeDensity_def, hcard_inter, canonicalBlocks_card, canonicalBlocks_card]; norm_num
    refine ⟨fun X' _ Y' _ _ _ ↦ ?_, by rw [sparseDensity_one, hd_full]⟩
    rw [sparseDensity_one, sparseDensity_one, hd_full, abs_le]
    have h0 : (0 : ℝ) ≤ (H.edgeDensity X' Y' : ℝ) := Rat.cast_nonneg.mpr (H.edgeDensity_nonneg _ _)
    have h1 : (H.edgeDensity X' Y' : ℝ) ≤ 1 := by exact_mod_cast H.edgeDensity_le_one X' Y'
    constructor <;> linarith only [h0, h1]
  let badEdges : Set (Sym2 (Fin (3 * 2))) := {e | ∃ u ∈ V 0, ∃ v ∈ V 1, e = s(u, v)}
  let H' := H.deleteEdges badEdges
  have hdel_card : (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * 1 * ((2 : ℕ) : ℝ) ^ 2 := by
    have hsub : H.edgeFinset \ H'.edgeFinset ⊆
        (Finset.univ : Finset (Fin 2)).image fun k ↦
          s(⟨k.val, by omega⟩, ⟨2 + k.val, by omega⟩) := fun e he ↦ by
      rcases mem_sdiff.mp he with ⟨heH, heNot⟩; rw [mem_edgeFinset] at heH heNot
      have heBad : e ∈ badEdges := by
        by_contra hnb; exact heNot (by rw [edgeSet_deleteEdges]; exact ⟨heH, hnb⟩)
      rcases heBad with ⟨u, hu, v, hv, rfl⟩
      have hu0 := (hmem_V 0 u).mp hu; have hv1 := (hmem_V 1 v).mp hv
      have hmod : u.val % 2 = v.val % 2 := heH.2
      refine mem_image.mpr ⟨⟨u.val % 2, Nat.mod_lt _ (by decide)⟩, mem_univ _, ?_⟩
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    have hreal : (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card hsub).trans (card_image_le.trans (by simp))
    push_cast; linarith only [hreal, hβ]
  obtain ⟨f, hfV, hfAdj⟩ := hgood V (canonicalBlocks_pairwise_disjoint 3 2)
    (canonicalBlocks_card 3 2) H le_top hreg H' (deleteEdges_le _) hdel_card
  exact (deleteEdges_adj.mp (hfAdj 0 1 (by decide))).2 ⟨f 0, hfV 0, f 1, hfV 1, rfl⟩

/-- Sharpness 1c (**refutation of universal `∀ β > 0` in probabilistic KŁR**): for every pattern
graph `F` on `Fin m` with `2 ≤ #F.edgeFinset`, quantifying `β > 0` universally fails at `d = 1`
(taking `β = 1` and `p = 1` gives `klrGoodProb = 0` for all `n ≥ 1`). -/
theorem not_probabilistic_klr_forall_beta {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (hF : 2 ≤ #F.edgeFinset) :
    ¬ (∀ β > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        C * (n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤ F.klrGoodProb ε 1 β n p) := by
  intro hall
  obtain ⟨ε, hε, C, hC, c₁, hc₁, hbound⟩ := hall 1 zero_lt_one
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #F.edgeFinset)
  induction e using Sym2.ind with
  | _ i₀ j₀ =>
    have hedge : F.Adj i₀ j₀ := mem_edgeFinset.mp he
    have hcard_uh : 2 ≤ #F.toUniformHypergraph.edges := by
      have hbij : #F.edgeFinset ≤ #F.toUniformHypergraph.edges :=
        card_le_card_of_injOn Sym2.toFinset
          (fun e' he' ↦ by
            induction e' using Sym2.ind with
            | _ u v =>
              simpa [Sym2.toFinset_mk_eq] using
                insert_mem_toUniformHypergraph_edges.mpr (mem_edgeFinset.mp he'))
          (fun e₁ he₁ e₂ _ hEq ↦ by
            induction e₁ using Sym2.ind with
            | _ u₁ v₁ =>
              induction e₂ using Sym2.ind with
              | _ u₂ v₂ =>
                have hne₁ : u₁ ≠ v₁ := (mem_edgeFinset.mp he₁).ne
                simp only [Sym2.toFinset_mk_eq] at hEq
                have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin m)) := hEq ▸ mem_insert_self u₁ {v₁}
                have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin m)) :=
                  hEq ▸ mem_insert_of_mem (mem_singleton_self v₁)
                simp only [mem_insert, mem_singleton] at hu₁ hv₁
                rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
                  first | exact absurd rfl hne₁ | rfl | exact Sym2.eq_swap)
      omega
    have hm2_pos := TauCeti.UniformHypergraph.maxDensity_pos_of_two_le_card_edges hcard_uh
    let n : ℕ := max 1 ⌈C ^ F.toUniformHypergraph.maxDensity⌉₊
    have hn1 : 1 ≤ n := le_max_left 1 _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hthresh : C * (n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity)) ≤ 1 := by
      have hn_ge : C ^ F.toUniformHypergraph.maxDensity ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hpow : C ≤ (n : ℝ) ^ (1 / F.toUniformHypergraph.maxDensity) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hn_ge
          (show 0 ≤ 1 / F.toUniformHypergraph.maxDensity by positivity)
        rwa [← Real.rpow_mul hC.le, mul_one_div_cancel hm2_pos.ne', Real.rpow_one] at h1
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
      exact (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr hpow
    have hprob := hbound n hn1 zero_lt_one le_rfl hthresh
    rw [klrGoodProb_one_eq_zero_of_not_isKlrGoodOutcome
      (not_isKlrGoodOutcome_of_one_le_beta hedge hn1 hε le_rfl le_rfl)] at hprob
    have hexp_lt : Real.exp (-c₁ * 1 * (n : ℝ) ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith only [hc₁, sq_pos_of_pos hn_pos])
    linarith only [hprob, hexp_lt]

/-- Sharpness 2a (necessity of `0 < d`): at `d = 0`, `IsKlrGoodOutcome` fails for every pattern
graph `F` with an edge and every host graph `G` (taking `H = H' = ⊥`). -/
theorem not_isKlrGoodOutcome_zero_d {m n : ℕ} {F : SimpleGraph (Fin m)} {i₀ j₀ : Fin m}
    (hedge : F.Adj i₀ j₀) {ε β p : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (G : SimpleGraph (Fin (m * n))) :
    ¬ F.IsKlrGoodOutcome ε 0 β n p G := fun hgood ↦ by
  let H : SimpleGraph (Fin (m * n)) :=
    { Adj := fun _ _ ↦ False, symm := ⟨fun _ _ h ↦ h⟩, loopless := ⟨fun _ h ↦ h⟩ }
  let instH : DecidableRel H.Adj := fun _ _ ↦ isFalse id
  have hzero : ∀ A B : Finset (Fin (m * n)), H.sparseDensity p A B = 0 := fun A B ↦ by
    have h : H.interedges A B = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx ↦ (H.mem_interedges_iff.mp hx).2.2
    simp [sparseDensity_def, edgeDensity_def, h]
  have hdel : (#(H.edgeFinset \ H.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 := by
    rw [show H.edgeFinset \ H.edgeFinset = ∅ by ext e; simp, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hβ hp) (sq_nonneg _)
  obtain ⟨_, _, hfAdj⟩ := hgood (canonicalBlocks m n) (canonicalBlocks_pairwise_disjoint m n)
    (canonicalBlocks_card m n) H (fun _ _ h ↦ h.elim)
    (fun _ _ _ ↦ ⟨fun _ _ _ _ _ _ ↦ by simp [hzero, hε], by rw [hzero]⟩) H le_rfl hdel
  exact hfAdj i₀ j₀ hedge

/-- Sharpness 2b: at `d = 0`, `klrGoodProb` vanishes identically whenever `F` has an edge. -/
theorem klrGoodProb_zero_d_eq_zero {m n : ℕ} {F : SimpleGraph (Fin m)} {i₀ j₀ : Fin m}
    (hedge : F.Adj i₀ j₀) {ε β p : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hp : 0 ≤ p) :
    F.klrGoodProb ε 0 β n p = 0 := by
  rw [klrGoodProb_def]
  exact sum_eq_zero fun E _ ↦
    Set.indicator_of_notMem (not_isKlrGoodOutcome_zero_d hedge hε hβ hp (edgeSampleGraph E)) _

end SharpnessCounterexamples

end SimpleGraph
