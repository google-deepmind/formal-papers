module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise

/-!
# Multicolor Sparse Regularity and Monochromatic Sparse-Regular Clique Extraction

This module develops two-sided ambient `(η, p)`-sparse uniformity, proves the simultaneous `r`-color
Kohayakawa–Rödl sparse regularity lemma under standard Lean axioms via summed off-diagonal sparse
energy increments and per-part equitabilisation, and proves monochromatic `(ε, p)`-sparse-regular
`k`-clique extraction in `r`-edge-colorings of ambient sparse-uniform graphs via multicolor clique
Ramsey numbers.

## Main declarations

- Ambient sparse uniformity & upper-uniformity bridges: `SimpleGraph.IsAmbientSparseUniform`,
  `SimpleGraph.isAmbientSparseUniform_def`, `SimpleGraph.isAmbientSparseUniform_iff`,
  `SimpleGraph.IsAmbientSparseUniform.isUpperUniform`,
  `SimpleGraph.IsAmbientSparseUniform.isUpperUniform_two`,
  `SimpleGraph.IsAmbientSparseUniform.sparseDensity_ge`,
  `SimpleGraph.isAmbientSparseUniform_top_fin4`,
  `SimpleGraph.not_isAmbientSparseUniform_bot_fin4`.
- Simultaneous `r`-color sparse regularity:
  `SimpleGraph.kohayakawa_rodl_sparse_regularity_multicolor`.
- Monochromatic `(ε, p)`-sparse-regular clique extraction:
  `SimpleGraph.exists_monochromatic_sparseRegular_clique`.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open Finset
namespace SimpleGraph

/-! ### Section 1: Ambient `(η, p)`-Sparse Uniformity and Concrete Witnesses -/

section AmbientSparseUniform

/-- A finite simple graph `F` on `V` is `(η, p)`-ambient-sparse-uniform if every pair of disjoint
vertex sets `X, Y ⊆ V` each of size at least `η * |V|` has edge density between `(1 - η) * p` and
`(1 + η) * p`. -/
@[nolint unusedArguments]
def IsAmbientSparseUniform {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (η p : ℝ) : Prop :=
  ∀ X Y : Finset V, Disjoint X Y →
    η * (Fintype.card V : ℝ) ≤ (#X : ℝ) → η * (Fintype.card V : ℝ) ≤ (#Y : ℝ) →
    (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p

/-- Definitional equality unfolding `F.IsAmbientSparseUniform η p`. -/
lemma isAmbientSparseUniform_def {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (η p : ℝ) :
    F.IsAmbientSparseUniform η p =
      (∀ X Y : Finset V, Disjoint X Y →
        η * (Fintype.card V : ℝ) ≤ (#X : ℝ) → η * (Fintype.card V : ℝ) ≤ (#Y : ℝ) →
        (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p) := rfl

/-- Equivalence characterization of `F.IsAmbientSparseUniform η p`. -/
@[simp, grind =]
lemma isAmbientSparseUniform_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {η p : ℝ} :
    F.IsAmbientSparseUniform η p ↔
      ∀ X Y : Finset V, Disjoint X Y →
        η * (Fintype.card V : ℝ) ≤ (#X : ℝ) → η * (Fintype.card V : ℝ) ≤ (#Y : ℝ) →
        (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p := Iff.rfl

private lemma edgeDensity_le_of_le {V : Type*} {G F : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel F.Adj] (hGF : G ≤ F) (X Y : Finset V) :
    (G.edgeDensity X Y : ℝ) ≤ (F.edgeDensity X Y : ℝ) := by
  classical
  have hsub : G.interedges X Y ⊆ F.interedges X Y := fun x hx ↦ by
    rcases G.mem_interedges_iff.mp hx with ⟨hxX, hxY, hadj⟩
    exact F.mem_interedges_iff.mpr ⟨hxX, hxY, hGF hadj⟩
  have hcard : (#(G.interedges X Y) : ℚ) ≤ (#(F.interedges X Y) : ℚ) := by
    exact_mod_cast card_le_card hsub
  rw [Rat.cast_le, edgeDensity_def, edgeDensity_def]
  exact div_le_div_of_nonneg_right hcard (by positivity)

/-- Every spanning subgraph `G ≤ F` of an `(η, p)`-ambient-sparse-uniform graph `F` is
`(η, 1 + η, p)`-upper-uniform. -/
theorem IsAmbientSparseUniform.isUpperUniform {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {η p : ℝ} (hF : F.IsAmbientSparseUniform η p)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hGF : G ≤ F) :
    G.IsUpperUniform η (1 + η) p := by
  rw [isUpperUniform_iff]
  exact fun U W hd hU hW ↦ (edgeDensity_le_of_le hGF U W).trans ((hF U W hd hU hW).2)

/-- When `η ≤ 1` and `0 ≤ p`, every spanning subgraph `G ≤ F` of an `(η, p)`-ambient-sparse-uniform
graph `F` is `(η, 2, p)`-upper-uniform. -/
theorem IsAmbientSparseUniform.isUpperUniform_two {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {η p : ℝ} (hF : F.IsAmbientSparseUniform η p)
    (hη : η ≤ 1) (hp : 0 ≤ p) {G : SimpleGraph V} [DecidableRel G.Adj] (hGF : G ≤ F) :
    G.IsUpperUniform η 2 p := by
  rw [isUpperUniform_iff]
  intro U W hd hU hW
  exact ((isUpperUniform_iff.mp (hF.isUpperUniform hGF)) U W hd hU hW).trans
    (mul_le_mul_of_nonneg_right (by linarith) hp)

/-- Lower bound on `F.sparseDensity p X Y` for disjoint large vertex sets in an
`(η, p)`-ambient-sparse-uniform graph `F` when `0 < p`. -/
lemma IsAmbientSparseUniform.sparseDensity_ge {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {η p : ℝ} (hF : F.IsAmbientSparseUniform η p)
    (hp : 0 < p) {X Y : Finset V} (hd : Disjoint X Y)
    (hX : η * (Fintype.card V : ℝ) ≤ (#X : ℝ)) (hY : η * (Fintype.card V : ℝ) ≤ (#Y : ℝ)) :
    1 - η ≤ F.sparseDensity p X Y := by
  rw [F.sparseDensity_def, le_div_iff₀ hp]
  exact (hF X Y hd hX hY).1

private lemma edgeDensity_top_disjoint {V : Type*} [DecidableEq V] {X Y : Finset V}
    (hd : Disjoint X Y) (hX : X.Nonempty) (hY : Y.Nonempty) :
    (⊤ : SimpleGraph V).edgeDensity X Y = 1 := by
  have hinter : (⊤ : SimpleGraph V).interedges X Y = X ×ˢ Y := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_product, top_adj, ne_eq]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hd.forall_ne_finset ha hb⟩⟩
  rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hX.card_pos.ne') (Nat.cast_ne_zero.mpr hY.card_pos.ne')

/-- Positive witness on `Fin 4`: the complete graph `⊤` is `(1 / 4, 1)`-ambient-sparse-uniform. -/
theorem isAmbientSparseUniform_top_fin4 :
    Nontrivial (Fin 4) ∧ (⊤ : SimpleGraph (Fin 4)).IsAmbientSparseUniform (1 / 4) 1 := by
  refine ⟨inferInstance, fun X Y hd hX hY ↦ ?_⟩
  rw [Fintype.card_fin] at hX hY
  have hXpos : (0 : ℝ) < (#X : ℝ) := by linarith
  have hYpos : (0 : ℝ) < (#Y : ℝ) := by linarith
  rw [edgeDensity_top_disjoint hd (card_pos.mp (Nat.cast_pos.mp hXpos))
    (card_pos.mp (Nat.cast_pos.mp hYpos))]
  norm_num

/-- Negative witness on `Fin 4`: the empty graph `⊥` is not `(1 / 4, 1)`-ambient-sparse-uniform. -/
theorem not_isAmbientSparseUniform_bot_fin4 :
    Nontrivial (Fin 4) ∧ ¬ (⊥ : SimpleGraph (Fin 4)).IsAmbientSparseUniform (1 / 4) 1 := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h01 := (h {0} {1} (by decide) (by norm_num) (by norm_num)).1
  rw [edgeDensity_def, show (⊥ : SimpleGraph (Fin 4)).interedges {0} {1} = ∅ by decide] at h01
  norm_num at h01

end AmbientSparseUniform

/-! ### Section 2: Simultaneous `r`-Color Kohayakawa–Rödl Sparse Regularity Lemma -/

section MulticolorSparseRegularity

private lemma le_two_mul_div {n t : ℕ} (ht : 0 < t) (hc : 1 ≤ n / t) : n ≤ 2 * t * (n / t) := by
  have h1 := Nat.div_add_mod n t
  have h2 := Nat.mod_lt n ht
  have h3 := Nat.le_mul_of_pos_right t hc
  nlinarith only [h1, h2, h3]

private lemma mul_sparseDensity_eq_interedges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    (#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B = (#(G.interedges A B) : ℝ) / p := by
  have hA0 : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hB0 : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  rw [G.sparseDensity_def, edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast]
  field_simp

private lemma sum_mul_sparseDensity_finpartition {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (PU : Finpartition U) (PW : Finpartition W) :
    ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B =
      (#U : ℝ) * (#W : ℝ) * G.sparseDensity p U W := by
  have hlhs : ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * G.sparseDensity p A B =
      (∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#(G.interedges A B) : ℝ)) / p := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
    rw [← div_eq_mul_inv]
    exact mul_sparseDensity_eq_interedges G p
      (PU.nonempty_of_mem_parts hA) (PW.nonempty_of_mem_parts hB)
  have hinter : ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, #(G.interedges A B) = #(G.interedges U W) := by
    rw [← sum_product']
    simpa only [SimpleGraph.interedges] using (Rel.card_interedges_finpartition G.Adj PU PW).symm
  rw [hlhs, mul_sparseDensity_eq_interedges G p hU hW]
  congr 1
  exact_mod_cast hinter

private lemma sum_mul_sparseDensity_sq_finpartition {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) {U W : Finset V}
    (hU : U.Nonempty) (hW : W.Nonempty) (PU : Finpartition U) (PW : Finpartition W) :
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
  rw [sum_mul_sparseDensity_finpartition G p hU hW PU PW, hsum_card]
  ring

private lemma mul_sparseDensity_sq_le_finpartition {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) {U W : Finset V}
    (hU : U.Nonempty) (hW : W.Nonempty) (PU : Finpartition U) (PW : Finpartition W) :
    (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 ≤
      ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 := by
  rw [sum_mul_sparseDensity_sq_finpartition G p hU hW PU PW]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)

private lemma mul_sparseDensity_sq_add_bump_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty)
    (PU : Finpartition U) (PW : Finpartition W)
    {SU SW : Finset (Finset V)} (hSU : SU ⊆ PU.parts) (hSW : SW ⊆ PW.parts)
    (hUs : (SU.biUnion id).Nonempty) (hWs : (SW.biUnion id).Nonempty) :
    (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 +
      (#(SU.biUnion id) : ℝ) * (#(SW.biUnion id) : ℝ) *
        (G.sparseDensity p (SU.biUnion id) (SW.biUnion id) - G.sparseDensity p U W) ^ 2 ≤
      ∑ A ∈ PU.parts, ∑ B ∈ PW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 := by
  rw [sum_mul_sparseDensity_sq_finpartition G p hU hW PU PW]
  gcongr
  set Us := SU.biUnion id
  set Ws := SW.biUnion id
  set d := G.sparseDensity p U W
  set ds := G.sparseDensity p Us Ws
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
    rw [sum_mul_sparseDensity_finpartition G p hUs hWs PU' PW', hsum_card]
    ring
  have hnn : 0 ≤ ∑ A ∈ SU, ∑ B ∈ SW, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B - ds) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  linarith

private noncomputable def irregularWitnessPair {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε p : ℝ) (U W : Finset V) : Finset V × Finset V := by
  classical
  exact if h : ¬ G.IsSparseRegular ε p U W then
    have hex : ∃ U' ⊆ U, ∃ W' ⊆ W, ε * (#U : ℝ) ≤ (#U' : ℝ) ∧ ε * (#W : ℝ) ≤ (#W' : ℝ) ∧
        ε < |G.sparseDensity p U' W' - G.sparseDensity p U W| := by
      simpa [isSparseRegular_iff] using h
    (hex.choose, hex.choose_spec.2.choose)
  else (U, W)

private lemma irregularWitnessPair_spec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε p : ℝ} {U W : Finset V} (h : ¬ G.IsSparseRegular ε p U W) :
    (irregularWitnessPair G ε p U W).1 ⊆ U ∧ (irregularWitnessPair G ε p U W).2 ⊆ W ∧
      ε * (#U : ℝ) ≤ (#(irregularWitnessPair G ε p U W).1 : ℝ) ∧
      ε * (#W : ℝ) ≤ (#(irregularWitnessPair G ε p U W).2 : ℝ) ∧
      ε < |G.sparseDensity p (irregularWitnessPair G ε p U W).1
        (irregularWitnessPair G ε p U W).2 - G.sparseDensity p U W| := by
  classical
  have hex : ∃ U' ⊆ U, ∃ W' ⊆ W, ε * (#U : ℝ) ≤ (#U' : ℝ) ∧ ε * (#W : ℝ) ≤ (#W' : ℝ) ∧
      ε < |G.sparseDensity p U' W' - G.sparseDensity p U W| := by
    simpa [isSparseRegular_iff] using h
  simp only [irregularWitnessPair, dite_eq_left h]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2.1,
    hex.choose_spec.2.choose_spec.2.2.1, hex.choose_spec.2.choose_spec.2.2.2⟩

private noncomputable def irregularWitness {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε p : ℝ) (U W : Finset V) : Finset V := by
  classical
  exact if WellOrderingRel U W then (irregularWitnessPair G ε p U W).1
    else (irregularWitnessPair G ε p W U).2

private lemma irregularWitness_spec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε p : ℝ} {U W : Finset V} (hne : U ≠ W) (h : ¬ G.IsSparseRegular ε p U W) :
    irregularWitness G ε p U W ⊆ U ∧ ε * (#U : ℝ) ≤ (#(irregularWitness G ε p U W) : ℝ) ∧
      ε < |G.sparseDensity p (irregularWitness G ε p U W) (irregularWitness G ε p W U) -
        G.sparseDensity p U W| := by
  classical
  dsimp only [irregularWitness]
  rcases trichotomous_of WellOrderingRel U W with hlt | rfl | hgt
  · rw [ite_eq_left hlt, ite_eq_right (asymm hlt)]
    exact ⟨(irregularWitnessPair_spec G h).1, (irregularWitnessPair_spec G h).2.2.1,
      (irregularWitnessPair_spec G h).2.2.2.2⟩
  · exact absurd rfl hne
  · rw [ite_eq_right (asymm hgt), ite_eq_left hgt,
      G.sparseDensity_comm p _ _, G.sparseDensity_comm p U W]
    have hs := irregularWitnessPair_spec G (fun h0 ↦ h h0.symm)
    exact ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

private lemma exists_superset_card_max_of_le {V : Type*} {D U : Finset V} (hDU : D ⊆ U)
    {k : ℕ} (hk : k ≤ #U) : ∃ D' : Finset V, D ⊆ D' ∧ D' ⊆ U ∧ #D' = max #D k := by
  classical
  by_cases hle : k ≤ #D
  · exact ⟨D, Subset.rfl, hDU, by omega⟩
  · obtain ⟨E, hEU, hEk⟩ := exists_subset_card_eq
      ((card_sdiff_of_subset hDU).symm ▸ Nat.sub_le_sub_right hk #D)
    refine ⟨D ∪ E, subset_union_left, union_subset hDU (hEU.trans sdiff_subset), ?_⟩
    rw [card_union_of_disjoint (Disjoint.mono_right hEU disjoint_sdiff_self_right), hEk]
    omega

private noncomputable def offDiagSparseEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  (∑ U ∈ P.parts, ∑ W ∈ P.parts,
    if U ≠ W then (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 else 0) /
    (Fintype.card V : ℝ) ^ 2

private lemma offDiagSparseEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : 0 ≤ offDiagSparseEnergy G p P := by
  refine div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_) (sq_nonneg _)
  split_ifs
  exacts [by positivity, le_rfl]

private lemma offDiagSparseEnergy_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {η b p : ℝ} (hU : G.IsUpperUniform η b p) (hp : 0 < p)
    {P : Finpartition (Finset.univ : Finset V)}
    (hsize : ∀ U ∈ P.parts, η * (Fintype.card V : ℝ) ≤ (#U : ℝ)) :
    offDiagSparseEnergy G p P ≤ b ^ 2 := by
  by_cases hV : Fintype.card V = 0
  · simp [offDiagSparseEnergy, hV, sq_nonneg b]
  rw [offDiagSparseEnergy, div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)))]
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
    _ = b ^ 2 * (Fintype.card V : ℝ) ^ 2 := by
        rw [hsum_card]
        ring

private lemma bind_offDiag_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (Rpart : ∀ U ∈ P.parts, Finpartition U) :
    ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach,
        (if U.val ≠ W.val then ∑ A ∈ (Rpart U.val U.property).parts, ∑ B ∈
            (Rpart W.val W.property).parts,
            (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0) ≤
      ∑ A ∈ (P.bind Rpart).parts, ∑ B ∈ (P.bind Rpart).parts,
        if A ≠ B then (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0 := by
  have hdisj : Set.PairwiseDisjoint (P.parts.attach : Set {U // U ∈ P.parts})
      (fun U ↦ (Rpart U.val U.property).parts) := fun U _ W _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro A hAU hAW
    obtain ⟨x, hxA⟩ := (Rpart U.val U.property).nonempty_of_mem_parts hAU
    exact hne (Subtype.ext (P.eq_of_mem_parts U.property W.property
      ((Rpart U.val U.property).le hAU hxA) ((Rpart W.val W.property).le hAW hxA)))
  rw [show ∑ A ∈ (P.bind Rpart).parts, ∑ B ∈ (P.bind Rpart).parts,
        (if A ≠ B then (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0) =
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach,
        ∑ A ∈ (Rpart U.val U.property).parts, ∑ B ∈ (Rpart W.val W.property).parts,
          if A ≠ B then (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0 by
    change ∑ A ∈ P.parts.attach.biUnion fun U ↦ (Rpart U.val U.property).parts,
      ∑ B ∈ P.parts.attach.biUnion fun U ↦ (Rpart U.val U.property).parts, _ = _
    rw [sum_biUnion hdisj]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [sum_congr rfl fun A _ ↦ sum_biUnion hdisj, sum_comm]]
  refine sum_le_sum fun U _ ↦ sum_le_sum fun W _ ↦ ?_
  split_ifs with hne
  · refine sum_le_sum fun A hA ↦ sum_le_sum fun B hB ↦ ?_
    rw [ite_eq_left fun hEq ↦ by
      obtain ⟨x, hx⟩ := (Rpart U.val U.property).nonempty_of_mem_parts hA
      exact Finset.disjoint_left.mp (P.disjoint U.property W.property hne)
        ((Rpart U.val U.property).le hA hx) ((Rpart W.val W.property).le (hEq ▸ hB) hx)]
  · refine sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_
    split_ifs
    · positivity
    · exact le_rfl

/-- Per-part refinement `P.bind Rpart` never decreases `offDiagSparseEnergy` for any graph `G`. -/
private lemma offDiagSparseEnergy_le_bind {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (Rpart : ∀ U ∈ P.parts, Finpartition U) :
    offDiagSparseEnergy G p P ≤ offDiagSparseEnergy G p (P.bind Rpart) := by
  rw [offDiagSparseEnergy, offDiagSparseEnergy]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  let g : Finset V → Finset V → ℝ := fun U W ↦
    if U ≠ W then (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 else 0
  have hsum_P : ∑ U ∈ P.parts, ∑ W ∈ P.parts, g U W =
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, g U.val W.val := by
    rw [← sum_attach P.parts]
    exact sum_congr rfl fun _ _ ↦ (sum_attach P.parts _).symm
  rw [hsum_P]
  refine (sum_le_sum fun U _ ↦ sum_le_sum fun W _ ↦ ?_).trans (bind_offDiag_sum_ge G p P Rpart)
  dsimp only [g]
  split_ifs with hne
  · exact mul_sparseDensity_sq_le_finpartition G p (P.nonempty_of_mem_parts U.property)
      (P.nonempty_of_mem_parts W.property) (Rpart U.val U.property) (Rpart W.val W.property)
  · exact le_rfl

private lemma interedges_sdiff_div_p_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {η b p ε : ℝ} (hU_unif : G.IsUpperUniform η b p) (hp : 0 < p)
    (hb : 1 ≤ b) (hε0 : 0 < ε) {U W A B D : Finset V} (hdisj : Disjoint U W) (hDA : D ⊆ A)
    (hAU : A ⊆ U) (hBW : B ⊆ W) (hB_ne : B.Nonempty) (hη_ge : 2 ≤ η * (Fintype.card V : ℝ))
    (hηA : 2 * η * (Fintype.card V : ℝ) ≤ (ε / (16 * b)) * (#A : ℝ))
    (hB_η : η * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hD : (#D : ℝ) ≤ (ε / (32 * b)) * (#A : ℝ)) (hceil : ⌈η * (Fintype.card V : ℝ)⌉₊ ≤ #U) :
    (#(G.interedges D B) : ℝ) / p ≤ (ε / 16) * ((#A : ℝ) * (#B : ℝ)) := by
  obtain ⟨D', hDD', hD'U, hD'card⟩ := exists_superset_card_max_of_le (hDA.trans hAU) hceil
  have hD'_η : η * (Fintype.card V : ℝ) ≤ (#D' : ℝ) := by
    rw [hD'card]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right #D _)
  have hD'_pos : (0 : ℝ) < (#D' : ℝ) := by linarith only [hη_ge, hD'_η]
  have hD'_le : (#D' : ℝ) ≤ (ε / (16 * b)) * (#A : ℝ) := by
    have hcl : (⌈η * (Fintype.card V : ℝ)⌉₊ : ℝ) ≤ 2 * η * (Fintype.card V : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ η * (Fintype.card V : ℝ) by linarith only [hη_ge])
      linarith only [hlt, hη_ge]
    rw [hD'card, Nat.cast_max]
    have h32_le_16 : ε / (32 * b) ≤ ε / (16 * b) := by
      gcongr
      norm_num
    exact max_le (hD.trans (mul_le_mul_of_nonneg_right h32_le_16 (Nat.cast_nonneg _)))
      (hcl.trans hηA)
  have he_le : (#(G.interedges D B) : ℝ) / p ≤ (#(G.interedges D' B) : ℝ) / p :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (G.interedges_mono hDD' Subset.rfl)) hp.le
  have he_D' : (#(G.interedges D' B) : ℝ) / p ≤ b * (#D' : ℝ) * (#B : ℝ) := by
    rw [← mul_sparseDensity_eq_interedges G p (card_pos.mp (Nat.cast_pos.mp hD'_pos)) hB_ne]
    nlinarith only [hU_unif.sparseDensity_le hp (Disjoint.mono hD'U hBW hdisj) hD'_η hB_η,
      mul_nonneg hD'_pos.le (Nat.cast_nonneg (α := ℝ) #B)]
  have hbD' : b * (#D' : ℝ) ≤ (ε / 16) * (#A : ℝ) :=
    (mul_le_mul_of_nonneg_left hD'_le (by linarith only [hb])).trans_eq (by field_simp)
  linarith only [he_le, he_D', mul_le_mul_of_nonneg_right hbD' (Nat.cast_nonneg (α := ℝ) #B)]

private lemma abs_sparseDensity_sub_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {η b p ε : ℝ} (hU_unif : G.IsUpperUniform η b p)
    (hp : 0 < p) (hb : 1 ≤ b) (hε0 : 0 < ε) {U W U' W' Us Ws : Finset V} (hdisj : Disjoint U W)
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
  have hU'_ne := hUs_ne.mono hUs_sub
  have hW'_ne := hWs_ne.mono hWs_sub
  have hU'pos : (0 : ℝ) < (#U' : ℝ) := Nat.cast_pos.mpr hU'_ne.card_pos
  have hW'pos : (0 : ℝ) < (#W' : ℝ) := Nat.cast_pos.mpr hW'_ne.card_pos
  have hUspos : (0 : ℝ) < (#Us : ℝ) := Nat.cast_pos.mpr hUs_ne.card_pos
  have hWspos : (0 : ℝ) < (#Ws : ℝ) := Nat.cast_pos.mpr hWs_ne.card_pos
  have hUs_le : (#Us : ℝ) ≤ (#U' : ℝ) := by exact_mod_cast card_le_card hUs_sub
  have hWs_le : (#Ws : ℝ) ≤ (#W' : ℝ) := by exact_mod_cast card_le_card hWs_sub
  have hds_le := hU_unif.sparseDensity_le hp
    (Disjoint.mono (hUs_sub.trans hU'_sub) (hWs_sub.trans hW'_sub) hdisj) hUs_η hWs_η
  have he_1 := interedges_sdiff_div_p_bound G hU_unif hp hb hε0 hdisj sdiff_subset hU'_sub hW'_sub
    hW'_ne hη_ge hηU hW'_η hΔU hceilU
  have he_2 : (#(G.interedges Us (W' \ Ws)) : ℝ) / p ≤ (ε / 16) * ((#U' : ℝ) * (#W' : ℝ)) := by
    have : Std.Symm G.Adj := G.symm
    rw [show #(G.interedges Us (W' \ Ws)) = #(G.interedges (W' \ Ws) Us) by
      simpa only [SimpleGraph.interedges] using Rel.card_interedges_comm (r := G.Adj) Us (W' \ Ws)]
    exact (interedges_sdiff_div_p_bound G hU_unif hp hb hε0 hdisj.symm sdiff_subset hW'_sub
      (hUs_sub.trans hU'_sub) hUs_ne hη_ge hηW hUs_η hΔW hceilW).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hUs_le, hW'pos]) (by positivity))
  set e' := (#(G.interedges U' W') : ℝ) / p
  set es := (#(G.interedges Us Ws) : ℝ) / p
  have he_diff : e' - es ≤ (ε / 8) * ((#U' : ℝ) * (#W' : ℝ)) := by
    have he_sub : G.interedges U' W' ⊆
        G.interedges Us Ws ∪ (G.interedges (U' \ Us) W' ∪ G.interedges Us (W' \ Ws)) := by
      intro ⟨x, y⟩ hxy
      rcases G.mem_interedges_iff.mp hxy with ⟨hx, hy, hadj⟩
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
      have h2 := card_union_le (G.interedges (U' \ Us) W') (G.interedges Us (W' \ Ws))
      omega
    have hdiv := div_le_div_of_nonneg_right (show (#(G.interedges U' W') : ℝ) ≤
      (#(G.interedges Us Ws) : ℝ) + (#(G.interedges (U' \ Us) W') : ℝ) +
        (#(G.interedges Us (W' \ Ws)) : ℝ) by exact_mod_cast hnat) hp.le
    rw [add_div, add_div] at hdiv
    linarith only [hdiv, he_1, he_2]
  have hd'_eq : G.sparseDensity p U' W' = e' / ((#U' : ℝ) * (#W' : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hU'pos.ne' hW'pos.ne'), mul_comm]
    exact mul_sparseDensity_eq_interedges G p hU'_ne hW'_ne
  have hds_eq : G.sparseDensity p Us Ws = es / ((#Us : ℝ) * (#Ws : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hUspos.ne' hWspos.ne'), mul_comm]
    exact mul_sparseDensity_eq_interedges G p hUs_ne hWs_ne
  have hterm1 : |e' / ((#U' : ℝ) * (#W' : ℝ)) - es / ((#U' : ℝ) * (#W' : ℝ))| ≤ ε / 8 := by
    have he_ge : es ≤ e' := div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (G.interedges_mono hUs_sub hWs_sub)) hp.le
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith only [he_ge]) (mul_pos hU'pos hW'pos).le),
      div_le_iff₀ (mul_pos hU'pos hW'pos)]
    exact he_diff
  have hterm2 : |es / ((#U' : ℝ) * (#W' : ℝ)) - es / ((#Us : ℝ) * (#Ws : ℝ))| ≤ ε / 16 := by
    have hprod_le : (#Us : ℝ) * (#Ws : ℝ) ≤ (#U' : ℝ) * (#W' : ℝ) :=
      mul_le_mul hUs_le hWs_le hWspos.le hU'pos.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left
        (div_nonneg (Nat.cast_nonneg _) hp.le) (mul_pos hUspos hWspos) hprod_le)),
      show es / ((#Us : ℝ) * (#Ws : ℝ)) - es / ((#U' : ℝ) * (#W' : ℝ)) = G.sparseDensity p Us Ws *
        (((#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ)) / ((#U' : ℝ) * (#W' : ℝ))) by
          rw [hds_eq]
          field_simp]
    have hnum_le : (#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ) ≤
        (ε / (16 * b)) * ((#U' : ℝ) * (#W' : ℝ)) := by
      have hU_s : (#(U' \ Us) : ℝ) + (#Us : ℝ) = (#U' : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hUs_sub
      have hW_s : (#(W' \ Ws) : ℝ) + (#Ws : ℝ) = (#W' : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hWs_sub
      rw [show (#U' : ℝ) * (#W' : ℝ) - (#Us : ℝ) * (#Ws : ℝ) =
        (#(U' \ Us) : ℝ) * (#W' : ℝ) + (#Us : ℝ) * (#(W' \ Ws) : ℝ) by
          rw [← hU_s, ← hW_s]
          ring]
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

private lemma irregular_pair_energy_bump {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {η b p ε : ℝ} (hU_unif : G.IsUpperUniform η b p)
    (hp : 0 < p) (hb : 1 ≤ b) (hε0 : 0 < ε) (hε1 : ε < 1)
    {U W : Finset V} (hdisj : Disjoint U W) (hne : U ≠ W) (hirrUW : ¬ G.IsSparseRegular ε p U W)
    (hUpos : (0 : ℝ) < (#U : ℝ)) (hWpos : (0 : ℝ) < (#W : ℝ))
    (RU : Finpartition U) (RW : Finpartition W)
    (hη_ge : 2 ≤ η * (Fintype.card V : ℝ))
    (hηU_part : 2 * η * (Fintype.card V : ℝ) ≤ (ε ^ 2 / (16 * b)) * (#U : ℝ))
    (hηW_part : 2 * η * (Fintype.card V : ℝ) ≤ (ε ^ 2 / (16 * b)) * (#W : ℝ))
    (hΔU : (#(irregularWitness G ε p U W \
      ({A ∈ RU.parts | A ⊆ irregularWitness G ε p U W}.biUnion id)) : ℝ) ≤
      (ε / (32 * b)) * (#(irregularWitness G ε p U W) : ℝ))
    (hΔW : (#(irregularWitness G ε p W U \
      ({B ∈ RW.parts | B ⊆ irregularWitness G ε p W U}.biUnion id)) : ℝ) ≤
      (ε / (32 * b)) * (#(irregularWitness G ε p W U) : ℝ)) :
    (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 + (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ)) ≤
      ∑ A ∈ RU.parts, ∑ B ∈ RW.parts, (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 := by
  set U' := irregularWitness G ε p U W
  set W' := irregularWitness G ε p W U
  set Us := ({A ∈ RU.parts | A ⊆ U'}).biUnion id
  set Ws := ({B ∈ RW.parts | B ⊆ W'}).biUnion id
  have hUs_sub : Us ⊆ U' := biUnion_subset_iff_forall_subset.mpr fun _ hA ↦ (mem_filter.mp hA).2
  have hWs_sub : Ws ⊆ W' := biUnion_subset_iff_forall_subset.mpr fun _ hB ↦ (mem_filter.mp hB).2
  have hU'_s := irregularWitness_spec G hne hirrUW
  have hW'_s := irregularWitness_spec G hne.symm (fun h ↦ hirrUW h.symm)
  have hhalf : ∀ {A As : Finset V}, As ⊆ A → (#(A \ As) : ℝ) ≤ (ε / (32 * b)) * (#A : ℝ) →
      (1 / 2 : ℝ) * (#A : ℝ) ≤ (#As : ℝ) := fun {A As} hsub hΔ ↦ by
    have hadd : (#(A \ As) : ℝ) + (#As : ℝ) = (#A : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    have hc32 : ε / (32 * b) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hε1, hb]
    linarith only [hadd, hΔ, mul_le_mul_of_nonneg_right hc32 (Nat.cast_nonneg (α := ℝ) #A)]
  have hUs_half := hhalf hUs_sub hΔU
  have hWs_half := hhalf hWs_sub hΔW
  have hUs_ne := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#Us : ℝ) by
    nlinarith only [hε0, hUpos, hU'_s.2.1, hUs_half]))
  have hWs_ne := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (#Ws : ℝ) by
    nlinarith only [hε0, hWpos, hW'_s.2.1, hWs_half]))
  have hηU : 2 * η * (Fintype.card V : ℝ) ≤ (ε / (16 * b)) * (#U' : ℝ) :=
    hηU_part.trans <| (by ring : (ε ^ 2 / (16 * b)) * (#U : ℝ) =
      (ε / (16 * b)) * (ε * (#U : ℝ))) ▸ mul_le_mul_of_nonneg_left hU'_s.2.1 (by positivity)
  have hηW : 2 * η * (Fintype.card V : ℝ) ≤ (ε / (16 * b)) * (#W' : ℝ) :=
    hηW_part.trans <| (by ring : (ε ^ 2 / (16 * b)) * (#W : ℝ) =
      (ε / (16 * b)) * (ε * (#W : ℝ))) ▸ mul_le_mul_of_nonneg_left hW'_s.2.1 (by positivity)
  have hc16 : ε / (16 * b) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hε1, hb]
  have hηU' := hηU.trans (mul_le_mul_of_nonneg_right hc16 (Nat.cast_nonneg _))
  have hηW' := hηW.trans (mul_le_mul_of_nonneg_right hc16 (Nat.cast_nonneg _))
  have hsq : ε ^ 2 / (16 * b) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hε0, hε1, hb]
  have hceilU : ⌈η * (Fintype.card V : ℝ)⌉₊ ≤ #U := Nat.ceil_le.mpr <| by
    linarith only [hηU_part.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)), hη_ge]
  have hceilW : ⌈η * (Fintype.card V : ℝ)⌉₊ ≤ #W := Nat.ceil_le.mpr <| by
    linarith only [hηW_part.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)), hη_ge]
  have hclose := abs_sparseDensity_sub_le_half G hU_unif hp hb hε0 hdisj
    hUs_sub hU'_s.1 hWs_sub hW'_s.1 hUs_ne hWs_ne hη_ge hηU hηW
    (by linarith only [hηW', hη_ge]) (by linarith only [hηU', hUs_half, hη_ge])
    (by linarith only [hηW', hWs_half, hη_ge]) hΔU hΔW hceilU hceilW
  have hsq_gap : (ε / 2) ^ 2 ≤ (G.sparseDensity p Us Ws - G.sparseDensity p U W) ^ 2 := by
    rw [← sq_abs (G.sparseDensity p Us Ws - G.sparseDensity p U W)]
    exact pow_le_pow_left₀ (by positivity) (by
      linarith only [hU'_s.2.2, abs_sub_le (G.sparseDensity p U' W')
        (G.sparseDensity p Us Ws) (G.sparseDensity p U W), hclose]) 2
  have hbump := mul_sparseDensity_sq_add_bump_le G p
    (card_pos.mp (Nat.cast_pos.mp hUpos)) (card_pos.mp (Nat.cast_pos.mp hWpos))
    RU RW (filter_subset _ _) (filter_subset _ _) hUs_ne hWs_ne
  have h3 := mul_le_mul
    (show (ε / 2) * (#U : ℝ) ≤ (#Us : ℝ) by linarith only [hU'_s.2.1, hUs_half])
    (show (ε / 2) * (#W : ℝ) ≤ (#Ws : ℝ) by linarith only [hW'_s.2.1, hWs_half])
    (by positivity) (Nat.cast_nonneg _)
  have hprod_ge : (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ)) ≤
      (#Us : ℝ) * (#Ws : ℝ) * (G.sparseDensity p Us Ws - G.sparseDensity p U W) ^ 2 :=
    calc (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ))
        = ((ε / 2) * (#U : ℝ)) * ((ε / 2) * (#W : ℝ)) * (ε / 2) ^ 2 := by ring
      _ ≤ (#Us : ℝ) * (#Ws : ℝ) * (G.sparseDensity p Us Ws - G.sparseDensity p U W) ^ 2 :=
          mul_le_mul h3 hsq_gap (by positivity) (by positivity)
  linarith only [hbump, hprod_ge]

/-- Per-part refinement-equitabilisation step driven by a single irregular graph `G`: produces
`Rpart : ∀ U ∈ P.parts, Finpartition U` such that `P.bind Rpart` is an equipartition into
`#P.parts * (M * 2 ^ #P.parts)` parts and increases `offDiagSparseEnergy G p` by at least
`ε ^ 5 / 128`. -/
private lemma exists_bind_sparseEnergy_increment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε b p η : ℝ} {M T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hb : 1 ≤ b) (hp : 0 < p)
    (hM : 32 * b / ε ^ 2 ≤ (M : ℝ)) (hM1 : 1 ≤ M) (hηpos : 0 < η)
    (hη_le : η ≤ ε ^ 2 / (64 * b * (T : ℝ))) (hT1 : 1 ≤ T)
    (hcard_low : 4 * T ≤ Fintype.card V) (hcard_η : 2 / η ≤ (Fintype.card V : ℝ))
    (hU_unif : G.IsUpperUniform η b p) {P : Finpartition (Finset.univ : Finset V)}
    (hPeq : P.IsEquipartition) (ht2 : 2 ≤ #P.parts)
    (hstep_le : #P.parts * (M * 2 ^ #P.parts) ≤ T)
    (hirr : ε * (#P.parts.offDiag : ℝ) < (#(G.irregularSparsePairs ε p P) : ℝ)) :
    ∃ Rpart : ∀ U ∈ P.parts, Finpartition U,
      (P.bind Rpart).IsEquipartition ∧
        #(P.bind Rpart).parts = #P.parts * (M * 2 ^ #P.parts) ∧
        offDiagSparseEnergy G p P + ε ^ 5 / 128 ≤ offDiagSparseEnergy G p (P.bind Rpart) := by
  classical
  set n := Fintype.card V
  set t := #P.parts
  set L := M * 2 ^ t
  have hLpos : 0 < L := mul_pos (by omega) (by positivity)
  have htT : t ≤ T := (Nat.le_mul_of_pos_right t hLpos).trans hstep_le
  set c := n / t
  set m := c / L
  set rem := c % L
  have hc4 : 4 ≤ c := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    linarith [(Nat.mul_le_mul_left 4 htT).trans hcard_low])
  have hcard_part : ∀ U ∈ P.parts, #U = c ∨ #U = c + 1 := fun U hU ↦ by
    simpa only [card_univ] using hPeq.card_parts_eq_average hU
  let Wfam : Finset V → Finset (Finset V) := fun U ↦
    (P.parts.filter fun W ↦ U ≠ W ∧ ¬ G.IsSparseRegular ε p U W).image (irregularWitness G ε p U)
  have hchunk_exists : ∀ U ∈ P.parts, ∃ RU : Finpartition U,
      (∀ A ∈ RU.parts, #A = m ∨ #A = m + 1) ∧ #RU.parts = L ∧
      (∀ B ∈ (Finpartition.atomise U (Wfam U)).parts,
        #(B \ {A ∈ RU.parts | A ⊆ B}.biUnion id) ≤ m) := fun U hU ↦ by
    have hr_lt : rem < L := Nat.mod_lt c hLpos
    have hdm : L * m + rem = c := Nat.div_add_mod c L
    let beq := if #U = c then rem else rem + 1
    have hbeq_le : beq ≤ L := by
      dsimp only [beq]
      split_ifs
      exacts [by omega, by omega]
    have hm4 : 4 ≤ m := by
      change 4 ≤ n / t / L
      rw [Nat.div_div_eq_div_mul]
      exact (Nat.le_div_iff_mul_le (mul_pos (by omega) hLpos)).mpr
        (by linarith [(Nat.mul_le_mul_left 4 hstep_le).trans hcard_low])
    have hsum : (L - beq) * m + beq * (m + 1) = #U := by
      rw [Nat.sub_mul, mul_add, mul_one, ← add_assoc,
        Nat.sub_add_cancel (Nat.mul_le_mul_right m hbeq_le)]
      rcases hcard_part U hU with hUc | hUc1
      exacts [by simp [beq, hUc, hdm], by simp [beq, hUc1, ← add_assoc, hdm]]
    refine ⟨(Finpartition.atomise U (Wfam U)).equitabilise hsum,
      fun _ hA ↦ Finpartition.card_eq_of_mem_parts_equitabilise hA, ?_,
      fun _ hB ↦ Finpartition.card_parts_equitabilise_subset_le _ hsum hB⟩
    rw [Finpartition.card_parts_equitabilise _ hsum (by omega)]
    omega
  let Rpart : ∀ U ∈ P.parts, Finpartition U := fun U hU ↦ (hchunk_exists U hU).choose
  have hReq : (P.bind Rpart).IsEquipartition := by
    rw [Finpartition.IsEquipartition, Set.equitableOn_iff_exists_eq_eq_add_one]
    exact ⟨m, fun A hA ↦ let ⟨U, hU, hAU⟩ := Finpartition.mem_bind.mp hA
      (hchunk_exists U hU).choose_spec.1 A hAU⟩
  have hRcard : #(P.bind Rpart).parts = t * L := by
    rw [Finpartition.card_bind, sum_congr rfl fun U _ ↦
        (hchunk_exists U.val U.property).choose_spec.2.1,
      sum_const, card_attach, smul_eq_mul]
  have hR_sum := bind_offDiag_sum_ge G p P Rpart
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ge : (n : ℝ) / (2 * (t : ℝ)) ≤ (c : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (le_two_mul_div (show 0 < t by omega) (show 1 ≤ c by omega)).trans_eq
      (Nat.mul_comm (2 * t) c)
  have hm_le : (m : ℝ) ≤ (c : ℝ) / ((M : ℝ) * (2 : ℝ) ^ t) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.div_mul_le_self c L))
  have hU_ge_c : ∀ X ∈ P.parts, (c : ℝ) ≤ (#X : ℝ) := fun X hX ↦ by
    rcases hcard_part X hX with h | h
    exacts [by exact_mod_cast (by omega : c ≤ #X), by exact_mod_cast (by omega : c ≤ #X)]
  have hη_ge : 2 ≤ η * (n : ℝ) := by linarith only [(div_le_iff₀ hηpos).mp hcard_η]
  have hη_part : ∀ X ∈ P.parts, 2 * η * (n : ℝ) ≤ (ε ^ 2 / (16 * b)) * (#X : ℝ) := fun X hX ↦ by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
    calc 2 * η * (n : ℝ) ≤ 2 * (ε ^ 2 / (64 * b * (T : ℝ))) * (n : ℝ) := by gcongr
      _ = (ε ^ 2 / (32 * b)) * ((n : ℝ) / (T : ℝ)) := by
          field_simp
          ring
      _ ≤ (ε ^ 2 / (32 * b)) * ((n : ℝ) / (t : ℝ)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hnpos.le htpos (by exact_mod_cast htT)) (by positivity)
      _ = (ε ^ 2 / (16 * b)) * ((n : ℝ) / (2 * (t : ℝ))) := by ring
      _ ≤ (ε ^ 2 / (16 * b)) * (#X : ℝ) :=
          mul_le_mul_of_nonneg_left (hc_ge.trans (hU_ge_c X hX)) (by positivity)
  have hsdiff_bound : ∀ {X Y : Finset V} (hX : X ∈ P.parts) (hY : Y ∈ P.parts),
      X ≠ Y → ¬ G.IsSparseRegular ε p X Y →
        (#(irregularWitness G ε p X Y \
          ({A ∈ (Rpart X hX).parts | A ⊆ irregularWitness G ε p X Y}.biUnion id)) : ℝ) ≤
          (ε / (32 * b)) * (#(irregularWitness G ε p X Y) : ℝ) :=
      fun {X Y} hX hY hXY hirrXY ↦ by
    set X' := irregularWitness G ε p X Y
    have hsp := irregularWitness_spec G hXY hirrXY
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
  have hpart_pos : ∀ X ∈ P.parts, (0 : ℝ) < (#X : ℝ) := fun X hX ↦ by
    linarith only [show (0 : ℝ) < (n : ℝ) / (2 * (t : ℝ)) by positivity, hc_ge, hU_ge_c X hX]
  refine ⟨Rpart, hReq, hRcard, ?_⟩
  rw [offDiagSparseEnergy, offDiagSparseEnergy, le_div_iff₀ (sq_pos_of_pos hnpos), add_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos hnpos).ne']
  let g : Finset V → Finset V → ℝ := fun U W ↦
    if U ≠ W then (#U : ℝ) * (#W : ℝ) * (G.sparseDensity p U W) ^ 2 else 0
  let f : Finset V → Finset V → ℝ := fun U W ↦
    if (U, W) ∈ G.irregularSparsePairs ε p P then (ε ^ 4 / 16) * ((#U : ℝ) * (#W : ℝ)) else 0
  have hsum_P : ∑ U ∈ P.parts, ∑ W ∈ P.parts, g U W =
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, g U.val W.val := by
    rw [← sum_attach P.parts]
    exact sum_congr rfl fun _ _ ↦ (sum_attach P.parts _).symm
  have hsum_all : (∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, g U.val W.val) +
      (∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach, f U.val W.val) ≤
      ∑ U ∈ P.parts.attach, ∑ W ∈ P.parts.attach,
        (if U.val ≠ W.val then ∑ A ∈ (Rpart U.val U.property).parts, ∑ B ∈
            (Rpart W.val W.property).parts,
            (#A : ℝ) * (#B : ℝ) * (G.sparseDensity p A B) ^ 2 else 0) := by
    simp_rw [← sum_add_distrib]
    refine sum_le_sum fun U _ ↦ sum_le_sum fun W _ ↦ ?_
    dsimp only [g, f]
    by_cases hne : U.val ≠ W.val
    · rw [ite_eq_left hne, ite_eq_left hne]
      split_ifs with hm
      · exact irregular_pair_energy_bump G hU_unif hp hb hε0 hε1
          (P.disjoint U.property W.property hne) hne
          (mem_irregularSparsePairs_iff.mp hm).2 (hpart_pos U.val U.property)
              (hpart_pos W.val W.property)
          (Rpart U.val U.property) (Rpart W.val W.property) hη_ge (hη_part U.val U.property)
              (hη_part W.val W.property)
          (hsdiff_bound U.property W.property hne (mem_irregularSparsePairs_iff.mp hm).2)
          (hsdiff_bound W.property U.property hne.symm
            (fun h ↦ (mem_irregularSparsePairs_iff.mp hm).2 h.symm))
      · rw [add_zero]
        exact mul_sparseDensity_sq_le_finpartition G p (P.nonempty_of_mem_parts U.property)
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
      rw [mem_filter, mem_product, mem_irregularSparsePairs_iff, mem_offDiag]
      tauto]
    have hoff_ge : (t : ℝ) ^ 2 / 2 ≤ (#P.parts.offDiag : ℝ) := by
      rw [offDiag_card]
      have hreal : ((t * t : ℕ) : ℝ) ≤ ((2 * (t * t - t) : ℕ) : ℝ) := by
        exact_mod_cast (show t * t ≤ 2 * (t * t - t) by
          have h2t : 2 * t ≤ t * t := Nat.mul_le_mul_right t ht2
          omega)
      push_cast at hreal
      linarith only [hreal]
    calc (ε ^ 5 / 128) * (n : ℝ) ^ 2
        = (ε * ((t : ℝ) ^ 2 / 2)) * ((ε ^ 4 / 64) * ((n : ℝ) ^ 2 / (t : ℝ) ^ 2)) := by
          field_simp
          ring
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
  rw [hsum_P]
  linarith only [hsum_all, hsum_bump, hR_sum]

/-- **Simultaneous `r`-Color Kohayakawa–Rödl Sparse Regularity Lemma**: for every `1 ≤ r`,
`0 < ε`, `1 ≤ b`, and `1 ≤ t₀`, there exist `0 < η` and `t₀ ≤ T₁` such that for every finite vertex
type `V` with `T₁ ≤ |V|`, every `0 < p ≤ 1`, and every `r`-tuple `G : Fin r → SimpleGraph V` of
`(η, b, p)`-upper-uniform graphs, `V` admits an equipartition `P` into `t₀ ≤ #P.parts ≤ T₁` parts
with at most `ε * #P.parts.offDiag` `(ε, p)`-irregular ordered pairs in every color `i : Fin r`. -/
theorem kohayakawa_rodl_sparse_regularity_multicolor.{u} {r t₀ : ℕ} {ε b : ℝ}
    (hr : 1 ≤ r) (hε : 0 < ε) (hb : 1 ≤ b) (ht₀ : 1 ≤ t₀) :
    ∃ η : ℝ, 0 < η ∧ ∃ T₁ : ℕ, t₀ ≤ T₁ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : Fin r → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
        {p : ℝ}, 0 < p → p ≤ 1 → T₁ ≤ Fintype.card V →
        (∀ i : Fin r, (G i).IsUpperUniform η b p) →
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.IsEquipartition ∧ t₀ ≤ #P.parts ∧ #P.parts ≤ T₁ ∧
          ∀ i : Fin r, (#((G i).irregularSparsePairs ε p P) : ℝ) ≤ ε * (#P.parts.offDiag : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, t₀, le_rfl, fun {V} _ _ G _ {p} _ _ hcard _ ↦ ?_⟩
    obtain ⟨P, hPeq, hPcard⟩ := Finpartition.exists_equipartition_card_eq
      (Finset.univ : Finset V) (Nat.pos_iff_ne_zero.mp ht₀) (by rwa [card_univ])
    refine ⟨P, hPeq, hPcard.ge, hPcard.le, fun i ↦ ?_⟩
    rw [show (G i).irregularSparsePairs ε p P = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (mem_irregularSparsePairs_iff.mp hx).2 ((G i).isSparseRegular_of_one_le hε1 x.1 x.2),
      card_empty, Nat.cast_zero]
    positivity
  push Not at hε1
  let M : ℕ := max 1 ⌈32 * b / ε ^ 2⌉₊
  let step : ℕ → ℕ := fun t ↦ t * (M * 2 ^ t)
  let K : ℕ := ⌊128 * (r : ℝ) * b ^ 2 / ε ^ 5⌋₊ + 1
  let tInit : ℕ := t₀ + 1
  let Tparts : ℕ := step^[K] tInit
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_real : 32 * b / ε ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have htInit2 : 2 ≤ tInit := Nat.succ_le_succ ht₀
  have hstep_ge : ∀ t, t ≤ step t := fun t ↦
    Nat.le_mul_of_pos_right t (mul_pos (by omega) (by positivity))
  have hstep_mono : Monotone step := fun _ _ hab ↦
    Nat.mul_le_mul hab (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) hab))
  have hiter_mono : ∀ {a c}, a ≤ c → step^[a] tInit ≤ step^[c] tInit := fun {a c} hac ↦ by
    induction c with
    | zero => rw [Nat.le_zero.mp hac]
    | succ c ih =>
      rcases Nat.eq_or_lt_of_le hac with rfl | hlt
      · exact le_rfl
      · rw [Function.iterate_succ_apply']
        exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hstep_ge _)
  have hTparts_ge : tInit ≤ Tparts := hiter_mono (Nat.zero_le K)
  have hTpos : (0 : ℝ) < (Tparts : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb
  let η : ℝ := ε ^ 2 / (64 * (r : ℝ) * b * (Tparts : ℝ))
  have hηpos : 0 < η :=
    div_pos (sq_pos_of_pos hε) (mul_pos (mul_pos (mul_pos (by norm_num) hrpos) hbpos) hTpos)
  have hη_le : η ≤ ε ^ 2 / (64 * b * (Tparts : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
    calc 64 * b * (Tparts : ℝ) = 1 * (64 * b * (Tparts : ℝ)) := (one_mul _).symm
      _ ≤ (r : ℝ) * (64 * b * (Tparts : ℝ)) := mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ = 64 * (r : ℝ) * b * (Tparts : ℝ) := by ring
  let T₁ : ℕ := max Tparts (⌈2 / η⌉₊ + 4 * Tparts)
  refine ⟨η, hηpos, T₁, by omega, fun {V} _ _ G _ {p} hp _ hcard hU_unif ↦ ?_⟩
  have hcard_4T : 4 * Tparts ≤ Fintype.card V :=
    (Nat.le_add_left _ _).trans ((le_max_right _ _).trans hcard)
  have hcard_η : 2 / η ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_add_right _ _).trans ((le_max_right _ _).trans hcard))
  have henergy_le : ∀ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition → #P.parts ≤ Tparts →
      ∑ i : Fin r, offDiagSparseEnergy (G i) p P ≤ (r : ℝ) * b ^ 2 := fun P hPeq hPsize ↦ by
    have hsingle : ∀ i : Fin r, offDiagSparseEnergy (G i) p P ≤ b ^ 2 := fun i ↦ by
      refine offDiagSparseEnergy_le_sq (G i) (hU_unif i) hp fun U hU ↦ ?_
      have hPpos : 0 < #P.parts := card_pos.mpr ⟨U, hU⟩
      set c := Fintype.card V / #P.parts
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le hPpos).mpr
        (by linarith [(Nat.mul_le_mul_left 4 hPsize).trans hcard_4T])
      have hreal : (Fintype.card V : ℝ) ≤ 2 * (#P.parts : ℝ) * (c : ℝ) := by
        exact_mod_cast le_two_mul_div hPpos hc1
      have hcoef : η * (2 * (#P.parts : ℝ)) ≤ 1 := by
        have hPT : (#P.parts : ℝ) ≤ (Tparts : ℝ) := by exact_mod_cast hPsize
        have h2le64 : (2 : ℝ) ≤ 64 * b := by linarith only [hb]
        refine (mul_le_mul_of_nonneg_right hη_le (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        linarith only [mul_le_mul (show ε ^ 2 ≤ 1 by nlinarith only [hε, hε1])
          (show 2 * (#P.parts : ℝ) ≤ 2 * (Tparts : ℝ) by linarith only [hPT]) (by positivity)
          zero_le_one, mul_le_mul_of_nonneg_right h2le64 hTpos.le]
      have hUge : (c : ℝ) ≤ (#U : ℝ) := by
        exact_mod_cast (by simpa only [card_univ] using hPeq.average_le_card_part hU : c ≤ #U)
      linarith only [mul_le_mul_of_nonneg_left hreal hηpos.le,
        mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) c), hUge]
    exact (sum_le_sum fun i _ ↦ hsingle i).trans_eq (by simp)
  have hind : ∀ s ≤ K, ∃ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition ∧ tInit ≤ #P.parts ∧ #P.parts ≤ step^[s] tInit ∧
      ((∀ i : Fin r, (#((G i).irregularSparsePairs ε p P) : ℝ) ≤ ε * (#P.parts.offDiag : ℝ)) ∨
        (s : ℝ) * (ε ^ 5 / 128) ≤ ∑ i : Fin r, offDiagSparseEnergy (G i) p P) := fun s hsK ↦ by
    induction s with
    | zero =>
      obtain ⟨P₀, hP₀eq, hP₀card⟩ := Finpartition.exists_equipartition_card_eq
        (Finset.univ : Finset V) (by omega : tInit ≠ 0)
        ((card_univ (α := V)).symm ▸ hTparts_ge.trans ((le_max_left _ _).trans hcard))
      exact ⟨P₀, hP₀eq, hP₀card.ge, hP₀card.le,
        Or.inr (by simpa using sum_nonneg fun i _ ↦ offDiagSparseEnergy_nonneg (G i) p P₀)⟩
    | succ s ih =>
      obtain ⟨P, hPeq, hPlow, hPhigh, hPcase⟩ := ih (Nat.le_of_succ_le hsK)
      by_cases hreg : ∀ i : Fin r,
          (#((G i).irregularSparsePairs ε p P) : ℝ) ≤ ε * (#P.parts.offDiag : ℝ)
      · refine ⟨P, hPeq, hPlow, ?_, Or.inl hreg⟩
        rw [Function.iterate_succ_apply']
        exact hPhigh.trans (hstep_ge _)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r,
          ε * (#P.parts.offDiag : ℝ) < (#((G i₀).irregularSparsePairs ε p P) : ℝ) := by
        simpa only [not_forall, not_le] using hreg
      have hstep_le : #P.parts * (M * 2 ^ #P.parts) ≤ Tparts :=
        (hstep_mono hPhigh).trans <| (Function.iterate_succ_apply' step s tInit) ▸ hiter_mono hsK
      obtain ⟨Rpart, hReq, hRcard, hRenergy₀⟩ := exists_bind_sparseEnergy_increment (G i₀)
        hε hε1 hb hp hM_real hM1 hηpos hη_le (by omega) hcard_4T hcard_η (hU_unif i₀)
        hPeq (htInit2.trans hPlow) hstep_le hi₀
      have hsum_inc : (∑ i : Fin r, offDiagSparseEnergy (G i) p P) + ε ^ 5 / 128 ≤
          ∑ i : Fin r, offDiagSparseEnergy (G i) p (P.bind Rpart) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ offDiagSparseEnergy (G i) p P)
            (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ offDiagSparseEnergy (G i) p (P.bind Rpart))
            (Finset.mem_univ i₀)]
        have hrest := sum_le_sum fun i (_ : i ∈ Finset.univ.erase i₀) ↦
          offDiagSparseEnergy_le_bind (G i) p P Rpart
        linarith only [hRenergy₀, hrest]
      refine ⟨P.bind Rpart, hReq, hPlow.trans (hRcard ▸ hstep_ge _), ?_, Or.inr ?_⟩
      · rw [hRcard, Function.iterate_succ_apply']
        exact hstep_mono hPhigh
      · push_cast
        linarith only [hPcase.resolve_left hreg, hsum_inc]
  obtain ⟨P, hPeq, hPlow, hPhigh, hPcase⟩ := hind K le_rfl
  refine ⟨P, hPeq, (Nat.le_succ t₀).trans hPlow, hPhigh.trans (le_max_left _ _),
    hPcase.resolve_right fun hE ↦ ?_⟩
  have h1 : 128 * (r : ℝ) * b ^ 2 / ε ^ 5 < (K : ℝ) := by
    simpa [K, Nat.cast_add] using Nat.lt_floor_add_one (128 * (r : ℝ) * b ^ 2 / ε ^ 5)
  linarith only [hE, henergy_le P hPeq hPhigh,
    mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < ε ^ 5 / 128 by positivity),
    show (128 * (r : ℝ) * b ^ 2 / ε ^ 5) * (ε ^ 5 / 128) = (r : ℝ) * b ^ 2 by field_simp]

end MulticolorSparseRegularity

/-! ### Section 3: Monochromatic `(ε, p)`-Sparse-Regular `k`-Clique Extraction -/

section MonochromaticCliqueExtraction

private lemma isUpperUniform_mono_eta {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {η η₀ b p : ℝ} (h : G.IsUpperUniform η b p) (hη : η ≤ η₀) :
    G.IsUpperUniform η₀ b p := by
  rw [isUpperUniform_iff] at h ⊢
  intro U W hd hU hW
  have hmul : η * (Fintype.card V : ℝ) ≤ η₀ * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)
  exact h U W hd (hmul.trans hU) (hmul.trans hW)

private lemma isSparseRegular_of_subset_card_eq {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] {ε' p : ℝ} {U W U₀ W₀ : Finset V} {m : ℕ}
    (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1) (hm : 1 ≤ m)
    (hU₀ : U₀ ⊆ U) (hW₀ : W₀ ⊆ W) (hcU₀ : #U₀ = m) (hcW₀ : #W₀ = m)
    (hcU : #U ≤ m + 1) (hcW : #W ≤ m + 1)
    (hreg : H.IsSparseRegular (ε' / 4) p U W) :
    H.IsSparseRegular ε' p U₀ W₀ := by
  rw [isSparseRegular_iff] at hreg ⊢
  intro X' hX' Y' hY' hcX' hcY'
  rw [hcU₀] at hcX'
  rw [hcW₀] at hcY'
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hU2m : (#U : ℝ) ≤ 2 * (m : ℝ) := by
    linarith [show (#U : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast hcU]
  have hW2m : (#W : ℝ) ≤ 2 * (m : ℝ) := by
    linarith [show (#W : ℝ) ≤ (m : ℝ) + 1 by exact_mod_cast hcW]
  have h1 := hreg X' (hX'.trans hU₀) Y' (hY'.trans hW₀)
    (by nlinarith only [hε'0, hU2m, hcX']) (by nlinarith only [hε'0, hW2m, hcY'])
  have h2 := hreg U₀ hU₀ W₀ hW₀
    (by linarith [hcU₀ ▸ show (ε' / 4) * (#U : ℝ) ≤ (m : ℝ) by nlinarith only [hε'1, hm1, hU2m]])
    (by linarith [hcW₀ ▸ show (ε' / 4) * (#W : ℝ) ≤ (m : ℝ) by nlinarith only [hε'1, hm1, hW2m]])
  rw [abs_sub_comm] at h2
  linarith only [abs_sub_le (H.sparseDensity p X' Y') (H.sparseDensity p U W)
    (H.sparseDensity p U₀ W₀), h1, h2, hε'0]

private lemma exists_pairwise_sparseRegular_parts {V : Type*} [Fintype V] [DecidableEq V]
    {r R : ℕ} (hr : 1 ≤ r) (hR : 1 ≤ R) (G : Fin r → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] {ε_reg p : ℝ} (hε_pos : 0 < ε_reg)
    (hε_bound : ε_reg ≤ 1 / (8 * (r : ℝ) * (R : ℝ) ^ 2))
    (P : Finpartition (Finset.univ : Finset V)) (hT : 4 * R ≤ #P.parts)
    (hreg : ∀ i : Fin r,
      (#((G i).irregularSparsePairs ε_reg p P) : ℝ) ≤ ε_reg * (#P.parts.offDiag : ℝ)) :
    ∃ q : Fin R → Finset V,
      (∀ a : Fin R, q a ∈ P.parts) ∧ Function.Injective q ∧
      ∀ a b : Fin R, a ≠ b → ∀ i : Fin r, (G i).IsSparseRegular ε_reg p (q a) (q b) := by
  classical
  set T := #P.parts
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let Bad : Finset (Finset V × Finset V) :=
    Finset.univ.biUnion fun i : Fin r ↦ (G i).irregularSparsePairs ε_reg p P
  have hBad_sub : Bad ⊆ P.parts.offDiag := fun x hx ↦ by
    rcases mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact (mem_irregularSparsePairs_iff.mp hxi).1
  have hBad_symm : ∀ {U W : Finset V}, (U, W) ∈ Bad ↔ (W, U) ∈ Bad := by
    have hdir : ∀ {A B : Finset V}, (A, B) ∈ Bad → (B, A) ∈ Bad := fun {A B} hAB ↦ by
      rcases mem_biUnion.mp hAB with ⟨i, hi, hABi⟩
      rcases mem_irregularSparsePairs_iff.mp hABi with ⟨hoff, hirr⟩
      rcases mem_offDiag.mp hoff with ⟨hA, hB, hne⟩
      refine mem_biUnion.mpr ⟨i, hi, mem_irregularSparsePairs_iff.mpr
        ⟨mem_offDiag.mpr ⟨hB, hA, hne.symm⟩, fun hBA ↦ hirr ?_⟩⟩
      exact ((G i).isSparseRegular_comm ε_reg p A B).mpr hBA
    exact fun {U W} ↦ ⟨hdir, hdir⟩
  have hoff_lt : (#P.parts.offDiag : ℝ) < (T : ℝ) ^ 2 := by
    rw [offDiag_card]
    have hTT : T ≤ T * T := Nat.le_mul_of_pos_left T (by omega)
    have hreal : ((T * T - T : ℕ) : ℝ) < ((T * T : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hsq_cast : ((T * T : ℕ) : ℝ) = (T : ℝ) ^ 2 := by
      push_cast
      ring
    linarith [hsq_cast]
  have hBad_lt : (#Bad : ℝ) < (T : ℝ) ^ 2 / (8 * (R : ℝ) ^ 2) := by
    calc (#Bad : ℝ) ≤ ∑ i : Fin r, (#((G i).irregularSparsePairs ε_reg p P) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i : Fin r, ε_reg * (#P.parts.offDiag : ℝ) := sum_le_sum fun i _ ↦ hreg i
      _ = (r : ℝ) * (ε_reg * (#P.parts.offDiag : ℝ)) := by simp
      _ < (r : ℝ) * (ε_reg * (T : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hoff_lt hε_pos) hr_pos
      _ ≤ (r : ℝ) * ((1 / (8 * (r : ℝ) * (R : ℝ) ^ 2)) * (T : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hε_bound (sq_nonneg _)) hr_pos.le
      _ = (T : ℝ) ^ 2 / (8 * (R : ℝ) ^ 2) := by field_simp
  let badDeg : Finset V → ℕ := fun U ↦ #(P.parts.filter fun W ↦ (U, W) ∈ Bad)
  have hsum_deg : ∑ U ∈ P.parts, badDeg U = #Bad := by
    have hBad_eq : (P.parts ×ˢ P.parts).filter (fun x ↦ x ∈ Bad) = Bad := by
      ext ⟨U, W⟩
      simp only [mem_filter, mem_product, and_iff_right_iff_imp]
      exact fun hm ↦ ⟨(mem_offDiag.mp (hBad_sub hm)).1, (mem_offDiag.mp (hBad_sub hm)).2.1⟩
    rw [← hBad_eq, card_filter, sum_product]
    exact sum_congr rfl fun U _ ↦ card_filter _ _
  set thresh : ℝ := (T : ℝ) / (4 * (R : ℝ))
  have hthresh_pos : 0 < thresh := by positivity
  have hthresh_ge_one : 1 ≤ thresh := (one_le_div (by positivity)).mpr (by exact_mod_cast hT)
  let Good : Finset (Finset V) := P.parts.filter fun U ↦ (badDeg U : ℝ) < thresh
  let Heavy : Finset (Finset V) := P.parts.filter fun U ↦ ¬ (badDeg U : ℝ) < thresh
  have hGood_gt : (T : ℝ) / 2 < (#Good : ℝ) := by
    have hpart_add : (#Good : ℝ) + (#Heavy : ℝ) = (T : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (fun U ↦ (badDeg U : ℝ) < thresh)
    have hHeavy_mul : (#Heavy : ℝ) * thresh ≤ (#Bad : ℝ) := by
      calc (#Heavy : ℝ) * thresh = ∑ _U ∈ Heavy, thresh := by simp
        _ ≤ ∑ U ∈ Heavy, (badDeg U : ℝ) :=
            sum_le_sum fun U hU ↦ not_lt.mp (mem_filter.mp hU).2
        _ ≤ ∑ U ∈ P.parts, (badDeg U : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
        _ = (#Bad : ℝ) := by exact_mod_cast hsum_deg
    have h1 : (#Heavy : ℝ) * thresh < ((T : ℝ) / (2 * (R : ℝ))) * thresh := by
      have hEq : (T : ℝ) ^ 2 / (8 * (R : ℝ) ^ 2) = ((T : ℝ) / (2 * (R : ℝ))) * thresh := by
        dsimp only [thresh]
        field_simp
        ring
      exact hHeavy_mul.trans_lt (hEq ▸ hBad_lt)
    have h2 : (#Heavy : ℝ) < (T : ℝ) / (2 * (R : ℝ)) :=
      lt_of_mul_lt_mul_right h1 hthresh_pos.le
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hHeavy_lt : (#Heavy : ℝ) < (T : ℝ) / 2 :=
      h2.trans_le (div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith))
    linarith only [hpart_add, hHeavy_lt]
  have hind : ∀ s ≤ R, ∃ q : Fin s → Finset V,
      (∀ a : Fin s, q a ∈ Good) ∧ Function.Injective q ∧
      ∀ a b : Fin s, a ≠ b → (q a, q b) ∉ Bad := fun s hsR ↦ by
    induction s with
    | zero =>
      exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ s ih =>
      obtain ⟨q, hqGood, hqInj, hqBad⟩ := ih (Nat.le_of_succ_le hsR)
      let Forb : Finset (Finset V) := Finset.univ.biUnion fun j : Fin s ↦
        insert (q j) (P.parts.filter fun W ↦ (q j, W) ∈ Bad)
      have hForb_lt : (#Forb : ℝ) < (#Good : ℝ) := by
        have hterm : ∀ j : Fin s,
            (#(insert (q j) (P.parts.filter fun W ↦ (q j, W) ∈ Bad)) : ℝ) ≤
              (T : ℝ) / (2 * (R : ℝ)) := fun j ↦ by
          have hreal : (#(insert (q j) (P.parts.filter fun W ↦ (q j, W) ∈ Bad)) : ℝ) ≤
              ((badDeg (q j) + 1 : ℕ) : ℝ) := by exact_mod_cast card_insert_le _ _
          push_cast at hreal
          have hdeg_lt : (badDeg (q j) : ℝ) < thresh := (mem_filter.mp (hqGood j)).2
          have h2th : 2 * thresh = (T : ℝ) / (2 * (R : ℝ)) := by
            dsimp only [thresh]
            field_simp
            ring
          linarith only [hreal, hthresh_ge_one, hdeg_lt, h2th]
        have hs_lt : (s : ℝ) < (R : ℝ) := by exact_mod_cast hsR
        calc (#Forb : ℝ) ≤ ∑ j : Fin s,
              (#(insert (q j) (P.parts.filter fun W ↦ (q j, W) ∈ Bad)) : ℝ) := by
              exact_mod_cast card_biUnion_le
          _ ≤ ∑ _j : Fin s, (T : ℝ) / (2 * (R : ℝ)) := sum_le_sum fun j _ ↦ hterm j
          _ = (s : ℝ) * ((T : ℝ) / (2 * (R : ℝ))) := by simp
          _ < (R : ℝ) * ((T : ℝ) / (2 * (R : ℝ))) :=
              mul_lt_mul_of_pos_right hs_lt (by positivity)
          _ = (T : ℝ) / 2 := by field_simp
          _ < (#Good : ℝ) := hGood_gt
      have hForb_nat : #Forb < #Good := Nat.cast_lt.mp hForb_lt
      have hsdiff_ne : (Good \ Forb).Nonempty := card_pos.mp <| by
        have hcov : Good ⊆ (Good \ Forb) ∪ Forb := fun x hx ↦
          if hxF : x ∈ Forb then mem_union_right _ hxF
          else mem_union_left _ (mem_sdiff.mpr ⟨hx, hxF⟩)
        have hle := (card_le_card hcov).trans (card_union_le _ _)
        omega
      obtain ⟨U₀, hU₀_mem⟩ := hsdiff_ne
      rcases mem_sdiff.mp hU₀_mem with ⟨hU₀Good, hU₀NotForb⟩
      let q' : Fin (s + 1) → Finset V := Fin.cases U₀ q
      have hU₀_ne : ∀ j : Fin s, U₀ ≠ q j := fun j hEq ↦
        hU₀NotForb (mem_biUnion.mpr ⟨j, mem_univ j, mem_insert.mpr (Or.inl hEq)⟩)
      have hq'Inj : Function.Injective q' := by
        refine Fin.cases ?_ (fun i ↦ ?_)
        · exact Fin.cases (fun _ ↦ rfl) (fun j hEq ↦ (hU₀_ne j hEq).elim)
        · exact Fin.cases (fun hEq ↦ (hU₀_ne i hEq.symm).elim)
            (fun j hEq ↦ congrArg Fin.succ (hqInj hEq))
      have hU₀_notBad : ∀ j : Fin s, (q j, U₀) ∉ Bad := fun j hB ↦
        hU₀NotForb (mem_biUnion.mpr ⟨j, mem_univ j,
          mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hU₀Good).1, hB⟩)⟩)
      have hq'Bad : ∀ a b : Fin (s + 1), a ≠ b → (q' a, q' b) ∉ Bad := by
        refine Fin.cases ?_ (fun i ↦ ?_)
        · refine Fin.cases (fun h00 ↦ (h00 rfl).elim) (fun j _ hB ↦ ?_)
          exact hU₀_notBad j (hBad_symm.mp hB)
        · refine Fin.cases (fun _ ↦ hU₀_notBad i) (fun j hne ↦ ?_)
          exact hqBad i j (fun hEq ↦ hne (congrArg Fin.succ hEq))
      exact ⟨q', Fin.cases hU₀Good hqGood, hq'Inj, hq'Bad⟩
  obtain ⟨q, hqGood, hqInj, hqBad⟩ := hind R le_rfl
  refine ⟨q, fun a ↦ (mem_filter.mp (hqGood a)).1, hqInj, fun a b hab i ↦ ?_⟩
  by_contra hirr
  have hoff : (q a, q b) ∈ P.parts.offDiag :=
    mem_offDiag.mpr ⟨(mem_filter.mp (hqGood a)).1, (mem_filter.mp (hqGood b)).1, hqInj.ne hab⟩
  exact hqBad a b hab (mem_biUnion.mpr ⟨i, mem_univ i,
    mem_irregularSparsePairs_iff.mpr ⟨hoff, hirr⟩⟩)

private lemma exists_color_sparseDensity_ge {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {F : SimpleGraph V} [DecidableRel F.Adj]
    (C : F.EdgeLabeling (Fin r)) {η p : ℝ} (hF : F.IsAmbientSparseUniform η p)
    (hη_quarter : η ≤ 1 / 4) (hp : 0 < p) {X Y : Finset V} (hd : Disjoint X Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hX : η * (Fintype.card V : ℝ) ≤ (#X : ℝ)) (hY : η * (Fintype.card V : ℝ) ≤ (#Y : ℝ)) :
    ∃ i : Fin r, 1 / (2 * (r : ℝ)) ≤ (C.labelGraph i).sparseDensity p X Y := by
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hYpos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hYne.card_pos
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinter_sub : F.interedges X Y ⊆
      Finset.univ.biUnion fun i : Fin r ↦ (C.labelGraph i).interedges X Y := by
    intro ⟨x, y⟩ hxy
    rcases F.mem_interedges_iff.mp hxy with ⟨hx, hy, hadj⟩
    refine mem_biUnion.mpr ⟨C ⟨s(x, y), hadj⟩, mem_univ _, ?_⟩
    exact (C.labelGraph (C ⟨s(x, y), hadj⟩)).mem_interedges_iff.mpr
      ⟨hx, hy, (EdgeLabeling.labelGraph_adj x y).mpr ⟨hadj, rfl⟩⟩
  have hcard_le : (#(F.interedges X Y) : ℝ) ≤
      ∑ i : Fin r, (#((C.labelGraph i).interedges X Y) : ℝ) := by
    exact_mod_cast (card_le_card hinter_sub).trans card_biUnion_le
  have hsum_dens : F.sparseDensity p X Y ≤
      ∑ i : Fin r, (C.labelGraph i).sparseDensity p X Y := by
    rw [← mul_le_mul_iff_right₀ (a := (#X : ℝ) * (#Y : ℝ)) (mul_pos hXpos hYpos),
      mul_sum, mul_sparseDensity_eq_interedges F p hXne hYne,
      sum_congr rfl fun i _ ↦ mul_sparseDensity_eq_interedges (C.labelGraph i) p hXne hYne]
    simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hcard_le hp.le
  have hF_ge : 3 / 4 ≤ F.sparseDensity p X Y := by
    have h1 := hF.sparseDensity_ge hp hd hX hY
    linarith only [h1, hη_quarter]
  have hsum_ge : ∑ _i ∈ (Finset.univ : Finset (Fin r)), (1 / (2 * (r : ℝ))) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin r)), (C.labelGraph i).sparseDensity p X Y := by
    have hlhs : ∑ _i ∈ (Finset.univ : Finset (Fin r)), (1 / (2 * (r : ℝ))) = 1 / 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith only [hlhs, hF_ge, hsum_dens]
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le ⟨⟨0, by omega⟩, mem_univ _⟩ hsum_ge
  exact ⟨i, hi⟩

/-- **Monochromatic `(ε, p)`-Sparse-Regular `k`-Clique Extraction**: for every `2 ≤ r`, `1 ≤ k`,
and `0 < ε`, there exist `0 < η ≤ 1 / 4` and `k ≤ M_reg` such that for every `N ≥ 2 * M_reg`,
every `0 < p ≤ 1`, every `(η, p)`-ambient-sparse-uniform graph `F` on `Fin N`, and every
`r`-edge-labeling `C` of `F`, some color class `C.labelGraph i` admits `k` pairwise disjoint
vertex sets `V 0, ..., V (k - 1)` of common size `m ≥ N / (2 * M_reg)` whose distinct pairs are all
`(ε, p)`-sparse-regular with sparse density at least `1 / (2 * r)`. -/
theorem exists_monochromatic_sparseRegular_clique {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∃ M_reg : ℕ, k ≤ M_reg ∧
      ∀ {N : ℕ}, 2 * M_reg ≤ N → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        ∀ (F : SimpleGraph (Fin N)) [DecidableRel F.Adj],
          F.IsAmbientSparseUniform η p →
          ∀ (C : F.EdgeLabeling (Fin r)),
            ∃ (i : Fin r) (m : ℕ) (V : Fin k → Finset (Fin N)),
              N / (2 * M_reg) ≤ m ∧
              (Pairwise fun a b ↦ Disjoint (V a) (V b)) ∧
              (∀ a : Fin k, #(V a) = m) ∧
              (∀ a b : Fin k, a ≠ b →
                (C.labelGraph i).IsSparseRegular ε p (V a) (V b) ∧
                1 / (2 * (r : ℝ)) ≤ (C.labelGraph i).sparseDensity p (V a) (V b)) := by
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  let ε' : ℝ := min ε (1 / (8 * (r : ℝ)))
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le_one : ε' ≤ 1 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact (min_le_right _ _).trans (div_le_one_of_le₀ (by linarith) (by positivity))
  let R : ℕ := multicolorCliqueRamsey (fun _ : Fin r ↦ k)
  have hkR : k ≤ R := by
    obtain ⟨i₀, ⟨g⟩⟩ := isEdgeRamsey_iff.mp
      (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin r ↦ k)) (fun _ ↦ ⟨0, hr1⟩)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g g.injective
  have hR1 : 1 ≤ R := hk.trans hkR
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  let t₀ : ℕ := 4 * R
  have ht₀ : 1 ≤ t₀ := by omega
  let ε_reg : ℝ := min (ε' / 4) (1 / (8 * (r : ℝ) * (R : ℝ) ^ 2))
  have hε_reg_pos : 0 < ε_reg := lt_min (by positivity) (by positivity)
  obtain ⟨η₀, hη₀_pos, T₁, hT₁_ge, hKR⟩ :=
    kohayakawa_rodl_sparse_regularity_multicolor.{0} hr1 hε_reg_pos
      (show (1 : ℝ) ≤ 2 by norm_num) ht₀
  have hT₁_pos : (0 : ℝ) < (T₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  let M_reg : ℕ := T₁
  have hk_le_M : k ≤ M_reg := hkR.trans ((by omega : R ≤ t₀).trans hT₁_ge)
  let η : ℝ := min (1 / 4) (min η₀ (1 / (2 * (T₁ : ℝ))))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hη₀_pos (by positivity))
  have hη_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_η₀ : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_T₁ : η ≤ 1 / (2 * (T₁ : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη_pos, hη_quarter, M_reg, hk_le_M, fun {N} hN {p} hp₀ hp₁ F _ hF C ↦ ?_⟩
  have hcard_N : T₁ ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hunif : ∀ i : Fin r, (C.labelGraph i).IsUpperUniform η₀ 2 p := fun i ↦
    isUpperUniform_mono_eta
      (hF.isUpperUniform_two (hη_quarter.trans (by norm_num)) hp₀.le C.labelGraph_le) hη_le_η₀
  obtain ⟨P, hPeq, hPlow, hPhigh, hPreg⟩ :=
    hKR (fun i ↦ C.labelGraph i) hp₀ hp₁ hcard_N hunif
  set T := #P.parts
  have hT_pos : 0 < T := by omega
  set m := N / T
  have hm_ge_div : N / (2 * M_reg) ≤ m := Nat.div_le_div_left (by omega : T ≤ 2 * M_reg) hT_pos
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hT_pos).mpr (by omega)
  have hpart_bounds : ∀ U ∈ P.parts, m ≤ #U ∧ #U ≤ m + 1 := fun U hU ↦ by
    rcases (by simpa only [card_univ, Fintype.card_fin] using hPeq.card_parts_eq_average hU :
      #U = m ∨ #U = m + 1) with h | h
    exacts [⟨by omega, by omega⟩, ⟨by omega, by omega⟩]
  obtain ⟨q, hqMem, hqInj, hqReg⟩ := exists_pairwise_sparseRegular_parts hr1 hR1
    (fun i ↦ C.labelGraph i) hε_reg_pos (min_le_right _ _) P hPlow hPreg
  have htrim : ∀ a : Fin R, ∃ W ⊆ q a, #W = m := fun a ↦
    exists_subset_card_eq (hpart_bounds (q a) (hqMem a)).1
  let U₀ : Fin R → Finset (Fin N) := fun a ↦ (htrim a).choose
  have hU₀_sub : ∀ a : Fin R, U₀ a ⊆ q a := fun a ↦ (htrim a).choose_spec.1
  have hU₀_card : ∀ a : Fin R, #(U₀ a) = m := fun a ↦ (htrim a).choose_spec.2
  have hU₀_ne : ∀ a : Fin R, (U₀ a).Nonempty := fun a ↦
    card_pos.mp ((hU₀_card a).symm ▸ (by omega : 0 < m))
  have hU₀_disj : ∀ {a b : Fin R}, a ≠ b → Disjoint (U₀ a) (U₀ b) := fun {a b} hab ↦
    Disjoint.mono (hU₀_sub a) (hU₀_sub b) (P.disjoint (hqMem a) (hqMem b) (hqInj.ne hab))
  have hηN_le_m : η * (Fintype.card (Fin N) : ℝ) ≤ (m : ℝ) := by
    rw [Fintype.card_fin]
    have hN_le : (N : ℝ) ≤ 2 * (T₁ : ℝ) * (m : ℝ) := by
      exact_mod_cast (le_two_mul_div hT_pos hm1).trans
        (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hPhigh))
    exact (mul_le_mul hη_le_T₁ hN_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hex_col : ∀ (a b : Fin R), a ≠ b →
      ∃ i : Fin r, 1 / (2 * (r : ℝ)) ≤ (C.labelGraph i).sparseDensity p (U₀ a) (U₀ b) :=
    fun a b hab ↦ exists_color_sparseDensity_ge hr C hF hη_quarter hp₀ (hU₀_disj hab)
      (hU₀_ne a) (hU₀_ne b) ((hU₀_card a).symm ▸ hηN_le_m) ((hU₀_card b).symm ▸ hηN_le_m)
  let colFun : ∀ a b : Fin R, (⊤ : SimpleGraph (Fin R)).Adj a b → Fin r :=
    fun a b hab ↦ if a < b then (hex_col a b hab).choose else (hex_col b a hab.symm).choose
  have hcol_symm : ∀ (a b : Fin R) (hab : (⊤ : SimpleGraph (Fin R)).Adj a b),
      colFun b a hab.symm = colFun a b hab := fun a b hab ↦ by
    dsimp only [colFun]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_right (asymm hlt)]
    · exact (hab rfl).elim
    · rw [ite_eq_right (asymm hgt), ite_eq_left hgt]
  let Cred : TopEdgeLabeling (Fin R) (Fin r) := EdgeLabeling.mk colFun hcol_symm
  have hCred_dens : ∀ (a b : Fin R) (hab : a ≠ b),
      1 / (2 * (r : ℝ)) ≤
        (C.labelGraph (Cred.get a b hab)).sparseDensity p (U₀ a) (U₀ b) := fun a b hab ↦ by
    have hmk : Cred.get a b hab = colFun a b hab := EdgeLabeling.get_mk colFun hcol_symm a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hget : Cred.get a b hab = (hex_col a b hab).choose := by
        simpa only [colFun, ite_eq_left hlt] using hmk
      exact hget ▸ (hex_col a b hab).choose_spec
    · exact (hab rfl).elim
    · have hget : Cred.get a b hab = (hex_col b a hab.symm).choose := by
        simpa only [colFun, ite_eq_right (asymm hgt)] using hmk
      rw [(C.labelGraph _).sparseDensity_comm p (U₀ a) (U₀ b)]
      exact hget ▸ (hex_col b a hab.symm).choose_spec
  obtain ⟨i, ⟨g⟩⟩ := isEdgeRamsey_iff.mp
    (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin r ↦ k)) Cred
  let V : Fin k → Finset (Fin N) := fun a ↦ U₀ (g a)
  refine ⟨i, m, V, hm_ge_div, fun a b hab ↦ hU₀_disj (g.injective.ne hab),
    fun a ↦ hU₀_card (g a), fun a b hab ↦ ⟨?_, ?_⟩⟩
  · have hga_ne : g a ≠ g b := g.injective.ne hab
    have hreg_q : (C.labelGraph i).IsSparseRegular (ε' / 4) p (q (g a)) (q (g b)) :=
      (hqReg (g a) (g b) hga_ne i).mono_eps (min_le_left _ _)
    have hreg_U₀ : (C.labelGraph i).IsSparseRegular ε' p (V a) (V b) :=
      isSparseRegular_of_subset_card_eq (C.labelGraph i) hε'_pos.le hε'_le_one hm1
        (hU₀_sub (g a)) (hU₀_sub (g b)) (hU₀_card (g a)) (hU₀_card (g b))
        (hpart_bounds (q (g a)) (hqMem (g a))).2
        (hpart_bounds (q (g b)) (hqMem (g b))).2 hreg_q
    exact hreg_U₀.mono_eps hε'_le
  · have hadj : (Cred.labelGraph i).Adj (g a) (g b) := g.toHom.map_adj hab
    obtain ⟨hga_ne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (g a) (g b)).mp hadj
    exact hget ▸ hCred_dens (g a) (g b) hga_ne

end MonochromaticCliqueExtraction

end SimpleGraph

end
