module

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import PaperLib.Combinatorics.Digraph.FeedbackArcSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Triangle Counting, Moon's Formula, and Fox–Sudakov Triangle Supersaturation

This module develops quantitative cyclic-triangle counting in directed graphs and tournaments,
Moon's classical outdegree formula, and Fox–Sudakov's (2008) quadratic feedback-arc
supersaturation bound:

1. **Cyclic triangle counting**: `Digraph.cyclicTriangleFinset`, `Digraph.cyclicTriangleCount`,
   and `Digraph.orderedCyclicTriangleFinset`, with `Set.ncard` agreement, `⊥`/converse/`Iso`/
   `mapEquiv` invariance, tournament transitivity/acyclicity equivalence, and the `3`-to-`1`
   oriented identity `(D.orderedCyclicTriangleFinset).card = 3 * D.cyclicTriangleCount`.
2. **Moon's cyclic triangle formula**: for any finite tournament `T` on `V`,
   `T.cyclicTriangleCount + ∑ v: V, (T.outDegree v).choose 2 = (Fintype.card V).choose 3`
   (`Digraph.IsTournament.cyclicTriangleCount_eq`), and its quadratic score-deviation identity
   `2 * T.cyclicTriangleCount = ∑ i, (a_i^2 - s_i^2)` for `a_i = |V| - 1 - i`.
3. **Abel/Karamata majorization, span bound, and Fox–Sudakov Lemma 1.3**: ordering vertices by
   non-increasing outdegree, identifying prefix deficits `∑_{i < k} (a_i - s_i)` with cut
   backward-arc counts `back(k)`, applying discrete Abel summation to bound
   `∑_{(i,j) ∈ B} (j - i) ≤ 2 * T.cyclicTriangleCount`, proving the combinatorial span bound
   `B.card ^ 2 ≤ 4 * N * ∑_{(i,j) ∈ B} (j - i)`, and deducing Fox–Sudakov's tournament triangle
   supersaturation and removal bounds.
4. **Non-vacuity witnesses on `Fin 3`**: exact values on `Digraph.cycTournamentFinThree` (`1, 1`)
   and `Digraph.ofLinearOrder (inferInstance: LinearOrder (Fin 3))` (`0, 0`).

### Boundary regimes
All counting definitions and theorems hold for arbitrary `[Fintype V]`, including empty vertex
sets (`|V| = 0`, where both sides of every inequality vanish). The `3`-to-`1` identity
`D.orderedCyclicTriangleFinset.card = 3 * D.cyclicTriangleCount` requires `D.IsOriented` (false
for bidirected `3`-cycles, where one unordered triple supports six ordered `3`-cycles). Strict
inequality in `IsTournament.card_cyclicTriangles_gt_of_feedbackArcNumber_gt` holds for all `0 ≤ δ`
since `δ * |V|^2 < T.feedbackArcNumber` forces `0 < T.feedbackArcNumber` and `0 < |V|`.

## Main declarations

- `Digraph.cyclicTriangleFinset`, `Digraph.cyclicTriangleCount`,
  `Digraph.orderedCyclicTriangleFinset`, `Digraph.IsOriented.card_orderedCyclicTriangleFinset_eq`,
  `Digraph.IsTournament.cyclicTriangleCount_eq_zero_iff_isTrans`
- `Digraph.IsTournament.cyclicTriangleCount_add_sum_outDegree_choose_two`,
  `Digraph.IsTournament.cyclicTriangleCount_eq`,
  `Digraph.IsTournament.two_mul_cyclicTriangleCount_eq_sum_sq_sub`
- `Digraph.exists_equiv_fin_antitone_outDegree`, `Digraph.abel_summation_prefix_diff`,
  `Digraph.IsTournament.prefix_sum_sub_outDegree_eq_card_backward`,
  `Digraph.IsTournament.sum_span_backwardArc_le_two_mul_cyclicTriangleCount`,
  `Digraph.card_sq_le_four_mul_sum_sub`,
  `Digraph.IsTournament.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount`,
  `Digraph.IsTournament.card_cyclicTriangles_ge_of_feedbackArcNumber_gt`,
  `Digraph.IsTournament.feedbackArcNumber_le_of_cyclicTriangleCount_lt`
- `Digraph.cyclicTriangleCount_cycTournamentFinThree`,
  `Digraph.feedbackArcNumber_cycTournamentFinThree`,
  `Digraph.exists_fin_three_triangle_supersaturation_witnesses`

## References

* Jacob Fox, Benny Sudakov, Yuval Wigderson, *Color-avoiding directed paths in tournaments*,
  arXiv:2512.10438 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### Section 1: Cyclic Triangle Finsets and Counting -/

section CyclicTriangleCounting
variable {V W : Type*}

/-- The finset of vertex `3`-subsets `C : Finset V` forming a cyclic triangle in `D`. -/
noncomputable def cyclicTriangleFinset [Fintype V] (D : Digraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun C ↦ D.IsCyclicTriangle (C : Set V))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Digraph.cyclicTriangleFinset`. -/
lemma cyclicTriangleFinset_def [Fintype V] (D : Digraph V) :
    D.cyclicTriangleFinset =
      @Finset.filter (Finset V) (fun C ↦ D.IsCyclicTriangle (C : Set V))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `Digraph.cyclicTriangleFinset`. -/
@[simp, grind =] theorem mem_cyclicTriangleFinset_iff [Fintype V] {D : Digraph V}
    {C : Finset V} : C ∈ D.cyclicTriangleFinset ↔ D.IsCyclicTriangle (C : Set V) := by
  classical simp [cyclicTriangleFinset]

/-- Every member of `D.cyclicTriangleFinset` has cardinality `3`. -/
theorem card_eq_three_of_mem_cyclicTriangleFinset [Fintype V] {D : Digraph V} {C : Finset V}
    (hC : C ∈ D.cyclicTriangleFinset) : C.card = 3 := by
  rw [← Set.ncard_coe_finset]
  exact (mem_cyclicTriangleFinset_iff.mp hC).ncard_eq_three

/-- The empty digraph `⊥` has empty cyclic triangle finset. -/
@[simp] theorem cyclicTriangleFinset_bot [Fintype V] :
    (⊥ : Digraph V).cyclicTriangleFinset = ∅ := by
  ext C; simp [isCyclicTriangle_iff]

/-- Arc reversal preserves the cyclic triangle finset. -/
@[simp] theorem cyclicTriangleFinset_reverse [Fintype V] (D : Digraph V) :
    D.reverse.cyclicTriangleFinset = D.cyclicTriangleFinset := by
  ext C; simp

/-- The number of cyclic triangles (as `3`-element vertex sets) in a finite digraph `D`. -/
noncomputable def cyclicTriangleCount [Fintype V] (D : Digraph V) : ℕ :=
  D.cyclicTriangleFinset.card

/-- Definitional unfolding of `Digraph.cyclicTriangleCount`. -/
lemma cyclicTriangleCount_def [Fintype V] (D : Digraph V) :
    D.cyclicTriangleCount = D.cyclicTriangleFinset.card := by rfl

/-- `D.cyclicTriangleCount` agrees with `{C : Set V | D.IsCyclicTriangle C}.ncard`. -/
theorem cyclicTriangleCount_eq_ncard [Fintype V] (D : Digraph V) :
    D.cyclicTriangleCount = {C : Set V | D.IsCyclicTriangle C}.ncard := by
  rw [cyclicTriangleCount_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun C _ ↦ (C : Set V))
    (fun _ hC ↦ mem_cyclicTriangleFinset_iff.mp hC) (fun _ _ _ _ h ↦ Finset.coe_injective h)
    fun S hS ↦ ⟨hS.finite.toFinset, mem_cyclicTriangleFinset_iff.mpr
      (by rwa [hS.finite.coe_toFinset]), hS.finite.coe_toFinset⟩

/-- The empty digraph `⊥` has `0` cyclic triangles. -/
@[simp] theorem cyclicTriangleCount_bot [Fintype V] :
    (⊥ : Digraph V).cyclicTriangleCount = 0 := by simp [cyclicTriangleCount_def]

/-- Arc reversal preserves the cyclic triangle count. -/
@[simp] theorem cyclicTriangleCount_reverse [Fintype V] (D : Digraph V) :
    D.reverse.cyclicTriangleCount = D.cyclicTriangleCount := by simp [cyclicTriangleCount_def]

/-- Digraph isomorphisms preserve the cyclic triangle count. -/
theorem Iso.cyclicTriangleCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.cyclicTriangleCount = D.cyclicTriangleCount := by
  classical
  rw [cyclicTriangleCount_def, cyclicTriangleCount_def]
  refine (Finset.card_bij (fun C _ ↦ C.image φ)
    (fun C hC ↦ by
      rw [mem_cyclicTriangleFinset_iff] at hC ⊢
      simpa [Finset.coe_image] using φ.isCyclicTriangle_iff.mpr hC)
    (fun _ _ _ _ h ↦ Finset.image_injective φ.injective h)
    fun C' hC' ↦ ⟨C'.image φ.symm, mem_cyclicTriangleFinset_iff.mpr (by
      have hinv := Iso.isCyclicTriangle_iff (D := E) (E := D) φ.symm (C := (C' : Set W))
      simpa [Finset.coe_image] using hinv.mpr (mem_cyclicTriangleFinset_iff.mp hC')),
      by ext x; simp⟩).symm

/-- Transporting a finite digraph along a vertex bijection preserves `cyclicTriangleCount`. -/
@[simp] theorem cyclicTriangleCount_mapEquiv [Fintype V] [Fintype W] (D : Digraph V)
    (e : V ≃ W) : (D.mapEquiv e).cyclicTriangleCount = D.cyclicTriangleCount :=
  (D.isoMapEquiv e).cyclicTriangleCount_eq

/-- A finite tournament has `0` cyclic triangles if and only if it is transitive. -/
theorem IsTournament.cyclicTriangleCount_eq_zero_iff_isTrans [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) : T.cyclicTriangleCount = 0 ↔ IsTrans V T.Adj := by
  rw [cyclicTriangleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    hT.isTrans_iff_not_exists_isCyclicTriangle]
  simp only [mem_cyclicTriangleFinset_iff, not_exists]
  exact ⟨fun h C hC ↦ h hC.finite.toFinset (by simpa [hC.finite.coe_toFinset] using hC),
    fun h C hC ↦ h (C : Set V) hC⟩

/-- A finite tournament has `0` cyclic triangles if and only if it is acyclic. -/
theorem IsTournament.cyclicTriangleCount_eq_zero_iff_isAcyclic [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) : T.cyclicTriangleCount = 0 ↔ T.IsAcyclic := by
  rw [hT.cyclicTriangleCount_eq_zero_iff_isTrans, hT.isTrans_iff_isAcyclic]

/-- The finset of ordered cyclic triangle triples `(u, v, w)` in `D` (`u, v, w` pairwise distinct
with `u → v → w → u`). -/
noncomputable def orderedCyclicTriangleFinset [Fintype V] (D : Digraph V) :
    Finset (V × V × V) :=
  @Finset.filter (V × V × V)
    (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Digraph.orderedCyclicTriangleFinset`. -/
lemma orderedCyclicTriangleFinset_def [Fintype V] (D : Digraph V) :
    D.orderedCyclicTriangleFinset =
      @Finset.filter (V × V × V)
        (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `Digraph.orderedCyclicTriangleFinset`. -/
@[simp, grind =] theorem mem_orderedCyclicTriangleFinset_iff [Fintype V] {D : Digraph V}
    {t : V × V × V} :
    t ∈ D.orderedCyclicTriangleFinset ↔
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
        D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1 := by
  classical simp [orderedCyclicTriangleFinset]

/-- In an oriented digraph `D`, a triple `(u, v, w)` lies in `D.orderedCyclicTriangleFinset` if
and only if `D.Adj u v ∧ D.Adj v w ∧ D.Adj w u`. -/
theorem IsOriented.mem_orderedCyclicTriangleFinset_iff [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {t : V × V × V} :
    t ∈ D.orderedCyclicTriangleFinset ↔
      D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1 := by
  rw [Digraph.mem_orderedCyclicTriangleFinset_iff]
  refine ⟨fun ⟨_, _, _, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦
    ⟨hD.isLoopless.ne_of_adj h1, hD.isLoopless.ne_of_adj h2,
      fun heq ↦ hD.not_adj_symm h2 (heq ▸ h1), h1, h2, h3⟩⟩

/-- In a tournament `T`, a triple `(u, v, w)` lies in `T.orderedCyclicTriangleFinset` if and
only if `T.Adj u v ∧ T.Adj v w ∧ T.Adj w u`. -/
theorem IsTournament.mem_orderedCyclicTriangleFinset_iff [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {t : V × V × V} :
    t ∈ T.orderedCyclicTriangleFinset ↔
      T.Adj t.1 t.2.1 ∧ T.Adj t.2.1 t.2.2 ∧ T.Adj t.2.2 t.1 :=
  hT.isOriented.mem_orderedCyclicTriangleFinset_iff

/-- The empty digraph `⊥` has empty ordered cyclic triangle finset. -/
@[simp] theorem orderedCyclicTriangleFinset_bot [Fintype V] :
    (⊥ : Digraph V).orderedCyclicTriangleFinset = ∅ := by ext t; simp

/-- In any finite oriented digraph `D`, each cyclic triangle contributes exactly `3` ordered
triples: `D.orderedCyclicTriangleFinset.card = 3 * D.cyclicTriangleCount`. -/
theorem IsOriented.card_orderedCyclicTriangleFinset_eq [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) :
    D.orderedCyclicTriangleFinset.card = 3 * D.cyclicTriangleCount := by
  classical
  let g : V × V × V → Finset V := fun t ↦ {t.1, t.2.1, t.2.2}
  have hmaps : ∀ t ∈ D.orderedCyclicTriangleFinset, g t ∈ D.cyclicTriangleFinset := by
    rintro ⟨a, b, c⟩ ht
    rw [Digraph.mem_orderedCyclicTriangleFinset_iff] at ht
    rw [mem_cyclicTriangleFinset_iff, isCyclicTriangle_iff]
    exact ⟨a, b, c, ht.1, ht.2.1, ht.2.2.1, by simp [g], ht.2.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, cyclicTriangleCount_def]
  have hfib : ∀ C ∈ D.cyclicTriangleFinset,
      (D.orderedCyclicTriangleFinset.filter fun t ↦ g t = C).card = 3 := by
    intro C hC
    rw [mem_cyclicTriangleFinset_iff, isCyclicTriangle_iff] at hC
    obtain ⟨u, v, w, huv, hvw, huw, hCeq, h1, h2, h3⟩ := hC
    have hCfin : C = {u, v, w} := Finset.coe_injective (by simpa using hCeq)
    have hset : D.orderedCyclicTriangleFinset.filter (fun t ↦ g t = C) =
        {(u, v, w), (v, w, u), (w, u, v)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Digraph.mem_orderedCyclicTriangleFinset_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, hbc, hac, h_ab, h_bc, h_ca⟩, hgc⟩
        have hmem : ∀ z, z ∈ g (a, b, c) → z = u ∨ z = v ∨ z = w := fun z hz ↦ by
          rw [hgc, hCfin] at hz; simpa using hz
        rcases hmem a (by simp [g]) with rfl | rfl | rfl <;>
          rcases hmem b (by simp [g]) with rfl | rfl | rfl <;>
          rcases hmem c (by simp [g]) with rfl | rfl | rfl <;>
          first
          | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hac rfl).elim
          | exact (hD.not_adj_symm h1 h_ab).elim | exact (hD.not_adj_symm h2 h_ab).elim
          | exact (hD.not_adj_symm h3 h_ab).elim | exact .inl ⟨rfl, rfl, rfl⟩
          | exact .inr (.inl ⟨rfl, rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl, rfl⟩)
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨huv, hvw, huw, h1, h2, h3⟩, by rw [hCfin]⟩
        · exact ⟨⟨hvw, huw.symm, huv.symm, h2, h3, h1⟩, by
            rw [hCfin]; ext x; simp [g]; tauto⟩
        · exact ⟨⟨huw.symm, huv, hvw.symm, h3, h1, h2⟩, by
            rw [hCfin]; ext x; simp [g]; tauto⟩
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw, huw.symm]
    · simp [huv, huw]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- In any finite tournament `T`,
`T.orderedCyclicTriangleFinset.card = 3 * T.cyclicTriangleCount`. -/
theorem IsTournament.card_orderedCyclicTriangleFinset_eq [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) :
    T.orderedCyclicTriangleFinset.card = 3 * T.cyclicTriangleCount :=
  hT.isOriented.card_orderedCyclicTriangleFinset_eq

end CyclicTriangleCounting

/-! ### Section 2: Moon's Cyclic Triangle Formula -/

section MoonFormula
variable {V : Type*}

private lemma two_mul_choose_two_int (x : ℕ) :
    (2 : ℤ) * ((x.choose 2 : ℕ) : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) := by
  induction x with
  | zero => rfl
  | succ n _ => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma sum_range_choose_two_eq (N : ℕ) :
    ∑ k ∈ Finset.range N, k.choose 2 = N.choose 3 := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; ring

private lemma sum_range_id_eq_choose_two (N : ℕ) :
    ∑ k ∈ Finset.range N, k = N.choose 2 := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]; ring

/-- **Moon's cyclic triangle formula (additive form)**: in any finite tournament `T` on `V`,
the number of cyclic triangles plus `∑ v, (T.outDegree v).choose 2` equals
`(Fintype.card V).choose 3`. -/
theorem IsTournament.cyclicTriangleCount_add_sum_outDegree_choose_two [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) :
    T.cyclicTriangleCount + ∑ v : V, (T.outDegree v).choose 2 = (Fintype.card V).choose 3 := by
  classical
  let S3 : Finset (Finset V) := Finset.univ.powersetCard 3
  have hsub : T.cyclicTriangleFinset ⊆ S3 := fun C hC ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C,
      card_eq_three_of_mem_cyclicTriangleFinset hC⟩
  have hcard_S3 : S3.card = (Fintype.card V).choose 3 := by
    simp [S3, Finset.card_powersetCard, Finset.card_univ]
  have hpart : T.cyclicTriangleFinset.card + (S3 \ T.cyclicTriangleFinset).card =
      (Fintype.card V).choose 3 := by
    rw [← hcard_S3, Finset.card_sdiff_of_subset hsub]
    have hle := Finset.card_le_card hsub; omega
  let P : Finset (Σ v : V, Finset V) :=
    Finset.univ.sigma fun v ↦ (Finset.univ.filter fun w ↦ T.Adj v w).powersetCard 2
  have hcard_P : P.card = ∑ v : V, (T.outDegree v).choose 2 := by
    simp only [P, Finset.card_sigma, Finset.card_powersetCard]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [T.outDegree_eq_card_filter]
  have hbij : P.card = (S3 \ T.cyclicTriangleFinset).card := by
    refine Finset.card_bij (fun p _ ↦ insert p.1 p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      fun C hC ↦ ?_
    · obtain ⟨hsub_out, hcard2⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
      have hnot_mem : p.1 ∉ p.2 := fun hm ↦
        hT.isLoopless.not_adj_self p.1 (Finset.mem_filter.mp (hsub_out hm)).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hnot_mem, hcard2]⟩, fun hcyc ↦ ?_⟩
      rw [mem_cyclicTriangleFinset_iff, isCyclicTriangle_iff] at hcyc
      obtain ⟨a, b, c, -, -, -, hCeq, hab, hbc, hca⟩ := hcyc
      have hCfin : insert p.1 p.2 = {a, b, c} := Finset.coe_injective (by simpa using hCeq)
      have hm : ∀ z ∈ ({a, b, c} : Finset V), z ≠ p.1 → z ∈ p.2 := fun z hz hne ↦
        (Finset.mem_insert.mp (hCfin ▸ hz)).resolve_left hne
      have hmem_v : p.1 ∈ ({a, b, c} : Finset V) := hCfin ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_v
      obtain ⟨z, hz, hzp⟩ : ∃ z ∈ p.2, T.Adj z p.1 := by
        rcases hmem_v with rfl | rfl | rfl
        · exact ⟨c, hm c (by simp) (hT.isLoopless.ne_of_adj hca), hca⟩
        · exact ⟨a, hm a (by simp) (hT.isLoopless.ne_of_adj hab), hab⟩
        · exact ⟨b, hm b (by simp) (hT.isLoopless.ne_of_adj hbc), hbc⟩
      exact hT.isOriented.not_adj_symm (Finset.mem_filter.mp (hsub_out hz)).2 hzp
    · obtain ⟨hsub₁, -⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2
      obtain ⟨hsub₂, -⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2
      have hv : p₁.1 = p₂.1 := by
        by_contra hne
        have h1 := (Finset.mem_filter.mp (hsub₁ ((Finset.mem_insert.mp
          (h ▸ Finset.mem_insert_self _ _)).resolve_left (Ne.symm hne)))).2
        have h2 := (Finset.mem_filter.mp (hsub₂ ((Finset.mem_insert.mp
          (h.symm ▸ Finset.mem_insert_self _ _)).resolve_left hne))).2
        exact hT.isOriented.not_adj_symm h1 h2
      have hnot₁ : p₁.1 ∉ p₁.2 := fun m ↦
        hT.isLoopless.not_adj_self p₁.1 (Finset.mem_filter.mp (hsub₁ m)).2
      have hnot₂ : p₂.1 ∉ p₂.2 := fun m ↦
        hT.isLoopless.not_adj_self p₂.1 (Finset.mem_filter.mp (hsub₂ m)).2
      have hset : p₁.2 = p₂.2 := by
        have he := congrArg (fun S : Finset V ↦ S.erase p₁.1) h
        rwa [Finset.erase_insert hnot₁, ← hv, Finset.erase_insert (hv ▸ hnot₂)] at he
      exact Sigma.ext hv (heq_of_eq hset)
    · obtain ⟨hC3, hnotC⟩ := Finset.mem_sdiff.mp hC
      rw [mem_cyclicTriangleFinset_iff] at hnotC
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
        Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hC3).2
      have htri : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → T.Adj a b → T.Adj a c →
          ({a, b, c} : Finset V) = {x, y, z} →
          ∃ p, ∃ (_ : p ∈ P), insert p.1 p.2 = ({x, y, z} : Finset V) :=
        fun a b c _ _ hbc hab hac heq ↦
          ⟨⟨a, {b, c}⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_powersetCard.mpr ⟨fun w hw ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by assumption⟩,
              Finset.card_pair hbc⟩⟩, by rw [← heq]⟩
      rcases hT.adj_or_adj hxy with h_xy | h_yx
      · rcases hT.adj_or_adj hxz with h_xz | h_zx
        · exact htri x y z hxy hxz hyz h_xy h_xz rfl
        · rcases hT.adj_or_adj hyz with h_yz | h_zy
          · exact (hnotC ⟨x, y, z, hxy, hyz, hxz, by simp, h_xy, h_yz, h_zx⟩).elim
          · exact htri z x y hxz.symm hyz.symm hxy h_zx h_zy (by ext u; simp; tauto)
      · rcases hT.adj_or_adj hyz with h_yz | h_zy
        · exact htri y x z hxy.symm hyz hxz h_yx h_yz (by ext u; simp; tauto)
        · rcases hT.adj_or_adj hxz with h_xz | h_zx
          · exact (hnotC ⟨y, x, z, hxy.symm, hxz, hyz, by ext u; simp; tauto,
              h_yx, h_xz, h_zy⟩).elim
          · exact htri z x y hxz.symm hyz.symm hxy h_zx h_zy (by ext u; simp; tauto)
  rw [← cyclicTriangleCount_def, ← hbij, hcard_P] at hpart; exact hpart

/-- **Moon's cyclic triangle formula**: in any finite tournament `T` on `V`,
`T.cyclicTriangleCount = (Fintype.card V).choose 3 - ∑ v : V, (T.outDegree v).choose 2`. -/
theorem IsTournament.cyclicTriangleCount_eq [Fintype V] {T : Digraph V} (hT : T.IsTournament) :
    T.cyclicTriangleCount = (Fintype.card V).choose 3 - ∑ v : V, (T.outDegree v).choose 2 :=
  Nat.eq_sub_of_add_eq hT.cyclicTriangleCount_add_sum_outDegree_choose_two

/-- **Quadratic score-deviation identity (ℤ form)**: for any finite tournament `T` on `V` and any
vertex enumeration `v : Fin (Fintype.card V) ≃ V`,
`2 * T.cyclicTriangleCount = ∑ i, ((|V| - 1 - i)^2 - T.outDegree (v i)^2)`. -/
theorem IsTournament.two_mul_cyclicTriangleCount_eq_sum_sq_sub [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (v : Fin (Fintype.card V) ≃ V) :
    (2 : ℤ) * (T.cyclicTriangleCount : ℤ) =
      ∑ i : Fin (Fintype.card V),
        (((Fintype.card V - 1 - i.val : ℕ) : ℤ) ^ 2 - (T.outDegree (v i) : ℤ) ^ 2) := by
  let N := Fintype.card V
  have hmoon : (2 : ℤ) * (T.cyclicTriangleCount : ℤ) +
      ∑ i : Fin N, (2 : ℤ) * (((T.outDegree (v i)).choose 2 : ℕ) : ℤ) =
      (2 : ℤ) * ((N.choose 3 : ℕ) : ℤ) := by
    rw [← Finset.mul_sum, v.sum_comp (fun x ↦ (((T.outDegree x).choose 2 : ℕ) : ℤ))]
    exact_mod_cast (by
      have hm := hT.cyclicTriangleCount_add_sum_outDegree_choose_two
      nlinarith : 2 * T.cyclicTriangleCount + 2 * ∑ x : V, (T.outDegree x).choose 2 =
        2 * N.choose 3)
  have hsum_deg : ∑ i : Fin N, (T.outDegree (v i) : ℤ) = (N.choose 2 : ℤ) := by
    rw [v.sum_comp (fun x ↦ (T.outDegree x : ℤ))]
    exact_mod_cast T.sum_outDegree_eq_arcCount.trans hT.arcCount_eq_choose_two
  have hsum_a : ∑ i : Fin N, ((N - 1 - i.val : ℕ) : ℤ) = (N.choose 2 : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((N - 1 - k : ℕ) : ℤ)) N,
      Finset.sum_range_reflect (fun k : ℕ ↦ (k : ℤ)) N]
    simpa using congrArg ((↑) : ℕ → ℤ) (sum_range_id_eq_choose_two N)
  have hsum_a_c2 : ∑ i : Fin N, (((N - 1 - i.val).choose 2 : ℕ) : ℤ) = (N.choose 3 : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((N - 1 - k).choose 2 : ℕ) : ℤ)) N,
      Finset.sum_range_reflect (fun k : ℕ ↦ ((k.choose 2 : ℕ) : ℤ)) N]
    simpa using congrArg ((↑) : ℕ → ℤ) (sum_range_choose_two_eq N)
  have h2a : (2 : ℤ) * ((N.choose 3 : ℕ) : ℤ) =
      ∑ i : Fin N, ((N - 1 - i.val : ℕ) : ℤ) ^ 2 - (N.choose 2 : ℤ) := by
    rw [← hsum_a_c2, Finset.mul_sum]
    simp_rw [two_mul_choose_two_int, Finset.sum_sub_distrib, hsum_a]
  have h2s : ∑ i : Fin N, (2 : ℤ) * (((T.outDegree (v i)).choose 2 : ℕ) : ℤ) =
      ∑ i : Fin N, (T.outDegree (v i) : ℤ) ^ 2 - (N.choose 2 : ℤ) := by
    simp_rw [two_mul_choose_two_int, Finset.sum_sub_distrib, hsum_deg]
  rw [h2a, h2s] at hmoon; rw [Finset.sum_sub_distrib]; linarith

/-- **Quadratic score-deviation identity (`ℕ` form)**: for any finite tournament `T` on `V`,
`2 * T.cyclicTriangleCount + ∑ x, T.outDegree x ^ 2 = ∑ i : Fin |V|, (|V| - 1 - i) ^ 2`. -/
theorem IsTournament.two_mul_cyclicTriangleCount_add_sum_outDegree_sq [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) :
    2 * T.cyclicTriangleCount + ∑ x : V, T.outDegree x ^ 2 =
      ∑ i : Fin (Fintype.card V), (Fintype.card V - 1 - i.val) ^ 2 := by
  let v : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have h := hT.two_mul_cyclicTriangleCount_eq_sum_sq_sub v
  rw [Finset.sum_sub_distrib, v.sum_comp (fun x ↦ (T.outDegree x : ℤ) ^ 2)] at h
  exact_mod_cast (by linarith :
    (2 : ℤ) * (T.cyclicTriangleCount : ℤ) + ∑ x : V, (T.outDegree x : ℤ) ^ 2 =
      ∑ i : Fin (Fintype.card V), ((Fintype.card V - 1 - i.val : ℕ) : ℤ) ^ 2)

end MoonFormula

/-! ### Section 3: Abel/Karamata Majorization, Span Bound, and Fox–Sudakov Lemma 1.3 -/

section FoxSudakov
variable {V : Type*}

/-- Every finite digraph `D` admits a vertex ordering `σ : V ≃ Fin (Fintype.card V)` along which
the outdegrees `i ↦ D.outDegree (σ.symm i)` are non-increasing. -/
theorem exists_equiv_fin_antitone_outDegree [Fintype V] (D : Digraph V) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      Antitone (fun i : Fin (Fintype.card V) ↦ D.outDegree (σ.symm i)) := by
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : V → OrderDual ℕ ×ₗ Fin (Fintype.card V) :=
    fun x ↦ toLex (OrderDual.toDual (D.outDegree x), e0 x)
  have hφ : Function.Injective φ := fun _ _ hxy ↦
    e0.injective (congrArg (fun p ↦ (ofLex p).2) hxy)
  let l : LinearOrder V := @LinearOrder.lift' V (OrderDual ℕ ×ₗ Fin (Fintype.card V)) _ φ hφ
  let o : Fin (Fintype.card V) ≃o V := @Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl
  refine ⟨o.symm.toEquiv, fun i j hij ↦ ?_⟩
  have hle_lex : φ (o i) ≤ φ (o j) := (o.monotone hij : @LE.le V l.toLE (o i) (o j))
  rcases (Prod.Lex.le_iff (x := φ (o i)) (y := φ (o j))).mp hle_lex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq (congrArg OrderDual.ofDual heq).symm

/-- **Discrete Abel summation (summation by parts)**: if `d, b : Fin N → ℤ` satisfy
`∑ i, d i = 0`, then `∑ i, d i * b i` equals the sum over `k ∈ Finset.Ico 1 N` of prefix sums
`(∑_{i < k} d i)` weighted by `(b (k - 1) - b k)`. -/
theorem abel_summation_prefix_diff {N : ℕ} (d b : Fin N → ℤ) (hd : ∑ i : Fin N, d i = 0) :
    ∑ i : Fin N, d i * b i =
      ∑ k ∈ Finset.Ico 1 N,
        (∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), d i) *
          (if hk1 : k < N then b ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk1⟩ - b ⟨k, hk1⟩
            else 0) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  let Δ : ℕ → ℤ := fun k ↦
    if hk1 : k < N then b ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk1⟩ - b ⟨k, hk1⟩ else 0
  have hrewrite :
      ∑ k ∈ Finset.Ico 1 N, (∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), d i) * Δ k =
        ∑ k ∈ Finset.Ico 1 N, ∑ i : Fin N, if i.val < k then d i * Δ k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  change _ = ∑ k ∈ Finset.Ico 1 N,
    (∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), d i) * Δ k
  rw [hrewrite, Finset.sum_comm]
  have htele : ∀ i : Fin N, (∑ k ∈ Finset.Ico 1 N, if i.val < k then d i * Δ k else 0) =
      d i * (b i - b ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩) := by
    intro i
    have hfil : (Finset.Ico 1 N).filter (fun k ↦ i.val < k) = Finset.Ico (i.val + 1) N := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [show (∑ k ∈ Finset.Ico 1 N, if i.val < k then d i * Δ k else 0) =
        d i * ∑ k ∈ Finset.Ico (i.val + 1) N, Δ k by rw [Finset.mul_sum, ← Finset.sum_filter, hfil]]
    congr 1
    let g : ℕ → ℤ := fun m ↦ if hm : m < N then b ⟨m, hm⟩ else 0
    have hg : ∀ k ∈ Finset.Ico (i.val + 1) N, Δ k = g (k - 1) - g k := fun k hk ↦ by
      have hkN : k < N := (Finset.mem_Ico.mp hk).2
      simp [Δ, g, hkN, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkN]
    have hsucc : ∀ m, i.val + 1 ≤ m → m ≤ N →
        ∑ k ∈ Finset.Ico (i.val + 1) m, (g (k - 1) - g k) = g i.val - g (m - 1) := by
      intro m hm1 hmN; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm1; clear hm1
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show i.val + 1 + (t + 1) = (i.val + 1 + t) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), ih (by omega),
          show (i.val + 1 + t) + 1 - 1 = i.val + 1 + t by omega,
          show i.val + 1 + t - 1 = i.val + t by omega]; ring
    rw [Finset.sum_congr rfl hg, hsucc N i.isLt le_rfl]
    simp [g, i.isLt, Nat.sub_lt hN_pos Nat.one_pos]
  rw [Finset.sum_congr rfl fun i _ ↦ htele i]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]

/-- **Cut backward-arc prefix identity**: for any finite tournament `T` on `V`, any ordering
`σ : V ≃ Fin N` (`N = |V|`), and any cut `k ≤ N`, the prefix sum of
`(|V| - 1 - i) - outDegree (σ⁻¹ i)` over `i < k` equals the number of backward arcs
`(σ⁻¹ j → σ⁻¹ i)` with `i < k ≤ j`. -/
theorem IsTournament.prefix_sum_sub_outDegree_eq_card_backward [Fintype V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) (σ : V ≃ Fin (Fintype.card V)) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < k),
        (((Fintype.card V - 1 - i.val : ℕ) : ℤ) - (T.outDegree (σ.symm i) : ℤ)) =
      (((Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card V))).filter
        fun p ↦ p.1.val < k ∧ k ≤ p.2.val ∧ T.Adj (σ.symm p.2) (σ.symm p.1)).card : ℤ) := by
  let N := Fintype.card V
  let v := σ.symm
  let K : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < k
  have hK_map : K = Finset.univ.map ⟨fun i : Fin k ↦ ⟨i.val, i.isLt.trans_le hk⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext j; simp only [K, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  have hK_card : K.card = k := by rw [hK_map, card_map, card_fin]
  let Kc : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ k ≤ j.val
  have hKc_card : Kc.card = N - k := by
    have hdisj : Disjoint K Kc := Finset.disjoint_filter.mpr fun j _ hj1 hj2 ↦ by omega
    have huniv : K ∪ Kc = Finset.univ := by
      ext j; simp only [K, Kc, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [huniv, card_univ, Fintype.card_fin, hK_card] at hsum; omega
  let A : Finset (Fin N × Fin N) := (K ×ˢ K).filter fun p ↦ T.Adj (v p.1) (v p.2)
  let A' : Finset (Fin N × Fin N) := (K ×ˢ K).filter fun p ↦ T.Adj (v p.2) (v p.1)
  have hAA' : A'.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨Prod.swap p, ?_, Prod.swap_swap p⟩)
    all_goals
      obtain ⟨hm, hadj⟩ := mem_filter.mp hp; obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hadj⟩
  have hA_union : A ∪ A' = (K ×ˢ K).filter fun p ↦ p.1 ≠ p.2 := by
    ext ⟨i, j⟩; simp only [A, A', mem_union, mem_filter, mem_product]
    refine ⟨fun h ↦ h.elim
      (fun ⟨hm, ha⟩ ↦ ⟨hm, fun heq ↦ hT.isLoopless.not_adj_self _ (heq ▸ ha)⟩)
      (fun ⟨hm, ha⟩ ↦ ⟨hm, fun heq ↦ hT.isLoopless.not_adj_self _ (heq ▸ ha)⟩), ?_⟩
    rintro ⟨hm, hne⟩; rcases hT.adj_or_adj (v.injective.ne hne) with h1 | h2
    exacts [.inl ⟨hm, h1⟩, .inr ⟨hm, h2⟩]
  have hdiag_card : ((K ×ˢ K).filter fun p ↦ p.1 = p.2).card = k := by
    rw [← hK_card]
    exact Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h ((mem_filter.mp hp₁).2.symm.trans
        (h.trans (mem_filter.mp hp₂).2)))
      (fun i hi ↦ ⟨(i, i), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
  have hKK_split : ((K ×ˢ K).filter fun p ↦ p.1 ≠ p.2).card +
      ((K ×ˢ K).filter fun p ↦ p.1 = p.2).card = (K ×ˢ K).card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    congr 1; ext p; simp only [mem_union, mem_filter]; tauto
  have hA_two : 2 * A.card + k = k * k := by
    have hA_disj : Disjoint A A' := disjoint_filter.mpr fun _ _ h1 h2 ↦
      hT.isOriented.not_adj_symm h1 h2
    have h1 := card_union_of_disjoint hA_disj
    rw [hA_union, hAA'] at h1; rw [card_product, hK_card, hdiag_card] at hKK_split; omega
  have hA_choose : A.card = k.choose 2 := by
    have h2A : (2 : ℤ) * (A.card : ℤ) + (k : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast hA_two
    have hc : (2 : ℤ) * ((A.card : ℕ) : ℤ) = (2 : ℤ) * ((k.choose 2 : ℕ) : ℤ) := by
      rw [two_mul_choose_two_int k]; linarith
    exact_mod_cast (by linarith : (A.card : ℤ) = (k.choose 2 : ℤ))
  let Fwd : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1.val < k ∧ k ≤ p.2.val ∧ T.Adj (v p.1) (v p.2)
  let Back : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1.val < k ∧ k ≤ p.2.val ∧ T.Adj (v p.2) (v p.1)
  have hFB_union : Fwd ∪ Back = K ×ˢ Kc := by
    ext ⟨i, j⟩
    simp only [Fwd, Back, K, Kc, mem_union, mem_filter, mem_univ, true_and, mem_product]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1, h2.2.1⟩), fun ⟨hi, hj⟩ ↦ ?_⟩
    have hij : i ≠ j := fun heq ↦ by rw [heq] at hi; omega
    rcases hT.adj_or_adj (v.injective.ne hij) with h1 | h2
    exacts [.inl ⟨hi, hj, h1⟩, .inr ⟨hi, hj, h2⟩]
  have hFB_sum : Fwd.card + Back.card = k * (N - k) := by
    rw [← card_union_of_disjoint
      (disjoint_filter.mpr fun _ _ h1 h2 ↦ hT.isOriented.not_adj_symm h1.2.2 h2.2.2),
      hFB_union, card_product, hK_card, hKc_card]
  have hsum_deg : ∑ i ∈ K, T.outDegree (v i) = A.card + Fwd.card := by
    have hdeg_i : ∀ i ∈ K, T.outDegree (v i) =
        (Finset.univ.filter fun j : Fin N ↦ T.Adj (v i) (v j)).card := fun i _ ↦ by
      rw [T.outDegree_eq_card_filter]
      exact Finset.card_bij (fun w _ ↦ σ w)
        (fun w hw ↦ mem_filter.mpr ⟨mem_univ _, by simpa [v] using (mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨v j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩,
          σ.apply_symm_apply j⟩)
    rw [Finset.sum_congr rfl hdeg_i, ← Finset.card_sigma]
    have hdisj_AF : Disjoint A Fwd := disjoint_left.mpr fun p hA hF ↦
      absurd (mem_filter.mp hF).2.2.1
        (not_le_of_gt (mem_filter.mp (mem_product.mp (mem_filter.mp hA).1).2).2)
    rw [← card_union_of_disjoint hdisj_AF]
    refine Finset.card_bij (fun q _ ↦ (q.1, q.2)) (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      fun p hp ↦ ?_
    · obtain ⟨hq1, hq2⟩ := mem_sigma.mp hq; have hadj := (mem_filter.mp hq2).2
      by_cases hk2 : q.2.val < k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hq1,
          mem_filter.mpr ⟨mem_univ _, hk2⟩⟩, hadj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hq1).2, Nat.le_of_not_lt hk2, hadj⟩)
    · rcases mem_union.mp hp with hpA | hpF
      · obtain ⟨hm, hadj⟩ := mem_filter.mp hpA
        exact ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨(mem_product.mp hm).1,
          mem_filter.mpr ⟨mem_univ _, hadj⟩⟩, rfl⟩
      · obtain ⟨-, hp1, _, hadj⟩ := mem_filter.mp hpF
        exact ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp1⟩,
          mem_filter.mpr ⟨mem_univ _, hadj⟩⟩, rfl⟩
  have hsum_a : ∑ i ∈ K, (N - 1 - i.val) = k * (N - k) + k.choose 2 := by
    rw [hK_map, Finset.sum_map]
    have hterm : ∀ i : Fin k, N - 1 - (⟨i.val, i.isLt.trans_le hk⟩ : Fin N).val =
        (N - k) + (k - 1 - i.val) := fun i ↦ by have hi := i.isLt; dsimp; omega
    change ∑ i : Fin k, (N - 1 - (⟨i.val, i.isLt.trans_le hk⟩ : Fin N).val) = _
    simp_rw [hterm, sum_add_distrib, sum_const, card_fin, smul_eq_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ k - 1 - t) k, sum_range_reflect (fun t : ℕ ↦ t) k]
    exact sum_range_id_eq_choose_two k
  have hnat : ∑ i ∈ K, T.outDegree (v i) + Back.card = ∑ i ∈ K, (N - 1 - i.val) := by
    rw [hsum_deg, hA_choose, hsum_a]; omega
  rw [Finset.sum_sub_distrib]
  have hz : (∑ i ∈ K, (T.outDegree (v i) : ℤ)) + (Back.card : ℤ) =
      ∑ i ∈ K, ((N - 1 - i.val : ℕ) : ℤ) := by exact_mod_cast hnat
  change ∑ i ∈ K, ((N - 1 - i.val : ℕ) : ℤ) - ∑ i ∈ K, (T.outDegree (v i) : ℤ) = (Back.card : ℤ)
  linarith

/-- **Karamata/Abel backward-arc span bound**: in any finite tournament `T` ordered by
non-increasing outdegrees (`σ : V ≃ Fin |V|`), the sum of index spans `j - i` over all backward
arcs `(σ⁻¹ j → σ⁻¹ i)` (`i < j`) is at most `2 * T.cyclicTriangleCount`. -/
theorem IsTournament.sum_span_backwardArc_le_two_mul_cyclicTriangleCount [Fintype V]
    {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament) {σ : V ≃ Fin (Fintype.card V)}
    (hanti : Antitone (fun i : Fin (Fintype.card V) ↦ T.outDegree (σ.symm i))) :
    ∑ p ∈ (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card V))).filter
        (fun p ↦ p.1 < p.2 ∧ T.Adj (σ.symm p.2) (σ.symm p.1)), (p.2.val - p.1.val) ≤
      2 * T.cyclicTriangleCount := by
  let N := Fintype.card V; let v := σ.symm
  let a : Fin N → ℤ := fun i ↦ ((N - 1 - i.val : ℕ) : ℤ)
  let s : Fin N → ℤ := fun i ↦ (T.outDegree (v i) : ℤ)
  let d : Fin N → ℤ := fun i ↦ a i - s i
  let b : Fin N → ℤ := fun i ↦ a i + s i
  have hsum_deg : ∑ i : Fin N, s i = (N.choose 2 : ℤ) := by
    change ∑ i : Fin N, (T.outDegree (v i) : ℤ) = (N.choose 2 : ℤ)
    rw [v.sum_comp (fun x ↦ (T.outDegree x : ℤ))]
    exact_mod_cast T.sum_outDegree_eq_arcCount.trans hT.arcCount_eq_choose_two
  have hsum_a : ∑ i : Fin N, a i = (N.choose 2 : ℤ) := by
    simp only [a]; rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((N - 1 - k : ℕ) : ℤ)) N,
      sum_range_reflect (fun k : ℕ ↦ (k : ℤ)) N]
    simpa using congrArg ((↑) : ℕ → ℤ) (sum_range_id_eq_choose_two N)
  have hd : ∑ i : Fin N, d i = 0 := by simp only [d, sum_sub_distrib, hsum_a, hsum_deg, sub_self]
  have hmoon : (2 : ℤ) * (T.cyclicTriangleCount : ℤ) = ∑ i : Fin N, d i * b i := by
    rw [hT.two_mul_cyclicTriangleCount_eq_sum_sq_sub v]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [d, b, a, s]; ring
  rw [abel_summation_prefix_diff d b hd] at hmoon
  let Back : ℕ → Finset (Fin N × Fin N) := fun k ↦
    Finset.univ.filter fun p ↦ p.1.val < k ∧ k ≤ p.2.val ∧ T.Adj (v p.2) (v p.1)
  have hge_back : ∑ k ∈ Finset.Ico 1 N, ((Back k).card : ℤ) ≤
      (2 : ℤ) * (T.cyclicTriangleCount : ℤ) := by
    rw [hmoon]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    have hpref := hT.prefix_sum_sub_outDegree_eq_card_backward σ hkN.le
    change ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), d i = ((Back k).card : ℤ) at hpref
    rw [hpref, dite_eq_left hkN]
    let k1 : Fin N := ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkN⟩
    let k0 : Fin N := ⟨k, hkN⟩
    change _ ≤ ((Back k).card : ℤ) * (b k1 - b k0)
    have ha_diff : a k1 - a k0 = 1 := by simp only [a, k1, k0]; omega
    have hs_diff : (0 : ℤ) ≤ s k1 - s k0 := by
      simp only [s]
      have hle : T.outDegree (v k0) ≤ T.outDegree (v k1) :=
        hanti (Fin.mk_le_mk.mpr (Nat.sub_le k 1))
      omega
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by simp only [b]; linarith)
  let B : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ T.Adj (v p.2) (v p.1)
  have hspan : ∑ k ∈ Finset.Ico 1 N, (Back k).card = ∑ p ∈ B, (p.2.val - p.1.val) := by
    have hback_eq : ∀ k ∈ Finset.Ico 1 N,
        (Back k).card = ∑ p ∈ B, if p.1.val < k ∧ k ≤ p.2.val then 1 else 0 := fun k _ ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      rw [show B.filter (fun p ↦ p.1.val < k ∧ k ≤ p.2.val) = Back k by
        ext ⟨i, j⟩; simp only [B, Back, mem_filter, mem_univ, true_and, Fin.lt_def]
        exact ⟨fun ⟨⟨_, ha⟩, h1, h2⟩ ↦ ⟨h1, h2, ha⟩, fun ⟨h1, h2, ha⟩ ↦ ⟨⟨by omega, ha⟩, h1, h2⟩⟩]
    rw [Finset.sum_congr rfl hback_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp2N : p.2.val < N := p.2.isLt
    have hfil : (Finset.Ico 1 N).filter (fun k ↦ p.1.val < k ∧ k ≤ p.2.val) =
        Finset.Ioc p.1.val p.2.val := by ext k; simp only [mem_filter, mem_Ico, mem_Ioc]; omega
    rw [Finset.sum_boole, Nat.cast_id, hfil, Nat.card_Ioc]
  rw [← hspan]; exact_mod_cast hge_back

/-- **Combinatorial span bound**: for any `N : ℕ` and any finset `B` of strictly ordered pairs
`p.1 < p.2` in `Fin N × Fin N`, `B.card ^ 2 ≤ 4 * N * ∑ p ∈ B, (p.2.1 - p.1.1)`. -/
theorem card_sq_le_four_mul_sum_sub {N : ℕ} {B : Finset (Fin N × Fin N)}
    (hB : ∀ p ∈ B, p.1 < p.2) :
    B.card ^ 2 ≤ 4 * N * ∑ p ∈ B, (p.2.val - p.1.val) := by
  classical
  by_cases hN : N = 0
  · subst hN
    have hemp : B = ∅ := Finset.eq_empty_of_forall_notMem fun p _ ↦ Fin.elim0 p.1
    simp [hemp]
  have h2N_pos : 0 < 2 * N := by omega
  let m := B.card; let w := m / (2 * N)
  let Bshort := B.filter fun p ↦ p.2.val - p.1.val ≤ w
  let Blong := B.filter fun p ↦ w < p.2.val - p.1.val
  have hsplit : Bshort.card + Blong.card = m := by
    have hunion : Bshort ∪ Blong = B := by
      ext p; simp only [Bshort, Blong, mem_union, mem_filter]
      by_cases hp : p ∈ B <;> simp [hp]; omega
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), hunion]
  have hshort_le : Bshort.card ≤ N * w := by
    have hinj : Function.Injective (fun p : Bshort ↦
        (p.val.1, (⟨p.val.2.val - p.val.1.val - 1, by
          have hp := mem_filter.mp p.property
          have hlt : p.val.1.val < p.val.2.val := Fin.lt_def.mp (hB p.val hp.1)
          omega⟩ : Fin w))) := by
      rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
      have hp1 : p.1 = q.1 := (Prod.ext_iff.mp heq).1
      have hp_lt : p.1.val < p.2.val := Fin.lt_def.mp (hB p (mem_filter.mp hp).1)
      have hq_lt : q.1.val < q.2.val := Fin.lt_def.mp (hB q (mem_filter.mp hq).1)
      have hsub : p.2.val - p.1.val - 1 = q.2.val - q.1.val - 1 :=
          Fin.mk.inj (Prod.ext_iff.mp heq).2
      have hp2 : p.2 = q.2 := Fin.ext (by rw [hp1] at hp_lt hsub; omega)
      exact Subtype.ext (Prod.ext hp1 hp2)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have h2short : 2 * Bshort.card ≤ m :=
    (Nat.mul_le_mul_left 2 hshort_le).trans ((by ring : 2 * (N * w) = (2 * N) * w).trans_le
      (Nat.mul_div_le m (2 * N)))
  have hm_long : m ≤ 2 * Blong.card := by omega
  have hm_w : m ≤ 2 * N * (w + 1) := (Nat.lt_mul_div_succ m h2N_pos).le
  have hlong_sum : Blong.card * (w + 1) ≤ ∑ p ∈ B, (p.2.val - p.1.val) := by
    calc Blong.card * (w + 1) = ∑ _p ∈ Blong, (w + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Blong, (p.2.val - p.1.val) := sum_le_sum fun p hp ↦ (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ B, (p.2.val - p.1.val) := sum_le_sum_of_subset (filter_subset _ _)
  calc m ^ 2 = m * m := sq m
    _ ≤ (2 * Blong.card) * (2 * N * (w + 1)) := Nat.mul_le_mul hm_long hm_w
    _ = 4 * N * (Blong.card * (w + 1)) := by ring
    _ ≤ 4 * N * ∑ p ∈ B, (p.2.val - p.1.val) := Nat.mul_le_mul_left (4 * N) hlong_sum

/-- **Fox–Sudakov (2008, JCTA 115, Lemma 1.3), `ℕ` form**: for every finite tournament `T` on
`V`, `T.feedbackArcNumber ^ 2 ≤ 8 * Fintype.card V * T.cyclicTriangleCount`. -/
theorem IsTournament.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount_nat
    [Fintype V] {T : Digraph V} (hT : T.IsTournament) :
    T.feedbackArcNumber ^ 2 ≤ 8 * Fintype.card V * T.cyclicTriangleCount := by
  classical
  obtain ⟨σ, hanti⟩ := T.exists_equiv_fin_antitone_outDegree
  let B : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ T.Adj (σ.symm p.2) (σ.symm p.1)
  have hB_card : B.card = T.backwardArcCount σ := by
    rw [backwardArcCount_def, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun p _ ↦ (σ.symm p.2, σ.symm p.1))
      (fun p hp ↦ mem_backwardArcSet_iff.mpr ⟨(mem_filter.mp hp).2.2,
        by simpa using (mem_filter.mp hp).2.1⟩)
      (fun _ _ _ _ h ↦ Prod.ext (σ.symm.injective (Prod.mk.inj h).2)
        (σ.symm.injective (Prod.mk.inj h).1))
      fun q hq ↦ ⟨(σ q.2, σ q.1), mem_filter.mpr ⟨mem_univ _,
        by simpa using (mem_backwardArcSet_iff.mp hq).2,
        by simpa using (mem_backwardArcSet_iff.mp hq).1⟩, by simp⟩
  have hfas_le := hB_card ▸ hT.isLoopless.feedbackArcNumber_le_backwardArcCount σ
  have hcomb := card_sq_le_four_mul_sum_sub (B := B) fun p hp ↦ (mem_filter.mp hp).2.1
  have hspan := hT.sum_span_backwardArc_le_two_mul_cyclicTriangleCount hanti
  calc T.feedbackArcNumber ^ 2 ≤ B.card ^ 2 := Nat.pow_le_pow_left hfas_le 2
    _ ≤ 4 * Fintype.card V * ∑ p ∈ B, (p.2.val - p.1.val) := hcomb
    _ ≤ 4 * Fintype.card V * (2 * T.cyclicTriangleCount) := Nat.mul_le_mul_left _ hspan
    _ = 8 * Fintype.card V * T.cyclicTriangleCount := by ring

/-- **Fox–Sudakov (2008, JCTA 115, Lemma 1.3), `ℝ` form**: for every finite tournament `T` on `V`,
`(T.feedbackArcNumber : ℝ) ^ 2 ≤ 8 * (Fintype.card V : ℝ) * (T.cyclicTriangleCount : ℝ)`. -/
theorem IsTournament.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) :
    (T.feedbackArcNumber : ℝ) ^ 2 ≤
      8 * (Fintype.card V : ℝ) * (T.cyclicTriangleCount : ℝ) := by
  exact_mod_cast hT.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount_nat

/-- **Fox–Sudakov triangle supersaturation (non-strict form)**: if `0 ≤ δ` and
`δ * |V|^2 ≤ T.feedbackArcNumber`, then `(1 / 8) * δ^2 * |V|^3 ≤ T.cyclicTriangleCount`. -/
theorem IsTournament.card_cyclicTriangles_ge_of_feedbackArcNumber_le [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfas : δ * (Fintype.card V : ℝ) ^ 2 ≤ (T.feedbackArcNumber : ℝ)) :
    (1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3 ≤ (T.cyclicTriangleCount : ℝ) := by
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  have hnonneg : 0 ≤ δ * (Fintype.card V : ℝ) ^ 2 := by positivity
  have hsq : (δ * (Fintype.card V : ℝ) ^ 2) ^ 2 ≤ (T.feedbackArcNumber : ℝ) ^ 2 := by nlinarith
  have hmul : (8 : ℝ) * (Fintype.card V : ℝ) * ((1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3) ≤
      (8 : ℝ) * (Fintype.card V : ℝ) * (T.cyclicTriangleCount : ℝ) := calc
    _ = (δ * (Fintype.card V : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (T.feedbackArcNumber : ℝ) ^ 2 := hsq
    _ ≤ 8 * (Fintype.card V : ℝ) * (T.cyclicTriangleCount : ℝ) :=
      hT.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- **Fox–Sudakov triangle supersaturation (strict form)**: if `0 ≤ δ` and
`δ * |V|^2 < T.feedbackArcNumber`, then `(1 / 8) * δ^2 * |V|^3 < T.cyclicTriangleCount`. -/
theorem IsTournament.card_cyclicTriangles_gt_of_feedbackArcNumber_gt [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfas : δ * (Fintype.card V : ℝ) ^ 2 < (T.feedbackArcNumber : ℝ)) :
    (1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3 < (T.cyclicTriangleCount : ℝ) := by
  have hV_ne : Fintype.card V ≠ 0 := fun h0 ↦ by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have hbot : T = ⊥ := Subsingleton.elim T ⊥
    rw [h0, hbot, feedbackArcNumber_bot] at hfas; simp at hfas
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV_ne)
  have hnonneg : 0 ≤ δ * (Fintype.card V : ℝ) ^ 2 := by positivity
  have hsq : (δ * (Fintype.card V : ℝ) ^ 2) ^ 2 < (T.feedbackArcNumber : ℝ) ^ 2 := by nlinarith
  have hmul : (8 : ℝ) * (Fintype.card V : ℝ) * ((1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3) <
      (8 : ℝ) * (Fintype.card V : ℝ) * (T.cyclicTriangleCount : ℝ) := calc
    _ = (δ * (Fintype.card V : ℝ) ^ 2) ^ 2 := by ring
    _ < (T.feedbackArcNumber : ℝ) ^ 2 := hsq
    _ ≤ 8 * (Fintype.card V : ℝ) * (T.cyclicTriangleCount : ℝ) :=
      hT.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount
  exact lt_of_mul_lt_mul_left hmul (by positivity)

/-- **Fox–Sudakov triangle supersaturation**: if `0 ≤ δ` and
`δ * |V|^2 < T.feedbackArcNumber`, then `(1 / 8) * δ^2 * |V|^3 ≤ T.cyclicTriangleCount`. -/
theorem IsTournament.card_cyclicTriangles_ge_of_feedbackArcNumber_gt [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfas : δ * (Fintype.card V : ℝ) ^ 2 < (T.feedbackArcNumber : ℝ)) :
    (1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3 ≤ (T.cyclicTriangleCount : ℝ) :=
  (hT.card_cyclicTriangles_gt_of_feedbackArcNumber_gt hδ hfas).le

/-- **Tournament triangle-removal bound (contrapositive of Fox–Sudakov)**: if `0 ≤ δ` and
`T.cyclicTriangleCount ≤ (1 / 8) * δ^2 * |V|^3`, then `T.feedbackArcNumber ≤ δ * |V|^2`. -/
theorem IsTournament.feedbackArcNumber_le_of_cyclicTriangleCount_le [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {δ : ℝ} (hδ : 0 ≤ δ)
    (htri : (T.cyclicTriangleCount : ℝ) ≤ (1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3) :
    (T.feedbackArcNumber : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
  by_contra! hgt
  exact absurd (hT.card_cyclicTriangles_gt_of_feedbackArcNumber_gt hδ hgt) (not_lt.mpr htri)

/-- **Tournament triangle-removal bound**: if `0 ≤ δ` and
`T.cyclicTriangleCount < (1 / 8) * δ^2 * |V|^3`, then `T.feedbackArcNumber ≤ δ * |V|^2`. -/
theorem IsTournament.feedbackArcNumber_le_of_cyclicTriangleCount_lt [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {δ : ℝ} (hδ : 0 ≤ δ)
    (htri : (T.cyclicTriangleCount : ℝ) < (1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3) :
    (T.feedbackArcNumber : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 :=
  hT.feedbackArcNumber_le_of_cyclicTriangleCount_le hδ htri.le

/-- **Tournament triangle-removal feedback-arc-set existence**: if `0 ≤ δ` and
`T.cyclicTriangleCount < (1 / 8) * δ^2 * |V|^3`, then `T` admits a feedback arc set `E` of size
`E.ncard ≤ δ * |V|^2`. -/
theorem IsTournament.exists_isFeedbackArcSet_ncard_le_of_cyclicTriangleCount_lt [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) {δ : ℝ} (hδ : 0 ≤ δ)
    (htri : (T.cyclicTriangleCount : ℝ) < (1 / 8 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 3) :
    ∃ E : Set (V × V), T.IsFeedbackArcSet E ∧ (E.ncard : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨E, hE, hcard⟩ := T.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
  exact ⟨E, hE, hcard ▸ hT.feedbackArcNumber_le_of_cyclicTriangleCount_lt hδ htri⟩

end FoxSudakov

/-! ### Section 4: Concrete Non-Vacuity Witnesses on `Fin 3` -/

section Witnesses

/-- The cyclic `3`-tournament `cycTournamentFinThree` has `cyclicTriangleCount = 1`. -/
theorem cyclicTriangleCount_cycTournamentFinThree :
    cycTournamentFinThree.cyclicTriangleCount = 1 := by
  have hmoon :=
    isTournament_cycTournamentFinThree.cyclicTriangleCount_add_sum_outDegree_choose_two
  have hdeg : ∀ v : Fin 3, cycTournamentFinThree.outDegree v = 1 := fun v ↦ by
    rw [cycTournamentFinThree.outDegree_eq_card_filter]; fin_cases v <;> decide
  simp only [hdeg, Fintype.card_fin] at hmoon
  norm_num at hmoon; omega

/-- The cyclic `3`-tournament `cycTournamentFinThree` has `feedbackArcNumber = 1`. -/
theorem feedbackArcNumber_cycTournamentFinThree :
    cycTournamentFinThree.feedbackArcNumber = 1 := by
  have hpos : 1 ≤ cycTournamentFinThree.feedbackArcNumber :=
    Nat.pos_of_ne_zero fun h0 ↦ not_isTrans_cycTournamentFinThree
      (isTournament_cycTournamentFinThree.isTrans_iff_isAcyclic.mpr
        (feedbackArcNumber_eq_zero_iff.mp h0))
  have hback : cycTournamentFinThree.backwardArcSet (id : Fin 3 → Fin 3) = {(2, 0)} := by
    ext ⟨u, v⟩
    simp only [mem_backwardArcSet_iff, cycTournamentFinThree_adj, id_eq, Set.mem_singleton_iff,
      Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide
  have hle : cycTournamentFinThree.feedbackArcNumber ≤ 1 :=
    (isTournament_cycTournamentFinThree.isLoopless.feedbackArcNumber_le_backwardArcCount
      (Equiv.refl (Fin 3))).trans_eq (by
        rw [backwardArcCount_def]
        change (cycTournamentFinThree.backwardArcSet (id : Fin 3 → Fin 3)).ncard = 1
        rw [hback, Set.ncard_singleton])
  omega

/-- The transitive tournament on `Fin 3` has `cyclicTriangleCount = 0`. -/
theorem cyclicTriangleCount_ofLinearOrder_fin_three :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).cyclicTriangleCount = 0 :=
  (isTournament_ofLinearOrder _).cyclicTriangleCount_eq_zero_iff_isTrans.mpr
    (isTrans_ofLinearOrder _)

/-- The transitive tournament on `Fin 3` has `feedbackArcNumber = 0`. -/
theorem feedbackArcNumber_ofLinearOrder_fin_three :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).feedbackArcNumber = 0 :=
  feedbackArcNumber_eq_zero_iff.mpr
    ((isTournament_ofLinearOrder _).isTrans_iff_isAcyclic.mp (isTrans_ofLinearOrder _))

/-- Combined non-vacuity witnesses on `Fin 3`: `cycTournamentFinThree` exhibits
`cyclicTriangleCount = 1`, `feedbackArcNumber = 1`, and `1 ^ 2 ≤ 8 * 3 * 1`, while the
transitive tournament on `Fin 3` exhibits `cyclicTriangleCount = 0` and `feedbackArcNumber = 0`.
-/
theorem exists_fin_three_triangle_supersaturation_witnesses :
    (cycTournamentFinThree.cyclicTriangleCount = 1 ∧
      cycTournamentFinThree.feedbackArcNumber = 1 ∧
      (cycTournamentFinThree.feedbackArcNumber : ℝ) ^ 2 ≤
        8 * (Fintype.card (Fin 3) : ℝ) * (cycTournamentFinThree.cyclicTriangleCount : ℝ)) ∧
    ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).cyclicTriangleCount = 0 ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).feedbackArcNumber = 0) :=
  ⟨⟨cyclicTriangleCount_cycTournamentFinThree, feedbackArcNumber_cycTournamentFinThree,
      isTournament_cycTournamentFinThree
        |>.feedbackArcNumber_sq_le_eight_mul_card_mul_cyclicTriangleCount⟩,
    ⟨cyclicTriangleCount_ofLinearOrder_fin_three, feedbackArcNumber_ofLinearOrder_fin_three⟩⟩

end Witnesses

end Digraph
