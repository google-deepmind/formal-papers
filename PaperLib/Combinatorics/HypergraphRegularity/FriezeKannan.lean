module

public import TauCeti.Combinatorics.Hypergraph.Energy
public import TauCeti.Combinatorics.Regularity.Graph.CutDiscrepancy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import TauCeti.Combinatorics.Hypergraph.HomDensity

/-!
# Stepped Box Predictions, Cut Discrepancy, and Weak Hypergraph Regularity

For an `r`-uniform hypergraph `H` on a finite vertex type `V` and a finite partition `P` of `V`,
the stepped box prediction `H.steppedBoxCount P A` approximates the number of ordered edge tuples
`#(H.boxEdges A)` in a Cartesian `r`-box `A : Fin r → Finset V` by replacing `H` on each cell
`r`-box `(C 0, …, C (r - 1))` of `P` with its rational box density `H.boxDensity (C ·)`. The
count-scaled hypergraph cut discrepancy `H.cutDiscrepancy P` is the maximum absolute deviation
`|(H.boxEdges A).card - H.steppedBoxCount P A|` across all `r`-boxes `A`.

This module develops the stepped box prediction and cut discrepancy calculus, comparison bridges to
`SimpleGraph.steppedCount` and `SimpleGraph.cutDiscrepancy` at uniformity `r = 2`, refinement
stability under bounded gaps of `UniformHypergraph.weightedEnergy`, the `2 ^ r`-part single-step
energy increment along a witnessing `r`-box, the refining and absolute finite Frieze–Kannan weak
hypergraph regularity theorems, and sharpness witnesses on `Fin 3` and general `[Nontrivial V]`
vertex types.

## Main declarations

* `TauCeti.UniformHypergraph.steppedBoxCount`: stepped `r`-box edge prediction of `H` relative to a
  finite vertex partition `P`.
* `TauCeti.UniformHypergraph.cutDiscrepancy`: maximum deviation between `#(H.boxEdges A)` and
  `H.steppedBoxCount P A` over all `r`-boxes `A : Fin r → Finset V`.
* `TauCeti.UniformHypergraph.steppedBoxCount_eq_sum_part`: pointwise step-function formula summing
  `H.boxDensity (P.part ∘ x)` over `x ∈ Fintype.piFinset A`.
* `TauCeti.UniformHypergraph.steppedBoxCount_eq_card_boxEdges`: exactness of stepped predictions on
  `r`-boxes whose sides are unions of parts of `P`, together with global conservation
  `TauCeti.UniformHypergraph.steppedBoxCount_univ` and `⊥`/`⊤` evaluations.
* `SimpleGraph.steppedBoxCount_toUniformHypergraph` and
  `SimpleGraph.cutDiscrepancy_toUniformHypergraph`: exact agreement with graph stepped counts and
  cut discrepancy for `G.toUniformHypergraph`.
* `TauCeti.UniformHypergraph.abs_steppedBoxCount_sub_steppedBoxCount_le` and
  `TauCeti.UniformHypergraph.abs_cutDiscrepancy_sub_le_of_refines`: energy-gap stability of stepped
  box counts and cut discrepancy under partition refinement.
* `TauCeti.UniformHypergraph.exists_refinement_weightedEnergy_add_sq_lt`: single-step energy
  increment producing `Q ≤ P` with `#Q.parts ≤ 2 ^ r * #P.parts` and energy gain `> ε ^ 2`.
* `TauCeti.UniformHypergraph.frieze_kannan_refining`,
  `TauCeti.UniformHypergraph.frieze_kannan_cutDiscrepancy`, and
  `TauCeti.UniformHypergraph.frieze_kannan`: finite Frieze–Kannan weak hypergraph regularity in
  refining, cut-discrepancy, and uniform `r`-box forms.
* `TauCeti.UniformHypergraph.seven_ninths_le_cutDiscrepancy_complete_fin3_top`,
  `TauCeti.UniformHypergraph.cutDiscrepancy_complete_fin3_bot_lt_top`, and
  `TauCeti.UniformHypergraph.cutDiscrepancy_complete_two_top_pos_of_nontrivial`, and
  `TauCeti.UniformHypergraph.cutDiscrepancy_complete_two_bot_lt_top_of_nontrivial`: concrete
  `Fin 3` and `[Nontrivial V]` sharpness witnesses.
-/

public section

open Finset Finpartition

namespace TauCeti

namespace UniformHypergraph

/-! ### Private Box-Density Helpers -/

section BoxHelpers

variable {r : ℕ} {V : Type*} [DecidableEq V]

private lemma boxDensity_comp_perm_aux (H : UniformHypergraph r V) (A : Fin r → Finset V)
    (σ : Equiv.Perm (Fin r)) :
    H.boxDensity (A ∘ σ) = H.boxDensity A := by
  let e : (Fin r → V) ≃ (Fin r → V) := Equiv.piCongrLeft' (fun _ ↦ V) σ
  have hcard : #(H.boxEdges (A ∘ σ)) = #(H.boxEdges A) := by
    refine card_equiv e fun x ↦ ?_
    have himg : univ.image (e x) = univ.image x := by
      ext v
      simp only [e, mem_image, mem_univ, true_and, Equiv.piCongrLeft'_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩
    rw [mem_boxEdges, mem_boxEdges, himg]
    refine and_congr_left' ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · simpa [e] using h (σ.symm i)
    · simpa [e] using h (σ i)
  have hprod : (∏ i, #(A (σ i))) = ∏ i, #(A i) := Equiv.prod_comp σ fun i ↦ #(A i)
  rw [boxDensity_def, boxDensity_def, hcard]
  simp only [Function.comp_apply]
  rw [hprod]

private lemma boxDensity_mul_prod_card_eq (H : UniformHypergraph r V) (B : Fin r → Finset V) :
    (H.boxDensity B : ℝ) * ∏ i, (#(B i) : ℝ) = #(H.boxEdges B) := by
  rw [boxDensity_def]
  push_cast
  rcases eq_or_ne (∏ i, (#(B i) : ℝ)) 0 with h0 | h0
  · have hnat : ∏ i, #(B i) = 0 := by exact_mod_cast h0
    have hle : #(H.boxEdges B) ≤ 0 :=
      (card_le_card (H.boxEdges_subset B)).trans_eq ((Fintype.card_piFinset B).trans hnat)
    rw [h0, mul_zero, Nat.eq_zero_of_le_zero hle, Nat.cast_zero]
  · exact div_mul_cancel₀ _ h0

end BoxHelpers

/-! ### Stepped Box Counts and Cut Discrepancy -/

section SteppedBoxCount

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_boxEdges_univ_aux (H : UniformHypergraph r V) :
    #(H.boxEdges fun _ ↦ univ) = r.factorial * #H.edges := by
  have heq : H.boxEdges (fun _ ↦ univ) =
      univ.filter (fun f : Fin r → V ↦ (complete r (Fin r)).IsHom H f) := by
    ext f
    rw [mem_boxEdges, mem_filter, isHom_iff]
    refine ⟨fun ⟨_, hf⟩ ↦ ⟨mem_univ f, fun e he ↦ ?_⟩,
      fun ⟨_, hf⟩ ↦ ⟨fun _ ↦ mem_univ _, hf univ (by simp)⟩⟩
    have he_univ : e = univ := by
      rw [← card_eq_iff_eq_univ, (complete r (Fin r)).edge_card e he, Fintype.card_fin]
    rwa [he_univ]
  rw [heq, ← homCount_def, homCount_complete_left_of_card_eq (Fintype.card_fin r)]

private lemma pairwiseDisjoint_piFinset_inter_parts (P : Finpartition (univ : Finset V))
    (A : Fin r → Finset V) :
    ((univ : Finset (Fin r → P.parts)) : Set (Fin r → P.parts)).PairwiseDisjoint
      fun C ↦ Fintype.piFinset fun i ↦ A i ∩ (C i : Finset V) := by
  intro C _ D _ hCD
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hCD
  exact Fintype.piFinset_disjoint_of_disjoint _ _
    ((P.disjoint (C i).property (D i).property (Subtype.coe_ne_coe.2 hi)).mono
      inter_subset_right inter_subset_right)

/-- The **stepped box prediction** of an `r`-uniform hypergraph `H` relative to a finite vertex
partition `P` on an `r`-box `A : Fin r → Finset V`: each cell tuple `C : Fin r → P.parts`
contributes its box density `H.boxDensity (C ·)` weighted by `∏ i, #(A i ∩ C i)`. -/
noncomputable def steppedBoxCount (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) (A : Fin r → Finset V) : ℝ :=
  ∑ C : Fin r → P.parts,
    (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(A i ∩ (C i : Finset V)) : ℝ)

/-- Unfolding lemma for `UniformHypergraph.steppedBoxCount`. -/
theorem steppedBoxCount_def (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V))
    (A : Fin r → Finset V) :
    H.steppedBoxCount P A = ∑ C : Fin r → P.parts,
      (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(A i ∩ (C i : Finset V)) : ℝ) :=
  (rfl)

/-- The **cut discrepancy** of an `r`-uniform hypergraph `H` with respect to a finite vertex
partition `P`: the maximum deviation `|#(H.boxEdges A) - H.steppedBoxCount P A|` across all
`r`-boxes `A : Fin r → Finset V`. -/
noncomputable def cutDiscrepancy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) : ℝ :=
  univ.sup' univ_nonempty fun A : Fin r → Finset V ↦
    |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A|

/-- Unfolding lemma for `UniformHypergraph.cutDiscrepancy`. -/
theorem cutDiscrepancy_def (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V)) :
    H.cutDiscrepancy P = univ.sup' univ_nonempty fun A : Fin r → Finset V ↦
      |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| :=
  (rfl)

/-- On every `r`-box `A`, the deviation between `#(H.boxEdges A)` and `H.steppedBoxCount P A` is
at most `H.cutDiscrepancy P`. -/
theorem abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) (A : Fin r → Finset V) :
    |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| ≤ H.cutDiscrepancy P :=
  le_sup' (fun B : Fin r → Finset V ↦ |(#(H.boxEdges B) : ℝ) - H.steppedBoxCount P B|)
    (mem_univ A)

/-- The cut discrepancy of `H` with respect to `P` is at most `c` if and only if every `r`-box
deviation is at most `c`. -/
@[simp, grind =]
theorem cutDiscrepancy_le_iff {H : UniformHypergraph r V} {P : Finpartition (univ : Finset V)}
    {c : ℝ} :
    H.cutDiscrepancy P ≤ c ↔
      ∀ A : Fin r → Finset V, |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| ≤ c := by
  simp [cutDiscrepancy]

/-- The cut discrepancy of `H` with respect to `P` exceeds `c` if and only if some `r`-box
deviation exceeds `c`. -/
@[simp, grind =]
theorem lt_cutDiscrepancy_iff {H : UniformHypergraph r V} {P : Finpartition (univ : Finset V)}
    {c : ℝ} :
    c < H.cutDiscrepancy P ↔
      ∃ A : Fin r → Finset V, c < |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| := by
  simp [cutDiscrepancy, lt_sup'_iff]

/-! ### Calculus of Stepped Box Counts and Cut Discrepancy -/

/-- **Pointwise step-function representation.** The stepped box prediction `H.steppedBoxCount P A`
equals the sum of the cell-box densities `H.boxDensity (P.part ∘ x)` over all ordered tuples
`x ∈ Fintype.piFinset A`. -/
theorem steppedBoxCount_eq_sum_part (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) (A : Fin r → Finset V) :
    H.steppedBoxCount P A = ∑ x ∈ Fintype.piFinset A, (H.boxDensity (P.part ∘ x) : ℝ) := by
  have hbij : Fintype.piFinset A =
      (univ : Finset (Fin r → P.parts)).biUnion
        fun C ↦ Fintype.piFinset fun i ↦ A i ∩ (C i : Finset V) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset, mem_inter]
    exact ⟨fun hx ↦ ⟨fun i ↦ ⟨P.part (x i), P.part_mem.2 (mem_univ _)⟩,
      fun i ↦ ⟨hx i, P.mem_part (mem_univ _)⟩⟩, fun ⟨_, hC⟩ i ↦ (hC i).1⟩
  rw [steppedBoxCount_def, hbij, sum_biUnion (pairwiseDisjoint_piFinset_inter_parts P A)]
  refine sum_congr rfl fun C _ ↦ ?_
  have heq : ∀ x ∈ Fintype.piFinset (fun i ↦ A i ∩ (C i : Finset V)),
      P.part ∘ x = fun i ↦ (C i : Finset V) := fun x hx ↦ by
    funext i
    exact P.part_eq_of_mem (C i).property (mem_inter.1 (Fintype.mem_piFinset.1 hx i)).2
  rw [sum_congr rfl fun x hx ↦ by rw [heq x hx], sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  push_cast
  ring

/-- The stepped box prediction is nonnegative. -/
theorem steppedBoxCount_nonneg (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V))
    (A : Fin r → Finset V) : 0 ≤ H.steppedBoxCount P A := by
  rw [steppedBoxCount_eq_sum_part]
  exact sum_nonneg fun x _ ↦ mod_cast H.boxDensity_nonneg (P.part ∘ x)

/-- The stepped box prediction on `A` never exceeds the box volume `∏ i, #(A i)`. -/
theorem steppedBoxCount_le_prod_card (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) (A : Fin r → Finset V) :
    H.steppedBoxCount P A ≤ ∏ i, (#(A i) : ℝ) := by
  rw [steppedBoxCount_eq_sum_part]
  calc ∑ x ∈ Fintype.piFinset A, (H.boxDensity (P.part ∘ x) : ℝ)
      ≤ ∑ _x ∈ Fintype.piFinset A, (1 : ℝ) :=
        sum_le_sum fun x _ ↦ mod_cast H.boxDensity_le_one (P.part ∘ x)
    _ = ∏ i, (#(A i) : ℝ) := by
        rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul, mul_one, Nat.cast_prod]

/-- If some coordinate finset `A j` is empty, the stepped box prediction on `A` vanishes. -/
theorem steppedBoxCount_eq_zero_of_eq_empty (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) {A : Fin r → Finset V} {j : Fin r} (hj : A j = ∅) :
    H.steppedBoxCount P A = 0 := by
  have hempty : Fintype.piFinset A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hxj := Fintype.mem_piFinset.1 hx j
    simp [hj] at hxj
  rw [steppedBoxCount_eq_sum_part, hempty, sum_empty]

/-- On the empty `r`-uniform hypergraph, every stepped box prediction is `0`. -/
@[simp, grind =]
theorem steppedBoxCount_empty (P : Finpartition (univ : Finset V)) (A : Fin r → Finset V) :
    (empty r V).steppedBoxCount P A = 0 := by
  have hbox (B : Fin r → Finset V) : (empty r V).boxEdges B = ∅ := by
    ext x
    simp [mem_boxEdges, edges_empty]
  simp [steppedBoxCount_def, boxDensity_def, hbox]

/-- On the empty `r`-uniform hypergraph, the cut discrepancy of every partition is `0`. -/
@[simp, grind =]
theorem cutDiscrepancy_empty (P : Finpartition (univ : Finset V)) :
    (empty r V).cutDiscrepancy P = 0 := by
  have hbox (B : Fin r → Finset V) : (empty r V).boxEdges B = ∅ := by
    ext x
    simp [mem_boxEdges, edges_empty]
  refine le_antisymm (cutDiscrepancy_le_iff.2 fun A ↦ ?_) ?_
  · simp [hbox]
  · exact (abs_nonneg _).trans
      ((empty r V).abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy P fun _ ↦ ∅)

/-- Permuting the coordinates of an `r`-box leaves the stepped box prediction unchanged. -/
theorem steppedBoxCount_comp_perm (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V))
    (A : Fin r → Finset V) (σ : Equiv.Perm (Fin r)) :
    H.steppedBoxCount P (A ∘ σ) = H.steppedBoxCount P A := by
  let e : (Fin r → V) ≃ (Fin r → V) := Equiv.piCongrLeft' (fun _ ↦ V) σ
  rw [steppedBoxCount_eq_sum_part, steppedBoxCount_eq_sum_part]
  refine sum_equiv e (fun x ↦ ?_) fun x _ ↦ ?_
  · simp only [e, Fintype.mem_piFinset, Equiv.piCongrLeft'_apply, Function.comp_apply]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · simpa using h (σ.symm i)
    · simpa using h (σ i)
  · have hcomp : P.part ∘ e x = (P.part ∘ x) ∘ σ.symm := rfl
    rw [hcomp, boxDensity_comp_perm_aux H (P.part ∘ x) σ.symm]

/-- **Exactness on unions of parts.** If each coordinate set `A i` is a union of parts of `P`
(so every part of `P` is either contained in `A i` or disjoint from `A i`), then the stepped box
prediction on `A` equals the exact ordered edge count `#(H.boxEdges A)`. -/
theorem steppedBoxCount_eq_card_boxEdges (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) {A : Fin r → Finset V}
    (hA : ∀ i, ∀ C ∈ P.parts, C ⊆ A i ∨ Disjoint C (A i)) :
    H.steppedBoxCount P A = #(H.boxEdges A) := by
  have hpart : H.boxEdges A =
      (univ : Finset (Fin r → P.parts)).biUnion
        fun C ↦ H.boxEdges fun i ↦ A i ∩ (C i : Finset V) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_boxEdges, mem_inter]
    refine ⟨fun ⟨hx, he⟩ ↦ ⟨fun i ↦ ⟨P.part (x i), P.part_mem.2 (mem_univ _)⟩,
      fun i ↦ ⟨hx i, P.mem_part (mem_univ _)⟩, he⟩, fun ⟨_, hx, he⟩ ↦ ⟨fun i ↦ (hx i).1, he⟩⟩
  have hdisj : ((univ : Finset (Fin r → P.parts)) : Set (Fin r → P.parts)).PairwiseDisjoint
      fun C ↦ H.boxEdges fun i ↦ A i ∩ (C i : Finset V) := by
    intro C hC D hD hCD
    exact (pairwiseDisjoint_piFinset_inter_parts P A hC hD hCD).mono
      (H.boxEdges_subset _) (H.boxEdges_subset _)
  rw [steppedBoxCount_def, hpart, card_biUnion hdisj, Nat.cast_sum]
  refine sum_congr rfl fun C _ ↦ ?_
  by_cases hsub : ∀ i, (C i : Finset V) ⊆ A i
  · have hinter : (fun i ↦ A i ∩ (C i : Finset V)) = fun i ↦ (C i : Finset V) :=
      funext fun i ↦ inter_eq_right.2 (hsub i)
    rw [hinter, show (∏ i, (#(A i ∩ (C i : Finset V)) : ℝ)) = ∏ i, (#(C i : Finset V) : ℝ) by
      exact prod_congr rfl fun i _ ↦ by rw [inter_eq_right.2 (hsub i)],
      boxDensity_mul_prod_card_eq]
  · push Not at hsub
    obtain ⟨j, hj⟩ := hsub
    have hdisj_j : Disjoint (C j : Finset V) (A j) := (hA j (C j) (C j).property).resolve_left hj
    have hempty : A j ∩ (C j : Finset V) = ∅ := by
      rw [inter_comm, disjoint_iff_inter_eq_empty.1 hdisj_j]
    have hprod : (∏ i, (#(A i ∩ (C i : Finset V)) : ℝ)) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [hempty])
    have hbox : H.boxEdges (fun i ↦ A i ∩ (C i : Finset V)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hxj := (mem_boxEdges.1 hx).1 j
      simp [hempty] at hxj
    simp [hprod, hbox]

/-- **Global edge conservation.** On the full vertex box `fun _ ↦ univ`, the stepped prediction of
any partition `P` equals `#(H.boxEdges fun _ ↦ univ)`. -/
@[simp, grind =]
theorem steppedBoxCount_univ (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V)) :
    H.steppedBoxCount P (fun _ ↦ univ) = #(H.boxEdges fun _ ↦ univ) :=
  H.steppedBoxCount_eq_card_boxEdges P fun _ _ _ ↦ Or.inl (subset_univ _)

/-- On the full vertex box `fun _ ↦ univ`, the stepped prediction of any partition `P` equals
`r! · #H.edges`. -/
theorem steppedBoxCount_univ_eq_factorial_mul_card_edges (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    H.steppedBoxCount P (fun _ ↦ univ) = (r.factorial : ℝ) * #H.edges := by
  rw [steppedBoxCount_univ, card_boxEdges_univ_aux, Nat.cast_mul]

/-- The singleton partition `⊥` predicts every `r`-box edge count `#(H.boxEdges A)` exactly. -/
@[simp, grind =]
theorem steppedBoxCount_bot (H : UniformHypergraph r V) (A : Fin r → Finset V) :
    H.steppedBoxCount ⊥ A = #(H.boxEdges A) :=
  H.steppedBoxCount_eq_card_boxEdges ⊥ fun i C hC ↦ by
    obtain ⟨v, -, rfl⟩ := mem_bot_iff.1 hC
    simpa using em (v ∈ A i)

/-- The singleton partition `⊥` has cut discrepancy `0`. -/
@[simp, grind =]
theorem cutDiscrepancy_bot (H : UniformHypergraph r V) : H.cutDiscrepancy ⊥ = 0 :=
  le_antisymm (cutDiscrepancy_le_iff.2 fun A ↦ by simp)
    ((abs_nonneg _).trans (H.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy ⊥ fun _ ↦ ∅))

/-- At the indiscrete partition `⊤`, the stepped box prediction on `A` weights the box volume
`∏ i, #(A i)` by the global ordered edge fraction `H.boxDensity fun _ ↦ univ`. -/
theorem steppedBoxCount_top (H : UniformHypergraph r V) (A : Fin r → Finset V) :
    H.steppedBoxCount ⊤ A = (H.boxDensity fun _ ↦ univ : ℝ) * ∏ i, (#(A i) : ℝ) := by
  have hpart : ∀ x : Fin r → V, (⊤ : Finpartition (univ : Finset V)).part ∘ x = fun _ ↦ univ :=
    fun x ↦ funext fun i ↦ part_top (mem_univ (x i))
  rw [steppedBoxCount_eq_sum_part, sum_congr rfl fun x _ ↦ by rw [hpart x], sum_const,
    Fintype.card_piFinset, nsmul_eq_mul, mul_comm, Nat.cast_prod]

/-- The cut discrepancy of any partition is nonnegative. -/
theorem cutDiscrepancy_nonneg (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V)) :
    0 ≤ H.cutDiscrepancy P :=
  (abs_nonneg _).trans (H.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy P fun _ ↦ ∅)

/-- The cut discrepancy of any partition is at most `(Fintype.card V) ^ r`. -/
theorem cutDiscrepancy_le_card_pow (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    H.cutDiscrepancy P ≤ (Fintype.card V : ℝ) ^ r := by
  refine cutDiscrepancy_le_iff.2 fun A ↦ ?_
  have hcount : (#(H.boxEdges A) : ℝ) ≤ ∏ i, (#(A i) : ℝ) := by
    exact_mod_cast (card_le_card (H.boxEdges_subset A)).trans_eq (Fintype.card_piFinset A)
  have hstep := H.steppedBoxCount_le_prod_card P A
  have hnn := H.steppedBoxCount_nonneg P A
  have hprod : (∏ i, (#(A i) : ℝ)) ≤ (Fintype.card V : ℝ) ^ r := by
    calc (∏ i, (#(A i) : ℝ))
        ≤ ∏ _i : Fin r, (Fintype.card V : ℝ) := by
          gcongr with i
          exact card_le_univ (A i)
      _ = (Fintype.card V : ℝ) ^ r := by simp
  rw [abs_sub_le_iff]
  constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #(H.boxEdges A))]

/-! ### Energy-Gap Stability and the Frieze–Kannan Weak Hypergraph Regularity Theorem -/

/-- **Refinement stability of stepped box counts.** If `Q ≤ P` has size-weighted energy gap
`H.weightedEnergy Q - H.weightedEnergy P ≤ η`, then on every `r`-box `A` the stepped predictions
of `Q` and `P` differ by at most `√η * (Fintype.card V) ^ r`. -/
theorem abs_steppedBoxCount_sub_steppedBoxCount_le (H : UniformHypergraph r V)
    {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) {η : ℝ}
    (hgap : H.weightedEnergy Q - H.weightedEnergy P ≤ η) (A : Fin r → Finset V) :
    |H.steppedBoxCount Q A - H.steppedBoxCount P A| ≤ √η * (Fintype.card V : ℝ) ^ r := by
  rw [steppedBoxCount_eq_sum_part, steppedBoxCount_eq_sum_part, ← sum_sub_distrib]
  calc |∑ x ∈ Fintype.piFinset A,
          ((H.boxDensity (Q.part ∘ x) : ℝ) - H.boxDensity (P.part ∘ x))|
      ≤ ∑ x ∈ Fintype.piFinset A,
          |(H.boxDensity (Q.part ∘ x) : ℝ) - H.boxDensity (P.part ∘ x)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin r → V,
          |(H.boxDensity (Q.part ∘ x) : ℝ) - H.boxDensity (P.part ∘ x)| :=
        sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ ≤ √η * (Fintype.card V : ℝ) ^ r := H.sum_abs_boxDensity_part_sub_le h hgap

/-- If `Q ≤ P` has energy gap at most `η`, then `H.cutDiscrepancy P` exceeds `H.cutDiscrepancy Q`
by at most `√η * (Fintype.card V) ^ r`. -/
theorem cutDiscrepancy_le_add_of_refines (H : UniformHypergraph r V)
    {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) {η : ℝ}
    (hgap : H.weightedEnergy Q - H.weightedEnergy P ≤ η) :
    H.cutDiscrepancy P ≤ H.cutDiscrepancy Q + √η * (Fintype.card V : ℝ) ^ r := by
  refine cutDiscrepancy_le_iff.2 fun A ↦ ?_
  calc |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A|
      ≤ |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount Q A| +
          |H.steppedBoxCount Q A - H.steppedBoxCount P A| :=
        abs_sub_le _ _ _
    _ ≤ H.cutDiscrepancy Q + √η * (Fintype.card V : ℝ) ^ r :=
        add_le_add (H.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy Q A)
          (H.abs_steppedBoxCount_sub_steppedBoxCount_le h hgap A)

/-- If `Q ≤ P` has energy gap at most `η`, then `H.cutDiscrepancy Q` exceeds `H.cutDiscrepancy P`
by at most `√η * (Fintype.card V) ^ r`. -/
theorem cutDiscrepancy_refinement_le_add (H : UniformHypergraph r V)
    {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) {η : ℝ}
    (hgap : H.weightedEnergy Q - H.weightedEnergy P ≤ η) :
    H.cutDiscrepancy Q ≤ H.cutDiscrepancy P + √η * (Fintype.card V : ℝ) ^ r := by
  refine cutDiscrepancy_le_iff.2 fun A ↦ ?_
  calc |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount Q A|
      ≤ |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| +
          |H.steppedBoxCount P A - H.steppedBoxCount Q A| :=
        abs_sub_le _ _ _
    _ = |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| +
          |H.steppedBoxCount Q A - H.steppedBoxCount P A| := by
        rw [abs_sub_comm (H.steppedBoxCount P A)]
    _ ≤ H.cutDiscrepancy P + √η * (Fintype.card V : ℝ) ^ r :=
        add_le_add (H.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy P A)
          (H.abs_steppedBoxCount_sub_steppedBoxCount_le h hgap A)

/-- **Refinement stability of cut discrepancy.** If `Q ≤ P` has energy gap at most `η`, then the
cut discrepancies of `Q` and `P` differ by at most `√η * (Fintype.card V) ^ r`. -/
theorem abs_cutDiscrepancy_sub_le_of_refines (H : UniformHypergraph r V)
    {P Q : Finpartition (univ : Finset V)} (h : Q ≤ P) {η : ℝ}
    (hgap : H.weightedEnergy Q - H.weightedEnergy P ≤ η) :
    |H.cutDiscrepancy Q - H.cutDiscrepancy P| ≤ √η * (Fintype.card V : ℝ) ^ r := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.2 (H.cutDiscrepancy_refinement_le_add h hgap),
    sub_le_iff_le_add'.2 (H.cutDiscrepancy_le_add_of_refines h hgap)⟩

/-- **Single-step energy increment.** If `0 ≤ ε` and
`H.cutDiscrepancy P > ε * (Fintype.card V) ^ r`,
then refining `P` by the atoms of a witnessing `r`-box produces a refinement `Q ≤ P` into at most
`2 ^ r * #P.parts` parts satisfying `H.weightedEnergy P + ε ^ 2 < H.weightedEnergy Q`. -/
theorem exists_refinement_weightedEnergy_add_sq_lt (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ε * (Fintype.card V : ℝ) ^ r < H.cutDiscrepancy P) :
    ∃ Q : Finpartition (univ : Finset V), Q ≤ P ∧ #Q.parts ≤ 2 ^ r * #P.parts ∧
      H.weightedEnergy P + ε ^ 2 < H.weightedEnergy Q := by
  obtain ⟨A, hA⟩ := lt_cutDiscrepancy_iff.1 hbad
  set R := atomise univ (univ.image A)
  refine ⟨P ⊓ R, inf_le_left, ?_, ?_⟩
  · calc #(P ⊓ R).parts ≤ #P.parts * 2 ^ #(univ.image A) := P.card_parts_inf_atomise_le _
      _ ≤ #P.parts * 2 ^ r := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ?_)
        exact card_image_le.trans_eq (by simp)
      _ = 2 ^ r * #P.parts := mul_comm _ _
  · by_contra! hgap
    have hunion : ∀ i, ∀ C ∈ (P ⊓ R).parts, C ⊆ A i ∨ Disjoint C (A i) :=
      fun i _ hC ↦ subset_or_disjoint_of_mem_inf_atomise hC (mem_image_of_mem A (mem_univ i))
    have hclose := H.abs_steppedBoxCount_sub_steppedBoxCount_le (inf_le_left : P ⊓ R ≤ P)
      (η := ε ^ 2) (by linarith) A
    rw [H.steppedBoxCount_eq_card_boxEdges _ hunion, Real.sqrt_sq hε] at hclose
    linarith

/-- Loop invariant for Frieze–Kannan iteration: after `k` steps from `P₀`, either the cut
discrepancy is at most `ε * (Fintype.card V) ^ r` or the energy has grown by at least
`k * ε ^ 2`. -/
private theorem exists_le_cutDiscrepancy_le_or_weightedEnergy_add_mul_sq_le
    (H : UniformHypergraph r V) (P₀ : Finpartition (univ : Finset V)) {ε : ℝ} (hε : 0 ≤ ε)
    (k : ℕ) :
    ∃ P : Finpartition (univ : Finset V), P ≤ P₀ ∧ #P.parts ≤ 2 ^ (r * k) * #P₀.parts ∧
      (H.cutDiscrepancy P ≤ ε * (Fintype.card V : ℝ) ^ r ∨
        H.weightedEnergy P₀ + k * ε ^ 2 ≤ H.weightedEnergy P) := by
  induction k with
  | zero => exact ⟨P₀, le_rfl, by simp, Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨P, hP, hcard, hP'⟩ := ih
    have hcard' : #P.parts ≤ 2 ^ (r * (k + 1)) * #P₀.parts := by
      refine hcard.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
      exact Nat.mul_le_mul_left r k.le_succ
    by_cases hgood : H.cutDiscrepancy P ≤ ε * (Fintype.card V : ℝ) ^ r
    · exact ⟨P, hP, hcard', Or.inl hgood⟩
    obtain ⟨Q, hQ, hQcard, hQenergy⟩ :=
      H.exists_refinement_weightedEnergy_add_sq_lt P hε (not_le.1 hgood)
    refine ⟨Q, hQ.trans hP, ?_, Or.inr ?_⟩
    · calc #Q.parts ≤ 2 ^ r * (2 ^ (r * k) * #P₀.parts) :=
          hQcard.trans (Nat.mul_le_mul_left (2 ^ r) hcard)
        _ = 2 ^ (r * (k + 1)) * #P₀.parts := by
          rw [← mul_assoc, ← pow_add, mul_add, mul_one, add_comm]
    · push_cast
      linarith [hP'.resolve_left hgood]

/-- **Refining Frieze–Kannan weak hypergraph regularity.** For every `ε > 0` and seed partition
`P₀` of `V`, there exists a refinement `P ≤ P₀` with `#P.parts ≤ 2 ^ (r * ⌈1 / ε ^ 2⌉₊) * #P₀.parts`
whose cut discrepancy is at most `ε * (Fintype.card V) ^ r`. -/
theorem frieze_kannan_refining (H : UniformHypergraph r V) (P₀ : Finpartition (univ : Finset V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset V), P ≤ P₀ ∧
      #P.parts ≤ 2 ^ (r * ⌈1 / ε ^ 2⌉₊) * #P₀.parts ∧
      H.cutDiscrepancy P ≤ ε * (Fintype.card V : ℝ) ^ r := by
  obtain ⟨P, hP, hcard, hgood | henergy⟩ :=
    H.exists_le_cutDiscrepancy_le_or_weightedEnergy_add_mul_sq_le P₀ hε.le ⌈1 / ε ^ 2⌉₊
  · exact ⟨P, hP, hcard, hgood⟩
  refine ⟨P, hP, hcard, ?_⟩
  by_contra! hbad
  obtain ⟨Q, -, -, hQ⟩ := H.exists_refinement_weightedEnergy_add_sq_lt P hε.le hbad
  have hN : 1 ≤ (⌈1 / ε ^ 2⌉₊ : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (by positivity)).1 (Nat.le_ceil (1 / ε ^ 2))
  linarith [H.weightedEnergy_nonneg P₀, H.weightedEnergy_le_one Q, sq_nonneg ε]

/-- **Finite Frieze–Kannan weak hypergraph regularity**, cut discrepancy form. For every `ε > 0`,
there exists a vertex partition `P` of `V` into at most `2 ^ (r * ⌈1 / ε ^ 2⌉₊)` parts with
`H.cutDiscrepancy P ≤ ε * (Fintype.card V) ^ r`. -/
theorem frieze_kannan_cutDiscrepancy (H : UniformHypergraph r V) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset V), #P.parts ≤ 2 ^ (r * ⌈1 / ε ^ 2⌉₊) ∧
      H.cutDiscrepancy P ≤ ε * (Fintype.card V : ℝ) ^ r := by
  obtain ⟨P, -, hcard, hP⟩ := H.frieze_kannan_refining ⊤ hε
  refine ⟨P, hcard.trans ?_, hP⟩
  grw [card_le_one.2 (parts_top_subsingleton _), mul_one]

/-- **Finite Frieze–Kannan weak hypergraph regularity.** For every `ε > 0`, there exists a vertex
partition `P` of `V` into at most `2 ^ (r * ⌈1 / ε ^ 2⌉₊)` parts such that on every `r`-box
`A : Fin r → Finset V`, `#(H.boxEdges A)` is within `ε * (Fintype.card V) ^ r` of its stepped box
prediction `H.steppedBoxCount P A`. -/
theorem frieze_kannan (H : UniformHypergraph r V) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset V), #P.parts ≤ 2 ^ (r * ⌈1 / ε ^ 2⌉₊) ∧
      ∀ A : Fin r → Finset V,
        |(#(H.boxEdges A) : ℝ) - H.steppedBoxCount P A| ≤ ε * (Fintype.card V : ℝ) ^ r := by
  obtain ⟨P, hcard, hP⟩ := H.frieze_kannan_cutDiscrepancy hε
  exact ⟨P, hcard, cutDiscrepancy_le_iff.1 hP⟩

end SteppedBoxCount

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- On `Fin 3`, the indiscrete partition `⊤` of the complete `3`-uniform hypergraph `K₃⁽³⁾` has cut
discrepancy at least `7 / 9`, witnessed by the singleton box `({0}, {1}, {2})`. -/
theorem seven_ninths_le_cutDiscrepancy_complete_fin3_top :
    (7 / 9 : ℝ) ≤ (complete 3 (Fin 3)).cutDiscrepancy ⊤ := by
  let A : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]
  have hle := (complete 3 (Fin 3)).abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy ⊤ A
  have hbox : (complete 3 (Fin 3)).boxEdges A = {id} := by
    ext x
    rw [mem_boxEdges, mem_singleton]
    refine ⟨fun ⟨hx, _⟩ ↦ ?_, ?_⟩
    · funext i
      fin_cases i
      · exact mem_singleton.1 (hx 0)
      · exact mem_singleton.1 (hx 1)
      · exact mem_singleton.1 (hx 2)
    · rintro rfl
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [A]
      · rw [image_id, mem_edges_complete, card_univ, Fintype.card_fin]
  have hstep : (complete 3 (Fin 3)).steppedBoxCount ⊤ A = 2 / 9 := by
    have huniv : #((complete 3 (Fin 3)).boxEdges fun _ ↦ univ) = 6 := by
      rw [card_boxEdges_univ_aux, card_edges_complete, Fintype.card_fin]
      decide
    rw [steppedBoxCount_top, boxDensity_def, huniv]
    simp only [A, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, card_singleton, card_univ, Fintype.card_fin]
    norm_num
  rw [hbox, card_singleton, hstep] at hle
  norm_num at hle ⊢
  exact hle

/-- On `Fin 3`, the singleton partition `⊥` has strictly smaller cut discrepancy than the
indiscrete partition `⊤` for the complete `3`-uniform hypergraph `K₃⁽³⁾`. -/
theorem cutDiscrepancy_complete_fin3_bot_lt_top :
    (complete 3 (Fin 3)).cutDiscrepancy ⊥ < (complete 3 (Fin 3)).cutDiscrepancy ⊤ := by
  calc (complete 3 (Fin 3)).cutDiscrepancy ⊥ = 0 := cutDiscrepancy_bot (complete 3 (Fin 3))
    _ < 7 / 9 := by norm_num
    _ ≤ (complete 3 (Fin 3)).cutDiscrepancy ⊤ := seven_ninths_le_cutDiscrepancy_complete_fin3_top

/-- On any finite nontrivial vertex type `V`, the complete `2`-uniform hypergraph `complete 2 V`
has strictly positive cut discrepancy at the indiscrete partition `⊤`. -/
theorem cutDiscrepancy_complete_two_top_pos_of_nontrivial
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    0 < (complete 2 V).cutDiscrepancy ⊤ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let A : Fin 2 → Finset V := ![{u}, {u}]
  have hle := (complete 2 V).abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy ⊤ A
  have hbox : (complete 2 V).boxEdges A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxA, hxe⟩ := mem_boxEdges.1 hx
    have hx0 : x 0 = u := mem_singleton.1 (hxA 0)
    have hx1 : x 1 = u := mem_singleton.1 (hxA 1)
    have himg : univ.image x = {u} := by
      ext w
      simp [Fin.exists_fin_two, hx0, hx1, eq_comm]
    rw [himg, mem_edges_complete, card_singleton] at hxe
    omega
  have hd_pos : 0 < ((complete 2 V).boxDensity fun _ ↦ univ : ℝ) := by
    have hmem : ![u, v] ∈ (complete 2 V).boxEdges fun _ ↦ univ := by
      rw [mem_boxEdges]
      refine ⟨fun _ ↦ mem_univ _, ?_⟩
      have himg : univ.image ![u, v] = {u, v} := by
        ext w
        simp [Fin.exists_fin_two, eq_comm]
      rw [himg, mem_edges_complete, card_pair huv]
    have hcard : 0 < #((complete 2 V).boxEdges fun _ ↦ univ) := card_pos.2 ⟨![u, v], hmem⟩
    have hV : 0 < #(univ : Finset V) := card_pos.2 ⟨u, mem_univ u⟩
    rw [boxDensity_def]
    push_cast
    positivity
  have hstep : (complete 2 V).steppedBoxCount ⊤ A =
      ((complete 2 V).boxDensity fun _ ↦ univ : ℝ) := by
    rw [steppedBoxCount_top]
    simp [A, Fin.prod_univ_two]
  rw [hbox, card_empty, Nat.cast_zero, zero_sub, abs_neg, hstep, abs_of_pos hd_pos] at hle
  exact hd_pos.trans_le hle

/-- On any finite nontrivial vertex type `V`, the singleton partition `⊥` has strictly smaller cut
discrepancy than `⊤` on `complete 2 V`, witnessing both zero (`⊥`) and positive (`⊤`) cut
discrepancy on `[Nontrivial V]`. -/
theorem cutDiscrepancy_complete_two_bot_lt_top_of_nontrivial
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    (complete 2 V).cutDiscrepancy ⊥ < (complete 2 V).cutDiscrepancy ⊤ := by
  rw [cutDiscrepancy_bot]
  exact cutDiscrepancy_complete_two_top_pos_of_nontrivial

end Witnesses

end UniformHypergraph

/-! ### Comparison with Simple Graphs (`r = 2`) -/

section SimpleGraph

open UniformHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma card_boxEdges_toUniformHypergraph_aux (A : Fin 2 → Finset V) :
    #(G.toUniformHypergraph.boxEdges A) = #(G.interedges (A 0) (A 1)) := by
  refine card_equiv (piFinTwoEquiv fun _ ↦ V) fun x ↦ ?_
  have himage : univ.image x = {x 0, x 1} := by
    ext v
    simp [Fin.exists_fin_two, eq_comm]
  simp [himage, Fin.forall_fin_two, SimpleGraph.mem_interedges_iff, and_assoc]

/-- **Comparison with graphs.** For a simple graph `G` viewed as a `2`-uniform hypergraph, the
stepped box prediction on `![A₀, A₁]` coincides with `G.steppedCount P A₀ A₁`. -/
@[simp, grind =]
theorem _root_.SimpleGraph.steppedBoxCount_toUniformHypergraph
    (P : Finpartition (univ : Finset V)) (A₀ A₁ : Finset V) :
    G.toUniformHypergraph.steppedBoxCount P ![A₀, A₁] = G.steppedCount P A₀ A₁ := by
  rw [steppedBoxCount_eq_sum_part, G.steppedCount_eq_sum_edgeDensity_part, ← sum_product']
  refine sum_equiv (piFinTwoEquiv fun _ ↦ V) (fun x ↦ ?_) fun x _ ↦ ?_
  · simp [Fin.forall_fin_two]
  · simp

/-- **Comparison with graphs.** For a simple graph `G` viewed as a `2`-uniform hypergraph, the
hypergraph cut discrepancy coincides with `G.cutDiscrepancy P`. -/
@[simp, grind =]
theorem _root_.SimpleGraph.cutDiscrepancy_toUniformHypergraph
    (P : Finpartition (univ : Finset V)) :
    G.toUniformHypergraph.cutDiscrepancy P = G.cutDiscrepancy P := by
  refine le_antisymm ?_ ?_
  · refine cutDiscrepancy_le_iff.2 fun A ↦ ?_
    have hA : A = ![A 0, A 1] := by
      ext i
      fin_cases i <;> rfl
    rw [card_boxEdges_toUniformHypergraph_aux G A, hA,
      G.steppedBoxCount_toUniformHypergraph P (A 0) (A 1)]
    simpa using G.abs_card_interedges_sub_steppedCount_le_cutDiscrepancy P (A 0) (A 1)
  · refine G.cutDiscrepancy_le_iff.2 fun A₀ A₁ ↦ ?_
    have h := G.toUniformHypergraph.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy P
      ![A₀, A₁]
    rw [card_boxEdges_toUniformHypergraph_aux G ![A₀, A₁],
      G.steppedBoxCount_toUniformHypergraph P A₀ A₁] at h
    simpa using h

end SimpleGraph

end TauCeti
