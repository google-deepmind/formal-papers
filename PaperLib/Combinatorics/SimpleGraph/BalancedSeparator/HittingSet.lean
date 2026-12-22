module

public import PaperLib.Combinatorics.Network.LayeredFlow
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Connected Hitting Sets via Average Shortest-Path Transport and Layered Flows

This module develops the subset-averaged transport bound and connected hitting-set dichotomy on
finite connected simple graphs:

1. **Uniform target weight vectors**: `SimpleGraph.uniformSetWeight` and
   `SimpleGraph.subsetAvgWeight` define the uniform distribution $a_i$ on each target set $A_i$
   and the subset averages $a_S$ over subsets $S \subseteq \mathrm{Fin}\, h$.
2. **Average shortest-path transport bound**: `SimpleGraph.average_graphTransportDist_le`
   bounds the average transport distance $\binom{h}{q}^{-1} \sum_{|S|=q} D_H(a_{S^c}, a_S)$
   under vertex expansion `SimpleGraph.HasVertexExpansion`.
3. **Layered transport flow, conservation, and path decomposition**:
   `SimpleGraph.hittingNodeWeight`, `SimpleGraph.hittingEdgeWeight`, and
   `SimpleGraph.hittingLayeredFlow` build the depth-$(h - 1)$ layered flow on
   `Finset (Fin h) × V`, establish outgoing and incoming flow balance
   (`SimpleGraph.hittingLayeredFlow_outgoing_eq`, `SimpleGraph.hittingLayeredFlow_incoming_eq`,
   `SimpleGraph.isLayeredFlow_hittingLayeredFlow`,
   `SimpleGraph.layeredFlowTotal_hittingLayeredFlow_eq_one`), and deduce its positive-weight
   path decomposition (`SimpleGraph.hittingLayeredFlow_path_decomposition`).
4. **Connected hitting-set dichotomy**: `SimpleGraph.exists_low_expansion_or_connected_hitting_set`
   (and its `[Finite V]` `Nat.card` form
   `SimpleGraph.exists_low_expansion_or_connected_hitting_set_natCard`) proves that every connected
   finite graph $H$ with $h \ge 3$ target sets of size at least $|V| / h$ either admits a small
   low-expansion subset $W$ or a connected hitting set $T$ of size at most $11 h \ell$.
5. **Non-vacuity witnesses**: explicit witnesses on $K_3$ and the path graph $P_4$ exercising
   both branches of the dichotomy.

## Main declarations

- `SimpleGraph.uniformSetWeight`, `SimpleGraph.uniformSetWeight_def`,
  `SimpleGraph.uniformSetWeight_of_mem`, `SimpleGraph.uniformSetWeight_of_notMem`,
  `SimpleGraph.uniformSetWeight_nonneg`, `SimpleGraph.uniformSetWeight_pos_iff`,
  `SimpleGraph.isWeightVec_uniformSetWeight`, `SimpleGraph.sum_uniformSetWeight_sq`.
- `SimpleGraph.subsetAvgWeight`, `SimpleGraph.subsetAvgWeight_def`,
  `SimpleGraph.subsetAvgWeight_nonneg`, `SimpleGraph.subsetAvgWeight_singleton`,
  `SimpleGraph.isWeightVec_subsetAvgWeight`.
- `SimpleGraph.average_graphTransportDist_le`.
- `SimpleGraph.hittingNodeWeight`, `SimpleGraph.hittingNodeWeight_def`,
  `SimpleGraph.hittingEdgeWeight`, `SimpleGraph.hittingEdgeWeight_def`,
  `SimpleGraph.hittingLayeredFlow`, `SimpleGraph.hittingLayeredFlow_def`,
  `SimpleGraph.hittingLayeredFlow_outgoing_eq`, `SimpleGraph.hittingLayeredFlow_incoming_eq`,
  `SimpleGraph.isLayeredFlow_hittingLayeredFlow`,
  `SimpleGraph.layeredFlowTotal_hittingLayeredFlow_eq_one`,
  `SimpleGraph.hittingLayeredFlow_path_decomposition`.
- `SimpleGraph.sum_inv_sqrt_mul_sub_le_four`, `SimpleGraph.one_add_four_mul_sqrt_six_lt_eleven`.
- `SimpleGraph.exists_low_expansion_or_connected_hitting_set`,
  `SimpleGraph.exists_low_expansion_or_connected_hitting_set_natCard`.
- `SimpleGraph.exists_connected_hitting_set_top_finThree`,
  `SimpleGraph.exists_low_expansion_path_finFour`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Uniform Target Weight Vectors -/

section TargetWeights

variable {V : Type*}

/-- The uniform weight vector supported on a subset `A` of `V`, assigning weight `1 / |A|` to
vertices in `A` and `0` outside `A`. -/
noncomputable def uniformSetWeight (A : Set V) (x : V) : ℝ :=
  @ite ℝ (x ∈ A) (Classical.propDecidable _) (1 / (A.ncard : ℝ)) 0

/-- Definitional equation for `SimpleGraph.uniformSetWeight`. -/
theorem uniformSetWeight_def (A : Set V) (x : V) :
    uniformSetWeight A x = @ite ℝ (x ∈ A) (Classical.propDecidable _) (1 / (A.ncard : ℝ)) 0 :=
  rfl

@[simp, grind =]
theorem uniformSetWeight_of_mem {A : Set V} {x : V} (hx : x ∈ A) :
    uniformSetWeight A x = 1 / (A.ncard : ℝ) := by
  simp only [uniformSetWeight_def, hx, ↓reduceIte]

@[simp, grind =]
theorem uniformSetWeight_of_notMem {A : Set V} {x : V} (hx : x ∉ A) :
    uniformSetWeight A x = 0 := by
  simp only [uniformSetWeight_def, hx, ↓reduceIte]

/-- Nonnegativity of `SimpleGraph.uniformSetWeight`. -/
theorem uniformSetWeight_nonneg (A : Set V) (x : V) : 0 ≤ uniformSetWeight A x := by
  rw [uniformSetWeight_def]
  split_ifs <;> positivity

@[simp, grind =]
theorem uniformSetWeight_pos_iff [Finite V] {A : Set V} {x : V} :
    0 < uniformSetWeight A x ↔ x ∈ A := by
  by_cases hx : x ∈ A
  · rw [uniformSetWeight_of_mem hx]
    have hpos : 0 < A.ncard := (Set.ncard_pos (Set.toFinite A)).2 ⟨x, hx⟩
    exact ⟨fun _ ↦ hx, fun _ ↦ by positivity⟩
  · rw [uniformSetWeight_of_notMem hx]
    simp [hx]

/-- The uniform weight vector on any nonempty subset of a finite type is a weight vector. -/
theorem isWeightVec_uniformSetWeight [Fintype V] {A : Set V} (hA : A.Nonempty) :
    MeasureTheory.IsWeightVec (uniformSetWeight A) := by
  classical
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨uniformSetWeight_nonneg A, ?_⟩
  have hpos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite A)).2 hA)
  have hcard : (Finset.univ.filter fun x : V ↦ x ∈ A).card = A.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  calc ∑ x : V, uniformSetWeight A x
      = ∑ x : V, if x ∈ A then (1 / (A.ncard : ℝ)) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
    _ = ((Finset.univ.filter fun x : V ↦ x ∈ A).card : ℝ) * (1 / (A.ncard : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard]; field_simp [hpos.ne']

/-- The sum of squares of `SimpleGraph.uniformSetWeight A` over `V` equals `1 / |A|` when `A`
is nonempty. -/
theorem sum_uniformSetWeight_sq [Fintype V] {A : Set V} (hA : A.Nonempty) :
    ∑ x : V, (uniformSetWeight A x) ^ 2 = 1 / (A.ncard : ℝ) := by
  classical
  have hpos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.2 ((Set.ncard_pos (Set.toFinite A)).2 hA)
  have hcard : (Finset.univ.filter fun x : V ↦ x ∈ A).card = A.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  calc ∑ x : V, (uniformSetWeight A x) ^ 2
      = ∑ x : V, if x ∈ A then (1 / (A.ncard : ℝ)) ^ 2 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
    _ = ((Finset.univ.filter fun x : V ↦ x ∈ A).card : ℝ) * (1 / (A.ncard : ℝ)) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = 1 / (A.ncard : ℝ) := by rw [hcard]; field_simp [hpos.ne']

/-- The average `a_S(x) = (∑ i ∈ S, uniformSetWeight (A i) x) / |S|` of the uniform target
weight vectors over a finset `S` of indices in `Fin h`. -/
noncomputable def subsetAvgWeight {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) : ℝ :=
  (∑ i ∈ S, uniformSetWeight (A i) x) / (S.card : ℝ)

/-- Definitional equation for `SimpleGraph.subsetAvgWeight`. -/
theorem subsetAvgWeight_def {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) :
    subsetAvgWeight A S x = (∑ i ∈ S, uniformSetWeight (A i) x) / (S.card : ℝ) :=
  rfl

/-- Nonnegativity of `SimpleGraph.subsetAvgWeight`. -/
theorem subsetAvgWeight_nonneg {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) :
    0 ≤ subsetAvgWeight A S x :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ uniformSetWeight_nonneg (A i) x) (Nat.cast_nonneg _)

@[simp, grind =]
theorem subsetAvgWeight_singleton {h : ℕ} (A : Fin h → Set V) (i : Fin h) (x : V) :
    subsetAvgWeight A {i} x = uniformSetWeight (A i) x := by
  simp [subsetAvgWeight_def]

/-- The subset average `SimpleGraph.subsetAvgWeight A S` is a weight vector whenever `S` is
nonempty and every `A i` for `i ∈ S` is nonempty. -/
theorem isWeightVec_subsetAvgWeight [Fintype V] {h : ℕ} {A : Fin h → Set V} {S : Finset (Fin h)}
    (hS : S.Nonempty) (hA : ∀ i ∈ S, (A i).Nonempty) :
    MeasureTheory.IsWeightVec (subsetAvgWeight A S) := by
  rw [MeasureTheory.isWeightVec_iff]
  refine ⟨subsetAvgWeight_nonneg A S, ?_⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hS)
  calc ∑ x : V, subsetAvgWeight A S x
      = (∑ i ∈ S, ∑ x : V, uniformSetWeight (A i) x) / (S.card : ℝ) := by
        simp only [subsetAvgWeight_def, Finset.sum_div]; rw [Finset.sum_comm]
    _ = (∑ _i ∈ S, (1 : ℝ)) / (S.card : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun i hi ↦
          (isWeightVec_uniformSetWeight (hA i hi)).sum_eq_one
    _ = 1 := by simp [hSpos.ne']

end TargetWeights

/-! ### 2. Average Shortest-Path Transport Bound -/

section AverageTransport

private lemma card_filter_card_eq (h q : ℕ) :
    ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q).card = Nat.choose h q := by
  have heq : ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q) =
      Finset.powersetCard q (Finset.univ : Finset (Fin h)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_card_eq_subset {h q : ℕ} (t : Finset (Fin h)) (ht : t.card ≤ q) :
    ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ t ⊆ S).card =
      Nat.choose (h - t.card) (q - t.card) := by
  have hbij :
      ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ t ⊆ S).card =
        (Finset.powersetCard (q - t.card) tᶜ).card := by
    refine Finset.card_bij (fun S _ ↦ S \ t) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun x hx ↦ Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint U t :=
        Finset.disjoint_left.2 fun x hxU ↦ Finset.mem_compl.1 (hU.1 hxU)
      refine ⟨U ∪ t, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hU.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private lemma card_filter_card_eq_mem {h q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ h) (i : Fin h) :
    (((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ i ∈ S).card : ℝ) =
      (q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ) := by
  have hcard :
      ((Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q ∧ i ∈ S).card =
        Nat.choose (h - 1) (q - 1) := by
    have h := card_filter_card_eq_subset (q := q) ({i} : Finset (Fin h)) (by simpa using hq1)
    simpa [Finset.singleton_subset_iff] using h
  have hmulN : h * Nat.choose (h - 1) (q - 1) = q * Nat.choose h q := by
    have hsucc := Nat.add_one_mul_choose_eq (h - 1) (q - 1)
    have h1 : h - 1 + 1 = h := by omega
    have h2 : q - 1 + 1 = q := by omega
    rw [h1, h2] at hsucc; linarith
  have hmulR : (h : ℝ) * (Nat.choose (h - 1) (q - 1) : ℝ) = (q : ℝ) * (Nat.choose h q : ℝ) := by
    exact_mod_cast hmulN
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hcard]; field_simp [hh0]; linarith

private lemma card_filter_card_eq_mem_mem {h q : ℕ} (hh : 3 ≤ h) (hq1 : 1 ≤ q) (hq2 : q ≤ h)
    {i j : Fin h} (hij : i ≠ j) :
    (((Finset.univ : Finset (Finset (Fin h))).filter
        fun S ↦ S.card = q ∧ i ∈ S ∧ j ∈ S).card : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) - 1)) * (Nat.choose h q : ℝ) := by
  by_cases hqeq : q = 1
  · subst hqeq
    have hemp : ((Finset.univ : Finset (Finset (Fin h))).filter
        fun S ↦ S.card = 1 ∧ i ∈ S ∧ j ∈ S) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun S _ hS ↦ ?_
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS.1
      exact hij ((Finset.mem_singleton.1 hS.2.1).trans (Finset.mem_singleton.1 hS.2.2).symm)
    rw [hemp, Finset.card_empty]; norm_num
  · have hpair : ({i, j} : Finset (Fin h)).card = 2 := Finset.card_pair hij
    have hcard :
        ((Finset.univ : Finset (Finset (Fin h))).filter
            fun S ↦ S.card = q ∧ i ∈ S ∧ j ∈ S).card =
          Nat.choose (h - 2) (q - 2) := by
      have h := card_filter_card_eq_subset (q := q) ({i, j} : Finset (Fin h)) (by omega)
      rw [hpair] at h
      simpa [Finset.insert_subset_iff] using h
    have hmul1 : h * Nat.choose (h - 1) (q - 1) = q * Nat.choose h q := by
      have hsucc := Nat.add_one_mul_choose_eq (h - 1) (q - 1)
      have h1 : h - 1 + 1 = h := by omega
      have h2 : q - 1 + 1 = q := by omega
      rw [h1, h2] at hsucc; linarith
    have hmul2 : (h - 1) * Nat.choose (h - 2) (q - 2) = (q - 1) * Nat.choose (h - 1) (q - 1) := by
      have hsucc := Nat.add_one_mul_choose_eq (h - 2) (q - 2)
      have h1 : h - 2 + 1 = h - 1 := by omega
      have h2 : q - 2 + 1 = q - 1 := by omega
      rw [h1, h2] at hsucc; linarith
    have hmulN : h * (h - 1) * Nat.choose (h - 2) (q - 2) = q * (q - 1) * Nat.choose h q := by
      calc h * (h - 1) * Nat.choose (h - 2) (q - 2)
          = h * ((h - 1) * Nat.choose (h - 2) (q - 2)) := by ring
        _ = (q - 1) * (h * Nat.choose (h - 1) (q - 1)) := by rw [hmul2]; ring
        _ = q * (q - 1) * Nat.choose h q := by rw [hmul1]; ring
    have hmulR : (h : ℝ) * ((h : ℝ) - 1) * (Nat.choose (h - 2) (q - 2) : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) * (Nat.choose h q : ℝ) := by
      have hc : ((h * (h - 1) * Nat.choose (h - 2) (q - 2) : ℕ) : ℝ) =
          ((q * (q - 1) * Nat.choose h q : ℕ) : ℝ) := by exact_mod_cast hmulN
      simp only [Nat.cast_mul] at hc
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub (by omega : 1 ≤ q)] at hc
      simpa using hc
    have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hh1 : (h : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    rw [hcard]; field_simp [hh0, hh1]; linarith

private lemma subset_sum_sq_average {V : Type*} [Fintype V] {h q : ℕ} (hh : 3 ≤ h)
    (hq1 : 1 ≤ q) (hq2 : q ≤ h - 1) (b : Fin h → V → ℝ) (hb : ∀ x : V, ∑ i : Fin h, b i x = 0) :
    (1 / (Nat.choose h q : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
        ∑ x : V, (∑ i ∈ S, b i x) ^ 2 =
      ((q : ℝ) * ((h : ℝ) - (q : ℝ)) / ((h : ℝ) * ((h : ℝ) - 1))) *
        ∑ i : Fin h, ∑ x : V, (b i x) ^ 2 := by
  let Ω : Finset (Finset (Fin h)) :=
    (Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q
  have hcho_pos : (0 : ℝ) < (Nat.choose h q : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hsq_split : ∀ (S : Finset (Fin h)) (x : V),
      (∑ i ∈ S, b i x) ^ 2 =
        (∑ i ∈ S, (b i x) ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, b i x * b j x := fun S x ↦ by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase S (fun j ↦ b j x) hi, mul_add, sq, Finset.mul_sum]
  have hoff_diag : ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i,
      ∑ x : V, b i x * b j x = -(∑ i : Fin h, ∑ x : V, (b i x) ^ 2) := by
    have h0 : ∑ x : V, (∑ i : Fin h, b i x) ^ 2 = 0 := by simp [hb]
    simp_rw [hsq_split Finset.univ, Finset.sum_add_distrib] at h0
    rw [Finset.sum_comm (f := fun x i ↦ (b i x) ^ 2),
      Finset.sum_comm (f := fun x i ↦ ∑ j ∈ Finset.univ.erase i, b i x * b j x)] at h0
    have hswap : ∑ i : Fin h, ∑ x : V, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i, b i x * b j x =
        ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i, ∑ x : V, b i x * b j x :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    linarith
  have hdiag_sum :
      ∑ S ∈ Ω, ∑ i ∈ S, ∑ x : V, (b i x) ^ 2 =
        ((q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ)) * ∑ i : Fin h, ∑ x : V, (b i x) ^ 2 := by
    calc ∑ S ∈ Ω, ∑ i ∈ S, ∑ x : V, (b i x) ^ 2
        = ∑ i : Fin h, ∑ S ∈ Ω, if i ∈ S then ∑ x : V, (b i x) ^ 2 else 0 := by
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun S _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin h, ((q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ)) * ∑ x : V, (b i x) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            show Ω.filter (fun S ↦ i ∈ S) = Finset.univ.filter (fun S ↦ S.card = q ∧ i ∈ S) by
              ext S; simp [Ω],
            card_filter_card_eq_mem hq1 (by omega) i]
      _ = ((q : ℝ) / (h : ℝ) * (Nat.choose h q : ℝ)) * ∑ i : Fin h, ∑ x : V, (b i x) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  have hoff_sum :
      ∑ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x =
        ((q : ℝ) * ((q : ℝ) - 1) / ((h : ℝ) * ((h : ℝ) - 1)) * (Nat.choose h q : ℝ)) *
          ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i,
            ∑ x : V, b i x * b j x := by
    have hstep1 :
        ∑ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x =
          ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i, ∑ S ∈ Ω,
            if i ∈ S ∧ j ∈ S then ∑ x : V, b i x * b j x else 0 := by
      have hinner : ∀ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x =
          ∑ i : Fin h, ∑ j ∈ (Finset.univ : Finset (Fin h)).erase i,
            if i ∈ S ∧ j ∈ S then ∑ x : V, b i x * b j x else 0 := fun S _ ↦ by
        rw [← Finset.univ_inter S, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp [hi, and_comm]
        · simp [hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show Ω.filter (fun S ↦ i ∈ S ∧ j ∈ S) =
        Finset.univ.filter (fun S ↦ S.card = q ∧ i ∈ S ∧ j ∈ S) by ext S; simp [Ω],
      card_filter_card_eq_mem_mem hh hq1 (by omega) (Finset.mem_erase.1 hj).1.symm]
  have htotal :
      ∑ S ∈ Ω, ∑ x : V, (∑ i ∈ S, b i x) ^ 2 =
        (∑ S ∈ Ω, ∑ i ∈ S, ∑ x : V, (b i x) ^ 2) +
          ∑ S ∈ Ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ x : V, b i x * b j x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp_rw [hsq_split S, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [htotal, hdiag_sum, hoff_sum, hoff_diag]
  field_simp [hcho_pos.ne', hh_pos.ne', hh1_pos.ne']
  ring

private lemma centered_target_sum_sq_le {V : Type*} [Fintype V] [Nonempty V] {h : ℕ} (hh : 3 ≤ h)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Fintype.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) :
    let barA : V → ℝ := fun x ↦ (∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)
    (∀ x : V, ∑ i : Fin h, (uniformSetWeight (A i) x - barA x) = 0) ∧
    ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x - barA x) ^ 2 ≤
      (h : ℝ) * ((h : ℝ) - 1) / (Fintype.card V : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hAne : ∀ i : Fin h, (A i).Nonempty := fun i ↦
    (Set.ncard_pos (Set.toFinite (A i))).1
      (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)))
  let barA : V → ℝ := fun x ↦ (∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change ∑ i : Fin h, uniformSetWeight (A i) x -
      (h : ℝ) * ((∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)) = 0
    field_simp [hhpos.ne']; ring
  · have hbarA_sum : ∑ x : V, barA x = 1 := by
      calc ∑ x : V, barA x
          = (∑ i : Fin h, ∑ x : V, uniformSetWeight (A i) x) / (h : ℝ) := by
            simp only [barA, Finset.sum_div]; rw [Finset.sum_comm]
        _ = (∑ _i : Fin h, (1 : ℝ)) / (h : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦
              (isWeightVec_uniformSetWeight (hAne i)).sum_eq_one
        _ = 1 := by simp [hhpos.ne']
    have hbarA_sq : 1 / (Fintype.card V : ℝ) ≤ ∑ x : V, (barA x) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ ↦ (1 : ℝ)) barA
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hbarA_sum] at hcs
      rw [div_le_iff₀ hNpos]; linarith
    have ha_sq_le : ∀ i : Fin h,
        ∑ x : V, (uniformSetWeight (A i) x) ^ 2 ≤ (h : ℝ) / (Fintype.card V : ℝ) := fun i ↦ by
      rw [sum_uniformSetWeight_sq (hAne i)]
      have hpos : (0 : ℝ) < ((A i).ncard : ℝ) := lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)
      rw [div_le_div_iff₀ hpos hNpos]
      have hmul := mul_le_mul_of_nonneg_left (hA i) hhpos.le
      rw [mul_div_cancel₀ _ hhpos.ne'] at hmul; linarith
    have hexp : ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x - barA x) ^ 2 =
        (∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x) ^ 2) -
          (h : ℝ) * ∑ x : V, (barA x) ^ 2 := by
      have hterm : ∀ i x, (uniformSetWeight (A i) x - barA x) ^ 2 =
          (uniformSetWeight (A i) x) ^ 2 - 2 * barA x * uniformSetWeight (A i) x + (barA x) ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hmid : ∑ i : Fin h, ∑ x : V, 2 * barA x * uniformSetWeight (A i) x =
          2 * (h : ℝ) * ∑ x : V, (barA x) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, show ∑ i : Fin h, uniformSetWeight (A i) x = (h : ℝ) * barA x by
          dsimp only [barA]; field_simp [hhpos.ne']]
        ring
      rw [hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_a : ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x) ^ 2 ≤
        (h : ℝ) * ((h : ℝ) / (Fintype.card V : ℝ)) := by
      calc ∑ i : Fin h, ∑ x : V, (uniformSetWeight (A i) x) ^ 2
          ≤ ∑ _i : Fin h, ((h : ℝ) / (Fintype.card V : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ ha_sq_le i
        _ = (h : ℝ) * ((h : ℝ) / (Fintype.card V : ℝ)) := by simp
    have hsub_ge := mul_le_mul_of_nonneg_left hbarA_sq hhpos.le
    rw [hexp]; linarith [show (h : ℝ) * ((h : ℝ) / (Fintype.card V : ℝ)) -
      (h : ℝ) * (1 / (Fintype.card V : ℝ)) = (h : ℝ) * ((h : ℝ) - 1) / (Fintype.card V : ℝ) by
      ring]

/-- **Average shortest-path transport bound under vertex expansion.** Given a connected finite
graph `H` with `H.HasVertexExpansion ℓ` (`1 ≤ ℓ`) and `h ≥ 3` vertex subsets `A 0, ..., A (h - 1)`
each of size at least `|V| / h`, the average shortest-path transport distance
`H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S)` over all `q`-element subsets
`S` of `Fin h` (`1 ≤ q ≤ h - 1`) is at most `√6 * h * ℓ / √(q * (h - q))`. -/
theorem average_graphTransportDist_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {h : ℕ} (hh : 3 ≤ h) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hexp : H.HasVertexExpansion ℓ)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Fintype.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ))
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ h - 1) :
    (1 / (Nat.choose h q : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
        H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) ≤
      Real.sqrt 6 * (h : ℝ) * ℓ / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
  have : Nonempty V := hconn.nonempty
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hh1pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hhqpos : (0 : ℝ) < (h : ℝ) - (q : ℝ) := by
    have hcast : (q : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast hq2
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at hcast; linarith
  have hcho_pos : (0 : ℝ) < (Nat.choose h q : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hAne : ∀ i : Fin h, (A i).Nonempty := fun i ↦
    (Set.ncard_pos (Set.toFinite (A i))).1
      (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)))
  let barA : V → ℝ := fun x ↦ (∑ i : Fin h, uniformSetWeight (A i) x) / (h : ℝ)
  let b : Fin h → V → ℝ := fun i x ↦ uniformSetWeight (A i) x - barA x
  obtain ⟨hb_sum, hcentered⟩ := centered_target_sum_sq_le hh A hA
  let Ω : Finset (Finset (Fin h)) :=
    (Finset.univ : Finset (Finset (Fin h))).filter fun S ↦ S.card = q
  have hdiff_id : ∀ S ∈ Ω, ∀ x : V,
      subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x =
        -((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) * ∑ i ∈ S, b i x := fun S hS x ↦ by
    have hScard : S.card = q := (Finset.mem_filter.1 hS).2
    have hSccardR : ((Sᶜ).card : ℝ) = (h : ℝ) - (q : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, hScard, Nat.cast_sub (by omega : q ≤ h)]
    have hSsum : ∑ i ∈ S, uniformSetWeight (A i) x = (∑ i ∈ S, b i x) + (q : ℝ) * barA x := by
      rw [Finset.sum_congr rfl fun i _ ↦ (sub_add_cancel (uniformSetWeight (A i) x) (barA x)).symm,
        Finset.sum_add_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
    have hScsum : ∑ i ∈ Sᶜ, uniformSetWeight (A i) x =
        -(∑ i ∈ S, b i x) + ((h : ℝ) - (q : ℝ)) * barA x := by
      have hcompl : ∑ i ∈ Sᶜ, b i x = -(∑ i ∈ S, b i x) := by
        have htot := Finset.sum_add_sum_compl S (fun i ↦ b i x)
        rw [hb_sum x] at htot; linarith
      rw [Finset.sum_congr rfl fun i _ ↦ (sub_add_cancel (uniformSetWeight (A i) x) (barA x)).symm,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hSccardR, hcompl]
    rw [subsetAvgWeight_def, subsetAvgWeight_def, hScard, hSccardR, hSsum, hScsum]
    field_simp [hqpos.ne', hhqpos.ne']; ring
  have hsq_avg :
      (1 / (Nat.choose h q : ℝ)) *
        ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2 ≤
        (h : ℝ) ^ 2 / ((Fintype.card V : ℝ) * (q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
    have hrew : ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2 =
        ((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) ^ 2 *
          ∑ S ∈ Ω, ∑ x : V, (∑ i ∈ S, b i x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hdiff_id S hS x]; ring
    rw [hrew, ← mul_assoc, mul_comm (1 / (Nat.choose h q : ℝ)), mul_assoc,
      subset_sum_sq_average hh hq1 hq2 b hb_sum]
    calc ((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) ^ 2 *
            (((q : ℝ) * ((h : ℝ) - (q : ℝ)) / ((h : ℝ) * ((h : ℝ) - 1))) *
              ∑ i : Fin h, ∑ x : V, (b i x) ^ 2)
        ≤ ((h : ℝ) / ((q : ℝ) * ((h : ℝ) - (q : ℝ)))) ^ 2 *
            (((q : ℝ) * ((h : ℝ) - (q : ℝ)) / ((h : ℝ) * ((h : ℝ) - 1))) *
              ((h : ℝ) * ((h : ℝ) - 1) / (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcentered (by positivity))
            (by positivity)
      _ = (h : ℝ) ^ 2 / ((Fintype.card V : ℝ) * (q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
          field_simp [hqpos.ne', hhqpos.ne', hhpos.ne', hh1pos.ne', hNpos.ne']
  have hpointwise : ∀ S ∈ Ω,
      H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) ≤
        Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) := fun S hS ↦ by
    have hScard : S.card = q := (Finset.mem_filter.1 hS).2
    exact H.graphTransportDist_le_of_hasVertexExpansion hconn hℓ hexp
      (isWeightVec_subsetAvgWeight
        (Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega))
        fun i _ ↦ hAne i)
      (isWeightVec_subsetAvgWeight (Finset.card_pos.1 (by omega)) fun i _ ↦ hAne i)
  have hcs_S :
      (1 / (Nat.choose h q : ℝ)) *
        ∑ S ∈ Ω, Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) ≤
        Real.sqrt ((1 / (Nat.choose h q : ℝ)) *
          ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ω (fun _ ↦ (1 : ℝ))
      (fun S ↦ Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [Finset.sum_congr rfl (fun S _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      card_filter_card_eq] at hcs
    refine Real.le_sqrt_of_sq_le ?_
    calc ((1 / (Nat.choose h q : ℝ)) *
            ∑ S ∈ Ω, Real.sqrt (∑ x : V,
              (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2)) ^ 2
        ≤ (1 / (Nat.choose h q : ℝ)) ^ 2 *
            ((Nat.choose h q : ℝ) *
              ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / (Nat.choose h q : ℝ)) *
            ∑ S ∈ Ω, ∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2 := by
          field_simp [hcho_pos.ne']
  calc (1 / (Nat.choose h q : ℝ)) *
          ∑ S ∈ Ω, H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S)
      ≤ Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          ((1 / (Nat.choose h q : ℝ)) *
            ∑ S ∈ Ω,
              Real.sqrt (∑ x : V, (subsetAvgWeight A Sᶜ x - subsetAvgWeight A S x) ^ 2)) := by
        have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpointwise)
          (by positivity : 0 ≤ 1 / (Nat.choose h q : ℝ))
        rw [← Finset.mul_sum] at h; linarith
    _ ≤ Real.sqrt (6 * (Fintype.card V : ℝ)) * ℓ *
          Real.sqrt ((h : ℝ) ^ 2 / ((Fintype.card V : ℝ) * (q : ℝ) * ((h : ℝ) - (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hcs_S.trans (Real.sqrt_le_sqrt hsq_avg)) (by positivity)
    _ = Real.sqrt 6 * (h : ℝ) * ℓ / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6),
          Real.sqrt_div (by positivity : (0 : ℝ) ≤ (h : ℝ) ^ 2),
          Real.sqrt_sq hhpos.le, mul_assoc (Fintype.card V : ℝ), Real.sqrt_mul hNpos.le]
        have hNrt : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
        have hqrt : Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≠ 0 :=
          (Real.sqrt_pos.2 (mul_pos hqpos hhqpos)).ne'
        field_simp [hNrt, hqrt]

end AverageTransport

/-! ### 3. Layered Transport Flow, Balance, and Path Decomposition -/

section LayeredTransportFlow

variable {V : Type*}

/-- Vertex weight `ω(S, x) = subsetAvgWeight A Sᶜ x / Nat.choose h |S|` in the layered transport
network. -/
noncomputable def hittingNodeWeight {h : ℕ} (A : Fin h → Set V)
    (S : Finset (Fin h)) (x : V) : ℝ :=
  subsetAvgWeight A Sᶜ x / (Nat.choose h S.card : ℝ)

/-- Definitional equation for `SimpleGraph.hittingNodeWeight`. -/
theorem hittingNodeWeight_def {h : ℕ} (A : Fin h → Set V) (S : Finset (Fin h)) (x : V) :
    hittingNodeWeight A S x = subsetAvgWeight A Sᶜ x / (Nat.choose h S.card : ℝ) :=
  rfl

/-- Edge weight `w_{S, i}(x, y)` in the layered transport network, defined as
`P S x y * uniformSetWeight (A i) y / (Nat.choose h |S| * ∑ j ∈ S, uniformSetWeight (A j) y)`
when `∑ j ∈ S, uniformSetWeight (A j) y > 0`, and `0` otherwise. -/
noncomputable def hittingEdgeWeight {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (S : Finset (Fin h)) (i : Fin h) (x y : V) : ℝ :=
  @ite ℝ (0 < ∑ j ∈ S, uniformSetWeight (A j) y) (Classical.propDecidable _)
    (P S x y * uniformSetWeight (A i) y /
      ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y))
    0

/-- Definitional equation for `SimpleGraph.hittingEdgeWeight`. -/
theorem hittingEdgeWeight_def {h : ℕ} (A : Fin h → Set V) (P : Finset (Fin h) → V → V → ℝ)
    (S : Finset (Fin h)) (i : Fin h) (x y : V) :
    hittingEdgeWeight A P S i x y =
      @ite ℝ (0 < ∑ j ∈ S, uniformSetWeight (A j) y) (Classical.propDecidable _)
        (P S x y * uniformSetWeight (A i) y /
          ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y))
        0 :=
  rfl

/-- The depth-`(h - 1)` layered flow on `Finset (Fin h) × V` constructed from target sets `A`
and coupling matrices `P`. At step `j : Fin (h - 1)`, an edge from `(S, x)` in layer
`q = h - 1 - j` to `(R, y)` in layer `q - 1` with `R ⊆ S` and `|R| + 1 = |S|` (so `S \ R = {i}`
for a unique `i ∈ S`) carries weight `hittingEdgeWeight A P S i x y`; all other pairs carry
weight `0`. -/
noncomputable def hittingLayeredFlow {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1))
    (u v : Finset (Fin h) × V) : ℝ :=
  @ite ℝ (u.1.card = h - 1 - j.val ∧ v.1 ⊆ u.1 ∧ v.1.card + 1 = u.1.card)
    (Classical.propDecidable _)
    (∑ i ∈ u.1 \ v.1, hittingEdgeWeight A P u.1 i u.2 v.2)
    0

/-- Definitional equation for `SimpleGraph.hittingLayeredFlow`. -/
theorem hittingLayeredFlow_def {h : ℕ} (A : Fin h → Set V) (P : Finset (Fin h) → V → V → ℝ)
    (j : Fin (h - 1)) (u v : Finset (Fin h) × V) :
    hittingLayeredFlow A P j u v =
      @ite ℝ (u.1.card = h - 1 - j.val ∧ v.1 ⊆ u.1 ∧ v.1.card + 1 = u.1.card)
        (Classical.propDecidable _)
        (∑ i ∈ u.1 \ v.1, hittingEdgeWeight A P u.1 i u.2 v.2)
        0 :=
  rfl

private lemma hittingLayeredFlow_erase {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1)) {S : Finset (Fin h)}
    (hS : S.card = h - 1 - j.val) {i : Fin h} (hi : i ∈ S) (x y : V) :
    hittingLayeredFlow A P j (S, x) (S.erase i, y) = hittingEdgeWeight A P S i x y := by
  have hcard : (S.erase i).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega
  have hsdiff : S \ S.erase i = {i} := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun hk ↦ by by_contra hne; exact hk.2 hne hk.1,
      fun hk ↦ by subst hk; exact ⟨hi, fun h _ ↦ h rfl⟩⟩
  have hc : S.card = h - 1 - j.val ∧ S.erase i ⊆ S ∧ (S.erase i).card + 1 = S.card :=
    ⟨hS, Finset.erase_subset i S, hcard⟩
  simp only [hittingLayeredFlow_def, hc, and_self, ↓reduceIte, hsdiff, Finset.sum_singleton]

private lemma sum_hittingEdgeWeight_index [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ} {S : Finset (Fin h)}
    (hP : MeasureTheory.IsDiscreteCoupling
      (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) (x y : V) :
    ∑ i ∈ S, hittingEdgeWeight A P S i x y = P S x y / (Nat.choose h S.card : ℝ) := by
  have hsum_nn : 0 ≤ ∑ j ∈ S, uniformSetWeight (A j) y :=
    Finset.sum_nonneg fun j _ ↦ uniformSetWeight_nonneg (A j) y
  by_cases hpos : 0 < ∑ j ∈ S, uniformSetWeight (A j) y
  · have hterm : ∀ i ∈ S, hittingEdgeWeight A P S i x y =
        (P S x y / ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y)) *
          uniformSetWeight (A i) y := fun i _ ↦ by
      simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcho_ne : (Nat.choose h S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by simpa using S.card_le_univ)).ne'
    field_simp [hcho_ne, hpos.ne']
  · have hzero : ∑ j ∈ S, uniformSetWeight (A j) y = 0 := le_antisymm (not_lt.1 hpos) hsum_nn
    have hP0 : P S x y = 0 := by
      have hcol : ∑ x' : V, P S x' y = 0 := by
        rw [hP.sum_fst y, subsetAvgWeight_def, hzero, zero_div]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hP.nonneg x' y).1 hcol x
        (Finset.mem_univ x)
    have hlhs : ∑ i ∈ S, hittingEdgeWeight A P S i x y = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]
    rw [hlhs, hP0, zero_div]

private lemma sum_hittingLayeredFlow_fst_eq [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    (j : Fin (h - 1)) {S : Finset (Fin h)} (hS : S.card = h - 1 - j.val) (x y : V) :
    ∑ R : Finset (Fin h), hittingLayeredFlow A P j (S, x) (R, y) =
      P S x y / (Nat.choose h S.card : ℝ) := by
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hScne : Sᶜ.Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega)
  let T : Finset (Finset (Fin h)) := Finset.univ.filter fun R ↦ R ⊆ S ∧ R.card + 1 = S.card
  have hfilt : ∑ R : Finset (Fin h), hittingLayeredFlow A P j (S, x) (R, y) =
      ∑ R ∈ T, hittingLayeredFlow A P j (S, x) (R, y) := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro R _ hRT
    have hnot : ¬ (S.card = h - 1 - j.val ∧ R ⊆ S ∧ R.card + 1 = S.card) :=
      fun ⟨_, h1, h2⟩ ↦ hRT (Finset.mem_filter.2 ⟨Finset.mem_univ R, h1, h2⟩)
    simp only [hittingLayeredFlow_def, hnot, ↓reduceIte]
  rw [hfilt, ← sum_hittingEdgeWeight_index (hP S hSne hScne) x y]
  symm
  refine Finset.sum_bij (fun i _ ↦ S.erase i) ?_ ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.erase_subset i S, ?_⟩
    rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.2 ⟨i, hi⟩; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    have hmem : i₁ ∈ S.erase i₂ := Finset.mem_erase.2 ⟨hne, hi₁⟩
    rw [← heq] at hmem; exact (Finset.mem_erase.1 hmem).1 rfl
  · intro R hR
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    have hsdiff_card : (S \ R).card = 1 := by rw [Finset.card_sdiff_of_subset hR.1]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hsdiff_card
    have hiS : i ∈ S := (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).1
    refine ⟨i, hiS, ?_⟩
    ext k; simp only [Finset.mem_erase]
    exact ⟨fun ⟨hkne, hkS⟩ ↦ by
      by_contra hkR; exact hkne (Finset.mem_singleton.1 (hi ▸ Finset.mem_sdiff.2 ⟨hkS, hkR⟩)),
      fun hkR ↦ ⟨fun hki ↦ (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).2 (hki ▸ hkR),
        hR.1 hkR⟩⟩
  · intro i hi; exact (hittingLayeredFlow_erase A P j hS hi x y).symm

private lemma sum_hittingEdgeWeight_fst [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ} {S : Finset (Fin h)} {i : Fin h}
    (hi : i ∈ S) (hP : MeasureTheory.IsDiscreteCoupling
      (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) (y : V) :
    ∑ x : V, hittingEdgeWeight A P S i x y =
      uniformSetWeight (A i) y / ((S.card : ℝ) * (Nat.choose h S.card : ℝ)) := by
  have hsum_nn : 0 ≤ ∑ j ∈ S, uniformSetWeight (A j) y :=
    Finset.sum_nonneg fun j _ ↦ uniformSetWeight_nonneg (A j) y
  by_cases hpos : 0 < ∑ j ∈ S, uniformSetWeight (A j) y
  · have hterm : ∀ x : V, hittingEdgeWeight A P S i x y =
        (uniformSetWeight (A i) y /
          ((Nat.choose h S.card : ℝ) * ∑ j ∈ S, uniformSetWeight (A j) y)) * P S x y := fun x ↦ by
      simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hP.sum_fst y, subsetAvgWeight_def]
    have hScard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne'
    have hcho_ne : (Nat.choose h S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by simpa using S.card_le_univ)).ne'
    field_simp [hScard_ne, hcho_ne, hpos.ne']
  · have hzero : ∑ j ∈ S, uniformSetWeight (A j) y = 0 := le_antisymm (not_lt.1 hpos) hsum_nn
    have hai0 : uniformSetWeight (A i) y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ uniformSetWeight_nonneg (A j) y).1 hzero i hi
    have hlhs : ∑ x : V, hittingEdgeWeight A P S i x y = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp only [hittingEdgeWeight_def, hpos, ↓reduceIte]
    rw [hlhs, hai0, zero_div]

private lemma hittingLayeredFlow_outgoing_eq_zero [Fintype V] {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1)) {S : Finset (Fin h)}
    (hS : S.card ≠ h - 1 - j.val) (x : V) :
    ∑ v : Finset (Fin h) × V, hittingLayeredFlow A P j (S, x) v = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    have hnot : ¬ (S.card = h - 1 - j.val ∧ v.1 ⊆ S ∧ v.1.card + 1 = S.card) :=
      fun hc ↦ hS hc.1
    simp only [hittingLayeredFlow_def, hnot, ↓reduceIte]

private lemma hittingLayeredFlow_incoming_eq_zero [Fintype V] {h : ℕ} (A : Fin h → Set V)
    (P : Finset (Fin h) → V → V → ℝ) (j : Fin (h - 1)) {R : Finset (Fin h)}
    (hR : R.card ≠ h - 2 - j.val) (y : V) :
    ∑ u : Finset (Fin h) × V, hittingLayeredFlow A P j u (R, y) = 0 :=
  Finset.sum_eq_zero fun u _ ↦ by
    have hj := j.isLt
    have hnot : ¬ (u.1.card = h - 1 - j.val ∧ R ⊆ u.1 ∧ R.card + 1 = u.1.card) :=
      fun ⟨hu1, _, hu3⟩ ↦ hR (by omega)
    simp only [hittingLayeredFlow_def, hnot, ↓reduceIte]

/-- **Outgoing flow balance** in the layered transport network: for every vertex `(S, x)` in
layer `q = h - 1 - j`, its total outgoing edge weight at step `j` equals
`hittingNodeWeight A S x`. -/
theorem hittingLayeredFlow_outgoing_eq [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    (j : Fin (h - 1)) {S : Finset (Fin h)} (hS : S.card = h - 1 - j.val) (x : V) :
    ∑ v : Finset (Fin h) × V, hittingLayeredFlow A P j (S, x) v =
      hittingNodeWeight A S x := by
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hScne : Sᶜ.Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega)
  rw [Fintype.sum_prod_type_right]
  calc ∑ y : V, ∑ R : Finset (Fin h), hittingLayeredFlow A P j (S, x) (R, y)
      = ∑ y : V, P S x y / (Nat.choose h S.card : ℝ) :=
        Finset.sum_congr rfl fun y _ ↦ sum_hittingLayeredFlow_fst_eq hP j hS x y
    _ = (∑ y : V, P S x y) / (Nat.choose h S.card : ℝ) := (Finset.sum_div _ _ _).symm
    _ = hittingNodeWeight A S x := by rw [(hP S hSne hScne).sum_snd x, hittingNodeWeight_def]

/-- **Incoming flow balance** in the layered transport network: for every vertex `(R, y)` in
layer `q - 1 = h - 2 - j`, its total incoming edge weight at step `j` equals
`hittingNodeWeight A R y`. -/
theorem hittingLayeredFlow_incoming_eq [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    (j : Fin (h - 1)) {R : Finset (Fin h)} (hR : R.card = h - 2 - j.val) (y : V) :
    ∑ u : Finset (Fin h) × V, hittingLayeredFlow A P j u (R, y) =
      hittingNodeWeight A R y := by
  let q : ℕ := h - 1 - j.val
  have hj := j.isLt
  have hq1 : 1 ≤ q := by omega
  have hqle : q ≤ h - 1 := by omega
  have hRcard : R.card = q - 1 := by omega
  rw [Fintype.sum_prod_type]
  let T : Finset (Finset (Fin h)) :=
    Finset.univ.filter fun S ↦ S.card = q ∧ R ⊆ S ∧ R.card + 1 = S.card
  have hfilt : ∑ S : Finset (Fin h), ∑ x : V, hittingLayeredFlow A P j (S, x) (R, y) =
      ∑ S ∈ T, ∑ x : V, hittingLayeredFlow A P j (S, x) (R, y) := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro S _ hST
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : ¬ (S.card = h - 1 - j.val ∧ R ⊆ S ∧ R.card + 1 = S.card) :=
      fun hc ↦ hST (Finset.mem_filter.2 ⟨Finset.mem_univ S, hc⟩)
    rw [hittingLayeredFlow_def]
    split_ifs with hc
    exacts [absurd hc hnot, rfl]
  have hbij : ∑ S ∈ T, ∑ x : V, hittingLayeredFlow A P j (S, x) (R, y) =
      ∑ i ∈ Rᶜ, ∑ x : V, hittingEdgeWeight A P (insert i R) i x y := by
    symm
    refine Finset.sum_bij (fun i _ ↦ insert i R) ?_ ?_ ?_ ?_
    · intro i hi
      have hiR : i ∉ R := Finset.mem_compl.1 hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Finset.subset_insert i R,
        Finset.card_insert_of_notMem hiR |>.symm⟩
      rw [Finset.card_insert_of_notMem hiR]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases Finset.mem_insert.1 (heq ▸ Finset.mem_insert_self i₁ R) with rfl | hmemR
      · rfl
      · exact absurd hmemR (Finset.mem_compl.1 hi₁)
    · intro S hS
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hsdiff_card : (S \ R).card = 1 := by rw [Finset.card_sdiff_of_subset hS.2.1]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hsdiff_card
      have hiS : i ∈ S := (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).1
      have hiR : i ∉ R := (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i)).2
      refine ⟨i, Finset.mem_compl.2 hiR, ?_⟩
      ext k; simp only [Finset.mem_insert]
      exact ⟨by rintro (rfl | hkR); exacts [hiS, hS.2.1 hkR], fun hkS ↦
        if hkR : k ∈ R then Or.inr hkR
        else Or.inl (Finset.mem_singleton.1 (hi ▸ Finset.mem_sdiff.2 ⟨hkS, hkR⟩))⟩
    · intro i hi
      have hiR : i ∉ R := Finset.mem_compl.1 hi
      have hcard : (insert i R).card = h - 1 - j.val := by
        rw [Finset.card_insert_of_notMem hiR]; omega
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simpa only [Finset.erase_insert hiR] using
        (hittingLayeredFlow_erase A P j hcard (Finset.mem_insert_self i R) x y).symm
  rw [hfilt, hbij]
  have hterm : ∀ i ∈ Rᶜ, ∑ x : V, hittingEdgeWeight A P (insert i R) i x y =
      uniformSetWeight (A i) y / ((q : ℝ) * (Nat.choose h q : ℝ)) := fun i hi ↦ by
    have hiR : i ∉ R := Finset.mem_compl.1 hi
    have hcard : (insert i R).card = q := by rw [Finset.card_insert_of_notMem hiR]; omega
    have hcne : (insert i R)ᶜ.Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
    rw [sum_hittingEdgeWeight_fst (Finset.mem_insert_self i R)
      (hP (insert i R) ⟨i, Finset.mem_insert_self i R⟩ hcne) y, hcard]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hRccard : (Rᶜ).card = h - (q - 1) := by rw [Finset.card_compl, Fintype.card_fin, hRcard]
  have hcho_idN : Nat.choose h q * q = Nat.choose h (q - 1) * (h - (q - 1)) := by
    have h := Nat.choose_succ_right_eq h (q - 1)
    have hqeq : q - 1 + 1 = q := by omega
    rwa [hqeq] at h
  have hcho_idR : (Nat.choose h q : ℝ) * (q : ℝ) =
      (Nat.choose h (q - 1) : ℝ) * ((Rᶜ).card : ℝ) := by
    rw [hRccard]; exact_mod_cast hcho_idN
  have hqpos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcho_q : (Nat.choose h q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hcho_q1 : (Nat.choose h (q - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hRccard_ne : ((Rᶜ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hittingNodeWeight_def, subsetAvgWeight_def, hRcard]
  field_simp [hqpos, hcho_q, hcho_q1, hRccard_ne]
  have hsym : (q : ℝ) * (Nat.choose h q : ℝ) = ((Rᶜ).card : ℝ) * (Nat.choose h (q - 1) : ℝ) := by
    linarith [mul_comm (Nat.choose h q : ℝ) (q : ℝ),
      mul_comm (Nat.choose h (q - 1) : ℝ) ((Rᶜ).card : ℝ)]
  calc (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * ((Rᶜ).card : ℝ) * (Nat.choose h (q - 1) : ℝ)
      = (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * (((Rᶜ).card : ℝ) * (Nat.choose h (q - 1) : ℝ)) := by
        ring
    _ = (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * ((q : ℝ) * (Nat.choose h q : ℝ)) := by rw [← hsym]
    _ = (∑ i ∈ Rᶜ, uniformSetWeight (A i) y) * (q : ℝ) * (Nat.choose h q : ℝ) := by ring

/-- The depth-`(h - 1)` layered edge-weight function `SimpleGraph.hittingLayeredFlow A P` is a
`Combinatorics.Network.IsLayeredFlow` whenever `P S` is a discrete coupling of
`subsetAvgWeight A Sᶜ` and `subsetAvgWeight A S` for every nonempty proper subset `S`. -/
theorem isLayeredFlow_hittingLayeredFlow [Fintype V] {h : ℕ} {A : Fin h → Set V}
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    Combinatorics.Network.IsLayeredFlow (hittingLayeredFlow A P) := by
  rw [Combinatorics.Network.isLayeredFlow_iff]
  refine ⟨fun j u v ↦ ?_, fun j hj v ↦ ?_⟩
  · rw [hittingLayeredFlow_def]
    split_ifs with hc
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [hittingEdgeWeight_def]
      split_ifs with hpos
      · have hSne : u.1.Nonempty := Finset.card_pos.1 (by omega)
        have hScne : u.1ᶜ.Nonempty := Finset.card_pos.1 (by
          rw [Finset.card_compl, Fintype.card_fin, hc.1]; omega)
        exact div_nonneg
          (mul_nonneg ((hP u.1 hSne hScne).nonneg u.2 v.2) (uniformSetWeight_nonneg (A i) v.2))
          (mul_nonneg (Nat.cast_nonneg _) hpos.le)
      · exact le_rfl
    · exact le_rfl
  · rcases v with ⟨R, y⟩
    have hsucc : (⟨j.val + 1, hj⟩ : Fin (h - 1)).val = j.val + 1 := rfl
    by_cases hR : R.card = h - 2 - j.val
    · rw [hittingLayeredFlow_incoming_eq hP j hR y,
        hittingLayeredFlow_outgoing_eq hP ⟨j.val + 1, hj⟩ (by rw [hsucc, hR]; omega) y]
    · rw [hittingLayeredFlow_incoming_eq_zero A P j hR y,
        hittingLayeredFlow_outgoing_eq_zero A P ⟨j.val + 1, hj⟩ (by rw [hsucc]; omega) y]

/-- The total flow across layer `0` (and hence every layer) of `SimpleGraph.hittingLayeredFlow A P`
equals `1`. -/
theorem layeredFlowTotal_hittingLayeredFlow_eq_one [Fintype V] {h : ℕ} (hh : 3 ≤ h)
    {A : Fin h → Set V} (hA : ∀ i : Fin h, (A i).Nonempty)
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    Combinatorics.Network.layeredFlowTotal (hittingLayeredFlow A P) ⟨0, by omega⟩ = 1 := by
  rw [Combinatorics.Network.layeredFlowTotal_def, Fintype.sum_prod_type]
  let T : Finset (Finset (Fin h)) := Finset.univ.filter fun S ↦ S.card = h - 1
  have hfilt : ∑ S : Finset (Fin h), ∑ x : V, ∑ v : Finset (Fin h) × V,
        hittingLayeredFlow A P ⟨0, by omega⟩ (S, x) v =
      ∑ S ∈ T, ∑ x : V, hittingNodeWeight A S x := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun x _ ↦
        hittingLayeredFlow_outgoing_eq hP ⟨0, by omega⟩ (by simpa [T] using hS) x
    · intro S _ hST
      exact Finset.sum_eq_zero fun x _ ↦
        hittingLayeredFlow_outgoing_eq_zero A P ⟨0, by omega⟩ (by simpa [T] using hST) x
  have hbij : ∑ S ∈ T, ∑ x : V, hittingNodeWeight A S x =
      ∑ i : Fin h, ∑ x : V, uniformSetWeight (A i) x / (h : ℝ) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ ({i} : Finset (Fin h))ᶜ) ?_ ?_ ?_ ?_
    · intro i _; simp [T, Finset.card_compl]
    · intro i₁ _ i₂ _ heq
      simpa using congrArg compl heq
    · intro S hS
      have hScard : S.card = h - 1 := (Finset.mem_filter.1 hS).2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1
        (show (Sᶜ).card = 1 by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega)
      exact ⟨i, Finset.mem_univ i, by rw [← hi, compl_compl]⟩
    · intro i _
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcho : Nat.choose h (h - 1) = h := by
        rw [← Nat.choose_symm (by omega : h - 1 ≤ h), show h - (h - 1) = 1 by omega,
          Nat.choose_one_right]
      simp [hittingNodeWeight_def, Finset.card_compl, hcho]
  rw [hfilt, hbij]
  have hhpos : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  calc ∑ i : Fin h, ∑ x : V, uniformSetWeight (A i) x / (h : ℝ)
      = ∑ i : Fin h, (∑ x : V, uniformSetWeight (A i) x) / (h : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_div _ _ _).symm
    _ = ∑ _i : Fin h, (1 : ℝ) / (h : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [(isWeightVec_uniformSetWeight (hA i)).sum_eq_one]
    _ = 1 := by simp [hhpos]

/-- **Path decomposition of the layered transport flow**: `hittingLayeredFlow A P` decomposes as
a positively weighted finite sum of full-length directed paths from layer `L_{h - 1}` to layer
`L_0` whose weights sum to `1`. -/
theorem hittingLayeredFlow_path_decomposition [Fintype V] {h : ℕ} (hh : 3 ≤ h)
    {A : Fin h → Set V} (hA : ∀ i : Fin h, (A i).Nonempty)
    {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    ∃ (m : ℕ) (γ : Fin m → Fin ((h - 1) + 1) → Finset (Fin h) × V) (lam : Fin m → ℝ),
      (∀ r : Fin m, 0 < lam r) ∧
      (∀ r : Fin m, (γ r 0).1.card = h - 1) ∧
      (∀ r : Fin m, (γ r (Fin.last (h - 1))).1.card = 0) ∧
      (∀ r : Fin m, ∀ j : Fin (h - 1),
        0 < hittingLayeredFlow A P j (γ r j.castSucc) (γ r j.succ)) ∧
      (∀ (j : Fin (h - 1)) (u v : Finset (Fin h) × V),
        hittingLayeredFlow A P j u v =
          ∑ r : Fin m, @ite ℝ (γ r j.castSucc = u ∧ γ r j.succ = v)
            (Classical.propDecidable _) (lam r) 0) ∧
      ∑ r : Fin m, lam r = 1 := by
  have hk : 0 < h - 1 := by omega
  have hflow := isLayeredFlow_hittingLayeredFlow hP
  have htot := layeredFlowTotal_hittingLayeredFlow_eq_one hh hA hP
  obtain ⟨m, γ, lam, hlam_pos, hγ_pos, hw_eq, hsum_lam⟩ := hflow.exists_path_decomposition hk
  refine ⟨m, γ, lam, hlam_pos, ?_, ?_, hγ_pos, hw_eq, by rwa [htot] at hsum_lam⟩
  · intro r
    have h0 := hγ_pos r ⟨0, hk⟩
    rw [hittingLayeredFlow_def] at h0
    split_ifs at h0 with hc
    · simpa using hc.1
    · linarith
  · intro r
    have hlast := hγ_pos r ⟨h - 2, by omega⟩
    rw [hittingLayeredFlow_def] at hlast
    split_ifs at hlast with hc
    · have hsucc : (⟨h - 2, by omega⟩ : Fin (h - 1)).succ = Fin.last (h - 1) := by
        ext; simp; omega
      have h1 : (γ r (⟨h - 2, by omega⟩ : Fin (h - 1)).castSucc).1.card = 1 := by
        simpa [show h - 1 - (h - 2) = 1 by omega] using hc.1
      have h2 := hc.2.2
      rw [hsucc, h1] at h2
      omega
    · linarith

end LayeredTransportFlow

/-! ### 4. Harmonic Square-Root Estimate and Connected Hitting-Set Dichotomy -/

section HittingSet

private lemma inv_sqrt_le_two_mul_sqrt_sub (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * (Real.sqrt (q : ℝ) - Real.sqrt ((q - 1 : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hrtq1_le : Real.sqrt ((q - 1 : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q 1)
  have hsum_pos : 0 < Real.sqrt (q : ℝ) + Real.sqrt ((q - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hrtq (Real.sqrt_nonneg _)
  have hdiff : (Real.sqrt (q : ℝ) - Real.sqrt ((q - 1 : ℕ) : ℝ)) *
      (Real.sqrt (q : ℝ) + Real.sqrt ((q - 1 : ℕ) : ℝ)) = 1 := by
    have hsub : (q : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hq, Nat.cast_one]; ring
    nlinarith [Real.sq_sqrt hqpos.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (q - 1)), hsub]
  have hle2 : ((1 : ℝ) / Real.sqrt (q : ℝ)) *
      (Real.sqrt (q : ℝ) + Real.sqrt ((q - 1 : ℕ) : ℝ)) ≤ 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hrtq]; linarith
  nlinarith

private lemma sum_inv_sqrt_Icc_le (m : ℕ) :
    ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
    have hstep := inv_sqrt_le_two_mul_sqrt_sub (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

/-- For every integer `h ≥ 3`, the sum `∑ q ∈ Finset.Icc 1 (h - 1), 1 / √(q * (h - q))` is at
most `4`. -/
theorem sum_inv_sqrt_mul_sub_le_four {h : ℕ} (hh : 3 ≤ h) :
    ∑ q ∈ Finset.Icc 1 (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤ 4 := by
  let m : ℕ := h / 2
  have hsplit : Finset.Icc 1 (h - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (h - 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (h - 1)) := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hupper :
      ∑ q ∈ Finset.Icc (m + 1) (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤
        ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
    have hsub : (Finset.Icc (m + 1) (h - 1)).image (fun q ↦ h - q) ⊆ Finset.Icc 1 m := by
      intro r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
      simp only [Finset.mem_Icc] at hq ⊢; omega
    calc ∑ q ∈ Finset.Icc (m + 1) (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ)))
        = ∑ q ∈ Finset.Icc (m + 1) (h - 1),
            (1 : ℝ) / Real.sqrt (((h - q : ℕ) : ℝ) * ((h : ℝ) - ((h - q : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [Nat.cast_sub (by have := (Finset.mem_Icc.1 hq).2; omega)]; congr 2; ring
      _ = ∑ r ∈ (Finset.Icc (m + 1) (h - 1)).image (fun q ↦ h - q),
            (1 : ℝ) / Real.sqrt ((r : ℝ) * ((h : ℝ) - (r : ℝ))) := by
          symm
          refine Finset.sum_image fun a ha b hb hab ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          have ha' : a ≤ h := by omega
          have hb' : b ≤ h := by omega
          omega
      _ ≤ ∑ r ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt ((r : ℝ) * ((h : ℝ) - (r : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm : ∀ q ∈ Finset.Icc 1 m,
      (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤
        Real.sqrt (2 / (h : ℝ)) * ((1 : ℝ) / Real.sqrt (q : ℝ)) := fun q hq ↦ by
    simp only [Finset.mem_Icc] at hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
    have hq_half : (h : ℝ) / 2 ≤ (h : ℝ) - (q : ℝ) := by
      have : (2 * q : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 2 * q ≤ h by omega)
      linarith
    have h1 : (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) ≤
        (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) / 2)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq_half hqpos.le))
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul hqpos.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (h : ℝ)),
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hrth : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.2 hhpos).ne'
    have hrtq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.2 hqpos).ne'
    field_simp [hrt2, hrth, hrtq]
  have h2m_ratio : 2 * (m : ℝ) / (h : ℝ) ≤ 1 := by
    rw [div_le_one hhpos]; exact_mod_cast (show 2 * m ≤ h by omega)
  calc ∑ q ∈ Finset.Icc 1 (h - 1), (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ)))
      ≤ 2 * ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
        rw [hsplit, Finset.sum_union hdisj]; linarith
    _ ≤ 2 * Real.sqrt (2 / (h : ℝ)) * ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (q : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num : (0 : ℝ) ≤ 2)
        rw [← Finset.mul_sum] at h; linarith
    _ ≤ 2 * Real.sqrt (2 / (h : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le m) (by positivity)
    _ = 4 * Real.sqrt (2 * (m : ℝ) / (h : ℝ)) := by
        have hmul : Real.sqrt (2 / (h : ℝ)) * Real.sqrt (m : ℝ) =
            Real.sqrt (2 * (m : ℝ) / (h : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / (h : ℝ))]; congr 1; ring
        linarith
    _ ≤ 4 := by
        calc 4 * Real.sqrt (2 * (m : ℝ) / (h : ℝ))
            ≤ 4 * Real.sqrt 1 :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2m_ratio) (by norm_num)
          _ = 4 := by norm_num

/-- Strict numerical bound `1 + 4 * √6 < 11`. -/
theorem one_add_four_mul_sqrt_six_lt_eleven : 1 + 4 * Real.sqrt 6 < 11 := by
  have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  nlinarith

private lemma exists_drop_step {α : Type*} {n : ℕ} (S : Fin (n + 1) → Finset α) {i : α}
    (h0 : i ∈ S 0) (hlast : i ∉ S (Fin.last n)) :
    ∃ j : Fin n, i ∈ S j.castSucc ∧ i ∉ S j.succ := by
  induction n with
  | zero => exact absurd h0 hlast
  | succ n ih =>
    by_cases h1 : i ∈ S (Fin.last n).castSucc
    · exact ⟨Fin.last n, h1, hlast⟩
    · obtain ⟨j, hj1, hj2⟩ := ih (fun r ↦ S r.castSucc) h0 h1
      exact ⟨j.castSucc, hj1, hj2⟩

private lemma hittingLayeredFlow_pos_path_hits {V : Type*} [Fintype V] {h : ℕ} (hh : 3 ≤ h)
    {A : Fin h → Set V} {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S))
    {γ : Fin ((h - 1) + 1) → Finset (Fin h) × V}
    (hγ : ∀ j : Fin (h - 1), 0 < hittingLayeredFlow A P j (γ j.castSucc) (γ j.succ)) :
    ∀ i : Fin h, ∃ r : Fin ((h - 1) + 1), (γ r).2 ∈ A i := by
  have hk : 0 < h - 1 := by omega
  have hstep : ∀ j : Fin (h - 1),
      (γ j.castSucc).1.card = h - 1 - j.val ∧ (γ j.succ).1 ⊆ (γ j.castSucc).1 ∧
      (γ j.succ).1.card + 1 = (γ j.castSucc).1.card ∧
      0 < ∑ k ∈ (γ j.castSucc).1 \ (γ j.succ).1,
        hittingEdgeWeight A P (γ j.castSucc).1 k (γ j.castSucc).2 (γ j.succ).2 := fun j ↦ by
    have hpos := hγ j; rw [hittingLayeredFlow_def] at hpos
    split_ifs at hpos with hc
    · exact ⟨hc.1, hc.2.1, hc.2.2, hpos⟩
    · linarith
  have hcard0 : (γ 0).1.card = h - 1 := by simpa using (hstep ⟨0, hk⟩).1
  have hcard_last : (γ (Fin.last (h - 1))).1.card = 0 := by
    have hst := hstep ⟨h - 2, by omega⟩
    have hsucc : (⟨h - 2, by omega⟩ : Fin (h - 1)).succ = Fin.last (h - 1) := by
      ext; simp; omega
    have h1 : (γ (⟨h - 2, by omega⟩ : Fin (h - 1)).castSucc).1.card = 1 := by
      simpa [show h - 1 - (h - 2) = 1 by omega] using hst.1
    have h2 := hst.2.2.1; rw [hsucc, h1] at h2; omega
  intro i
  by_cases hi0 : i ∈ (γ 0).1
  · have hilast : i ∉ (γ (Fin.last (h - 1))).1 := by rw [Finset.card_eq_zero.1 hcard_last]; simp
    obtain ⟨j, hj1, hj2⟩ := exists_drop_step (fun r ↦ (γ r).1) hi0 hilast
    refine ⟨j.succ, ?_⟩
    have hst := hstep j
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.1
      (show ((γ j.castSucc).1 \ (γ j.succ).1).card = 1 by
        rw [Finset.card_sdiff_of_subset hst.2.1]; omega)
    have hik : i = k := Finset.mem_singleton.1 (hk_eq ▸ Finset.mem_sdiff.2 ⟨hj1, hj2⟩)
    subst hik
    have hpos_e : 0 < hittingEdgeWeight A P (γ j.castSucc).1 i (γ j.castSucc).2 (γ j.succ).2 := by
      simpa [hk_eq] using hst.2.2.2
    rw [hittingEdgeWeight_def] at hpos_e
    split_ifs at hpos_e with hsum_pos
    · refine uniformSetWeight_pos_iff.1 ?_
      by_contra hle
      have hzero : uniformSetWeight (A i) (γ j.succ).2 = 0 :=
        le_antisymm (not_lt.1 hle) (uniformSetWeight_nonneg (A i) _)
      rw [hzero, mul_zero, zero_div] at hpos_e; exact lt_irrefl 0 hpos_e
    · linarith
  · refine ⟨0, ?_⟩
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.1
      (show ((γ 0).1ᶜ).card = 1 by rw [Finset.card_compl, Fintype.card_fin, hcard0]; omega)
    have hik : i = k := Finset.mem_singleton.1 (hk_eq ▸ Finset.mem_compl.2 hi0)
    subst hik
    have hflow := isLayeredFlow_hittingLayeredFlow hP
    have hout_pos : 0 < ∑ v : Finset (Fin h) × V, hittingLayeredFlow A P ⟨0, hk⟩ (γ 0) v :=
      lt_of_lt_of_le (hγ ⟨0, hk⟩)
        (Finset.single_le_sum (fun v _ ↦ hflow.nonneg ⟨0, hk⟩ (γ 0) v) (Finset.mem_univ _))
    rw [hittingLayeredFlow_outgoing_eq hP ⟨0, hk⟩ (by simpa using hcard0) (γ 0).2,
      hittingNodeWeight_def, hk_eq, subsetAvgWeight_singleton] at hout_pos
    refine uniformSetWeight_pos_iff.1 ?_
    by_contra hle
    have hzero : uniformSetWeight (A i) (γ 0).2 = 0 :=
      le_antisymm (not_lt.1 hle) (uniformSetWeight_nonneg (A i) _)
    rw [hzero, zero_div] at hout_pos; exact lt_irrefl 0 hout_pos

private lemma sum_weighted_dist_eq {V : Type*} [Fintype V] (H : SimpleGraph V)
    {h : ℕ} (hh : 3 ≤ h) {A : Fin h → Set V} {P : Finset (Fin h) → V → V → ℝ}
    (hP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
      MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S)) :
    ∑ j : Fin (h - 1), ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
        (H.dist u.2 v.2 : ℝ) * hittingLayeredFlow A P j u v =
      ∑ q ∈ Finset.Icc 1 (h - 1), (1 / (Nat.choose h q : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
          ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * P S x y := by
  have hstep : ∀ j : Fin (h - 1),
      ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
          (H.dist u.2 v.2 : ℝ) * hittingLayeredFlow A P j u v =
        (1 / (Nat.choose h (h - 1 - j.val) : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter
              (fun S ↦ S.card = h - 1 - j.val),
            ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * P S x y := fun j ↦ by
    let q : ℕ := h - 1 - j.val
    let Ω : Finset (Finset (Fin h)) := Finset.univ.filter fun S ↦ S.card = q
    rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ Ω)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hScard : S.card = q := (Finset.mem_filter.1 hS).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum, sum_hittingLayeredFlow_fst_eq hP j hScard x y, hScard]
      ring
    · intro S _ hS
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬ (S.card = h - 1 - j.val ∧ v.1 ⊆ S ∧ v.1.card + 1 = S.card) :=
        fun hc ↦ hS (Finset.mem_filter.2 ⟨Finset.mem_univ S, hc.1⟩)
      have h0 : hittingLayeredFlow A P j (S, x) v = 0 := by
        rw [hittingLayeredFlow_def]
        split_ifs with hc
        · exact absurd hc hnot
        · rfl
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j]
  refine Finset.sum_bij (fun j _ ↦ h - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; simp only [Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ heq; ext; omega
  · intro q hq
    simp only [Finset.mem_Icc] at hq
    refine ⟨⟨h - 1 - q, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro _ _; rfl

private lemma exists_connected_set_containing_seq {V : Type*} (H : SimpleGraph V)
    (hconn : H.Connected) :
    ∀ {n : ℕ} (x : Fin (n + 1) → V),
      ∃ T : Set V, (∀ r : Fin (n + 1), x r ∈ T) ∧ (H.induce T).Connected ∧
        T.ncard ≤ 1 + ∑ j : Fin n, H.dist (x j.castSucc) (x j.succ)
  | 0, x => by
    have : Nonempty ({x 0} : Set V) := ⟨⟨x 0, Set.mem_singleton _⟩⟩
    refine ⟨{x 0}, fun r ↦ ?_, SimpleGraph.Connected.mk fun a b ↦ ?_, by simp⟩
    · rw [Fin.ext (by omega : r.val = (0 : Fin 1).val)]; exact Set.mem_singleton _
    · have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.1 a.property).trans
        (Set.mem_singleton_iff.1 b.property).symm)
      subst hab; exact SimpleGraph.Reachable.refl a
  | n + 1, x => by
    classical
    obtain ⟨T₀, hx₀, hconn₀, hcard₀⟩ :=
      exists_connected_set_containing_seq H hconn (fun r : Fin (n + 1) ↦ x r.castSucc)
    let u : V := x (Fin.last n).castSucc
    let v : V := x (Fin.last (n + 1))
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    let T : Set V := T₀ ∪ {w : V | w ∈ p.support}
    have huT₀ : u ∈ T₀ := hx₀ (Fin.last n)
    have hsupp_cons : p.support = u :: p.support.tail := by
      have hh := (List.cons_head_tail p.support_ne_nil).symm
      rwa [List.head_eq_getElem_zero, p.support_getElem_zero] at hh
    have hT_eq : T = T₀ ∪ (p.support.tail.toFinset : Set V) := by
      ext w
      simp only [T, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro (hw | hw)
        · exact Or.inl hw
        · rw [hsupp_cons, List.mem_cons] at hw
          exact hw.elim (fun h ↦ Or.inl (h ▸ huT₀)) Or.inr
      · exact fun h ↦ h.elim Or.inl (fun hw ↦ Or.inr (List.mem_of_mem_tail hw))
    have hreach_u : ∀ a : T, (H.induce T).Reachable ⟨u, Or.inl huT₀⟩ a := fun a ↦ by
      rcases a with ⟨w, hw | hw⟩
      · obtain ⟨q⟩ := hconn₀ ⟨u, huT₀⟩ ⟨w, hw⟩
        exact ⟨q.map ⟨fun z ↦ (⟨z.val, Or.inl z.property⟩ : T), fun h ↦ h⟩⟩
      · exact ⟨(p.takeUntil w hw).induce T fun _ hz ↦
          Or.inr (p.support_takeUntil_subset_support hw hz)⟩
    have : Nonempty T := ⟨⟨u, Or.inl huT₀⟩⟩
    have hconnT : (H.induce T).Connected :=
      SimpleGraph.Connected.mk fun a b ↦ (hreach_u a).symm.trans (hreach_u b)
    have htail_len : p.support.tail.length = p.length := by
      have hlen := p.length_support; rw [hsupp_cons, List.length_cons] at hlen; omega
    have hcardT : T.ncard ≤ 1 + ∑ j : Fin (n + 1), H.dist (x j.castSucc) (x j.succ) := by
      calc T.ncard
          = (T₀ ∪ (p.support.tail.toFinset : Set V)).ncard := by rw [hT_eq]
        _ ≤ T₀.ncard + (p.support.tail.toFinset : Set V).ncard := Set.ncard_union_le T₀ _
        _ = T₀.ncard + p.support.tail.toFinset.card := by rw [Set.ncard_coe_finset]
        _ ≤ T₀.ncard + p.support.tail.length := Nat.add_le_add_left (List.toFinset_card_le _) _
        _ = T₀.ncard + H.dist u v := by rw [htail_len, hp]
        _ ≤ (1 + ∑ j : Fin n, H.dist (x j.castSucc.castSucc) (x j.succ.castSucc)) + H.dist u v :=
            Nat.add_le_add_right hcard₀ _
        _ = 1 + ∑ j : Fin (n + 1), H.dist (x j.castSucc) (x j.succ) := by
            rw [Fin.sum_univ_castSucc]
            have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            simp only [u, v, hlast, add_assoc]; rfl
    refine ⟨T, fun r ↦ Fin.lastCases (Or.inr p.end_mem_support) (fun r' ↦ Or.inl (hx₀ r')) r,
      hconnT, hcardT⟩

/-- **Connected hitting-set dichotomy.** Let `H` be a connected graph on a finite vertex type `V`,
let `h ≥ 3`, let `ℓ ≥ 1`, and let `A 0, ..., A (h - 1)` be subsets of `V` each of size at least
`|V| / h`. Then either there exists a nonempty set `W ⊆ V` with `|W| ≤ |V| / 2` and
`|N_H(W)| ≤ |W| / ℓ`, or there exists a nonempty connected subset `T ⊆ V` meeting every `A i`
with `|T| ≤ 11 * h * ℓ`. -/
theorem exists_low_expansion_or_connected_hitting_set {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {h : ℕ} (hh : 3 ≤ h) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Fintype.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) :
    (∃ W : Set V, W.Nonempty ∧
      (W.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
      ((H.externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
    (∃ T : Set V, T.Nonempty ∧ (H.induce T).Connected ∧
      (∀ i : Fin h, (T ∩ A i).Nonempty) ∧
      (T.ncard : ℝ) ≤ 11 * (h : ℝ) * ℓ) := by
  classical
  by_cases hexp : H.HasVertexExpansion ℓ
  · right
    have : Nonempty V := hconn.nonempty
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 (by omega)
    have hAne : ∀ i : Fin h, (A i).Nonempty := fun i ↦
      (Set.ncard_pos (Set.toFinite (A i))).1
        (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hNpos hhpos) (hA i)))
    have hexP : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
        ∃ Q : V → V → ℝ,
          MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) Q ∧
          ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * Q x y =
            H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) :=
      fun S hS hSc ↦ H.exists_isDiscreteCoupling_graphTransportDist_eq
        (isWeightVec_subsetAvgWeight hSc fun i _ ↦ hAne i)
        (isWeightVec_subsetAvgWeight hS fun i _ ↦ hAne i)
    let P : Finset (Fin h) → V → V → ℝ := fun S ↦
      if hS : S.Nonempty ∧ Sᶜ.Nonempty then Classical.choose (hexP S hS.1 hS.2) else fun _ _ ↦ 0
    have hP_coup : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
        MeasureTheory.IsDiscreteCoupling (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) (P S) :=
      fun S hS hSc ↦ by
        simp only [P, hS, hSc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hexP S hS hSc)).1
    have hP_opt : ∀ S : Finset (Fin h), S.Nonempty → Sᶜ.Nonempty →
        ∑ x : V, ∑ y : V, (H.dist x y : ℝ) * P S x y =
          H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) :=
      fun S hS hSc ↦ by
        simp only [P, hS, hSc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hexP S hS hSc)).2
    have hk : 0 < h - 1 := by omega
    have hflow := isLayeredFlow_hittingLayeredFlow hP_coup
    have htot := layeredFlowTotal_hittingLayeredFlow_eq_one hh hAne hP_coup
    let len : Fin (h - 1) → (Finset (Fin h) × V) → (Finset (Fin h) × V) → ℝ :=
      fun _ u v ↦ (H.dist u.2 v.2 : ℝ)
    obtain ⟨γ, hγ_pos, hγ_len⟩ :=
      hflow.exists_pos_path_length_le_of_total_eq_one hk htot len
    have htotal_len :
        ∑ j : Fin (h - 1), ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
            len j u v * hittingLayeredFlow A P j u v ≤
          4 * Real.sqrt 6 * (h : ℝ) * ℓ := by
      calc ∑ j : Fin (h - 1), ∑ u : Finset (Fin h) × V, ∑ v : Finset (Fin h) × V,
              len j u v * hittingLayeredFlow A P j u v
          = ∑ q ∈ Finset.Icc 1 (h - 1), (1 / (Nat.choose h q : ℝ)) *
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun S ↦ S.card = q),
                H.graphTransportDist (subsetAvgWeight A Sᶜ) (subsetAvgWeight A S) := by
            rw [sum_weighted_dist_eq H hh hP_coup]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            simp only [Finset.mem_Icc] at hq
            congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hScard : S.card = q := (Finset.mem_filter.1 hS).2
            exact hP_opt S (Finset.card_pos.1 (by omega))
              (Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega))
        _ ≤ Real.sqrt 6 * (h : ℝ) * ℓ *
              ∑ q ∈ Finset.Icc 1 (h - 1),
                (1 : ℝ) / Real.sqrt ((q : ℝ) * ((h : ℝ) - (q : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [Finset.mem_Icc] at hq
            have havg := average_graphTransportDist_le H hconn hh hℓ hexp A hA hq.1 hq.2
            simpa only [mul_div_assoc', mul_one] using havg
        _ ≤ 4 * Real.sqrt 6 * (h : ℝ) * ℓ := by
            have h := mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_sub_le_four hh)
              (by positivity : 0 ≤ Real.sqrt 6 * (h : ℝ) * ℓ)
            linarith
    obtain ⟨T, hT_mem, hT_conn, hT_card⟩ :=
      exists_connected_set_containing_seq H hconn (fun r ↦ (γ r).2)
    have hT_hits : ∀ i : Fin h, (T ∩ A i).Nonempty := fun i ↦ by
      obtain ⟨r, hr⟩ := hittingLayeredFlow_pos_path_hits hh hP_coup hγ_pos i
      exact ⟨(γ r).2, hT_mem r, hr⟩
    have hT_cardR : (T.ncard : ℝ) ≤ 11 * (h : ℝ) * ℓ := by
      have hcast : (T.ncard : ℝ) ≤
          1 + ∑ j : Fin (h - 1), (H.dist (γ j.castSucc).2 (γ j.succ).2 : ℝ) := by
        exact_mod_cast hT_card
      have hhl : (1 : ℝ) ≤ (h : ℝ) * ℓ := by
        have hh3 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        nlinarith
      nlinarith [hγ_len.trans htotal_len, one_add_four_mul_sqrt_six_lt_eleven]
    exact ⟨T, ⟨(γ 0).2, hT_mem 0⟩, hT_conn, hT_hits, hT_cardR⟩
  · left
    rw [H.hasVertexExpansion_iff ℓ] at hexp
    push Not at hexp
    obtain ⟨W, hWne, hWcard, hWnbr⟩ := hexp
    refine ⟨(W : Set V), hWne, by rwa [Set.ncard_coe_finset], ?_⟩
    rw [← H.coe_externalNeighborFinset W, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hWnbr

/-- `[Finite V]` `Nat.card` form of `SimpleGraph.exists_low_expansion_or_connected_hitting_set`. -/
theorem exists_low_expansion_or_connected_hitting_set_natCard {V : Type*} [Finite V]
    (H : SimpleGraph V) (hconn : H.Connected)
    {h : ℕ} (hh : 3 ≤ h) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (A : Fin h → Set V)
    (hA : ∀ i : Fin h, (Nat.card V : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) :
    (∃ W : Set V, W.Nonempty ∧
      (W.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 ∧
      ((H.externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
    (∃ T : Set V, T.Nonempty ∧ (H.induce T).Connected ∧
      (∀ i : Fin h, (T ∩ A i).Nonempty) ∧
      (T.ncard : ℝ) ≤ 11 * (h : ℝ) * ℓ) := by
  cases nonempty_fintype V
  simpa only [Nat.card_eq_fintype_card] using
    H.exists_low_expansion_or_connected_hitting_set hconn hh hℓ A
      (by simpa only [Nat.card_eq_fintype_card] using hA)

end HittingSet

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Nontrivial witness for the connected hitting-set branch on `K_3`: with `h = 3`, `ℓ = 1`, and
singleton targets `A i = {i}`, the low-expansion branch fails and a connected hitting set of size
at most `11 * 3 * 1` exists. -/
theorem exists_connected_hitting_set_top_finThree :
    ∃ T : Set (Fin 3), T.Nonempty ∧ ((⊤ : SimpleGraph (Fin 3)).induce T).Connected ∧
      (∀ i : Fin 3, (T ∩ ({i} : Set (Fin 3))).Nonempty) ∧
      (T.ncard : ℝ) ≤ 11 * (3 : ℝ) * 1 := by
  have hdich := (⊤ : SimpleGraph (Fin 3)).exists_low_expansion_or_connected_hitting_set
    SimpleGraph.connected_top (le_refl 3) (le_refl 1) (fun i ↦ {i}) (fun i ↦ by simp)
  rcases hdich with ⟨W, hWne, hWcard, hWnbr⟩ | hT
  · exfalso
    classical
    have hexp := SimpleGraph.hasVertexExpansion_top_finThree
    rw [SimpleGraph.hasVertexExpansion_iff] at hexp
    let Wf : Finset (Fin 3) := (Set.toFinite W).toFinset
    have hWcoe : (Wf : Set (Fin 3)) = W := Set.Finite.coe_toFinset _
    have hgt := hexp Wf (by rwa [← Finset.coe_nonempty, hWcoe])
      (by rwa [← Set.ncard_coe_finset, hWcoe])
    have hnbr_eq : (((⊤ : SimpleGraph (Fin 3)).externalNeighborFinset Wf).card : ℝ) =
        (((⊤ : SimpleGraph (Fin 3)).externalNeighborSet W).ncard : ℝ) := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_externalNeighborFinset, hWcoe]
    rw [← Set.ncard_coe_finset, hWcoe] at hgt
    linarith
  · exact hT

/-- Nontrivial witness for the low-expansion branch on the path graph `P_4` on `Fin 4` with
`ℓ = 1`: the singleton `W = {0}` satisfies `|W| ≤ 4 / 2` and `|N(W)| ≤ |W| / 1`. -/
theorem exists_low_expansion_path_finFour :
    let P4 : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    P4.Connected ∧ ∃ W : Set (Fin 4), W.Nonempty ∧
      (W.ncard : ℝ) ≤ (Fintype.card (Fin 4) : ℝ) / 2 ∧
      ((P4.externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / 1 := by
  let P4 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u.val + 1 = v.val ∨ v.val + 1 = u.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  have h01 : P4.Adj 0 1 := Or.inl rfl
  have h12 : P4.Adj 1 2 := Or.inl rfl
  have h23 : P4.Adj 2 3 := Or.inl rfl
  have hreach0 : ∀ v : Fin 4, P4.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v),
    {0}, Set.singleton_nonempty 0, by norm_num, ?_⟩
  have hnbr : P4.externalNeighborSet ({0} : Set (Fin 4)) = {1} := by
    ext v
    simp only [SimpleGraph.mem_externalNeighborSet_iff, Set.mem_singleton_iff, exists_eq_left]
    fin_cases v <;> simp [P4]
  rw [hnbr]; norm_num

end Witnesses

end SimpleGraph
