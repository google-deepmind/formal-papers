module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Inhomogeneous Independent-Edge Random Graph Measures

This module constructs the canonical inhomogeneous independent-edge random graph probability
measure `SimpleGraph.inhomogeneousRandomMeasure` on finite vertex types `V`, extending
`SimpleGraph.binomialRandom` (`G(V, p)`) and `SimpleGraph.binomialRandomMeasure`.

1. **Off-diagonal pairs and inhomogeneous weights**: `SimpleGraph.nonDiagSym2Finset V` (cardinality
   `(Fintype.card V).choose 2`) and `SimpleGraph.inhomogeneousWeight p G`, with nonnegativity,
   unit total weight, constant-`p` reduction, zero-support criteria, and positivity criteria.
2. **Inhomogeneous random graph measure and homogeneous bridge**: the discrete probability measure
   `SimpleGraph.inhomogeneousRandomMeasure V p`, its event/singleton evaluation, discrete integral,
   almost-everywhere characterization, and equality with `G(V, p)` and `binomialRandomMeasure V p`
   when `p` is constant.
3. **Cylinders, marginals, expectations, and base-graph union model**: two-sided finite cylinder
   laws, single-edge marginals, exact linear expectations for `G.edgeFinset ∩ S` and
   `G.edgeSet.ncard`, almost-sure support containment, the base-graph union law
   `SimpleGraph.inhomogeneousSupRandomMeasure G₀ p` (`H ↦ G₀ ⊔ H`), and a concrete non-homogeneous
   witness on `Fin 3`.

## Main declarations

- `SimpleGraph.nonDiagSym2Finset`, `SimpleGraph.nonDiagSym2Finset_def`,
  `SimpleGraph.mem_nonDiagSym2Finset_iff`, `SimpleGraph.card_nonDiagSym2Finset`,
  `SimpleGraph.inhomogeneousWeight`, `SimpleGraph.inhomogeneousWeight_def`,
  `SimpleGraph.inhomogeneousWeight_nonneg`, `SimpleGraph.sum_inhomogeneousWeight_eq_one`,
  `SimpleGraph.inhomogeneousWeight_const`, `SimpleGraph.inhomogeneousWeight_eq_zero_of_not_subset`,
  `SimpleGraph.inhomogeneousWeight_pos_iff`.
- `SimpleGraph.inhomogeneousRandomMeasure`, `SimpleGraph.inhomogeneousRandomMeasure_def`,
  `SimpleGraph.inhomogeneousRandomMeasure_apply`,
  `SimpleGraph.inhomogeneousRandomMeasure_apply_finset`,
  `SimpleGraph.inhomogeneousRandomMeasure_singleton`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_singleton`,
  `SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure`,
  `SimpleGraph.integral_inhomogeneousRandomMeasure`,
  `SimpleGraph.ae_iff_inhomogeneousRandomMeasure`,
  `SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom`,
  `SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure`.
- `SimpleGraph.inhomogeneousRandomMeasure_cylinder`,
  `SimpleGraph.inhomogeneousRandomMeasure_edge_mem`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem`,
  `SimpleGraph.integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_card_edgeFinset_inter_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_ncard_edgeSet_inhomogeneousRandomMeasure`,
  `SimpleGraph.ae_edgeSet_subset_inhomogeneousRandomMeasure`, `SimpleGraph.measurable_sup_left`,
  `SimpleGraph.inhomogeneousSupRandomMeasure`, `SimpleGraph.inhomogeneousSupRandomMeasure_def`,
  `SimpleGraph.inhomogeneousSupRandomMeasure_apply`,
  `SimpleGraph.instIsProbabilityMeasureInhomogeneousSupRandomMeasure`,
  `SimpleGraph.ae_le_inhomogeneousSupRandomMeasure`,
  `SimpleGraph.integral_inhomogeneousSupRandomMeasure`,
  `SimpleGraph.integral_ncard_edgeSet_inter_inhomogeneousSupRandomMeasure`,
  `SimpleGraph.integral_card_edgeFinset_inter_inhomogeneousSupRandomMeasure`,
  `SimpleGraph.exists_inhomogeneousRandomMeasure_ne_binomialRandom`.

## References

* B. J. K. Kleijn, J. van Waaij, *Asymptotic uncertainty quantification for communities in
  sparse planted bi-section models*, arXiv:1810.09533 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Off-diagonal pair finset and inhomogeneous graph weights -/

section Weights

/-- The finset of unordered pairs of distinct vertices in `V`, i.e. non-diagonal elements of
`Sym2 V`. -/
def nonDiagSym2Finset (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (¬ ·.IsDiag)

/-- Definitional unfolding of `SimpleGraph.nonDiagSym2Finset`. -/
theorem nonDiagSym2Finset_def (V : Type*) [Fintype V] [DecidableEq V] :
    nonDiagSym2Finset V = Finset.univ.filter (¬ ·.IsDiag) := rfl

/-- Membership in `nonDiagSym2Finset V` is equivalent to being non-diagonal. -/
@[simp, grind =]
theorem mem_nonDiagSym2Finset_iff {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ nonDiagSym2Finset V ↔ ¬ e.IsDiag := by
  simp [nonDiagSym2Finset_def]

/-- The cardinality of `nonDiagSym2Finset V` is `(Fintype.card V).choose 2`. -/
@[simp]
theorem card_nonDiagSym2Finset (V : Type*) [Fintype V] [DecidableEq V] :
    (nonDiagSym2Finset V).card = (Fintype.card V).choose 2 := by
  rw [nonDiagSym2Finset_def,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp),
    Sym2.card_subtype_not_diag]

/-- The independent-edge probability weight of a simple graph `G` on a finite vertex type `V`
under edge-probability assignment `p : Sym2 V → unitInterval`. -/
noncomputable def inhomogeneousWeight {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  @Finset.prod _ _ _ (@nonDiagSym2Finset V _ (Classical.decEq V))
    (fun e ↦ @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (p e : ℝ) (1 - (p e : ℝ)))

/-- Definitional product formula for `SimpleGraph.inhomogeneousWeight` with arbitrary decidability
instances. -/
theorem inhomogeneousWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] :
    inhomogeneousWeight p G =
      ∏ e ∈ nonDiagSym2Finset V, if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ) := by
  unfold inhomogeneousWeight
  have hset : @nonDiagSym2Finset V _ (Classical.decEq V) = nonDiagSym2Finset V := by
    ext e; simp [nonDiagSym2Finset]
  rw [hset]
  exact Finset.prod_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- Every inhomogeneous graph weight is nonnegative. -/
theorem inhomogeneousWeight_nonneg {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    0 ≤ inhomogeneousWeight p G := by
  classical
  rw [inhomogeneousWeight_def]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact (p e).property.1
  · exact sub_nonneg.mpr (p e).property.2

private lemma filter_nonDiagSym2Finset_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [Fintype G.edgeSet] :
    (nonDiagSym2Finset V).filter (· ∈ G.edgeSet) = G.edgeFinset := by
  ext e
  simp only [Finset.mem_filter, mem_nonDiagSym2Finset_iff, mem_edgeFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩

private noncomputable def simpleGraphEquivNonDiagPowerset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V).powerset where
  toFun G :=
    let _ := Classical.decPred (· ∈ G.edgeSet)
    ⟨G.edgeFinset, Finset.mem_powerset.mpr fun e he ↦ by
      simpa using G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩
  invFun E := fromEdgeSet (E.val : Set (Sym2 V))
  left_inv G := by
    classical
    simp
  right_inv E := Subtype.ext <| by
    classical
    ext e
    simp only [mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    simpa using mem_nonDiagSym2Finset_iff.mp (Finset.mem_powerset.mp E.property he)

private lemma sum_prod_ite_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (a b : Sym2 V → ℝ) :
    ∑ G : SimpleGraph V,
        (∏ e ∈ nonDiagSym2Finset V,
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
      ∏ e ∈ nonDiagSym2Finset V, (a e + b e) := by
  classical
  rw [Finset.prod_add]
  refine (Fintype.sum_equiv (simpleGraphEquivNonDiagPowerset V) _
    (fun E : (nonDiagSym2Finset V).powerset ↦
      (∏ e ∈ E.val, a e) * ∏ e ∈ nonDiagSym2Finset V \ E.val, b e) fun G ↦ ?_).trans ?_
  · have hite : (∏ e ∈ nonDiagSym2Finset V,
        @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
        ∏ e ∈ nonDiagSym2Finset V, if e ∈ G.edgeSet then a e else b e :=
      Finset.prod_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]
    have h1 : (nonDiagSym2Finset V).filter (· ∈ G.edgeSet) =
        (simpleGraphEquivNonDiagPowerset V G).val := by
      rw [filter_nonDiagSym2Finset_mem_edgeSet]; ext e; simp [simpleGraphEquivNonDiagPowerset]
    have h2 : (nonDiagSym2Finset V).filter (· ∉ G.edgeSet) =
        nonDiagSym2Finset V \ (simpleGraphEquivNonDiagPowerset V G).val := by
      ext e; simp [simpleGraphEquivNonDiagPowerset]
    rw [hite, Finset.prod_ite, h1, h2]
  · exact Finset.sum_coe_sort ((nonDiagSym2Finset V).powerset)
      (fun t ↦ (∏ e ∈ t, a e) * ∏ e ∈ nonDiagSym2Finset V \ t, b e)

/-- The inhomogeneous graph weights sum to `1` over all simple graphs on `V`. -/
@[simp]
theorem sum_inhomogeneousWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ∑ G : SimpleGraph V, inhomogeneousWeight p G = 1 := by
  classical
  have h := sum_prod_ite_mem_edgeSet (V := V) (fun e ↦ (p e : ℝ)) (fun e ↦ 1 - (p e : ℝ))
  simp_rw [add_sub_cancel, Finset.prod_const_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [inhomogeneousWeight_def]
  exact Finset.prod_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- For a constant edge probability `q`, `inhomogeneousWeight (fun _ ↦ q) G` reduces to the
homogeneous Erdős–Rényi weight `q ^ |E(G)| * (1 - q) ^ (C(|V|, 2) - |E(G)|)`. -/
theorem inhomogeneousWeight_const {V : Type*} [Fintype V]
    (q : unitInterval) (G : SimpleGraph V) :
    inhomogeneousWeight (fun _ ↦ q) G =
      (q : ℝ) ^ G.edgeSet.ncard *
        (1 - (q : ℝ)) ^ ((Fintype.card V).choose 2 - G.edgeSet.ncard) := by
  classical
  rw [inhomogeneousWeight_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hsub : G.edgeFinset ⊆ nonDiagSym2Finset V := fun e he ↦
    mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
  have h2 : (nonDiagSym2Finset V).filter (· ∉ G.edgeSet) = nonDiagSym2Finset V \ G.edgeFinset := by
    ext e; simp [mem_edgeFinset]
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [filter_nonDiagSym2Finset_mem_edgeSet, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    card_nonDiagSym2Finset, hcard]

/-- If `p` vanishes on all non-diagonal pairs outside `allowed` and `G` contains an edge outside
`allowed`, then `inhomogeneousWeight p G = 0`. -/
theorem inhomogeneousWeight_eq_zero_of_not_subset {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {allowed : Set (Sym2 V)}
    (hzero : ∀ e, ¬ e.IsDiag → e ∉ allowed → p e = 0) {G : SimpleGraph V}
    (hnot : ¬ G.edgeSet ⊆ allowed) :
    inhomogeneousWeight p G = 0 := by
  classical
  obtain ⟨e, heG, heA⟩ := Set.not_subset.mp hnot
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
  rw [inhomogeneousWeight_def]
  exact Finset.prod_eq_zero (mem_nonDiagSym2Finset_iff.mpr hnd) (by simp [heG, hzero e hnd heA])

/-- Exact positivity criterion for `inhomogeneousWeight p G`: every present edge has strictly
positive probability and every absent non-diagonal pair has probability strictly less than `1`. -/
theorem inhomogeneousWeight_pos_iff {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {G : SimpleGraph V} :
    0 < inhomogeneousWeight p G ↔
      (∀ e ∈ G.edgeSet, 0 < (p e : ℝ)) ∧
        (∀ e, ¬ e.IsDiag → e ∉ G.edgeSet → (p e : ℝ) < 1) := by
  classical
  rw [inhomogeneousWeight_def]
  constructor
  · intro hpos
    have hfac : ∀ e ∈ nonDiagSym2Finset V,
        0 < if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ) := fun e he ↦ by
      have hge : 0 ≤ if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ) := by
        split_ifs
        · exact (p e).property.1
        · exact sub_nonneg.mpr (p e).property.2
      exact lt_of_le_of_ne hge fun h0 ↦ hpos.ne' (Finset.prod_eq_zero he h0.symm)
    refine ⟨fun e heG ↦ ?_, fun e hnd heG ↦ ?_⟩
    · simpa [heG] using hfac e (mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet heG))
    · have h := hfac e (mem_nonDiagSym2Finset_iff.mpr hnd)
      simpa [ite_eq_right heG, sub_pos] using h
  · rintro ⟨hmem, hnot⟩
    refine Finset.prod_pos fun e he ↦ ?_
    split_ifs with heG
    · exact hmem e heG
    · exact sub_pos.mpr (hnot e (mem_nonDiagSym2Finset_iff.mp he) heG)

end Weights

/-! ### 2. Canonical inhomogeneous random graph probability measure -/

section Measure

/-- The canonical inhomogeneous independent-edge random graph probability measure on
`SimpleGraph V` for a finite vertex type `V` and edge-probability assignment
`p : Sym2 V → unitInterval`. -/
noncomputable def inhomogeneousRandomMeasure (V : Type*) [Fintype V]
    (p : Sym2 V → unitInterval) : Measure (SimpleGraph V) :=
  let _ := Classical.decEq V
  ∑ G : SimpleGraph V, ENNReal.ofReal (inhomogeneousWeight p G) • Measure.dirac G

/-- Definitional sum-of-Diracs unfolding of `SimpleGraph.inhomogeneousRandomMeasure`. -/
theorem inhomogeneousRandomMeasure_def (V : Type*) [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    inhomogeneousRandomMeasure V p =
      ∑ G : SimpleGraph V, ENNReal.ofReal (inhomogeneousWeight p G) • Measure.dirac G := by
  unfold inhomogeneousRandomMeasure
  exact Finset.sum_congr (by ext G; simp) fun _ _ ↦ rfl

/-- Exact `ℝ≥0∞` evaluation of `inhomogeneousRandomMeasure V p` on any graph property `A`. -/
theorem inhomogeneousRandomMeasure_apply {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (A : Set (SimpleGraph V)) :
    inhomogeneousRandomMeasure V p A =
      ∑ G : SimpleGraph V, A.indicator (fun G ↦ ENNReal.ofReal (inhomogeneousWeight p G)) G := by
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [inhomogeneousRandomMeasure_def, sum_apply]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' G hmA]
  by_cases hG : G ∈ A <;> simp [hG]

/-- Exact `ℝ≥0∞` evaluation of `inhomogeneousRandomMeasure V p` on a finset of graphs `s`. -/
theorem inhomogeneousRandomMeasure_apply_finset {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (s : Finset (SimpleGraph V)) :
    inhomogeneousRandomMeasure V p (s : Set (SimpleGraph V)) =
      ∑ G ∈ s, ENNReal.ofReal (inhomogeneousWeight p G) := by
  classical
  rw [inhomogeneousRandomMeasure_apply]; simp [Set.indicator_apply]

/-- Singleton `ℝ≥0∞` point mass of `inhomogeneousRandomMeasure V p` at `G : SimpleGraph V`. -/
@[simp]
theorem inhomogeneousRandomMeasure_singleton {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    inhomogeneousRandomMeasure V p {G} = ENNReal.ofReal (inhomogeneousWeight p G) := by
  classical
  rw [inhomogeneousRandomMeasure_apply]; simp [Set.indicator_apply]

/-- Singleton real point mass of `inhomogeneousRandomMeasure V p` at `G : SimpleGraph V`. -/
@[simp]
theorem inhomogeneousRandomMeasure_real_singleton {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    (inhomogeneousRandomMeasure V p).real {G} = inhomogeneousWeight p G := by
  rw [measureReal_def, inhomogeneousRandomMeasure_singleton,
    ENNReal.toReal_ofReal (inhomogeneousWeight_nonneg p G)]

/-- `inhomogeneousRandomMeasure V p` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureInhomogeneousRandomMeasure (V : Type*) [Fintype V]
    (p : Sym2 V → unitInterval) :
    IsProbabilityMeasure (inhomogeneousRandomMeasure V p) := by
  classical
  refine ⟨?_⟩
  rw [inhomogeneousRandomMeasure_apply]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ inhomogeneousWeight_nonneg p G),
    sum_inhomogeneousWeight_eq_one, ENNReal.ofReal_one]

/-- Discrete expectation formula under `inhomogeneousRandomMeasure V p`. -/
theorem integral_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂(inhomogeneousRandomMeasure V p) =
      ∑ G : SimpleGraph V, inhomogeneousWeight p G * f G := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  exact Finset.sum_congr rfl fun G _ ↦ by
    rw [inhomogeneousRandomMeasure_real_singleton, smul_eq_mul]

/-- Almost-everywhere characterization under `inhomogeneousRandomMeasure V p`: a graph property
holds almost surely iff it holds on all graphs of strictly positive weight. -/
theorem ae_iff_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (P : SimpleGraph V → Prop) :
    (∀ᵐ G ∂(inhomogeneousRandomMeasure V p), P G) ↔
      ∀ G : SimpleGraph V, 0 < inhomogeneousWeight p G → P G := by
  classical
  rw [ae_iff, inhomogeneousRandomMeasure_apply, Finset.sum_eq_zero_iff]
  refine ⟨fun h G hpos ↦ by_contra fun hnot ↦ ?_, fun h G _ ↦ ?_⟩
  · have h0 := h G (Finset.mem_univ G)
    simp only [Set.indicator_of_mem (show G ∈ {G | ¬ P G} from hnot),
      ENNReal.ofReal_eq_zero] at h0
    exact hpos.not_ge h0
  · by_cases hG : P G
    · simp [Set.indicator_of_notMem (show G ∉ {G | ¬ P G} from not_not.mpr hG)]
    · simp [Set.indicator_of_mem (show G ∈ {G | ¬ P G} from hG),
        ENNReal.ofReal_eq_zero.mpr (not_lt.mp fun hpos ↦ hG (h G hpos))]

end Measure

/-! ### 3. Bridge to homogeneous binomial random graphs -/

section HomogeneousBridge

/-- For a constant edge probability `p`, `inhomogeneousRandomMeasure V (fun _ ↦ p)` coincides
with Mathlib's `SimpleGraph.binomialRandom V p` (`G(V, p)`). -/
theorem inhomogeneousRandomMeasure_const_eq_binomialRandom (V : Type*) [Fintype V]
    (p : unitInterval) :
    inhomogeneousRandomMeasure V (fun _ ↦ p) = G(V, p) := by
  classical
  ext A
  have hfin : A.Finite := Set.toFinite A
  rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [inhomogeneousRandomMeasure_singleton, inhomogeneousWeight_const, binomialRandom_singleton,
    Nat.card_eq_fintype_card, ENNReal.ofReal_mul
        (pow_nonneg p.property.1 _), ENNReal.ofReal_pow p.property.1,
    ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2), ENNReal.ofReal_eq_coe_nnreal p.property.1,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.property.2)]
  rfl

/-- For a constant edge probability `p`, `inhomogeneousRandomMeasure V (fun _ ↦ p)` coincides
with `SimpleGraph.binomialRandomMeasure V p`. -/
theorem inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure (V : Type*) [Fintype V]
    (p : unitInterval) :
    inhomogeneousRandomMeasure V (fun _ ↦ p) = binomialRandomMeasure V p := by
  rw [inhomogeneousRandomMeasure_const_eq_binomialRandom, binomialRandomMeasure_eq_binomialRandom]

end HomogeneousBridge

/-! ### 4. Cylinder probabilities, edge marginals, expectations, and support containment -/

section MarginalsAndExpectations

/-- Exact two-sided cylinder probability under `inhomogeneousRandomMeasure V p`: for disjoint
finsets `A, B` of non-diagonal pairs, the probability that every pair in `A` is present and every
pair in `B` is absent factors as the product of `p e` over `A` and `1 - p e` over `B`. -/
theorem inhomogeneousRandomMeasure_cylinder {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {A B : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag) (hdisj : Disjoint A B) :
    inhomogeneousRandomMeasure V p
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} =
      ENNReal.ofReal ((∏ e ∈ A, (p e : ℝ)) * (∏ e ∈ B, (1 - (p e : ℝ)))) := by
  classical
  set S : Set (SimpleGraph V) :=
    {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)}
  rw [inhomogeneousRandomMeasure_apply]
  have hind : ∀ G : SimpleGraph V,
      S.indicator (fun G ↦ ENNReal.ofReal (inhomogeneousWeight p G)) G =
        ENNReal.ofReal (S.indicator (inhomogeneousWeight p) G) := fun G ↦ by
    by_cases hG : G ∈ S <;> simp [hG]
  simp_rw [hind]
  rw [← ENNReal.ofReal_sum_of_nonneg fun G _ ↦
    Set.indicator_nonneg (fun G' _ ↦ inhomogeneousWeight_nonneg p G') G]
  congr 1
  let a : Sym2 V → ℝ := fun e ↦ if e ∈ B then 0 else (p e : ℝ)
  let b : Sym2 V → ℝ := fun e ↦ if e ∈ A then 0 else 1 - (p e : ℝ)
  have hterm : ∀ G : SimpleGraph V, S.indicator (inhomogeneousWeight p) G =
      ∏ e ∈ nonDiagSym2Finset V,
        @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e) := by
    intro G
    by_cases hG : G ∈ S
    · rw [Set.indicator_of_mem hG, inhomogeneousWeight_def]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ G.edgeSet
      · simp [he, a, show e ∉ B from fun hB' ↦ hG.2 e hB' he]
      · simp [he, b, show e ∉ A from fun hA' ↦ he (hG.1 e hA')]
    · rw [Set.indicator_of_notMem hG]
      have hfail : (∃ e ∈ A, e ∉ G.edgeSet) ∨ (∃ e ∈ B, e ∈ G.edgeSet) := by
        by_contra hnone; push Not at hnone; exact hG hnone
      rcases hfail with ⟨e, heA, heG⟩ | ⟨e, heB, heG⟩
      · exact (Finset.prod_eq_zero (mem_nonDiagSym2Finset_iff.mpr (hA e heA))
          (by simp [heG, b, heA])).symm
      · exact (Finset.prod_eq_zero (mem_nonDiagSym2Finset_iff.mpr (hB e heB))
          (by simp [heG, a, heB])).symm
  simp_rw [hterm]
  rw [sum_prod_ite_mem_edgeSet, ← Finset.prod_subset
    (Finset.union_subset (fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hA e he))
      (fun e he ↦ mem_nonDiagSym2Finset_iff.mpr (hB e he)))]
  · rw [Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun e heA ↦ by
        simp [a, b, heA, Finset.disjoint_left.mp hdisj heA]
    · exact Finset.prod_congr rfl fun e heB ↦ by
        simp [a, b, heB, Finset.disjoint_right.mp hdisj heB]
  · intro e _ heAB
    simp [a, b, show e ∉ A from fun h ↦ heAB (Finset.mem_union_left B h),
      show e ∉ B from fun h ↦ heAB (Finset.mem_union_right A h)]

/-- Exact `ℝ≥0∞` marginal probability of a single non-diagonal edge `e` under
`inhomogeneousRandomMeasure V p`. -/
@[simp]
theorem inhomogeneousRandomMeasure_edge_mem {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    inhomogeneousRandomMeasure V p {G : SimpleGraph V | e ∈ G.edgeSet} =
      ENNReal.ofReal (p e : ℝ) := by
  simpa using inhomogeneousRandomMeasure_cylinder (V := V) p (A := {e}) (B := ∅)
    (fun _ he' ↦ (Finset.mem_singleton.mp he') ▸ he)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right {e})

/-- Exact real marginal probability of a single non-diagonal edge `e` under
`inhomogeneousRandomMeasure V p`. -/
@[simp]
theorem inhomogeneousRandomMeasure_real_edge_mem {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | e ∈ G.edgeSet} = (p e : ℝ) := by
  rw [measureReal_def, inhomogeneousRandomMeasure_edge_mem p he, ENNReal.toReal_ofReal
      (p e).property.1]

private lemma card_edgeFinset_inter_eq_ncard {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset (Sym2 V)) :
    (G.edgeFinset ∩ S).card = (G.edgeSet ∩ (S : Set (Sym2 V))).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_edgeFinset]

/-- Exact expected number of edges inside any finset `S` of non-diagonal pairs (`Set.ncard` form)
under `inhomogeneousRandomMeasure V p`. -/
theorem integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ S, (p e : ℝ) := by
  classical
  have hpoint : ∀ G : SimpleGraph V,
      ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) =
        ∑ e ∈ S, ({G' : SimpleGraph V | e ∈ G'.edgeSet}).indicator (1 : SimpleGraph V → ℝ) G := by
    intro G
    have hinter : G.edgeSet ∩ (S : Set (Sym2 V)) =
        ((S.filter (· ∈ G.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp [and_comm]
    rw [hinter, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun e heS ↦ by
    rw [integral_indicator_one (Set.toFinite _).measurableSet,
      inhomogeneousRandomMeasure_real_edge_mem p (hS e heS)]

/-- Exact expected number of edges in `G.edgeFinset ∩ S` for any finset `S` of non-diagonal pairs
under `inhomogeneousRandomMeasure V p`. -/
theorem integral_card_edgeFinset_inter_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, ((G.edgeFinset ∩ S).card : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ S, (p e : ℝ) := by
  simp_rw [card_edgeFinset_inter_eq_ncard]
  exact integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure p hS

/-- Exact expected total edge count `G.edgeSet.ncard` under `inhomogeneousRandomMeasure V p`. -/
theorem integral_ncard_edgeSet_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) := by
  have hEq : (fun G : SimpleGraph V ↦ (G.edgeSet.ncard : ℝ)) =
      fun G ↦ ((G.edgeSet ∩ (nonDiagSym2Finset V : Set (Sym2 V))).ncard : ℝ) := funext fun G ↦ by
    rw [Set.inter_eq_left.mpr fun e he ↦
      mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet he)]
  rw [hEq, integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure p
    (fun _ he ↦ mem_nonDiagSym2Finset_iff.mp he)]

/-- Almost-sure support containment: if `p` vanishes on every non-diagonal pair outside `allowed`,
then almost every graph sampled from `inhomogeneousRandomMeasure V p` has all edges in `allowed`.
-/
theorem ae_edgeSet_subset_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    {p : Sym2 V → unitInterval} {allowed : Finset (Sym2 V)}
    (hzero : ∀ e, ¬ e.IsDiag → e ∉ allowed → p e = 0) :
    ∀ᵐ G ∂(inhomogeneousRandomMeasure V p), ∀ e ∈ G.edgeSet, e ∈ allowed := by
  rw [ae_iff_inhomogeneousRandomMeasure]
  intro G hpos
  by_contra hnot
  exact hpos.ne' (inhomogeneousWeight_eq_zero_of_not_subset
    (allowed := (allowed : Set (Sym2 V))) (fun e hnd he ↦ hzero e hnd (by simpa using he))
    (by simpa [Set.subset_def] using hnot))

end MarginalsAndExpectations

/-! ### 5. Base-graph union model `G₀ ⊔ H` -/

section BaseGraphUnion

/-- Taking the graph union `H ↦ G₀ ⊔ H` with a fixed base graph `G₀` is measurable. -/
@[fun_prop]
theorem measurable_sup_left {V : Type*} (G₀ : SimpleGraph V) :
    Measurable (fun H : SimpleGraph V ↦ G₀ ⊔ H) :=
  measurable_iff_adj.mpr fun u v ↦ by
    simp only [sup_adj]; exact measurable_const.or (measurable_iff_adj.mp measurable_id u v)

/-- The base-graph union inhomogeneous random graph measure: sample `H` from
`inhomogeneousRandomMeasure V p` and return `G₀ ⊔ H`. -/
noncomputable def inhomogeneousSupRandomMeasure {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval) : Measure (SimpleGraph V) :=
  (inhomogeneousRandomMeasure V p).map (fun H ↦ G₀ ⊔ H)

/-- Definitional pushforward unfolding of `SimpleGraph.inhomogeneousSupRandomMeasure`. -/
theorem inhomogeneousSupRandomMeasure_def {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval) :
    inhomogeneousSupRandomMeasure G₀ p = (inhomogeneousRandomMeasure V p).map (fun H ↦ G₀ ⊔ H) :=
  rfl

/-- Evaluation of `inhomogeneousSupRandomMeasure G₀ p` on any event `A : Set (SimpleGraph V)`. -/
theorem inhomogeneousSupRandomMeasure_apply {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval) (A : Set (SimpleGraph V)) :
    inhomogeneousSupRandomMeasure G₀ p A =
      inhomogeneousRandomMeasure V p ((fun H ↦ G₀ ⊔ H) ⁻¹' A) :=
  Measure.map_apply (measurable_sup_left G₀) (Set.toFinite A).measurableSet

/-- `inhomogeneousSupRandomMeasure G₀ p` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureInhomogeneousSupRandomMeasure {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval) :
    IsProbabilityMeasure (inhomogeneousSupRandomMeasure G₀ p) :=
  ⟨by rw [inhomogeneousSupRandomMeasure_apply, Set.preimage_univ, measure_univ]⟩

/-- Almost every graph sampled from `inhomogeneousSupRandomMeasure G₀ p` contains `G₀` as a
subgraph. -/
theorem ae_le_inhomogeneousSupRandomMeasure {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval) :
    ∀ᵐ G ∂(inhomogeneousSupRandomMeasure G₀ p), G₀ ≤ G := by
  rw [inhomogeneousSupRandomMeasure_def,
    ae_map_iff (measurable_sup_left G₀).aemeasurable (Set.toFinite _).measurableSet]
  exact Filter.Eventually.of_forall fun _ ↦ le_sup_left

/-- Change-of-variables integration formula for `inhomogeneousSupRandomMeasure G₀ p`. -/
theorem integral_inhomogeneousSupRandomMeasure {V : Type*} [Fintype V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval) (f : SimpleGraph V → E) :
    ∫ G, f G ∂(inhomogeneousSupRandomMeasure G₀ p) =
      ∫ H, f (G₀ ⊔ H) ∂(inhomogeneousRandomMeasure V p) :=
  integral_map (measurable_sup_left G₀).aemeasurable
    (Integrable.of_finite (μ := inhomogeneousSupRandomMeasure G₀ p) (f := f)).aestronglyMeasurable

/-- Exact expected number of edges inside any non-diagonal finset `S` (`Set.ncard` form) under
`inhomogeneousSupRandomMeasure G₀ p`. -/
theorem integral_ncard_edgeSet_inter_inhomogeneousSupRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [Fintype G₀.edgeSet] (p : Sym2 V → unitInterval)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, ((G.edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) ∂(inhomogeneousSupRandomMeasure G₀ p) =
      ((G₀.edgeFinset ∩ S).card : ℝ) + ∑ e ∈ S \ G₀.edgeFinset, (p e : ℝ) := by
  rw [integral_inhomogeneousSupRandomMeasure]
  have hpoint : ∀ H : SimpleGraph V,
      (((G₀ ⊔ H).edgeSet ∩ (S : Set (Sym2 V))).ncard : ℝ) =
        ((G₀.edgeFinset ∩ S).card : ℝ) +
          ((H.edgeSet ∩ ((S \ G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V))).ncard : ℝ) := by
    intro H
    have hunion : (G₀ ⊔ H).edgeSet ∩ (S : Set (Sym2 V)) =
        (G₀.edgeSet ∩ (S : Set (Sym2 V))) ∪
          (H.edgeSet ∩ ((S \ G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V))) := by
      ext e
      simp only [edgeSet_sup, Set.mem_inter_iff, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff,
        mem_edgeFinset]
      tauto
    have hdisj : Disjoint (G₀.edgeSet ∩ (S : Set (Sym2 V)))
        (H.edgeSet ∩ ((S \ G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V))) :=
      Set.disjoint_left.mpr fun e he1 he2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp he2.2)).2 (mem_edgeFinset.mpr he1.1)
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ← card_edgeFinset_inter_eq_ncard, Nat.cast_add]
  simp_rw [hpoint]
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure p
      (fun e he ↦ hS e (Finset.mem_sdiff.mp he).1)]

/-- Exact expected number of edges in `G.edgeFinset ∩ S` under
`inhomogeneousSupRandomMeasure G₀ p` for any finset `S` of non-diagonal pairs: the deterministic
edges of `G₀` inside `S` plus the sum of `p e` over `e ∈ S \ G₀.edgeFinset`. -/
theorem integral_card_edgeFinset_inter_inhomogeneousSupRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] [∀ G : SimpleGraph V, Fintype G.edgeSet]
    (G₀ : SimpleGraph V) (p : Sym2 V → unitInterval)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, ((G.edgeFinset ∩ S).card : ℝ) ∂(inhomogeneousSupRandomMeasure G₀ p) =
      ((G₀.edgeFinset ∩ S).card : ℝ) + ∑ e ∈ S \ G₀.edgeFinset, (p e : ℝ) := by
  conv_lhs => simp only [card_edgeFinset_inter_eq_ncard]
  exact integral_ncard_edgeSet_inter_inhomogeneousSupRandomMeasure G₀ p hS

end BaseGraphUnion

/-! ### 6. Non-vacuity witness on `Fin 3` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial vertex type `Fin 3`: there exists an edge-probability
assignment `p : Sym2 (Fin 3) → unitInterval` whose inhomogeneous random graph law is distinct
from every homogeneous binomial random graph law `G(Fin 3, p₀)`. -/
theorem exists_inhomogeneousRandomMeasure_ne_binomialRandom :
    ∃ p : Sym2 (Fin 3) → unitInterval,
      ∀ p₀ : unitInterval, inhomogeneousRandomMeasure (Fin 3) p ≠ G(Fin 3, p₀) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Sym2 (Fin 3) → unitInterval := fun e ↦ if e = s((0 : Fin 3), 1) then half else 0
  refine ⟨p, fun p₀ hEq ↦ ?_⟩
  have h01 : ¬ (s((0 : Fin 3), 1)).IsDiag := by decide
  have h02 : ¬ (s((0 : Fin 3), 2)).IsDiag := by decide
  have hne : s((0 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
  have hm1 := congrArg (fun μ : Measure (SimpleGraph (Fin 3)) ↦
    μ {G : SimpleGraph (Fin 3) | s((0 : Fin 3), 1) ∈ G.edgeSet}) hEq
  have hm2 := congrArg (fun μ : Measure (SimpleGraph (Fin 3)) ↦
    μ {G : SimpleGraph (Fin 3) | s((0 : Fin 3), 2) ∈ G.edgeSet}) hEq
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
    inhomogeneousRandomMeasure_edge_mem p h01,
    inhomogeneousRandomMeasure_edge_mem (fun _ ↦ p₀) h01] at hm1
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
    inhomogeneousRandomMeasure_edge_mem p h02,
    inhomogeneousRandomMeasure_edge_mem (fun _ ↦ p₀) h02] at hm2
  have hreal := congrArg ENNReal.toReal (hm1.trans hm2.symm)
  simp [p, half, hne] at hreal

end Witnesses

end SimpleGraph
