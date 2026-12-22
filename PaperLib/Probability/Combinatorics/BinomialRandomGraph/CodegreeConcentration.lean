module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Codegree Laws, Sub-Gaussian Concentration, and Diameter Two in `G(V, p)`

This module establishes the exact marginal binomial laws and moments of common-neighbor counts
(codegrees), vertex degrees, and total edge counts in the binomial Erdős–Rényi random graph
`G(V, p)`, proves non-asymptotic two-sided Hoeffding sub-Gaussian concentration bounds and uniform
`√(n log n)` asymptotic fluctuations on `Fin n`, and proves the Klee–Larman / Bollobás diameter-two
theorem for `G(Fin n, p)` with fixed `p ∈ (0, 1)`.

## Main declarations

- Marginal binomial laws & codegree moments:
  `SimpleGraph.hasLaw_neighborSet_ncard_binomialRandom`,
  `SimpleGraph.hasLaw_edgeSet_ncard_binomialRandom`,
  `SimpleGraph.hasLaw_commonNeighbors_ncard_binomialRandom`,
  `SimpleGraph.integral_commonNeighbors_ncard_binomialRandom`,
  `SimpleGraph.variance_commonNeighbors_ncard_binomialRandom`.
- Hoeffding concentration & `Fin n` fluctuations:
  `SimpleGraph.binomialRandom_real_abs_neighborSet_ncard_sub_ge_le`,
  `SimpleGraph.binomialRandom_real_exists_abs_neighborSet_ncard_sub_ge_le`,
  `SimpleGraph.binomialRandom_real_abs_commonNeighbors_ncard_sub_ge_le`,
  `SimpleGraph.binomialRandom_real_exists_abs_commonNeighbors_ncard_sub_ge_le`,
  `SimpleGraph.binomialRandom_real_abs_edgeSet_ncard_sub_ge_le_exp_div_sq`,
  `SimpleGraph.tendsto_binomialRandom_real_forall_abs_neighborSet_ncard_sub_le`,
  `SimpleGraph.tendsto_binomialRandom_real_forall_abs_commonNeighbors_sub_le`,
  `SimpleGraph.tendsto_binomialRandom_real_abs_two_mul_edgeSet_ncard_sub_le`.
- Klee–Larman / Bollobás diameter two & sharpness:
  `SimpleGraph.connected_and_diam_eq_two_of_commonNeighbors_nonempty`,
  `SimpleGraph.tendsto_binomialRandom_real_ne_top`,
  `SimpleGraph.tendsto_binomialRandom_real_forall_commonNeighbors_nonempty`,
  `SimpleGraph.tendsto_binomialRandom_real_connected_and_diam_eq_two`,
  `SimpleGraph.binomialRandom_real_diam_eq_two_zero`,
  `SimpleGraph.binomialRandom_real_diam_eq_two_one`,
  `SimpleGraph.exists_nontrivial_binomialRandom_codegree_diam_witness`.

## References

* Andrea Ottolini, Stefan Steinerberger, *Concentration of Hitting Times in Erd\"os-R\'enyi
  graphs*, arXiv:2304.04289 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Filter MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

/-! ### 1. Marginal binomial laws and exact codegree moments -/

section CodegreeLaw

/-- **Exact binomial neighbor-count marginal**: on any finite vertex type `V` (without any
`DecidableRel` hypothesis), the random neighbor-set cardinality `G ↦ (G.neighborSet v).ncard` under
`G(V, p)` has exact law `Bin(Fintype.card V - 1, p)`. -/
theorem hasLaw_neighborSet_ncard_binomialRandom {V : Type*} [Fintype V] (v : V)
    (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ (G.neighborSet v).ncard)
      Bin(Fintype.card V - 1, p) G(V, p) := by
  classical
  have heq : (fun G : SimpleGraph V ↦ (G.neighborSet v).ncard) =
      fun G ↦ G.degree v := funext fun G ↦ G.ncard_neighborSet v
  rw [heq]
  exact hasLaw_degree_binomialRandom v p

/-- **Exact binomial edge-count marginal**: on any finite vertex type `V`, the total edge count
`G ↦ G.edgeSet.ncard` under `G(V, p)` has exact law `Bin((Fintype.card V).choose 2, p)`. -/
theorem hasLaw_edgeSet_ncard_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
      Bin((Fintype.card V).choose 2, p) G(V, p) := by
  refine ⟨(measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton k),
    binomial_real_singleton]
  change (G(V, p)).real {G : SimpleGraph V | G.edgeSet.ncard = k} = _
  rw [binomialRandom_real_edgeSet_ncard_eq]
  split_ifs with hk
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private def wedgeGraph {V : Type*} [DecidableEq V] (u v : V) (s : Finset V) : SimpleGraph V :=
  fromEdgeSet (((s.image fun w ↦ s(u, w)) ∪ (s.image fun w ↦ s(v, w)) : Finset (Sym2 V)) :
    Set (Sym2 V))

private lemma edgeSet_wedgeGraph {V : Type*} [DecidableEq V] {u v : V} {s : Finset V}
    (hu : u ∉ s) (hv : v ∉ s) :
    (wedgeGraph u v s).edgeSet =
      (((s.image fun w ↦ s(u, w)) ∪ (s.image fun w ↦ s(v, w)) : Finset (Sym2 V)) :
        Set (Sym2 V)) := by
  have hdisj : Disjoint
      (((s.image fun w ↦ s(u, w)) ∪ (s.image fun w ↦ s(v, w)) : Finset (Sym2 V)) : Set (Sym2 V))
      Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heu | hev
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp heu
      exact hu ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hev
      exact hv ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw)
  rw [wedgeGraph, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]

private lemma wedge_edge_ncard {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) {s : Finset V}
    (hu : u ∉ s) (hv : v ∉ s) :
    (wedgeGraph u v s).edgeSet.ncard = 2 * s.card := by
  rw [edgeSet_wedgeGraph hu hv, Set.ncard_coe_finset]
  have hdisj : Disjoint (s.image fun w ↦ s(u, w)) (s.image fun w ↦ s(v, w)) := by
    rw [Finset.disjoint_left]
    intro e heu hev
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp heu
    obtain ⟨w₂, _, hs⟩ := Finset.mem_image.mp hev
    rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact huv h.symm
    · exact hv (h.symm ▸ hw₁)
  have hinj_u : Set.InjOn (fun w : V ↦ s(u, w)) s := fun _ _ _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hinj_v : Set.InjOn (fun w : V ↦ s(v, w)) s := fun _ _ _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj_u,
    Finset.card_image_of_injOn hinj_v, two_mul]

/-- **Exact binomial codegree law**: on any finite vertex type `V`, for any two distinct vertices
`u ≠ v` and any edge probability `p : unitInterval`, the common-neighbor count
`G ↦ (G.commonNeighbors u v).ncard` under `G(V, p)` follows the binomial distribution
`Bin(Fintype.card V - 2, p ^ 2)`. -/
theorem hasLaw_commonNeighbors_ncard_binomialRandom {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ (G.commonNeighbors u v).ncard)
      Bin(Fintype.card V - 2, ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ (nonneg p) (le_one p)⟩)
      G(V, p) := by
  classical
  let q : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ (nonneg p) (le_one p)⟩
  let R : Finset V := (Finset.univ.erase u).erase v
  have hR_card : R.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]
  have hR_mem : ∀ {w : V}, w ∈ R ↔ w ≠ u ∧ w ≠ v := fun {w} ↦ by
    simp only [R, Finset.mem_erase, Finset.mem_univ]
    tauto
  let f : R → SimpleGraph V → ℕ := fun w G ↦
    if G.Adj u w.val ∧ G.Adj v w.val then 1 else 0
  have hncard : ∀ G : SimpleGraph V, (G.commonNeighbors u v).ncard = ∑ w : R, f w G := fun G ↦ by
    have hfin : (G.commonNeighbors u v).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have hsub : hfin.toFinset = R.filter (fun w ↦ G.Adj u w ∧ G.Adj v w) := by
      ext w
      simp only [Set.Finite.mem_toFinset, mem_commonNeighbors, Finset.mem_filter, hR_mem]
      exact ⟨fun ⟨huw, hvw⟩ ↦ ⟨⟨(G.ne_of_adj huw).symm, (G.ne_of_adj hvw).symm⟩, huw, hvw⟩,
        fun h ↦ h.2⟩
    rw [hsub, Finset.card_filter]
    exact (Finset.sum_coe_sort R (fun w ↦ if G.Adj u w ∧ G.Adj v w then 1 else 0)).symm
  have hindep : iIndepFun f G(V, p) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    induction S using Finset.induction with
    | empty => simp
    | insert a T haT ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert haT]
      let B_a : Set (Sym2 V) := {s(u, a.val), s(v, a.val)}
      let B_T : Set (Sym2 V) := ⋃ b ∈ T, ({s(u, b.val), s(v, b.val)} : Set (Sym2 V))
      have hdisj : Disjoint B_a B_T := Set.disjoint_iUnion₂_right.mpr fun b hbT ↦ by
        have hab : a.val ≠ b.val := fun h ↦ haT ((Subtype.ext h) ▸ hbT)
        have ha_ne := hR_mem.mp a.property; have hb_ne := hR_mem.mp b.property
        rw [Set.disjoint_left]
        rintro e (rfl | rfl) (heb | heb)
        · exact (Sym2.eq_iff.mp heb).elim (fun h ↦ hab h.2) fun h ↦ hb_ne.1 h.1.symm
        · exact (Sym2.eq_iff.mp heb).elim (fun h ↦ huv h.1) fun h ↦ hb_ne.1 h.1.symm
        · exact (Sym2.eq_iff.mp heb).elim (fun h ↦ huv h.1.symm) fun h ↦ ha_ne.1 h.2
        · exact (Sym2.eq_iff.mp heb).elim (fun h ↦ hab h.2) fun h ↦ hb_ne.2 h.1.symm
      let E₁ : Set (Set (Sym2 V)) := fromEdgeSet ⁻¹' (f a ⁻¹' sets a)
      let E₂ : Set (Set (Sym2 V)) := fromEdgeSet ⁻¹' (⋂ b ∈ T, f b ⁻¹' sets b)
      have hadj_iff : ∀ (w : R) (S₀ V₀ : Set (Sym2 V)), s(u, w.val) ∈ V₀ → s(v, w.val) ∈ V₀ →
          f w (fromEdgeSet (S₀ ∩ V₀)) = f w (fromEdgeSet S₀) := fun w S₀ V₀ huV hvV ↦ by
        simp only [f, fromEdgeSet_adj, Set.mem_inter_iff, huV, hvV, and_true]
      have hE₁ : (fun S₀ : Set (Sym2 V) ↦ S₀ ∩ B_a) ⁻¹' E₁ = E₁ := by
        ext S₀; simp only [E₁, Set.mem_preimage]
        rw [hadj_iff a S₀ B_a (by simp [B_a]) (by simp [B_a])]
      have hE₂ : (fun S₀ : Set (Sym2 V) ↦ S₀ ∩ B_T) ⁻¹' E₂ = E₂ := by
        ext S₀; simp only [E₂, Set.mem_preimage, Set.mem_iInter]
        exact forall₂_congr fun b hbT ↦ by
          rw [hadj_iff b S₀ B_T (Set.mem_biUnion hbT (by simp)) (Set.mem_biUnion hbT (by simp))]
      have hind_ber := (ProbabilityTheory.indepFun_inter_setBernoulli
        (Sym2.diagSetᶜ : Set (Sym2 V)) p hdisj).measure_inter_preimage_eq_mul E₁ E₂
          (measurable_fromEdgeSet (Set.toFinite _).measurableSet)
          (measurable_fromEdgeSet (Set.toFinite _).measurableSet)
      rw [hE₁, hE₂] at hind_ber
      have hmap : ∀ A : Set (SimpleGraph V), MeasurableSet A →
          G(V, p) A = setBer(Sym2.diagSetᶜ, p) (fromEdgeSet ⁻¹' A) := fun A hA ↦ by
        rw [binomialRandom_eq_map, Measure.map_apply measurable_fromEdgeSet hA]
      rw [hmap _ (Set.toFinite _).measurableSet,
        hmap (f a ⁻¹' sets a) (Set.toFinite _).measurableSet, Set.preimage_inter, hind_ber,
        ← hmap (⋂ b ∈ T, f b ⁻¹' sets b) (Set.toFinite _).measurableSet,
        ih (fun b hb ↦ hsets b (Finset.mem_insert_of_mem hb))]
  have hmarginal : ∀ w : R, HasLaw (f w) Ber((1 : ℕ), 0, q) G(V, p) := fun w ↦ by
    have hw_ne := hR_mem.mp w.property
    refine ⟨(measurable_of_fintype_simpleGraph _).aemeasurable,
      Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_measureReal_apply (measurable_of_fintype_simpleGraph _) (measurableSet_singleton k)]
    have hprob1 : (G(V, p)).real {G : SimpleGraph V | G.Adj u w.val ∧ G.Adj v w.val} =
        (q : ℝ) := by
      have hw_u : u ∉ ({w.val} : Finset V) := by simp [hw_ne.1.symm]
      have hw_v : v ∉ ({w.val} : Finset V) := by simp [hw_ne.2.symm]
      have heq : {G : SimpleGraph V | G.Adj u w.val ∧ G.Adj v w.val} =
          {G : SimpleGraph V | wedgeGraph u v {w.val} ≤ G} := by
        ext G; simp [← edgeSet_subset_edgeSet, edgeSet_wedgeGraph hw_u hw_v, Set.insert_subset_iff]
      rw [heq, binomialRandom_real_le p (Set.toFinite _), wedge_edge_ncard huv hw_u hw_v]; simp [q]
    by_cases hk1 : k = 1
    · subst hk1
      rw [show f w ⁻¹' ({1} : Set ℕ) = {G | G.Adj u w.val ∧ G.Adj v w.val} by ext G; simp [f],
        hprob1,
        bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)]
    · by_cases hk0 : k = 0
      · subst hk0
        rw [show f w ⁻¹' ({0} : Set ℕ) = {G | G.Adj u w.val ∧ G.Adj v w.val}ᶜ by ext G; simp [f],
          probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, hprob1,
          bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by simp) rfl]
      · have hset : f w ⁻¹' ({k} : Set ℕ) = ∅ := by
          ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, f]; split_ifs <;> omega
        rw [hset, measureReal_empty, bernoulliMeasure_real_apply_of_notMem_of_notMem q
          (measurableSet_singleton k) (Ne.symm hk1) (Ne.symm hk0)]
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hmarginal
  rw [Fintype.card_coe, hR_card] at hsum; simpa [funext hncard] using hsum

/-- **Expected codegree under `G(V, p)`**: for any two distinct vertices `u ≠ v` of a finite vertex
type `V`, `E[(G.commonNeighbors u v).ncard] = (|V| - 2) * p ^ 2`. -/
theorem integral_commonNeighbors_ncard_binomialRandom {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) :
    ∫ G, ((G.commonNeighbors u v).ncard : ℝ) ∂G(V, p) =
      ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  let q : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ (nonneg p) (le_one p)⟩
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, Fintype.card V - 2, q)
      Bin(Fintype.card V - 2, q) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw := hcast.fun_comp (hasLaw_commonNeighbors_ncard_binomialRandom huv p)
  simpa [q, mul_comm] using integral_of_hasLaw_binomial hlaw

/-- **Codegree variance under `G(V, p)`**: for any two distinct vertices `u ≠ v` of a finite vertex
type `V`, `Var[(G.commonNeighbors u v).ncard] = (|V| - 2) * p ^ 2 * (1 - p ^ 2)`. -/
theorem variance_commonNeighbors_ncard_binomialRandom {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) :
    Var[fun G : SimpleGraph V ↦ ((G.commonNeighbors u v).ncard : ℝ); G(V, p)] =
      ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ) ^ 2) := by
  let q : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ (nonneg p) (le_one p)⟩
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, Fintype.card V - 2, q)
      Bin(Fintype.card V - 2, q) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw := hcast.fun_comp (hasLaw_commonNeighbors_ncard_binomialRandom huv p)
  have hvar := TauCeti.Probability.variance_of_hasLaw_binomial hlaw
  simpa only [q] using hvar.trans (by ring)

end CodegreeLaw

/-! ### 2. Two-sided Hoeffding concentration for degrees, codegrees, and edge counts -/

section HoeffdingConcentration

private lemma binomial_real_abs_sub_ge_le_hoeffding (m : ℕ) (p : unitInterval) {t : ℝ}
    (ht : 0 ≤ t) {M : ℝ} (hmM : (m : ℝ) ≤ M) :
    Bin(m, p).real {k : ℕ | t ≤ |(k : ℝ) - (m : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 / M) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hsub : {k : ℕ | t ≤ |(k : ℝ) - ((0 : ℕ) : ℝ) * (p : ℝ)|} ⊆ ({0} : Set ℕ)ᶜ := by
        intro k hk; simp only [Nat.cast_zero, zero_mul, sub_zero, Set.mem_ofPred_eq] at hk
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rintro rfl; simp only [Nat.cast_zero, abs_zero] at hk; linarith
      have hc : Bin(0, p).real ({0} : Set ℕ)ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero, pow_zero,
          sub_self]
      have hnull : Bin(0, p).real {k : ℕ | t ≤ |(k : ℝ) - ((0 : ℕ) : ℝ) * (p : ℝ)|} = 0 :=
        le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans_eq hc) measureReal_nonneg
      rw [hnull]; positivity
    · let μ : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, p)
      let Z : Fin m → (Fin m → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) - (p : ℝ)
      have hindep : iIndepFun Z μ := by
        simpa [Z, Function.comp_def] using (iIndepFun_eval_pi_bernoulliMeasure (Fin m) p).comp
          (fun _ k ↦ (k : ℝ) - (p : ℝ)) (fun _ ↦ Measurable.of_discrete)
      have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          HasSubgaussianMGF (Z i) ((1 : ℝ≥0) / 4) μ := fun i _ ↦ by
        have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin m ↦ p) i
        have hmean : μ[fun ω : Fin m → ℕ ↦ (ω i : ℝ)] = (p : ℝ) :=
          TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw
        have hIcc : ∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
            measurableSet_setOfPred.mp isClosed_Icc.measurableSet
          rw [hlaw.ae_iff hm, ae_iff]
          exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
            (by simp) (by simp)
        have h0 := hasSubgaussianMGF_of_mem_Icc hlaw.aemeasurable hIcc
        rwa [hmean, show ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) / 4 by ext; norm_num] at h0
      have hsum_sg : HasSubgaussianMGF (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, Z i ω)
          ((m : ℝ≥0) / 4) μ := by
        have h := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
        rwa [show (∑ _i ∈ (Finset.univ : Finset (Fin m)), ((1 : ℝ≥0) / 4)) = (m : ℝ≥0) / 4 by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ext; push_cast; ring] at h
      have hlaw_sum : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, p) μ := by
        simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin m) p
      have hev : Bin(m, p).real {k : ℕ | t ≤ |(k : ℝ) - (m : ℝ) * (p : ℝ)|} =
          μ.real {ω : Fin m → ℕ | t ≤ |∑ i : Fin m, Z i ω|} := by
        rw [← hlaw_sum.measureReal_eq
          (p := fun k : ℕ ↦ t ≤ |(k : ℝ) - (m : ℝ) * (p : ℝ)|) MeasurableSet.of_discrete]
        congr 1; ext ω; simp [Z, Finset.sum_sub_distrib]
      rw [hev]
      have hunion : {ω : Fin m → ℕ | t ≤ |∑ i : Fin m, Z i ω|} ⊆
          {ω : Fin m → ℕ | t ≤ ∑ i : Fin m, Z i ω} ∪
          {ω : Fin m → ℕ | t ≤ -(∑ i : Fin m, Z i ω)} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω
        rcases le_abs.mp hω with h | h
        · exact Set.mem_union_left _ h
        · exact Set.mem_union_right _ h
      have halg : -t ^ 2 / (2 * (((m : ℝ≥0) / 4 : ℝ≥0) : ℝ)) = -2 * t ^ 2 / (m : ℝ) := by
        have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
        push_cast; field_simp [hm_ne]; ring
      have hmon : -2 * t ^ 2 / (m : ℝ) ≤ -2 * t ^ 2 / M := by
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * t ^ 2)
          (Nat.cast_pos.mpr hm_pos) hmM
        linarith [show -(2 * t ^ 2 / M) = -2 * t ^ 2 / M by ring,
          show -(2 * t ^ 2 / (m : ℝ)) = -2 * t ^ 2 / (m : ℝ) by ring]
      calc μ.real {ω : Fin m → ℕ | t ≤ |∑ i : Fin m, Z i ω|}
          ≤ μ.real {ω | t ≤ ∑ i : Fin m, Z i ω} + μ.real {ω | t ≤ -(∑ i : Fin m, Z i ω)} :=
            (measureReal_mono hunion (measure_ne_top _ _)).trans (measureReal_union_le _ _)
        _ ≤ Real.exp (-2 * t ^ 2 / (m : ℝ)) + Real.exp (-2 * t ^ 2 / (m : ℝ)) := by
            rw [← halg]; exact add_le_add (hsum_sg.measure_ge_le ht) (hsum_sg.neg.measure_ge_le ht)
        _ = 2 * Real.exp (-2 * t ^ 2 / (m : ℝ)) := by ring
        _ ≤ 2 * Real.exp (-2 * t ^ 2 / M) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmon) zero_le_two

private lemma measureReal_abs_sub_ge_le_hoeffding_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {m : ℕ} {p : unitInterval} {t M : ℝ}
    (hX : HasLaw X Bin(m, p) P) (ht : 0 ≤ t) (hmM : (m : ℝ) ≤ M) :
    P.real {ω | t ≤ |(X ω : ℝ) - (m : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 / M) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ t ≤ |(k : ℝ) - (m : ℝ) * (p : ℝ)|)
    MeasurableSet.of_discrete]
  exact binomial_real_abs_sub_ge_le_hoeffding m p ht hmM

/-- **Single-vertex Hoeffding degree concentration**: on any finite vertex type `V`, for every
vertex `v : V`, edge probability `p : unitInterval`, and threshold `0 ≤ t`,
`P(|(G.neighborSet v).ncard - (|V| - 1) * p| ≥ t) ≤ 2 * exp (-2 * t ^ 2 / |V|)`. -/
theorem binomialRandom_real_abs_neighborSet_ncard_sub_ge_le {V : Type*} [Fintype V]
    (v : V) (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (G(V, p)).real
        {G : SimpleGraph V |
          t ≤ |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) :=
  measureReal_abs_sub_ge_le_hoeffding_of_hasLaw_binomial
    (hasLaw_neighborSet_ncard_binomialRandom v p) ht
    (by exact_mod_cast Nat.sub_le (Fintype.card V) 1)

/-- **Uniform Hoeffding degree concentration**: on any finite vertex type `V`, for every
`p : unitInterval` and `0 ≤ t`,
`P(∃ v : V, |(G.neighborSet v).ncard - (|V| - 1) * p| ≥ t) ≤ 2 * |V| * exp (-2 * t ^ 2 / |V|)`. -/
theorem binomialRandom_real_exists_abs_neighborSet_ncard_sub_ge_le {V : Type*} [Fintype V]
    (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (G(V, p)).real
        {G : SimpleGraph V | ∃ v : V,
          t ≤ |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} ≤
      2 * (Fintype.card V : ℝ) * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) := by
  have heq : {G : SimpleGraph V | ∃ v : V,
        t ≤ |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} =
      ⋃ v ∈ (Finset.univ : Finset V),
        {G : SimpleGraph V |
          t ≤ |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} := by
    ext G; simp
  rw [heq]
  calc (G(V, p)).real _
      ≤ ∑ v : V, (G(V, p)).real {G : SimpleGraph V |
          t ≤ |((G.neighborSet v).ncard : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v : V, 2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ binomialRandom_real_abs_neighborSet_ncard_sub_ge_le v p ht
    _ = 2 * (Fintype.card V : ℝ) * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Single-pair Hoeffding codegree concentration**: on any finite vertex type `V`, for distinct
vertices `u ≠ v`, edge probability `p : unitInterval`, and `0 ≤ t`,
`P(|(G.commonNeighbors u v).ncard - (|V| - 2) * p ^ 2| ≥ t) ≤ 2 * exp (-2 * t ^ 2 / |V|)`. -/
theorem binomialRandom_real_abs_commonNeighbors_ncard_sub_ge_le {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (G(V, p)).real
        {G : SimpleGraph V |
          t ≤ |((G.commonNeighbors u v).ncard : ℝ) -
            ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2|} ≤
      2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) :=
  measureReal_abs_sub_ge_le_hoeffding_of_hasLaw_binomial
    (hasLaw_commonNeighbors_ncard_binomialRandom huv p) ht
    (by exact_mod_cast Nat.sub_le (Fintype.card V) 2)

/-- **Uniform Hoeffding codegree concentration**: on any finite vertex type `V`, for every
`p : unitInterval` and `0 ≤ t`,
`P(∃ u v : V, u ≠ v ∧ |(G.commonNeighbors u v).ncard - (|V| - 2) * p ^ 2| ≥ t) ≤
  2 * |V| ^ 2 * exp (-2 * t ^ 2 / |V|)`. -/
theorem binomialRandom_real_exists_abs_commonNeighbors_ncard_sub_ge_le {V : Type*} [Fintype V]
    (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (G(V, p)).real
        {G : SimpleGraph V | ∃ u v : V, u ≠ v ∧
          t ≤ |((G.commonNeighbors u v).ncard : ℝ) -
            ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2|} ≤
      2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) := by
  classical
  let P_pair : V × V → Set (SimpleGraph V) := fun uv ↦
    if uv.1 ≠ uv.2 then
      {G : SimpleGraph V |
        t ≤ |((G.commonNeighbors uv.1 uv.2).ncard : ℝ) -
          ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2|}
    else ∅
  have hsub : {G : SimpleGraph V | ∃ u v : V, u ≠ v ∧
        t ≤ |((G.commonNeighbors u v).ncard : ℝ) -
          ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2|} ⊆
      ⋃ uv ∈ (Finset.univ : Finset (V × V)), P_pair uv := fun _ ⟨u, v, huv, hG⟩ ↦
    Set.mem_biUnion (Finset.mem_univ (u, v)) (by simpa [P_pair, huv] using hG)
  have hterm : ∀ uv : V × V,
      (G(V, p)).real (P_pair uv) ≤ 2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) := fun uv ↦ by
    dsimp only [P_pair]; split_ifs with huv
    · exact binomialRandom_real_abs_commonNeighbors_ncard_sub_ge_le huv p ht
    · rw [measureReal_empty]; positivity
  calc (G(V, p)).real _ ≤ ∑ uv : V × V, (G(V, p)).real (P_pair uv) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _uv : V × V, 2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) :=
        Finset.sum_le_sum fun uv _ ↦ hterm uv
    _ = 2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * t ^ 2 / (Fintype.card V : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]; ring

/-- **Total edge-count Hoeffding concentration**: on any finite vertex type `V`, for every
`p : unitInterval` and `0 ≤ t`,
`P(|G.edgeSet.ncard - C(|V|, 2) * p| ≥ t) ≤ 2 * exp (-4 * t ^ 2 / |V| ^ 2)`. -/
theorem binomialRandom_real_abs_edgeSet_ncard_sub_ge_le_exp_div_sq {V : Type*} [Fintype V]
    (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (G(V, p)).real
        {G : SimpleGraph V |
          t ≤ |(G.edgeSet.ncard : ℝ) - ((Fintype.card V).choose 2 : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-4 * t ^ 2 / ((Fintype.card V : ℝ) ^ 2)) := by
  set n := Fintype.card V
  have hchoose_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    linarith [show (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) by exact_mod_cast hnat]
  refine (measureReal_abs_sub_ge_le_hoeffding_of_hasLaw_binomial
    (hasLaw_edgeSet_ncard_binomialRandom (V := V) p) ht hchoose_le).trans_eq ?_
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    congr 2; field_simp [hn_ne]; ring

private lemma tendsto_pow_mul_exp_neg_eight_log_zero (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ k * Real.exp (-8 * Real.log (n : ℝ))) atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [show -8 * Real.log (n : ℝ) = -(8 * Real.log (n : ℝ)) by ring, Real.exp_neg,
    show (8 : ℝ) * Real.log (n : ℝ) = ((8 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
    Real.exp_natCast_mul, Real.exp_log hn_pos]
  calc 2 * (n : ℝ) ^ k * ((n : ℝ) ^ 8)⁻¹
      ≤ 2 * (n : ℝ) ^ k * ((n : ℝ) ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hn_pos _) (pow_le_pow_right₀ hn1r (by omega))) (by positivity)
    _ = 2 * (1 / (n : ℝ)) := by
        rw [pow_succ, mul_inv, mul_assoc, ← mul_assoc ((n : ℝ) ^ k),
          mul_inv_cancel₀ (pow_pos hn_pos k).ne', one_mul, one_div]

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he_lt_3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := (Real.log_lt_log (Real.exp_pos 1) he_lt_3).le
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn3

private lemma two_le_sqrt_mul_log_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le (by omega)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma tendsto_binomialRandom_real_of_compl_zero {p : unitInterval}
    {E : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (h0 : Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real (E n)ᶜ) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real (E n)) atTop (nhds 1) := by
  have hcompl : ∀ n : ℕ,
      (G(Fin n, p)).real (E n) = 1 - (G(Fin n, p)).real (E n)ᶜ := fun n ↦ by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub h0

private lemma neg_two_mul_two_sqrt_sq_div_eq {n : ℕ} (hn : 4 ≤ n) :
    -2 * (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 / (n : ℝ) = -8 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le (by omega : 3 ≤ n)]
  have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [show (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 =
      4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 by ring, hsq]
  field_simp [hn_pos.ne']; ring

/-- **Asymptotic uniform degree concentration on `Fin n`**: for every `p : unitInterval`,
`P(∀ v : Fin n, |(G.neighborSet v).ncard - n * p| ≤ 3 * √(n * log n)) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_real_forall_abs_neighborSet_ncard_sub_le (p : unitInterval) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∀ v : Fin n,
          |((G.neighborSet v).ncard : ℝ) - (n : ℝ) * (p : ℝ)| ≤
            3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      atTop (nhds 1) := by
  refine tendsto_binomialRandom_real_of_compl_zero <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_pow_mul_exp_neg_eight_log_zero 1 (by omega))
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
  have hsqrt2 := two_le_sqrt_mul_log_of_four_le hn4
  set s : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hshift : |(((n - 1 : ℕ) : ℝ) * (p : ℝ)) - (n : ℝ) * (p : ℝ)| ≤ 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show ((n : ℝ) - 1) * (p : ℝ) - (n : ℝ) * (p : ℝ) = -(p : ℝ) by ring, abs_neg,
      abs_of_nonneg (nonneg p)]; exact le_one p
  have hsub : ({G : SimpleGraph (Fin n) | ∀ v : Fin n,
        |((G.neighborSet v).ncard : ℝ) - (n : ℝ) * (p : ℝ)| ≤ 3 * s})ᶜ ⊆
      {G : SimpleGraph (Fin n) | ∃ v : Fin n,
        2 * s ≤ |((G.neighborSet v).ncard : ℝ) - ((n - 1 : ℕ) : ℝ) * (p : ℝ)|} := fun G hG ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨v, hv⟩ := hG
    have htri := abs_sub_le ((G.neighborSet v).ncard : ℝ)
      (((n - 1 : ℕ) : ℝ) * (p : ℝ)) ((n : ℝ) * (p : ℝ))
    exact ⟨v, by linarith⟩
  have hconc := binomialRandom_real_exists_abs_neighborSet_ncard_sub_ge_le (V := Fin n) p
    (t := 2 * s) (by positivity)
  simp only [Fintype.card_fin] at hconc
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hconc.trans_eq (by rw [neg_two_mul_two_sqrt_sq_div_eq hn4, pow_one]))

/-- **Asymptotic uniform codegree concentration on `Fin n`**: for every `p : unitInterval`,
`P(∀ u v : Fin n, u ≠ v → |(G.commonNeighbors u v).ncard - n * p ^ 2| ≤ 3 * √(n * log n)) → 1`
as `n → ∞`. -/
theorem tendsto_binomialRandom_real_forall_abs_commonNeighbors_sub_le (p : unitInterval) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∀ u v : Fin n, u ≠ v →
          |((G.commonNeighbors u v).ncard : ℝ) - (n : ℝ) * (p : ℝ) ^ 2| ≤
            3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      atTop (nhds 1) := by
  refine tendsto_binomialRandom_real_of_compl_zero <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_pow_mul_exp_neg_eight_log_zero 2 (by omega))
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
  have hsqrt2 := two_le_sqrt_mul_log_of_four_le hn4
  set s : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hp2_le1 : (p : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (nonneg p) (le_one p)
  have hshift : |(((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) - (n : ℝ) * (p : ℝ) ^ 2| ≤ 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
      show ((n : ℝ) - 2) * (p : ℝ) ^ 2 - (n : ℝ) * (p : ℝ) ^ 2 = -(2 * (p : ℝ) ^ 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]; linarith
  have hsub : ({G : SimpleGraph (Fin n) | ∀ u v : Fin n, u ≠ v →
        |((G.commonNeighbors u v).ncard : ℝ) - (n : ℝ) * (p : ℝ) ^ 2| ≤ 3 * s})ᶜ ⊆
      {G : SimpleGraph (Fin n) | ∃ u v : Fin n, u ≠ v ∧
        2 * s ≤ |((G.commonNeighbors u v).ncard : ℝ) - ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2|} :=
    fun G hG ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
      obtain ⟨u, v, huv, hv⟩ := hG
      have htri := abs_sub_le ((G.commonNeighbors u v).ncard : ℝ)
        (((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) ((n : ℝ) * (p : ℝ) ^ 2)
      exact ⟨u, v, huv, by linarith⟩
  have hconc := binomialRandom_real_exists_abs_commonNeighbors_ncard_sub_ge_le (V := Fin n) p
    (t := 2 * s) (by positivity)
  simp only [Fintype.card_fin] at hconc
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hconc.trans_eq (by rw [neg_two_mul_two_sqrt_sq_div_eq hn4]))

/-- **Asymptotic edge-count concentration on `Fin n`**: for every `p : unitInterval`,
`P(|2 * G.edgeSet.ncard - n ^ 2 * p| ≤ 4 * n * √(log n)) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_real_abs_two_mul_edgeSet_ncard_sub_le (p : unitInterval) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * (p : ℝ)| ≤
            4 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))})
      atTop (nhds 1) := by
  have hlim0 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-8 * Real.log (n : ℝ))) atTop (nhds 0) := by
    simpa [pow_zero, mul_one] using tendsto_pow_mul_exp_neg_eight_log_zero 0 (by omega)
  refine tendsto_binomialRandom_real_of_compl_zero <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim0
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  set L : ℝ := Real.sqrt (Real.log (n : ℝ))
  have hL1 : 1 ≤ L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
  have hL_sq : L ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (by linarith)
  have hchoose2 : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hreal : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [hreal, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hshift : |2 * (n.choose 2 : ℝ) * (p : ℝ) - (n : ℝ) ^ 2 * (p : ℝ)| ≤ (n : ℝ) := by
    rw [hchoose2, show (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) - (n : ℝ) ^ 2 * (p : ℝ) =
        -((n : ℝ) * (p : ℝ)) by ring, abs_neg, abs_of_nonneg (mul_nonneg hn_pos.le (nonneg p))]
    exact mul_le_of_le_one_right hn_pos.le (le_one p)
  have hsub : ({G : SimpleGraph (Fin n) |
        |2 * (G.edgeSet.ncard : ℝ) - (n : ℝ) ^ 2 * (p : ℝ)| ≤ 4 * (n : ℝ) * L})ᶜ ⊆
      {G : SimpleGraph (Fin n) | (3 / 2 : ℝ) * (n : ℝ) * L ≤
        |(G.edgeSet.ncard : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)|} := fun G hG ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
    have htri := abs_sub_le (2 * (G.edgeSet.ncard : ℝ))
      (2 * (n.choose 2 : ℝ) * (p : ℝ)) ((n : ℝ) ^ 2 * (p : ℝ))
    have h2abs : |2 * (G.edgeSet.ncard : ℝ) - 2 * (n.choose 2 : ℝ) * (p : ℝ)| =
        2 * |(G.edgeSet.ncard : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)| := by
      rw [show 2 * (G.edgeSet.ncard : ℝ) - 2 * (n.choose 2 : ℝ) * (p : ℝ) =
          2 * ((G.edgeSet.ncard : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)) by ring,
        abs_mul, abs_of_nonneg zero_le_two]
    linarith [le_mul_of_one_le_right hn_pos.le hL1]
  have hconc := binomialRandom_real_abs_edgeSet_ncard_sub_ge_le_exp_div_sq (V := Fin n) p
    (t := (3 / 2 : ℝ) * (n : ℝ) * L) (by positivity)
  simp only [Fintype.card_fin] at hconc
  have hexp_le : -4 * ((3 / 2 : ℝ) * (n : ℝ) * L) ^ 2 / (n : ℝ) ^ 2 ≤ -8 * Real.log (n : ℝ) := by
    have heq : -4 * ((3 / 2 : ℝ) * (n : ℝ) * L) ^ 2 / (n : ℝ) ^ 2 = -9 * Real.log (n : ℝ) := by
      rw [show ((3 / 2 : ℝ) * (n : ℝ) * L) ^ 2 = (9 / 4 : ℝ) * (n : ℝ) ^ 2 * L ^ 2 by ring, hL_sq]
      field_simp [hn_pos.ne']
    rw [heq]; linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))

end HoeffdingConcentration

/-! ### 3. Klee–Larman / Bollobás diameter-two theorem and boundary sharpness -/

section DiameterTwo

/-- **Deterministic sufficient condition for connectivity and diameter two**: if every pair of
distinct vertices of a graph `G` has a common neighbor and at least one pair of distinct vertices
is non-adjacent, then `G` is connected and satisfies `G.ediam = 2` and `G.diam = 2`. -/
theorem connected_and_diam_eq_two_of_commonNeighbors_nonempty {V : Type*} {G : SimpleGraph V}
    (hcn : ∀ u v : V, u ≠ v → (G.commonNeighbors u v).Nonempty)
    (hnadj : ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ ¬ G.Adj u₀ v₀) :
    G.Connected ∧ G.ediam = 2 ∧ G.diam = 2 := by
  obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := hnadj
  have : Nonempty V := ⟨u₀⟩
  have hediam_le : G.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
    by_cases huv : u = v
    · simp [huv]
    · by_cases hadj : G.Adj u v
      · rw [edist_eq_one_iff_adj.mpr hadj]; norm_num
      · rw [edist_eq_two_iff.mpr ⟨huv, hadj, hcn u v huv⟩]
  have hediam : G.ediam = 2 := le_antisymm hediam_le
    ((edist_eq_two_iff.mpr ⟨huv₀, hnadj₀, hcn u₀ v₀ huv₀⟩).symm.trans_le edist_le_ediam)
  exact ⟨G.connected_of_ediam_ne_top (by rw [hediam]; decide), hediam, by rw [diam, hediam]; rfl⟩

/-- **Asymptotic non-completeness**: for any `p : unitInterval` with `(p : ℝ) < 1`,
`P(G ≠ ⊤) → 1` under `G(Fin n, p)` as `n → ∞`. -/
theorem tendsto_binomialRandom_real_ne_top {p : unitInterval} (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real {G : SimpleGraph (Fin n) | G ≠ ⊤}) atTop (nhds 1) := by
  refine tendsto_binomialRandom_real_of_compl_zero <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (nonneg p) hp1)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
  have htop_ncard : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
      Fintype.card_fin]
  have hn_le_choose : n ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by omega : 0 < 2)]
    exact Nat.mul_le_mul_left n (by omega)
  rw [show ({G : SimpleGraph (Fin n) | G ≠ ⊤})ᶜ = {(⊤ : SimpleGraph (Fin n))} by ext G; simp,
    binomialRandom_real_singleton, Fintype.card_fin, htop_ncard, Nat.sub_self, pow_zero, mul_one]
  exact pow_le_pow_of_le_one (nonneg p) (le_one p) hn_le_choose

/-- **Asymptotic non-emptiness of all common neighborhoods**: for any `p : unitInterval` with
`0 < (p : ℝ)`, `P(∀ u v : Fin n, u ≠ v → (G.commonNeighbors u v).Nonempty) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_real_forall_commonNeighbors_nonempty {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∀ u v : Fin n, u ≠ v → (G.commonNeighbors u v).Nonempty})
      atTop (nhds 1) := by
  have hdecay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 ((p : ℝ) ^ 2) (sq_pos_of_pos hp0)
  have hseq : Tendsto (fun n : ℕ ↦ Real.exp (2 * (p : ℝ) ^ 2) *
      ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(p : ℝ) ^ 2 * (n : ℝ)))) atTop (nhds 0) := by
    simpa using (hdecay.comp tendsto_natCast_atTop_atTop).const_mul (Real.exp (2 * (p : ℝ) ^ 2))
  refine tendsto_binomialRandom_real_of_compl_zero <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hseq
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  let P_empty : Fin n × Fin n → Set (SimpleGraph (Fin n)) := fun uv ↦
    if uv.1 ≠ uv.2 then {G : SimpleGraph (Fin n) | (G.commonNeighbors uv.1 uv.2).ncard = 0} else ∅
  have hsub : ({G : SimpleGraph (Fin n) |
        ∀ u v : Fin n, u ≠ v → (G.commonNeighbors u v).Nonempty})ᶜ ⊆
      ⋃ uv ∈ (Finset.univ : Finset (Fin n × Fin n)), P_empty uv := fun G hG ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      Set.not_nonempty_iff_eq_empty] at hG
    obtain ⟨u, v, huv, hempty⟩ := hG
    exact Set.mem_biUnion (Finset.mem_univ (u, v)) (by simp [P_empty, huv, hempty])
  have hpair : ∀ uv : Fin n × Fin n,
      (G(Fin n, p)).real (P_empty uv) ≤ Real.exp (-((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := fun uv ↦ by
    dsimp only [P_empty]; split_ifs with huv
    · let q : unitInterval := ⟨(p : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ (nonneg p) (le_one p)⟩
      rw [(hasLaw_commonNeighbors_ncard_binomialRandom huv p).measureReal_eq
        (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
      change Bin(Fintype.card (Fin n) - 2, q).real {0} ≤ _
      rw [binomial_real_zero, Fintype.card_fin]
      calc (1 - (q : ℝ)) ^ (n - 2) ≤ Real.exp (-(q : ℝ)) ^ (n - 2) :=
            pow_le_pow_left₀ (sub_nonneg.mpr (le_one q))
              (by linarith [Real.add_one_le_exp (-(q : ℝ))]) _
        _ = Real.exp (-((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
            rw [← Real.exp_natCast_mul]; congr 1; dsimp [q]; ring
    · rw [measureReal_empty]; positivity
  calc (G(Fin n, p)).real _ ≤ ∑ uv : Fin n × Fin n, (G(Fin n, p)).real (P_empty uv) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _uv : Fin n × Fin n, Real.exp (-((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) :=
        Finset.sum_le_sum fun uv _ ↦ hpair uv
    _ = Real.exp (2 * (p : ℝ) ^ 2) * ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(p : ℝ) ^ 2 * (n : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, ← sq (n : ℝ), Nat.cast_sub hn2, Nat.cast_ofNat, Real.rpow_two,
          show -((n : ℝ) - 2) * (p : ℝ) ^ 2 =
            2 * (p : ℝ) ^ 2 + (-(p : ℝ) ^ 2 * (n : ℝ)) by ring, Real.exp_add]; ring

/-- **Klee–Larman / Bollobás diameter-two theorem**: for any fixed `p : unitInterval` with
`0 < (p : ℝ)` and `(p : ℝ) < 1`, almost surely as `n → ∞` the random graph `G(Fin n, p)` is
connected and has diameter `2`:
`Tendsto (fun n ↦ (G(Fin n, p)).real {G | G.Connected ∧ G.diam = 2}) atTop (nhds 1)`. -/
theorem tendsto_binomialRandom_real_connected_and_diam_eq_two {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | G.Connected ∧ G.diam = 2})
      atTop (nhds 1) := by
  let A : ∀ n, Set (SimpleGraph (Fin n)) := fun n ↦ {G | G ≠ ⊤}
  let B : ∀ n, Set (SimpleGraph (Fin n)) := fun n ↦
    {G | ∀ u v : Fin n, u ≠ v → (G.commonNeighbors u v).Nonempty}
  have hA0 : Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real (A n)ᶜ) atTop (nhds 0) := by
    have hc : ∀ n, (G(Fin n, p)).real (A n)ᶜ = 1 - (G(Fin n, p)).real (A n) := fun n ↦
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
    simp_rw [hc]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_binomialRandom_real_ne_top hp1)
  have hB0 : Tendsto (fun n : ℕ ↦ (G(Fin n, p)).real (B n)ᶜ) atTop (nhds 0) := by
    have hc : ∀ n, (G(Fin n, p)).real (B n)ᶜ = 1 - (G(Fin n, p)).real (B n) := fun n ↦
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
    simp_rw [hc]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_binomialRandom_real_forall_commonNeighbors_nonempty hp0)
  refine tendsto_binomialRandom_real_of_compl_zero <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa using hA0.add hB0)
  filter_upwards with n
  have hsub : ({G : SimpleGraph (Fin n) | G.Connected ∧ G.diam = 2})ᶜ ⊆ (A n)ᶜ ∪ (B n)ᶜ := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    obtain ⟨hne_top, hcn⟩ := hnot
    have hnadj : ∃ u₀ v₀ : Fin n, u₀ ≠ v₀ ∧ ¬ G.Adj u₀ v₀ := by
      by_contra hall
      push Not at hall
      exact hne_top (by ext u v; simp only [top_adj]; exact ⟨G.ne_of_adj, hall u v⟩)
    have hd := connected_and_diam_eq_two_of_commonNeighbors_nonempty hcn hnadj
    exact hG ⟨hd.1, hd.2.2⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Boundary sharpness at `p = 0`**: on any countable vertex type `V`, `G(V, 0)` assigns
probability `0` to `{G | G.diam = 2}`. -/
theorem binomialRandom_real_diam_eq_two_zero (V : Type*) [Countable V] :
    (G(V, 0)).real {G : SimpleGraph V | G.diam = 2} = 0 := by
  have hbot : (⊥ : SimpleGraph V) ∉ {G : SimpleGraph V | G.diam = 2} := by simp [diam_bot]
  have hnull : (Measure.dirac (⊥ : SimpleGraph V)) {G : SimpleGraph V | G.diam = 2} = 0 :=
    measure_mono_null (Set.subset_compl_singleton_iff.mpr hbot) (by simp)
  rw [binomialRandom_zero, measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Boundary sharpness at `p = 1`**: on any countable vertex type `V`, `G(V, 1)` assigns
probability `0` to `{G | G.diam = 2}`. -/
theorem binomialRandom_real_diam_eq_two_one (V : Type*) [Countable V] :
    (G(V, 1)).real {G : SimpleGraph V | G.diam = 2} = 0 := by
  have htop : (⊤ : SimpleGraph V) ∉ {G : SimpleGraph V | G.diam = 2} := by
    cases subsingleton_or_nontrivial V
    · simp [diam, ediam_eq_zero_of_subsingleton]
    · simp [diam_top]
  have hnull : (Measure.dirac (⊤ : SimpleGraph V)) {G : SimpleGraph V | G.diam = 2} = 0 :=
    measure_mono_null (Set.subset_compl_singleton_iff.mpr htop) (by simp)
  rw [binomialRandom_one, measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Concrete `[Nontrivial]` witness on `Fin 4` at `p = 1 / 2` and boundary failure at `0, 1`**:
certifies exact codegree expectation `1 / 2` and variance `3 / 8` for distinct vertices, positive
probability `(G(Fin 4, 1/2)).real {G | G.Connected ∧ G.diam = 2} ≥ 1 / 64 > 0` via the diamond graph
`⊤ \ edge 0 1`, non-vacuous sub-Gaussian tail upper bound `< 1`, and failure `(G(Fin 4, p)).real
{G | G.diam = 2} = 0` at both boundary endpoints `p = 0` and `p = 1`. -/
theorem exists_nontrivial_binomialRandom_codegree_diam_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    Nontrivial (Fin 4) ∧
    (0 : Fin 4) ≠ 1 ∧
    ∫ G, ((G.commonNeighbors (0 : Fin 4) 1).ncard : ℝ) ∂G(Fin 4, half) = 1 / 2 ∧
    Var[fun G : SimpleGraph (Fin 4) ↦
      ((G.commonNeighbors (0 : Fin 4) 1).ncard : ℝ); G(Fin 4, half)] = 3 / 8 ∧
    (G(Fin 4, half)).real
      {G : SimpleGraph (Fin 4) |
        (2 : ℝ) ≤ |((G.neighborSet (0 : Fin 4)).ncard : ℝ) - (3 : ℝ) * (half : ℝ)|} ≤
      2 * Real.exp (-2) ∧
    2 * Real.exp (-2) < 1 ∧
    (1 / 64 : ℝ) ≤
      (G(Fin 4, half)).real {G : SimpleGraph (Fin 4) | G.Connected ∧ G.diam = 2} ∧
    (G(Fin 4, 0)).real {G : SimpleGraph (Fin 4) | G.diam = 2} = 0 ∧
    (G(Fin 4, 1)).real {G : SimpleGraph (Fin 4) | G.diam = 2} = 0 := by
  intro half; have h01 : (0 : Fin 4) ≠ 1 := by decide
  refine ⟨inferInstance, h01, ?_, ?_, ?_, ?_, ?_,
    binomialRandom_real_diam_eq_two_zero (Fin 4), binomialRandom_real_diam_eq_two_one (Fin 4)⟩
  · rw [integral_commonNeighbors_ncard_binomialRandom h01 half, Fintype.card_fin]; norm_num [half]
  · rw [variance_commonNeighbors_ncard_binomialRandom h01 half, Fintype.card_fin]; norm_num [half]
  · simpa only [Fintype.card_fin, show ((4 - 1 : ℕ) : ℝ) = (3 : ℝ) by norm_num,
      show -2 * (2 : ℝ) ^ 2 / ((4 : ℕ) : ℝ) = -2 by norm_num] using
      binomialRandom_real_abs_neighborSet_ncard_sub_ge_le (0 : Fin 4) half (t := 2) (by norm_num)
  · have hexp2 : (2 : ℝ) < Real.exp 2 :=
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1).trans
        (Real.exp_lt_exp.mpr (by norm_num))
    rw [Real.exp_neg]
    exact (mul_lt_mul_of_pos_left (inv_lt_inv₀ (Real.exp_pos 2) zero_lt_two |>.mpr hexp2)
      zero_lt_two).trans_eq (mul_inv_cancel₀ two_ne_zero)
  · let D : SimpleGraph (Fin 4) := ⊤ \ fromEdgeSet {s((0 : Fin 4), 1)}
    have hD_adj : ∀ x y : Fin 4, D.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ s((0 : Fin 4), 1) := fun x y ↦ by
      rw [sdiff_adj, top_adj, fromEdgeSet_adj, Set.mem_singleton_iff]; tauto
    have hD_cn : ∀ u v : Fin 4, u ≠ v → (D.commonNeighbors u v).Nonempty := fun u v huv ↦ by
      have hex : ∃ w : Fin 4, (u ≠ w ∧ s(u, w) ≠ s((0 : Fin 4), 1)) ∧
          (v ≠ w ∧ s(v, w) ≠ s((0 : Fin 4), 1)) := by revert u v; decide
      obtain ⟨w, hwu, hwv⟩ := hex
      exact ⟨w, (hD_adj u w).mpr hwu, (hD_adj v w).mpr hwv⟩
    have hD_diam := connected_and_diam_eq_two_of_commonNeighbors_nonempty hD_cn
      ⟨0, 1, h01, by simp [hD_adj]⟩
    have hsub : ({D} : Set (SimpleGraph (Fin 4))) ⊆
        {G : SimpleGraph (Fin 4) | G.Connected ∧ G.diam = 2} :=
      Set.singleton_subset_iff.mpr ⟨hD_diam.1, hD_diam.2.2⟩
    have hle : D.edgeSet.ncard ≤ (4 : ℕ).choose 2 := by
      have htop : (Sym2.diagSetᶜ : Set (Sym2 (Fin 4))).ncard = (4 : ℕ).choose 2 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
          Fintype.card_fin]
      exact htop ▸ Set.ncard_le_ncard D.edgeSet_subset_compl_diagSet (Set.toFinite _)
    have hsing : (G(Fin 4, half)).real {D} = 1 / 64 := by
      rw [binomialRandom_real_singleton, Fintype.card_fin,
        show 1 - (half : ℝ) = 1 / 2 by norm_num [half], show (half : ℝ) = 1 / 2 from rfl,
        ← pow_add, Nat.add_sub_of_le hle, show (4 : ℕ).choose 2 = 6 by decide]; norm_num
    exact hsing ▸ measureReal_mono hsub (measure_ne_top _ _)

end DiameterTwo

end SimpleGraph
