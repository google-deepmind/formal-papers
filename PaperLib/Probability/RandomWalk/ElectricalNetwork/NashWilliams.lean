module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import TauCeti.Probability.MarkovChain.Recurrence

import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Nash–Williams Recurrence Equivalence for Locally Finite Conductance Networks

Proves the Nash–Williams characterization of recurrence and transience for reversible random walks
`infConductanceKernel c` on nontrivial countable connected locally finite conductance networks
`c : V → V → ℝ≥0`, together with the summable-resistance ray transience criterion and concrete
half-line witnesses on `ℕ`.

## Main declarations

- `ProbabilityTheory.isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero`:
  Nash–Williams recurrence equivalence (`(infConductanceKernel c).IsRecurrent a ↔
  effectiveConductanceInf c a = 0`).
- `ProbabilityTheory.isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos`:
  Nash–Williams transience equivalence (`(infConductanceKernel c).IsTransient a ↔
  0 < effectiveConductanceInf c a`).
- `ProbabilityTheory.isTransient_infConductanceKernel_of_ray_summable`: summable-resistance ray
  transience criterion for `infConductanceKernel c`.
- `ProbabilityTheory.natUnitHalfLine_recurrent`, `ProbabilityTheory.natExpHalfLine_transient`:
  recurrence and transience witnesses on `ℕ`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Wired finite approximations and Nash–Williams recurrence equivalence -/

section NashWilliamsProof

variable {V : Type*}

private lemma infVertexConductance_pos_of_connected [Nontrivial V] {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hconn : (conductanceSupportGraph c).Connected) (x : V) :
    0 < infVertexConductance c x := by
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨w⟩ := hconn.preconnected x y
  cases w with
  | nil => exact absurd rfl hyx
  | cons hadj _ =>
    rename_i z _
    have hpos_edge : 0 < c x z := by
      rcases ((conductanceSupportGraph_adj c x z).mp hadj).2 with h1 | h2
      · exact h1
      · rwa [hc.symm z x] at h2
    exact (NNReal.coe_pos.mpr hpos_edge).trans_le
      (le_infVertexConductance c (hc.finite_support x) z)

private noncomputable def wiredConductance (c : V → V → ℝ≥0) (S : Finset V) :
    Option S → Option S → ℝ≥0
  | some x, some y => c x.val y.val
  | some x, none => by classical exact ∑ᶠ y : V, if y ∉ S then c x.val y else 0
  | none, some y => by classical exact ∑ᶠ x : V, if x ∉ S then c x y.val else 0
  | none, none => 0

private lemma isConductanceNetwork_wiredConductance {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (S : Finset V) :
    IsConductanceNetwork (wiredConductance c S) := by
  rw [isConductanceNetwork_iff]
  intro u v
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y =>
      classical
      dsimp only [wiredConductance]
      exact finsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hc.symm x y.val]
  | some x =>
    cases v with
    | none =>
      classical
      dsimp only [wiredConductance]
      exact finsum_congr fun y ↦ by by_cases hy : y ∈ S <;> simp [hy, hc.symm x.val y]
    | some y => exact hc.symm x.val y.val

private lemma vertexConductance_wiredConductance_some {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (S : Finset V) (x : S) :
    vertexConductance (wiredConductance c S) (some x) = infVertexConductance c x.val := by
  classical
  rw [vertexConductance_def, Fintype.sum_option]
  let T : Finset V := S ∪ (hc.finite_support x.val).toFinset
  have hsubT : Function.support (c x.val) ⊆ (T : Set V) := fun y hy ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((hc.finite_support x.val).mem_toFinset.mpr hy))
  have hnone : (wiredConductance c S (some x) none : ℝ) = ∑ y ∈ T \ S, (c x.val y : ℝ) := by
    dsimp only [wiredConductance]
    have hsub_sdiff : Function.support (fun y : V ↦ if y ∉ S then c x.val y else 0) ⊆
        ((T \ S : Finset V) : Set V) := fun y hy ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (hsubT hy.2), hy.1⟩)
    rw [finsum_eq_sum_of_support_subset _ hsub_sdiff, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_sdiff.mp hy).2]
  have hsome : (∑ y : S, (wiredConductance c S (some x) (some y) : ℝ)) =
      ∑ y ∈ S, (c x.val y : ℝ) := by
    dsimp only [wiredConductance]; exact Finset.sum_coe_sort S fun y ↦ (c x.val y : ℝ)
  rw [hnone, hsome, add_comm, ← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset Finset.subset_union_left, infVertexConductance_eq_sum c x.val
        hsubT]

private lemma networkEnergy_wired_eq_infNetworkEnergy {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (S : Finset V) (g : Option S → ℝ) (hg0 : g none = 0) :
    networkEnergy (wiredConductance c S) g =
      infNetworkEnergy c
        (fun x ↦ by classical exact if hx : x ∈ S then g (some ⟨x, hx⟩) else 0) := by
  classical
  let f : V → ℝ := fun x ↦ if hx : x ∈ S then g (some ⟨x, hx⟩) else 0
  change networkEnergy (wiredConductance c S) g = infNetworkEnergy c f
  have hf_supp : Function.support f ⊆ (S : Set V) := fun x hx ↦ by
    by_contra hxS; exact hx (by simp [f, show x ∉ S from fun h ↦ hxS (Finset.mem_coe.mpr h)])
  let T : Finset V := S ∪ S.biUnion fun x ↦ (hc.finite_support x).toFinset
  have hST : S ⊆ T := Finset.subset_union_left
  rw [infNetworkEnergy_eq_half_sum_of_support_subset hc
      (fun x hx ↦ Finset.mem_coe.mpr (hST (Finset.mem_coe.mp (hf_supp hx))))
      (fun x hx y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_coe.mp (hf_supp hx),
          (hc.finite_support x).mem_toFinset.mpr hy⟩))),
    networkEnergy_eq_half_sum_sq]
  congr 1
  have hnone_row : ∀ x : S, (wiredConductance c S (some x) none : ℝ) =
      ∑ y ∈ T \ S, (c x.val y : ℝ) := fun x ↦ by
    dsimp only [wiredConductance]
    have hsub : Function.support (fun y : V ↦ if y ∉ S then c x.val y else 0) ⊆
        ((T \ S : Finset V) : Set V) := fun y hy ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x.val, x.property,
              (hc.finite_support x.val).mem_toFinset.mpr hy.2⟩), hy.1⟩)
    rw [finsum_eq_sum_of_support_subset _ hsub, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_sdiff.mp hy).2]
  have hwired_expand :
      (∑ u : Option S, ∑ v : Option S, (wiredConductance c S u v : ℝ) * (g u - g v) ^ 2) =
        (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2) +
        (∑ x ∈ S, ∑ y ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2) +
        (∑ x ∈ T \ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2) := by
    rw [Fintype.sum_option]; simp_rw [Fintype.sum_option]
    have h00 : (wiredConductance c S none none : ℝ) * (g none - g none) ^ 2 = 0 := by simp
    have h1 : (∑ x : S, (wiredConductance c S none (some x) : ℝ) * (g none - g (some x)) ^ 2) =
        ∑ x ∈ T \ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2 := by
      rw [Finset.sum_comm]
      have hterm1 : ∀ y : S, (wiredConductance c S none (some y) : ℝ) * (g none - g (some y)) ^ 2 =
          ∑ x ∈ T \ S, (c x y.val : ℝ) * (f x - f y.val) ^ 2 := fun y ↦ by
        rw [(isConductanceNetwork_wiredConductance hc S).symm none (some y),
          hnone_row y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hc.symm y.val x, hg0]; simp [f, (Finset.mem_sdiff.mp hx).2, y.property]
      calc (∑ y : S, (wiredConductance c S none (some y) : ℝ) * (g none - g (some y)) ^ 2)
          = ∑ y : S, ∑ x ∈ T \ S, (c x y.val : ℝ) * (f x - f y.val) ^ 2 :=
            Finset.sum_congr rfl fun y _ ↦ hterm1 y
        _ = ∑ y ∈ S, ∑ x ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2 :=
            Finset.sum_coe_sort S fun y ↦ ∑ x ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2
    have h2 : (∑ x : S, (wiredConductance c S (some x) none : ℝ) * (g (some x) - g none) ^ 2) =
        ∑ x ∈ S, ∑ y ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2 := by
      have hterm2 : ∀ x : S, (wiredConductance c S (some x) none : ℝ) * (g (some x) - g none) ^ 2 =
          ∑ y ∈ T \ S, (c x.val y : ℝ) * (f x.val - f y) ^ 2 := fun x ↦ by
        rw [hnone_row x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [hg0]; simp [f, (Finset.mem_sdiff.mp hy).2, x.property]
      calc (∑ x : S, (wiredConductance c S (some x) none : ℝ) * (g (some x) - g none) ^ 2)
          = ∑ x : S, ∑ y ∈ T \ S, (c x.val y : ℝ) * (f x.val - f y) ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ hterm2 x
        _ = ∑ x ∈ S, ∑ y ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2 :=
            Finset.sum_coe_sort S fun x ↦ ∑ y ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2
    have h3 : (∑ x : S, ∑ y : S,
        (wiredConductance c S (some x) (some y) : ℝ) * (g (some x) - g (some y)) ^ 2) =
        ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2 := by
      have hinner3 : ∀ x : S, (∑ y : S, (wiredConductance c S (some x) (some y) : ℝ) *
            (g (some x) - g (some y)) ^ 2) = ∑ y ∈ S, (c x.val y : ℝ) * (f x.val - f y) ^ 2 :=
        fun x ↦ by
          calc (∑ y : S, (wiredConductance c S (some x) (some y) : ℝ) *
                (g (some x) - g (some y)) ^ 2)
              = ∑ y : S, (c x.val y.val : ℝ) * (f x.val - f y.val) ^ 2 :=
                Finset.sum_congr rfl fun y _ ↦ by
                  dsimp only [wiredConductance]; simp [f, x.property, y.property]
            _ = ∑ y ∈ S, (c x.val y : ℝ) * (f x.val - f y) ^ 2 :=
                Finset.sum_coe_sort S fun y ↦ (c x.val y : ℝ) * (f x.val - f y) ^ 2
      calc (∑ x : S, ∑ y : S,
            (wiredConductance c S (some x) (some y) : ℝ) * (g (some x) - g (some y)) ^ 2)
          = ∑ x : S, ∑ y ∈ S, (c x.val y : ℝ) * (f x.val - f y) ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ hinner3 x
        _ = ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2 :=
            Finset.sum_coe_sort S fun x ↦ ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2
    rw [h00, zero_add, Finset.sum_add_distrib, h1, h2, h3]; ring
  have hT_expand : (∑ x ∈ T, ∑ y ∈ T, (c x y : ℝ) * (f x - f y) ^ 2) =
      (∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2) +
      (∑ x ∈ S, ∑ y ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2) +
      (∑ x ∈ T \ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2) := by
    have hsplit : ∀ F : V → ℝ, ∑ x ∈ T, F x = (∑ x ∈ S, F x) + ∑ x ∈ T \ S, F x := fun F ↦ by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hST]
    rw [hsplit]; simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hzero_out : ∑ x ∈ T \ S, ∑ y ∈ T \ S, (c x y : ℝ) * (f x - f y) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
        simp [f, (Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2]
    rw [hzero_out, add_zero, add_assoc]
  rw [hwired_expand, hT_expand]

private lemma effectiveConductance_wired_eq_sInf {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (S : Finset V) {a : V} (ha : a ∈ S) :
    effectiveConductance (wiredConductance c S) {some ⟨a, ha⟩} {none} =
      sInf {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ Function.support f ⊆ (S : Set V) ∧
        e = infNetworkEnergy c f} := by
  classical
  rw [effectiveConductance_def]; congr 1; ext e
  simp only [Set.mem_image, mem_voltageSet_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, ⟨hg1, hg0⟩, rfl⟩
    let f : V → ℝ := fun x ↦ if hx : x ∈ S then g (some ⟨x, hx⟩) else 0
    refine ⟨f, by simp [f, ha, hg1 _ rfl], fun x hx ↦ ?_,
      networkEnergy_wired_eq_infNetworkEnergy hc S g (hg0 none rfl)⟩
    by_contra hxS; exact hx (by simp [f, show x ∉ S from fun h ↦ hxS (Finset.mem_coe.mpr h)])
  · rintro ⟨f, hfa, hfsupp, rfl⟩
    let g : Option S → ℝ := Option.elim' 0 fun x ↦ f x.val
    refine ⟨g, ⟨fun u hu ↦ by subst hu; exact hfa, fun u hu ↦ by subst hu; rfl⟩, ?_⟩
    have hf_eq : (fun x : V ↦ if hx : x ∈ S then g (some ⟨x, hx⟩) else 0) = f := by
      funext x
      by_cases hx : x ∈ S
      · simp [g, hx]
      · simp only [hx, ↓reduceDIte]
        by_contra hne
        exact hx (Finset.mem_coe.mp (hfsupp (by simpa [Function.mem_support] using Ne.symm hne)))
    rw [networkEnergy_wired_eq_infNetworkEnergy hc S g rfl, hf_eq]

private lemma wired_hit_target_ae [Nontrivial V] {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hconn : (conductanceSupportGraph c).Connected)
    (S : Finset V) {a : V} (ha : a ∈ S) (x : Option S) :
    let : MeasurableSpace (Option S) := ⊤
    markovChainLaw (Measure.dirac x) (conductanceKernel (wiredConductance c S))
      {ω | Function.hittingAfter ω ({some ⟨a, ha⟩} ∪ {none}) 0 ≠ ⊤} = 1 := by
  classical
  let : MeasurableSpace (Option S) := ⊤
  have : MeasurableSingletonClass (Option S) := ⟨fun _ ↦ trivial⟩
  let κS := conductanceKernel (wiredConductance c S)
  let A : Set (Option S) := {some ⟨a, ha⟩} ∪ {none}
  have hreach : ∀ u : Option S, ∃ n, 0 < (κS ^ n) u A := fun u ↦ by
    cases u with
    | none =>
      refine ⟨0, ?_⟩
      change 0 < (Kernel.id none) A
      rw [Kernel.id_apply, Measure.dirac_apply' _ (show MeasurableSet A from trivial)]
      simp [A]
    | some y =>
      obtain ⟨w⟩ := hconn.preconnected y.val a
      let rec go {z : V} (w : (conductanceSupportGraph c).Walk z a) (hz : z ∈ S) :
          ∃ n, 0 < (κS ^ n) (some ⟨z, hz⟩) A := by
        cases w with
        | nil =>
          refine ⟨0, ?_⟩
          change 0 < (Kernel.id (some ⟨_, hz⟩)) A
          rw [Kernel.id_apply, Measure.dirac_apply' _ (show MeasurableSet A from trivial)]
          simp [A]
        | cons hadj p =>
          rename_i v
          have hpos_zv : 0 < c z v := by
            rcases ((conductanceSupportGraph_adj c z v).mp hadj).2 with h1 | h2
            · exact h1
            · rwa [hc.symm v z] at h2
          have hv_pos : 0 < vertexConductance (wiredConductance c S) (some ⟨z, hz⟩) := by
            rw [vertexConductance_wiredConductance_some hc S ⟨z, hz⟩]
            exact infVertexConductance_pos_of_connected hc hconn z
          by_cases hv : v ∈ S
          · obtain ⟨n, hn⟩ := go p hv
            have hstep : 0 < κS (some ⟨z, hz⟩) {some ⟨v, hv⟩} := by
              dsimp only [κS]; rw [conductanceKernel_apply_singleton_of_pos hv_pos]
              exact ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hpos_zv) hv_pos)
            refine ⟨n + 1, lt_of_lt_of_le (ENNReal.mul_pos hstep.ne' hn.ne') ?_⟩
            rw [pow_succ]
            change κS (some ⟨z, hz⟩) {some ⟨v, hv⟩} * (κS ^ n) (some ⟨v, hv⟩) A ≤
              (((κS ^ n) ∘ₖ κS) (some ⟨z, hz⟩)) A
            rw [Kernel.comp_apply' _ _ _ (show MeasurableSet A from trivial), lintegral_fintype,
              mul_comm]
            exact Finset.single_le_sum
              (f := fun w : Option S ↦ (κS ^ n) w A * κS (some ⟨z, hz⟩) {w})
              (fun _ _ ↦ zero_le) (Finset.mem_univ (some (⟨v, hv⟩ : S)))
          · refine ⟨1, ?_⟩
            rw [pow_one]
            have hnone_ge : (c z v : ℝ) ≤ (wiredConductance c S (some ⟨z, hz⟩) none : ℝ) := by
              dsimp only [wiredConductance]
              have hfin_out : (Function.support fun y : V ↦ if y ∉ S then c z y else 0).Finite :=
                (hc.finite_support z).subset fun y hy ↦ by
                  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy
                  exact hy.2
              have hsub : Function.support (fun y : V ↦ if y ∉ S then c z y else 0) ⊆
                  (insert v hfin_out.toFinset : Finset V) := fun y hy ↦
                Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin_out.mem_toFinset.mpr hy))
              rw [finsum_eq_sum_of_support_subset _ hsub, NNReal.coe_sum]
              have hsingle := Finset.single_le_sum (f := fun y : V ↦
                ((if y ∉ S then c z y else 0 : ℝ≥0) : ℝ))
                (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_insert_self v hfin_out.toFinset)
              have hv' : ((if v ∉ S then c z v else 0 : ℝ≥0) : ℝ) = (c z v : ℝ) := by simp [hv]
              exact hv' ▸ hsingle
            have hpos_none : 0 < κS (some ⟨z, hz⟩) {none} := by
              dsimp only [κS]; rw [conductanceKernel_apply_singleton_of_pos hv_pos]
              exact ENNReal.ofReal_pos.mpr
                (div_pos (lt_of_lt_of_le (NNReal.coe_pos.mpr hpos_zv) hnone_ge) hv_pos)
            exact lt_of_lt_of_le hpos_none
              (measure_mono (Set.singleton_subset_iff.mpr (Or.inr rfl)))
      exact go w y.property
  have hae := κS.ae_hittingAfter_ne_top_of_finite (A := A) trivial hreach (Measure.dirac x)
  exact (prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top (s := A) trivial 0)).mp
    (ae_iff.mp hae)

private lemma stay_prefix_measure_eq [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nontrivial V] {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected) (S : Finset V) {a : V} (ha : a ∈ S) (k : ℕ) :
    let : MeasurableSpace (Option S) := ⊤
    markovChainLaw (Measure.dirac a) (infConductanceKernel c)
        {ω : ℕ → V | ω 0 = a ∧ ∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a} =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (conductanceKernel (wiredConductance c S))
        {ω : ℕ → Option S | ω 0 = some ⟨a, ha⟩ ∧
          ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ some ⟨a, ha⟩} := by
  classical
  let : MeasurableSpace (Option S) := ⊤
  have : MeasurableSingletonClass (Option S) := ⟨fun _ ↦ trivial⟩
  let κ := infConductanceKernel c
  let κS := conductanceKernel (wiredConductance c S)
  let aS : Option S := some ⟨a, ha⟩
  let Wk : Finset (Fin (k + 1) → S) :=
    Finset.univ.filter fun w ↦ w 0 = ⟨a, ha⟩ ∧ ∀ i : Fin k, w i.succ ≠ ⟨a, ha⟩
  let BV : (Fin (k + 1) → S) → Set (ℕ → V) := fun w ↦
    (fun ω (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {fun i ↦ (w i).val}
  let BS : (Fin (k + 1) → S) → Set (ℕ → Option S) := fun w ↦
    (fun ω (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {fun i ↦ some (w i)}
  have hUV : {ω : ℕ → V | ω 0 = a ∧ ∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a} =
      ⋃ w ∈ Wk, BV w := by
    ext ω; simp only [BV, Wk, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hmid⟩
      let w : Fin (k + 1) → S := fun i ↦
        Fin.cases ⟨a, ha⟩ (fun j ↦ ⟨ω (j.val + 1), (hmid j).1⟩) i
      refine ⟨w, ⟨rfl, fun i h ↦ (hmid i).2 ?_⟩, funext fun i ↦ ?_⟩
      · have := congrArg Subtype.val h; simpa [w] using this
      · cases i using Fin.cases with | zero => exact h0 | succ j => simp [w]
    · rintro ⟨w, ⟨hw0, hwmid⟩, hpre⟩
      refine ⟨by simpa [hw0] using congrFun hpre 0, fun i ↦ ?_⟩
      have hi : ω (i.val + 1) = (w i.succ).val := congrFun hpre i.succ
      exact ⟨hi ▸ (w i.succ).property, fun heq ↦ hwmid i (Subtype.ext (hi.symm.trans heq))⟩
  have hUS : {ω : ℕ → Option S | ω 0 = aS ∧
      ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} = ⋃ w ∈ Wk, BS w := by
    ext ω; simp only [BS, Wk, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hmid⟩
      let w : Fin (k + 1) → S := fun i ↦
        Fin.cases ⟨a, ha⟩ (fun j ↦ Option.get (ω (j.val + 1))
          (Option.isSome_iff_ne_none.mpr (hmid j).1)) i
      refine ⟨w, ⟨rfl, fun i h ↦ (hmid i).2 ?_⟩, funext fun i ↦ ?_⟩
      · have := congrArg some h; simpa [w] using this
      · cases i using Fin.cases with | zero => exact h0 | succ j => simp [w]
    · rintro ⟨w, ⟨hw0, hwmid⟩, hpre⟩
      refine ⟨by simpa [hw0, aS] using congrFun hpre 0, fun i ↦ ?_⟩
      have hi : ω (i.val + 1) = some (w i.succ) := congrFun hpre i.succ
      exact ⟨by simp [hi], fun heq ↦ hwmid i (Option.some.inj (hi.symm.trans heq))⟩
  have hdV : Set.PairwiseDisjoint (Wk : Set (Fin (k + 1) → S)) BV :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun i ↦
      Subtype.ext (congrFun ((h1 : (fun i : Fin (k + 1) ↦ ω i.val) = _).symm.trans h2) i))
  have hdS : Set.PairwiseDisjoint (Wk : Set (Fin (k + 1) → S)) BS :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun i ↦
      Option.some.inj (congrFun ((h1 : (fun i : Fin (k + 1) ↦ ω i.val) = _).symm.trans h2) i))
  have htrans_in : ∀ x y : S, κ x.val {y.val} = κS (some x) {some y} := fun x y ↦ by
    have hpos : 0 < infVertexConductance c x.val :=
        infVertexConductance_pos_of_connected hc hconn x.val
    have hposS : 0 < vertexConductance (wiredConductance c S) (some x) := by
      rwa [vertexConductance_wiredConductance_some hc S x]
    dsimp only [κ, κS]
    rw [infConductanceKernel_apply_singleton_of_pos (hc.finite_support x.val) hpos,
      conductanceKernel_apply_singleton_of_pos hposS,
      vertexConductance_wiredConductance_some hc S x]
    rfl
  change markovChainLaw (Measure.dirac a) κ
      {ω : ℕ → V | ω 0 = a ∧ ∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a} =
    markovChainLaw (Measure.dirac aS) κS
      {ω : ℕ → Option S | ω 0 = aS ∧ ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS}
  rw [hUV, hUS,
    measure_biUnion_finset hdV (fun w _ ↦ (measurableSet_singleton _).preimage (by fun_prop)),
    measure_biUnion_finset hdS (fun w _ ↦ (measurableSet_singleton _).preimage (by fun_prop))]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hBV : markovChainLaw (Measure.dirac a) κ (BV w) =
      ((markovChainLaw (Measure.dirac a) κ).map fun ω (i : Fin (k + 1)) ↦ ω i.val)
        {fun i ↦ (w i).val} := (Measure.map_apply (by fun_prop) (measurableSet_singleton _)).symm
  have hBS : markovChainLaw (Measure.dirac aS) κS (BS w) =
      ((markovChainLaw (Measure.dirac aS) κS).map fun ω (i : Fin (k + 1)) ↦ ω i.val)
        {fun i ↦ some (w i)} := (Measure.map_apply (by fun_prop) (measurableSet_singleton _)).symm
  rw [hBV, hBS, markovChainLaw_map_prefix_apply_singleton,
    markovChainLaw_map_prefix_apply_singleton]
  have hw0 : (w 0).val = a := congrArg Subtype.val (Finset.mem_filter.mp hw).2.1
  have hw0S : some (w 0) = aS := congrArg some (Finset.mem_filter.mp hw).2.1
  rw [hw0, hw0S, Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [htrans_in]

private lemma escape_prob_eq_wired [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nontrivial V] {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) (hconn : (conductanceSupportGraph c).Connected)
    (S : Finset V) {a : V} (ha : a ∈ S) :
    let : MeasurableSpace (Option S) := ⊤
    markovChainLaw (Measure.dirac a) (infConductanceKernel c)
        {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1} =
      markovChainLaw (Measure.dirac (some ⟨a, ha⟩)) (conductanceKernel (wiredConductance c S))
        {ω | Function.hittingAfter ω {none} 0 < Function.hittingAfter ω {some ⟨a, ha⟩} 1} := by
  classical
  let : MeasurableSpace (Option S) := ⊤
  have : MeasurableSingletonClass (Option S) := ⟨fun _ ↦ trivial⟩
  let κ := infConductanceKernel c
  let κS := conductanceKernel (wiredConductance c S)
  let aS : Option S := some ⟨a, ha⟩
  let E : Set (ℕ → V) :=
    {ω | Function.hittingAfter ω (S : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1}
  let ES : Set (ℕ → Option S) :=
    {ω | Function.hittingAfter ω {none} 0 < Function.hittingAfter ω {aS} 1}
  let Ek : ℕ → Set (ℕ → V) := fun k ↦
    {ω | ω 0 = a ∧ (∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a) ∧ ω (k + 1) ∉ S}
  let ESk : ℕ → Set (ℕ → Option S) := fun k ↦
    {ω | ω 0 = aS ∧ (∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS) ∧ ω (k + 1) = none}
  have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k ↦ by
    have h1 : MeasurableSet {ω : ℕ → V | ω 0 = a} :=
      (measurableSet_singleton a).preimage (measurable_pi_apply 0)
    have h2 : MeasurableSet {ω : ℕ → V | ∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a} := by
      rw [show {ω : ℕ → V | ∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a} =
          ⋂ i : Fin k, (((fun ω : ℕ → V ↦ ω (i.val + 1)) ⁻¹' (S : Set V)) ∩
            ((fun ω : ℕ → V ↦ ω (i.val + 1)) ⁻¹' ({a} : Set V)ᶜ)) from by ext ω; simp]
      exact MeasurableSet.iInter fun i ↦
        (S.finite_toSet.countable.measurableSet.preimage (measurable_pi_apply (i.val + 1))).inter
          ((measurableSet_singleton a).compl.preimage (measurable_pi_apply (i.val + 1)))
    have h3 : MeasurableSet {ω : ℕ → V | ω (k + 1) ∉ S} :=
      S.finite_toSet.countable.measurableSet.compl.preimage (measurable_pi_apply (k + 1))
    have hEq : Ek k = ({ω : ℕ → V | ω 0 = a} ∩
        {ω : ℕ → V | ∀ i : Fin k, ω (i.val + 1) ∈ S ∧ ω (i.val + 1) ≠ a}) ∩
        {ω : ℕ → V | ω (k + 1) ∉ S} := by
      ext ω; simp [Ek, and_assoc]
    rw [hEq]
    exact (h1.inter h2).inter h3
  have hESk_meas : ∀ k, MeasurableSet (ESk k) := fun k ↦ by
    have h1 : MeasurableSet {ω : ℕ → Option S | ω 0 = aS} :=
      (measurableSet_singleton aS).preimage (measurable_pi_apply 0)
    have h2 : MeasurableSet {ω : ℕ → Option S |
        ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} := by
      rw [show {ω : ℕ → Option S | ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} =
          ⋂ i : Fin k, (((fun ω : ℕ → Option S ↦ ω (i.val + 1)) ⁻¹' ({none} : Set (Option S))ᶜ) ∩
            ((fun ω : ℕ → Option S ↦ ω (i.val + 1)) ⁻¹' ({aS} : Set (Option S))ᶜ)) from by
        ext ω; simp]
      exact MeasurableSet.iInter fun i ↦
        ((measurableSet_singleton none).compl.preimage (measurable_pi_apply (i.val + 1))).inter
          ((measurableSet_singleton aS).compl.preimage (measurable_pi_apply (i.val + 1)))
    have h3 : MeasurableSet {ω : ℕ → Option S | ω (k + 1) = none} :=
      (measurableSet_singleton none).preimage (measurable_pi_apply (k + 1))
    have hEq : ESk k = ({ω : ℕ → Option S | ω 0 = aS} ∩
        {ω : ℕ → Option S | ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS}) ∩
        {ω : ℕ → Option S | ω (k + 1) = none} := by
      ext ω; simp [ESk, and_assoc]
    rw [hEq]
    exact (h1.inter h2).inter h3
  have hE_ae : E =ᵐ[markovChainLaw (Measure.dirac a) κ] (⋃ k : ℕ, Ek k) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ a] with ω hω0
    simp only [E, Ek, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      have hne : Function.hittingAfter ω (S : Set V)ᶜ 0 ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hm_out : ω m ∉ S := by
        have := Function.hittingAfter_mem_of_ne_top hne; rwa [← hm] at this
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · exact absurd (hω0 ▸ ha) hm_out
        · exact hp
      refine ⟨m - 1, hω0, fun i ↦ ⟨?_, fun heq ↦ ?_⟩, by rwa [Nat.sub_add_cancel hm_pos]⟩
      · by_contra hnot
        have hle := Function.hittingAfter_le_of_mem (f := ω) (A := (S : Set V)ᶜ)
          (Nat.zero_le (i.val + 1)) hnot
        rw [← hm] at hle
        have : m ≤ i.val + 1 := WithTop.coe_le_coe.mp hle
        omega
      · have hle := Function.hittingAfter_le_of_mem (f := ω) (A := {a}) (t₀ := 1)
          (by omega : 1 ≤ i.val + 1) heq
        have hlt' : (m : WithTop ℕ) < ((i.val + 1 : ℕ) : WithTop ℕ) := by
          have hlt0 := lt_of_lt_of_le hlt hle
          rwa [← hm] at hlt0
        have : m < i.val + 1 := WithTop.coe_lt_coe.mp hlt'
        omega
    · rintro ⟨k, -, hmid, hout⟩
      refine lt_of_le_of_lt (Function.hittingAfter_le_of_mem (Nat.zero_le _) hout) ?_
      by_contra hnot
      obtain ⟨j, ⟨hj1, hjk⟩, hja⟩ :=
        (Function.hittingAfter_le_iff (t := k + 1)).mp (not_lt.mp hnot)
      rcases eq_or_lt_of_le hjk with rfl | hltj
      · exact hout (hja.symm ▸ ha)
      · exact (hmid ⟨j - 1, by omega⟩).2 (by simpa [Nat.sub_add_cancel hj1] using hja)
  have hES_ae : ES =ᵐ[markovChainLaw (Measure.dirac aS) κS] (⋃ k : ℕ, ESk k) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κS aS] with ω hω0
    simp only [ES, ESk, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      have hne : Function.hittingAfter ω {none} 0 ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hm_out : ω m = none := by
        have := Function.hittingAfter_mem_of_ne_top hne; rwa [← hm] at this
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · simp [hω0, aS] at hm_out
        · exact hp
      refine ⟨m - 1, hω0, fun i ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, by rwa [Nat.sub_add_cancel hm_pos]⟩
      · have hle := Function.hittingAfter_le_of_mem (f := ω) (A := {none})
          (Nat.zero_le (i.val + 1)) heq
        rw [← hm] at hle
        have : m ≤ i.val + 1 := WithTop.coe_le_coe.mp hle
        omega
      · have hle := Function.hittingAfter_le_of_mem (f := ω) (A := {aS})
          (t₀ := 1) (by omega : 1 ≤ i.val + 1) heq
        have hlt' : (m : WithTop ℕ) < ((i.val + 1 : ℕ) : WithTop ℕ) := by
          have hlt0 := lt_of_lt_of_le hlt hle
          rwa [← hm] at hlt0
        have : m < i.val + 1 := WithTop.coe_lt_coe.mp hlt'
        omega
    · rintro ⟨k, -, hmid, hout⟩
      refine lt_of_le_of_lt (Function.hittingAfter_le_of_mem (Nat.zero_le _) hout) ?_
      by_contra hnot
      obtain ⟨j, ⟨hj1, hjk⟩, hja⟩ :=
        (Function.hittingAfter_le_iff (t := k + 1)).mp (not_lt.mp hnot)
      rcases eq_or_lt_of_le hjk with rfl | hltj
      · simp [hout, aS] at hja
      · exact (hmid ⟨j - 1, by omega⟩).2 (by simpa [Nat.sub_add_cancel hj1] using hja)
  have hEk_disj : Pairwise (fun i j ↦ Disjoint (Ek i) (Ek j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (Set.mem_ofPred_eq.mp hi).2.2 ((Set.mem_ofPred_eq.mp hj).2.1 ⟨i, hlt⟩).1
      · exact (Set.mem_ofPred_eq.mp hj).2.2 ((Set.mem_ofPred_eq.mp hi).2.1 ⟨j, hgt⟩).1
  have hESk_disj : Pairwise (fun i j ↦ Disjoint (ESk i) (ESk j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ((Set.mem_ofPred_eq.mp hj).2.1 ⟨i, hlt⟩).1 (Set.mem_ofPred_eq.mp hi).2.2
      · exact ((Set.mem_ofPred_eq.mp hi).2.1 ⟨j, hgt⟩).1 (Set.mem_ofPred_eq.mp hj).2.2
  have htrans_out : ∀ x : S, κ x.val (S : Set V)ᶜ = κS (some x) {none} := fun x ↦ by
    have hpos : 0 < infVertexConductance c x.val :=
        infVertexConductance_pos_of_connected hc hconn x.val
    have hposS : 0 < vertexConductance (wiredConductance c S) (some x) := by
      rwa [vertexConductance_wiredConductance_some hc S x]
    have hcompl_eq : κ x.val (S : Set V)ᶜ = ∑' y : V, if y ∉ S then κ x.val {y} else 0 := by
      rw [← Measure.sum_smul_dirac (κ x.val), Measure.sum_apply_of_countable]
      refine tsum_congr fun y ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' y S.finite_toSet.countable.measurableSet.compl]
      by_cases hy : y ∈ S <;> simp [hy]
    rw [hcompl_eq]
    dsimp only [κ, κS]
    rw [conductanceKernel_apply_singleton_of_pos hposS,
      vertexConductance_wiredConductance_some hc S x]
    have hfin_out : (Function.support fun y : V ↦ if y ∉ S then c x.val y else 0).Finite :=
      (hc.finite_support x.val).subset fun y hy ↦ by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hy; exact hy.2
    rw [tsum_eq_sum (s := hfin_out.toFinset) fun y hy ↦ by
      by_cases hyS : y ∈ S
      · simp [hyS]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyS h,
          infConductanceKernel_apply_singleton_of_pos (hc.finite_support x.val) hpos]
        have hc0 : c x.val y = 0 := by
          by_contra hne
          exact hy (hfin_out.mem_toFinset.mpr (by simp [Function.mem_support, hyS, hne]))
        simp [hc0]]
    have hsum_terms : (∑ y ∈ hfin_out.toFinset,
        if y ∉ S then infConductanceKernel c x.val {y} else 0) =
        ∑ y ∈ hfin_out.toFinset, ENNReal.ofReal
          (((if y ∉ S then c x.val y else 0 : ℝ≥0) : ℝ) / infVertexConductance c x.val) :=
      Finset.sum_congr rfl fun y _ ↦ by
        by_cases hyS : y ∈ S
        · simp [hyS]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyS h, ite_eq_left_iff.mpr fun h ↦ absurd hyS h,
            infConductanceKernel_apply_singleton_of_pos (hc.finite_support x.val) hpos]
    rw [hsum_terms,
      ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (NNReal.coe_nonneg _) hpos.le)]
    congr 1; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1; dsimp only [wiredConductance]
    rw [finsum_eq_sum_of_support_subset _ hfin_out.coe_toFinset.ge, NNReal.coe_sum]
  have hEk_eq : ∀ k : ℕ,
      markovChainLaw (Measure.dirac a) κ (Ek k) =
        markovChainLaw (Measure.dirac aS) κS (ESk k) := fun k ↦ by
    let Wk : Finset (Fin (k + 1) → S) :=
      Finset.univ.filter fun w ↦ w 0 = ⟨a, ha⟩ ∧ ∀ i : Fin k, w i.succ ≠ ⟨a, ha⟩
    let BV : (Fin (k + 1) → S) → Set (ℕ → V) := fun w ↦
      (fun ω (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {fun i ↦ (w i).val}
    let BS : (Fin (k + 1) → S) → Set (ℕ → Option S) := fun w ↦
      (fun ω (i : Fin (k + 1)) ↦ ω i.val) ⁻¹' {fun i ↦ some (w i)}
    have hBV_pi : ∀ w, MeasurableSet[Filtration.piLE k] (BV w) := fun w ↦ by
      rw [Filtration.piLE_eq_comap_prefix]
      exact ⟨{fun i ↦ (w i).val}, measurableSet_singleton _, rfl⟩
    have hBS_pi : ∀ w, MeasurableSet[Filtration.piLE k] (BS w) := fun w ↦ by
      rw [Filtration.piLE_eq_comap_prefix]
      exact ⟨{fun i ↦ some (w i)}, measurableSet_singleton _, rfl⟩
    have hEk_union : Ek k = ⋃ w ∈ Wk, BV w ∩ (fun ω : ℕ → V ↦ ω (k + 1)) ⁻¹' (S : Set V)ᶜ := by
      ext ω; simp only [Ek, BV, Wk, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, hmid, hout⟩
        let w : Fin (k + 1) → S := fun i ↦
          Fin.cases ⟨a, ha⟩ (fun j ↦ ⟨ω (j.val + 1), (hmid j).1⟩) i
        refine ⟨w, ⟨rfl, fun i h ↦ (hmid i).2 ?_⟩, funext fun i ↦ ?_, hout⟩
        · have := congrArg Subtype.val h; simpa [w] using this
        · cases i using Fin.cases with | zero => exact h0 | succ j => simp [w]
      · rintro ⟨w, ⟨hw0, hwmid⟩, hpre, hout⟩
        refine ⟨by simpa [hw0] using congrFun hpre 0, fun i ↦ ?_, hout⟩
        have hi : ω (i.val + 1) = (w i.succ).val := congrFun hpre i.succ
        exact ⟨hi ▸ (w i.succ).property, fun heq ↦ hwmid i (Subtype.ext (hi.symm.trans heq))⟩
    have hESk_union :
        ESk k = ⋃ w ∈ Wk, BS w ∩ (fun ω : ℕ → Option S ↦ ω (k + 1)) ⁻¹' {none} := by
      ext ω; simp only [ESk, BS, Wk, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, hmid, hout⟩
        let w : Fin (k + 1) → S := fun i ↦
          Fin.cases ⟨a, ha⟩ (fun j ↦ Option.get (ω (j.val + 1))
            (Option.isSome_iff_ne_none.mpr (hmid j).1)) i
        refine ⟨w, ⟨rfl, fun i h ↦ (hmid i).2 ?_⟩, funext fun i ↦ ?_, hout⟩
        · have := congrArg some h; simpa [w] using this
        · cases i using Fin.cases with | zero => exact h0 | succ j => simp [w]
      · rintro ⟨w, ⟨hw0, hwmid⟩, hpre, hout⟩
        refine ⟨by simpa [hw0, aS] using congrFun hpre 0, fun i ↦ ?_, hout⟩
        have hi : ω (i.val + 1) = some (w i.succ) := congrFun hpre i.succ
        exact ⟨by simp [hi], fun heq ↦ hwmid i (Option.some.inj (hi.symm.trans heq))⟩
    have hdV : Set.PairwiseDisjoint (Wk : Set (Fin (k + 1) → S))
        (fun w ↦ BV w ∩ (fun ω : ℕ → V ↦ ω (k + 1)) ⁻¹' (S : Set V)ᶜ) :=
      fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun i ↦
        Subtype.ext (congrFun ((h1.1 : (fun i : Fin (k + 1) ↦ ω i.val) = _).symm.trans h2.1) i))
    have hdS : Set.PairwiseDisjoint (Wk : Set (Fin (k + 1) → S))
        (fun w ↦ BS w ∩ (fun ω : ℕ → Option S ↦ ω (k + 1)) ⁻¹' {none}) :=
      fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun i ↦
        Option.some.inj (congrFun ((h1.1 : (fun i : Fin (k + 1) ↦ ω i.val) = _).symm.trans h2.1) i))
    have htrans_in : ∀ x y : S, κ x.val {y.val} = κS (some x) {some y} := fun x y ↦ by
      have hpos : 0 < infVertexConductance c x.val :=
        infVertexConductance_pos_of_connected hc hconn x.val
      have hposS : 0 < vertexConductance (wiredConductance c S) (some x) := by
        rwa [vertexConductance_wiredConductance_some hc S x]
      dsimp only [κ, κS]
      rw [infConductanceKernel_apply_singleton_of_pos (hc.finite_support x.val) hpos,
        conductanceKernel_apply_singleton_of_pos hposS,
        vertexConductance_wiredConductance_some hc S x]
      rfl
    rw [hEk_union, hESk_union,
      measure_biUnion_finset hdV (fun w _ ↦ (Filtration.le _ k _ (hBV_pi w)).inter
        (S.finite_toSet.countable.measurableSet.compl.preimage (measurable_pi_apply (k + 1)))),
      measure_biUnion_finset hdS (fun w _ ↦ (Filtration.le _ k _ (hBS_pi w)).inter
        ((measurableSet_singleton none).preimage (measurable_pi_apply (k + 1))))]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac a) κ k 1 (hBV_pi w)
        S.finite_toSet.countable.measurableSet.compl,
      Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac aS) κS k 1 (hBS_pi w)
        (measurableSet_singleton none),
      pow_one, pow_one,
      setLIntegral_congr_fun (Filtration.le _ k _ (hBV_pi w)) (fun ω hω ↦ by
        rw [show ω k = (w (Fin.last k)).val from congrFun hω (Fin.last k)]),
      setLIntegral_congr_fun (Filtration.le _ k _ (hBS_pi w)) (fun ω hω ↦ by
        rw [show ω k = some (w (Fin.last k)) from congrFun hω (Fin.last k)]),
      setLIntegral_const, setLIntegral_const, mul_comm, mul_comm (κS _ _)]
    have hBV_map : markovChainLaw (Measure.dirac a) κ (BV w) =
        ((markovChainLaw (Measure.dirac a) κ).map fun ω (i : Fin (k + 1)) ↦ ω i.val)
          {fun i ↦ (w i).val} :=
      (Measure.map_apply (by fun_prop) (measurableSet_singleton _)).symm
    have hBS_map : markovChainLaw (Measure.dirac aS) κS (BS w) =
        ((markovChainLaw (Measure.dirac aS) κS).map fun ω (i : Fin (k + 1)) ↦ ω i.val)
          {fun i ↦ some (w i)} :=
      (Measure.map_apply (by fun_prop) (measurableSet_singleton _)).symm
    rw [hBV_map, hBS_map, markovChainLaw_map_prefix_apply_singleton,
      markovChainLaw_map_prefix_apply_singleton]
    have hw0 : (w 0).val = a := congrArg Subtype.val (Finset.mem_filter.mp hw).2.1
    have hw0S : some (w 0) = aS := congrArg some (Finset.mem_filter.mp hw).2.1
    rw [hw0, hw0S, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), htrans_out]
    simp [htrans_in]
  change markovChainLaw (Measure.dirac a) κ E = markovChainLaw (Measure.dirac aS) κS ES
  rw [measure_congr hE_ae, measure_congr hES_ae, measure_iUnion hEk_disj hEk_meas,
    measure_iUnion hESk_disj hESk_meas]
  exact tsum_congr hEk_eq

private lemma exists_exhaustion [Countable V] (a : V) :
    ∃ S : ℕ → Finset V, (∀ n, a ∈ S n) ∧ Monotone S ∧ (⋃ n : ℕ, (S n : Set V)) = Set.univ := by
  classical
  have : Nonempty V := ⟨a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat V
  refine ⟨fun n ↦ insert a ((Finset.range n).image e), fun n ↦ Finset.mem_insert_self a _, ?_, ?_⟩
  · intro m n hmn x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_image.mp hx' with ⟨k, hk, rfl⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k,
          Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn), rfl⟩)
  · ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨k, rfl⟩ := he x
    exact ⟨k + 1, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)⟩

/-- **Nash–Williams recurrence equivalence.** On a nontrivial countable connected locally finite
conductance network `c`, the random walk `infConductanceKernel c` is recurrent at a vertex `a` if
and only if the effective conductance from `a` to infinity vanishes (`effectiveConductanceInf c a =
0`). -/
theorem isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected) (a : V) :
    (infConductanceKernel c).IsRecurrent a ↔ effectiveConductanceInf c a = 0 := by
  classical
  let κ := infConductanceKernel c
  obtain ⟨S, haS, hmono, hunion⟩ := exists_exhaustion a
  let En : ℕ → Set (ℕ → V) := fun n ↦
    {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 < Function.hittingAfter ω {a} 1}
  let Esc : Set (ℕ → V) := {ω | Function.hittingAfter ω {a} 1 = ⊤}
  have hEn_meas : ∀ n, MeasurableSet (En n) := fun n ↦
    measurableSet_hittingAfter_coord_lt
      (S n).finite_toSet.countable.measurableSet.compl (measurableSet_singleton a) 0 1
  have hEn_anti : Antitone En := fun m n hmn ω hω ↦
    lt_of_le_of_lt (Function.hittingAfter_set_antitone ω 0
      (Set.compl_subset_compl.mpr (hmono hmn))) hω
  have hEsc_ae : (⋂ n : ℕ, En n) =ᵐ[markovChainLaw (Measure.dirac a) κ] Esc := by
    let FinVisit : ℕ → Set (ℕ → V) := fun n ↦
      {ω | Function.hittingAfter ω (S n : Set V)ᶜ 0 = ⊤ ∧
        Function.hittingAfter ω {a} 1 = ⊤}
    have hFinVisit_null : ∀ n, markovChainLaw (Measure.dirac a) κ (FinVisit n) = 0 := fun n ↦ by
      let : MeasurableSpace (Option (S n)) := ⊤
      have : MeasurableSingletonClass (Option (S n)) := ⟨fun _ ↦ trivial⟩
      let κS := conductanceKernel (wiredConductance c (S n))
      let aS : Option (S n) := some ⟨a, haS n⟩
      have hhit := wired_hit_target_ae hc hconn (S n) (haS n)
      have hzero_S : markovChainLaw (Measure.dirac aS) κS
          {ω | Function.hittingAfter ω {none} 0 = ⊤ ∧
            Function.hittingAfter ω {aS} 1 = ⊤} = 0 := by
        have hB : MeasurableSet
            {ω : ℕ → Option (S n) | Function.hittingAfter ω ({aS} ∪ {none}) 0 = ⊤} := by
          rw [show {ω : ℕ → Option (S n) | Function.hittingAfter ω ({aS} ∪ {none}) 0 = ⊤} =
              {ω | Function.hittingAfter ω ({aS} ∪ {none}) 0 ≠ ⊤}ᶜ from by ext ω; simp]
          exact (measurableSet_hittingAfter_coord_ne_top (s := {aS} ∪ {none}) trivial 0).compl
        have hae_shift :
            ({ω : ℕ → Option (S n) | Function.hittingAfter ω {none} 0 = ⊤ ∧
              Function.hittingAfter ω {aS} 1 = ⊤} : Set (ℕ → Option (S n))) =ᵐ[
            markovChainLaw (Measure.dirac aS) κS]
            ((shift (Option (S n)))^[1] ⁻¹'
              {ω | Function.hittingAfter ω ({aS} ∪ {none}) 0 = ⊤}) := by
          filter_upwards [markovChainLaw_dirac_ae_apply_zero κS aS] with ω hω0
          simp only [Set.mem_preimage, Function.iterate_one, Set.mem_ofPred_eq,
            Function.hittingAfter_eq_top_iff, Set.mem_singleton_iff, Set.mem_union,
            shift_apply, not_or]
          refine ⟨fun ⟨h1, h2⟩ j _ ↦ ⟨h2 (j + 1) (by omega), h1 (j + 1) (Nat.zero_le _)⟩,
            fun h ↦ ⟨fun j _ ↦ ?_, fun j hj ↦ ?_⟩⟩
          · rcases Nat.eq_zero_or_pos j with rfl | hp
            · simp [hω0, aS]
            · simpa [Nat.sub_add_cancel hp] using (h (j - 1) (Nat.zero_le _)).2
          · simpa [Nat.sub_add_cancel hj] using (h (j - 1) (Nat.zero_le _)).1
        rw [measure_congr hae_shift, ← Measure.map_apply (measurable_shift_iterate 1) hB,
          Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κS.measurable,
          Measure.markovChainLaw_eq_comp,
          Measure.bind_apply hB κS.markovChainKernel.measurable.aemeasurable]
        have hzero_y : ∀ y : Option (S n), κS.markovChainKernel y
            {ω | Function.hittingAfter ω ({aS} ∪ {none}) 0 = ⊤} = 0 := fun y ↦ by
          rw [Kernel.markovChainKernel_apply,
            show {ω : ℕ → Option (S n) | Function.hittingAfter ω ({aS} ∪ {none}) 0 = ⊤} =
              {ω | Function.hittingAfter ω ({aS} ∪ {none}) 0 ≠ ⊤}ᶜ from by ext ω; simp,
            prob_compl_eq_zero_iff
              (measurableSet_hittingAfter_coord_ne_top (s := {aS} ∪ {none}) trivial 0)]
          exact hhit y
        simp_rw [hzero_y]; simp
      have hle_k : ∀ k : ℕ, markovChainLaw (Measure.dirac a) κ (FinVisit n) ≤
          markovChainLaw (Measure.dirac aS) κS
            {ω | ω 0 = aS ∧ ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} := fun k ↦ by
        have hsub : FinVisit n ⊆ {ω : ℕ → V | ω 0 ≠ a} ∪
            {ω : ℕ → V | ω 0 = a ∧ ∀ i : Fin k, ω (i.val + 1) ∈ S n ∧ ω (i.val + 1) ≠ a} := by
          intro ω hω
          by_cases h0 : ω 0 = a
          · refine Or.inr ⟨h0, fun i ↦ ⟨?_,
              Function.hittingAfter_eq_top_iff.mp hω.2 (i.val + 1) (by omega)⟩⟩
            simpa using Function.hittingAfter_eq_top_iff.mp hω.1 (i.val + 1) (Nat.zero_le _)
          · exact Or.inl h0
        have hnull0 : markovChainLaw (Measure.dirac a) κ {ω : ℕ → V | ω 0 ≠ a} = 0 :=
          ae_iff.mp (markovChainLaw_dirac_ae_apply_zero κ a)
        calc markovChainLaw (Measure.dirac a) κ (FinVisit n)
            ≤ markovChainLaw (Measure.dirac a) κ ({ω : ℕ → V | ω 0 ≠ a} ∪
                {ω : ℕ → V | ω 0 = a ∧ ∀ i : Fin k, ω (i.val + 1) ∈ S n ∧ ω (i.val + 1) ≠ a}) :=
              measure_mono hsub
          _ ≤ markovChainLaw (Measure.dirac a) κ {ω : ℕ → V | ω 0 ≠ a} +
                markovChainLaw (Measure.dirac a) κ
                  {ω : ℕ → V | ω 0 = a ∧ ∀ i : Fin k, ω (i.val + 1) ∈ S n ∧ ω (i.val + 1) ≠ a} :=
              measure_union_le _ _
          _ = markovChainLaw (Measure.dirac aS) κS {ω : ℕ → Option (S n) | ω 0 = aS ∧
                ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} := by
              rw [hnull0, zero_add, stay_prefix_measure_eq hc hconn (S n) (haS n) k]
      let Ck : ℕ → Set (ℕ → Option (S n)) := fun k ↦
        {ω | ω 0 = aS ∧ ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS}
      have hCk_meas : ∀ k, MeasurableSet (Ck k) := fun k ↦ by
        have h1 : MeasurableSet {ω : ℕ → Option (S n) | ω 0 = aS} :=
          (measurableSet_singleton aS).preimage (measurable_pi_apply 0)
        have h2 : MeasurableSet {ω : ℕ → Option (S n) |
            ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} := by
          rw [show {ω : ℕ → Option (S n) |
              ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} =
              ⋂ i : Fin k, (((fun ω : ℕ → Option (S n) ↦ ω (i.val + 1)) ⁻¹'
                ({none} : Set (Option (S n)))ᶜ) ∩
                ((fun ω : ℕ → Option (S n) ↦ ω (i.val + 1)) ⁻¹'
                ({aS} : Set (Option (S n)))ᶜ)) from by ext ω; simp]
          exact MeasurableSet.iInter fun i ↦
            ((measurableSet_singleton none).compl.preimage (measurable_pi_apply (i.val + 1))).inter
              ((measurableSet_singleton aS).compl.preimage (measurable_pi_apply (i.val + 1)))
        have hEq : Ck k = {ω : ℕ → Option (S n) | ω 0 = aS} ∩
            {ω : ℕ → Option (S n) | ∀ i : Fin k, ω (i.val + 1) ≠ none ∧ ω (i.val + 1) ≠ aS} := by
          ext ω; simp [Ck]
        rw [hEq]
        exact h1.inter h2
      have htend := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac aS) κS)
        (fun k ↦ (hCk_meas k).nullMeasurableSet)
        (fun j k hjk ω hω ↦ ⟨hω.1, fun i ↦ hω.2 ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩⟩)
        ⟨0, measure_ne_top _ _⟩
      have hInter_sub : (⋂ k : ℕ, Ck k) ⊆
          {ω : ℕ → Option (S n) | Function.hittingAfter ω {none} 0 = ⊤ ∧
            Function.hittingAfter ω {aS} 1 = ⊤} := fun ω hω ↦ by
        simp only [Set.mem_iInter, Ck, Set.mem_ofPred_eq] at hω
        refine ⟨Function.hittingAfter_eq_top_iff.mpr fun j _ ↦ ?_,
          Function.hittingAfter_eq_top_iff.mpr fun j hj ↦ ?_⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hp
          · simp [(hω 0).1, aS]
          · simpa [Nat.sub_add_cancel hp] using ((hω j).2 ⟨j - 1, by omega⟩).1
        · simpa [Nat.sub_add_cancel hj] using ((hω j).2 ⟨j - 1, by omega⟩).2
      rw [nonpos_iff_eq_zero.mp ((measure_mono hInter_sub).trans hzero_S.le)] at htend
      exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle_k)
    have hall_null : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ, ∀ n, ω ∉ FinVisit n :=
      ae_all_iff.mpr fun n ↦ ae_iff.mpr (by simpa [FinVisit] using hFinVisit_null n)
    filter_upwards [hall_null] with ω hω
    simp only [Set.mem_iInter, En, Esc, Set.mem_ofPred_eq]
    constructor
    · intro hall; by_contra hne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hcov : ∀ j ≤ m, ∃ n, ω j ∈ S n := fun j _ ↦ by
        have hmem : ω j ∈ (⋃ n : ℕ, (S n : Set V)) := hunion.symm ▸ Set.mem_univ _; simpa using hmem
      choose N hN using hcov
      let M : ℕ := (Finset.range (m + 1)).sup fun j ↦ if hj : j ≤ m then N j hj else 0
      have hstay : ∀ j ≤ m, ω j ∈ S M := fun j hj ↦ by
        have hle : N j hj ≤ M := by
          have := Finset.le_sup (f := fun i ↦ if hi : i ≤ m then N i hi else 0)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          simpa [hj] using this
        exact hmono hle (hN j hj)
      have hlt := hall M; rw [← hm] at hlt
      have hne_out : Function.hittingAfter ω (S M : Set V)ᶜ 0 ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_out
      have hrout : ω r ∉ S M := by
        have := Function.hittingAfter_mem_of_ne_top hne_out; rwa [← hr] at this
      exact hrout (hstay r (WithTop.coe_lt_coe.mp (hr ▸ hlt)).le)
    · intro htop n; rw [htop]; exact lt_top_iff_ne_top.mpr fun h1 ↦ hω n ⟨h1, htop⟩
  have htend_prob : Filter.Tendsto
      (fun n ↦ (markovChainLaw (Measure.dirac a) κ).real (En n))
      Filter.atTop (nhds ((markovChainLaw (Measure.dirac a) κ).real Esc)) := by
    have ht := tendsto_measure_iInter_atTop (μ := markovChainLaw (Measure.dirac a) κ)
      (fun n ↦ (hEn_meas n).nullMeasurableSet) hEn_anti ⟨0, measure_ne_top _ _⟩
    rw [measure_congr hEsc_ae] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
  let Cn : ℕ → ℝ := fun n ↦
    sInf {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ Function.support f ⊆ (S n : Set V) ∧
      e = infNetworkEnergy c f}
  have heff_n : ∀ n : ℕ,
      Cn n = infVertexConductance c a * (markovChainLaw (Measure.dirac a) κ).real (En n) :=
    fun n ↦ by
    let : MeasurableSpace (Option (S n)) := ⊤
    have : MeasurableSingletonClass (Option (S n)) := ⟨fun _ ↦ trivial⟩
    dsimp only [Cn]
    rw [← effectiveConductance_wired_eq_sInf hc (S n) (haS n),
      effectiveConductance_singleton_eq_mul_escape (isConductanceNetwork_wiredConductance hc (S n))
        (by simp) (wired_hit_target_ae hc hconn (S n) (haS n)),
      vertexConductance_wiredConductance_some hc (S n) ⟨a, haS n⟩,
      Measure.real, Measure.real, escape_prob_eq_wired hc hconn (S n) (haS n)]
  have hCn_ge : ∀ n, effectiveConductanceInf c a ≤ Cn n := fun n ↦ by
    have hne : {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ Function.support f ⊆ (S n : Set V) ∧
        e = infNetworkEnergy c f}.Nonempty := by
      refine ⟨_, fun x ↦ if x = a then 1 else 0, by simp, fun x hx ↦ ?_, rfl⟩
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hx
      exact hx ▸ Finset.mem_coe.mpr (haS n)
    refine le_csInf hne ?_
    rintro _ ⟨f, hfa, hfsub, rfl⟩
    exact effectiveConductanceInf_le_infNetworkEnergy c hfa ((S n).finite_toSet.subset hfsub)
  have hCn_lim : effectiveConductanceInf c a =
      infVertexConductance c a * (markovChainLaw (Measure.dirac a) κ).real Esc := by
    have htend_Cn : Filter.Tendsto Cn Filter.atTop
        (nhds (infVertexConductance c a * (markovChainLaw (Measure.dirac a) κ).real Esc)) := by
      rw [show Cn = fun n ↦
          infVertexConductance c a * (markovChainLaw (Measure.dirac a) κ).real (En n) from
        funext heff_n]
      exact htend_prob.const_mul (infVertexConductance c a)
    refine le_antisymm (ge_of_tendsto' htend_Cn hCn_ge) ?_
    rw [effectiveConductanceInf_def]
    refine le_csInf (by
      refine ⟨_, fun x ↦ if x = a then 1 else 0, by simp,
        (Set.finite_singleton a).subset fun x hx ↦ ?_, rfl⟩
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hx
      exact Set.mem_singleton_iff.mpr hx) ?_
    rintro _ ⟨f, hfa, hf_fin, rfl⟩
    have hcov : ∀ x ∈ hf_fin.toFinset, ∃ n, x ∈ S n := fun x _ ↦ by
      have hmem : x ∈ (⋃ n : ℕ, (S n : Set V)) := hunion.symm ▸ Set.mem_univ _; simpa using hmem
    choose N hN using hcov
    let M : ℕ := hf_fin.toFinset.sup fun x ↦ if hx : x ∈ hf_fin.toFinset then N x hx else 0
    have hf_SM : Function.support f ⊆ (S M : Set V) := fun x hx ↦ by
      have hx' : x ∈ hf_fin.toFinset := hf_fin.mem_toFinset.mpr hx
      have hle : N x hx' ≤ M := by
        have hsup := Finset.le_sup
          (f := fun y ↦ if hy : y ∈ hf_fin.toFinset then N y hy else 0) hx'
        have hval : (if hy : x ∈ hf_fin.toFinset then N x hy else 0) = N x hx' := by simp [hx']
        exact hval ▸ hsup
      exact Finset.mem_coe.mpr (hmono hle (hN x hx'))
    have hCn_anti : Antitone Cn := fun m n hmn ↦ by
      rw [heff_n m, heff_n n]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hEn_anti hmn)))
        (infVertexConductance_nonneg c a)
    have hle_M : Cn M ≤ infNetworkEnergy c f :=
      csInf_le ⟨0, by rintro _ ⟨g, -, -, rfl⟩; exact infNetworkEnergy_nonneg c g⟩
        ⟨f, hfa, hf_SM, rfl⟩
    exact (le_of_tendsto htend_Cn (Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ hCn_anti hn⟩)).trans
      hle_M
  have hva_pos : 0 < infVertexConductance c a := infVertexConductance_pos_of_connected hc hconn a
  have hEsc_meas : MeasurableSet Esc := by
    rw [show Esc = {ω : ℕ → V | Function.hittingAfter ω {a} 1 ≠ ⊤}ᶜ from by
      ext ω; simp [Esc]]
    exact (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1).compl
  have hEsc_compl : {ω : ℕ → V | Function.hittingAfter ω {a} 1 ≠ ⊤} = Escᶜ := by
    ext ω; simp [Esc]
  rw [Kernel.isRecurrent_iff, hCn_lim, mul_eq_zero, or_iff_right hva_pos.ne', Measure.real,
    ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _), hEsc_compl,
    prob_compl_eq_one_iff hEsc_meas]

/-- **Nash–Williams transience equivalence.** On a nontrivial countable connected locally finite
conductance network `c`, the random walk `infConductanceKernel c` is transient at a vertex `a` if
and only if `0 < effectiveConductanceInf c a`. -/
theorem isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected) (a : V) :
    (infConductanceKernel c).IsTransient a ↔ 0 < effectiveConductanceInf c a := by
  rw [Kernel.isTransient_iff,
    isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc hconn a]
  exact ⟨fun hne ↦ lt_of_le_of_ne (effectiveConductanceInf_nonneg c a) (Ne.symm hne),
    fun hpos ↦ hpos.ne'⟩

/-- **Summable-resistance ray transience criterion.** On a nontrivial countable connected locally
finite conductance network `c`, if there exists an injective ray `v : ℕ → V` starting at `v 0 = a`
with positive conductances and summable edge resistances, then `infConductanceKernel c` is
transient at `a`. -/
theorem isTransient_infConductanceKernel_of_ray_summable
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {c : V → V → ℝ≥0} (hc : IsLocallyFiniteConductance c)
    (hconn : (conductanceSupportGraph c).Connected) {a : V} {v : ℕ → V}
    (hv_inj : Function.Injective v) (hv0 : v 0 = a) (hcpos : ∀ n, 0 < c (v n) (v (n + 1)))
    (hsumm : Summable fun n ↦ ((c (v n) (v (n + 1)) : ℝ))⁻¹) :
    (infConductanceKernel c).IsTransient a :=
  (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos hc hconn a).mpr
    (pos_effectiveConductanceInf_of_ray_summable hc hv_inj hv0 hcpos hsumm)

end NashWilliamsProof

/-! ### `[Nontrivial]` half-line recurrence and transience witnesses on `ℕ` -/

section NatWitnesses

private def natHalfLineConductance (w : ℕ → ℝ≥0) (x y : ℕ) : ℝ≥0 :=
  if y = x + 1 then w x else if x = y + 1 then w y else 0

private lemma isLocallyFiniteConductance_natHalfLine (w : ℕ → ℝ≥0) :
    IsLocallyFiniteConductance (natHalfLineConductance w) := by
  rw [isLocallyFiniteConductance_iff, isConductanceNetwork_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [natHalfLineConductance]; split_ifs <;> first | rfl | omega
  · refine (({x + 1, x - 1} : Finset ℕ).finite_toSet).subset fun y hy ↦ ?_
    simp only [Function.mem_support, natHalfLineConductance, ne_eq] at hy
    by_cases h1 : y = x + 1
    · simp [h1]
    · by_cases h2 : x = y + 1
      · simp [show y = x - 1 by omega]
      · simp [h1, h2] at hy

private lemma connected_conductanceSupportGraph_natHalfLine {w : ℕ → ℝ≥0} (hw : ∀ n, 0 < w n) :
    (conductanceSupportGraph (natHalfLineConductance w)).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hreach0 : ∀ n : ℕ, (conductanceSupportGraph (natHalfLineConductance w)).Reachable 0 n := by
    intro n; induction n with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_); rw [conductanceSupportGraph_adj]
      exact ⟨by omega, Or.inl (by simpa [natHalfLineConductance] using hw n)⟩
  exact (hreach0 x).symm.trans (hreach0 y)

/-- **Recurrence witness on `ℕ`.** The unit-conductance half-line on `ℕ` is locally finite and
connected, has zero effective conductance to infinity from `0`, and is recurrent. -/
theorem natUnitHalfLine_recurrent :
    let c := fun x y : ℕ ↦ if y = x + 1 then (1 : ℝ≥0) else if x = y + 1 then 1 else 0
    IsLocallyFiniteConductance c ∧
    (conductanceSupportGraph c).Connected ∧
    effectiveConductanceInf c 0 = 0 ∧
    (infConductanceKernel c).IsRecurrent 0 := by
  let c := natHalfLineConductance (fun _ ↦ 1)
  have hc : IsLocallyFiniteConductance c := isLocallyFiniteConductance_natHalfLine _
  have hconn : (conductanceSupportGraph c).Connected :=
    connected_conductanceSupportGraph_natHalfLine fun _ ↦ zero_lt_one
  have heff0 : effectiveConductanceInf c 0 = 0 := by
    let f : ℕ → ℕ → ℝ := fun n x ↦
      if x ≤ n then (n + 1 - x : ℝ) / (n + 1 : ℝ) else 0
    have hfa : ∀ n, f n 0 = 1 := fun n ↦ by
      dsimp only [f]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [hne]
    have hfin : ∀ n, (Function.support (f n)).Finite := fun n ↦
      ((Finset.range (n + 1)).finite_toSet).subset fun x hx ↦ by
        simp only [Function.mem_support, f, ne_eq] at hx
        by_contra hnot
        have hlt : ¬ x ≤ n := by
          simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot; omega
        simp [hlt] at hx
    have henergy : ∀ n, infNetworkEnergy c (f n) = 1 / (n + 1 : ℝ) := fun n ↦ by
      let S : Finset ℕ := Finset.range (n + 2)
      have hS : Function.support (f n) ⊆ (S : Set ℕ) := fun x hx ↦ by
        simp only [Function.mem_support, f, ne_eq] at hx
        by_contra hnot
        have hlt : ¬ x ≤ n := by
          simp only [S, Finset.mem_coe, Finset.mem_range, not_lt] at hnot; omega
        simp [hlt] at hx
      have hnb : ∀ x ∈ Function.support (f n), Function.support (c x) ⊆ (S : Set ℕ) :=
        fun x hx y hy ↦ by
          have hxle : x ≤ n := by by_contra hlt; simp [Function.mem_support, f, hlt] at hx
          simp only [Function.mem_support, c, natHalfLineConductance, ne_eq] at hy
          by_cases h1 : y = x + 1
          · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
          · by_cases h2 : x = y + 1
            · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · simp [h1, h2] at hy
      rw [infNetworkEnergy_eq_half_sum_of_support_subset hc hS hnb]
      have hstep : ∀ x : ℕ, x ≤ n → (f n x - f n (x + 1)) ^ 2 = (1 / (n + 1 : ℝ)) ^ 2 :=
        fun x hx ↦ by
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        dsimp only [f]
        by_cases hx1 : x + 1 ≤ n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
          push_cast; field_simp [hne]; ring
        · have hxn : x = n := by omega
          subst hxn
          rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
          field_simp [hne]; ring
      have hrow : ∀ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f n x - f n y) ^ 2 =
          (if x ≤ n then (1 / (n + 1 : ℝ)) ^ 2 else 0) +
          (if 1 ≤ x then (1 / (n + 1 : ℝ)) ^ 2 else 0) := fun x hx ↦ by
        have hxlt : x < n + 2 := Finset.mem_range.mp hx
        have hterm : ∀ y ∈ S, (c x y : ℝ) * (f n x - f n y) ^ 2 =
            (if y = x + 1 then (if x ≤ n then (1 / (n + 1 : ℝ)) ^ 2 else 0) else 0) +
            (if x = y + 1 then (1 / (n + 1 : ℝ)) ^ 2 else 0) := fun y _ ↦ by
          by_cases h1 : y = x + 1
          · subst h1
            have hc1 : (c x (x + 1) : ℝ) = 1 := by simp [c, natHalfLineConductance]
            have hne2 : x ≠ x + 1 + 1 := by omega
            rw [hc1, one_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hne2, add_zero]
            by_cases hxn : x ≤ n
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxn h, hstep x hxn]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxn]
              simp [f, hxn, show ¬ x + 1 ≤ n by omega]
          · by_cases h2 : x = y + 1
            · subst h2
              have hc1 : (c (y + 1) y : ℝ) = 1 := by
                dsimp only [c, natHalfLineConductance]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                  ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
                norm_num
              rw [hc1, one_mul, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add,
                show (f n (y + 1) - f n y) ^ 2 = (f n y - f n (y + 1)) ^ 2 by ring,
                hstep y (by omega)]
            · simp [c, natHalfLineConductance, h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        · by_cases hxn : x ≤ n
          · rw [Finset.sum_ite_eq' S (x + 1),
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hxn h]
          · simp [hxn]
        · by_cases hx1 : 1 ≤ x
          · have hiff : ∀ y ∈ S, (if x = y + 1 then (1 / (n + 1 : ℝ)) ^ 2 else 0) =
                if y = x - 1 then (1 / (n + 1 : ℝ)) ^ 2 else 0 := fun y _ ↦ by
              by_cases hy : y = x - 1
              · have hxy : x = y + 1 := by omega
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hy h]
              · have hxy : x ≠ y + 1 := by omega
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hy]
            rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq' S (x - 1),
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
          · have hx0 : x = 0 := by omega
            subst hx0
            simp
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
      have hs1 : (∑ x ∈ S, if x ≤ n then (1 / (n + 1 : ℝ)) ^ 2 else 0) =
          (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          show S.filter (· ≤ n) = Finset.range (n + 1) from by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_range]; omega,
          Finset.card_range]; push_cast; rfl
      have hs2 : (∑ x ∈ S, if 1 ≤ x then (1 / (n + 1 : ℝ)) ^ 2 else 0) =
          (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hdisj : Disjoint ({0} : Finset ℕ) (S.filter (1 ≤ ·)) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hc' := Finset.card_union_of_disjoint hdisj
        rw [show {0} ∪ S.filter (1 ≤ ·) = S from by
            ext x; simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_range]; omega,
          Finset.card_singleton, Finset.card_range] at hc'
        rw [show (S.filter (1 ≤ ·)).card = n + 1 by omega]; push_cast; rfl
      rw [hs1, hs2]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; norm_num
    refine effectiveConductanceInf_eq_zero_of_tendsto c hfa hfin ?_
    simp_rw [henergy]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨hc, hconn, heff0,
    (isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc hconn 0).mpr heff0⟩

/-- **Transience witness on `ℕ`.** The exponential-conductance half-line `c(n, n + 1) = 2 ^ n` on
`ℕ` is locally finite, connected, has strictly positive effective conductance to infinity, and is
transient. -/
theorem natExpHalfLine_transient :
    let c := fun x y : ℕ ↦
      if y = x + 1 then (2 : ℝ≥0) ^ x else if x = y + 1 then (2 : ℝ≥0) ^ y else 0
    IsLocallyFiniteConductance c ∧
    (conductanceSupportGraph c).Connected ∧
    0 < effectiveConductanceInf c 0 ∧
    (infConductanceKernel c).IsTransient 0 := by
  let c := natHalfLineConductance (fun n ↦ (2 : ℝ≥0) ^ n)
  have hc : IsLocallyFiniteConductance c := isLocallyFiniteConductance_natHalfLine _
  have hconn : (conductanceSupportGraph c).Connected :=
    connected_conductanceSupportGraph_natHalfLine fun n ↦ pow_pos (by norm_num) n
  have hcpos : ∀ n : ℕ, 0 < c n (n + 1) := fun n ↦ by simp [c, natHalfLineConductance]
  have hsumm : Summable fun n : ℕ ↦ ((c n (n + 1) : ℝ))⁻¹ := by
    rw [show (fun n : ℕ ↦ ((c n (n + 1) : ℝ))⁻¹) = fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n from
      funext fun n ↦ by
        rw [show (c n (n + 1) : ℝ) = (2 : ℝ) ^ n by simp [c, natHalfLineConductance],
          one_div, inv_pow]]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpos : 0 < effectiveConductanceInf c 0 :=
    pos_effectiveConductanceInf_of_ray_summable hc Function.injective_id rfl hcpos hsumm
  exact ⟨hc, hconn, hpos,
    (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos hc hconn 0).mpr hpos⟩

end NatWitnesses

end ProbabilityTheory

end
