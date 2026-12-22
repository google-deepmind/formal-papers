module

public import PaperLib.Analysis.BoundedVariation.OneDimDecomposition
public import TauCeti.Analysis.BoundedVariation.OneDimensional.Cantor

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.VectorMeasure.IntervalIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Three-Part Function Decomposition on `(a, b)` for One-Dimensional BV Functions

This module proves the canonical three-part function-level decomposition of a one-dimensional
BV function `u ∈ BV(a, b)` (`TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`) into an
absolutely continuous part `u_a`, a pure jump function `u_j`, and a continuous Cantor (singular
continuous) part `u_c`, matching the Lebesgue–atomic decomposition of `derivSignedMeasure a b u`.

## Main declarations

* `MeasureTheory.mapSignedMeasureIoo`, `MeasureTheory.comapSignedMeasureIoo_mapSignedMeasureIoo`,
  `MeasureTheory.variation_mapSignedMeasureIoo`: pushforward of a signed measure from `(a, b)` to
  `ℝ`.
* `MeasureTheory.pureJumpFunction`: cumulative pure jump function
  `x ↦ ∑' y : {y // y ∈ approxJumpSet a b u ∧ y ≤ x}, approxJump u y.1`.
* `MeasureTheory.exists_three_part_decomposition_Ioo`: for `a < b`, `u ∈ BV(a, b)`, and any
  right-continuous globally-BV representative `uR` of `u`, constructs `u_a`, `u_j`, `u_c`
  satisfying `u = u_a + u_j + u_c` a.e. on `(a, b)`, `uR = u_a + u_j + u_c` pointwise on `(a, b)`,
  `AbsolutelyContinuousOnInterval u_a a b` with `deriv u_a = (Du).rnDeriv (lebesgueIoo a b)` a.e.
  and `Du_a = (Du).acPart`, `u_j = pureJumpFunction a b u` with `Du_j = (Du).atomicPart`, and
  `ContinuousOn u_c (Icc a b)` with `Du_c = (Du).singularContinuousPart`.
* `MeasureTheory.three_part_decomposition_unitInterval_witness`: concrete non-vacuity witness
  `u(x) = x + 1_{[1/2, ∞)}(x) + cantorFunction(x)` on `(0, 1)` with simultaneously nonzero
  absolutely continuous, atomic, and singular-continuous derivative parts.

## References

* Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt, *Eigendamage: an Eigendeformation model for
  the variational approximation of cohesive fracture -- a one-dimensional case study*,
  arXiv:2106.06470 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ENNReal NNReal Distributions

namespace MeasureTheory

/-- Pushforward of a signed measure on `Set.Ioo a b` along `Subtype.val : Set.Ioo a b → ℝ`. -/
def mapSignedMeasureIoo (a b : ℝ) (σ : SignedMeasure (Ioo a b)) : SignedMeasure ℝ :=
  σ.map ((↑) : Ioo a b → ℝ)

@[simp] theorem mapSignedMeasureIoo_apply (a b : ℝ) (σ : SignedMeasure (Ioo a b))
    {s : Set ℝ} (hs : MeasurableSet s) :
    mapSignedMeasureIoo a b σ s = σ (((↑) : Ioo a b → ℝ) ⁻¹' s) :=
  VectorMeasure.map_apply σ measurable_subtypeVal hs

theorem comapSignedMeasureIoo_mapSignedMeasureIoo (a b : ℝ) (σ : SignedMeasure (Ioo a b)) :
    comapSignedMeasureIoo a b (mapSignedMeasureIoo a b σ) = σ := by
  ext s hs
  rw [comapSignedMeasureIoo_apply a b _ hs,
    mapSignedMeasureIoo_apply a b σ ((measurableEmbedding_coe_Ioo a b).measurableSet_image.mpr hs),
    preimage_image_eq s Subtype.val_injective]

theorem variation_mapSignedMeasureIoo (a b : ℝ) (σ : SignedMeasure (Ioo a b)) :
    (mapSignedMeasureIoo a b σ).variation = σ.variation.map ((↑) : Ioo a b → ℝ) :=
  (measurableEmbedding_coe_Ioo a b).variation_map

private lemma cumulative_mapSignedMeasureIoo_props {a b : ℝ} (σ : SignedMeasure (Ioo a b)) :
    let F : ℝ → ℝ := fun x ↦ mapSignedMeasureIoo a b σ (Iic x)
    (∀ x ≤ a, F x = 0) ∧
    (∀ x ≥ b, F x = σ univ) ∧
    (∀ x, ContinuousWithinAt F (Ici x) x) ∧
    (∃ hF : BoundedVariationOn F univ,
      hF.vectorMeasure = mapSignedMeasureIoo a b σ ∧
      derivSignedMeasure a b F = σ ∧
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ F) := by
  let μ := mapSignedMeasureIoo a b σ
  let F : ℝ → ℝ := fun x ↦ μ (Iic x)
  have hle_a : ∀ x ≤ a, F x = 0 := fun x hx ↦ by
    dsimp [F, μ]
    rw [mapSignedMeasureIoo_apply a b σ measurableSet_Iic]
    have hemp : ((↑) : Ioo a b → ℝ) ⁻¹' Iic x = ∅ := by
      ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact (hx.trans_lt z.property.1).not_ge
    rw [hemp, VectorMeasure.empty]
  have hge_b : ∀ x ≥ b, F x = σ univ := fun x hx ↦ by
    dsimp [F, μ]
    rw [mapSignedMeasureIoo_apply a b σ measurableSet_Iic]
    have huniv : ((↑) : Ioo a b → ℝ) ⁻¹' Iic x = univ := by
      ext z; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact z.property.2.le.trans hx
    rw [huniv]
  have hvar_le : eVariationOn F univ ≤ μ.variation univ := by
    refine iSup_le fun ⟨n, p, hp_mono, _⟩ ↦ ?_
    have hstep (i : Finset.range n) :
        edist (F (p (i.val + 1))) (F (p i.val)) ≤ μ.variation (Ioc (p i.val) (p (i.val + 1))) := by
      have hle : p i.val ≤ p (i.val + 1) := hp_mono (Nat.le_succ i.val)
      have hdiff : F (p (i.val + 1)) - F (p i.val) = μ (Ioc (p i.val) (p (i.val + 1))) := by
        dsimp [F]
        have hu : Iic (p i.val) ∪ Ioc (p i.val) (p (i.val + 1)) = Iic (p (i.val + 1)) :=
          Iic_union_Ioc_eq_Iic hle
        have hd : Disjoint (Iic (p i.val)) (Ioc (p i.val) (p (i.val + 1))) :=
          Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.1.not_ge hz₁
        have hadd := VectorMeasure.of_union (v := μ) hd measurableSet_Iic measurableSet_Ioc
        rw [hu] at hadd; linarith
      rw [eDist_eq_eNorm_sub, hdiff]
      exact VectorMeasure.eNorm_measure_le_variation μ _
    calc
      ∑ i ∈ Finset.range n, edist (F (p (i + 1))) (F (p i))
          ≤ ∑ i ∈ Finset.range n, μ.variation (Ioc (p i) (p (i + 1))) := by
            rw [← Finset.sum_attach (Finset.range n)]
            refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq ?_
            exact Finset.sum_attach (Finset.range n) fun i ↦ μ.variation (Ioc (p i) (p (i + 1)))
      _ ≤ μ.variation univ := by
            classical
            let S : Finset ℕ := (Finset.range n).filter (fun i ↦ p i < p (i + 1))
            have hdisj : (S : Set ℕ).PairwiseDisjoint (fun i ↦ Ioc (p i) (p (i + 1))) := by
              intro i _ j _ hij
              rw [Function.onFun, Set.disjoint_left]
              intro z hzi hzj
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · have hpij : p (i + 1) ≤ p j := hp_mono (Nat.succ_le_of_lt hlt)
                linarith [hzi.2, hzj.1]
              · have hpji : p (j + 1) ≤ p i := hp_mono (Nat.succ_le_of_lt hgt)
                linarith [hzj.2, hzi.1]
            have hsum_eq : ∑ i ∈ Finset.range n, μ.variation (Ioc (p i) (p (i + 1))) =
                ∑ i ∈ S, μ.variation (Ioc (p i) (p (i + 1))) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ p i < p (i + 1))]
              have hzero : ∑ i ∈ (Finset.range n).filter (fun i ↦ ¬p i < p (i + 1)),
                  μ.variation (Ioc (p i) (p (i + 1))) = 0 := by
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                rw [Finset.mem_filter, not_lt] at hi
                simp [Ioc_eq_empty_of_le hi.2]
              rw [hzero, add_zero]
            rw [hsum_eq, ← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
            exact measure_mono (subset_univ _)
  have hF_bv : BoundedVariationOn F univ :=
    ne_top_of_le_ne_top (measure_ne_top μ.variation univ) hvar_le
  have hF_rc : ∀ x : ℝ, ContinuousWithinAt F (Ici x) x := fun x ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hanti : Antitone (fun n : ℕ ↦ Ioc x (x + 1 / ((n : ℝ) + 1))) := fun m n hmn y hy ↦
      ⟨hy.1, hy.2.trans <| add_le_add_right
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) x⟩
    have hinter : (⋂ n : ℕ, Ioc x (x + 1 / ((n : ℝ) + 1))) = ∅ := by
      ext y
      simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
      by_cases hxy : x < y
      · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y - x))
        refine ⟨n, fun ⟨_, hy2⟩ ↦ ?_⟩
        have hpos : 0 < y - x := sub_pos.mpr hxy
        have hlt : 1 / ((n : ℝ) + 1) < y - x := by
          rw [div_lt_iff₀ (by positivity)]
          have hn' : 1 < (y - x) * (n : ℝ) := by
            have := (div_lt_iff₀ hpos).mp hn; linarith
          nlinarith
        linarith
      · exact ⟨0, fun ⟨hy1, _⟩ ↦ hxy hy1⟩
    have htend_var : Tendsto (fun n : ℕ ↦ μ.variation (Ioc x (x + 1 / ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop
        (fun n ↦ measurableSet_Ioc.nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ.variation _⟩
      rwa [hinter, measure_empty] at ht
    have hev := (tendsto_order.mp htend_var).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨N, hN⟩ := hev.exists
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hdist
    have hsub : Ioc x y ⊆ Ioc x (x + 1 / ((N : ℝ) + 1)) := fun z hz ↦
      ⟨hz.1, hz.2.trans (by linarith)⟩
    have hdiff : F y - F x = μ (Ioc x y) := by
      dsimp [F]
      have hu : Iic x ∪ Ioc x y = Iic y := Iic_union_Ioc_eq_Iic hy
      have hd : Disjoint (Iic x) (Ioc x y) :=
        Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.1.not_ge hz₁
      have hadd := VectorMeasure.of_union (v := μ) hd measurableSet_Iic measurableSet_Ioc
      rw [hu] at hadd; linarith
    rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
    have hnorm : ‖μ (Ioc x y)‖ₑ ≤ μ.variation (Ioc x y) :=
      VectorMeasure.eNorm_measure_le_variation μ _
    have hlt : ‖μ (Ioc x y)‖ₑ < ENNReal.ofReal ε :=
      (hnorm.trans (measure_mono hsub)).trans_lt hN
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  have hvm_eq : hF_bv.vectorMeasure = μ := by
    have h_iic (x : ℝ) : hF_bv.vectorMeasure (Iic x) = μ (Iic x) := by
      rw [hF_bv.vectorMeasure_Iic, (hF_rc x).rightLim_eq]
      have hbot : Tendsto F atBot (𝓝 0) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [eventually_le_atBot a] with z hz using (hle_a z hz).symm)
      rw [hbot.limUnder_eq, sub_zero]
    have h_iio (x : ℝ) : hF_bv.vectorMeasure (Iio x) = μ (Iio x) := by
      let seq : ℕ → Set ℝ := fun n ↦ Iic (x - 1 / ((n : ℝ) + 1))
      have hmono : Monotone seq := fun m n hmn z hz ↦
        hz.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) x)
      have hunion : (⋃ n, seq n) = Iio x := by
        ext z; simp only [mem_iUnion, seq, mem_Iic, mem_Iio]
        refine ⟨fun ⟨n, hz⟩ ↦ lt_of_le_of_lt hz (sub_lt_self x (by positivity)), fun hz ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - z))
        refine ⟨n, ?_⟩
        have hpos : 0 < x - z := sub_pos.mpr hz
        have hlt : 1 / ((n : ℝ) + 1) < x - z := by
          rw [div_lt_iff₀ (by positivity)]
          have hn' : 1 < (x - z) * (n : ℝ) := by have := (div_lt_iff₀ hpos).mp hn; linarith
          nlinarith
        linarith
      have ht₁ := hF_bv.vectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat hmono
        fun _ ↦ measurableSet_Iic
      have ht₂ := μ.tendsto_vectorMeasure_iUnion_atTop_nat hmono fun _ ↦ measurableSet_Iic
      rw [hunion] at ht₁ ht₂
      simp_rw [seq, h_iic] at ht₁
      exact tendsto_nhds_unique ht₁ ht₂
    refine VectorMeasure.ext_of_Icc _ _ fun u v huv ↦ ?_
    have hu : Iio u ∪ Icc u v = Iic v := Iio_union_Icc_eq_Iic huv
    have hd : Disjoint (Iio u) (Icc u v) :=
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₁.not_ge hz₂.1
    have h₁ := VectorMeasure.of_union (v := hF_bv.vectorMeasure) hd
      measurableSet_Iio measurableSet_Icc
    have h₂ := VectorMeasure.of_union (v := μ) hd measurableSet_Iio measurableSet_Icc
    rw [hu, h_iic v, h_iio u] at h₁
    rw [hu] at h₂
    linarith
  have hdsm : derivSignedMeasure a b F = σ := by
    rw [derivSignedMeasure_eq_comap_vectorMeasure hF_bv, hvm_eq,
      comapSignedMeasureIoo_mapSignedMeasureIoo]
  have hmemBV : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ F :=
    memBV_iff.mpr ⟨(hF_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self, hF_bv.totalVariationOn_lt_top _⟩
  exact ⟨hle_a, hge_b, hF_rc, hF_bv, hvm_eq, hdsm, hmemBV⟩

/-- Cumulative **pure jump function** on `ℝ` associated to `u` on `(a, b)`, summing
`approxJump u y` over all `y ∈ approxJumpSet a b u` with `y ≤ x`. -/
def pureJumpFunction (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' y : {y : ℝ // y ∈ approxJumpSet a b u ∧ y ≤ x}, approxJump u y.val

private lemma pureJumpFunction_eq_atomicPart_Iic {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u) (x : ℝ) :
    pureJumpFunction a b u x =
      mapSignedMeasureIoo a b (derivSignedMeasure a b u).atomicPart (Iic x) := by
  let μ := derivSignedMeasure a b u
  let S : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' Iic x
  have hSm : MeasurableSet S := measurableSet_Iic.preimage measurable_subtypeVal
  rw [mapSignedMeasureIoo_apply a b μ.atomicPart measurableSet_Iic]
  change pureJumpFunction a b u x = μ.atomicPart S
  obtain ⟨hcnt, -, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  let J := approxJumpSet a b u
  have hpure_eq : pureJumpFunction a b u x =
      ∑' y : J, if y.val ≤ x then approxJump u y.val else 0 := by
    let P : Set J := {y : J | y.val ≤ x}
    let e : {y : ℝ // y ∈ J ∧ y ≤ x} ≃ P :=
      { toFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
        invFun := fun y ↦ ⟨y.val.val, ⟨y.val.property, y.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    calc
      pureJumpFunction a b u x
          = ∑' y : P, approxJump u y.val.val :=
            e.tsum_eq (fun y : P ↦ approxJump u y.val.val) |>.symm ▸ rfl
      _ = ∑' y : J, P.indicator (fun y : J ↦ approxJump u y.val) y :=
            tsum_subtype P (fun y : J ↦ approxJump u y.val)
      _ = ∑' y : J, if y.val ≤ x then approxJump u y.val else 0 := by
            refine tsum_congr fun y ↦ ?_
            by_cases hy : y.val ≤ x
            · simp [P, hy]
            · simp [P, hy]
  rw [hpure_eq]
  have _ : Countable J := hcnt.to_subtype
  let g : J → Ioo a b := fun y ↦ ⟨y.val, y.property.1⟩
  have hg_inj : Function.Injective g := fun y₁ y₂ h ↦
    Subtype.ext (congrArg (fun z : Ioo a b ↦ z.val) h)
  have hrange_cnt : (range g).Countable := countable_range g
  have hrange_meas : MeasurableSet (range g) := hrange_cnt.measurableSet
  have hcompl_zero : μ.atomicPart (S \ range g) = 0 := by
    have hvar0 : μ.atomicPart.totalVariation (S \ range g) = 0 := by
      rcases SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart μ with ⟨A, hAc, hA0⟩
      have h1 : μ.atomicPart.totalVariation ((S \ range g) ∩ A) = 0 := by
        have hcnt_inter : ((S \ range g) ∩ A).Countable := hAc.mono inter_subset_right
        let T : Set (Ioo a b) := (S \ range g) ∩ A
        have _ : Countable T := hcnt_inter.to_subtype
        have hsub : T ⊆ ⋃ z : T, {z.val} := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_singleton z⟩
        have hzero (z : T) : μ.atomicPart.totalVariation {z.val} = 0 := by
          refine le_antisymm ((SignedMeasure.totalVariation_atomicPart_le μ {z.val}).trans ?_)
            zero_le
          rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_apply_singleton,
            nonpos_iff_eq_zero, eNorm_eq_zero]
          by_contra hnez
          rw [derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu z.val] at hnez
          exact z.property.1.2 ⟨⟨z.val.val, z.val.property, hnez⟩, rfl⟩
        refine le_antisymm ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)) zero_le
        simp [hzero]
      have h2 : μ.atomicPart.totalVariation ((S \ range g) \ A) = 0 :=
        measure_mono_null (fun z hz ↦ hz.2) hA0
      refine le_antisymm ?_ zero_le
      calc
        μ.atomicPart.totalVariation (S \ range g)
            ≤ μ.atomicPart.totalVariation (((S \ range g) ∩ A) ∪ ((S \ range g) \ A)) :=
              measure_mono (by rw [inter_union_sdiff])
        _ ≤ μ.atomicPart.totalVariation ((S \ range g) ∩ A) +
              μ.atomicPart.totalVariation ((S \ range g) \ A) := measure_union_le _ _
        _ = 0 := by rw [h1, h2, add_zero]
    exact abs_nonpos_iff.mp <| (μ.atomicPart.norm_le_totalVariation (S \ range g)).trans <| by
      simp [measureReal_def, hvar0]
  let fset : J → Set (Ioo a b) := fun y ↦ if y.val ≤ x then {g y} else ∅
  have hfset_meas (y : J) : MeasurableSet (fset y) := by
    dsimp [fset]; split_ifs <;> simp
  have hfset_disj : Pairwise (Disjoint on fset) := by
    intro y₁ y₂ hne
    rw [Function.onFun]; dsimp [fset]
    split_ifs <;> simp [hg_inj.ne hne]
  have hfset_union : (⋃ y : J, fset y) = S ∩ range g := by
    ext z
    simp only [mem_iUnion, fset, mem_inter_iff, mem_range]
    constructor
    · rintro ⟨y, hy⟩
      split_ifs at hy with hyx
      · rw [mem_singleton_iff] at hy
        subst hy
        exact ⟨hyx, y, rfl⟩
      · exact False.elim hy
    · rintro ⟨hzS, y, rfl⟩
      have hyx : y.val ≤ x := hzS
      exact ⟨y, by simp [hyx]⟩
  have hatom_single (y : J) : μ.atomicPart {g y} = approxJump u y.val := by
    have hsplit := congrArg (fun m : SignedMeasure (Ioo a b) ↦ m {g y})
      (SignedMeasure.atomicPart_add_diffusePart μ)
    simp only [add_apply, SignedMeasure.isDiffuseSignedMeasure_diffusePart μ (g y),
      add_zero] at hsplit
    exact hsplit.trans (derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu (g y))
  have hS_split : μ.atomicPart S = μ.atomicPart (S ∩ range g) + μ.atomicPart (S \ range g) := by
    have hdisj_sr : Disjoint (S ∩ range g) (S \ range g) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← VectorMeasure.of_union hdisj_sr (hSm.inter hrange_meas) (hSm.diff hrange_meas),
      inter_union_sdiff]
  rw [hS_split, hcompl_zero, add_zero, ← hfset_union,
    VectorMeasure.of_disjoint_iUnion hfset_meas hfset_disj]
  congr 1 with y
  dsimp [fset]
  split_ifs with hyx
  · exact (hatom_single y).symm
  · exact (VectorMeasure.empty _).symm

private lemma derivSignedMeasure_of_absolutelyContinuousOnInterval {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ f ∧
      derivSignedMeasure a b f =
        (lebesgueIoo a b).withDensityᵥ (fun x : Ioo a b ↦ deriv f x.val) := by
  let f_ext : ℝ → ℝ := IccExtend hab.le (fun x : Icc a b ↦ f x.val)
  have hf_bv_icc : BoundedVariationOn f (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hf.boundedVariationOn
  have hf_ext_bv : BoundedVariationOn f_ext univ :=
    (boundedVariationOn_IccExtend_iff hab.le).mpr hf_bv_icc
  have hf_ext_eq : EqOn f_ext f (Icc a b) := fun x hx ↦ IccExtend_of_mem hab.le _ hx
  have hf_ae : f_ext =ᵐ[volume.restrict (Ioo a b)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hf_ext_eq (Ioo_subset_Icc_self hx)
  have hf_memBV : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ f := by
    rw [← memBV_congr_ae hf_ae]
    exact memBV_iff.mpr ⟨(hf_ext_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self, hf_ext_bv.totalVariationOn_lt_top _⟩
  refine ⟨hf_memBV, ?_⟩
  have hderiv_int_ioc : IntegrableOn (deriv f) (Ioc a b) volume := by
    have hii := hf.intervalIntegrable_deriv
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hii
  have hderiv_int_ioo : IntegrableOn (deriv f) (Ioo a b) volume :=
    hderiv_int_ioc.mono_set Ioo_subset_Ioc_self
  have hderiv_int_sub : Integrable (fun x : Ioo a b ↦ deriv f x.val) (lebesgueIoo a b) :=
    (integrable_lebesgueIoo_iff_integrableOn a b (deriv f)).mpr hderiv_int_ioo
  refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
  have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hf_memBV ψ
  have hψ_a : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).1.ne rfl
  have hψ_b : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).2.ne rfl
  have hψ_ac : AbsolutelyContinuousOnInterval (ψ : ℝ → ℝ) a b := by
    obtain ⟨L, hL⟩ := (ψ.contDiff.of_le (by simp)).lipschitzWith_of_hasCompactSupport
      ψ.hasCompactSupport one_ne_zero
    exact hL.lipschitzOnWith.absolutelyContinuousOnInterval
  have hibp := hf.integral_mul_deriv_eq_deriv_mul hψ_ac
  rw [hψ_a, hψ_b, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hlhs : ∫ x in a..b, f x * deriv ψ x = ∫ x, deriv ψ x * f x := by
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : deriv (ψ : ℝ → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ψ.tsupport_subset (tsupport_deriv_subset hm))
      rw [h0, mul_zero]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hrhs : ∫ x in a..b, deriv f x * ψ x =
      ∫ᵛ x : Ioo a b, ψ x.val ∂[mul ℝ ℝ; (lebesgueIoo a b).withDensityᵥ
        (fun x : Ioo a b ↦ deriv f x.val)] := by
    obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hψ_int₂ : ((lebesgueIoo a b).withDensityᵥ (fun x : Ioo a b ↦ deriv f x.val)).Integrable
        (fun x : Ioo a b ↦ ψ x.val) :=
      VectorMeasure.integrable_withDensityᵥ_of_bound
        (ψ.continuous.comp continuous_subtypeVal).aestronglyMeasurable Cψ
        (Eventually.of_forall fun x ↦ hCψ x.val)
    rw [VectorMeasure.integral_withDensityᵥ (mul ℝ ℝ) hderiv_int_sub hψ_int₂]
    simp only [mul_apply']
    have heq_mul : ∫ x : Ioo a b, ψ x.val * deriv f x.val ∂lebesgueIoo a b =
        ∫ x in Ioo a b, ψ x * deriv f x :=
      integral_lebesgueIoo_eq_setIntegral a b (fun x ↦ ψ x * deriv f x)
    rw [heq_mul, intervalIntegral.integral_of_le hab.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ mul_comm _ _
  linarith

/-- **Three-part function decomposition theorem on `(a, b)`** (Ambrosio–Fusco–Pallara §3.2):
for `a < b` and `u ∈ BV(a, b)`, given any right-continuous globally-BV representative `uR` of `u`
(e.g. from `exists_rightContinuous_univ_bv_rep_Ioo`), there exist `u_a u_j u_c : ℝ → ℝ` such that:
1. `u =ᵐ[volume.restrict (Ioo a b)] fun x ↦ u_a x + u_j x + u_c x` and
   `∀ x ∈ Ioo a b, uR x = u_a x + u_j x + u_c x`;
2. `AbsolutelyContinuousOnInterval u_a a b`, `IntegrableOn (deriv u_a) (Ioo a b) volume`,
   `MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u_a`,
   `derivSignedMeasure a b u_a = (derivSignedMeasure a b u).acPart (lebesgueIoo a b)`, and
   `∀ᵐ x : Ioo a b ∂lebesgueIoo a b, deriv u_a x.1 = (derivSignedMeasure a b u).rnDeriv ...`;
3. `u_j = pureJumpFunction a b u`, `MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u_j`, and
   `derivSignedMeasure a b u_j = (derivSignedMeasure a b u).atomicPart`;
4. `ContinuousOn u_c (Icc a b)`, `MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u_c`, and
   `derivSignedMeasure a b u_c = (derivSignedMeasure a b u).singularContinuousPart ...`.
-/
theorem exists_three_part_decomposition_Ioo {a b : ℝ} (hab : a < b) {u uR : ℝ → ℝ}
    (hu : MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u)
    (huR_bv : BoundedVariationOn uR univ)
    (huR_rlim : ∀ x ∈ Ico a b, uR.rightLim x = uR x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    ∃ u_a u_j u_c : ℝ → ℝ,
      (u =ᵐ[volume.restrict (Ioo a b)] fun x ↦ u_a x + u_j x + u_c x) ∧
      (∀ x ∈ Ioo a b, uR x = u_a x + u_j x + u_c x) ∧
      AbsolutelyContinuousOnInterval u_a a b ∧
      IntegrableOn (deriv u_a) (Ioo a b) volume ∧
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u_a ∧
      derivSignedMeasure a b u_a = (derivSignedMeasure a b u).acPart (lebesgueIoo a b) ∧
      (∀ᵐ x : Ioo a b ∂lebesgueIoo a b,
        deriv u_a x.val = (derivSignedMeasure a b u).rnDeriv (lebesgueIoo a b) x) ∧
      (∀ x, u_j x = ∑' y : {y : ℝ // y ∈ approxJumpSet a b u ∧ y ≤ x}, approxJump u y.val) ∧
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u_j ∧
      derivSignedMeasure a b u_j = (derivSignedMeasure a b u).atomicPart ∧
      ContinuousOn u_c (Icc a b) ∧
      MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ u_c ∧
      derivSignedMeasure a b u_c =
        (derivSignedMeasure a b u).singularContinuousPart (lebesgueIoo a b) := by
  let ν := lebesgueIoo a b
  let μ := derivSignedMeasure a b u
  let w : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo a b then μ.rnDeriv ν ⟨x, hx⟩ else 0
  have hw_coe (x : Ioo a b) : w x.val = μ.rnDeriv ν x := by
    dsimp [w]; rw [dite_eq_left x.property]
  have hw_int_ioo : IntegrableOn w (Ioo a b) volume := by
    refine (integrable_lebesgueIoo_iff_integrableOn a b w).mp ?_
    have heq : (fun x : Ioo a b ↦ w x.val) = μ.rnDeriv ν := funext hw_coe
    rw [heq]; exact SignedMeasure.integrable_rnDeriv μ ν
  have hw_int_univ : Integrable w volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Ioo a b) ?_).mp hw_int_ioo
    intro x hx; by_contra hnot
    exact hx (by dsimp [w]; rw [dite_eq_right hnot])
  have hw_ii : IntervalIntegrable w volume a b := hw_int_univ.intervalIntegrable
  let u_a : ℝ → ℝ := fun x ↦ uR a + ∫ t in a..x, w t
  have hua_ac : AbsolutelyContinuousOnInterval u_a a b := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ uR a) a b :=
      (LipschitzWith.const (uR a)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.add (hw_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hua_deriv_ae_vol : deriv u_a =ᵐ[volume.restrict (Ioo a b)] w := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw_int_univ.locallyIntegrable]
      with x hx _
    have hd : HasDerivAt u_a (0 + w x) x := (hasDerivAt_const x (uR a)).add (hx a)
    rw [zero_add] at hd
    exact hd.deriv
  have hua_deriv_ae_ν : ∀ᵐ x : Ioo a b ∂ν, deriv u_a x.val = μ.rnDeriv ν x := by
    have hae := ae_lebesgueIoo_iff.mpr hua_deriv_ae_vol
    filter_upwards [hae] with x hx
    exact hx.trans (hw_coe x)
  have hua_deriv_int : IntegrableOn (deriv u_a) (Ioo a b) volume :=
    hw_int_ioo.congr_fun_ae hua_deriv_ae_vol.symm
  obtain ⟨hua_bv, hua_dsm_raw⟩ := derivSignedMeasure_of_absolutelyContinuousOnInterval hab hua_ac
  have hua_dsm : derivSignedMeasure a b u_a = μ.acPart ν := by
    rw [hua_dsm_raw, SignedMeasure.acPart_def, measureIota_def]
    exact WithDensityᵥEq.congr_ae hua_deriv_ae_ν
  have hua_val (x : ℝ) (hx : x ∈ Ioo a b) :
      u_a x = uR a + mapSignedMeasureIoo a b (μ.acPart ν) (Iic x) := by
    dsimp [u_a]
    congr 1
    rw [intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      mapSignedMeasureIoo_apply a b (μ.acPart ν) measurableSet_Iic,
      SignedMeasure.acPart_def, measureIota_def,
      withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv μ ν)
        (measurableSet_Iic.preimage measurable_subtypeVal),
      ← integral_indicator (measurableSet_Iic.preimage measurable_subtypeVal)]
    have hae_ind : (fun z : Ioo a b ↦ (((↑) : Ioo a b → ℝ) ⁻¹' Iic x).indicator (μ.rnDeriv ν) z)
        =ᵐ[ν] (fun z : Ioo a b ↦ (Ioo a x).indicator w z.val) := by
      have hne_pt : ∀ᵐ z : Ioo a b ∂ν, z ≠ ⟨x, hx⟩ := by
        rw [ae_iff]
        have hset : {z : Ioo a b | ¬z ≠ ⟨x, hx⟩} = ({⟨x, hx⟩} : Set (Ioo a b)) := by
          ext z; simp
        rw [hset]
        exact measure_singleton (⟨x, hx⟩ : Ioo a b)
      filter_upwards [hne_pt] with z hz_ne
      by_cases hzx : z.val ≤ x
      · have hz_pre : z ∈ ((↑) : Ioo a b → ℝ) ⁻¹' Iic x := hzx
        have hlt : z.val < x := lt_of_le_of_ne hzx fun heq ↦ hz_ne (Subtype.ext heq)
        have hz_ioo : z.val ∈ Ioo a x := ⟨z.property.1, hlt⟩
        rw [indicator_of_mem hz_pre, indicator_of_mem hz_ioo, hw_coe z]
      · have hz_pre : z ∉ ((↑) : Ioo a b → ℝ) ⁻¹' Iic x := hzx
        have hz_ioo : z.val ∉ Ioo a x := fun h ↦ hzx h.2.le
        rw [indicator_of_notMem hz_pre, indicator_of_notMem hz_ioo]
    rw [integral_congr_ae hae_ind, integral_lebesgueIoo_eq_setIntegral,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hx.2.le)]
  let u_j : ℝ → ℝ := pureJumpFunction a b u
  have huj_eq_cdf : u_j = fun x ↦ mapSignedMeasureIoo a b μ.atomicPart (Iic x) :=
    funext (pureJumpFunction_eq_atomicPart_Iic hab hu)
  obtain ⟨_, _, _, _, _, huj_dsm, huj_bv⟩ := cumulative_mapSignedMeasureIoo_props μ.atomicPart
  rw [← huj_eq_cdf] at huj_dsm huj_bv
  let μ_sc := μ.singularContinuousPart ν
  let u_c : ℝ → ℝ := fun x ↦ mapSignedMeasureIoo a b μ_sc (Iic x)
  obtain ⟨_, _, _, _, _, huc_dsm, huc_bv⟩ := cumulative_mapSignedMeasureIoo_props μ_sc
  have huc_cont : Continuous u_c := by
    have hdiff_sc : IsDiffuseSignedMeasure μ_sc :=
      SignedMeasure.isDiffuseSignedMeasure_diffusePart _
    have _ : NullSingletonClass μ_sc.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact (isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation μ_sc).mp hdiff_sc
    have _ : NullSingletonClass (mapSignedMeasureIoo a b μ_sc).variation := by
      rw [variation_mapSignedMeasureIoo]
      refine ⟨fun y ↦ ?_⟩
      rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton y)]
      by_cases hy : y ∈ Ioo a b
      · have hpre : ((↑) : Ioo a b → ℝ) ⁻¹' {y} = {⟨y, hy⟩} := by
          ext z; simp [Subtype.ext_iff]
        rw [hpre, measure_singleton]
      · have hpre : ((↑) : Ioo a b → ℝ) ⁻¹' {y} = ∅ := by
          ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          exact fun heq ↦ hy (heq ▸ z.property)
        rw [hpre, measure_empty]
    have h1_int : (mapSignedMeasureIoo a b μ_sc).Integrable (fun _ : ℝ ↦ (1 : ℝ)) :=
      integrable_const 1
    have hcont_prim := h1_int.continuous_primitive_Iic (B := mul ℝ ℝ)
    refine hcont_prim.congr fun x ↦ ?_
    dsimp [u_c]
    rw [← VectorMeasure.integral_indicator measurableSet_Iic,
      VectorMeasure.integral_indicator_const _ measurableSet_Iic]
    simp
  have hsum_uR : ∀ x ∈ Ioo a b, uR x = u_a x + u_j x + u_c x := by
    intro x hx
    have h_ioc : uR x - uR a = huR_bv.vectorMeasure (Ioc a x) := by
      rw [huR_bv.vectorMeasure_Ioc hx.1.le, huR_rlim x ⟨hx.1.le, hx.2⟩,
        huR_rlim a ⟨le_rfl, hab⟩]
    have h_ioc_sub : Ioc a x ⊆ Ioo a b := fun z hz ↦ ⟨hz.1, hz.2.trans_lt hx.2⟩
    have h_pre_eq : ((↑) : Ioo a b → ℝ) ⁻¹' Iic x = ((↑) : Ioo a b → ℝ) ⁻¹' Ioc a x := by
      ext z; simp [z.property.1]
    have h_img_pre : ((↑) : Ioo a b → ℝ) '' (((↑) : Ioo a b → ℝ) ⁻¹' Ioc a x) = Ioc a x :=
      image_preimage_eq_of_subset (by rwa [Subtype.range_coe_subtype, ofPred_mem_eq])
    have hμ_apply : μ (((↑) : Ioo a b → ℝ) ⁻¹' Iic x) = huR_bv.vectorMeasure (Ioc a x) := by
      dsimp [μ]
      rw [h_pre_eq, derivSignedMeasure_congr_ae huR_ae.symm,
        derivSignedMeasure_eq_comap_vectorMeasure huR_bv,
        comapSignedMeasureIoo_apply a b _ (measurableSet_Ioc.preimage measurable_subtypeVal),
        h_img_pre]
    have hthree := SignedMeasure.acPart_add_singularContinuousPart_add_atomicPart μ ν
    have hthree_eval := congrArg
      (fun m : SignedMeasure (Ioo a b) ↦ m (((↑) : Ioo a b → ℝ) ⁻¹' Iic x)) hthree
    simp only [add_apply] at hthree_eval
    rw [hua_val x hx, huj_eq_cdf]
    dsimp [u_c, μ_sc]
    rw [mapSignedMeasureIoo_apply a b _ measurableSet_Iic,
      mapSignedMeasureIoo_apply a b _ measurableSet_Iic,
      mapSignedMeasureIoo_apply a b _ measurableSet_Iic]
    linarith [h_ioc, hμ_apply, hthree_eval]
  have hu_ae_sum : u =ᵐ[volume.restrict (Ioo a b)] fun x ↦ u_a x + u_j x + u_c x :=
    huR_ae.symm.trans (ae_restrict_of_forall_mem measurableSet_Ioo hsum_uR)
  exact ⟨u_a, u_j, u_c, hu_ae_sum, hsum_uR, hua_ac, hua_deriv_int, hua_bv, hua_dsm,
    hua_deriv_ae_ν, fun _ ↦ rfl, huj_bv, huj_dsm, huc_cont.continuousOn, huc_bv, huc_dsm⟩

/-- **Non-vacuity witness on `(0, 1)`**: the function
`u(x) = x + 1_{[1/2, ∞)}(x) + cantorFunction(x)` belongs to `BV(0, 1)`, has unique jump point `1/2`
in `(0, 1)` with `approxJump u (1/2) = 1`, and has simultaneously nonzero absolutely continuous,
atomic, and singular-continuous (Cantor) derivative parts on `(0, 1)`. -/
theorem three_part_decomposition_unitInterval_witness :
    let u : ℝ → ℝ := fun x ↦ x + (Ici (1 / 2 : ℝ)).indicator 1 x + cantorFunction x
    MemBV volume ⟨Ioo 0 1, isOpen_Ioo⟩ u ∧
      approxJumpSet 0 1 u = {1 / 2} ∧
      approxJump u (1 / 2) = 1 ∧
      (derivSignedMeasure 0 1 u).acPart (lebesgueIoo 0 1) ≠ 0 ∧
      (derivSignedMeasure 0 1 u).atomicPart ≠ 0 ∧
      (derivSignedMeasure 0 1 u).singularContinuousPart (lebesgueIoo 0 1) ≠ 0 := by
  let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let ν := lebesgueIoo 0 1
  let c : ℝ := 1 / 2
  let u₁ : ℝ → ℝ := id
  let u₂ : ℝ → ℝ := (Ici c).indicator 1
  let u₃ : ℝ → ℝ := cantorFunction
  let u : ℝ → ℝ := fun x ↦ u₁ x + u₂ x + u₃ x
  have hvol_lt : volume (Ω : Set ℝ) < ⊤ := by simp [Ω, Real.volume_Ioo]
  have hu₁_ac : AbsolutelyContinuousOnInterval u₁ 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  obtain ⟨hu₁_bv, hu₁_dsm⟩ :=
    derivSignedMeasure_of_absolutelyContinuousOnInterval zero_lt_one hu₁_ac
  have hu₁_dsm' : derivSignedMeasure 0 1 u₁ = ν.withDensityᵥ 1 := by
    rw [hu₁_dsm]; congr 1; ext x; simp [u₁]
  have hu₂_mono : Monotone u₂ := fun x y hxy ↦ by
    dsimp [u₂]
    by_cases hx : c ≤ x
    · rw [indicator_of_mem hx, indicator_of_mem (hx.trans hxy)]; exact le_rfl
    · by_cases hy : c ≤ y
      · rw [indicator_of_notMem hx, indicator_of_mem hy]; exact zero_le_one
      · rw [indicator_of_notMem hx, indicator_of_notMem hy]
  have hu₂_bv_univ : BoundedVariationOn u₂ univ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 1)) (iSup_le fun ⟨n, p, hp, _⟩ ↦ ?_)
    have hsum : ∑ i ∈ Finset.range n, edist (u₂ (p (i + 1))) (u₂ (p i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, (u₂ (p (i + 1)) - u₂ (p i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu₂_mono (hp (Nat.le_succ i)))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hu₂_mono (hp (Nat.le_succ i))))]
    rw [hsum, Finset.sum_range_sub (fun i ↦ u₂ (p i)) n]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ u₂ (p 0) := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1 : u₂ (p n) ≤ 1 := by
      dsimp [u₂]
      by_cases h : c ≤ p n
      · rw [indicator_of_mem h]; exact le_rfl
      · rw [indicator_of_notMem h]; exact zero_le_one
    linarith
  have hu₂_bv : MemBV volume Ω u₂ :=
    memBV_iff.mpr ⟨(hu₂_bv_univ.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self, hu₂_bv_univ.totalVariationOn_lt_top Ω⟩
  have hu₃_bv : MemBV volume Ω u₃ := memBV_cantorFunction Ω hvol_lt
  have hu_bv : MemBV volume Ω u := (hu₁_bv.add hu₂_bv).add hu₃_bv
  let u₁_ext : ℝ → ℝ := IccExtend zero_le_one (fun x : Icc (0 : ℝ) 1 ↦ x.val)
  have hu₁_bv_icc : BoundedVariationOn u₁ (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hu₁_ac.boundedVariationOn
  have hu₁_ext_bv : BoundedVariationOn u₁_ext univ :=
    (boundedVariationOn_IccExtend_iff zero_le_one).mpr hu₁_bv_icc
  have hu₁_ext_cont : Continuous u₁_ext := continuous_subtypeVal.Icc_extend'
  let uR : ℝ → ℝ := fun x ↦ u₁_ext x + u₂ x + u₃ x
  have huR_bv_univ : BoundedVariationOn uR univ :=
    BoundedVariationOn.add (BoundedVariationOn.add hu₁_ext_bv hu₂_bv_univ)
      boundedVariationOn_cantorFunction
  have huR_eq_ioo : EqOn uR u (Ioo 0 1) := fun x hx ↦ by
    dsimp [uR, u, u₁_ext, u₁]
    rw [IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self hx)]
  have huR_ae : uR =ᵐ[volume.restrict (Ioo 0 1)] u :=
    ae_restrict_of_forall_mem measurableSet_Ioo huR_eq_ioo
  have hr_u₂ (x : ℝ) : Tendsto u₂ (𝓝[>] x) (𝓝 (if c ≤ x then 1 else 0)) := by
    by_cases hx2 : c ≤ x
    · rw [ite_eq_left hx2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      dsimp [u₂]; rw [indicator_of_mem (hx2.trans hy.le)]; rfl
    · rw [ite_eq_right hx2]
      push Not at hx2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with y ⟨_, hy2⟩
      dsimp [u₂]; rw [indicator_of_notMem (not_le.mpr hy2)]
  have hl_u₂ (x : ℝ) : Tendsto u₂ (𝓝[<] x) (𝓝 (if c < x then 1 else 0)) := by
    by_cases hx2 : c < x
    · rw [ite_eq_left hx2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hx2] with y ⟨hy1, _⟩
      dsimp [u₂]; rw [indicator_of_mem hy1.le]; rfl
    · rw [ite_eq_right hx2]
      push Not at hx2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      dsimp [u₂]; rw [indicator_of_notMem (not_le.mpr (hy.trans_le hx2))]
  have hjump_u : ∀ x ∈ Ioo (0 : ℝ) 1, approxJump u x = if x = c then 1 else 0 := by
    intro x hx
    have hj :=
      (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hu_bv huR_bv_univ huR_ae).2.2 x hx
    rw [hj]
    have hc13 : Continuous (fun z ↦ u₁_ext z + u₃ z) :=
      hu₁_ext_cont.add continuous_cantorFunction
    have heq_fn : uR = fun z ↦ (u₁_ext z + u₃ z) + u₂ z := funext fun z ↦ by dsimp [uR]; ring
    have hr_uR : uR.rightLim x = (u₁_ext x + u₃ x) + (if c ≤ x then 1 else 0) := by
      have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hx.2⟩
      apply rightLim_eq_of_tendsto
      rw [heq_fn]
      exact (hc13.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add (hr_u₂ x)
    have hl_uR : uR.leftLim x = (u₁_ext x + u₃ x) + (if c < x then 1 else 0) := by
      have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx.1⟩
      apply leftLim_eq_of_tendsto
      rw [heq_fn]
      exact (hc13.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add (hl_u₂ x)
    rw [hr_uR, hl_uR]
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · rw [ite_eq_right hlt.not_ge, ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]; ring
    · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl c), ite_eq_left rfl]; ring
    · rw [ite_eq_left hgt.le, ite_eq_left hgt, ite_eq_right hgt.ne']; ring
  have hhalf_mem : c ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [c], by norm_num [c]⟩
  have hjump_half : approxJump u c = 1 := by
    rw [hjump_u c hhalf_mem, ite_eq_left rfl]
  have hjumpSet : approxJumpSet 0 1 u = {c} := by
    ext x
    rw [mem_approxJumpSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hhalf_mem, by rw [hjump_half]; norm_num⟩⟩
    rw [hjump_u x hx] at hne
    by_contra hx2
    rw [ite_eq_right hx2] at hne
    exact hne rfl
  have hdsm_add : derivSignedMeasure 0 1 u =
      derivSignedMeasure 0 1 u₁ + derivSignedMeasure 0 1 u₃ + derivSignedMeasure 0 1 u₂ := by
    rw [derivSignedMeasure_congr_ae huR_ae.symm,
      derivSignedMeasure_eq_comap_vectorMeasure huR_bv_univ]
    have hd₁ : derivSignedMeasure 0 1 u₁ = comapSignedMeasureIoo 0 1 hu₁_ext_bv.vectorMeasure := by
      have hae₁ : u₁_ext =ᵐ[volume.restrict (Ioo 0 1)] u₁ :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
          IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self hx)
      rw [derivSignedMeasure_congr_ae hae₁.symm,
        derivSignedMeasure_eq_comap_vectorMeasure hu₁_ext_bv]
    have hd₂ : derivSignedMeasure 0 1 u₂ = comapSignedMeasureIoo 0 1 hu₂_bv_univ.vectorMeasure :=
      derivSignedMeasure_eq_comap_vectorMeasure hu₂_bv_univ
    have hd₃ : derivSignedMeasure 0 1 u₃ =
        comapSignedMeasureIoo 0 1 boundedVariationOn_cantorFunction.vectorMeasure :=
      derivSignedMeasure_eq_comap_vectorMeasure boundedVariationOn_cantorFunction
    have hvm_sum : huR_bv_univ.vectorMeasure =
        hu₁_ext_bv.vectorMeasure + boundedVariationOn_cantorFunction.vectorMeasure +
          hu₂_bv_univ.vectorMeasure := by
      refine VectorMeasure.ext_of_Icc _ _ fun p q hpq ↦ ?_
      simp only [add_apply, BoundedVariationOn.vectorMeasure_Icc _ hpq]
      have h_rlim (z : ℝ) : uR.rightLim z =
          u₁_ext.rightLim z + u₂.rightLim z + u₃.rightLim z := by
        have : (𝓝[>] z).NeBot :=
          nhdsGT_neBot_of_exists_gt ⟨z + 1, lt_add_of_pos_right z zero_lt_one⟩
        apply rightLim_eq_of_tendsto
        exact ((hu₁_ext_bv.tendsto_rightLim z).add (hu₂_bv_univ.tendsto_rightLim z)).add
          (boundedVariationOn_cantorFunction.tendsto_rightLim z)
      have h_llim (z : ℝ) : uR.leftLim z =
          u₁_ext.leftLim z + u₂.leftLim z + u₃.leftLim z := by
        have : (𝓝[<] z).NeBot := nhdsLT_neBot_of_exists_lt ⟨z - 1, sub_lt_self z zero_lt_one⟩
        apply leftLim_eq_of_tendsto
        exact ((hu₁_ext_bv.tendsto_leftLim z).add (hu₂_bv_univ.tendsto_leftLim z)).add
          (boundedVariationOn_cantorFunction.tendsto_leftLim z)
      rw [h_rlim q, h_llim p]
      dsimp [u₃]; ring
    rw [hd₁, hd₂, hd₃, hvm_sum]
    ext s hs
    simp only [add_apply, comapSignedMeasureIoo_apply 0 1 _ hs]
  let μac := derivSignedMeasure 0 1 u₁
  let μsc := derivSignedMeasure 0 1 u₃
  let μa := derivSignedMeasure 0 1 u₂
  have hac_prop : μac ≪ᵥ ν.toENNRealVectorMeasure := by
    rw [show μac = ν.withDensityᵥ 1 from hu₁_dsm']
    exact Measure.withDensityᵥ_absolutelyContinuous ν 1
  have hsc_sing : μsc ⟂ᵥ ν.toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
      totalVariation_derivSignedMeasure hu₃_bv]
    exact mutuallySingular_variationMeasure_cantorFunction Ω
  have hsc_diff : IsDiffuseSignedMeasure μsc := by
    rw [isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation,
      totalVariation_derivSignedMeasure hu₃_bv]
    exact ⟨fun x ↦ variationMeasure_cantorFunction_singleton Ω x⟩
  have ha_atom : IsPurelyAtomicSignedMeasure μa := by
    refine ⟨{⟨c, hhalf_mem⟩}, countable_singleton _, ?_⟩
    rw [totalVariation_derivSignedMeasure hu₂_bv, hu₂_bv_univ.variationMeasure_apply]
    have himg : ((↑) : Ω → ℝ) '' ({⟨c, hhalf_mem⟩} : Set Ω)ᶜ ⊆ Ioo 0 c ∪ Ioo c 1 := by
      rintro y ⟨⟨z, hz⟩, hz_ne, rfl⟩
      rw [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff] at hz_ne
      rcases lt_or_gt_of_ne hz_ne with hlt | hgt
      · exact Or.inl ⟨hz.1, hlt⟩
      · exact Or.inr ⟨hgt, hz.2⟩
    refine measure_mono_null himg ?_
    have hv1 : hu₂_bv_univ.vectorMeasure.variation (Ioo 0 c) = 0 := by
      rw [hu₂_bv_univ.variation_vectorMeasure_Ioo_right]
      have hconst : EqOn u₂.rightLim (fun _ ↦ 0) (Ioo 0 c) := fun x hx ↦ by
        have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨c, hx.2⟩
        rw [rightLim_eq_of_tendsto (hr_u₂ x), ite_eq_right hx.2.not_ge]
      rw [eVariationOn.congr hconst]
      exact eVariationOn.constant_on fun x hx y hy ↦ by
        rcases hx with ⟨_, _, hx⟩; rcases hy with ⟨_, _, hy⟩; exact hx.symm.trans hy
    have hv2 : hu₂_bv_univ.vectorMeasure.variation (Ioo c 1) = 0 := by
      rw [hu₂_bv_univ.variation_vectorMeasure_Ioo_right]
      have hconst : EqOn u₂.rightLim (fun _ ↦ 1) (Ioo c 1) := fun x hx ↦ by
        have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hx.2⟩
        rw [rightLim_eq_of_tendsto (hr_u₂ x), ite_eq_left hx.1.le]
      rw [eVariationOn.congr hconst]
      exact eVariationOn.constant_on fun x hx y hy ↦ by
        rcases hx with ⟨_, _, hx⟩; rcases hy with ⟨_, _, hy⟩; exact hx.symm.trans hy
    exact measure_union_null hv1 hv2
  obtain ⟨hac_eq, hsc_eq, _⟩ :=
    SignedMeasure.eq_three_part_of_lebesgue_atomic (ν := ν) hdsm_add.symm
      hac_prop hsc_sing hsc_diff ha_atom
  have hac_ne : (derivSignedMeasure 0 1 u).acPart ν ≠ 0 := by
    rw [← hac_eq]
    intro h0
    have hval := congrArg (fun m : SignedMeasure (Ioo 0 1) ↦ m univ) h0
    rw [hu₁_dsm'] at hval
    have h_univ : ν.withDensityᵥ (1 : Ioo (0 : ℝ) 1 → ℝ) univ = 1 := by
      have h1_int : Integrable (1 : Ioo (0 : ℝ) 1 → ℝ) ν := integrable_const (1 : ℝ)
      rw [withDensityᵥ_apply h1_int MeasurableSet.univ, setIntegral_univ]
      simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def]
      rw [show ν = lebesgueIoo 0 1 from rfl, lebesgueIoo_apply, image_univ,
        Subtype.range_coe_subtype, ofPred_mem_eq, Real.volume_Ioo]
      norm_num
    change ν.withDensityᵥ (1 : Ioo (0 : ℝ) 1 → ℝ) univ = (0 : SignedMeasure (Ioo (0 : ℝ) 1)) univ
      at hval
    rw [h_univ, zero_apply] at hval
    norm_num at hval
  have hatom_ne : (derivSignedMeasure 0 1 u).atomicPart ≠ 0 := by
    intro h0
    let p : Ioo (0 : ℝ) 1 := ⟨c, hhalf_mem⟩
    have h1 := congrArg (fun m : SignedMeasure (Ioo 0 1) ↦ m {p})
      (SignedMeasure.atomicPart_add_diffusePart (derivSignedMeasure 0 1 u))
    rw [add_apply, h0, zero_apply, zero_add] at h1
    have hdiff0 : (derivSignedMeasure 0 1 u).diffusePart {p} = 0 :=
      SignedMeasure.isDiffuseSignedMeasure_diffusePart (derivSignedMeasure 0 1 u) p
    rw [hdiff0, derivSignedMeasure_singleton_eq_approxJump_of_memBV zero_lt_one hu_bv p,
      hjump_half] at h1
    norm_num at h1
  have hsc_ne : (derivSignedMeasure 0 1 u).singularContinuousPart ν ≠ 0 := by
    rw [← hsc_eq]
    intro h0
    have hvar := congrArg (fun m : SignedMeasure (Ioo 0 1) ↦ m.totalVariation univ) h0
    rw [totalVariation_derivSignedMeasure hu₃_bv,
      variationMeasure_univ hu₃_bv.integrableOn.locallyIntegrableOn
        (hfin_of_totalVariationOn_lt_top hu₃_bv.totalVariationOn_lt_top),
      totalVariationOn_Ioo_cantorFunction, SignedMeasure.totalVariation_zero] at hvar
    simp at hvar
  exact ⟨hu_bv, hjumpSet, hjump_half, hac_ne, hatom_ne, hsc_ne⟩

end MeasureTheory

end
