module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Memoryless Mutual-Information Subadditivity and Fano's Weak Converse

Single-letterization of multi-letter channel mutual information across $n$-fold discrete memoryless
channel extensions $I(q, W^n) \le \sum_{i=0}^{n-1} I((\pi_i)_\# q, W) \le n\, C(W)$, deterministic
pre-encoding invariance and output post-processing contraction, Fano's non-asymptotic converse
inequality $(1 - \overline{P}_{\mathrm{e}}(W, \mathcal{C})) \log_2 M \le n\, C(W) + 1$, the
asymptotic weak converse $R \le C(W)$ for any sequence of block codes with vanishing average block
error, and converse bounds on operational capacities $0 \le C_{\max}(W) \le C_{\mathrm{avg}}(W)
\le C(W)$.

## Main declarations

- `InformationTheory.pmfShannonEntropyReal_dmcExtend_apply`,
  `InformationTheory.channelOutputPMF_dmcExtend_marginal`,
  `InformationTheory.channelMutualInfo_dmcExtend_le_sum`,
  `InformationTheory.channelMutualInfo_dmcExtend_le_mul_infoCapacity`.
- `InformationTheory.channelMutualInfo_comp_left`, `InformationTheory.channelMutualInfo_map_le`.
- `InformationTheory.one_sub_avgBlockError_mul_logb_le`,
  `InformationTheory.le_infoCapacity_of_tendsto_avgBlockError`,
  `InformationTheory.IsAchievableAvgRate.le_infoCapacity`,
  `InformationTheory.IsAchievableMaxRate.le_infoCapacity`.
- `InformationTheory.bddAbove_isAchievableAvgRate`,
  `InformationTheory.bddAbove_isAchievableMaxRate`,
  `InformationTheory.operationalMaxCapacity_nonneg`,
  `InformationTheory.operationalAvgCapacity_nonneg`,
  `InformationTheory.operationalMaxCapacity_le_operationalAvgCapacity`,
  `InformationTheory.operationalAvgCapacity_le_infoCapacity`,
  `InformationTheory.operationalMaxCapacity_le_infoCapacity`,
  `InformationTheory.exists_binarySymmetricChannel_converse_strict`.

## References

* Holger Boche, Rafael F. Schaefer, H. Vincent Poor, *Algorithmic Computability and
  Approximability of Capacity-Achieving Input Distributions*, arXiv:2202.12617 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Memoryless conditional entropy additivity, output marginals, and subadditivity -/

section MemorylessSubadditivity

variable {X Y : Type*}

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β] (q : PMF α) (f : α → β)
    (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma map_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ j, PMF (α j)) (i : ι) :
    (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  ext a
  rw [PMF.map_apply]
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.val) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α i) (g : ∀ j : {j // j ≠ i}, α j.val),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.val) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
        invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.val = g j := by simp [eqv, j.property]
    simpa [esub] using congrArg (p j.val) hj
  have hrow : ∀ b : α i,
      (∑' g : ∀ j : {j // j ≠ i}, α j.val,
        if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) =
        if a = b then p i b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hab]
  simp_rw [hrow]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

/-- Conditional output Shannon entropy of a memoryless channel extension `dmcExtend n W` is the
sum of the single-letter conditional output entropies. -/
theorem pmfShannonEntropyReal_dmcExtend_apply [Fintype Y] (n : ℕ) (W : DiscreteChannel X Y)
    (x : Fin n → X) :
    pmfShannonEntropyReal (dmcExtend n W x) = ∑ i : Fin n, pmfShannonEntropyReal (W (x i)) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [dmcExtend_apply, pmfShannonEntropyReal_def,
    show (∑ y : Fin n → Y, Real.negMulLog (PMF.pi (fun i ↦ W (x i)) y).toReal) =
      Real.log 2 * pmfEntropyBase 2 (PMF.pi fun i ↦ W (x i)) by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2],
    pmfEntropyBase_pi 2 (fun i : Fin n ↦ W (x i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2, ← pmfShannonEntropyReal_def]

/-- Marginalizing the $n$-letter output distribution `channelOutputPMF q (dmcExtend n W)` onto
coordinate `i : Fin n` yields `channelOutputPMF (q.map (fun x ↦ x i)) W`. -/
theorem channelOutputPMF_dmcExtend_marginal (n : ℕ) (W : DiscreteChannel X Y)
    (q : PMF (Fin n → X)) (i : Fin n) :
    (channelOutputPMF q (dmcExtend n W)).map (fun y ↦ y i) =
      channelOutputPMF (q.map (fun x ↦ x i)) W := by
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind, PMF.bind_map]
  congr 1; funext x
  rw [dmcExtend_apply, map_eval_pi]; rfl

private lemma pmfShannonEntropyReal_le_sum_map_eval [Fintype Y] (n : ℕ) (r : PMF (Fin n → Y)) :
    pmfShannonEntropyReal r ≤ ∑ i : Fin n, pmfShannonEntropyReal (r.map (fun y ↦ y i)) := by
  let rProd : PMF (Fin n → Y) := PMF.pi fun i ↦ r.map (fun y ↦ y i)
  have hsub : r.support ⊆ rProd.support := fun y hy ↦ by
    rw [PMF.support_pi]
    exact fun i _ ↦ (PMF.mem_support_map_iff _ r (y i)).mpr ⟨y, hy, rfl⟩
  have hle := pmfShannonEntropy_le_pmfCrossEntropy r rProd
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfCrossEntropy_fintype hsub] at hle
  have hrhs_eq : (∑ y : Fin n → Y, -(r y).toReal * Real.log (rProd y).toReal) =
      ∑ i : Fin n, pmfShannonEntropyReal (r.map (fun y ↦ y i)) := by
    have hterm : ∀ y : Fin n → Y, -(r y).toReal * Real.log (rProd y).toReal =
        ∑ i : Fin n, (r y).toReal * (-Real.log (r.map (fun z ↦ z i) (y i)).toReal) := fun y ↦ by
      by_cases hry : r y = 0
      · simp [hry]
      · have hi_pos : ∀ i : Fin n, (r.map (fun z ↦ z i) (y i)).toReal ≠ 0 := fun i ↦ by
          have hmem : y i ∈ (r.map (fun z ↦ z i)).support :=
            (PMF.mem_support_map_iff _ r (y i)).mpr ⟨y, (r.mem_support_iff y).mpr hry, rfl⟩
          exact (ENNReal.toReal_pos (((r.map _).mem_support_iff _).mp hmem)
            ((r.map _).apply_ne_top _)).ne'
        have hprod_y : (rProd y).toReal = ∏ i : Fin n, (r.map (fun z ↦ z i) (y i)).toReal := by
          change (PMF.pi (fun i ↦ r.map (fun z ↦ z i)) y).toReal = _
          rw [PMF.pi_apply, ENNReal.toReal_prod]
        rw [hprod_y, Real.log_prod fun i _ ↦ hi_pos i, neg_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_toReal_mul_comp r (fun z ↦ z i) (fun b ↦ -Real.log (r.map (fun z ↦ z i) b).toReal),
      pmfShannonEntropyReal_def]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Real.negMulLog_def]; ring
  rw [hrhs_eq] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i _ ↦ pmfShannonEntropyReal_nonneg _)).mp hle

/-- **Memoryless subadditivity of channel mutual information**: for any $n$-letter input
distribution `q : PMF (Fin n → X)`,
$I(q, W^n) \le \sum_{i=0}^{n-1} I((\pi_i)_\# q, W)$. -/
theorem channelMutualInfo_dmcExtend_le_sum [Fintype X] [Fintype Y] (n : ℕ)
    (W : DiscreteChannel X Y) (q : PMF (Fin n → X)) :
    channelMutualInfo q (dmcExtend n W) ≤
      ∑ i : Fin n, channelMutualInfo (q.map (fun x ↦ x i)) W := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hout := (pmfShannonEntropyReal_le_sum_map_eval n
    (channelOutputPMF q (dmcExtend n W))).trans_eq <|
      Finset.sum_congr rfl fun i _ ↦ by rw [channelOutputPMF_dmcExtend_marginal]
  have hcond : (∑ x : Fin n → X, (q x).toReal * pmfShannonEntropyReal (dmcExtend n W x)) =
      ∑ i : Fin n, ∑ x_i : X, ((q.map (fun x ↦ x i)) x_i).toReal *
        pmfShannonEntropyReal (W x_i) := by
    simp_rw [pmfShannonEntropyReal_dmcExtend_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      sum_toReal_mul_comp q (fun x ↦ x i) (fun x_i ↦ pmfShannonEntropyReal (W x_i))
  simp_rw [channelMutualInfo_def]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hcond]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- **Multi-letter capacity upper bound**:
`channelMutualInfo q (dmcExtend n W) ≤ n * infoCapacity W`. -/
theorem channelMutualInfo_dmcExtend_le_mul_infoCapacity [Fintype X] [Fintype Y]
    (n : ℕ) (W : DiscreteChannel X Y) (q : PMF (Fin n → X)) :
    channelMutualInfo q (dmcExtend n W) ≤ (n : ℝ) * infoCapacity W :=
  (channelMutualInfo_dmcExtend_le_sum n W q).trans <|
    (Finset.sum_le_sum fun i _ ↦ channelMutualInfo_le_infoCapacity (q.map fun x ↦ x i) W).trans_eq
      (by simp)

end MemorylessSubadditivity

/-! ### Deterministic pre-encoding invariance, output data processing, and Fano's weak converse -/

section DataProcessingAndConverse

variable {X Y Z : Type*}

/-- **Deterministic pre-encoding invariance**: pre-composing a discrete channel `W` with a
deterministic encoder `f : Z → X` under prior `u : PMF Z` equals pushing `u` forward along `f`:
`channelMutualInfo u (W ∘ f) = channelMutualInfo (u.map f) W`. -/
theorem channelMutualInfo_comp_left [Fintype Z] [Fintype X] [Fintype Y] (u : PMF Z)
    (W : DiscreteChannel X Y) (f : Z → X) :
    channelMutualInfo u (W ∘ f) = channelMutualInfo (u.map f) W := by
  have hout : channelOutputPMF u (W ∘ f) = channelOutputPMF (u.map f) W := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map]
  have hcond : (∑ z : Z, (u z).toReal * pmfShannonEntropyReal (W (f z))) =
      ∑ x : X, (u.map f x).toReal * pmfShannonEntropyReal (W x) :=
    sum_toReal_mul_comp u f (fun x ↦ pmfShannonEntropyReal (W x))
  rw [channelMutualInfo_def, channelMutualInfo_def, hout]; simp only [Function.comp_apply, hcond]

/-- **Channel output post-processing inequality**: post-processing each output row `W x` by a
deterministic map `g : Y → Z` cannot increase `channelMutualInfo`. -/
theorem channelMutualInfo_map_le [Fintype X] [Fintype Y] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Y) (g : Y → Z) :
    channelMutualInfo p (fun x ↦ (W x).map g) ≤ channelMutualInfo p W := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have hjoint : channelJointPMF p (fun x ↦ (W x).map g) =
      (channelJointPMF p W).map (Prod.map id g) := by
    rw [channelJointPMF_def, channelJointPMF_def, PMF.map_bind]
    congr 1; funext x
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hmeas : (channelJointPMF p (fun x ↦ (W x).map g)).toMeasure =
      (channelJointPMF p W).toMeasure.map (Prod.map id g) := by
    rw [hjoint]
    exact (PMF.toMeasure_map _ _ (measurable_id.prodMap Measurable.of_discrete)).symm
  have hdpi := mutualInfo_map_prodMap_le (channelJointPMF p W).toMeasure
    measurable_id (Measurable.of_discrete (f := g))
  rw [← hmeas] at hdpi
  have htr := ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype _) hdpi
  rw [← toReal_mutualInfo_channelJointPMF p (fun x ↦ (W x).map g),
    ← toReal_mutualInfo_channelJointPMF p W]
  exact div_le_div_of_nonneg_right htr (Real.log_pos (by norm_num)).le

/-- **Non-asymptotic Fano converse inequality**: for any blocklength `n`, positive message count
`0 < M`, and `(n, M)` block code `C` on a channel `W` with nonempty finite input alphabet `X`,
`(1 - avgBlockError W C) * log₂ M ≤ n * infoCapacity W + 1`. -/
theorem one_sub_avgBlockError_mul_logb_le [Fintype X] [Nonempty X] [Fintype Y]
    {n M : ℕ} (hM : 0 < M) (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) :
    (1 - avgBlockError W C) * Real.logb 2 M ≤ (n : ℝ) * infoCapacity W + 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · subst hM1
    simp only [Nat.cast_one, Real.logb_one, mul_zero]
    linarith [mul_nonneg (Nat.cast_nonneg n) (infoCapacity_nonneg W)]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let _ : MeasurableSpace (Fin M) := ⊤
    let _ : MeasurableSpace (Fin n → Y) := ⊤
    have _ : DiscreteMeasurableSpace (Fin M) := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace (Fin n → Y) := ⟨fun _ ↦ trivial⟩
    let u : PMF (Fin M) := PMF.uniformFintype (Fin M)
    let V : DiscreteChannel (Fin M) (Fin n → Y) := dmcExtend n W ∘ C.encoder
    let q : PMF (Fin M × (Fin n → Y)) := channelJointPMF u V
    let P : Measure (Fin M × (Fin n → Y)) := q.toMeasure
    have hU_meas : Measurable (Prod.fst : Fin M × (Fin n → Y) → Fin M) := measurable_fst
    have hY_meas : Measurable (Prod.snd : Fin M × (Fin n → Y) → (Fin n → Y)) := measurable_snd
    have hg_meas : Measurable C.decoder := Measurable.of_discrete
    have hmap_fst : P.map Prod.fst = u.toMeasure := by
      dsimp [P, q]
      rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hent_U : shannonEntropyRVReal Prod.fst P = Real.log M := by
      rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl, Fintype.card_fin]
    have hmi_eq : (mutualInfoRV Prod.fst Prod.snd P).toReal =
        Real.log 2 * channelMutualInfo u V := by
      have hid : P.map (fun ω : Fin M × (Fin n → Y) ↦ (ω.1, ω.2)) = P := Measure.map_id
      rw [mutualInfoRV_def, hid]
      have hbr := toReal_mutualInfo_channelJointPMF u V
      dsimp [P, q]
      linarith [(div_eq_iff hlog2.ne').mp hbr]
    have hmi_le : (mutualInfoRV Prod.fst Prod.snd P).toReal ≤
        Real.log 2 * ((n : ℝ) * infoCapacity W) := by
      rw [hmi_eq]; dsimp [V]
      rw [channelMutualInfo_comp_left]
      exact mul_le_mul_of_nonneg_left
        (channelMutualInfo_dmcExtend_le_mul_infoCapacity n W (u.map C.encoder)) hlog2.le
    have herr_eq : P.real {ω : Fin M × (Fin n → Y) | C.decoder ω.2 ≠ ω.1} =
        avgBlockError W C := by
      classical
      let S : Finset (Fin M × (Fin n → Y)) :=
        Finset.univ.filter fun ω ↦ C.decoder ω.2 ≠ ω.1
      have hS : ({ω : Fin M × (Fin n → Y) | C.decoder ω.2 ≠ ω.1} :
          Set (Fin M × (Fin n → Y))) = (S : Set (Fin M × (Fin n → Y))) := by ext ω; simp [S]
      rw [hS, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
      have hsing : ∀ ω : Fin M × (Fin n → Y),
          (P {ω}).toReal = (M : ℝ)⁻¹ * (dmcExtend n W (C.encoder ω.1) ω.2).toReal := fun ⟨m, y⟩ ↦ by
        dsimp [P, q, u, V]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), channelJointPMF_apply,
          PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]; rfl
      simp_rw [hsing, Fintype.sum_prod_type]
      rw [avgBlockError_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [codeWordError_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P)
      (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin M))
      hU_meas.aemeasurable hY_meas.aemeasurable hg_meas
    rw [Fintype.card_fin, herr_eq] at hfano
    have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := P) hU_meas.aemeasurable hY_meas.aemeasurable
    rw [hent_U] at hcond_eq
    have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hlog_mono : Real.log ((M : ℝ) - 1) ≤ Real.log M :=
      Real.log_le_log (by linarith) (by linarith)
    have hpe_nn : 0 ≤ avgBlockError W C := avgBlockError_nonneg W C hM
    have hmul_log : avgBlockError W C * Real.log ((M : ℝ) - 1) ≤
        avgBlockError W C * Real.log M := mul_le_mul_of_nonneg_left hlog_mono hpe_nn
    have hmain : (1 - avgBlockError W C) * Real.log M ≤
        Real.log 2 * ((n : ℝ) * infoCapacity W + 1) := by linarith
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2]
    linarith

/-- **Fano's weak converse for discrete memoryless channels**: if block codes `C n` on a nonempty
finite input alphabet `X` eventually satisfy `1 ≤ M n` and `R ≤ (log₂ (M n)) / n` with
`avgBlockError W (C n) → 0` as `n → ∞`, then `R ≤ infoCapacity W`. -/
theorem le_infoCapacity_of_tendsto_avgBlockError [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} {M : ℕ → ℕ} {C : ∀ n, ChannelBlockCode X Y n (M n)}
    (hR : ∀ᶠ n in Filter.atTop, 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ))
    (herr : Filter.Tendsto (fun n ↦ avgBlockError W (C n)) Filter.atTop (nhds 0)) :
    R ≤ infoCapacity W := by
  have hev : ∀ᶠ n in Filter.atTop,
      (1 - avgBlockError W (C n)) * R ≤ infoCapacity W + 1 / (n : ℝ) := by
    filter_upwards [hR, eventually_ge_atTop 1] with n ⟨hMn, hRn⟩ hn1
    have hM_pos : 0 < M n := hMn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpe_le : avgBlockError W (C n) ≤ 1 :=
      (avgBlockError_le_maxBlockError W (C n) hM_pos).trans (maxBlockError_le_one W (C n) hM_pos)
    have hfano := one_sub_avgBlockError_mul_logb_le hM_pos W (C n)
    calc (1 - avgBlockError W (C n)) * R
        ≤ (1 - avgBlockError W (C n)) * (Real.logb 2 (M n) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hRn (sub_nonneg.mpr hpe_le)
      _ = ((1 - avgBlockError W (C n)) * Real.logb 2 (M n)) / (n : ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ ((n : ℝ) * infoCapacity W + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right hfano hn_pos.le
      _ = infoCapacity W + 1 / (n : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hlhs : Filter.Tendsto (fun n ↦ (1 - avgBlockError W (C n)) * R) Filter.atTop (nhds R) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const R
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ infoCapacity W + 1 / (n : ℝ)) Filter.atTop
      (nhds (infoCapacity W)) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := infoCapacity W)).add tendsto_one_div_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- Every rate achievable under average block error satisfies `R ≤ infoCapacity W`. -/
theorem IsAchievableAvgRate.le_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (h : IsAchievableAvgRate W R) : R ≤ infoCapacity W := by
  obtain ⟨_, M, C, hM, herr⟩ := h
  exact le_infoCapacity_of_tendsto_avgBlockError W
    ((eventually_ge_atTop 1).mono fun n hn ↦ hM n hn) herr

/-- Every rate achievable under maximum block error satisfies `R ≤ infoCapacity W`. -/
theorem IsAchievableMaxRate.le_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (h : IsAchievableMaxRate W R) : R ≤ infoCapacity W :=
  h.isAchievableAvgRate.le_infoCapacity

/-- The set `{R | IsAchievableAvgRate W R}` is bounded above on a finite nonempty input alphabet.
-/
theorem bddAbove_isAchievableAvgRate [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : BddAbove {R : ℝ | IsAchievableAvgRate W R} := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨infoCapacity W, fun _ hR ↦ hR.le_infoCapacity⟩

/-- The set `{R | IsAchievableMaxRate W R}` is bounded above on a finite nonempty input alphabet.
-/
theorem bddAbove_isAchievableMaxRate [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : BddAbove {R : ℝ | IsAchievableMaxRate W R} := by
  let _ : Fintype X := Fintype.ofFinite X
  exact ⟨infoCapacity W, fun _ hR ↦ hR.le_infoCapacity⟩

/-- Operational maximum-error capacity is nonnegative on a finite nonempty input alphabet `X`. -/
theorem operationalMaxCapacity_nonneg [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : 0 ≤ operationalMaxCapacity W := by
  rw [operationalMaxCapacity_def]
  exact le_csSup (bddAbove_isAchievableMaxRate W) (isAchievableMaxRate_zero W)

/-- Operational average-error capacity is nonnegative on a finite nonempty input alphabet `X`. -/
theorem operationalAvgCapacity_nonneg [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : 0 ≤ operationalAvgCapacity W := by
  rw [operationalAvgCapacity_def]
  exact le_csSup (bddAbove_isAchievableAvgRate W) (isAchievableAvgRate_zero W)

/-- `operationalMaxCapacity W ≤ operationalAvgCapacity W` on a finite nonempty input alphabet `X`.
-/
theorem operationalMaxCapacity_le_operationalAvgCapacity [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : operationalMaxCapacity W ≤ operationalAvgCapacity W := by
  rw [operationalMaxCapacity_def, operationalAvgCapacity_def]
  exact csSup_le_csSup (bddAbove_isAchievableAvgRate W) ⟨0, isAchievableMaxRate_zero W⟩
    fun _ hR ↦ hR.isAchievableAvgRate

/-- **Operational average-error converse**: `operationalAvgCapacity W ≤ infoCapacity W`. -/
theorem operationalAvgCapacity_le_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : operationalAvgCapacity W ≤ infoCapacity W := by
  rw [operationalAvgCapacity_def]
  exact csSup_le ⟨0, isAchievableAvgRate_zero W⟩ fun _ hR ↦ hR.le_infoCapacity

/-- **Operational maximum-error converse**: `operationalMaxCapacity W ≤ infoCapacity W`. -/
theorem operationalMaxCapacity_le_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) : operationalMaxCapacity W ≤ infoCapacity W :=
  (operationalMaxCapacity_le_operationalAvgCapacity W).trans
    (operationalAvgCapacity_le_infoCapacity W)

end DataProcessingAndConverse

/-! ### Non-degenerate intended-domain converse witness -/

section Witnesses

/-- On the binary symmetric channel $\mathrm{BSC}(1/4)$ with strictly interior crossover
probability $\varepsilon = 1/4 \in (0, 1/2)$, single-letter information capacity satisfies
$0 < C(\mathrm{BSC}(1/4)) < 1$, and uncoded rate $R = 1$ is strictly above capacity and hence not
achievable under average block error. -/
theorem exists_binarySymmetricChannel_converse_strict :
    ∃ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      0 < ε ∧ ε < 1 / 2 ∧
        0 < infoCapacity (binarySymmetricChannel ε hε0 hε1) ∧
        infoCapacity (binarySymmetricChannel ε hε0 hε1) < 1 ∧
        ¬ IsAchievableAvgRate (binarySymmetricChannel ε hε0 hε1) 1 := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  refine ⟨1 / 4, h0, h1, by norm_num, by norm_num, ?_, ?_, fun hach ↦ ?_⟩
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_lt : Real.qaryEntropyBase 2 (1 / 4) < 1 :=
      Real.qaryEntropyBase_lt_one (by decide) h0 h1 (by norm_num)
    linarith
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_pos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
      Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
    linarith
  · have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
    have hent_pos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
      Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
    linarith [hach.le_infoCapacity]

end Witnesses

end InformationTheory

end
