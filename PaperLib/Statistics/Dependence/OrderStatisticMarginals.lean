module

public import PaperLib.Statistics.Dependence.OrderStatistics
public import Mathlib.Probability.HasLaw

/-!
# Marginal Pushforward Densities of Order Statistics

Exact joint Lebesgue pushforward density theorems for lower-dimensional marginals of order
statistics of an independent and identically distributed continuous real sample:

1. **Initial `r`-Tuple of Order Statistics**
   (`ProbabilityTheory.map_orderStatVec_init_eq_withDensity`):
   For `0 < r ≤ d`, the pushforward law of `(X_{(0)}, ..., X_{(r-1)})` has Lebesgue density
   `orderStatInitDensity d r μ f`, obtained by integrating out the upper `d - r` coordinates over
   the shifted monotone simplex `{z : Fin (d - r) → ℝ | (∀ m, y_{r-1} ≤ z m) ∧ Monotone z}`.
2. **Bivariate Pair of Order Statistics**
   (`ProbabilityTheory.map_orderStatVec_pair_eq_withDensity`):
   For `i < j < d`, the pushforward law of `(X_{(i)}, X_{(j)})` has Lebesgue density
   `orderStatPairDensity d i j μ f`, obtained by splitting the remaining `d - 2` order statistics
   into the three independent monotone simplices below `u`, between `u` and `v`, and above `v`.

## Main declarations

- `ProbabilityTheory.map_orderStatVec_init_eq_withDensity`: exact Lebesgue pushforward density of
  `(X_{(0)}, ..., X_{(r-1)})` for `0 < r ≤ d`.
- `ProbabilityTheory.map_orderStatVec_pair_eq_withDensity`: exact Lebesgue pushforward density of
  `(X_{(i)}, X_{(j)})` for `i < j < d`.

## References

* Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores, *Total positivity and
  dependence of order statistics*, arXiv:2501.08939 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Joint Lebesgue density of the first `r` order statistics -/

/-- **Exact joint Lebesgue density of the first `r` order statistics.** For `0 < r ≤ d`, the
pushforward law of `(X_{(0)}, ..., X_{(r-1)})` under an i.i.d. sample with law `μ` and density `f`
has Lebesgue density `orderStatInitDensity d r μ f`. -/
theorem map_orderStatVec_init_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (hr0 : 0 < r) (hrd : r ≤ d)
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    P.map (fun ω (k : Fin r) ↦
        TauCeti.orderStatistic ⟨k, lt_of_lt_of_le k.isLt hrd⟩ (fun i ↦ X i ω)) =
      (Measure.pi fun _ : Fin r ↦ volume).withDensity fun x ↦
        ENNReal.ofReal (orderStatInitDensity d r μ f x) := by
  let proj : (Fin d → ℝ) → (Fin r → ℝ) := fun x k ↦ x ⟨k, lt_of_lt_of_le k.isLt hrd⟩
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
  have hX_meas : AEMeasurable (orderStatVec X) P :=
    (measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable)
  have hcomp : (fun ω (k : Fin r) ↦
      TauCeti.orderStatistic ⟨k, lt_of_lt_of_le k.isLt hrd⟩ (fun i ↦ X i ω)) =
      proj ∘ orderStatVec X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hX_meas,
    map_orderStatVec_eq_withDensity hfm hf_nn hμ hindep hlaw]
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hrd))
  let splitEquiv : (Fin d → ℝ) ≃ᵐ (Fin r → ℝ) × (Fin (d - r) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) e).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin (d - r) ↦ ℝ))
  let volPiD : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ volume
  let volPiR : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ volume
  let volPiTail : Measure (Fin (d - r) → ℝ) := Measure.pi fun _ : Fin (d - r) ↦ volume
  have hmp : MeasurePreserving splitEquiv volPiD (volPiR.prod volPiTail) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin (d - r) ↦ volume)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin d ↦ volume) e).symm
  have he_inl : ∀ k : Fin r, e (Sum.inl k) = ⟨k, lt_of_lt_of_le k.isLt hrd⟩ := by
    intro k; ext; simp [e]
  have he_inr : ∀ m : Fin (d - r), e (Sum.inr m) = ⟨r + m, by omega⟩ := by
    intro m; ext; simp [e]
  ext S hS
  rw [Measure.map_apply hproj_meas hS, withDensity_apply _ (hproj_meas hS),
    withDensity_apply _ hS]
  change ∫⁻ x in proj ⁻¹' S, ENNReal.ofReal (orderStatDensity d f x) ∂volPiD =
    ∫⁻ x in S, ENNReal.ofReal (orderStatInitDensity d r μ f x) ∂volPiR
  rw [← hmp.symm.map_eq,
    setLIntegral_map (hproj_meas hS) (measurable_orderStatDensity hfm).ennreal_ofReal
      hmp.symm.measurable]
  have hpre : splitEquiv.symm ⁻¹' (proj ⁻¹' S) = S ×ˢ Set.univ := by
    ext ⟨y, z⟩
    simp only [mem_preimage, mem_prod, mem_univ, and_true, proj]
    have hcoord : ∀ k : Fin r, splitEquiv.symm (y, z) ⟨k, lt_of_lt_of_le k.isLt hrd⟩ = y k := by
      intro k
      rw [← he_inl k]
      simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    simp only [funext hcoord]
  rw [hpre]
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩
  have hmono_iff : ∀ (y : Fin r → ℝ) (z : Fin (d - r) → ℝ),
      Monotone (splitEquiv.symm (y, z)) ↔
        Monotone y ∧ ((∀ m : Fin (d - r), z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z) := by
    intro y z
    have h_inl_val : ∀ k : Fin r,
        splitEquiv.symm (y, z) ⟨k, lt_of_lt_of_le k.isLt hrd⟩ = y k := by
      intro k
      rw [← he_inl k]
      simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    have h_inr_val : ∀ m : Fin (d - r),
        splitEquiv.symm (y, z) ⟨r + m, by omega⟩ = z m := by
      intro m
      rw [← he_inr m]
      simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    constructor
    · intro hm
      refine ⟨fun k₁ k₂ hk ↦ ?_, ⟨fun m ↦ ?_, fun m₁ m₂ hm' ↦ ?_⟩⟩
      · rw [← h_inl_val k₁, ← h_inl_val k₂]
        exact hm (Fin.mk_le_mk.mpr hk)
      · rw [mem_Ici, ← h_inl_val lastIdx, ← h_inr_val m]
        exact hm (Fin.mk_le_mk.mpr (by dsimp [lastIdx]; omega))
      · rw [← h_inr_val m₁, ← h_inr_val m₂]
        exact hm (Fin.mk_le_mk.mpr (Nat.add_le_add_left hm' r))
    · rintro ⟨hy, hzI, hz⟩ a b hab
      by_cases ha : (a : ℕ) < r
      · by_cases hb : (b : ℕ) < r
        · let ka : Fin r := ⟨a, ha⟩
          let kb : Fin r := ⟨b, hb⟩
          have ha' : a = ⟨ka, lt_of_lt_of_le ka.isLt hrd⟩ := Fin.ext rfl
          have hb' : b = ⟨kb, lt_of_lt_of_le kb.isLt hrd⟩ := Fin.ext rfl
          rw [ha', hb', h_inl_val, h_inl_val]
          exact hy hab
        · let ka : Fin r := ⟨a, ha⟩
          have ha' : a = ⟨ka, lt_of_lt_of_le ka.isLt hrd⟩ := Fin.ext rfl
          let m : Fin (d - r) := ⟨(b : ℕ) - r, by omega⟩
          have hb' : b = ⟨r + m, by omega⟩ := Fin.ext (by simp only [m]; omega)
          rw [ha', hb', h_inl_val, h_inr_val]
          exact (hy (Fin.le_iff_val_le_val.mpr (by dsimp only [ka, lastIdx]; omega))).trans (hzI m)
      · have hb : ¬ (b : ℕ) < r := by omega
        let m₁ : Fin (d - r) := ⟨(a : ℕ) - r, by omega⟩
        let m₂ : Fin (d - r) := ⟨(b : ℕ) - r, by omega⟩
        have ha' : a = ⟨r + m₁, by omega⟩ := Fin.ext (by simp only [m₁]; omega)
        have hb' : b = ⟨r + m₂, by omega⟩ := Fin.ext (by simp only [m₂]; omega)
        rw [ha', hb', h_inr_val, h_inr_val]
        exact hz (Fin.le_iff_val_le_val.mpr (by simp only [m₁, m₂]; omega))
  have hprod_val : ∀ (y : Fin r → ℝ) (z : Fin (d - r) → ℝ),
      ∏ k : Fin d, f (splitEquiv.symm (y, z) k) =
        (∏ k : Fin r, f (y k)) * ∏ m : Fin (d - r), f (z m) := by
    intro y z
    rw [← e.prod_comp fun k ↦ f (splitEquiv.symm (y, z) k), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
        MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
  have hint_meas : Measurable fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
      (S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ))).indicator
        (fun q ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm q))) p :=
    ((measurable_orderStatDensity hfm).comp splitEquiv.symm.measurable).ennreal_ofReal.indicator
      (hS.prod MeasurableSet.univ)
  rw [← lintegral_indicator (hS.prod MeasurableSet.univ),
    lintegral_prod _ hint_meas.aemeasurable, ← lintegral_indicator hS]
  refine lintegral_congr fun y ↦ ?_
  by_cases hyS : y ∈ S
  · simp only [Set.indicator_of_mem hyS]
    by_cases hyMono : Monotone y
    · have hinner_set : ∀ z : Fin (d - r) → ℝ,
          (y, z) ∈ S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ)) ∧ Monotone (splitEquiv.symm (y, z)) ↔
            z ∈ {z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z} := by
        intro z
        simp only [mem_prod, hyS, mem_univ, and_self, true_and, hmono_iff y z, hyMono,
          Set.mem_ofPred_eq]
      have hterm_eq : ∀ z : Fin (d - r) → ℝ,
          (S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ))).indicator
            (fun q ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm q))) (y, z) =
            ({z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z}).indicator
              (fun z ↦ ENNReal.ofReal ((d.factorial : ℝ) *
                (∏ k : Fin r, f (y k)) * ∏ m : Fin (d - r), f (z m))) z := by
        intro z
        by_cases hz : z ∈ {z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z}
        · have hmem : (y, z) ∈ S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ)) := ⟨hyS, trivial⟩
          have hm : Monotone (splitEquiv.symm (y, z)) := (hinner_set z).mpr hz |>.2
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz,
            orderStatDensity_of_monotone hm, hprod_val, mul_assoc]
        · rw [Set.indicator_of_notMem hz]
          by_cases hmem : (y, z) ∈ S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ))
          · have hnm : ¬ Monotone (splitEquiv.symm (y, z)) :=
              fun hm ↦ hz ((hinner_set z).mp ⟨hmem, hm⟩)
            rw [Set.indicator_of_mem hmem, orderStatDensity_of_not_monotone hnm,
              ENNReal.ofReal_zero]
          · rw [Set.indicator_of_notMem hmem]
      have hsetM_eq : {z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z} =
          (⋂ m : Fin (d - r), (fun z : Fin (d - r) → ℝ ↦ z m) ⁻¹' Set.Ici (y lastIdx)) ∩
            {z | Monotone z} := by
        ext z; simp
      have hsetM : MeasurableSet
          {z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z} :=
        hsetM_eq ▸
          (MeasurableSet.iInter fun m ↦ measurableSet_Ici.preimage (measurable_pi_apply m)).inter
            (measurableSet_monotone_fin (d - r))
      have hfac_eq : (d.factorial : ℝ≥0∞) =
          ((d.factorial / (d - r).factorial : ℕ) : ℝ≥0∞) * ((d - r).factorial : ℝ≥0∞) := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le d r))).symm
      have h_inner_calc :
          ∫⁻ z : Fin (d - r) → ℝ,
            ({z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z}).indicator
              (fun z ↦ ENNReal.ofReal ((d.factorial : ℝ) *
                (∏ k : Fin r, f (y k)) * ∏ m : Fin (d - r), f (z m))) z ∂volPiTail =
            ((d.factorial / (d - r).factorial : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (∏ k : Fin r, f (y k)) *
              (((d - r).factorial : ℝ≥0∞) *
                ∫⁻ z in {z : Fin (d - r) → ℝ | (∀ m, z m ∈ Set.Ici (y lastIdx)) ∧ Monotone z},
                  ∏ m : Fin (d - r), ENNReal.ofReal (f (z m)) ∂volPiTail) := by
        rw [lintegral_indicator hsetM]
        have hfun : ∀ z : Fin (d - r) → ℝ,
            ENNReal.ofReal ((d.factorial : ℝ) *
              (∏ k : Fin r, f (y k)) * ∏ m : Fin (d - r), f (z m)) =
              (((d.factorial / (d - r).factorial : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (∏ k : Fin r, f (y k)) * ((d - r).factorial : ℝ≥0∞)) *
                ∏ m : Fin (d - r), ENNReal.ofReal (f (z m)) := by
          intro z
          rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun k _ ↦ hf_nn (y k))),
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hfac_eq,
              ENNReal.ofReal_prod_of_nonneg fun m _ ↦ hf_nn (z m)]
          ring
        simp_rw [hfun]
        rw [lintegral_const_mul _ (by fun_prop)]
        ring
      rw [lintegral_congr hterm_eq, h_inner_calc]
      dsimp only [volPiTail]
      rw [lintegral_monotone_simplex measurableSet_Ici hfm.ennreal_ofReal,
        ← ofReal_survivalFun_eq_setLIntegral_Ici hμ (y lastIdx),
        orderStatInitDensity_of_monotone hr0 hrd hyMono,
        ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (survivalFun_nonneg μ _) _)),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (survivalFun_nonneg μ _)]
      dsimp only [lastIdx]
      ring
    · have hzero : ∀ z : Fin (d - r) → ℝ,
          (S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ))).indicator
            (fun q ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm q))) (y, z) = 0 := by
        intro z
        have hmem : (y, z) ∈ S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ)) := ⟨hyS, trivial⟩
        have hnm : ¬ Monotone (splitEquiv.symm (y, z)) :=
          fun hm ↦ hyMono ((hmono_iff y z).mp hm).1
        rw [Set.indicator_of_mem hmem, orderStatDensity_of_not_monotone hnm, ENNReal.ofReal_zero]
      simp_rw [hzero]
      rw [lintegral_zero, orderStatInitDensity_of_not_monotone hyMono, ENNReal.ofReal_zero]
  · have hzero : ∀ z : Fin (d - r) → ℝ,
        (S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ))).indicator
          (fun q ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm q))) (y, z) = 0 := by
      intro z
      have hnmem : (y, z) ∉ S ×ˢ (Set.univ : Set (Fin (d - r) → ℝ)) := fun h ↦ hyS h.1
      rw [Set.indicator_of_notMem hnmem]
    simp_rw [hzero, Set.indicator_of_notMem hyS, lintegral_zero]

/-! ### Joint Lebesgue density of a pair of order statistics -/

/-- **Exact joint Lebesgue density of a pair of order statistics.** For `i < j < d`, the
pushforward law of `(X_{(i)}, X_{(j)})` under an i.i.d. sample with law `μ` and density `f` has
Lebesgue density `orderStatPairDensity d i j μ f`. -/
theorem map_orderStatVec_pair_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {d i j : ℕ}
    (hij : i < j) (hjd : j < d)
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P) :
    P.map (fun ω ↦ (TauCeti.orderStatistic ⟨i, lt_trans hij hjd⟩ (fun k ↦ X k ω),
        TauCeti.orderStatistic ⟨j, hjd⟩ (fun k ↦ X k ω))) =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (orderStatPairDensity d i j μ f p.1 p.2) := by
  let proj : (Fin d → ℝ) → ℝ × ℝ :=
    fun x ↦ (x ⟨i, lt_trans hij hjd⟩, x ⟨j, hjd⟩)
  have hproj_meas : Measurable proj :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hX_meas : AEMeasurable (orderStatVec X) P :=
    (measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable)
  have hcomp : (fun ω ↦ (TauCeti.orderStatistic ⟨i, lt_trans hij hjd⟩ (fun k ↦ X k ω),
      TauCeti.orderStatistic ⟨j, hjd⟩ (fun k ↦ X k ω))) = proj ∘ orderStatVec X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hX_meas,
    map_orderStatVec_eq_withDensity hfm hf_nn hμ hindep hlaw]
  let m₁ := i
  let m₂ := j - i - 1
  let m₃ := d - j - 1
  let eIdx : (Unit ⊕ Unit) ⊕ ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) ≃ Fin d :=
    { toFun := Sum.elim
        (Sum.elim (fun _ ↦ ⟨i, lt_trans hij hjd⟩) (fun _ ↦ ⟨j, hjd⟩))
        (Sum.elim
          (Sum.elim
            (fun a : Fin m₁ ↦ ⟨a, lt_trans a.isLt (lt_trans hij hjd)⟩)
            (fun b : Fin m₂ ↦ ⟨i + 1 + b, by dsimp [m₂] at b; omega⟩))
          (fun c : Fin m₃ ↦ ⟨j + 1 + c, by dsimp [m₃] at c; omega⟩))
      invFun := fun k ↦
        if hk1 : (k : ℕ) < i then Sum.inr (Sum.inl (Sum.inl ⟨k, hk1⟩))
        else if hk2 : (k : ℕ) = i then Sum.inl (Sum.inl ())
        else if hk3 : (k : ℕ) < j then Sum.inr (Sum.inl (Sum.inr ⟨(k : ℕ) - i - 1, by
          dsimp [m₂]; omega⟩))
        else if hk4 : (k : ℕ) = j then Sum.inl (Sum.inr ())
        else Sum.inr (Sum.inr ⟨(k : ℕ) - j - 1, by dsimp [m₃]; omega⟩)
      left_inv := by
        rintro ((⟨⟩ | ⟨⟩) | ((a | b) | c))
        · simp
        · simp [Nat.ne_of_gt hij, Nat.not_lt.mpr hij.le]
        · have ha : (a : ℕ) < i := a.isLt
          simp [ha]
        · have hb : (b : ℕ) < j - i - 1 := b.isLt
          have h1 : ¬ i + 1 + (b : ℕ) < i := by omega
          have h2 : i + 1 + (b : ℕ) ≠ i := by omega
          have h3 : i + 1 + (b : ℕ) < j := by omega
          simp only [Sum.elim_inr, Sum.elim_inl, h1, ↓reduceDIte, h2, h3]
          exact congrArg (Sum.inr ∘ Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
        · have hc : (c : ℕ) < d - j - 1 := c.isLt
          have h1 : ¬ j + 1 + (c : ℕ) < i := by omega
          have h2 : j + 1 + (c : ℕ) ≠ i := by omega
          have h3 : ¬ j + 1 + (c : ℕ) < j := by omega
          have h4 : j + 1 + (c : ℕ) ≠ j := by omega
          simp only [Sum.elim_inr, h1, ↓reduceDIte, h2, h3, h4]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
      right_inv := by
        intro k
        dsimp only
        split_ifs with hk1 hk2 hk3 hk4
        · exact Fin.ext rfl
        · exact Fin.ext hk2.symm
        · simp only [Sum.elim_inr, Sum.elim_inl]
          exact Fin.ext (by dsimp only; omega)
        · exact Fin.ext hk4.symm
        · simp only [Sum.elim_inr]
          exact Fin.ext (by dsimp only; omega) }
  let volPiD : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ volume
  let volPi₁ : Measure (Fin m₁ → ℝ) := Measure.pi fun _ : Fin m₁ ↦ volume
  let volPi₂ : Measure (Fin m₂ → ℝ) := Measure.pi fun _ : Fin m₂ ↦ volume
  let volPi₃ : Measure (Fin m₃ → ℝ) := Measure.pi fun _ : Fin m₃ ↦ volume
  let splitEquiv : (Fin d → ℝ) ≃ᵐ
      (ℝ × ℝ) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eIdx).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Unit ⊕ Unit) ⊕ ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) ↦ ℝ))).trans
      (MeasurableEquiv.prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ)
            (MeasurableEquiv.funUnique Unit ℝ)))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ↦ ℝ)).trans
          (MeasurableEquiv.prodCongr
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m₁ ⊕ Fin m₂ ↦ ℝ))
            (MeasurableEquiv.refl _))))
  have hmp : MeasurePreserving splitEquiv volPiD
      ((volume.prod volume).prod ((volPi₁.prod volPi₂).prod volPi₃)) := by
    have hmp1 := (measurePreserving_piCongrLeft (fun _ : Fin d ↦ (volume : Measure ℝ)) eIdx).symm
    have hmp2 := measurePreserving_sumPiEquivProdPi
      (fun _ : (Unit ⊕ Unit) ⊕ ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) ↦ (volume : Measure ℝ))
    have hmpU := measurePreserving_sumPiEquivProdPi
      (fun _ : Unit ⊕ Unit ↦ (volume : Measure ℝ))
    have hmpU1 := measurePreserving_funUnique (volume : Measure ℝ) Unit
    have hmpB := measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃ ↦ (volume : Measure ℝ))
    have hmpB1 := measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m₁ ⊕ Fin m₂ ↦ (volume : Measure ℝ))
    exact (((hmpU.trans (hmpU1.prod hmpU1)).prod
      ((hmpB.trans (hmpB1.prod (MeasurePreserving.id volPi₃))))).comp (hmp2.comp hmp1))
  have hsymm_u : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)),
      splitEquiv.symm (p, z) ⟨i, lt_trans hij hjd⟩ = p.1 := by
    intro p z
    have h1 : eIdx (Sum.inl (Sum.inl ())) = ⟨i, lt_trans hij hjd⟩ := rfl
    rw [← h1]
    simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hsymm_v : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)),
      splitEquiv.symm (p, z) ⟨j, hjd⟩ = p.2 := by
    intro p z
    have h1 : eIdx (Sum.inl (Sum.inr ())) = ⟨j, hjd⟩ := rfl
    rw [← h1]
    simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hsymm_z1 : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ))
      (a : Fin m₁), splitEquiv.symm (p, z) ⟨a, lt_trans a.isLt (lt_trans hij hjd)⟩ = z.1.1 a := by
    intro p z a
    have h1 : eIdx (Sum.inr (Sum.inl (Sum.inl a))) =
        ⟨a, lt_trans a.isLt (lt_trans hij hjd)⟩ := rfl
    rw [← h1]
    simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hsymm_z2 : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ))
      (b : Fin m₂),
      splitEquiv.symm (p, z) ⟨i + 1 + b, by dsimp [m₂] at b; omega⟩ = z.1.2 b := by
    intro p z b
    have h1 : eIdx (Sum.inr (Sum.inl (Sum.inr b))) =
        ⟨i + 1 + b, by dsimp [m₂] at b; omega⟩ := rfl
    rw [← h1]
    simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hsymm_z3 : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ))
      (c : Fin m₃),
      splitEquiv.symm (p, z) ⟨j + 1 + c, by dsimp [m₃] at c; omega⟩ = z.2 c := by
    intro p z c
    have h1 : eIdx (Sum.inr (Sum.inr c)) = ⟨j + 1 + c, by dsimp [m₃] at c; omega⟩ := rfl
    rw [← h1]
    simp only [splitEquiv, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hmono_iff : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)),
      Monotone (splitEquiv.symm (p, z)) ↔
        p.1 ≤ p.2 ∧
          ((∀ a : Fin m₁, z.1.1 a ∈ Set.Iic p.1) ∧ Monotone z.1.1) ∧
          ((∀ b : Fin m₂, z.1.2 b ∈ Set.Icc p.1 p.2) ∧ Monotone z.1.2) ∧
          ((∀ c : Fin m₃, z.2 c ∈ Set.Ici p.2) ∧ Monotone z.2) := by
    intro p z
    constructor
    · intro hm
      refine ⟨?_, ⟨⟨fun a ↦ ?_, fun a₁ a₂ ha ↦ ?_⟩,
        ⟨fun b ↦ ⟨?_, ?_⟩, fun b₁ b₂ hb ↦ ?_⟩, ⟨fun c ↦ ?_, fun c₁ c₂ hc ↦ ?_⟩⟩⟩
      · rw [← hsymm_u p z, ← hsymm_v p z]
        exact hm (Fin.mk_le_mk.mpr hij.le)
      · rw [mem_Iic, ← hsymm_z1 p z a, ← hsymm_u p z]
        exact hm (Fin.mk_le_mk.mpr a.isLt.le)
      · rw [← hsymm_z1 p z a₁, ← hsymm_z1 p z a₂]
        exact hm (Fin.mk_le_mk.mpr ha)
      · rw [← hsymm_u p z, ← hsymm_z2 p z b]
        exact hm (Fin.mk_le_mk.mpr (by omega))
      · rw [← hsymm_z2 p z b, ← hsymm_v p z]
        exact hm (Fin.mk_le_mk.mpr (by dsimp [m₂] at b; omega))
      · rw [← hsymm_z2 p z b₁, ← hsymm_z2 p z b₂]
        exact hm (Fin.mk_le_mk.mpr (by dsimp [m₂] at b₁ b₂; omega))
      · rw [mem_Ici, ← hsymm_v p z, ← hsymm_z3 p z c]
        exact hm (Fin.mk_le_mk.mpr (by omega))
      · rw [← hsymm_z3 p z c₁, ← hsymm_z3 p z c₂]
        exact hm (Fin.mk_le_mk.mpr (by dsimp [m₃] at c₁ c₂; omega))
    · rintro ⟨hp, ⟨hz1I, hz1⟩, ⟨hz2I, hz2⟩, ⟨hz3I, hz3⟩⟩ a b hab
      have hval_le_u : ∀ k : Fin d, (k : ℕ) ≤ i → splitEquiv.symm (p, z) k ≤ p.1 := by
        intro k hk
        rcases lt_or_eq_of_le hk with hlt | rfl
        · let a : Fin m₁ := ⟨k, hlt⟩
          have hk' : k = ⟨a, lt_trans a.isLt (lt_trans hij hjd)⟩ := Fin.ext rfl
          rw [hk', hsymm_z1]
          exact hz1I a
        · rw [hsymm_u]
      have hu_le_val : ∀ k : Fin d, i ≤ (k : ℕ) → p.1 ≤ splitEquiv.symm (p, z) k := by
        intro k hk
        rcases lt_or_eq_of_le hk with hlt | h_eq
        · by_cases hkj : (k : ℕ) < j
          · let b : Fin m₂ := ⟨(k : ℕ) - i - 1, by dsimp [m₂]; omega⟩
            have hk' : k = ⟨i + 1 + b, by dsimp [m₂] at b; omega⟩ :=
              Fin.ext (by simp only [b]; omega)
            rw [hk', hsymm_z2]
            exact (hz2I b).1
          · rcases eq_or_lt_of_le (not_lt.mp hkj) with rfl | hgt
            · rw [hsymm_v]; exact hp
            · let c : Fin m₃ := ⟨(k : ℕ) - j - 1, by dsimp [m₃]; omega⟩
              have hk' : k = ⟨j + 1 + c, by dsimp [m₃] at c; omega⟩ :=
                Fin.ext (by simp only [c]; omega)
              rw [hk', hsymm_z3]
              exact hp.trans (hz3I c)
        · have hk' : k = ⟨i, lt_trans hij hjd⟩ := Fin.ext h_eq.symm
          rw [hk', hsymm_u]
      have hval_le_v : ∀ k : Fin d, (k : ℕ) ≤ j → splitEquiv.symm (p, z) k ≤ p.2 := by
        intro k hk
        by_cases hki : (k : ℕ) ≤ i
        · exact (hval_le_u k hki).trans hp
        · rcases lt_or_eq_of_le hk with hlt | rfl
          · let b : Fin m₂ := ⟨(k : ℕ) - i - 1, by dsimp [m₂]; omega⟩
            have hk' : k = ⟨i + 1 + b, by dsimp [m₂] at b; omega⟩ :=
              Fin.ext (by simp only [b]; omega)
            rw [hk', hsymm_z2]
            exact (hz2I b).2
          · rw [hsymm_v]
      have hv_le_val : ∀ k : Fin d, j ≤ (k : ℕ) → p.2 ≤ splitEquiv.symm (p, z) k := by
        intro k hk
        rcases lt_or_eq_of_le hk with hlt | h_eq
        · let c : Fin m₃ := ⟨(k : ℕ) - j - 1, by dsimp [m₃]; omega⟩
          have hk' : k = ⟨j + 1 + c, by dsimp [m₃] at c; omega⟩ :=
            Fin.ext (by simp only [c]; omega)
          rw [hk', hsymm_z3]
          exact hz3I c
        · have hk' : k = ⟨j, hjd⟩ := Fin.ext h_eq.symm
          rw [hk', hsymm_v]
      by_cases hai : (a : ℕ) < i
      · by_cases hbi : (b : ℕ) < i
        · let a₁ : Fin m₁ := ⟨a, hai⟩
          let a₂ : Fin m₁ := ⟨b, hbi⟩
          have ha' : a = ⟨a₁, lt_trans a₁.isLt (lt_trans hij hjd)⟩ := Fin.ext rfl
          have hb' : b = ⟨a₂, lt_trans a₂.isLt (lt_trans hij hjd)⟩ := Fin.ext rfl
          conv_lhs => rw [ha']
          conv_rhs => rw [hb']
          rw [hsymm_z1, hsymm_z1]
          exact hz1 hab
        · exact (hval_le_u a hai.le).trans (hu_le_val b (not_lt.mp hbi))
      · by_cases hai_eq : (a : ℕ) = i
        · exact (hval_le_u a hai_eq.le).trans (hu_le_val b (hai_eq ▸ hab))
        · by_cases hbj : (b : ℕ) < j
          · let b₁ : Fin m₂ := ⟨(a : ℕ) - i - 1, by dsimp [m₂]; omega⟩
            let b₂ : Fin m₂ := ⟨(b : ℕ) - i - 1, by dsimp [m₂]; omega⟩
            have ha' : a = ⟨i + 1 + b₁, by dsimp [m₂] at b₁; omega⟩ :=
              Fin.ext (by simp only [b₁]; omega)
            have hb' : b = ⟨i + 1 + b₂, by dsimp [m₂] at b₂; omega⟩ :=
              Fin.ext (by simp only [b₂]; omega)
            conv_lhs => rw [ha']
            conv_rhs => rw [hb']
            rw [hsymm_z2, hsymm_z2]
            exact hz2 (Fin.le_iff_val_le_val.mpr (by simp only [b₁, b₂]; omega))
          · by_cases haj : (a : ℕ) ≤ j
            · exact (hval_le_v a haj).trans (hv_le_val b (not_lt.mp hbj))
            · let c₁ : Fin m₃ := ⟨(a : ℕ) - j - 1, by dsimp [m₃]; omega⟩
              let c₂ : Fin m₃ := ⟨(b : ℕ) - j - 1, by dsimp [m₃]; omega⟩
              have ha' : a = ⟨j + 1 + c₁, by dsimp [m₃] at c₁; omega⟩ :=
                Fin.ext (by simp only [c₁]; omega)
              have hb' : b = ⟨j + 1 + c₂, by dsimp [m₃] at c₂; omega⟩ :=
                Fin.ext (by simp only [c₂]; omega)
              conv_lhs => rw [ha']
              conv_rhs => rw [hb']
              rw [hsymm_z3, hsymm_z3]
              exact hz3 (Fin.le_iff_val_le_val.mpr (by simp only [c₁, c₂]; omega))
  have hprod_val : ∀ (p : ℝ × ℝ) (z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)),
      ∏ k : Fin d, f (splitEquiv.symm (p, z) k) =
        f p.1 * f p.2 * (∏ a : Fin m₁, f (z.1.1 a)) *
          (∏ b : Fin m₂, f (z.1.2 b)) * (∏ c : Fin m₃, f (z.2 c)) := by
    intro p z
    rw [← eIdx.prod_comp fun k ↦ f (splitEquiv.symm (p, z) k)]
    simp only [Fintype.prod_sum_type, eIdx, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Fintype.prod_unique]
    rw [hsymm_u, hsymm_v]
    have hprod1 :
        ∏ a : Fin m₁, f (splitEquiv.symm (p, z) ⟨a, lt_trans a.isLt (lt_trans hij hjd)⟩) =
          ∏ a : Fin m₁, f (z.1.1 a) :=
      Finset.prod_congr rfl fun a _ ↦ by rw [hsymm_z1]
    have hprod2 : ∏ b : Fin m₂,
        f (splitEquiv.symm (p, z) ⟨i + 1 + b, by dsimp [m₂] at b; omega⟩) =
        ∏ b : Fin m₂, f (z.1.2 b) :=
      Finset.prod_congr rfl fun b _ ↦ by rw [hsymm_z2]
    have hprod3 : ∏ c : Fin m₃,
        f (splitEquiv.symm (p, z) ⟨j + 1 + c, by dsimp [m₃] at c; omega⟩) =
        ∏ c : Fin m₃, f (z.2 c) :=
      Finset.prod_congr rfl fun c _ ↦ by rw [hsymm_z3]
    rw [hprod1, hprod2, hprod3]
    ring
  have hdvd : m₁.factorial * m₂.factorial * m₃.factorial ∣ d.factorial := by
    have h1 : m₁.factorial * m₂.factorial ∣ (m₁ + m₂).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add m₁ m₂
    have h2 : (m₁ + m₂).factorial * m₃.factorial ∣ (m₁ + m₂ + m₃).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (m₁ + m₂) m₃
    have h3 : (m₁ + m₂ + m₃).factorial ∣ d.factorial :=
      Nat.factorial_dvd_factorial (by dsimp [m₁, m₂, m₃]; omega)
    exact dvd_trans (Nat.mul_dvd_mul_right h1 m₃.factorial) (dvd_trans h2 h3)
  have hfac_eq : (d.factorial : ℝ≥0∞) =
      ((d.factorial / (m₁.factorial * m₂.factorial * m₃.factorial) : ℕ) : ℝ≥0∞) *
        (m₁.factorial : ℝ≥0∞) * (m₂.factorial : ℝ≥0∞) * (m₃.factorial : ℝ≥0∞) := by
    have hnat : d.factorial =
        (d.factorial / (m₁.factorial * m₂.factorial * m₃.factorial)) *
          m₁.factorial * m₂.factorial * m₃.factorial := by
      have h0 := (Nat.div_mul_cancel hdvd).symm
      linarith [mul_assoc (d.factorial / (m₁.factorial * m₂.factorial * m₃.factorial))
        (m₁.factorial * m₂.factorial) m₃.factorial,
        mul_assoc (d.factorial / (m₁.factorial * m₂.factorial * m₃.factorial))
        m₁.factorial m₂.factorial]
    exact_mod_cast hnat
  ext S hS
  rw [Measure.map_apply hproj_meas hS, withDensity_apply _ (hproj_meas hS),
    withDensity_apply _ hS]
  change ∫⁻ x in proj ⁻¹' S, ENNReal.ofReal (orderStatDensity d f x) ∂volPiD = _
  rw [← hmp.symm.map_eq,
    setLIntegral_map (hproj_meas hS) (measurable_orderStatDensity hfm).ennreal_ofReal
      hmp.symm.measurable]
  have hpre : splitEquiv.symm ⁻¹' (proj ⁻¹' S) = S ×ˢ Set.univ := by
    ext ⟨p, z⟩
    simp only [mem_preimage, mem_prod, mem_univ, and_true, proj, hsymm_u, hsymm_v]
  rw [hpre]
  have hint_meas : Measurable fun q : (ℝ × ℝ) × ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ) ↦
      (S ×ˢ (Set.univ : Set (((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)))).indicator
        (fun w ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm w))) q :=
    ((measurable_orderStatDensity hfm).comp splitEquiv.symm.measurable).ennreal_ofReal.indicator
      (hS.prod MeasurableSet.univ)
  rw [← lintegral_indicator (hS.prod MeasurableSet.univ),
    lintegral_prod _ hint_meas.aemeasurable, ← lintegral_indicator hS]
  refine lintegral_congr fun p ↦ ?_
  by_cases hpS : p ∈ S
  · simp only [Set.indicator_of_mem hpS]
    by_cases hp_le : p.1 ≤ p.2
    · let S₁ : Set (Fin m₁ → ℝ) := {z₁ | (∀ a, z₁ a ∈ Set.Iic p.1) ∧ Monotone z₁}
      let S₂ : Set (Fin m₂ → ℝ) := {z₂ | (∀ b, z₂ b ∈ Set.Icc p.1 p.2) ∧ Monotone z₂}
      let S₃ : Set (Fin m₃ → ℝ) := {z₃ | (∀ c, z₃ c ∈ Set.Ici p.2) ∧ Monotone z₃}
      have hS₁_eq : S₁ = (⋂ a : Fin m₁, (fun z₁ : Fin m₁ → ℝ ↦ z₁ a) ⁻¹' Set.Iic p.1) ∩
          {z₁ | Monotone z₁} := by
        ext z₁; simp [S₁]
      have hS₂_eq : S₂ = (⋂ b : Fin m₂, (fun z₂ : Fin m₂ → ℝ ↦ z₂ b) ⁻¹' Set.Icc p.1 p.2) ∩
          {z₂ | Monotone z₂} := by
        ext z₂; simp [S₂]
      have hS₃_eq : S₃ = (⋂ c : Fin m₃, (fun z₃ : Fin m₃ → ℝ ↦ z₃ c) ⁻¹' Set.Ici p.2) ∩
          {z₃ | Monotone z₃} := by
        ext z₃; simp [S₃]
      have hS₁m : MeasurableSet S₁ := hS₁_eq ▸
        (MeasurableSet.iInter fun a ↦ measurableSet_Iic.preimage (measurable_pi_apply a)).inter
          (measurableSet_monotone_fin m₁)
      have hS₂m : MeasurableSet S₂ := hS₂_eq ▸
        (MeasurableSet.iInter fun b ↦ measurableSet_Icc.preimage (measurable_pi_apply b)).inter
          (measurableSet_monotone_fin m₂)
      have hS₃m : MeasurableSet S₃ := hS₃_eq ▸
        (MeasurableSet.iInter fun c ↦ measurableSet_Ici.preimage (measurable_pi_apply c)).inter
          (measurableSet_monotone_fin m₃)
      let C : ℝ≥0∞ :=
        ((d.factorial / (m₁.factorial * m₂.factorial * m₃.factorial) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)
      let F₁ : (Fin m₁ → ℝ) → ℝ≥0∞ :=
        S₁.indicator fun z₁ ↦ (m₁.factorial : ℝ≥0∞) * ∏ a : Fin m₁, ENNReal.ofReal (f (z₁ a))
      let F₂ : (Fin m₂ → ℝ) → ℝ≥0∞ :=
        S₂.indicator fun z₂ ↦ (m₂.factorial : ℝ≥0∞) * ∏ b : Fin m₂, ENNReal.ofReal (f (z₂ b))
      let F₃ : (Fin m₃ → ℝ) → ℝ≥0∞ :=
        S₃.indicator fun z₃ ↦ (m₃.factorial : ℝ≥0∞) * ∏ c : Fin m₃, ENNReal.ofReal (f (z₃ c))
      have hF₁m : Measurable F₁ :=
        (measurable_const.mul (Finset.measurable_prod _ fun a _ ↦
          (hfm.comp (measurable_pi_apply a)).ennreal_ofReal)).indicator hS₁m
      have hF₂m : Measurable F₂ :=
        (measurable_const.mul (Finset.measurable_prod _ fun b _ ↦
          (hfm.comp (measurable_pi_apply b)).ennreal_ofReal)).indicator hS₂m
      have hF₃m : Measurable F₃ :=
        (measurable_const.mul (Finset.measurable_prod _ fun c _ ↦
          (hfm.comp (measurable_pi_apply c)).ennreal_ofReal)).indicator hS₃m
      have hrewrite : ∀ z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ),
          (S ×ˢ (Set.univ : Set (((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)))).indicator
            (fun w ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm w))) (p, z) =
            C * (F₁ z.1.1 * F₂ z.1.2 * F₃ z.2) := by
        intro z
        by_cases hz1 : z.1.1 ∈ S₁
        · by_cases hz2 : z.1.2 ∈ S₂
          · by_cases hz3 : z.2 ∈ S₃
            · have hm : Monotone (splitEquiv.symm (p, z)) :=
                (hmono_iff p z).mpr ⟨hp_le, hz1, hz2, hz3⟩
              have hmem : (p, z) ∈ S ×ˢ (Set.univ : Set _) := ⟨hpS, trivial⟩
              rw [Set.indicator_of_mem hmem, orderStatDensity_of_monotone hm, hprod_val]
              simp only [F₁, F₂, F₃, Set.indicator_of_mem hz1, Set.indicator_of_mem hz2,
                Set.indicator_of_mem hz3, C]
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2))
                    (Finset.prod_nonneg fun a _ ↦ hf_nn (z.1.1 a)))
                    (Finset.prod_nonneg fun b _ ↦ hf_nn (z.1.2 b))),
                  ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2))
                    (Finset.prod_nonneg fun a _ ↦ hf_nn (z.1.1 a))),
                  ENNReal.ofReal_mul (mul_nonneg (hf_nn p.1) (hf_nn p.2)),
                  ENNReal.ofReal_mul (hf_nn p.1), ENNReal.ofReal_natCast, hfac_eq,
                  ENNReal.ofReal_prod_of_nonneg fun a _ ↦ hf_nn (z.1.1 a),
                  ENNReal.ofReal_prod_of_nonneg fun b _ ↦ hf_nn (z.1.2 b),
                  ENNReal.ofReal_prod_of_nonneg fun c _ ↦ hf_nn (z.2 c)]
              ring
            · have hnm : ¬ Monotone (splitEquiv.symm (p, z)) :=
                fun hm ↦ hz3 ((hmono_iff p z).mp hm).2.2.2
              by_cases hmem : (p, z) ∈ S ×ˢ (Set.univ : Set _)
              · simp [hmem, orderStatDensity_of_not_monotone hnm, F₃, hz3]
              · simp [hmem, F₃, hz3]
          · have hnm : ¬ Monotone (splitEquiv.symm (p, z)) :=
              fun hm ↦ hz2 ((hmono_iff p z).mp hm).2.2.1
            by_cases hmem : (p, z) ∈ S ×ˢ (Set.univ : Set _)
            · simp [hmem, orderStatDensity_of_not_monotone hnm, F₂, hz2]
            · simp [hmem, F₂, hz2]
        · have hnm : ¬ Monotone (splitEquiv.symm (p, z)) :=
            fun hm ↦ hz1 ((hmono_iff p z).mp hm).2.1
          by_cases hmem : (p, z) ∈ S ×ˢ (Set.univ : Set _)
          · simp [hmem, orderStatDensity_of_not_monotone hnm, F₁, hz1]
          · simp [hmem, F₁, hz1]
      simp_rw [hrewrite]
      rw [lintegral_const_mul C (by fun_prop),
          lintegral_prod_mul (f := fun w : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ↦ F₁ w.1 * F₂ w.2)
            (g := F₃) (by fun_prop) hF₃m.aemeasurable,
          lintegral_prod_mul (f := F₁) (g := F₂) hF₁m.aemeasurable hF₂m.aemeasurable]
      have hI₁ : ∫⁻ z₁, F₁ z₁ ∂volPi₁ = ENNReal.ofReal (cdf μ p.1) ^ m₁ := by
        dsimp only [F₁, S₁, volPi₁]
        rw [lintegral_indicator hS₁m, lintegral_const_mul _ (by fun_prop),
          lintegral_monotone_simplex measurableSet_Iic hfm.ennreal_ofReal,
          ← ofReal_cdf_eq_setLIntegral hμ p.1]
      have hI₂ : ∫⁻ z₂, F₂ z₂ ∂volPi₂ = ENNReal.ofReal (cdf μ p.2 - cdf μ p.1) ^ m₂ := by
        dsimp only [F₂, S₂, volPi₂]
        rw [lintegral_indicator hS₂m, lintegral_const_mul _ (by fun_prop),
          lintegral_monotone_simplex measurableSet_Icc hfm.ennreal_ofReal,
          ← ofReal_cdf_sub_eq_setLIntegral_Icc hμ hp_le]
      have hI₃ : ∫⁻ z₃, F₃ z₃ ∂volPi₃ = ENNReal.ofReal (survivalFun μ p.2) ^ m₃ := by
        dsimp only [F₃, S₃, volPi₃]
        rw [lintegral_indicator hS₃m, lintegral_const_mul _ (by fun_prop),
          lintegral_monotone_simplex measurableSet_Ici hfm.ennreal_ofReal,
          ← ofReal_survivalFun_eq_setLIntegral_Ici hμ p.2]
      rw [hI₁, hI₂, hI₃, orderStatPairDensity_of_le hij hjd hp_le]
      dsimp only [C, m₁, m₂, m₃]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (cdf_nonneg μ p.1) _))
            (pow_nonneg (sub_nonneg.mpr (monotone_cdf μ hp_le)) _))
            (pow_nonneg (survivalFun_nonneg μ p.2) _)) (hf_nn p.1)),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (cdf_nonneg μ p.1) _))
            (pow_nonneg (sub_nonneg.mpr (monotone_cdf μ hp_le)) _))
            (pow_nonneg (survivalFun_nonneg μ p.2) _)),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (cdf_nonneg μ p.1) _))
            (pow_nonneg (sub_nonneg.mpr (monotone_cdf μ hp_le)) _)),
          ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (cdf_nonneg μ p.1) _)),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (cdf_nonneg μ p.1),
          ENNReal.ofReal_pow (sub_nonneg.mpr (monotone_cdf μ hp_le)),
          ENNReal.ofReal_pow (survivalFun_nonneg μ p.2)]
      ring
    · have hp_gt : p.2 < p.1 := lt_of_not_ge hp_le
      have hzero : ∀ z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ),
          (S ×ˢ (Set.univ : Set (((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)))).indicator
            (fun w ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm w))) (p, z) = 0 := by
        intro z
        have hmem : (p, z) ∈ S ×ˢ (Set.univ : Set _) := ⟨hpS, trivial⟩
        have hnm : ¬ Monotone (splitEquiv.symm (p, z)) :=
          fun hm ↦ hp_le ((hmono_iff p z).mp hm).1
        rw [Set.indicator_of_mem hmem, orderStatDensity_of_not_monotone hnm, ENNReal.ofReal_zero]
      simp_rw [hzero]
      rw [lintegral_zero, orderStatPairDensity_of_gt hp_gt, ENNReal.ofReal_zero]
  · have hzero : ∀ z : ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ),
        (S ×ˢ (Set.univ : Set (((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) × (Fin m₃ → ℝ)))).indicator
          (fun w ↦ ENNReal.ofReal (orderStatDensity d f (splitEquiv.symm w))) (p, z) = 0 := by
      intro z
      have hnmem : (p, z) ∉ S ×ˢ (Set.univ : Set _) := fun h ↦ hpS h.1
      rw [Set.indicator_of_notMem hnmem]
    simp_rw [hzero, Set.indicator_of_notMem hpS, lintegral_zero]

end ProbabilityTheory
