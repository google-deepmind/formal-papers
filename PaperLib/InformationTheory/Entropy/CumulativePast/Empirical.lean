module

public import PaperLib.InformationTheory.Entropy.CumulativePast.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Probability.StrongLaw
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Empirical Weighted Fractional Generalized Cumulative Past Entropy

Exact finite-sample order-statistic representation of weighted fractional generalized cumulative
past entropy (WFGCPE) for empirical measures (valid even with ties) and strong consistency on both
bounded supports `(0, b)` and the unbounded half-line `(0, ∞)` via Glivenko–Cantelli and the
strong law of large numbers.

## Main declarations

- `InformationTheory.weightedFracCumPastEntropy_empiricalCdfOfFintype_eq`:
  exact order-statistic sum representation for `n ≥ 1`.
- `InformationTheory.tendsto_weightedFracCumPastEntropy_empiricalCdf_ae_of_bounded`:
  almost-sure convergence on `(0, b)`.
- `InformationTheory.tendsto_weightedFracCumPastEntropy_empiricalCdf_ae`:
  almost-sure convergence on `(0, ∞)` under an `L^p` moment and tail integrability of `ψ`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace InformationTheory

section Empirical

/-- Exact finite-sample representation of `weightedFracCumPastEntropy` for the empirical measure
of `x : Fin n → ℝ` (`n ≥ 1`, `x ≥ 0`, `ENNReal.ofReal (x i) ≤ s`, `γ > 0`), valid even with ties
(since tied intervals `Set.Ioo (x_{(l-1)}) (x_{(l)})` are empty and contribute `0`). -/
theorem weightedFracCumPastEntropy_empiricalCdfOfFintype_eq {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i) {s : ℝ≥0∞} (hxs : ∀ i, ENNReal.ofReal (x i) ≤ s)
    {ψ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hψ_int : ∀ l (hl : l ∈ Finset.Ico 1 n), IntegrableOn ψ
      (Set.Ioo (x (Tuple.sort x ⟨l - 1, by have := Finset.mem_Ico.mp hl; omega⟩))
        (x (Tuple.sort x ⟨l, (Finset.mem_Ico.mp hl).2⟩)))) :
    weightedFracCumPastEntropy
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ψ γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ (Finset.Ico 1 n).attach,
          ((l.val : ℝ) / n) * (-Real.log ((l.val : ℝ) / n)) ^ γ *
            ∫ t in Set.Ioo
              (x (Tuple.sort x ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩))
              (x (Tuple.sort x ⟨l.val, (Finset.mem_Ico.mp l.property).2⟩)), ψ t := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [weightedFracCumPastEntropy_def]
  congr 1
  set sx : Fin n → ℝ := x ∘ Tuple.sort x
  have hsx_mono : Monotone sx := Tuple.monotone_sort x
  have hcdf_eq : ∀ t : ℝ,
      cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t =
        (n : ℝ)⁻¹ * (#{i : Fin n | x i ≤ t} : ℝ) := fun t ↦ by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin]
    congr 1
    simp [Set.indicator_apply]
  have hIoo_cdf : ∀ l : {l : ℕ // l ∈ Finset.Ico 1 n},
      ∀ t ∈ Set.Ioo (sx ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩)
        (sx ⟨l.val, (Finset.mem_Ico.mp l.property).2⟩),
      cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t = (l.val : ℝ) / n := by
    intro l t ht
    have hlt_n : l.val < n := (Finset.mem_Ico.mp l.property).2
    rw [hcdf_eq t, div_eq_inv_mul]
    congr 1
    have hcard_sort : #{j : Fin n | sx j ≤ t} = #{i : Fin n | x i ≤ t} :=
      Finset.card_equiv (Tuple.sort x) (by simp [sx])
    rw [← hcard_sort]
    have hfilter : Finset.univ.filter (fun j : Fin n ↦ sx j ≤ t) =
        Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < l.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hjt
        by_contra hge
        have hle : (⟨l.val, hlt_n⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (not_lt.mp hge)
        exact (ht.2.trans_le (hsx_mono hle)).not_ge hjt
      · intro hjl
        have hle : j ≤ (⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩ : Fin n) :=
          Fin.mk_le_mk.mpr (by omega)
        exact ((hsx_mono hle).trans_lt ht.1).le
    rw [hfilter]
    have hcard_lt : #{j : Fin n | (j : ℕ) < l.val} = l.val := by
      have himg : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < l.val)).image Fin.val =
          Finset.range l.val := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; exact ⟨⟨k, hk.trans hlt_n⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    rw [hcard_lt]
  set f : ℝ → ℝ := fun t ↦
    ψ t * cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t *
      (-Real.log (cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t)) ^ γ
  let I : {l : ℕ // l ∈ Finset.Ico 1 n} → Set ℝ := fun l ↦
    Set.Ioo (sx ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩)
      (sx ⟨l.val, (Finset.mem_Ico.mp l.property).2⟩)
  have hsub_s : ∀ l : {l : ℕ // l ∈ Finset.Ico 1 n}, I l ⊆ supportInterval s := by
    intro l t ht
    have hlt_n : l.val < n := (Finset.mem_Ico.mp l.property).2
    have h0_le : 0 ≤ sx ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩ :=
      hx0 (Tuple.sort x ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩)
    exact ⟨h0_le.trans_lt ht.1,
      ((ENNReal.ofReal_lt_ofReal_iff ((h0_le.trans_lt ht.1).trans ht.2)).mpr ht.2).trans_le
        (hxs (Tuple.sort x ⟨l.val, hlt_n⟩))⟩
  have hdisj :
      ((Finset.Ico 1 n).attach : Set {l : ℕ // l ∈ Finset.Ico 1 n}).PairwiseDisjoint I := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have hne_val : l₁.val ≠ l₂.val := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne_val with h12 | h21
    · have hle : (⟨l₁.val, (Finset.mem_Ico.mp l₁.property).2⟩ : Fin n) ≤
          ⟨l₂.val - 1, by have := Finset.mem_Ico.mp l₂.property; omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      exact (ht₁.2.trans_le (hsx_mono hle)).not_gt ht₂.1
    · have hle : (⟨l₂.val, (Finset.mem_Ico.mp l₂.property).2⟩ : Fin n) ≤
          ⟨l₁.val - 1, by have := Finset.mem_Ico.mp l₁.property; omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      exact (ht₂.2.trans_le (hsx_mono hle)).not_gt ht₁.1
  have hae : (supportInterval s).indicator f =ᵐ[volume]
      fun t ↦ ∑ l ∈ (Finset.Ico 1 n).attach, (I l).indicator f t := by
    have hfin_set : ((Finset.univ.image sx : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
    filter_upwards [hfin_set.countable.ae_notMem volume] with t ht_not
    have hnot_mem : ∀ j : Fin n, t ≠ sx j := fun j h ↦
      ht_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩))
    by_cases hmem_s : t ∈ supportInterval s
    · rw [Set.indicator_of_mem hmem_s]
      by_cases hlt0 : t < sx ⟨0, hn⟩
      · have hcdf0 : cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t = 0 := by
          rw [hcdf_eq]
          have hemp : Finset.univ.filter (fun i : Fin n ↦ x i ≤ t) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hle
            obtain ⟨j, rfl⟩ := (Tuple.sort x).surjective i
            exact (hlt0.trans_le (hsx_mono (Fin.zero_le j))).not_ge hle
          simp [hemp]
        have hf0 : f t = 0 := by dsimp only [f]; rw [hcdf0]; simp
        rw [hf0, eq_comm, Finset.sum_eq_zero]
        intro l _
        rw [Set.indicator_of_notMem]
        intro htl
        exact (hlt0.trans_le (hsx_mono (Fin.mk_le_mk.mpr (Nat.zero_le (l.val - 1))))).not_gt htl.1
      · have hgt0 : sx ⟨0, hn⟩ < t := lt_of_le_of_ne (not_lt.mp hlt0) (hnot_mem ⟨0, hn⟩).symm
        by_cases hge_last : sx ⟨n - 1, by omega⟩ ≤ t
        · have hcdf1 : cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t = 1 := by
            rw [hcdf_eq]
            have hall : Finset.univ.filter (fun i : Fin n ↦ x i ≤ t) = Finset.univ := by
              rw [Finset.filter_eq_self]
              intro i _
              obtain ⟨j, rfl⟩ := (Tuple.sort x).surjective i
              exact (hsx_mono (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt))).trans hge_last
            rw [hall, Finset.card_fin]
            exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
          have hf0 : f t = 0 := by dsimp only [f]; rw [hcdf1]; simp [Real.zero_rpow hγ.ne']
          rw [hf0, eq_comm, Finset.sum_eq_zero]
          intro l _
          rw [Set.indicator_of_notMem]
          intro htl
          have hlt_n := (Finset.mem_Ico.mp l.property).2
          exact ((hsx_mono (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hlt_n))).trans hge_last).not_gt
            htl.2
        · have hlt_last : t < sx ⟨n - 1, by omega⟩ := not_le.mp hge_last
          have hex : ∃ l₀ : {l : ℕ // l ∈ Finset.Ico 1 n}, t ∈ I l₀ := by
            have hne_s : (Finset.univ.filter fun j : Fin n ↦ t < sx j).Nonempty :=
              ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_last⟩⟩
            set j0 := (Finset.univ.filter fun j : Fin n ↦ t < sx j).min' hne_s
            have hj0_mem : t < sx j0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne_s)).2
            have hj0_pos : 0 < (j0 : ℕ) := by
              by_contra h0
              have hj0_eq : j0 = ⟨0, hn⟩ :=
                Fin.ext (by have := Nat.eq_zero_of_not_pos h0; exact this)
              rw [hj0_eq] at hj0_mem
              exact hgt0.not_gt hj0_mem
            have hj0_pred : sx ⟨(j0 : ℕ) - 1, by omega⟩ ≤ t := by
              by_contra hgt
              have hmem_pred : ⟨(j0 : ℕ) - 1, by omega⟩ ∈
                  Finset.univ.filter fun j : Fin n ↦ t < sx j :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩
              have hle_j0 : (j0 : ℕ) ≤ (j0 : ℕ) - 1 :=
                Fin.mk_le_mk.mp (Finset.min'_le _ _ hmem_pred)
              omega
            have hj0_pred_lt : sx ⟨(j0 : ℕ) - 1, by omega⟩ < t :=
              lt_of_le_of_ne hj0_pred (hnot_mem _).symm
            exact ⟨⟨j0, Finset.mem_Ico.mpr ⟨hj0_pos, j0.isLt⟩⟩, ⟨hj0_pred_lt, hj0_mem⟩⟩
          obtain ⟨l₀, htl₀⟩ := hex
          rw [eq_comm, Finset.sum_eq_single l₀]
          · exact Set.indicator_of_mem htl₀ _
          · intro l hl hne_l
            rw [Set.indicator_of_notMem]
            intro htl
            exact Set.disjoint_left.mp (hdisj hl (Finset.mem_attach _ _) hne_l) htl htl₀
          · intro hl₀'; exact absurd (Finset.mem_attach _ _) hl₀'
    · rw [Set.indicator_of_notMem hmem_s, eq_comm, Finset.sum_eq_zero]
      intro l _
      rw [Set.indicator_of_notMem]
      intro htl
      exact hmem_s (hsub_s l htl)
  have hint_I : ∀ l ∈ (Finset.Ico 1 n).attach, Integrable ((I l).indicator f) volume := fun l _ ↦ by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hcongr : Set.EqOn f
        (fun t ↦ ψ t * (((l.val : ℝ) / n) * (-Real.log ((l.val : ℝ) / n)) ^ γ)) (I l) := by
      intro t ht
      dsimp only [f]
      rw [hIoo_cdf l t ht, mul_assoc]
    have hint_l : IntegrableOn
        (fun t ↦ ψ t * (((l.val : ℝ) / n) * (-Real.log ((l.val : ℝ) / n)) ^ γ)) (I l) :=
      (hψ_int l.val l.property).mul_const _
    exact hint_l.congr_fun (fun t ht ↦ (hcongr ht).symm) measurableSet_Ioo
  have hsum_int : (∫ t, ∑ l ∈ (Finset.Ico 1 n).attach, (I l).indicator f t) =
      ∑ l ∈ (Finset.Ico 1 n).attach, ∫ t, (I l).indicator f t := by
    have hgen : ∀ s0 : Finset {l : ℕ // l ∈ Finset.Ico 1 n},
        (∀ l ∈ s0, Integrable ((I l).indicator f) volume) →
        (∫ t, ∑ l ∈ s0, (I l).indicator f t) = ∑ l ∈ s0, ∫ t, (I l).indicator f t := by
      intro s0
      induction s0 using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s0 ha ih =>
        intro hs0
        simp only [Finset.sum_insert ha]
        have hint_sum : Integrable (fun t ↦ ∑ l ∈ s0, (I l).indicator f t) volume := by
          have hs0' : ∀ l ∈ s0, Integrable ((I l).indicator f) volume :=
            fun l hl ↦ hs0 l (by simp [hl])
          clear ih hs0 ha
          induction s0 using Finset.induction_on with
          | empty => simp
          | @insert b s1 hb ih1 =>
            simp only [Finset.sum_insert hb]
            exact (hs0' b (by simp)).add (ih1 fun l hl ↦ hs0' l (by simp [hl]))
        rw [integral_add (hs0 a (by simp)) hint_sum, ih fun l hl ↦ hs0 l (by simp [hl])]
    exact hgen _ hint_I
  rw [← integral_indicator (measurableSet_supportInterval s), integral_congr_ae hae, hsum_int]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [I]
  rw [integral_indicator measurableSet_Ioo]
  have hcongr : ∫ t in Set.Ioo (sx ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩)
      (sx ⟨l.val, (Finset.mem_Ico.mp l.property).2⟩), f t =
      ∫ t in Set.Ioo (sx ⟨l.val - 1, by have := Finset.mem_Ico.mp l.property; omega⟩)
        (sx ⟨l.val, (Finset.mem_Ico.mp l.property).2⟩),
        ψ t * (((l.val : ℝ) / n) * (-Real.log ((l.val : ℝ) / n)) ^ γ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [f]
    rw [hIoo_cdf l t ht, mul_assoc]
  rw [hcongr, integral_mul_const, mul_comm]
  simp only [sx, Function.comp_apply]

/-- Strong consistency of empirical WFGCPE on a bounded support `(0, b)` under pairwise
independence. -/
theorem tendsto_weightedFracCumPastEntropy_empiricalCdf_ae_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 b)) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ weightedFracCumPastEntropy
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ψ γ
        (ENNReal.ofReal b))
      atTop (𝓝 (weightedFracCumPastEntropy μ ψ γ (ENNReal.ofReal b))) := by
  set φ : ℝ → ℝ := fun u ↦ u * (-Real.log u) ^ γ
  have hcont_φ : ContinuousOn φ (Set.Icc 0 1) := continuousOn_mul_neg_log_rpow hγ
  filter_upwards [tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX hmap hindep] with ω hGC
  simp_rw [weightedFracCumPastEntropy_def, supportInterval_ofReal_of_pos hb]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (γ / Real.exp 1) ^ γ * |ψ x|) ?_ ?_ (hψ.norm.const_mul _) ?_
  · exact Eventually.of_forall fun n ↦
      (hψ.aestronglyMeasurable.mul
        ((monotone_cdf _).measurable.aestronglyMeasurable)).mul
        ((((monotone_cdf _).measurable.log.neg).pow_const γ).aestronglyMeasurable)
  · refine Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_
    set Fn := cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x
    have hnn : 0 ≤ φ Fn := mul_nonneg (cdf_nonneg _ x) (Real.rpow_nonneg (neg_log_cdf_nonneg _ x) γ)
    rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left
      (mul_neg_log_rpow_le_const (cdf_nonneg _ x) (cdf_le_one _ x) hγ) (abs_nonneg _)).trans_eq
      (mul_comm _ _)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ ?_
    have hle_sSup : ∀ n : ℕ, |empiricalCdf (fun i ↦ X i ω) n x - cdf μ x| ≤
        sSup (Set.range fun t : ℝ ↦ |empiricalCdf (fun i ↦ X i ω) n t - cdf μ t|) := fun n ↦
      le_csSup ⟨1, by
        rintro _ ⟨t, rfl⟩
        rw [empiricalCdf_def]
        set Fn : Measure ℝ := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ)
        exact abs_sub_le_iff.mpr
          ⟨by linarith [cdf_le_one Fn t, cdf_nonneg μ t],
           by linarith [cdf_le_one μ t, cdf_nonneg Fn t]⟩⟩ ⟨x, rfl⟩
    have hcdf_lim : Tendsto
        (fun n ↦ cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)
        atTop (𝓝 (cdf μ x)) := by
      have h0 : Tendsto (fun n ↦ |empiricalCdf (fun i ↦ X i ω) n x - cdf μ x|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) hle_sSup hGC
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [empiricalCdf_def] using h0)
    have hφ_lim : Tendsto
        (fun n ↦ φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x))
        atTop (𝓝 (φ (cdf μ x))) :=
      (hcont_φ (cdf μ x) ⟨cdf_nonneg μ x, cdf_le_one μ x⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcdf_lim
          (Eventually.of_forall fun n ↦ ⟨cdf_nonneg _ x, cdf_le_one _ x⟩))
    simpa only [mul_assoc, φ] using tendsto_const_nhds.mul hφ_lim

/-- Strong consistency of empirical WFGCPE on the unbounded half-line `(0, ∞)` under pairwise
independence, `L^p(μ)` moment (`p > 0`), and weighted tail integrability of `ψ`. -/
theorem tendsto_weightedFracCumPastEntropy_empiricalCdf_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {ψ : ℝ → ℝ} {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hLp : MemLp (X 0) (ENNReal.ofReal p) P)
    (hψ01 : IntegrableOn ψ (Set.Ioo 0 1))
    (hψ1 : IntegrableOn (fun x ↦ ψ x * x ^ (-p * γ)) (Set.Ioi 1)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ weightedFracCumPastEntropy
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ψ γ ⊤)
      atTop (𝓝 (weightedFracCumPastEntropy μ ψ γ ⊤)) := by
  set φ : ℝ → ℝ := fun u ↦ u * (-Real.log u) ^ γ
  have hcont_φ : ContinuousOn φ (Set.Icc 0 1) := continuousOn_mul_neg_log_rpow hγ
  let Y : ℕ → Ω → ℝ := fun i ω ↦ |X i ω| ^ p
  have hintY0 : Integrable (Y 0) P := by
    have hnorm := hLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    simpa [Y, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hnorm
  have hm_abs : Measurable (fun x : ℝ ↦ |x| ^ p) := continuous_abs.measurable.pow_const p
  have hindY : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
    fun i j hij ↦ (hindep hij).comp hm_abs hm_abs
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    { aemeasurable_fst := (hm_abs.comp (hX i)).aemeasurable
      aemeasurable_snd := (hm_abs.comp (hX 0)).aemeasurable
      map_eq := by
        change Measure.map ((fun x : ℝ ↦ |x| ^ p) ∘ X i) P =
          Measure.map ((fun x : ℝ ↦ |x| ^ p) ∘ X 0) P
        rw [← Measure.map_map hm_abs (hX i), ← Measure.map_map hm_abs (hX 0), hmap i, hmap 0] }
  have hsl := strong_law_ae Y hintY0 hindY hidentY
  have hμ_abs : Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
    rw [← hmap 0]
    exact (integrable_map_measure hm_abs.aestronglyMeasurable
      (hX 0).aemeasurable).mpr hintY0
  have hψ1_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 1)) := by
    have hmul : (fun x : ℝ ↦ (ψ x * x ^ (-p * γ)) * x ^ (p * γ)) =ᵐ[volume.restrict (Set.Ioi 1)]
        ψ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := by linarith
      rw [mul_assoc, ← Real.rpow_add hx0, show -p * γ + p * γ = 0 by ring,
        Real.rpow_zero, mul_one]
    exact (hψ1.aestronglyMeasurable.mul
      ((Real.continuous_rpow_const
        (by positivity : 0 ≤ p * γ)).measurable.aestronglyMeasurable)).congr
      hmul
  set M_γ : ℝ := (max 2 (2 * γ / Real.exp 1)) ^ γ
  have hM_nn : 0 ≤ M_γ := by positivity
  have hdom_split : ∀ (η : Measure ℝ) {K : ℝ} (hK : 0 ≤ K)
      (hm : ∀ x > (1 : ℝ), 1 - cdf η x ≤ K * x ^ (-p)),
      IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ioi 0) := fun η K hK hm ↦ by
    have hint01 : IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ioo 0 1) := by
      refine (hψ01.norm.const_mul ((γ / Real.exp 1) ^ γ)).mono
        (hψ01.aestronglyMeasurable.mul ((monotone_cdf η).measurable.mul
          (((monotone_cdf η).measurable.log.neg).pow_const γ)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      have hnn : 0 ≤ φ (cdf η x) :=
        mul_nonneg (cdf_nonneg η x) (Real.rpow_nonneg (neg_log_cdf_nonneg η x) γ)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
        abs_of_nonneg (by positivity : 0 ≤ (γ / Real.exp 1) ^ γ), abs_abs]
      rw [mul_comm _ (|ψ x|)]
      exact mul_le_mul_of_nonneg_left
        (mul_neg_log_rpow_le_const (cdf_nonneg η x) (cdf_le_one η x) hγ) (abs_nonneg _)
    have hint1 : IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ioi 1) := by
      refine (hψ1.norm.const_mul (M_γ * K ^ γ)).mono
        (hψ1_meas.mul ((monotone_cdf η).measurable.mul
          (((monotone_cdf η).measurable.log.neg).pow_const γ)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := by linarith
      have hnn : 0 ≤ φ (cdf η x) :=
        mul_nonneg (cdf_nonneg η x) (Real.rpow_nonneg (neg_log_cdf_nonneg η x) γ)
      have hφ_bd : φ (cdf η x) ≤ M_γ * (K ^ γ * x ^ (-p * γ)) := by
        calc φ (cdf η x) ≤ M_γ * (1 - cdf η x) ^ γ :=
              mul_neg_log_rpow_le_one_sub_rpow (cdf_nonneg η x) (cdf_le_one η x) hγ
          _ ≤ M_γ * (K * x ^ (-p)) ^ γ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr (cdf_le_one η x))
                (hm x hx) hγ.le) hM_nn
          _ = M_γ * (K ^ γ * x ^ (-p * γ)) := by
              rw [Real.mul_rpow hK (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hM_nn,
        abs_of_nonneg (Real.rpow_nonneg hK γ), abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_abs]
      calc |ψ x| * φ (cdf η x) ≤ |ψ x| * (M_γ * (K ^ γ * x ^ (-p * γ))) :=
            mul_le_mul_of_nonneg_left hφ_bd (abs_nonneg _)
        _ = M_γ * K ^ γ * (|ψ x| * x ^ (-p * γ)) := by ring
    have hint_ici : IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ici 1) :=
      hint1.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Set.Ioo_union_Ici_eq_Ioi zero_lt_one]
    exact hint01.union hint_ici
  filter_upwards [tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX hmap hindep, hsl] with ω hGC hSL
  have hSL_succ : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |X i ω| ^ p)
      atTop (𝓝 (∫ ω', Y 0 ω' ∂P)) := by
    have hcomp := hSL.comp (tendsto_add_atTop_nat 1)
    convert hcomp using 2 with n
    push_cast
    simp [Y, smul_eq_mul]
  obtain ⟨C, hC⟩ := hSL_succ.bddAbove_range
  have hC_nn : 0 ≤ C := (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) p)).trans (hC ⟨0, rfl⟩)
  have hmarkov_emp : ∀ n : ℕ, ∀ x > (1 : ℝ),
      1 - cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x ≤
        C * x ^ (-p) := fun n x hx ↦ by
    have hx_pos : 0 < x := by linarith
    rw [← survivalFun_def, survivalFun_eq_measureReal_Ioi, measureReal_def,
      TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Ioi]
    have hsum_le : ∑ i ∈ Finset.range (n + 1), (Set.Ioi x).indicator (1 : ℝ → ℝ) (X i ω) ≤
        ∑ i ∈ Finset.range (n + 1), |X i ω| ^ p * x ^ (-p) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hxi : x < X i ω
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hxi), Pi.one_apply]
        have hxp : x ^ p ≤ |X i ω| ^ p :=
          Real.rpow_le_rpow hx_pos.le (hxi.le.trans (le_abs_self _)) hp.le
        rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos hx_pos p)).mpr hxp
      · simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hxi)]
        exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hx_pos.le _)
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1),
            (Set.Ioi x).indicator (1 : ℝ → ℝ) (X i ω)
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |X i ω| ^ p * x ^ (-p) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |X i ω| ^ p) * x ^ (-p) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ C * x ^ (-p) :=
            mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (Real.rpow_nonneg hx_pos.le _)
  have hmarkov_μ : ∀ x > (1 : ℝ), 1 - cdf μ x ≤ (∫ y : ℝ, |y| ^ p ∂μ) * x ^ (-p) := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have hreal : 1 - cdf μ x = μ.real (Set.Ioi x) :=
      (Measure.measureReal_Ioi_eq_one_sub_cdf μ x).symm
    rw [hreal, ← integral_indicator_one measurableSet_Ioi]
    calc ∫ y : ℝ, (Set.Ioi x).indicator (1 : ℝ → ℝ) y ∂μ
        ≤ ∫ y : ℝ, |y| ^ p * x ^ (-p) ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ by
              by_cases h : x < y <;> simp [h]) (hμ_abs.mul_const _) (ae_of_all _ fun y ↦ ?_)
            by_cases hy : x < y
            · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Pi.one_apply]
              rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
              exact (one_le_div (Real.rpow_pos_of_pos hx_pos p)).mpr
                (Real.rpow_le_rpow hx_pos.le (hy.le.trans (le_abs_self _)) hp.le)
            · simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hy)]
              exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hx_pos.le _)
      _ = (∫ y : ℝ, |y| ^ p ∂μ) * x ^ (-p) := integral_mul_const _ _
  have hμ_int_pos : 0 ≤ ∫ y : ℝ, |y| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hint_μ_all : IntegrableOn (fun x ↦ ψ x * φ (cdf μ x)) (Set.Ioi 0) :=
    hdom_split μ hμ_int_pos hmarkov_μ
  have hsplit_eq : ∀ (η : Measure ℝ),
      IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ioi 0) →
      ∫ x in Set.Ioi (0 : ℝ), ψ x * φ (cdf η x) =
        (∫ x in Set.Ioo (0 : ℝ) 1, ψ x * φ (cdf η x)) +
          ∫ x in Set.Ioi (1 : ℝ), ψ x * φ (cdf η x) := fun η hη ↦ by
    have h01 : IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ioo 0 1) :=
      hη.mono_set (Set.Ioo_subset_Ioi_self)
    have hici : IntegrableOn (fun x ↦ ψ x * φ (cdf η x)) (Set.Ici 1) :=
      hη.mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one)
    rw [← Set.Ioo_union_Ici_eq_Ioi zero_lt_one,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ (hx1 : _ ∈ Set.Ioo 0 1) (hx2 : _ ∈ Set.Ici 1) ↦
          not_lt.mpr hx2 hx1.2)
        measurableSet_Ici h01 hici,
      setIntegral_congr_set Ioi_ae_eq_Ici]
  have hpt : ∀ x : ℝ, Tendsto
      (fun n ↦ ψ x * φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x))
      atTop (𝓝 (ψ x * φ (cdf μ x))) := fun x ↦ by
    have hle_sSup : ∀ n : ℕ, |empiricalCdf (fun i ↦ X i ω) n x - cdf μ x| ≤
        sSup (Set.range fun t : ℝ ↦ |empiricalCdf (fun i ↦ X i ω) n t - cdf μ t|) := fun n ↦
      le_csSup ⟨1, by
        rintro _ ⟨t, rfl⟩
        rw [empiricalCdf_def]
        set Fn : Measure ℝ := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ)
        exact abs_sub_le_iff.mpr
          ⟨by linarith [cdf_le_one Fn t, cdf_nonneg μ t],
           by linarith [cdf_le_one μ t, cdf_nonneg Fn t]⟩⟩ ⟨x, rfl⟩
    have hcdf_lim : Tendsto
        (fun n ↦ cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)
        atTop (𝓝 (cdf μ x)) := by
      have h0 : Tendsto (fun n ↦ |empiricalCdf (fun i ↦ X i ω) n x - cdf μ x|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) hle_sSup hGC
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [empiricalCdf_def] using h0)
    have hφ_lim : Tendsto
        (fun n ↦ φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x))
        atTop (𝓝 (φ (cdf μ x))) :=
      (hcont_φ (cdf μ x) ⟨cdf_nonneg μ x, cdf_le_one μ x⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcdf_lim
          (Eventually.of_forall fun n ↦ ⟨cdf_nonneg _ x, cdf_le_one _ x⟩))
    exact tendsto_const_nhds.mul hφ_lim
  have ht01 : Tendsto (fun n ↦
      ∫ x in Set.Ioo (0 : ℝ) 1, ψ x *
        φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x))
      atTop (𝓝 (∫ x in Set.Ioo (0 : ℝ) 1, ψ x * φ (cdf μ x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ (γ / Real.exp 1) ^ γ * |ψ x|) ?_ ?_ (hψ01.norm.const_mul _)
      (ae_of_all _ fun x ↦ hpt x)
    · exact Eventually.of_forall fun n ↦
        hψ01.aestronglyMeasurable.mul ((monotone_cdf _).measurable.mul
          (((monotone_cdf _).measurable.log.neg).pow_const γ)).aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_
      have hnn :
          0 ≤ φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x) :=
        mul_nonneg (cdf_nonneg _ x) (Real.rpow_nonneg (neg_log_cdf_nonneg _ x) γ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left
        (mul_neg_log_rpow_le_const (cdf_nonneg _ x) (cdf_le_one _ x) hγ) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
  have ht1 : Tendsto (fun n ↦
      ∫ x in Set.Ioi (1 : ℝ), ψ x *
        φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x))
      atTop (𝓝 (∫ x in Set.Ioi (1 : ℝ), ψ x * φ (cdf μ x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ M_γ * C ^ γ * |ψ x * x ^ (-p * γ)|) ?_ ?_ (hψ1.norm.const_mul _)
      (ae_of_all _ fun x ↦ hpt x)
    · exact Eventually.of_forall fun n ↦
        hψ1_meas.mul ((monotone_cdf _).measurable.mul
          (((monotone_cdf _).measurable.log.neg).pow_const γ)).aestronglyMeasurable
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := by linarith
      set Fn := cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x
      have hnn : 0 ≤ φ Fn :=
        mul_nonneg (cdf_nonneg _ x) (Real.rpow_nonneg (neg_log_cdf_nonneg _ x) γ)
      have hφ_bd : φ Fn ≤ M_γ * (C ^ γ * x ^ (-p * γ)) := by
        calc φ Fn ≤ M_γ * (1 - Fn) ^ γ :=
              mul_neg_log_rpow_le_one_sub_rpow (cdf_nonneg _ x) (cdf_le_one _ x) hγ
          _ ≤ M_γ * (C * x ^ (-p)) ^ γ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr (cdf_le_one _ x))
                (hmarkov_emp n x hx) hγ.le) hM_nn
          _ = M_γ * (C ^ γ * x ^ (-p * γ)) := by
              rw [Real.mul_rpow hC_nn (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc |ψ x| * φ Fn ≤ |ψ x| * (M_γ * (C ^ γ * x ^ (-p * γ))) :=
            mul_le_mul_of_nonneg_left hφ_bd (abs_nonneg _)
        _ = M_γ * C ^ γ * (|ψ x| * x ^ (-p * γ)) := by ring
  simp_rw [weightedFracCumPastEntropy_def, supportInterval_top]
  have hsum_lim : Tendsto (fun n ↦
      (∫ x in Set.Ioo (0 : ℝ) 1, ψ x *
        φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)) +
      (∫ x in Set.Ioi (1 : ℝ), ψ x *
        φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)))
      atTop (𝓝 ((∫ x in Set.Ioo (0 : ℝ) 1, ψ x * φ (cdf μ x)) +
        (∫ x in Set.Ioi (1 : ℝ), ψ x * φ (cdf μ x)))) := ht01.add ht1
  have hcongr_n : ∀ n : ℕ,
      (∫ x in Set.Ioo (0 : ℝ) 1, ψ x *
        φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)) +
      (∫ x in Set.Ioi (1 : ℝ), ψ x *
        φ (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)) =
      ∫ x in Set.Ioi (0 : ℝ), ψ x *
        cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x *
          (-Real.log (cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) x)) ^
            γ := fun n ↦ by
    have hint_n := hdom_split (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ)
      hC_nn (hmarkov_emp n)
    rw [← hsplit_eq _ hint_n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [φ, mul_assoc]
  have hlim_eq : (∫ x in Set.Ioo (0 : ℝ) 1, ψ x * φ (cdf μ x)) +
      (∫ x in Set.Ioi (1 : ℝ), ψ x * φ (cdf μ x)) =
      ∫ x in Set.Ioi (0 : ℝ), ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ := by
    rw [← hsplit_eq _ hint_μ_all]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [φ, mul_assoc]
  rw [hlim_eq] at hsum_lim
  simp_rw [hcongr_n] at hsum_lim
  exact tendsto_const_nhds.mul hsum_lim

end Empirical

end InformationTheory
