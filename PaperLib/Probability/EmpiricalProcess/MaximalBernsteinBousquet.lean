module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MartingaleBernstein
import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.FunctionalLimit.MaximalInequality
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Maximal Bernstein and Bousquet Concentration Inequalities

Maximal finite-horizon concentration bounds for sums of independent centered bounded random
variables and suprema over countable classes of bounded centered functions under standard Lean
axioms:

1. **Maximal Bernstein inequality**
   (`ProbabilityTheory.iIndepFun.measureReal_exists_le_abs_sum_range_gt_le_bernstein`) via the
   natural block filtration and the martingale Bernstein inequality.
2. **Maximal Bousquet / Talagrand inequality**
   (`ProbabilityTheory.measureReal_exists_le_iSup_abs_sum_gt_le_bousquet`) via Ottaviani–Skorokhod
   symmetrization and Bousquet's finite-class concentration inequality.
3. **Nontrivial joint witness**
   (`ProbabilityTheory.exists_nontrivial_maximal_bernstein_and_bousquet_witness`) across every
   type universe `Type u`.

## Main declarations

- `ProbabilityTheory.iIndepFun.measureReal_exists_le_abs_sum_range_gt_le_bernstein`
- `ProbabilityTheory.measureReal_exists_le_iSup_abs_sum_gt_le_bousquet`
- `ProbabilityTheory.exists_nontrivial_maximal_bernstein_and_bousquet_witness`

## References

* Cheikh Tidiane Seck, Salha Mamane, *Strong uniform convergence rates of the linear wavelet
  estimator of a multivariate copula density*, arXiv:2303.05627 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Maximal Bernstein Inequality for Independent Centered Random Variables -/

/-- **Maximal Bernstein inequality** for mutually independent centered real random variables:
if `|X k| ≤ J` a.e. (`k < R`), `∑ k < R, ∫ (X k)^2 ∂μ ≤ V` (`0 < V`), and `0 ≤ e`, then
`μ.real {ω | ∃ k ≤ R, e < |∑ i ∈ Finset.range k, X i ω|} ≤ 2 * exp (-e^2 / (2 * (V + J*e/3)))`.
-/
theorem iIndepFun.measureReal_exists_le_abs_sum_range_gt_le_bernstein
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {R : ℕ} (h_indep : iIndepFun X μ)
    (hX_meas : ∀ k < R, Measurable (X k))
    (hmean : ∀ k < R, ∫ ω, X k ω ∂μ = 0)
    {J V e : ℝ} (hJ0 : 0 ≤ J) (hV : 0 < V) (he : 0 ≤ e)
    (hJ : ∀ k < R, ∀ᵐ ω ∂μ, |X k ω| ≤ J)
    (hsumV : ∑ k ∈ Finset.range R, ∫ ω, X k ω ^ 2 ∂μ ≤ V) :
    μ.real {ω | ∃ k ≤ R, e < |∑ i ∈ Finset.range k, X i ω|} ≤
      2 * Real.exp (-e ^ 2 / (2 * (V + J * e / 3))) := by
  let g : ℕ → ℝ → ℝ := fun k ↦ if k < R then id else 0
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp only [g]; split_ifs; exacts [measurable_id, measurable_const]
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g k (X k ω)
  have hY_indep : iIndepFun Y μ := h_indep.comp g hg_meas
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ by
    dsimp only [Y, g]; split_ifs with hk; exacts [hX_meas k hk, measurable_const]
  have hY_lt : ∀ k < R, Y k = X k := fun k hk ↦ by ext ω; simp [Y, g, hk]
  have hY_ge : ∀ k, R ≤ k → Y k = 0 := fun k hk ↦ by ext ω; simp [Y, g, Nat.not_lt.mpr hk]
  have hY_int : ∀ k, Integrable (Y k) μ := fun k ↦ by
    by_cases hk : k < R
    · rw [hY_lt k hk]
      exact Integrable.of_bound (hX_meas k hk).aestronglyMeasurable J
        (by filter_upwards [hJ k hk] with ω hω; simpa [Real.norm_eq_abs] using hω)
    · rw [hY_ge k (Nat.not_lt.mp hk)]; exact integrable_zero _ _ _
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    by_cases hk : k < R
    · rw [hY_lt k hk]; exact hmean k hk
    · rw [hY_ge k (Nat.not_lt.mp hk)]; simp
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k ↦ TauCeti.Probability.blockSigma Y {i | i < k},
      fun _ _ h ↦ TauCeti.Probability.blockSigma_mono fun _ hi ↦ lt_of_lt_of_le hi h,
      fun k ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ hY_meas i⟩
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
  have hM_sm : StronglyAdapted ℱ M := fun k ↦ (Finset.measurable_sum (Finset.range k) fun i hi ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := Y) (S := {j | j < k})
      (Finset.mem_range.mp hi)).stronglyMeasurable
  have hM_int : ∀ k, Integrable (M k) μ := fun k ↦
    integrable_finsetSum (Finset.range k) fun i _ ↦ hY_int i
  have hindep_Yk : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) μ := fun k ↦ by
    have hdisj : Disjoint ({k} : Set ℕ) {i | i < k} :=
      Set.disjoint_singleton_left.mpr (lt_irrefl k)
    have hle :
        MeasurableSpace.comap (Y k) inferInstance ≤ TauCeti.Probability.blockSigma Y {k} :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Y) (S := {k})
        (Set.mem_singleton k)).comap_le
    exact indep_of_indep_of_le_left
      (TauCeti.Probability.indep_blockSigma_of_disjoint hY_indep hY_meas hdisj) hle
  have hM : Martingale M ℱ μ := by
    refine martingale_nat hM_sm hM_int fun k ↦ ?_
    have hsucc : M (k + 1) = M k + Y k := by ext ω; simp [M, Finset.sum_range_succ]
    have hcond_M : μ[M k | ℱ k] =ᵐ[μ] M k :=
      (condExp_of_stronglyMeasurable (ℱ.le k) (hM_sm k) (hM_int k)).eventuallyEq
    have hcond_Y : μ[Y k | ℱ k] =ᵐ[μ] 0 := by
      have hce := condExp_indep_eq (hY_meas k).comap_le (ℱ.le k)
        (Measurable.of_comap_le le_rfl).stronglyMeasurable (hindep_Yk k)
      filter_upwards [hce] with ω hω; simpa [hY_mean k] using hω
    filter_upwards [condExp_add (hM_int k) (hY_int k) (ℱ k), hcond_M, hcond_Y]
      with ω hadd h1 h2
    rw [hsucc, hadd, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]
  let v : ℕ → Ω → ℝ := fun k _ ↦ ∫ ω', Y k ω' ^ 2 ∂μ
  have hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ v k ω := fun k _ ↦ by
    have hdiff : (fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2) = fun ω' ↦ Y k ω' ^ 2 := by
      ext ω'; simp [M, Finset.sum_range_succ]
    have hce := condExp_indep_eq (hY_meas k).comap_le (ℱ.le k)
      ((Measurable.of_comap_le le_rfl).pow_const 2).stronglyMeasurable (hindep_Yk k)
    rw [hdiff]; filter_upwards [hce] with ω hω; exact hω.le
  have hM_J : ∀ k < R, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ J := fun k hk ↦ by
    have hdiff : ∀ ω, M (k + 1) ω - M k ω = X k ω := fun ω ↦ by
      simp [M, Finset.sum_range_succ, hY_lt k hk]
    simp_rw [hdiff]; exact hJ k hk
  have hsumV_v : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V :=
    Eventually.of_forall fun _ ↦ (Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [v]; simp_rw [hY_lt k (Finset.mem_range.mp hk)]).trans_le hsumV
  have hbern := hM.measureReal_exists_le_abs_sub_zero_gt_le_bernstein hJ0 hV he hM_J
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hv_le hsumV_v
  rwa [show {ω | ∃ k ≤ R, e < |∑ i ∈ Finset.range k, X i ω|} =
      {ω | ∃ k ≤ R, e < |M k ω - M 0 ω|} from by
    ext ω; refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [show ∑ i ∈ Finset.range k, X i ω = M k ω - M 0 ω by
      rw [show M 0 ω = 0 by simp [M], sub_zero]
      exact Finset.sum_congr rfl fun i hi ↦
        (congr_fun (hY_lt i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)) ω).symm]]

/-! ### 2. Maximal Bousquet / Talagrand Inequality -/

private lemma iIndepFun_extend_const {Ω S G : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace G] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (h_indep : iIndepFun X μ)
    (g : Fin n → S → G) (hg : ∀ i, Measurable (g i)) (c : G) :
    iIndepFun (fun m ω ↦ if hm : m < n then g ⟨m, hm⟩ (X ⟨m, hm⟩ ω) else c) μ := by
  classical
  let Y : ℕ → Ω → G := fun m ω ↦ if hm : m < n then g ⟨m, hm⟩ (X ⟨m, hm⟩ ω) else c
  change iIndepFun Y μ; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  let T_lt : Finset ℕ := T.filter (· < n)
  let T_ge : Finset ℕ := T.filter (n ≤ ·)
  by_cases h_out : ∃ m ∈ T_ge, c ∉ sets m
  · obtain ⟨m₀, hm₀_mem, hm₀_not⟩ := h_out
    have hm₀_T : m₀ ∈ T := (Finset.mem_filter.mp hm₀_mem).1
    have hpre : Y m₀ ⁻¹' sets m₀ = ∅ := by
      ext ω; simp [Y, Nat.not_lt.mpr (Finset.mem_filter.mp hm₀_mem).2, hm₀_not]
    have hnull : μ (⋂ i ∈ T, Y i ⁻¹' sets i) = 0 :=
      measure_mono_null (Set.iInter₂_subset m₀ hm₀_T) (by rw [hpre, measure_empty])
    rw [hnull, Finset.prod_eq_zero hm₀_T (by rw [hpre, measure_empty])]
  · push Not at h_out
    let T' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val ∈ T_lt
    let sets' : Fin n → Set S := fun i ↦ if i.val ∈ T_lt then g i ⁻¹' sets i.val else Set.univ
    have hsets' : ∀ i ∈ T', MeasurableSet (sets' i) := fun i hi ↦ by
      have hi_lt : i.val ∈ T_lt := (Finset.mem_filter.mp hi).2
      simp only [sets', hi_lt, ↓reduceIte]
      exact (hsets i.val (Finset.mem_filter.mp hi_lt).1).preimage (hg i)
    have hinter : (⋂ m ∈ T, Y m ⁻¹' sets m) = ⋂ i ∈ T', X i ⁻¹' sets' i := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h i hi ↦ ?_, fun h m hm ↦ ?_⟩
      · have hi_lt : i.val ∈ T_lt := (Finset.mem_filter.mp hi).2
        simp only [sets', hi_lt, ↓reduceIte, Set.mem_preimage]
        simpa [Y, i.isLt] using h i.val (Finset.mem_filter.mp hi_lt).1
      · by_cases hmn : m < n
        · have hm_lt : m ∈ T_lt := Finset.mem_filter.mpr ⟨hm, hmn⟩
          simpa [Y, hmn, sets', hm_lt] using
            h ⟨m, hmn⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩)
        · simp [Y, hmn, h_out m (Finset.mem_filter.mpr ⟨hm, Nat.not_lt.mp hmn⟩)]
    have hprod : (∏ m ∈ T, μ (Y m ⁻¹' sets m)) = ∏ i ∈ T', μ (X i ⁻¹' sets' i) := by
      have hsub : ∏ m ∈ T_lt, μ (Y m ⁻¹' sets m) = ∏ m ∈ T, μ (Y m ⁻¹' sets m) :=
        Finset.prod_subset (Finset.filter_subset (· < n) T) fun m hm hm' ↦ by
          have hge : n ≤ m := Nat.not_lt.mp fun hlt ↦ hm' (Finset.mem_filter.mpr ⟨hm, hlt⟩)
          have hpre : Y m ⁻¹' sets m = Set.univ := by
            ext ω; simp [Y, Nat.not_lt.mpr hge, h_out m (Finset.mem_filter.mpr ⟨hm, hge⟩)]
          rw [hpre, measure_univ]
      rw [← hsub]
      exact Finset.prod_bij (fun m hm ↦ (⟨m, (Finset.mem_filter.mp hm).2⟩ : Fin n))
        (fun _ hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
        (fun m hm ↦ by congr 1; ext ω; simp [Y, (Finset.mem_filter.mp hm).2, sets', hm])
    rw [hinter, hprod]; exact h_indep.measure_inter_preimage_eq_mul T' hsets'

private lemma finset_sup'_eq_ciSup {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) (g : ι → ℝ) :
    J.sup' hJ g = ⨆ j : ↥J, g j.val := by
  let _ : Nonempty ↥J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  exact le_antisymm
    (Finset.sup'_le hJ g fun j hj ↦
      le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : ↥J ↦ g x.val)) (⟨j, hj⟩ : ↥J))
    (ciSup_le fun j ↦ Finset.le_sup' g j.property)

private lemma pi_norm_eq_iSup_abs {ι : Type*} (J : Finset ι) (hJ : J.Nonempty) (v : ↥J → ℝ) :
    ‖v‖ = ⨆ j : ↥J, |v j| := by
  let _ : Nonempty ↥J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)).mpr
    fun j ↦ by
      rw [Real.norm_eq_abs]
      exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j' : ↥J ↦ |v j'|)) j)
    (ciSup_le fun j ↦ norm_le_pi_norm v j)

private lemma integral_tail_norm_le_total_norm {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (J : Finset ι) {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) (k : ℕ) :
    let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val
    ∫ ω, ‖fun j : ↥J ↦ ∑ i ∈ S₂, f j.val (X i ω)‖ ∂μ ≤
      ∫ ω, ‖fun j : ↥J ↦ ∑ i : Fin n, f j.val (X i ω)‖ ∂μ := by
  classical
  intro S₂
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  let G := ↥J → ℝ
  let H : Ω → G := fun ω j ↦ ∑ i ∈ S₁, f j.val (X i ω)
  let T : Ω → G := fun ω j ↦ ∑ i ∈ S₂, f j.val (X i ω)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hsum_split : ∀ ω, H ω + T ω = fun j : ↥J ↦ ∑ i : Fin n, f j.val (X i ω) := fun ω ↦ by
    ext j; rw [Pi.add_apply, ← Finset.sum_union hdisj,
      show S₁ ∪ S₂ = Finset.univ from by ext i; simp [S₁, S₂, lt_or_ge (i : ℕ) k]]
  simp_rw [← hsum_split]
  let φ₁ : (↥S₁ → S) → G := fun u j ↦ ∑ i : ↥S₁, f j.val (u i)
  let φ₂ : (↥S₂ → S) → G := fun u j ↦ ∑ i : ↥S₂, f j.val (u i)
  have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum _ fun i _ ↦ (hf j.val).comp (measurable_pi_apply i)
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum _ fun i _ ↦ (hf j.val).comp (measurable_pi_apply i)
  have hH_eq : H = φ₁ ∘ fun ω (i : ↥S₁) ↦ X i.val ω := by
    ext ω j; exact (Finset.sum_attach S₁ (fun i ↦ f j.val (X i ω))).symm
  have hT_eq : T = φ₂ ∘ fun ω (i : ↥S₂) ↦ X i.val ω := by
    ext ω j; exact (Finset.sum_attach S₂ (fun i ↦ f j.val (X i ω))).symm
  have hindep_HT : IndepFun H T μ := by
    rw [hH_eq, hT_eq]; exact (h_indep.indepFun_finset S₁ S₂ hdisj hX).comp hφ₁ hφ₂
  have hH_meas : Measurable H := hH_eq ▸ hφ₁.comp (measurable_pi_iff.mpr fun i ↦ hX i.val)
  have hT_meas : Measurable T := hT_eq ▸ hφ₂.comp (measurable_pi_iff.mpr fun i ↦ hX i.val)
  have h_bdd : ∀ (S₀ : Finset (Fin n)) (ω : Ω) (j : ↥J),
      |∑ i ∈ S₀, f j.val (X i ω)| ≤ (n : ℝ) * a := fun S₀ ω j ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hbound j.val _).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          exact_mod_cast S₀.card_le_univ.trans_eq (Fintype.card_fin n)))
  have hH_int : Integrable H μ := Integrable.of_bound hH_meas.aestronglyMeasurable ((n : ℝ) * a)
    (ae_of_all _ fun ω ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ h_bdd S₁ ω j)
  have hT_int : Integrable T μ := Integrable.of_bound hT_meas.aestronglyMeasurable ((n : ℝ) * a)
    (ae_of_all _ fun ω ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ h_bdd S₂ ω j)
  have hH_mean : ∫ ω, H ω ∂μ = 0 := by
    ext j
    have hev :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := ↥J) (φ := fun _ ↦ ℝ) j).integral_comp_comm hH_int
    dsimp only [ContinuousLinearMap.proj_apply] at hev; rw [Pi.zero_apply, ← hev]
    change ∫ ω, (∑ i ∈ S₁, f j.val (X i ω)) ∂μ = 0
    rw [integral_finsetSum S₁ (f := fun i ω ↦ f j.val (X i ω)) fun i _ ↦
      Integrable.of_bound ((hf j.val).comp (hX i)).aestronglyMeasurable a
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbound j.val _)]
    exact Finset.sum_eq_zero fun i _ ↦ hmean j.val i
  let ν₁ : Measure G := μ.map H
  let ν₂ : Measure G := μ.map T
  have hmap_prod : μ.map (fun ω ↦ (H ω, T ω)) = ν₁.prod ν₂ :=
    hindep_HT.map_prod_eq_prod_map_map hH_meas.aemeasurable hT_meas.aemeasurable
  have h_prod_int : Integrable (fun p : G × G ↦ ‖p.1 + p.2‖) (ν₁.prod ν₂) := by
    rw [← hmap_prod]
    exact (integrable_map_measure
      (continuous_norm.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (hH_meas.prodMk hT_meas).aemeasurable).mpr (hH_int.add hT_int).norm
  rw [← integral_map hT_meas.aemeasurable continuous_norm.aestronglyMeasurable,
    show ∫ ω, ‖H ω + T ω‖ ∂μ = ∫ p : G × G, ‖p.1 + p.2‖ ∂(ν₁.prod ν₂) from by
      rw [← hmap_prod]; exact (integral_map (hH_meas.prodMk hT_meas).aemeasurable
        (continuous_norm.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable).symm,
    integral_prod_symm _ h_prod_int]
  refine integral_mono
    ((integrable_map_measure continuous_norm.aestronglyMeasurable hT_meas.aemeasurable).mpr
      hT_int.norm) h_prod_int.integral_prod_right fun y ↦ ?_
  have h_pt : (∫ x : G, (x + y) ∂ν₁) = y := by
    have hint_id : Integrable (fun x : G ↦ x) ν₁ :=
      (integrable_map_measure aestronglyMeasurable_id hH_meas.aemeasurable).mpr hH_int
    rw [integral_add hint_id (integrable_const y), integral_const, probReal_univ, one_smul,
      show (∫ x : G, x ∂ν₁) = 0 from by
        dsimp only [ν₁]; change ∫ x : G, id x ∂μ.map H = 0
        rw [integral_map hH_meas.aemeasurable aestronglyMeasurable_id]; exact hH_mean,
      zero_add]
  calc ‖y‖ = ‖∫ x : G, (x + y) ∂ν₁‖ := by rw [h_pt]
    _ ≤ ∫ x : G, ‖x + y‖ ∂ν₁ := norm_integral_le_integral_norm _

private lemma sq_div_bousquet_denom_mono {A B s₀ u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s₀) (hsu : s₀ ≤ u) (hpos : 0 < A + B * s₀) :
    s₀ ^ 2 / (A + B * s₀) ≤ u ^ 2 / (A + B * u) := by
  have hpos_u : 0 < A + B * u := by nlinarith
  rw [div_le_div_iff₀ hpos hpos_u]
  nlinarith [mul_nonneg hA (sub_nonneg.mpr (pow_le_pow_left₀ hs₀ hsu 2)),
    mul_nonneg (mul_nonneg hB hs₀) (mul_nonneg (hs₀.trans hsu) (sub_nonneg.mpr hsu))]

private lemma finset_bousquet_maximal {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 < a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {E_tot σsq_tot t : ℝ}
    (hE_tot : ∫ ω, ‖fun j : ↥J ↦ ∑ i : Fin n, f j.val (X i ω)‖ ∂μ ≤ E_tot)
    (hσ_tot : J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ σsq_tot)
    (ht : 0 ≤ t) :
    let s₀ : ℝ := √(2 * (σsq_tot + 2 * a * E_tot) * Real.log 2) + (2 / 3) * a * Real.log 2
    μ.real {ω | ∃ k ≤ n,
        2 * E_tot + s₀ + t ≤
          J.sup' hJ (fun j ↦ |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
            f j (X i ω)|)} ≤
      2 * Real.exp (-(t ^ 2 / (2 * (σsq_tot + 2 * a * E_tot) + (2 / 3) * a * t))) := by
  classical
  intro s₀
  let _ : Nonempty ↥J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  let G := ↥J → ℝ
  let Y : ℕ → Ω → G := fun m ω ↦
    if hm : m < n then (fun j : ↥J ↦ f j.val (X ⟨m, hm⟩ ω)) else 0
  have hY_meas : ∀ m, Measurable (Y m) := fun m ↦ by
    dsimp only [Y]; split_ifs with hm
    exacts [measurable_pi_iff.mpr fun j ↦ (hf j.val).comp (hX ⟨m, hm⟩), measurable_const]
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_extend_const h_indep (fun _ (s : S) (j : ↥J) ↦ f j.val s)
      (fun _ ↦ measurable_pi_iff.mpr fun j ↦ hf j.val) 0
  have hsum_range_eq : ∀ k ≤ n, ∀ ω, ∑ m ∈ Finset.range k, Y m ω =
      fun j : ↥J ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j.val (X i ω) := by
    intro k hk ω; ext j; rw [Finset.sum_apply]
    exact Finset.sum_bij (fun m hm ↦ (⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩ : Fin n))
      (fun _ hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun m hm ↦ by simp [Y, lt_of_lt_of_le (Finset.mem_range.mp hm) hk])
  have hsum_range_n :
      ∀ ω, ∑ m ∈ Finset.range n, Y m ω = fun j : ↥J ↦ ∑ i : Fin n, f j.val (X i ω) :=
    fun ω ↦ by rw [hsum_range_eq n le_rfl ω, Finset.filter_true_of_mem fun i _ ↦ i.isLt]
  have hsum_Ico_eq : ∀ k ≤ n, ∀ ω, ∑ m ∈ Finset.Ico k n, Y m ω =
      fun j : ↥J ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), f j.val (X i ω) := by
    intro k hk ω; ext j; rw [Finset.sum_apply]
    exact Finset.sum_bij (fun m hm ↦ (⟨m, (Finset.mem_Ico.mp hm).2⟩ : Fin n))
      (fun _ hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩, Fin.ext rfl⟩)
      (fun m hm ↦ by simp [Y, (Finset.mem_Ico.mp hm).2])
  let E_J : ℝ := ∫ ω, ‖∑ m ∈ Finset.range n, Y m ω‖ ∂μ
  let σ_J : ℝ := J.sup' hJ (fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
  have hE_J_le : E_J ≤ E_tot := by simpa only [E_J, hsum_range_n] using hE_tot
  have hE_tot_nn : 0 ≤ E_tot := le_trans (integral_nonneg fun _ ↦ norm_nonneg _) hE_tot
  have hσ_tot_nn : 0 ≤ σsq_tot :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((Finset.le_sup' (fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) hJ.choose_spec).trans
        hσ_tot)
  have htail_half : ∀ k ≤ n, μ.real {ω | E_J + s₀ < ‖∑ m ∈ Finset.Ico k n, Y m ω‖} ≤ 1 / 2 := by
    intro k hk
    let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val
    let idx : Fin (n - k) → Fin n := fun i ↦ ⟨k + i.val, by omega⟩
    let X₂ : Fin (n - k) → Ω → S := fun i ω ↦ X (idx i) ω
    have hX₂_inj : Function.Injective idx := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only [idx] at this; omega)
    have hsum_X₂ : ∀ {h : Fin n → ℝ}, (∑ i : Fin (n - k), h (idx i)) = ∑ i ∈ S₂, h i := fun {h} ↦
      Finset.sum_bij (fun i _ ↦ idx i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx]⟩)
        (fun _ _ _ _ heq ↦ hX₂_inj heq)
        (fun i hi ↦ ⟨⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp [idx]; omega)⟩)
        (fun _ _ ↦ rfl)
    let fJ : ↥J → S → ℝ := fun j ↦ f j.val
    have hnorm_Ico : ∀ ω, ‖∑ m ∈ Finset.Ico k n, Y m ω‖ =
        ⨆ j : ↥J, |∑ i : Fin (n - k), fJ j (X₂ i ω)| := fun ω ↦ by
      rw [pi_norm_eq_iSup_abs J hJ, hsum_Ico_eq k hk ω]
      refine iSup_congr fun j ↦ ?_; dsimp only; rw [← hsum_X₂]
    let Z₂ : Ω → ℝ := fun ω ↦ ⨆ j : ↥J, |∑ i : Fin (n - k), fJ j (X₂ i ω)|
    let E₂ : ℝ := ∫ ω', Z₂ ω' ∂μ
    let σ₂ : ℝ := ⨆ j : ↥J, ∑ i : Fin (n - k), ∫ ω, (fJ j (X₂ i ω)) ^ 2 ∂μ
    have hE₂_le_EJ : E₂ ≤ E_J := by
      have hZ₂_eq : ∀ ω, Z₂ ω = ‖fun j : ↥J ↦ ∑ i ∈ S₂, f j.val (X i ω)‖ := fun ω ↦ by
        dsimp only [Z₂]; rw [← hnorm_Ico ω, hsum_Ico_eq k hk ω]
      have hEJ_eq : E_J = ∫ ω, ‖fun j : ↥J ↦ ∑ i : Fin n, f j.val (X i ω)‖ ∂μ := by
        dsimp only [E_J]; simp_rw [hsum_range_n]
      dsimp only [E₂]; simp_rw [hZ₂_eq]; rw [hEJ_eq]
      exact integral_tail_norm_le_total_norm hX h_indep J hf ha.le hbound hmean k
    have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    have hσ₂_le : σ₂ ≤ σsq_tot := by
      refine (ciSup_le fun j ↦ ?_).trans hσ_tot
      rw [hsum_X₂ (h := fun i ↦ ∫ ω, (f j.val (X i ω)) ^ 2 ∂μ)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _).trans
        (Finset.le_sup' (fun j' ↦ ∑ i : Fin n, ∫ ω, (f j' (X i ω)) ^ 2 ∂μ) j.property)
    have hσ₂_nn : 0 ≤ σ₂ :=
      Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs₀_pos : 0 < s₀ := by
      dsimp only [s₀]
      linarith [Real.sqrt_nonneg (2 * (σsq_tot + 2 * a * E_tot) * Real.log 2),
        show (0 : ℝ) < (2 / 3) * a * Real.log 2 by positivity]
    let u : ℝ := E_J + s₀ - E₂
    have hsu : s₀ ≤ u := by linarith
    have hbous := measureReal_iSup_abs_sum_ge_le_bousquet (fun i ↦ hX (idx i))
      (h_indep.precomp hX₂_inj) (f := fJ) (fun j ↦ hf j.val) ha.le (fun j x ↦ hbound j.val x)
      (fun j i ↦ hmean j.val (idx i)) (hs₀_pos.le.trans hsu)
    dsimp only at hbous
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hbous.trans ?_)
    · change E_J + s₀ < ‖∑ m ∈ Finset.Ico k n, Y m ω‖ at hω
      change E₂ + u ≤ Z₂ ω; rw [hnorm_Ico ω] at hω; linarith
    have hV_pos : 0 < 2 * (σsq_tot + 2 * a * E_tot) + (2 / 3) * a * s₀ := by positivity
    have hden_pos : 0 < 2 * (σ₂ + 2 * a * E₂) + (2 / 3) * a * u := by
      have : 0 < u := hs₀_pos.trans_le hsu; positivity
    have hV_mono : s₀ ^ 2 / (2 * (σsq_tot + 2 * a * E_tot) + (2 / 3) * a * s₀) ≤
        u ^ 2 / (2 * (σ₂ + 2 * a * E₂) + (2 / 3) * a * u) :=
      (sq_div_bousquet_denom_mono (by positivity) (by positivity) hs₀_pos.le hsu hV_pos).trans
        (div_le_div_of_nonneg_left (sq_nonneg u) hden_pos
          (by nlinarith [hσ₂_le, hE₂_le_EJ, hE_J_le]))
    have hs₀_ge :
        Real.log 2 ≤ s₀ ^ 2 / (2 * (σsq_tot + 2 * a * E_tot) + (2 / 3) * a * s₀) := by
      rw [le_div_iff₀ hV_pos]
      have hsq : (√(2 * (σsq_tot + 2 * a * E_tot) * Real.log 2)) ^ 2 =
          2 * (σsq_tot + 2 * a * E_tot) * Real.log 2 := Real.sq_sqrt (by positivity)
      dsimp only [s₀]
      nlinarith [mul_nonneg (by positivity : 0 ≤ (2 / 3) * a * Real.log 2)
        (Real.sqrt_nonneg (2 * (σsq_tot + 2 * a * E_tot) * Real.log 2))]
    calc Real.exp (-(u ^ 2 / (2 * (σ₂ + 2 * a * E₂) + (2 / 3) * a * u)))
        ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg (hs₀_ge.trans hV_mono))
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hott := measureReal_exists_le_norm_sum_ge_le_ottaviani hY_indep
    (fun m _ ↦ (hY_meas m).aemeasurable) (E_J + t) (by norm_num) htail_half
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hott
  have h_lhs_sub : {ω | ∃ k ≤ n, 2 * E_tot + s₀ + t ≤
      J.sup' hJ (fun j ↦ |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|)} ⊆
      {ω | ∃ k ≤ n, (E_J + t) + (E_J + s₀) ≤ ‖∑ m ∈ Finset.range k, Y m ω‖} := by
    rintro ω ⟨k, hk, hω⟩; refine ⟨k, hk, ?_⟩
    rw [pi_norm_eq_iSup_abs J hJ, hsum_range_eq k hk ω, finset_sup'_eq_ciSup J hJ] at *
    linarith [hE_J_le]
  have h_rhs_le : μ.real {ω | E_J + t ≤ ‖∑ m ∈ Finset.range n, Y m ω‖} ≤
      Real.exp (-(t ^ 2 / (2 * (σsq_tot + 2 * a * E_tot) + (2 / 3) * a * t))) := by
    let fJ : ↥J → S → ℝ := fun j ↦ f j.val
    have hnorm_n : ∀ ω, ‖∑ m ∈ Finset.range n, Y m ω‖ =
        ⨆ j : ↥J, |∑ i : Fin n, fJ j (X i ω)| := fun ω ↦ by
      rw [pi_norm_eq_iSup_abs J hJ, hsum_range_n ω]
    have hEJ_eq : E_J = ∫ ω, (⨆ j : ↥J, |∑ i : Fin n, fJ j (X i ω)|) ∂μ := by
      dsimp only [E_J]; simp_rw [hnorm_n]
    rw [show {ω | E_J + t ≤ ‖∑ m ∈ Finset.range n, Y m ω‖} =
        {ω | (∫ ω', (⨆ j : ↥J, |∑ i : Fin n, fJ j (X i ω')|) ∂μ) + t ≤
          ⨆ j : ↥J, |∑ i : Fin n, fJ j (X i ω)|} from by ext ω; simp [hnorm_n, hEJ_eq]]
    refine (measureReal_iSup_abs_sum_ge_le_bousquet hX h_indep (f := fJ) (fun j ↦ hf j.val) ha.le
      (fun j x ↦ hbound j.val x) (fun j i ↦ hmean j.val i) ht).trans (Real.exp_le_exp.mpr ?_)
    rcases ht.eq_or_lt with rfl | ht_pos; · simp
    rw [← finset_sup'_eq_ciSup J hJ (fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ), ← hEJ_eq]
    have hE_J_nn : 0 ≤ E_J := integral_nonneg fun _ ↦ norm_nonneg _
    have hσ_J_nn : 0 ≤ σ_J :=
      le_trans (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.le_sup' (fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) hJ.choose_spec)
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (by nlinarith [hσ_tot, hE_J_le]))
  exact ((measureReal_mono h_lhs_sub).trans hott).trans (by linarith [h_rhs_le])

/-- **Maximal Bousquet / Talagrand inequality**: for mutually independent measurable random
variables `X : Fin n → Ω → S` and a countable nonempty class of centered measurable functions
`f : ι → S → ℝ` uniformly bounded by `a ≥ 0`, with
`E = ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ`, `σsq = ⨆ j, ∑ i, ∫ ω, (f j (X i ω))^2 ∂μ`, and
`s₀ = √(2 * (σsq + 2 * a * E) * log 2) + (2 / 3) * a * log 2`, for every `t ≥ 0`:
`μ.real {ω | ∃ k ≤ n, 2 * E + s₀ + t ≤ ⨆ j, |∑_{i < k} f j (X i ω)|}` is bounded by
`2 * exp (-t^2 / (2*(σsq + 2*a*E) + (2/3)*a*t))`. -/
theorem measureReal_exists_le_iSup_abs_sum_gt_le_bousquet {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ j x, |f j x| ≤ a)
    (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, |∑ i : Fin n, f j (X i ω)|
    let E : ℝ := ∫ ω', Z ω' ∂μ
    let σsq : ℝ := ⨆ j, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    let s₀ : ℝ := √(2 * (σsq + 2 * a * E) * Real.log 2) + (2 / 3) * a * Real.log 2
    μ.real {ω | ∃ k ≤ n,
        2 * E + s₀ + t ≤
          ⨆ j, |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * (σsq + 2 * a * E) + (2 / 3) * a * t))) := by
  classical
  intro Z E σsq s₀
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hf0 : ∀ j x, f j x = 0 := fun j x ↦ abs_nonpos_iff.mp (hbound j x)
    have hE0 : E = 0 := by simp [E, Z, hf0]
    have hs₀0 : s₀ = 0 := by simp [s₀, hE0, σsq, hf0]
    rw [show {ω | ∃ k ≤ n, 2 * E + s₀ + t ≤
        ⨆ j, |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|} = ∅ from by
      ext ω; simp [hE0, hs₀0, hf0, ht_pos.not_ge], measureReal_empty]; positivity
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let J : ℕ → Finset ι := fun p ↦ (Finset.range (p + 1)).image e
  have hJp : ∀ p, (J p).Nonempty := fun p ↦
    ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos p), rfl⟩⟩
  have hJ_mono : Monotone J := fun _ _ h ↦
    Finset.image_subset_image (Finset.range_mono (by omega))
  have h_sum_bdd : ∀ (S₀ : Finset (Fin n)) (ω : Ω) (j : ι),
      |∑ i ∈ S₀, f j (X i ω)| ≤ (n : ℝ) * a := fun S₀ ω j ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hbound j _).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          exact_mod_cast S₀.card_le_univ.trans_eq (Fintype.card_fin n)))
  have hZ_bdd : ∀ ω, BddAbove (Set.range fun j : ι ↦ |∑ i : Fin n, f j (X i ω)|) := fun ω ↦
    ⟨(n : ℝ) * a, by rintro _ ⟨j, rfl⟩; exact h_sum_bdd Finset.univ ω j⟩
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound (Measurable.iSup fun j ↦ continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i))).aestronglyMeasurable ((n : ℝ) * a)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
        exact ciSup_le fun j ↦ h_sum_bdd Finset.univ ω j)
  have hvar_bdd : BddAbove (Set.range fun j : ι ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) :=
    ⟨(n : ℝ) * a ^ 2, by
      rintro _ ⟨j, rfl⟩
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ a ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_const (a ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
      rw [← sq_abs (f j (X i ω))]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j _) 2⟩
  have hE_J_le : ∀ p, ∫ ω, ‖fun j : ↥(J p) ↦ ∑ i : Fin n, f j.val (X i ω)‖ ∂μ ≤ E := fun p ↦ by
    let _ : Nonempty ↥(J p) := ⟨⟨(hJp p).choose, (hJp p).choose_spec⟩⟩
    have hm : Measurable fun ω ↦ ‖fun j : ↥(J p) ↦ ∑ i : Fin n, f j.val (X i ω)‖ :=
      continuous_norm.measurable.comp
        (measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum _ fun i _ ↦ (hf j.val).comp (hX i))
    refine integral_mono (Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) * a)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ h_sum_bdd Finset.univ ω j.val))
      hZ_int fun ω ↦ ?_
    rw [pi_norm_eq_iSup_abs (J p) (hJp p)]
    exact ciSup_le fun j ↦ le_ciSup (hZ_bdd ω) j.val
  have hσ_J_le : ∀ p, (J p).sup' (hJp p) (fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ σsq :=
    fun p ↦ Finset.sup'_le (hJp p) _ fun j _ ↦ le_ciSup hvar_bdd j
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hσ_nn : 0 ≤ σsq :=
    Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let V : ℝ := σsq + 2 * a * E
  let sm : ℕ → ℝ := fun m ↦ t * (1 - 1 / ((m : ℝ) + 2))
  have hsm_pos : ∀ m, 0 < sm m := fun m ↦
    mul_pos ht_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
  have hsm_lt : ∀ m, sm m < t := fun m ↦
    mul_lt_of_lt_one_right ht_pos (sub_lt_self 1 (by positivity))
  have hsm_tendsto : Tendsto sm atTop (𝓝 t) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sm] using
      (tendsto_const_nhds (x := t)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
  have htend : Tendsto (fun m ↦ 2 * Real.exp (-((sm m) ^ 2 / (2 * V + (2 / 3) * a * sm m))))
      atTop (𝓝 (2 * Real.exp (-(t ^ 2 / (2 * V + (2 / 3) * a * t))))) :=
    tendsto_const_nhds.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (((hsm_tendsto.pow 2).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hsm_tendsto))
        (ne_of_gt (by positivity))).neg))
  refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  let A : ℕ → Set Ω := fun p ↦ {ω | ∃ k ≤ n, 2 * E + s₀ + sm m ≤
    (J p).sup' (hJp p)
      (fun j ↦ |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|)}
  have hA_mono : Monotone A := by
    intro p q h ω hω
    obtain ⟨k, hk, hω⟩ := hω
    exact ⟨k, hk, hω.trans (Finset.sup'_le (hJp p) _ fun j hj ↦ Finset.le_sup'
      (fun j' ↦ |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j' (X i ω)|)
      (hJ_mono h hj))⟩
  have hsub : {ω | ∃ k ≤ n, 2 * E + s₀ + t ≤
      ⨆ j, |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|} ⊆ ⋃ p, A p := by
    rintro ω ⟨k, hk, hω⟩
    have hne : ∃ j : ι, 2 * E + s₀ + sm m <
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)| := by
      by_contra! hle
      exact (by linarith [hsm_lt m] : 2 * E + s₀ + sm m < _).not_ge (ciSup_le hle)
    obtain ⟨j₀, hj₀⟩ := hne; obtain ⟨p, rfl⟩ := he j₀
    exact Set.mem_iUnion.mpr ⟨p, k, hk, hj₀.le.trans (Finset.le_sup' (fun j ↦
      |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f j (X i ω)|)
      (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (Nat.lt_succ_self p), rfl⟩))⟩
  have hμ_tendsto : Tendsto (fun p ↦ μ.real (A p)) atTop (𝓝 (μ.real (⋃ p, A p))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hA_mono)
  exact (measureReal_mono hsub).trans (le_of_tendsto hμ_tendsto (Eventually.of_forall fun p ↦
    finset_bousquet_maximal hX h_indep (J p) (hJp p) hf ha_pos hbound hmean
      (hE_J_le p) (hσ_J_le p) (hsm_pos m).le))

/-! ### 3. Nontrivial Joint Non-Vacuity Witness -/

private def radClip : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)

private lemma radClip_meas : Measurable radClip :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma radClip_abs (x : ℝ) : |radClip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma radClip_neg_one : radClip (-1) = -1 := by simp only [radClip]; norm_num

private lemma radClip_one : radClip 1 = 1 := by simp only [radClip]; norm_num

/-- Nontrivial universe-polymorphic non-vacuity witness for the maximal Bernstein and maximal
Bousquet inequalities on `ULift.{u} (Fin 2 → ℝ)` equipped with the pushforward of
`Measure.pi (fun _ ↦ rademacherMeasure)`: all standing hypotheses hold jointly with `J = 1`,
`V = 2`, `e = 1`, `a = 1`, `t = 1`, positive maximal Bernstein exceedance probability (`≥ 1 / 4`),
positive weak variance `σ² = 2`, and positive expected supremum. -/
theorem exists_nontrivial_maximal_bernstein_and_bousquet_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Xnat : ℕ → Ω → ℝ) (X : Fin 2 → Ω → ℝ)
      (f : Bool → ℝ → ℝ) (J V e a t : ℝ),
      iIndepFun Xnat μ ∧ (∀ k < 2, Measurable (Xnat k)) ∧
      (∀ k < 2, ∫ ω, Xnat k ω ∂μ = 0) ∧ 0 ≤ J ∧ 0 < V ∧ 0 ≤ e ∧
      (∀ k < 2, ∀ᵐ ω ∂μ, |Xnat k ω| ≤ J) ∧
      (∑ k ∈ Finset.range 2, ∫ ω, Xnat k ω ^ 2 ∂μ ≤ V) ∧
      0 < μ.real {ω | ∃ k ≤ 2, e < |∑ i ∈ Finset.range k, Xnat i ω|} ∧
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ j, Measurable (f j)) ∧
      0 < a ∧ 0 < t ∧ (∀ j x, |f j x| ≤ a) ∧ (∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) ∧
      0 < (⨆ j, ∑ i : Fin 2, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ∧
      0 < ∫ ω, (⨆ j, ∑ i : Fin 2, f j (X i ω)) ∂μ := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ₀ : Measure (Fin 2 → ℝ) := Measure.pi ν
  let eU : (Fin 2 → ℝ) ≃ᵐ ULift.{u} (Fin 2 → ℝ) := MeasurableEquiv.ulift.symm
  let μ : Measure (ULift.{u} (Fin 2 → ℝ)) := μ₀.map eU
  have : IsProbabilityMeasure μ := ⟨by
    rw [show μ = μ₀.map eU by rfl, Measure.map_apply eU.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let X₀ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let X : Fin 2 → ULift.{u} (Fin 2 → ℝ) → ℝ := fun i ω ↦ X₀ i ω.down
  let Xnat₀ : ℕ → (Fin 2 → ℝ) → ℝ := fun k ω ↦ if hk : k < 2 then radClip (ω ⟨k, hk⟩) else 0
  let Xnat : ℕ → ULift.{u} (Fin 2 → ℝ) → ℝ := fun k ω ↦ Xnat₀ k ω.down
  let f : Bool → ℝ → ℝ := fun b x ↦ if b then radClip x else -radClip x
  have hX₀ : ∀ i, Measurable (X₀ i) := fun i ↦ measurable_pi_apply i
  have hX : ∀ i, Measurable (X i) := fun i ↦ (hX₀ i).comp eU.symm.measurable
  have h_indep₀ : iIndepFun X₀ μ₀ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have h_indep : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    have hpre : ∀ i, X i ⁻¹' sets i = eU.symm ⁻¹' (X₀ i ⁻¹' sets i) := fun _ ↦ rfl
    have hset_meas : ∀ i ∈ T, MeasurableSet (eU.symm ⁻¹' (X₀ i ⁻¹' sets i)) := fun i hi ↦
      ((hsets i hi).preimage (hX₀ i)).preimage eU.symm.measurable
    have hinter : (⋂ i ∈ T, X i ⁻¹' sets i) = eU.symm ⁻¹' (⋂ i ∈ T, X₀ i ⁻¹' sets i) := by
      simp_rw [hpre, Set.preimage_iInter₂]
    have hmeas_inter : MeasurableSet (eU.symm ⁻¹' (⋂ i ∈ T, X₀ i ⁻¹' sets i)) :=
      (MeasurableSet.biInter T.countable_toSet fun i hi ↦ (hsets i hi).preimage (hX₀ i)).preimage
        eU.symm.measurable
    have hcomp_eq : ∀ S : Set (Fin 2 → ℝ), eU ⁻¹' (eU.symm ⁻¹' S) = S := fun S ↦ by
      ext ω₀; simp [eU]
    rw [hinter, Measure.map_apply eU.measurable hmeas_inter, hcomp_eq,
      h_indep₀.measure_inter_preimage_eq_mul T hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hpre, Measure.map_apply eU.measurable (hset_meas i hi), hcomp_eq]
  have hmap₀ : ∀ i, μ₀.map (X₀ i) = TauCeti.Probability.rademacherMeasure := fun i ↦
    (measurePreserving_eval ν i).map_eq
  have hmap : ∀ i, μ.map (X i) = TauCeti.Probability.rademacherMeasure := fun i ↦ by
    have hcomp : X i ∘ eU = X₀ i := by ext ω₀; rfl
    rw [show μ = μ₀.map eU by rfl, Measure.map_map (hX i) eU.measurable, hcomp, hmap₀ i]
  have hf_m : ∀ b, Measurable (f b) := fun b ↦ by
    cases b <;> [exact radClip_meas.neg; exact radClip_meas]
  have hXnat_eq : ∀ k (hk : k < 2), Xnat k = fun ω ↦ radClip (X ⟨k, hk⟩ ω) := fun k hk ↦ by
    ext ω; change (if hm : k < 2 then radClip (ω.down ⟨k, hm⟩) else 0) = radClip (ω.down ⟨k, hk⟩)
    simp only [hk, ↓reduceDIte]
  have hXnat_m : ∀ k < 2, Measurable (Xnat k) := fun k hk ↦ by
    rw [hXnat_eq k hk]; exact radClip_meas.comp (hX ⟨k, hk⟩)
  have hXnat_ind : iIndepFun Xnat μ := by
    simpa [Xnat, Xnat₀, X, X₀] using
      iIndepFun_extend_const h_indep (fun _ x ↦ radClip x) (fun _ ↦ radClip_meas) 0
  have hXnat_mean : ∀ k < 2, ∫ ω, Xnat k ω ∂μ = 0 := fun k hk ↦ by
    rw [hXnat_eq k hk, ← integral_map (hX ⟨k, hk⟩).aemeasurable radClip_meas.aestronglyMeasurable,
      hmap _, TauCeti.Probability.integral_rademacherMeasure, radClip_neg_one, radClip_one,
      smul_eq_mul]
    norm_num
  have hXnat_sq : ∑ k ∈ Finset.range 2, ∫ ω, Xnat k ω ^ 2 ∂μ ≤ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ by
      have hk2 : k < 2 := Finset.mem_range.mp hk
      rw [show (fun ω ↦ Xnat k ω ^ 2) = fun ω ↦ (radClip (X ⟨k, hk2⟩ ω)) ^ 2 from by
        ext ω; rw [hXnat_eq k hk2]]
      rw [← integral_map (hX _).aemeasurable (radClip_meas.pow_const 2).aestronglyMeasurable,
        hmap _, TauCeti.Probability.integral_rademacherMeasure, radClip_neg_one, radClip_one,
        smul_eq_mul]
      norm_num).trans_eq (by simp)
  have hpos_ev : 0 < μ.real {ω | ∃ k ≤ 2, (1 : ℝ) < |∑ i ∈ Finset.range k, Xnat i ω|} := by
    let A₀ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ ({1} : Set ℝ)
    let A : Set (ULift.{u} (Fin 2 → ℝ)) := eU.symm ⁻¹' A₀
    have hA_sub : A ⊆ {ω | ∃ k ≤ 2, (1 : ℝ) < |∑ i ∈ Finset.range k, Xnat i ω|} := by
      intro ω hω
      have h0 : ω.down 0 = 1 := Set.mem_singleton_iff.mp (hω 0 (Set.mem_univ _))
      have h1 : ω.down 1 = 1 := Set.mem_singleton_iff.mp (hω 1 (Set.mem_univ _))
      refine ⟨2, le_rfl, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Xnat, Xnat₀, h0, h1, radClip_one]; norm_num
    have hA₀_meas : MeasurableSet A₀ :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 1
    have hμA : μ.real A = 1 / 4 := by
      have hA_eq : eU ⁻¹' A = A₀ := by ext ω₀; simp [A, eU]
      rw [measureReal_def, show μ = μ₀.map eU by rfl,
        Measure.map_apply eU.measurable (hA₀_meas.preimage eU.symm.measurable), hA_eq]
      simp only [A₀, μ₀, Measure.pi_pi, ν, TauCeti.Probability.rademacherMeasure_singleton]
      norm_num
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hμA ▸ measureReal_mono hA_sub)
  refine ⟨ULift.{u} (Fin 2 → ℝ), inferInstance, inferInstance, μ, inferInstance, Xnat, X, f,
    1, 2, 1, 1, 1, hXnat_ind, hXnat_m, hXnat_mean, zero_le_one, zero_lt_two, zero_le_one,
    fun k hk ↦ ae_of_all _ fun ω ↦ by rw [hXnat_eq k hk]; exact radClip_abs _,
    hXnat_sq, hpos_ev, hX, h_indep, hf_m, zero_lt_one, zero_lt_one,
    fun b x ↦ by cases b <;> simpa [f] using radClip_abs x, ?_, ?_, ?_⟩
  · intro b i
    rw [← integral_map (hX i).aemeasurable (hf_m b).aestronglyMeasurable, hmap i,
      TauCeti.Probability.integral_rademacherMeasure]
    cases b <;> simp [f, radClip_neg_one, radClip_one, smul_eq_mul]
  · have hvar : ∀ b, ∑ i : Fin 2, ∫ ω, (f b (X i ω)) ^ 2 ∂μ = 2 := fun b ↦ by
      have hi : ∀ i : Fin 2, ∫ ω, (f b (X i ω)) ^ 2 ∂μ = 1 := fun i ↦ by
        rw [← integral_map (hX i).aemeasurable ((hf_m b).pow_const 2).aestronglyMeasurable,
          hmap i, TauCeti.Probability.integral_rademacherMeasure]
        cases b <;> simp [f, radClip_neg_one, radClip_one, smul_eq_mul] <;> norm_num
      simp [hi]
    simp [hvar]
  · have hZ_eq : ∀ ω : ULift.{u} (Fin 2 → ℝ),
        (⨆ b : Bool, ∑ i, f b (X i ω)) = |radClip (ω.down 0) + radClip (ω.down 1)| := fun ω ↦ by
      have hsup : (⨆ b : Bool, ∑ i, f b (X i ω)) =
          max (∑ i, f false (X i ω)) (∑ i, f true (X i ω)) :=
        le_antisymm
          (ciSup_le fun b ↦ by cases b <;> [exact le_max_left _ _; exact le_max_right _ _])
          (max_le (le_ciSup (f := fun b ↦ ∑ i, f b (X i ω)) (finite_range _).bddAbove false)
            (le_ciSup (f := fun b ↦ ∑ i, f b (X i ω)) (finite_range _).bddAbove true))
      rw [hsup, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [f, X, X₀, Bool.false_eq_true, ↓reduceIte, ← neg_add, max_comm, abs_eq_max_neg]
    simp_rw [hZ_eq]
    have hmeas_u : Measurable fun ω : ULift.{u} (Fin 2 → ℝ) ↦
        |radClip (ω.down 0) + radClip (ω.down 1)| :=
      continuous_abs.measurable.comp
        ((radClip_meas.comp ((measurable_pi_apply 0).comp eU.symm.measurable)).add
          (radClip_meas.comp ((measurable_pi_apply 1).comp eU.symm.measurable)))
    have hcomp_u : ∫ ω : ULift.{u} (Fin 2 → ℝ), |radClip (ω.down 0) + radClip (ω.down 1)| ∂μ =
        ∫ ω₀ : Fin 2 → ℝ, |radClip (ω₀ 0) + radClip (ω₀ 1)| ∂μ₀ := by
      rw [show μ = μ₀.map eU by rfl,
        integral_map eU.measurable.aemeasurable hmeas_u.aestronglyMeasurable]
      rfl
    have hmp := measurePreserving_piFinTwo ν
    have hmeas_abs : Measurable fun p : ℝ × ℝ ↦ |radClip p.1 + radClip p.2| :=
      continuous_abs.measurable.comp
        ((radClip_meas.comp measurable_fst).add (radClip_meas.comp measurable_snd))
    have hcomp : ∫ ω₀ : Fin 2 → ℝ, |radClip (ω₀ 0) + radClip (ω₀ 1)| ∂μ₀ =
        ∫ p : ℝ × ℝ, |radClip p.1 + radClip p.2| ∂((ν 0).prod (ν 1)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_abs.aestronglyMeasurable]
      rfl
    rw [hcomp_u, hcomp, integral_prod _ (Integrable.of_bound hmeas_abs.aestronglyMeasurable 2
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_add_le _ _).trans (by linarith [radClip_abs p.1, radClip_abs p.2])))]
    simp only [ν, TauCeti.Probability.integral_rademacherMeasure, radClip_neg_one, radClip_one,
      smul_eq_mul]; norm_num

end ProbabilityTheory
