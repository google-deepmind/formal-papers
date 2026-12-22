module

public import PaperLib.Probability.EmpiricalProcess.Bousquet
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import PaperLib.Probability.EmpiricalProcess.StarHull
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

/-!
# Localized Empirical Processes and Peeling Concentration Inequalities

Reusable localized concentration inequalities for empirical processes over general
probability spaces, building on `PaperLib.Probability.EmpiricalProcess.StarHull`:
1. One-step radial rescaling localized concentration for linear/multiplier empirical processes
   (`ProbabilityTheory.measureReal_iSup_linear_localized_le`).
2. Dyadic peeling with $4^k$ variance growth for quadratic / uniform empirical $L^2$ norm
   processes (`ProbabilityTheory.measureReal_iSup_sq_localized_le`,
   `ProbabilityTheory.measureReal_iSup_sq_localized_of_isStarCriticalRadius_le`).
3. Dyadic peeling localized excess-risk concentration for general $L$-Lipschitz losses
   (`ProbabilityTheory.measureReal_iSup_lipschitz_localized_le`), together with a concrete
   `[Nontrivial]` non-vacuity witness on `Bool`
   (`ProbabilityTheory.exists_bool_bernoulli_localized_witness`).

## Main declarations

- `ProbabilityTheory.measureReal_iSup_linear_localized_le`: one-step rescaling localized
  concentration inequality for linear multiplier processes.
- `ProbabilityTheory.measureReal_iSup_sq_localized_le`,
  `ProbabilityTheory.measureReal_iSup_sq_localized_of_isStarCriticalRadius_le`: dyadic peeling
  localized concentration inequalities for squared empirical processes.
- `ProbabilityTheory.measureReal_iSup_lipschitz_localized_le`: localized excess empirical loss
  concentration for $L$-Lipschitz losses.
- `ProbabilityTheory.exists_bool_bernoulli_localized_witness`: concrete `[Nontrivial]`
  non-vacuity witness on `Bool` instantiating critical-radius existence and localized
  excess-risk concentration.

## References

* Zihao Li, Hui Lan, Vasilis Syrgkanis, Mengdi Wang, Masatoshi Uehara, *Regularized DeepIV with
  Model Selection*, arXiv:2403.04236 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise-Separability, $L^2$, and Bousquet Bridge Helpers -/

section LocalizedConcentration

private lemma tendsto_l2Norm_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {B : ℝ} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hm_u : ∀ k, Measurable (u k)) (hbdd_u : ∀ k x, |u k x| ≤ B)
    (hlim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ l2Norm μ (u k)) atTop (𝓝 (l2Norm μ f)) := by
  have hsq_bdd : ∀ k x, ‖(u k x) ^ 2‖ ≤ B ^ 2 := fun k x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_u k x) 2
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun k ↦ ((hm_u k).pow_const 2).aestronglyMeasurable) (integrable_const (B ^ 2))
      (fun k ↦ ae_of_all μ (hsq_bdd k)) (ae_of_all μ fun x ↦ (hlim x).pow 2))

private lemma integrable_absEmpiricalRademacherComplexity_of_pointwiseDense {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ M) :
    Integrable (absEmpiricalRademacherComplexity 𝒢 : (Fin n → α) → ℝ)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  exact (integrable_absEmpiricalRademacherComplexity_of_bdd μ hcnt
    (fun g hg ↦ hmeas g (hsub hg)) hM (fun g hg ↦ hbdd g (hsub hg))).congr
    (ae_of_all _ fun x ↦
      (absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x).symm)

private lemma absPopulationRademacherComplexity_mono_of_pointwiseDense {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢)
    (hsep_ℱ : HasCountablePointwiseDense ℱ) (hm_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hsep_𝒢 : HasCountablePointwiseDense 𝒢) (hm_𝒢 : ∀ g ∈ 𝒢, Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hbdd_𝒢 : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ M) :
    absPopulationRademacherComplexity (Fin n) μ ℱ ≤
      absPopulationRademacherComplexity (Fin n) μ 𝒢 := by
  have hint_ℱ := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n hsep_ℱ hm_ℱ
    hM (fun f hf x ↦ hbdd_𝒢 f (hsub hf) x)
  have hint_𝒢 := integrable_absEmpiricalRademacherComplexity_of_pointwiseDense μ n hsep_𝒢 hm_𝒢
    hM hbdd_𝒢
  rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
  exact integral_mono hint_ℱ hint_𝒢 fun x ↦
    absEmpiricalRademacherComplexity_mono hsub ⟨M, fun g hg i ↦ hbdd_𝒢 g hg (x i)⟩

private lemma mul_ciSup_of_nonneg {ι : Type*} [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ)
    (hf : BddAbove (Set.range f)) : c * (⨆ i, f i) = ⨆ i, c * f i := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · have hbf : BddAbove (Set.range fun i ↦ c * f i) := by
      obtain ⟨M, hM⟩ := hf
      refine ⟨c * M, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self i)) hpos.le
    refine le_antisymm ?_ (ciSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_ciSup hf i) hpos.le)
    rw [← le_div_iff₀' hpos]
    exact ciSup_le fun i ↦ (le_div_iff₀' hpos).mpr (le_ciSup hbf i)

private lemma integrable_sq_of_meas_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hm : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ (g x) ^ 2) μ :=
  Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (C ^ 2)
    (ae_of_all μ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)

private lemma l2Norm_le_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hm : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |g x| ≤ C) : l2Norm μ g ≤ C := by
  rw [← sq_le_sq₀ (l2Norm_nonneg μ g) hC, l2Norm_sq]
  calc ∫ x, (g x) ^ 2 ∂μ
      ≤ ∫ _ : α, C ^ 2 ∂μ := integral_mono (integrable_sq_of_meas_bdd μ hm hb)
          (integrable_const _) fun x ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    _ = C ^ 2 := by simp

private lemma integral_sq_sub_mean_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hm : Measurable g) {A : ℝ} (hb : ∀ x, |g x| ≤ A) :
    ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ ≤ ∫ x, (g x) ^ 2 ∂μ := by
  have hg_int : Integrable g μ :=
    Integrable.of_bound hm.aestronglyMeasurable A
      (ae_of_all μ fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))
  have hg2 := integrable_sq_of_meas_bdd μ hm hb
  have hsq : (fun x ↦ (g x - ∫ y, g y ∂μ) ^ 2) = fun x ↦
      (g x) ^ 2 - 2 * (∫ y, g y ∂μ) * g x + (∫ y, g y ∂μ) ^ 2 := by ext x; ring
  have h1 : Integrable (fun x ↦ (g x) ^ 2 - 2 * (∫ y, g y ∂μ) * g x) μ :=
    hg2.sub (hg_int.const_mul _)
  have heq : ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ = (∫ x, (g x) ^ 2 ∂μ) - (∫ y, g y ∂μ) ^ 2 := by
    rw [hsq, integral_add h1 (integrable_const _),
      integral_sub hg2 (hg_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ (μ := μ), smul_eq_mul, one_mul]
    ring
  linarith [heq, sq_nonneg (∫ y, g y ∂μ)]

private lemma bousquet_countable_class_tail_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {𝒟 : Set (α → ℝ)} (hcnt : 𝒟.Countable) (hne : 𝒟.Nonempty)
    (hmeas : ∀ h ∈ 𝒟, Measurable h) {A v E u : ℝ} (hA : 0 < A)
    (hbdd : ∀ h ∈ 𝒟, ∀ x, |h x| ≤ A) (hvar : ∀ h ∈ 𝒟, ∫ x, (h x) ^ 2 ∂μ ≤ v)
    (hrad : 2 * absPopulationRademacherComplexity (Fin n) μ 𝒟 ≤ E) (hu : E < u) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ h ∈ 𝒟, |empiricalExpectation ω h - ∫ x, h x ∂μ| > u } ≤
      Real.exp (-((n : ℝ) * (u - E) ^ 2 / (2 * (v + 4 * A * E) + (4 / 3) * A * (u - E)))) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ι := ↥𝒟
  have _ : Countable ι := hcnt.to_subtype
  have _ : Nonempty ι := hne.to_subtype
  let φ : ι → α → ℝ := fun j x ↦ j.val x - ∫ y, j.val y ∂μ
  have hφ_meas : ∀ j : ι, Measurable (φ j) :=
    fun j ↦ (hmeas j.val j.property).sub measurable_const
  have hint_j : ∀ j : ι, Integrable j.val μ := fun j ↦
    Integrable.of_bound (hmeas j.val j.property).aestronglyMeasurable A
      (ae_of_all μ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd j.val j.property x))
  have hint_abs_le : ∀ j : ι, |∫ y, j.val y ∂μ| ≤ A := fun j ↦ by
    calc |∫ y, j.val y ∂μ| ≤ ∫ y, |j.val y| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm j.val
      _ ≤ ∫ _ : α, A ∂μ :=
          integral_mono (hint_j j).abs (integrable_const A) (hbdd j.val j.property)
      _ = A := by simp
  have hφ_bdd : ∀ j : ι, ∀ x, |φ j x| ≤ 2 * A := fun j x ↦ by
    linarith [abs_sub (j.val x) (∫ y, j.val y ∂μ), hbdd j.val j.property x, hint_abs_le j]
  have hX_meas : ∀ i : Fin n, Measurable (fun ω : Fin n → α ↦ ω i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun (fun (i : Fin n) (ω : Fin n → α) ↦ ω i) Pn :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ aemeasurable_id)
  have hmap : ∀ i : Fin n, Pn.map (fun ω : Fin n → α ↦ ω i) = μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  have hφ_mean : ∀ (j : ι) (i : Fin n), ∫ ω, φ j (ω i) ∂Pn = 0 := fun j i ↦ by
    rw [← integral_map (hX_meas i).aemeasurable (hφ_meas j).aestronglyMeasurable, hmap i]
    simp [φ, integral_sub (hint_j j) (integrable_const _)]
  have hφ_var : ∀ (j : ι) (i : Fin n), ∫ ω, (φ j (ω i)) ^ 2 ∂Pn ≤ v := fun j i ↦ by
    rw [← integral_map (hX_meas i).aemeasurable ((hφ_meas j).pow_const 2).aestronglyMeasurable,
      hmap i]
    exact (integral_sq_sub_mean_le μ (hmeas j.val j.property)
      (hbdd j.val j.property)).trans (hvar j.val j.property)
  let Z : (Fin n → α) → ℝ := fun ω ↦ ⨆ j : ι, |∑ i : Fin n, φ j (ω i)|
  let σsq : ℝ := ⨆ j : ι, ∑ i : Fin n, ∫ ω, (φ j (ω i)) ^ 2 ∂Pn
  have hZ_eq : ∀ ω : Fin n → α, Z ω = (n : ℝ) * empiricalSupDiscrepancy μ 𝒟 ω := fun ω ↦ by
    have hterm : ∀ j : ι, |∑ i : Fin n, φ j (ω i)| =
        (n : ℝ) * |empiricalExpectation ω j.val - ∫ y, j.val y ∂μ| := fun j ↦ by
      have hsum : ∑ i : Fin n, φ j (ω i) =
          (n : ℝ) * (empiricalExpectation ω j.val - ∫ y, j.val y ∂μ) := by
        simp only [φ, empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [mul_sub, mul_inv_cancel_left₀ hn_pos.ne']
      rw [hsum, abs_mul, abs_of_pos hn_pos]
    have hbdd_r : BddAbove (Set.range fun j : ι ↦
        |empiricalExpectation ω j.val - ∫ y, j.val y ∂μ|) := by
      refine ⟨2 * A, ?_⟩
      rintro _ ⟨j, rfl⟩
      linarith [abs_sub (empiricalExpectation ω j.val) (∫ y, j.val y ∂μ),
        show |empiricalExpectation ω j.val| ≤ A by
          rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
            abs_of_pos (inv_pos.mpr hn_pos)]
          exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ ↦ hbdd j.val j.property (ω i)).trans_eq
              (by simp))) (inv_nonneg.mpr hn_pos.le)).trans_eq
            (inv_mul_cancel_left₀ hn_pos.ne' A),
        hint_abs_le j]
    have hrange : (fun h : α → ℝ ↦ |empiricalExpectation ω h - ∫ y, h y ∂μ|) '' 𝒟 =
        Set.range (fun j : ι ↦ |empiricalExpectation ω j.val - ∫ y, j.val y ∂μ|) := by
      ext r; simp [ι]
    simp_rw [Z, hterm, ← mul_ciSup_of_nonneg hn_pos.le _ hbdd_r,
      empiricalSupDiscrepancy_def, hrange]; rfl
  have hEZ_le : ∫ ω, Z ω ∂Pn ≤ (n : ℝ) * E := by
    simp_rw [hZ_eq]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((integral_empiricalSupDiscrepancy_le_two_mul_of_bdd μ hcnt hmeas hA.le hbdd).trans hrad)
      hn_pos.le
  have hσ_bdd : BddAbove (Set.range fun j : ι ↦ ∑ i : Fin n, ∫ ω, (φ j (ω i)) ^ 2 ∂Pn) := by
    refine ⟨(n : ℝ) * v, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (Finset.sum_le_sum fun i _ ↦ hφ_var j i).trans_eq (by simp)
  have hσ_le : σsq ≤ (n : ℝ) * v := ciSup_le fun j ↦
    (Finset.sum_le_sum fun i _ ↦ hφ_var j i).trans_eq (by simp)
  have hv_nn : 0 ≤ v := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hvar hne.some hne.some_mem)
  have hE_nn : 0 ≤ E :=
    (mul_nonneg zero_le_two
      (integral_nonneg fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _)).trans
      hrad
  have hsub : { ω | ∃ h ∈ 𝒟, |empiricalExpectation ω h - ∫ x, h x ∂μ| > u } ⊆
      { ω | ∫ ω', Z ω' ∂Pn + (n : ℝ) * (u - E) ≤ Z ω } := by
    intro ω ⟨h, hh, hgt⟩
    have hj_le : |∑ i : Fin n, φ ⟨h, hh⟩ (ω i)| ≤ Z ω := by
      refine le_ciSup (f := fun j : ι ↦ |∑ i : Fin n, φ j (ω i)|) ⟨(n : ℝ) * (2 * A), ?_⟩ ⟨h, hh⟩
      rintro _ ⟨j, rfl⟩
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hφ_bdd j (ω i)).trans_eq (by simp))
    have hterm_gt : (n : ℝ) * u < |∑ i : Fin n, φ ⟨h, hh⟩ (ω i)| := by
      have hsum : ∑ i : Fin n, φ ⟨h, hh⟩ (ω i) =
          (n : ℝ) * (empiricalExpectation ω h - ∫ y, h y ∂μ) := by
        simp only [φ, empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [mul_sub, mul_inv_cancel_left₀ hn_pos.ne']
      rw [hsum, abs_mul, abs_of_pos hn_pos]
      exact mul_lt_mul_of_pos_left hgt hn_pos
    change ∫ ω', Z ω' ∂Pn + (n : ℝ) * (u - E) ≤ Z ω
    linarith [hEZ_le]
  have hbous := measureReal_iSup_abs_sum_ge_le_bousquet hX_meas hX_indep hφ_meas
    (a := 2 * A) (by positivity) hφ_bdd hφ_mean (t := (n : ℝ) * (u - E)) (by positivity)
  refine (measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ μ) _)).trans
    (hbous.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  have hEZ_nn : 0 ≤ ∫ ω', Z ω' ∂Pn := by
    simp_rw [hZ_eq]; rw [integral_const_mul]
    exact mul_nonneg hn_pos.le (integral_nonneg fun ω ↦ empiricalSupDiscrepancy_nonneg μ 𝒟 ω)
  have hσ_nn : 0 ≤ σsq :=
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
      (le_ciSup hσ_bdd ⟨hne.some, hne.some_mem⟩)
  have hden_pos : 0 < 2 * (σsq + 2 * (2 * A) * ∫ ω', Z ω' ∂Pn) +
      (2 / 3) * (2 * A) * ((n : ℝ) * (u - E)) := by
    have : 0 < u - E := sub_pos.mpr hu; positivity
  have hden_le : 2 * (σsq + 2 * (2 * A) * ∫ ω', Z ω' ∂Pn) +
      (2 / 3) * (2 * A) * ((n : ℝ) * (u - E)) ≤
      (n : ℝ) * (2 * (v + 4 * A * E) + (4 / 3) * A * (u - E)) := by
    nlinarith [hσ_le, hEZ_le]
  calc (n : ℝ) * (u - E) ^ 2 / (2 * (v + 4 * A * E) + (4 / 3) * A * (u - E))
      = ((n : ℝ) * (u - E)) ^ 2 /
          ((n : ℝ) * (2 * (v + 4 * A * E) + (4 / 3) * A * (u - E))) := by
        field_simp [hn_pos.ne']
    _ ≤ ((n : ℝ) * (u - E)) ^ 2 /
          (2 * (σsq + 2 * (2 * A) * ∫ ω', Z ω' ∂Pn) +
            (2 / 3) * (2 * A) * ((n : ℝ) * (u - E))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le

private lemma exists_seq_approx_excess {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    {𝒟 : Set (α → ℝ)} (hmeas : ∀ h ∈ 𝒟, Measurable h) {A : ℝ}
    (hbdd : ∀ h ∈ 𝒟, ∀ x, |h x| ≤ A) {h : α → ℝ}
    (hlim : ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ 𝒟) ∧ ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (h x)))
    {ω : Fin n → α} {t : ℝ} (hgt : |empiricalExpectation ω h - ∫ x, h x ∂μ| > t) :
    ∃ u ∈ 𝒟, |empiricalExpectation ω u - ∫ x, u x ∂μ| > t := by
  obtain ⟨u, hu, hu_lim⟩ := hlim
  have hemp :
      Tendsto (fun k ↦ empiricalExpectation ω (u k)) atTop (𝓝 (empiricalExpectation ω h)) := by
    simp_rw [empiricalExpectation_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hu_lim (ω i))
  have hint : Tendsto (fun k ↦ ∫ x, u k x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ A)
      (fun k ↦ (hmeas _ (hu k)).aestronglyMeasurable) (integrable_const A)
      (fun k ↦ ae_of_all μ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdd _ (hu k) x))
      (ae_of_all μ hu_lim)
  obtain ⟨k, hk⟩ := (((hemp.sub hint).abs).eventually (Ioi_mem_nhds hgt)).exists
  exact ⟨u k, hu k, hk⟩

private lemma bousquet_image_tail_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {𝒟 : Set (α → ℝ)} (hcnt : 𝒟.Countable) (hne : 𝒟.Nonempty)
    (T : (α → ℝ) → (α → ℝ)) (hmeas : ∀ f ∈ 𝒟, Measurable (T f))
    {A v E u : ℝ} (hA : 0 < A) (hbdd : ∀ f ∈ 𝒟, ∀ x, |T f x| ≤ A)
    (hvar : ∀ f ∈ 𝒟, ∫ x, (T f x) ^ 2 ∂μ ≤ v)
    (hrad : 2 * absPopulationRademacherComplexity (Fin n) μ (T '' 𝒟) ≤ E) (hu : E < u) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ f ∈ 𝒟, |empiricalExpectation ω (T f) - ∫ x, T f x ∂μ| > u } ≤
      Real.exp (-((n : ℝ) * (u - E) ^ 2 / (2 * (v + 4 * A * E) + (4 / 3) * A * (u - E)))) := by
  have heq : { ω : Fin n → α | ∃ f ∈ 𝒟, |empiricalExpectation ω (T f) - ∫ x, T f x ∂μ| > u } =
      { ω : Fin n → α | ∃ h ∈ T '' 𝒟, |empiricalExpectation ω h - ∫ x, h x ∂μ| > u } := by
    ext ω; exact ⟨fun ⟨f, hf, hgt⟩ ↦ ⟨T f, mem_image_of_mem T hf, hgt⟩,
      fun ⟨_, ⟨f, hf, rfl⟩, hgt⟩ ↦ ⟨f, hf, hgt⟩⟩
  rw [heq]
  exact bousquet_countable_class_tail_le μ hn (hcnt.image T) (hne.image T)
    (by rintro _ ⟨f, hf, rfl⟩; exact hmeas f hf) hA
    (by rintro _ ⟨f, hf, rfl⟩ x; exact hbdd f hf x)
    (by rintro _ ⟨f, hf, rfl⟩; exact hvar f hf) hrad hu

private lemma exists_dyadic_shell_nat_find {r r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ k : ℕ, (k = 0 ∨ (2 : ℝ) ^ (k - 1) * r₀ < r) ∧ r ≤ (2 : ℝ) ^ k * r₀ := by
  have hex_k : ∃ k : ℕ, r ≤ (2 : ℝ) ^ k * r₀ := by
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
      one_lt_two).atTop_mul_const hr₀) r).exists
    exact ⟨k, hk⟩
  classical
  let k₀ : ℕ := Nat.find hex_k
  refine ⟨k₀, ?_, Nat.find_spec hex_k⟩
  rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
  · exact Or.inl hk0
  · exact Or.inr (lt_of_not_ge (Nat.find_min hex_k (Nat.sub_lt hkpos zero_lt_one)))

/-- **Linear / multiplier localized concentration inequality** (one-step radial rescaling):
for a star-shaped, pointwise-separable, measurable class $\mathcal{F}_0$ bounded by $B > 0$,
a measurable multiplier $a$ with $|a(x)| \le M$ ($M > 0$), sample size $n \ge 1$, and a star
critical radius $\delta$ of $(\mu, n, \mathcal{F}_0)$,
$$P^{\otimes n}\Bigl(\exists f \in \mathcal{F}_0 :
  \bigl|\hat{P}_X(a f) - P(a f)\bigr| > 9 M \delta \max(\delta, \|f\|_{L^2(\mu)})\Bigr)
  \le \exp\!\left(-\frac{n \delta^2}{2(1 + 9 B)}\right).$$ -/
theorem measureReal_iSup_linear_localized_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ₀ : Set (α → ℝ)} (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {a : α → ℝ} (ha_meas : Measurable a) {M : ℝ} (hM : 0 < M) (ha_bdd : ∀ x, |a x| ≤ M)
    {δ : ℝ} (hcrit : IsStarCriticalRadius μ n ℱ₀ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ f ∈ ℱ₀,
          |empiricalExpectation ω (fun x ↦ a x * f x) - ∫ x, a x * f x ∂μ| >
            9 * M * δ * max δ (l2Norm μ f) } ≤
      1 * Real.exp (-(1 / (2 * (1 + 9 * B))) * (n : ℝ) * δ ^ 2) := by
  rcases ℱ₀.eq_empty_or_nonempty with rfl | hℱ₀
  · have hemp : { ω : Fin n → α | ∃ f ∈ (∅ : Set (α → ℝ)),
        |empiricalExpectation ω (fun x ↦ a x * f x) - ∫ x, a x * f x ∂μ| >
          9 * M * δ * max δ (l2Norm μ f) } = ∅ := by ext; simp
    rw [hemp, measureReal_empty]; positivity
  have hδ : 0 < δ := hcrit.1
  let ℱ_δ : Set (α → ℝ) := { g ∈ ℱ₀ | l2Norm μ g ≤ δ }
  have h0_mem : (0 : α → ℝ) ∈ ℱ_δ := by
    obtain ⟨f₀, hf₀⟩ := hℱ₀
    exact ⟨by simpa using hstar 0 (left_mem_Icc.mpr zero_le_one) f₀ hf₀, by simp [hδ.le]⟩
  obtain ⟨𝒟₀, h𝒟₀_sub, h𝒟₀_cnt, h𝒟₀_lim⟩ :=
    hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar hsep hmeas hbdd hδ
  let 𝒟 : Set (α → ℝ) := insert 0 𝒟₀
  let T : (α → ℝ) → (α → ℝ) := fun g x ↦ a x * g x
  have h𝒟_sub : 𝒟 ⊆ ℱ_δ := insert_subset h0_mem h𝒟₀_sub
  have hT_bdd : ∀ g ∈ ℱ_δ, ∀ x, |T g x| ≤ M * B := fun g hg x ↦ by
    rw [abs_mul]; exact mul_le_mul (ha_bdd x) (hbdd g hg.1 x) (abs_nonneg _) hM.le
  have hT_var : ∀ g ∈ 𝒟, ∫ x, (T g x) ^ 2 ∂μ ≤ M ^ 2 * δ ^ 2 := fun g hg ↦ by
    have hg_δ := h𝒟_sub hg
    have hg2 := integrable_sq_of_meas_bdd μ (hmeas g hg_δ.1) (hbdd g hg_δ.1)
    have hag2 := integrable_sq_of_meas_bdd μ (ha_meas.mul (hmeas g hg_δ.1)) (hT_bdd g hg_δ)
    calc ∫ x, (a x * g x) ^ 2 ∂μ
        ≤ ∫ x, M ^ 2 * (g x) ^ 2 ∂μ := integral_mono hag2 (hg2.const_mul (M ^ 2)) fun x ↦ by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right
              ((sq_abs (a x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (ha_bdd x) 2))
              (sq_nonneg _)
      _ = M ^ 2 * (l2Norm μ g) ^ 2 := by rw [integral_const_mul, l2Norm_sq]
      _ ≤ M ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (l2Norm_nonneg μ g) hg_δ.2 2) (sq_nonneg M)
  have hlip_a : ∀ y u v, |a y * u - a y * v| ≤ M * |u - v| := fun y u v ↦ by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (ha_bdd y) (abs_nonneg _)
  have hcontr := absPopulationRademacherComplexity_comp_pointwise_lipschitz_le μ n
    (hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar hsep hmeas hbdd hδ)
    (fun g hg ↦ hmeas g hg.1) hB.le (fun g hg ↦ hbdd g hg.1) hM.le (fun y u ↦ a y * u)
    (fun g hg ↦ ha_meas.mul (hmeas g hg.1)) hlip_a (fun _ ↦ mul_zero _)
  have hsep_img : HasCountablePointwiseDense (T '' ℱ_δ) := by
    refine ⟨T '' 𝒟₀, image_mono h𝒟₀_sub, h𝒟₀_cnt.image T, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hu_lim⟩ := h𝒟₀_lim g hg
    exact ⟨fun k ↦ T (u k), fun k ↦ mem_image_of_mem T (hu k),
      fun x ↦ tendsto_const_nhds.mul (hu_lim x)⟩
  have hmono := absPopulationRademacherComplexity_mono_of_pointwiseDense μ n (image_mono h𝒟_sub)
    (HasCountablePointwiseDense.of_countable ((h𝒟₀_cnt.insert 0).image T))
    (by rintro _ ⟨g, hg, rfl⟩; exact ha_meas.mul (hmeas g (h𝒟_sub hg).1)) hsep_img
    (by rintro _ ⟨g, hg, rfl⟩; exact ha_meas.mul (hmeas g hg.1))
    (mul_nonneg hM.le hB.le) (by rintro _ ⟨g, hg, rfl⟩ x; exact hT_bdd g hg x)
  have hrad_𝒟 : 2 * absPopulationRademacherComplexity (Fin n) μ (T '' 𝒟) ≤ 4 * M * δ ^ 2 := by
    calc 2 * absPopulationRademacherComplexity (Fin n) μ (T '' 𝒟)
        ≤ 2 * (2 * M * absPopulationRademacherComplexity (Fin n) μ ℱ_δ) :=
          mul_le_mul_of_nonneg_left (hmono.trans hcontr) zero_le_two
      _ ≤ 2 * (2 * M * δ ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcrit.2 (by positivity)) zero_le_two
      _ = 4 * M * δ ^ 2 := by ring
  have hsub : { ω : Fin n → α | ∃ f ∈ ℱ₀,
        |empiricalExpectation ω (fun x ↦ a x * f x) - ∫ x, a x * f x ∂μ| >
          9 * M * δ * max δ (l2Norm μ f) } ⊆
      { ω : Fin n → α |
        ∃ g ∈ 𝒟, |empiricalExpectation ω (T g) - ∫ x, T g x ∂μ| > 9 * M * δ ^ 2 } := by
    intro ω ⟨f, hf, hgt⟩
    let r : ℝ := max δ (l2Norm μ f)
    have hr : 0 < r := hδ.trans_le (le_max_left δ _)
    let γ : ℝ := δ / r
    let g : α → ℝ := γ • f
    have hg_mem : g ∈ ℱ_δ := by
      refine ⟨hstar γ ⟨div_nonneg hδ.le hr.le, (div_le_one hr).mpr (le_max_left δ _)⟩ f hf, ?_⟩
      rw [l2Norm_smul, abs_of_pos (div_pos hδ hr)]
      exact (mul_le_mul_of_nonneg_left (le_max_right δ _) (div_nonneg hδ.le hr.le)).trans_eq
        (div_mul_cancel₀ δ hr.ne')
    have hscale : |empiricalExpectation ω (T g) - ∫ x, T g x ∂μ| > 9 * M * δ ^ 2 := by
      have heq_emp : empiricalExpectation ω (T g) =
          γ * empiricalExpectation ω (fun x ↦ a x * f x) := by
        rw [← empiricalExpectation_const_mul]; congr 1; ext x
        dsimp only [T, g]; simp [mul_left_comm]
      have heq_int : ∫ x, T g x ∂μ = γ * ∫ x, a x * f x ∂μ := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
        dsimp only [T, g]; simp [mul_left_comm]
      rw [heq_emp, heq_int, ← mul_sub, abs_mul, abs_of_pos (div_pos hδ hr)]
      calc (δ / r) * |empiricalExpectation ω (fun x ↦ a x * f x) - ∫ x, a x * f x ∂μ|
          > (δ / r) * (9 * M * δ * r) := mul_lt_mul_of_pos_left hgt (div_pos hδ hr)
        _ = 9 * M * δ ^ 2 := by field_simp [hr.ne']
    obtain ⟨u, hu, hu_lim⟩ := h𝒟₀_lim g hg_mem
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_seq_approx_excess μ
      (by rintro _ ⟨u', hu', rfl⟩; exact ha_meas.mul (hmeas u' (h𝒟_sub hu').1))
      (by rintro _ ⟨u', hu', rfl⟩ x; exact hT_bdd u' (h𝒟_sub hu') x)
      ⟨fun k ↦ T (u k), fun k ↦ mem_image_of_mem T (mem_insert_of_mem 0 (hu k)),
        fun x ↦ tendsto_const_nhds.mul (hu_lim x)⟩ hscale
    exact ⟨v, hv, hv_gt⟩
  have hbous := bousquet_image_tail_le μ hn (h𝒟₀_cnt.insert 0) ⟨0, mem_insert 0 _⟩ T
    (fun g hg ↦ ha_meas.mul (hmeas g (h𝒟_sub hg).1)) (mul_pos hM hB)
    (fun g hg x ↦ hT_bdd g (h𝒟_sub hg) x) hT_var hrad_𝒟 (u := 9 * M * δ ^ 2)
    (by nlinarith [hM, sq_pos_of_pos hδ])
  refine (measureReal_mono hsub).trans (hbous.trans ?_)
  rw [one_mul]; refine Real.exp_le_exp.mpr ?_
  have hdiff : 9 * M * δ ^ 2 - 4 * M * δ ^ 2 = 5 * M * δ ^ 2 := by ring
  rw [hdiff]
  have hden_pos : 0 < 2 * (M ^ 2 * δ ^ 2 + 4 * (M * B) * (4 * M * δ ^ 2)) +
      (4 / 3) * (M * B) * (5 * M * δ ^ 2) := by positivity
  have hden_le : 2 * (M ^ 2 * δ ^ 2 + 4 * (M * B) * (4 * M * δ ^ 2)) +
      (4 / 3) * (M * B) * (5 * M * δ ^ 2) ≤ (25 * M ^ 2 * δ ^ 2) * (2 * (1 + 9 * B)) := by
    have h1 : 2 * (M ^ 2 * δ ^ 2 + 4 * (M * B) * (4 * M * δ ^ 2)) +
        (4 / 3) * (M * B) * (5 * M * δ ^ 2) =
        M ^ 2 * δ ^ 2 * (2 + (116 / 3) * B) := by ring
    have h2 : 25 * M ^ 2 * δ ^ 2 * (2 * (1 + 9 * B)) =
        M ^ 2 * δ ^ 2 * (50 + 450 * B) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by linarith [hB]) (by positivity)
  have hquot : (1 / (2 * (1 + 9 * B))) * (n : ℝ) * δ ^ 2 ≤
      (n : ℝ) * (5 * M * δ ^ 2) ^ 2 /
        (2 * (M ^ 2 * δ ^ 2 + 4 * (M * B) * (4 * M * δ ^ 2)) +
          (4 / 3) * (M * B) * (5 * M * δ ^ 2)) := by
    calc (1 / (2 * (1 + 9 * B))) * (n : ℝ) * δ ^ 2
        = (n : ℝ) * (5 * M * δ ^ 2) ^ 2 / ((25 * M ^ 2 * δ ^ 2) * (2 * (1 + 9 * B))) := by
          field_simp [hM.ne', hδ.ne', (by positivity : (0 : ℝ) < 1 + 9 * B).ne']; norm_num
      _ ≤ (n : ℝ) * (5 * M * δ ^ 2) ^ 2 /
            (2 * (M ^ 2 * δ ^ 2 + 4 * (M * B) * (4 * M * δ ^ 2)) +
              (4 / 3) * (M * B) * (5 * M * δ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  linarith

private def sqClip (B u : ℝ) : ℝ := (max (-B) (min B u)) ^ 2

private lemma sqClip_zero {B : ℝ} (hB : 0 ≤ B) : sqClip B 0 = 0 := by
  simp [sqClip, min_eq_right hB, max_eq_right (neg_nonpos.mpr hB)]

private lemma sqClip_eq_sq {B u : ℝ} (hu : |u| ≤ B) : sqClip B u = u ^ 2 := by
  have h := abs_le.mp hu; simp [sqClip, min_eq_right h.2, max_eq_right h.1]

private lemma sqClip_lipschitz {B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    |sqClip B u - sqClip B v| ≤ 2 * B * |u - v| := by
  let c : ℝ → ℝ := fun t ↦ max (-B) (min B t)
  have hc_bdd : ∀ t, |c t| ≤ B := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmin : ∀ a b : ℝ, |min B a - min B b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 : ∀ x y : ℝ, min B x - min B y ≤ |x - y| := fun x y ↦ by
      rcases le_total B y with hBy | hyB
      · rw [min_eq_left hBy]; linarith [min_le_left B x, abs_nonneg (x - y)]
      · rw [min_eq_right hyB]; linarith [min_le_right B x, (abs_le.mp (le_refl |x - y|)).2]
    exact ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩
  have hmax : ∀ a b : ℝ, |max (-B) a - max (-B) b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 : ∀ x y : ℝ, max (-B) x - max (-B) y ≤ |x - y| := fun x y ↦ by
      rcases le_total (-B) x with hBx | hxB
      · rw [max_eq_right hBx]; linarith [le_max_right (-B) y, (abs_le.mp (le_refl |x - y|)).2]
      · rw [max_eq_left hxB]; linarith [le_max_left (-B) y, abs_nonneg (x - y)]
    exact ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩
  dsimp only [sqClip]
  have hdiff : (c u) ^ 2 - (c v) ^ 2 = (c u + c v) * (c u - c v) := by ring
  rw [hdiff, abs_mul]
  exact mul_le_mul (by linarith [abs_add_le (c u) (c v), hc_bdd u, hc_bdd v])
    ((hmax _ _).trans (hmin u v)) (abs_nonneg _) (by positivity)

private lemma sq_ball_shell_tail_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ₀ : Set (α → ℝ)} (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ)
    (hrad : absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } ≤
      δ ^ 2 / max 1 B) (k : ℕ) :
    let r₀ : ℝ := 128 * δ
    let u_k : ℝ := (1 / 8) * (4 : ℝ) ^ k * r₀ ^ 2
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ g ∈ ℱ₀, l2Norm μ g ≤ (2 : ℝ) ^ k * r₀ ∧
          |empiricalExpectation ω (fun x ↦ (g x) ^ 2) - ∫ x, (g x) ^ 2 ∂μ| > u_k } ≤
      Real.exp (-20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)) := by
  intro r₀ u_k
  rcases ℱ₀.eq_empty_or_nonempty with rfl | hℱ₀
  · have hemp : { ω : Fin n → α | ∃ g ∈ (∅ : Set (α → ℝ)), l2Norm μ g ≤ (2 : ℝ) ^ k * r₀ ∧
        |empiricalExpectation ω (fun x ↦ (g x) ^ 2) - ∫ x, (g x) ^ 2 ∂μ| > u_k } = ∅ := by
      ext; simp
    rw [hemp, measureReal_empty]; positivity
  let R : ℝ := (2 : ℝ) ^ k * r₀
  have hR_pos : 0 < R := by positivity
  have hδR : δ ≤ R := by
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp only [R, r₀]; nlinarith
  let ℱ_R : Set (α → ℝ) := { g ∈ ℱ₀ | l2Norm μ g ≤ R }
  have h0_mem : (0 : α → ℝ) ∈ ℱ_R := by
    obtain ⟨f₀, hf₀⟩ := hℱ₀
    exact ⟨by simpa using hstar 0 (left_mem_Icc.mpr zero_le_one) f₀ hf₀, by simp [hR_pos.le]⟩
  obtain ⟨𝒟₀, h𝒟₀_sub, h𝒟₀_cnt, h𝒟₀_lim⟩ :=
    hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar hsep hmeas hbdd hR_pos
  let 𝒟 : Set (α → ℝ) := insert 0 𝒟₀
  let T : (α → ℝ) → (α → ℝ) := fun g x ↦ (g x) ^ 2
  have h𝒟_sub : 𝒟 ⊆ ℱ_R := insert_subset h0_mem h𝒟₀_sub
  have hT_bdd : ∀ g ∈ ℱ_R, ∀ x, |T g x| ≤ B ^ 2 := fun g hg x ↦ by
    dsimp only [T]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd g hg.1 x) 2
  have hT_var : ∀ g ∈ 𝒟, ∫ x, (T g x) ^ 2 ∂μ ≤ B ^ 2 * R ^ 2 := fun g hg ↦ by
    have hg_R := h𝒟_sub hg
    have hg2 := integrable_sq_of_meas_bdd μ (hmeas g hg_R.1) (hbdd g hg_R.1)
    have hg4 := integrable_sq_of_meas_bdd μ ((hmeas g hg_R.1).pow_const 2) (hT_bdd g hg_R)
    calc ∫ x, (T g x) ^ 2 ∂μ
        ≤ ∫ x, B ^ 2 * (g x) ^ 2 ∂μ := integral_mono hg4 (hg2.const_mul (B ^ 2)) fun x ↦ by
            dsimp only [T]; rw [sq ((g x) ^ 2)]
            exact mul_le_mul_of_nonneg_right
              ((sq_abs (g x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hbdd g hg_R.1 x) 2))
              (sq_nonneg _)
      _ = B ^ 2 * (l2Norm μ g) ^ 2 := by rw [integral_const_mul, l2Norm_sq]
      _ ≤ B ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (l2Norm_nonneg μ g) hg_R.2 2) (sq_nonneg B)
  have himg_eq : T '' ℱ_R = (fun g x ↦ sqClip B (g x)) '' ℱ_R := by
    ext h; constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, funext fun x ↦ by dsimp only [T]; exact sqClip_eq_sq (hbdd g hg.1 x)⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, funext fun x ↦ by dsimp only [T]; exact (sqClip_eq_sq (hbdd g hg.1 x)).symm⟩
  have hcontr : absPopulationRademacherComplexity (Fin n) μ (T '' ℱ_R) ≤
      2 * (2 * B) * absPopulationRademacherComplexity (Fin n) μ ℱ_R := by
    rw [himg_eq]
    exact absPopulationRademacherComplexity_comp_pointwise_lipschitz_le μ n
      (hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar hsep hmeas hbdd hR_pos)
      (fun g hg ↦ hmeas g hg.1) hB.le (fun g hg ↦ hbdd g hg.1) (by positivity)
      (fun _ u ↦ sqClip B u)
      (fun g hg ↦ ((measurable_const.max (measurable_const.min (hmeas g hg.1))).pow_const 2))
      (fun _ u v ↦ sqClip_lipschitz hB.le u v) (fun _ ↦ sqClip_zero hB.le)
  have hball_R : absPopulationRademacherComplexity (Fin n) μ ℱ_R ≤ R * δ / max 1 B := by
    calc absPopulationRademacherComplexity (Fin n) μ ℱ_R
        ≤ (R / δ) * absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } :=
          absPopulationRademacherComplexity_l2Ball_le_mul μ n hstar hsep hmeas hB.le hbdd hδ hδR
      _ ≤ (R / δ) * (δ ^ 2 / max 1 B) :=
          mul_le_mul_of_nonneg_left hrad (div_nonneg hR_pos.le hδ.le)
      _ = R * δ / max 1 B := by field_simp [hδ.ne']
  have hsep_img : HasCountablePointwiseDense (T '' ℱ_R) := by
    refine ⟨T '' 𝒟₀, image_mono h𝒟₀_sub, h𝒟₀_cnt.image T, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hu_lim⟩ := h𝒟₀_lim g hg
    exact ⟨fun m ↦ T (u m), fun m ↦ mem_image_of_mem T (hu m), fun x ↦ (hu_lim x).pow 2⟩
  have hmono := absPopulationRademacherComplexity_mono_of_pointwiseDense μ n (image_mono h𝒟_sub)
    (HasCountablePointwiseDense.of_countable ((h𝒟₀_cnt.insert 0).image T))
    (by rintro _ ⟨g, hg, rfl⟩; exact (hmeas g (h𝒟_sub hg).1).pow_const 2) hsep_img
    (by rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg.1).pow_const 2) (sq_nonneg B)
    (by rintro _ ⟨g, hg, rfl⟩ x; exact hT_bdd g hg x)
  have hrad_𝒟 : 2 * absPopulationRademacherComplexity (Fin n) μ (T '' 𝒟) ≤ (1 / 2) * u_k := by
    have hB_div : B / max 1 B ≤ 1 := (div_le_one (zero_lt_one.trans_le (le_max_left 1 B))).mpr
      (le_max_right 1 B)
    have h2_le_4 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ zero_le_two (by norm_num) k
    calc 2 * absPopulationRademacherComplexity (Fin n) μ (T '' 𝒟)
        ≤ 2 * (2 * (2 * B) * absPopulationRademacherComplexity (Fin n) μ ℱ_R) :=
          mul_le_mul_of_nonneg_left (hmono.trans hcontr) zero_le_two
      _ ≤ 8 * B * (R * δ / max 1 B) := by
          linarith [mul_le_mul_of_nonneg_left hball_R (show 0 ≤ 8 * B by positivity)]
      _ = 8 * (B / max 1 B) * R * δ := by ring
      _ ≤ 8 * 1 * R * δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_div (by norm_num)) hR_pos.le)
            hδ.le
      _ = 8 * (2 : ℝ) ^ k * r₀ * δ := by dsimp only [R]; ring
      _ ≤ 8 * (4 : ℝ) ^ k * r₀ * δ := by nlinarith
      _ = (1 / 2) * u_k := by dsimp only [u_k, r₀]; ring
  have hsub : { ω : Fin n → α | ∃ g ∈ ℱ₀, l2Norm μ g ≤ R ∧
        |empiricalExpectation ω (fun x ↦ (g x) ^ 2) - ∫ x, (g x) ^ 2 ∂μ| > u_k } ⊆
      { ω : Fin n → α |
        ∃ g ∈ 𝒟, |empiricalExpectation ω (T g) - ∫ x, T g x ∂μ| > u_k } := by
    intro ω ⟨g, hg, hgR, hgt⟩
    obtain ⟨u, hu, hu_lim⟩ := h𝒟₀_lim g ⟨hg, hgR⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_seq_approx_excess μ
      (by rintro _ ⟨u', hu', rfl⟩; exact (hmeas u' (h𝒟_sub hu').1).pow_const 2)
      (by rintro _ ⟨u', hu', rfl⟩ x; exact hT_bdd u' (h𝒟_sub hu') x)
      ⟨fun m ↦ T (u m), fun m ↦ mem_image_of_mem T (mem_insert_of_mem 0 (hu m)),
        fun x ↦ (hu_lim x).pow 2⟩ hgt
    exact ⟨v, hv, hv_gt⟩
  have hu_pos : 0 < u_k := by dsimp only [u_k, r₀]; positivity
  have hbous := bousquet_image_tail_le μ hn (h𝒟₀_cnt.insert 0) ⟨0, mem_insert 0 _⟩ T
    (fun g hg ↦ (hmeas g (h𝒟_sub hg).1).pow_const 2) (sq_pos_of_pos hB)
    (fun g hg x ↦ hT_bdd g (h𝒟_sub hg) x) hT_var hrad_𝒟 (u := u_k) (by linarith)
  refine (measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ μ) _)).trans
    (hbous.trans (Real.exp_le_exp.mpr ?_))
  have hdiff : u_k - (1 / 2) * u_k = (1 / 2) * u_k := by ring
  rw [hdiff]
  have hden_pos : 0 < 2 * (B ^ 2 * R ^ 2 + 4 * B ^ 2 * ((1 / 2) * u_k)) +
      (4 / 3) * B ^ 2 * ((1 / 2) * u_k) := by positivity
  have hR_sq : R ^ 2 = (4 : ℝ) ^ k * r₀ ^ 2 := by
    dsimp only [R]; rw [mul_pow, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have hden_le : 2 * (B ^ 2 * R ^ 2 + 4 * B ^ 2 * ((1 / 2) * u_k)) +
      (4 / 3) * B ^ 2 * ((1 / 2) * u_k) ≤ 3 * (1 + B ^ 2) * (4 : ℝ) ^ k * r₀ ^ 2 := by
    have h1 : 2 * (B ^ 2 * R ^ 2 + 4 * B ^ 2 * ((1 / 2) * u_k)) +
        (4 / 3) * B ^ 2 * ((1 / 2) * u_k) = (31 / 12) * B ^ 2 * (4 : ℝ) ^ k * r₀ ^ 2 := by
      rw [hR_sq]; dsimp only [u_k]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg B]) (by positivity)) (by positivity)
  have hquot : 20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) ≤
      (n : ℝ) * ((1 / 2) * u_k) ^ 2 /
        (2 * (B ^ 2 * R ^ 2 + 4 * B ^ 2 * ((1 / 2) * u_k)) +
          (4 / 3) * B ^ 2 * ((1 / 2) * u_k)) := by
    have hnum_eq : (n : ℝ) * ((1 / 2) * u_k) ^ 2 =
        (64 : ℝ) * ((4 : ℝ) ^ k) ^ 2 * (n : ℝ) * δ ^ 2 * r₀ ^ 2 := by dsimp only [u_k, r₀]; ring
    have h1B : (0 : ℝ) < 1 + B ^ 2 := by positivity
    have hr0_ne : r₀ ≠ 0 := by dsimp only [r₀]; positivity
    have h4k_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    calc 20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)
        ≤ (64 / 3) * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) := by gcongr; norm_num
      _ = (n : ℝ) * ((1 / 2) * u_k) ^ 2 / (3 * (1 + B ^ 2) * (4 : ℝ) ^ k * r₀ ^ 2) := by
          rw [hnum_eq]; field_simp [h1B.ne', hr0_ne, h4k_ne]
      _ ≤ (n : ℝ) * ((1 / 2) * u_k) ^ 2 /
            (2 * (B ^ 2 * R ^ 2 + 4 * B ^ 2 * ((1 / 2) * u_k)) +
              (4 / 3) * B ^ 2 * ((1 / 2) * u_k)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hneg_eq : -20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) =
      -(20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)) := by ring
  rw [hneg_eq]; exact neg_le_neg hquot

private lemma pow_four_ge_succ (k : ℕ) : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]

private lemma measureReal_iUnion_nat_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {E : ℕ → Set Ω} {f : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hE : ∀ k, P.real (E k) ≤ f k) (hsum : ∑' k : ℕ, ENNReal.ofReal (f k) ≤ ENNReal.ofReal S) :
    P.real (⋃ k : ℕ, E k) ≤ S := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hS ((measure_iUnion_le E).trans ?_)
  exact (tsum_le_tsum fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E k))).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hE k))).trans hsum

private lemma tsum_ofReal_exp_geom (a r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (-a) * r ^ k) ≤
      ENNReal.ofReal (Real.exp (-a) / (1 - r)) := by
  have heq : (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-a) * r ^ k)) =
      fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal r) ^ k := by
    ext k; rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow hr0]
  rw [heq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← div_eq_mul_inv]

/-- **Quadratic / uniform empirical $L^2$ norm localized concentration inequality** (via dyadic
peeling with $4^k$ variance growth):
if $\mathcal{F}_0$ is star-shaped around $0$, pointwise-separable, measurable, bounded by $B > 0$,
and $\mathfrak{R}_{[n], \mu}^{\mathrm{abs}}(\{f \in \mathcal{F}_0 : \|f\|_{L^2(\mu)} \le \delta\})
\le \delta^2 / \max(1, B)$, then
$$P^{\otimes n}\Bigl(\exists f \in \mathcal{F}_0 :
  \bigl|\hat{P}_X(f^2) - P(f^2)\bigr| > \tfrac{1}{2}\|f\|_{L^2(\mu)}^2 + 2048\,\delta^2\Bigr)
  \le 2 \exp\!\left(-\frac{n \delta^2}{1 + B^2}\right).$$ -/
theorem measureReal_iSup_sq_localized_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ₀ : Set (α → ℝ)} (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ)
    (hrad : absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ } ≤
      δ ^ 2 / max 1 B) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ f ∈ ℱ₀,
          |empiricalExpectation ω (fun x ↦ (f x) ^ 2) - ∫ x, (f x) ^ 2 ∂μ| >
            (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * δ ^ 2 } ≤
      2 * Real.exp (-(1 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let x : ℝ := 20 * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)
  have hx_pos : 0 < x := by positivity
  by_cases hx_small : x ≤ Real.log 2
  · have hexp_ge : 1 ≤ 2 * Real.exp (-(1 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)) := by
      have harg : -Real.log 2 ≤ -(1 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) := by
        have : -(1 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) = -(x / 20) := by dsimp only [x]; ring
        rw [this]; linarith
      calc (1 : ℝ) = 2 * Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
        _ ≤ 2 * Real.exp (-(1 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) zero_le_two
    exact measureReal_le_one.trans hexp_ge
  · push Not at hx_small
    let r₀ : ℝ := 128 * δ
    have hr₀_pos : 0 < r₀ := by positivity
    let u_k : ℕ → ℝ := fun k ↦ (1 / 8) * (4 : ℝ) ^ k * r₀ ^ 2
    let E : ℕ → Set (Fin n → α) := fun k ↦
      { ω | ∃ g ∈ ℱ₀, l2Norm μ g ≤ (2 : ℝ) ^ k * r₀ ∧
        |empiricalExpectation ω (fun x ↦ (g x) ^ 2) - ∫ x, (g x) ^ 2 ∂μ| > u_k k }
    have hsub : { ω | ∃ f ∈ ℱ₀,
          |empiricalExpectation ω (fun x ↦ (f x) ^ 2) - ∫ x, (f x) ^ 2 ∂μ| >
            (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * δ ^ 2 } ⊆ ⋃ k : ℕ, E k := by
      intro ω ⟨f, hf, hgt⟩
      have hex_k : ∃ k : ℕ, l2Norm μ f ≤ (2 : ℝ) ^ k * r₀ := by
        obtain ⟨k, hk⟩ := (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
          one_lt_two).atTop_mul_const hr₀_pos) (l2Norm μ f)).exists
        exact ⟨k, hk⟩
      classical
      let k₀ : ℕ := Nat.find hex_k
      refine mem_iUnion.mpr ⟨k₀, f, hf, Nat.find_spec hex_k, ?_⟩
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
      · have hu0 : u_k k₀ = 2048 * δ ^ 2 := by simp [u_k, r₀, hk0]; ring
        linarith [sq_nonneg (l2Norm μ f)]
      · have hprev : (2 : ℝ) ^ (k₀ - 1) * r₀ < l2Norm μ f :=
          lt_of_not_ge (Nat.find_min hex_k (Nat.sub_lt hkpos zero_lt_one))
        have hsq_gt := pow_lt_pow_left₀ hprev (by positivity) two_ne_zero
        have h4_eq : ((2 : ℝ) ^ (k₀ - 1) * r₀) ^ 2 = (1 / 4) * (4 : ℝ) ^ k₀ * r₀ ^ 2 := by
          have hk_eq : k₀ = (k₀ - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
          conv_rhs => rw [hk_eq, pow_succ]
          rw [mul_pow, show ((2 : ℝ) ^ (k₀ - 1)) ^ 2 = (4 : ℝ) ^ (k₀ - 1) by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
        have hhalf : (1 / 8) * (4 : ℝ) ^ k₀ * r₀ ^ 2 < (1 / 2) * (l2Norm μ f) ^ 2 := by linarith
        have hpos_d : 0 ≤ 2048 * δ ^ 2 := by positivity
        dsimp only [u_k]; linarith
    have hE_le : ∀ k : ℕ, Pn.real (E k) ≤ Real.exp (-(x / 20)) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      refine (sq_ball_shell_tail_le μ hn hstar hsep hmeas hB hbdd hδ hrad k).trans ?_
      have harg : -20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) ≤
          -(x / 20) - Real.log 2 * (k : ℝ) := by
        have heq1 : -20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2) = -(x * (4 : ℝ) ^ k) := by
          dsimp only [x]; ring
        rw [heq1]
        have h1 : x * ((k : ℝ) + 1) ≤ x * (4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_four_ge_succ k) hx_pos.le
        have h2 : Real.log 2 * (k : ℝ) ≤ x * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hx_small.le (Nat.cast_nonneg k)
        linarith
      calc Real.exp (-20 * (4 : ℝ) ^ k * (n : ℝ) * δ ^ 2 / (1 + B ^ 2))
          ≤ Real.exp (-(x / 20) - Real.log 2 * (k : ℝ)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (-(x / 20)) * (1 / 2 : ℝ) ^ k := by
            have h2k : Real.exp (-(Real.log 2 * (k : ℝ))) = (1 / 2 : ℝ) ^ k := by
              rw [mul_comm (Real.log 2) (k : ℝ), Real.exp_neg, Real.exp_natCast_mul,
                Real.exp_log zero_lt_two, ← inv_pow, ← one_div]
            rw [sub_eq_add_neg, Real.exp_add, h2k]
    have hsum : ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(x / 20)) * (1 / 2 : ℝ) ^ k) ≤
        ENNReal.ofReal (2 * Real.exp (-(x / 20))) :=
      (tsum_ofReal_exp_geom (x / 20) (1 / 2) (by norm_num) (by norm_num)).trans_eq
        (congrArg ENNReal.ofReal (by ring))
    have h2eq : 2 * Real.exp (-(x / 20)) =
        2 * Real.exp (-(1 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B ^ 2)) := by
      congr 2; dsimp only [x]; ring
    rw [← h2eq]
    exact (measureReal_mono hsub).trans (measureReal_iUnion_nat_le Pn (by positivity) hE_le hsum)

/-- Star-critical-radius corollary of `measureReal_iSup_sq_localized_le` without requiring
the $1 / \max(1, B)$ scaling in the critical radius definition. -/
theorem measureReal_iSup_sq_localized_of_isStarCriticalRadius_le {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ₀ : Set (α → ℝ)} (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B)
    {δ : ℝ} (hcrit : IsStarCriticalRadius μ n ℱ₀ δ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ f ∈ ℱ₀,
          |empiricalExpectation ω (fun x ↦ (f x) ^ 2) - ∫ x, (f x) ^ 2 ∂μ| >
            (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * (max 1 B) ^ 2 * δ ^ 2 } ≤
      2 * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * δ ^ 2) := by
  let δ' : ℝ := δ * max 1 B
  have h1B : 1 ≤ max 1 B := le_max_left 1 B
  have hδ' : 0 < δ' := mul_pos hcrit.1 (zero_lt_one.trans_le h1B)
  have hrad' : absPopulationRademacherComplexity (Fin n) μ { f ∈ ℱ₀ | l2Norm μ f ≤ δ' } ≤
      δ' ^ 2 / max 1 B := by
    refine (absPopulationRademacherComplexity_l2Ball_le_mul_of_isStarCriticalRadius μ n hstar hsep
      hmeas hB.le hbdd hcrit (le_mul_of_one_le_right hcrit.1.le h1B)).trans_eq ?_
    have hm_ne : max 1 B ≠ 0 := (zero_lt_one.trans_le h1B).ne'
    dsimp only [δ']; field_simp [hm_ne]
  have hmain := measureReal_iSup_sq_localized_le μ hn hstar hsep hmeas hB hbdd hδ' hrad'
  have hrew : (fun ω : Fin n → α ↦ ∃ f ∈ ℱ₀,
        |empiricalExpectation ω (fun x ↦ (f x) ^ 2) - ∫ x, (f x) ^ 2 ∂μ| >
          (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * (max 1 B) ^ 2 * δ ^ 2) =
      fun ω ↦ ∃ f ∈ ℱ₀,
        |empiricalExpectation ω (fun x ↦ (f x) ^ 2) - ∫ x, (f x) ^ 2 ∂μ| >
          (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * δ' ^ 2 := by
    ext ω; dsimp only [δ']
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    have heq : (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * (max 1 B) ^ 2 * δ ^ 2 =
        (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * (δ * max 1 B) ^ 2 := by ring
    rw [heq]
  rw [hrew]
  refine hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hquot : (1 / 2 : ℝ) * (n : ℝ) * δ ^ 2 ≤ (1 : ℝ) * (n : ℝ) * δ' ^ 2 / (1 + B ^ 2) := by
    have hmax_sq : 1 + B ^ 2 ≤ 2 * (max 1 B) ^ 2 := by
      have h1_sq : (1 : ℝ) ^ 2 ≤ (max 1 B) ^ 2 := by
        rw [sq_le_sq, abs_of_pos zero_lt_one, abs_of_pos (zero_lt_one.trans_le h1B)]; exact h1B
      have hB_sq : B ^ 2 ≤ (max 1 B) ^ 2 := by
        rw [sq_le_sq, abs_of_pos hB, abs_of_pos (zero_lt_one.trans_le h1B)]; exact le_max_right 1 B
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    dsimp only [δ']; nlinarith [show 0 ≤ (n : ℝ) * δ ^ 2 by positivity]
  have hneg1 : -(1 : ℝ) * (n : ℝ) * δ' ^ 2 / (1 + B ^ 2) =
      -((1 : ℝ) * (n : ℝ) * δ' ^ 2 / (1 + B ^ 2)) := by ring
  rw [hneg1]; linarith

private lemma measurable_comp_of_lipschitz {α : Type*} [MeasurableSpace α]
    {ℓ : α → ℝ → ℝ} (hℓ_meas : ∀ u, Measurable (fun x ↦ ℓ x u))
    {L : ℝ} (hL : 0 < L) (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|)
    {f : α → ℝ} (hf : Measurable f) : Measurable (fun x ↦ ℓ x (f x)) := by
  let approx : ℕ → ℝ → ℝ := fun k y ↦ (⌊y * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k
  have hstep_meas : ∀ k : ℕ, Measurable (fun x ↦ ℓ x (approx k (f x))) := fun k ↦ by
    refine measurable_of_Iic fun c ↦ ?_
    have heq : { x | ℓ x (approx k (f x)) ≤ c } =
        ⋃ z : ℤ, (({ x | (z : ℝ) ≤ f x * (2 : ℝ) ^ k } ∩
          { x | f x * (2 : ℝ) ^ k < (z : ℝ) + 1 }) ∩
          { x | ℓ x ((z : ℝ) / (2 : ℝ) ^ k) ≤ c }) := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ⟨⌊f x * (2 : ℝ) ^ k⌋, Int.floor_eq_iff.mp rfl, hx⟩,
        fun ⟨z, hz, hx⟩ ↦ by simpa [approx, Int.floor_eq_iff.mpr hz] using hx⟩
    change MeasurableSet { x | ℓ x (approx k (f x)) ≤ c }
    rw [heq]
    exact MeasurableSet.iUnion fun z ↦
      ((measurableSet_le measurable_const (hf.mul_const _)).inter
        (measurableSet_lt (hf.mul_const _) measurable_const)).inter
        (measurableSet_le (hℓ_meas _) measurable_const)
  have htend : ∀ x, Tendsto (fun k ↦ ℓ x (approx k (f x))) atTop (𝓝 (ℓ x (f x))) := fun x ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun k : ℕ ↦ L * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul L
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
    rw [Real.norm_eq_abs]
    refine (hℓ_lip x (approx k (f x)) (f x)).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfl := Int.floor_le (f x * (2 : ℝ) ^ k)
    have hlt := Int.lt_floor_add_one (f x * (2 : ℝ) ^ k)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le]; dsimp only [approx]; rw [le_div_iff₀ h2k]
      have : (-(1 / 2 : ℝ) ^ k + f x) * (2 : ℝ) ^ k = -1 + f x * (2 : ℝ) ^ k := by
        rw [add_mul, neg_mul, one_div, inv_pow, inv_mul_cancel₀ h2k.ne']
      linarith
    · rw [sub_le_iff_le_add]; dsimp only [approx]; rw [div_le_iff₀ h2k]
      have : ((1 / 2 : ℝ) ^ k + f x) * (2 : ℝ) ^ k = 1 + f x * (2 : ℝ) ^ k := by
        rw [add_mul, one_div, inv_pow, inv_mul_cancel₀ h2k.ne']
      linarith
  exact measurable_of_tendsto_metrizable hstep_meas (tendsto_pi_nhds.mpr htend)

private lemma lipschitz_ball_shell_tail_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    {f₀ : α → ℝ} (hf₀ : f₀ ∈ ℱ)
    {ℓ : α → ℝ → ℝ} (hℓ_meas : ∀ u, Measurable (fun x ↦ ℓ x u))
    {L : ℝ} (hL : 0 < L) (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|)
    {δ : ℝ} (hcrit : IsCriticalRadius μ n ℱ δ) (k : ℕ) :
    let u_k : ℝ := 16 * L * (2 : ℝ) ^ k * δ ^ 2
    (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∃ f ∈ ℱ, l2Norm μ (f - f₀) ≤ (2 : ℝ) ^ k * δ ∧
          |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
            ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| > u_k } ≤
      Real.exp (-(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k)) := by
  intro u_k
  have hδ : 0 < δ := hcrit.1
  obtain ⟨𝒟_ℱ, h𝒟_ℱ_sub, h𝒟_ℱ_cnt, h𝒟_ℱ_lim⟩ := hsep
  let R_next : ℝ := (2 : ℝ) ^ (k + 1) * δ
  let 𝒟_base : Set (α → ℝ) := insert f₀ { u ∈ 𝒟_ℱ | l2Norm μ (u - f₀) ≤ R_next }
  have h𝒟_base_cnt : 𝒟_base.Countable :=
    Set.Countable.insert f₀ (Set.Countable.mono (fun _ h ↦ h.1) h𝒟_ℱ_cnt)
  have h𝒟_base_sub : 𝒟_base ⊆ { f ∈ ℱ | l2Norm μ (f - f₀) ≤ R_next } := by
    rintro u (rfl | ⟨hu, hur⟩)
    · exact ⟨hf₀, by simp [show 0 ≤ R_next by positivity]⟩
    · exact ⟨h𝒟_ℱ_sub hu, hur⟩
  let lossDiff : (α → ℝ) → (α → ℝ) := fun f x ↦ ℓ x (f x) - ℓ x (f₀ x)
  have hloss_meas : ∀ f ∈ ℱ, Measurable (lossDiff f) := fun f hf ↦
    (measurable_comp_of_lipschitz hℓ_meas hL hℓ_lip (hmeas f hf)).sub
      (measurable_comp_of_lipschitz hℓ_meas hL hℓ_lip (hmeas f₀ hf₀))
  have hloss_bdd : ∀ f ∈ ℱ, ∀ x, |lossDiff f x| ≤ 2 * L * B := fun f hf x ↦ by
    calc |ℓ x (f x) - ℓ x (f₀ x)| ≤ L * |f x - f₀ x| := hℓ_lip x (f x) (f₀ x)
      _ ≤ L * (2 * B) := mul_le_mul_of_nonneg_left
            (by linarith [abs_sub (f x) (f₀ x), hbdd f hf x, hbdd f₀ hf₀ x]) hL.le
      _ = 2 * L * B := by ring
  have h𝒟_var : ∀ f ∈ 𝒟_base, ∫ x, (lossDiff f x) ^ 2 ∂μ ≤ 4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 := by
    intro f hf
    have hf_sub := integrable_sq_of_meas_bdd μ (C := 2 * B)
      ((hmeas f (h𝒟_base_sub hf).1).sub (hmeas f₀ hf₀))
      (fun x ↦ by
        dsimp only [Pi.sub_apply]
        linarith [abs_sub (f x) (f₀ x), hbdd f (h𝒟_base_sub hf).1 x, hbdd f₀ hf₀ x])
    have hld_sq := integrable_sq_of_meas_bdd μ (hloss_meas f (h𝒟_base_sub hf).1)
      (hloss_bdd f (h𝒟_base_sub hf).1)
    have hR_sq : R_next ^ 2 = 4 * (4 : ℝ) ^ k * δ ^ 2 := by
      dsimp only [R_next]; rw [mul_pow, pow_succ (2 : ℝ) k, mul_pow,
        show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
    calc ∫ x, (lossDiff f x) ^ 2 ∂μ
        ≤ ∫ x, L ^ 2 * (f x - f₀ x) ^ 2 ∂μ := integral_mono hld_sq (hf_sub.const_mul (L ^ 2))
            fun x ↦ by
              rw [← mul_pow, ← sq_abs (lossDiff f x), ← sq_abs (L * (f x - f₀ x))]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((hℓ_lip x (f x) (f₀ x)).trans_eq (by rw [abs_mul, abs_of_pos hL])) 2
      _ = L ^ 2 * (l2Norm μ (f - f₀)) ^ 2 := by rw [integral_const_mul, l2Norm_sq]; congr 1
      _ ≤ L ^ 2 * R_next ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (l2Norm_nonneg μ _) (h𝒟_base_sub hf).2 2) (sq_nonneg L)
      _ = 4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 := by rw [hR_sq]; ring
  let ψ : α → ℝ → ℝ := fun y u ↦ ℓ y (f₀ y + u) - ℓ y (f₀ y)
  have hψ_lip : ∀ y u v, |ψ y u - ψ y v| ≤ L * |u - v| := fun y u v ↦ by
    dsimp only [ψ]; rw [sub_sub_sub_cancel_right]
    exact (hℓ_lip y (f₀ y + u) (f₀ y + v)).trans_eq (congrArg (fun t ↦ L * |t|) (by ring))
  let 𝒢_base : Set (α → ℝ) := (fun f : α → ℝ ↦ f - f₀) '' 𝒟_base
  have h𝒢_sub : 𝒢_base ⊆ { g ∈ symmStarHull ℱ | l2Norm μ g ≤ R_next } := by
    rintro _ ⟨f, hf, rfl⟩; exact ⟨sub_mem_symmStarHull (h𝒟_base_sub hf).1 hf₀, (h𝒟_base_sub hf).2⟩
  have hloss_eq : lossDiff '' 𝒟_base = (fun g y ↦ ψ y (g y)) '' 𝒢_base := by
    ext h; constructor
    · rintro ⟨f, hf, rfl⟩; refine ⟨f - f₀, mem_image_of_mem _ hf, funext fun y ↦ ?_⟩
      dsimp only [ψ, lossDiff, Pi.sub_apply]; rw [add_sub_cancel]
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; refine ⟨f, hf, funext fun y ↦ ?_⟩
      dsimp only [ψ, lossDiff, Pi.sub_apply]; rw [add_sub_cancel]
  have hcontr : absPopulationRademacherComplexity (Fin n) μ (lossDiff '' 𝒟_base) ≤
      2 * L * absPopulationRademacherComplexity (Fin n) μ 𝒢_base := by
    rw [hloss_eq]
    exact absPopulationRademacherComplexity_comp_pointwise_lipschitz_le μ n
      (HasCountablePointwiseDense.of_countable (h𝒟_base_cnt.image _))
      (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas f (h𝒟_base_sub hf).1).sub (hmeas f₀ hf₀))
      (C := 2 * B) (by positivity)
      (by rintro _ ⟨f, hf, rfl⟩ y
          dsimp only [Pi.sub_apply]
          linarith [abs_sub (f y) (f₀ y), hbdd f (h𝒟_base_sub hf).1 y, hbdd f₀ hf₀ y])
      hL.le ψ
      (by rintro _ ⟨f, hf, rfl⟩
          have heq : (fun y ↦ ψ y ((f - f₀) y)) = lossDiff f := by
            ext y; dsimp only [ψ, lossDiff, Pi.sub_apply]; rw [add_sub_cancel]
          rw [heq]; exact hloss_meas f (h𝒟_base_sub hf).1)
      hψ_lip (fun y ↦ by simp [ψ])
  have hball_R : absPopulationRademacherComplexity (Fin n) μ 𝒢_base ≤ R_next * δ := by
    have hstar_symm : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ g ∈ symmStarHull ℱ, γ • g ∈ symmStarHull ℱ :=
      fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg
    have hsep_symm := hasCountablePointwiseDense_symmStarHull ⟨𝒟_ℱ, h𝒟_ℱ_sub, h𝒟_ℱ_cnt, h𝒟_ℱ_lim⟩
    have hmeas_symm : ∀ g ∈ symmStarHull ℱ, Measurable g := fun _ hg ↦
      measurable_of_mem_symmStarHull hmeas hg
    have hbdd_symm : ∀ g ∈ symmStarHull ℱ, ∀ x, |g x| ≤ 2 * B := fun _ hg x ↦
      abs_le_of_mem_symmStarHull hbdd hg x
    have hδR : δ ≤ R_next := by
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      dsimp only [R_next]; nlinarith
    have hmono := absPopulationRademacherComplexity_mono_of_pointwiseDense μ n h𝒢_sub
      (HasCountablePointwiseDense.of_countable (h𝒟_base_cnt.image _))
      (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas f (h𝒟_base_sub hf).1).sub (hmeas f₀ hf₀))
      (hasCountablePointwiseDense_l2Ball_of_starShaped μ hstar_symm hsep_symm hmeas_symm
        hbdd_symm (by positivity))
      (fun g hg ↦ hmeas_symm g hg.1) (by positivity) (fun g hg ↦ hbdd_symm g hg.1)
    exact hmono.trans (absPopulationRademacherComplexity_l2Ball_le_mul_of_isStarCriticalRadius
      μ n hstar_symm hsep_symm hmeas_symm (by positivity) hbdd_symm hcrit hδR)
  have hrad_𝒟 : 2 * absPopulationRademacherComplexity (Fin n) μ (lossDiff '' 𝒟_base) ≤
      (1 / 2) * u_k := by
    calc 2 * absPopulationRademacherComplexity (Fin n) μ (lossDiff '' 𝒟_base)
        ≤ 2 * (2 * L * absPopulationRademacherComplexity (Fin n) μ 𝒢_base) :=
          mul_le_mul_of_nonneg_left hcontr zero_le_two
      _ ≤ 2 * (2 * L * (R_next * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hball_R (by positivity)) zero_le_two
      _ = 8 * L * (2 : ℝ) ^ k * δ ^ 2 := by dsimp only [R_next]; rw [pow_succ]; ring
      _ = (1 / 2) * u_k := by dsimp only [u_k]; ring
  have hsub : { ω : Fin n → α | ∃ f ∈ ℱ, l2Norm μ (f - f₀) ≤ (2 : ℝ) ^ k * δ ∧
        |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
          ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| > u_k } ⊆
      { ω : Fin n → α |
        ∃ f ∈ 𝒟_base, |empiricalExpectation ω (lossDiff f) - ∫ x, lossDiff f x ∂μ| > u_k } := by
    intro ω ⟨f, hf, hfk, hgt⟩
    obtain ⟨u, hu, hu_lim⟩ := h𝒟_ℱ_lim f hf
    have hnorm := tendsto_l2Norm_of_bdd μ (B := 2 * B)
      (fun m ↦ (hmeas _ (h𝒟_ℱ_sub (hu m))).sub (hmeas f₀ hf₀))
      (fun m x ↦ by
        dsimp only [Pi.sub_apply]
        linarith [abs_sub (u m x) (f₀ x), hbdd _ (h𝒟_ℱ_sub (hu m)) x, hbdd f₀ hf₀ x])
      (fun x ↦ (hu_lim x).sub tendsto_const_nhds)
    have hlt_R : l2Norm μ (f - f₀) < R_next := by
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ k * δ := by positivity
      dsimp only [R_next]; rw [pow_succ]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm.eventually (Iio_mem_nhds hlt_R))
    have hlim_loss : ∀ x, Tendsto (fun m ↦ lossDiff (u (m + N)) x) atTop (𝓝 (lossDiff f x)) :=
      fun x ↦ by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have h0 : Tendsto (fun m : ℕ ↦ L * |u (m + N) x - f x|) atTop (𝓝 0) := by
          have h1 := (((hu_lim x).sub (tendsto_const_nhds (x := f x))).abs.const_mul L).comp
            (tendsto_add_atTop_nat N)
          rw [show (0 : ℝ) = L * |f x - f x| by simp]
          exact h1
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
        rw [Real.norm_eq_abs]; dsimp only [lossDiff]; rw [sub_sub_sub_cancel_right]
        exact hℓ_lip x (u (m + N) x) (f x)
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_seq_approx_excess μ
      (by rintro _ ⟨u', hu', rfl⟩; exact hloss_meas u' (h𝒟_base_sub hu').1)
      (by rintro _ ⟨u', hu', rfl⟩ x; exact hloss_bdd u' (h𝒟_base_sub hu').1 x)
      ⟨fun m ↦ lossDiff (u (m + N)),
        fun m ↦ mem_image_of_mem lossDiff (mem_insert_of_mem f₀
          (show u (m + N) ∈ { u ∈ 𝒟_ℱ | l2Norm μ (u - f₀) ≤ R_next } from
            ⟨hu (m + N), (hN (m + N) (Nat.le_add_left N m)).le⟩)), hlim_loss⟩ hgt
    exact ⟨v, hv, hv_gt⟩
  have hu_pos : 0 < u_k := by dsimp only [u_k]; positivity
  have hbous := bousquet_image_tail_le μ hn h𝒟_base_cnt ⟨f₀, mem_insert f₀ _⟩ lossDiff
    (fun f hf ↦ hloss_meas f (h𝒟_base_sub hf).1) (by positivity)
    (fun f hf x ↦ hloss_bdd f (h𝒟_base_sub hf).1 x) h𝒟_var hrad_𝒟 (u := u_k) (by linarith)
  refine (measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ μ) _)).trans
    (hbous.trans (Real.exp_le_exp.mpr ?_))
  have hdiff : u_k - (1 / 2) * u_k = (1 / 2) * u_k := by ring
  rw [hdiff]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden_pos : 0 < 2 * (4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 +
      4 * (2 * L * B) * ((1 / 2) * u_k)) + (4 / 3) * (2 * L * B) * ((1 / 2) * u_k) := by
    positivity
  have h4k_eq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hden_le : 2 * (4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 +
      4 * (2 * L * B) * ((1 / 2) * u_k)) + (4 / 3) * (2 * L * B) * ((1 / 2) * u_k) ≤
      L ^ 2 * δ ^ 2 * (4 : ℝ) ^ k * (8 + 150 * B / (2 : ℝ) ^ k) := by
    have h1 : 2 * (4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 +
        4 * (2 * L * B) * ((1 / 2) * u_k)) + (4 / 3) * (2 * L * B) * ((1 / 2) * u_k) =
        L ^ 2 * δ ^ 2 * (8 * (4 : ℝ) ^ k + (448 / 3) * B * (2 : ℝ) ^ k) := by
      dsimp only [u_k]; ring
    have heq_rhs : L ^ 2 * δ ^ 2 * (4 : ℝ) ^ k * (8 + 150 * B / (2 : ℝ) ^ k) =
        L ^ 2 * δ ^ 2 * (8 * (4 : ℝ) ^ k + 150 * B * (2 : ℝ) ^ k) := by
      rw [← h4k_eq]; field_simp [h2k_pos.ne']
    rw [h1, heq_rhs]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (448 / 3 : ℝ) ≤ 150) hB.le)
        h2k_pos.le) _) (by positivity)
  have hquot : 64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k) ≤
      (n : ℝ) * ((1 / 2) * u_k) ^ 2 /
        (2 * (4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 + 4 * (2 * L * B) * ((1 / 2) * u_k)) +
          (4 / 3) * (2 * L * B) * ((1 / 2) * u_k)) := by
    have hnum_eq : (n : ℝ) * ((1 / 2) * u_k) ^ 2 =
        64 * (n : ℝ) * L ^ 2 * δ ^ 4 * (4 : ℝ) ^ k := by
      dsimp only [u_k]; rw [mul_pow, mul_pow, mul_pow, h4k_eq]; ring
    have hL_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
    have hδ_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
    have h4k_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    calc 64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k)
        = (n : ℝ) * ((1 / 2) * u_k) ^ 2 /
            (L ^ 2 * δ ^ 2 * (4 : ℝ) ^ k * (8 + 150 * B / (2 : ℝ) ^ k)) := by
          rw [hnum_eq,
            show 64 * (n : ℝ) * L ^ 2 * δ ^ 4 * (4 : ℝ) ^ k =
              (L ^ 2 * δ ^ 2 * (4 : ℝ) ^ k) * (64 * (n : ℝ) * δ ^ 2) by ring,
            show L ^ 2 * δ ^ 2 * (4 : ℝ) ^ k * (8 + 150 * B / (2 : ℝ) ^ k) =
              (L ^ 2 * δ ^ 2 * (4 : ℝ) ^ k) * (8 + 150 * B / (2 : ℝ) ^ k) by ring,
            mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hL_ne hδ_ne) h4k_ne)]
      _ ≤ (n : ℝ) * ((1 / 2) * u_k) ^ 2 /
            (2 * (4 * (4 : ℝ) ^ k * L ^ 2 * δ ^ 2 + 4 * (2 * L * B) * ((1 / 2) * u_k)) +
              (4 / 3) * (2 * L * B) * ((1 / 2) * u_k)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hneg_eq : -(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k) =
      -(64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k)) := by ring
  rw [hneg_eq]; exact neg_le_neg hquot

private lemma pow_two_ge_succ (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

private lemma measureReal_compl_ge_one_sub' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

private lemma lipschitz_peeling_series_le {α : Type*} [MeasurableSpace α] {n : ℕ} {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hnδ : 2 * Real.log (2 + B / δ) ≤ (n : ℝ) * δ ^ 2)
    (hy10 : 10 < (n : ℝ) * δ ^ 2 / (1 + B))
    {E : ℕ → Set (Fin n → α)} (Pn : Measure (Fin n → α)) [IsProbabilityMeasure Pn]
    (hE_ball : ∀ k : ℕ, Pn.real (E k) ≤
      Real.exp (-(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k)))
    (hE_pow : ∀ k : ℕ, (E k).Nonempty → (2 : ℝ) ^ k < 4 * (2 + B / δ)) :
    Pn.real (⋃ k : ℕ, E k) ≤ 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) := by
  let y : ℝ := (n : ℝ) * δ ^ 2 / (1 + B)
  have hy_pos : 0 < y := by positivity
  have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h12 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_exp (1 / 2 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hexp_half
  have hlog4 : Real.log 4 ≤ 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  let K_hi : ℕ := Nat.floor (4 + 2 * Real.log (2 + B / δ)) + 1
  have hE_lt_K : ∀ k : ℕ, (E k).Nonempty → k < K_hi := fun k hk ↦ by
    have hlog_k : (k : ℝ) * Real.log 2 ≤ 2 + Real.log (2 + B / δ) := by
      have h1 := Real.log_le_log (by positivity) (hE_pow k hk).le
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1; linarith
    have hk_real : (k : ℝ) ≤ 4 + 2 * Real.log (2 + B / δ) := by
      have : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log 2 :=
        (mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg k)).trans_eq (mul_comm _ _)
      linarith
    have hlt_fl : (4 + 2 * Real.log (2 + B / δ)) < (K_hi : ℝ) := by
      dsimp only [K_hi]; push_cast
      exact Nat.lt_floor_add_one (4 + 2 * Real.log (2 + B / δ))
    exact Nat.cast_lt.mp (hk_real.trans_lt hlt_fl)
  let E₁ : ℕ → Set (Fin n → α) := fun k ↦ if (2 : ℝ) ^ k ≤ 20 * (1 + B) then E k else ∅
  let E₂ : ℕ → Set (Fin n → α) := fun k ↦ if 20 * (1 + B) < (2 : ℝ) ^ k then E k else ∅
  have hsplit : (⋃ k : ℕ, E k) ⊆ (⋃ k : ℕ, E₁ k) ∪ (⋃ k ∈ Finset.range K_hi, E₂ k) := by
    intro ω hω; obtain ⟨k, hk⟩ := mem_iUnion.mp hω
    by_cases hle : (2 : ℝ) ^ k ≤ 20 * (1 + B)
    · exact Or.inl (mem_iUnion.mpr ⟨k, by simp [E₁, hle, hk]⟩)
    · push Not at hle
      exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (hE_lt_K k ⟨ω, hk⟩), by simp [E₂, hle, hk]⟩⟩)
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hE₁_le : ∀ k : ℕ, Pn.real (E₁ k) ≤ Real.exp (-(y / 40)) * (1 / 3 : ℝ) ^ k := fun k ↦ by
    dsimp only [E₁]; split_ifs with hle
    · refine (hE_ball k).trans ?_
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hden_pos : 0 < 8 + 150 * B / (2 : ℝ) ^ k := by positivity
      have hden_le : 8 + 150 * B / (2 : ℝ) ^ k ≤ 310 * (1 + B) / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ h2k_pos]
        have : 8 * (2 : ℝ) ^ k + 150 * B ≤ 310 * (1 + B) := by nlinarith
        calc (8 + 150 * B / (2 : ℝ) ^ k) * (2 : ℝ) ^ k
            = 8 * (2 : ℝ) ^ k + 150 * B := by field_simp [h2k_pos.ne']
          _ ≤ 310 * (1 + B) := this
      have hquot : (1 / 5 : ℝ) * y * (2 : ℝ) ^ k ≤
          64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k) := by
        have h1B : (0 : ℝ) < 1 + B := by positivity
        calc (1 / 5 : ℝ) * y * (2 : ℝ) ^ k
            ≤ (64 / 310 : ℝ) * y * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) hy_pos.le) h2k_pos.le
          _ = 64 * (n : ℝ) * δ ^ 2 / (310 * (1 + B) / (2 : ℝ) ^ k) := by
              dsimp only [y]; field_simp [h1B.ne', h2k_pos.ne']
          _ ≤ 64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hstep1 : y / 40 + Real.log 3 * (k : ℝ) ≤ (1 / 5 : ℝ) * y * (2 : ℝ) ^ k := by
        have h1 : (1 / 5 : ℝ) * y * ((k : ℝ) + 1) ≤ (1 / 5 : ℝ) * y * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_two_ge_succ k) (by positivity)
        have h2 : Real.log 3 * (k : ℝ) ≤ (1 / 5 : ℝ) * y * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
        linarith
      have hneg_eq : -(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k) =
          -(64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k)) := by ring
      calc Real.exp (-(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k))
          ≤ Real.exp (-(y / 40) + -(Real.log 3 * (k : ℝ))) :=
            Real.exp_le_exp.mpr (by rw [hneg_eq]; linarith)
        _ = Real.exp (-(y / 40)) * (1 / 3 : ℝ) ^ k := by
            have h3k : Real.exp (-(Real.log 3 * (k : ℝ))) = (1 / 3 : ℝ) ^ k := by
              rw [mul_comm (Real.log 3) (k : ℝ), Real.exp_neg, Real.exp_natCast_mul,
                Real.exp_log (by norm_num : (0 : ℝ) < 3), ← inv_pow, ← one_div]
            rw [Real.exp_add, h3k]
    · rw [measureReal_empty]; positivity
  have hE₁_sum : Pn.real (⋃ k : ℕ, E₁ k) ≤ (3 / 2) * Real.exp (-(y / 40)) := by
    have htsum : ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(y / 40)) * (1 / 3 : ℝ) ^ k) ≤
        ENNReal.ofReal ((3 / 2) * Real.exp (-(y / 40))) :=
      (tsum_ofReal_exp_geom (y / 40) (1 / 3) (by norm_num) (by norm_num)).trans_eq
        (congrArg ENNReal.ofReal (by ring))
    exact measureReal_iUnion_nat_le Pn (by positivity) hE₁_le htsum
  have hE₂_le : Pn.real (⋃ k ∈ Finset.range K_hi, E₂ k) ≤ (1 / 2) * Real.exp (-(y / 40)) := by
    have hterm : ∀ k ∈ Finset.range K_hi, Pn.real (E₂ k) ≤ Real.exp (-4 * (n : ℝ) * δ ^ 2) := by
      intro k _; dsimp only [E₂]; split_ifs with hgt
      · refine (hE_ball k).trans (Real.exp_le_exp.mpr ?_)
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hden_pos : 0 < 8 + 150 * B / (2 : ℝ) ^ k := by positivity
        have hden_le : 8 + 150 * B / (2 : ℝ) ^ k ≤ 16 := by
          have : 150 * B / (2 : ℝ) ^ k ≤ 15 / 2 := by
            rw [div_le_div_iff₀ h2k_pos two_pos]; nlinarith
          linarith
        have hquot : 4 * (n : ℝ) * δ ^ 2 ≤
            64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k) := by
          calc 4 * (n : ℝ) * δ ^ 2 = 64 * (n : ℝ) * δ ^ 2 / 16 := by ring
            _ ≤ 64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        have hneg1 : -(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k) =
            -(64 * (n : ℝ) * δ ^ 2 / (8 + 150 * B / (2 : ℝ) ^ k)) := by ring
        have hneg2 : -4 * (n : ℝ) * δ ^ 2 = -(4 * (n : ℝ) * δ ^ 2) := by ring
        rw [hneg1, hneg2]; exact neg_le_neg hquot
      · rw [measureReal_empty]; exact (Real.exp_pos _).le
    have hunion_le : Pn.real (⋃ k ∈ Finset.range K_hi, E₂ k) ≤
        (K_hi : ℝ) * Real.exp (-4 * (n : ℝ) * δ ^ 2) := by
      have hfin : Pn.real (⋃ k ∈ Finset.range K_hi, E₂ k) ≤
          ∑ k ∈ Finset.range K_hi, Pn.real (E₂ k) := by
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
          ((measure_biUnion_finset_le _ _).trans ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        exact Finset.sum_le_sum fun k _ ↦ by simp [measureReal_def]
      exact hfin.trans ((Finset.sum_le_sum hterm).trans_eq (by simp))
    let u : ℝ := 2 + B / δ
    have hu2 : 2 ≤ u := by dsimp only [u]; linarith [show 0 < B / δ by positivity]
    have hlogu_ge : 1 / 2 ≤ Real.log u := hlog2.trans (Real.log_le_log zero_lt_two hu2)
    have hlogu_le : Real.log u ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < u by linarith)]
    have hK_le : (K_hi : ℝ) ≤ 12 * u := by
      have hfl : (K_hi : ℝ) ≤ 5 + 2 * Real.log u := by
        dsimp only [K_hi]; push_cast
        linarith [Nat.floor_le (show 0 ≤ 4 + 2 * Real.log u by linarith)]
      linarith
    have hy_le : y ≤ (n : ℝ) * δ ^ 2 := by
      dsimp only [y]; exact div_le_self (by positivity) (by linarith)
    have hexp_bound : Real.exp (-4 * (n : ℝ) * δ ^ 2) ≤ (u ^ 6)⁻¹ * Real.exp (-(y / 40)) := by
      have harg : -4 * (n : ℝ) * δ ^ 2 ≤ -(6 * Real.log u) + -(y / 40) := by
        have : 2 * Real.log u ≤ (n : ℝ) * δ ^ 2 := hnδ; linarith
      calc Real.exp (-4 * (n : ℝ) * δ ^ 2)
          ≤ Real.exp (-(6 * Real.log u) + -(y / 40)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (-(6 * Real.log u)) * Real.exp (-(y / 40)) := Real.exp_add _ _
        _ = (u ^ 6)⁻¹ * Real.exp (-(y / 40)) := by
            have hu6 : Real.exp (-(6 * Real.log u)) = (u ^ 6)⁻¹ := by
              rw [show 6 * Real.log u = ((6 : ℕ) : ℝ) * Real.log u by norm_num,
                Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by linarith)]
            rw [hu6]
    have hu5 : (32 : ℝ) ≤ u ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ u ^ 5 := pow_le_pow_left₀ zero_le_two hu2 5
    have hprod_le : (12 * u) * (u ^ 6)⁻¹ ≤ (1 / 2 : ℝ) := by
      have hu_pos : 0 < u := by linarith
      have heq_u6 : (12 * u) * (u ^ 6)⁻¹ = 12 / u ^ 5 := by
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel_right₀ hu_pos.ne', div_eq_mul_inv]
      rw [heq_u6]
      calc 12 / u ^ 5 ≤ 12 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu5
        _ ≤ 1 / 2 := by norm_num
    calc Pn.real (⋃ k ∈ Finset.range K_hi, E₂ k)
        ≤ (K_hi : ℝ) * Real.exp (-4 * (n : ℝ) * δ ^ 2) := hunion_le
      _ ≤ (12 * u) * ((u ^ 6)⁻¹ * Real.exp (-(y / 40))) :=
          mul_le_mul hK_le hexp_bound (Real.exp_pos _).le (by positivity)
      _ = ((12 * u) * (u ^ 6)⁻¹) * Real.exp (-(y / 40)) := by ring
      _ ≤ (1 / 2) * Real.exp (-(y / 40)) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
  have hneg_y : -(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B) = -(y / 40) := by
    dsimp only [y]; ring
  rw [hneg_y]
  calc Pn.real (⋃ k : ℕ, E k)
      ≤ Pn.real ((⋃ k : ℕ, E₁ k) ∪ (⋃ k ∈ Finset.range K_hi, E₂ k)) := measureReal_mono hsplit
    _ ≤ Pn.real (⋃ k : ℕ, E₁ k) + Pn.real (⋃ k ∈ Finset.range K_hi, E₂ k) :=
        measureReal_union_le _ _
    _ ≤ (3 / 2) * Real.exp (-(y / 40)) + (1 / 2) * Real.exp (-(y / 40)) :=
        add_le_add hE₁_sum hE₂_le
    _ = 2 * Real.exp (-(y / 40)) := by ring

/-- **General $L$-Lipschitz loss localized concentration inequality**:
let $\ell : \alpha \times \mathbb{R} \to \mathbb{R}$ be $L$-Lipschitz ($L > 0$) in its second
argument with $x \mapsto \ell(x, u)$ measurable for each $u \in \mathbb{R}$. If $\mathcal{F}$
is pointwise-separable, measurable, bounded by $B > 0$, $f_0 \in \mathcal{F}$, $\delta$ is a
critical radius of $(\mu, n, \mathcal{F})$, and $n \delta^2 \ge 2 \log(2 + B / \delta)$, then
with $P^{\otimes n}$-probability at least $1 - 2 \exp(-n \delta^2 / (40(1 + B)))$, every
$f \in \mathcal{F}$ satisfies
$$\bigl|\hat{P}_X(\ell(\cdot, f) - \ell(\cdot, f_0)) -
  P(\ell(\cdot, f) - \ell(\cdot, f_0))\bigr| \le
  32 L \bigl(\delta \|f - f_0\|_{L^2(\mu)} + \delta^2\bigr).$$ -/
theorem measureReal_iSup_lipschitz_localized_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    {f₀ : α → ℝ} (hf₀ : f₀ ∈ ℱ)
    {ℓ : α → ℝ → ℝ} (hℓ_meas : ∀ u, Measurable (fun x ↦ ℓ x u))
    {L : ℝ} (hL : 0 < L) (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|)
    {δ : ℝ} (hcrit : IsCriticalRadius μ n ℱ δ)
    (hnδ : 2 * Real.log (2 + B / δ) ≤ (n : ℝ) * δ ^ 2) :
    1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        { ω | ∀ f ∈ ℱ,
          |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
            ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤
            32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2) } := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hδ : 0 < δ := hcrit.1
  let Bad : Set (Fin n → α) := { ω | ∃ f ∈ ℱ,
    |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
      ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| >
      32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2) }
  suffices hbad : Pn.real Bad ≤ 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) by
    refine measureReal_compl_ge_one_sub' (fun ω _ ↦ ?_) hbad
    by_cases h : ∀ f ∈ ℱ, |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
        ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤ 32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2)
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  by_cases hy10 : (n : ℝ) * δ ^ 2 / (1 + B) ≤ 10
  · have hexp_ge : 1 ≤ 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) := by
      have harg : -(1 / 4 : ℝ) ≤ -(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B) := by
        have : -(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B) =
            -((n : ℝ) * δ ^ 2 / (1 + B) / 40) := by ring
        rw [this]; linarith
      have hexp4 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      linarith [Real.exp_le_exp.mpr harg]
    exact measureReal_le_one.trans hexp_ge
  · push Not at hy10
    let u_k : ℕ → ℝ := fun k ↦ 16 * L * (2 : ℝ) ^ k * δ ^ 2
    let E : ℕ → Set (Fin n → α) := fun k ↦
      { ω | ∃ f ∈ ℱ, (k = 0 ∨ (2 : ℝ) ^ (k - 1) * δ < l2Norm μ (f - f₀)) ∧
        l2Norm μ (f - f₀) ≤ (2 : ℝ) ^ k * δ ∧
        |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
          ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| > u_k k }
    have hsub_iUnion : Bad ⊆ ⋃ k : ℕ, E k := by
      intro ω ⟨f, hf, hgt⟩
      obtain ⟨k₀, hlow, hk₀_le⟩ := exists_dyadic_shell_nat_find hδ (r := l2Norm μ (f - f₀))
      refine mem_iUnion.mpr ⟨k₀, f, hf, hlow, hk₀_le, ?_⟩
      rcases hlow with rfl | hprev
      · have hu0 : u_k 0 = 16 * L * δ ^ 2 := by simp [u_k]
        have hpos_term : 0 ≤ 32 * L * (δ * l2Norm μ (f - f₀)) := by
          have := l2Norm_nonneg μ (f - f₀); positivity
        have h2 : 16 * L * δ ^ 2 < 32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2) := by
          have : 0 < L * δ ^ 2 := by positivity
          have : 0 ≤ L * δ * l2Norm μ (f - f₀) := mul_nonneg (by positivity) (l2Norm_nonneg μ _)
          linarith
        exact hu0 ▸ h2.trans hgt
      · have hk_pos : 1 ≤ k₀ := by
          by_contra h0; push Not at h0; have : k₀ = 0 := by omega
          subst this; simp at hprev; linarith [l2Norm_nonneg μ (f - f₀)]
        have hk_eq : k₀ = (k₀ - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        have hu_lt : u_k k₀ < 32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2) := by
          have h1 : u_k k₀ = 32 * L * (δ * ((2 : ℝ) ^ (k₀ - 1) * δ)) := by
            dsimp only [u_k]; (conv_lhs => rw [hk_eq, pow_succ]); ring
          rw [h1]
          have hlt1 : 32 * L * (δ * ((2 : ℝ) ^ (k₀ - 1) * δ)) <
              32 * L * (δ * l2Norm μ (f - f₀)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hprev hδ) (by positivity)
          have hpos_d : 0 < 32 * L * δ ^ 2 := by positivity
          linarith
        exact hu_lt.trans hgt
    have hE_pow : ∀ k : ℕ, (E k).Nonempty → (2 : ℝ) ^ k < 4 * (2 + B / δ) := by
      intro k ⟨_, f, hf, hlow, _, _⟩
      rcases hlow with rfl | hprev
      · simp only [pow_zero]; linarith [show 0 < B / δ by positivity]
      · have hnorm_le : l2Norm μ (f - f₀) ≤ 2 * B :=
          l2Norm_le_of_abs_le μ ((hmeas f hf).sub (hmeas f₀ hf₀)) (by positivity)
            (fun x ↦ by
              dsimp only [Pi.sub_apply]
              linarith [abs_sub (f x) (f₀ x), hbdd f hf x, hbdd f₀ hf₀ x])
        have h2 : (2 : ℝ) ^ (k - 1) < 2 * B / δ := (lt_div_iff₀ hδ).mpr (hprev.trans_le hnorm_le)
        have hk_pos : 1 ≤ k := by
          by_contra h0; push Not at h0; have : k = 0 := by omega
          subst this; simp at hprev; linarith [l2Norm_nonneg μ (f - f₀)]
        rw [(Nat.sub_add_cancel hk_pos).symm, pow_succ]
        have : 2 * B / δ = 2 * (B / δ) := mul_div_assoc 2 B δ
        linarith
    have hshell : ∀ k : ℕ, Pn.real (E k) ≤
        Real.exp (-(64 * (n : ℝ) * δ ^ 2) / (8 + 150 * B / (2 : ℝ) ^ k)) := fun k ↦ by
      have hsub_k : E k ⊆ { ω | ∃ f ∈ ℱ, l2Norm μ (f - f₀) ≤ (2 : ℝ) ^ k * δ ∧
          |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
            ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| > 16 * L * (2 : ℝ) ^ k * δ ^ 2 } :=
        fun ω ⟨f, hf, _, hfk, hgt⟩ ↦ ⟨f, hf, hfk, hgt⟩
      exact (measureReal_mono hsub_k (measure_ne_top Pn _)).trans
        (lipschitz_ball_shell_tail_le μ hn hsep hmeas hB hbdd hf₀ hℓ_meas hL hℓ_lip hcrit k)
    exact (measureReal_mono hsub_iUnion (measure_ne_top Pn _)).trans
      (lipschitz_peeling_series_le hB hδ hnδ hy10 Pn hshell hE_pow)

/-- Concrete `[Nontrivial]` non-vacuity witness on `Bool` under the uniform Bernoulli probability
measure $\mu = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ and the
two-function class
$\mathcal{F} = \{0,\, b \mapsto \mathrm{if}\;b\;\mathrm{then}\;1\;\mathrm{else}\;-1\}$:
for every sample size $n \ge 1$, $\delta_n = 12 \sqrt{\log(|\mathcal{F}| + 2) / n}$ is a critical
radius of $(\mu, n, \mathcal{F})$ and whenever $2 \log(2 + 1/\delta_n) \le n \delta_n^2$, the
localized excess-risk concentration bound holds for the $1$-Lipschitz absolute loss
$\ell(b, u) = |u - \mathbf{1}_{\{b = \mathrm{true}\}}|$. -/
theorem exists_bool_bernoulli_localized_witness :
    ∃ (mBool : MeasurableSpace Bool) (μ : @Measure Bool mBool)
      (_ : @IsProbabilityMeasure Bool mBool μ)
      (ℱ : Set (Bool → ℝ)) (f₀ : Bool → ℝ) (ℓ : Bool → ℝ → ℝ),
      ℱ.Finite ∧ f₀ ∈ ℱ ∧ (∃ f₁ ∈ ℱ, f₁ ≠ f₀) ∧
      (∀ f ∈ ℱ, @Measurable Bool ℝ mBool _ f) ∧ (∀ f ∈ ℱ, ∀ b, |f b| ≤ 1) ∧
      (∀ u, @Measurable Bool ℝ mBool _ (fun b ↦ ℓ b u)) ∧
      (∀ b u v, |ℓ b u - ℓ b v| ≤ 1 * |u - v|) ∧
      ∀ {n : ℕ} (_ : 0 < n),
        let δ : ℝ := 12 * 1 * √(Real.log ((ℱ.ncard : ℝ) + 2) / (n : ℝ))
        @IsCriticalRadius Bool mBool μ n ℱ δ ∧
        (2 * Real.log (2 + 1 / δ) ≤ (n : ℝ) * δ ^ 2 →
          1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + 1)) ≤
            (@Measure.pi (Fin n) (fun _ ↦ Bool) _ (fun _ ↦ mBool) (fun _ ↦ μ)).real
              { ω | ∀ f ∈ ℱ,
                |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
                  ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤
                  32 * 1 * (δ * @l2Norm Bool mBool μ (f - f₀) + δ ^ 2) }) := by
  let mBool : MeasurableSpace Bool := ⊤
  let μ : @Measure Bool mBool :=
    (1 / 2 : ℝ≥0∞) • @Measure.dirac Bool mBool true +
      (1 / 2 : ℝ≥0∞) • @Measure.dirac Bool mBool false
  have hsing : @MeasurableSingletonClass Bool mBool := ⟨fun _ ↦ trivial⟩
  have hμ : @IsProbabilityMeasure Bool mBool μ :=
    ⟨by
      change ((1 / 2 : ℝ≥0∞) * @Measure.dirac Bool mBool true Set.univ +
        (1 / 2 : ℝ≥0∞) * @Measure.dirac Bool mBool false Set.univ) = 1
      rw [@Measure.dirac_apply Bool mBool hsing true Set.univ,
        @Measure.dirac_apply Bool mBool hsing false Set.univ]
      simp [ENNReal.inv_two_add_inv_two]⟩
  let f₀ : Bool → ℝ := fun _ ↦ 0
  let f₁ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ℱ : Set (Bool → ℝ) := {f₀, f₁}
  let ℓ : Bool → ℝ → ℝ := fun b u ↦ |u - if b then 1 else 0|
  have hfin : ℱ.Finite := Set.finite_insert.mpr (Set.finite_singleton f₁)
  have hf₀ : f₀ ∈ ℱ := Or.inl rfl
  have hf₁ : f₁ ∈ ℱ := Or.inr rfl
  have hne : f₁ ≠ f₀ := fun h ↦ by
    have := congrFun h true; simp [f₀, f₁] at this
  have hmeas : ∀ f ∈ ℱ, @Measurable Bool ℝ mBool _ f := fun _ _ _ _ ↦ trivial
  have hbdd : ∀ f ∈ ℱ, ∀ b, |f b| ≤ 1 := by
    rintro f (rfl | rfl) b
    · simp [f₀]
    · cases b <;> norm_num [f₁]
  have hℓ_meas : ∀ u, @Measurable Bool ℝ mBool _ (fun b ↦ ℓ b u) := fun _ _ _ ↦ trivial
  have hℓ_lip : ∀ b u v, |ℓ b u - ℓ b v| ≤ 1 * |u - v| := fun b u v ↦ by
    rw [one_mul]; dsimp only [ℓ]
    exact (abs_abs_sub_abs_le_abs_sub (u - if b then (1 : ℝ) else 0)
      (v - if b then (1 : ℝ) else 0)).trans_eq (by rw [sub_sub_sub_cancel_right])
  refine ⟨mBool, μ, hμ, ℱ, f₀, ℓ, hfin, hf₀, ⟨f₁, hf₁, hne⟩, hmeas, hbdd, hℓ_meas, hℓ_lip, ?_⟩
  intro n hn
  have hcrit := @exists_isCriticalRadius_finset Bool mBool μ hμ n hn ℱ hfin ⟨f₀, hf₀⟩
    hmeas 1 le_rfl hbdd
  refine ⟨hcrit, fun hnδ ↦ ?_⟩
  exact @measureReal_iSup_lipschitz_localized_le Bool mBool μ hμ n hn ℱ
    (HasCountablePointwiseDense.of_countable hfin.countable) hmeas 1 zero_lt_one hbdd f₀ hf₀
    ℓ hℓ_meas 1 zero_lt_one hℓ_lip _ hcrit hnδ

end LocalizedConcentration

end ProbabilityTheory
