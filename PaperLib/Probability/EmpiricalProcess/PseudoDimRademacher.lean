module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension

/-!
# Pointwise Contraction, One-Sided Excess PAC Bounds, and Pseudo-Dimension Rademacher Bounds

Reusable empirical process inequalities connecting pointwise-separable function classes,
coordinatewise Lipschitz and weighted Rademacher contraction, one-sided high-probability PAC
excess generalization bounds, and logarithmic pseudo-dimension upper bounds on empirical and
population Rademacher complexities.

## Main declarations

- `ProbabilityTheory.HasCountablePointwiseDense.comp_pointwise`,
  `ProbabilityTheory.HasCountablePointwiseDense.mul_left`,
  `ProbabilityTheory.empiricalRademacherComplexity_comp_pointwise_lipschitz_le`,
  `ProbabilityTheory.populationRademacherComplexity_comp_pointwise_lipschitz_le`:
  pointwise-separability transfer and pointwise-Lipschitz Rademacher contraction inequalities.
- `ProbabilityTheory.populationRademacherComplexity_neg`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_le_two_mul_rad_add_ge`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge_of_nonneg_le`,
  `ProbabilityTheory.measureReal_empiricalSupExcess_neg_le_three_mul_rad_add_ge`: one-sided PAC
  Rademacher generalization inequalities for upper and lower empirical excess.
- `ProbabilityTheory.HasPseudoDimLe.subsingleton_of_zero`,
  `ProbabilityTheory.HasPseudoDimLe.empiricalRademacherComplexity_of_zero`,
  `ProbabilityTheory.HasPseudoDimLe.populationRademacherComplexity_of_zero`,
  `ProbabilityTheory.HasPseudoDimLe.empiricalRademacherComplexity_le_log_div`,
  `ProbabilityTheory.HasPseudoDimLe.populationRademacherComplexity_le_log_div`,
  `ProbabilityTheory.HasPseudoDimLe.populationRademacherComplexity_le_of_le`: vanishing
  Rademacher complexity at pseudo-dimension $0$ and $3 B \sqrt{d \log(e n / d) / n}$ upper
  bounds for bounded classes of finite pseudo-dimension.

## References

* Jianan Yang, Yiran Wang, Shuai Li, Fujun Cao, Xuefei Yan, et al., *From Simple to Complex:
  Curriculum-Guided Physics-Informed Neural Networks via Gaussian Mixture Models*,
  arXiv:2605.19263 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise-Separability Transfer and Pointwise-Lipschitz Contraction -/

section PointwiseContraction

/-- Pointwise composition with coordinatewise continuous maps preserves
`HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.comp_pointwise {α : Type*} {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (φ : α → ℝ → ℝ) (hcont : ∀ a, Continuous (φ a)) :
    HasCountablePointwiseDense ((fun f a ↦ φ a (f a)) '' ℱ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun f a ↦ φ a (f a)) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hlim_u⟩ := hlim f hf
  exact ⟨fun k a ↦ φ a (u k a), fun k ↦ mem_image_of_mem _ (hu k),
    fun a ↦ (hcont a).continuousAt.tendsto.comp (hlim_u a)⟩

/-- Left pointwise multiplication by an arbitrary weight function `w : α → ℝ` preserves
`HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.mul_left {α : Type*} {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (w : α → ℝ) :
    HasCountablePointwiseDense ((fun f a ↦ w a * f a) '' ℱ) :=
  hsep.comp_pointwise (fun a u ↦ w a * u) fun _ ↦ continuous_const.mul continuous_id

private lemma abs_sum_sign_div_card_le {α κ : Type*} [Fintype κ] {x : κ → α} {C : ℝ} (hC : 0 ≤ C)
    {f : α → ℝ} (hf : ∀ i : κ, |f (x i)| ≤ C) (ε : κ → ℤˣ) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)| ≤ C := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [Fintype.card_eq_zero] using hC
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have hsum : |∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)| ≤ ∑ _i : κ, C :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hf i]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq (by simp [hp.ne'])

private lemma emp_pointwise_contr_on {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) {L : ℝ} (hL : 0 ≤ L) (φ : α → ℝ → ℝ)
    (hφ : ∀ i : κ, ∀ u v, |φ (x i) u - φ (x i) v| ≤ L * |u - v|) :
    empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ≤
      L * empiricalRademacherComplexity ℱ x := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨i₀⟩ := hκ
  have ⟨f₀, hf₀⟩ := hℱ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC f₀ hf₀ i₀)
  let Φ : (α → ℝ) → (α → ℝ) := fun f a ↦ φ a (f a)
  let rad : (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)
  have hbd : ∀ ε : κ → ℤˣ, BddAbove ((fun f ↦ rad ε f) '' ℱ) := fun ε ↦
    ⟨C, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
      (abs_sum_sign_div_card_le hC0 (fun i ↦ hC f hf i) ε)⟩
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ,
      ∃ f ∈ ℱ, sSup ((fun h ↦ rad ε h) '' (Φ '' ℱ)) - η < rad ε (Φ f) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hℱ.image Φ).image _) (sub_lt_self _ hη)
    exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_lt using hex
  let T₀ : Finset (κ → ℝ) := Finset.univ.image fun δ i ↦ f δ (x i)
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hlhs : (𝔼 ε : κ → ℤˣ, sSup ((fun h ↦ rad ε h) '' (Φ '' ℱ))) - η ≤
      (Fintype.card κ : ℝ)⁻¹ *
        𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hnn
    exact Finset.le_sup' (fun t : κ → ℝ ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i))
      (Finset.mem_image_of_mem (fun δ i ↦ f δ (x i)) (Finset.mem_univ ε))
  have hrhs : (Fintype.card κ : ℝ)⁻¹ *
      𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * t i) ≤
      𝔼 ε : κ → ℤˣ, sSup ((fun u ↦ rad ε u) '' ℱ) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    exact le_csSup (hbd ε) (mem_image_of_mem _ (hf_mem δ))
  have hcontr := expect_sup'_sum_rademacher_lipschitz_le hT₀ hL (fun i u ↦ φ (x i) u) hφ
  have hmid : (Fintype.card κ : ℝ)⁻¹ *
        𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i)) ≤
      L * 𝔼 ε : κ → ℤˣ, sSup ((fun u ↦ rad ε u) '' ℱ) := by
    calc (Fintype.card κ : ℝ)⁻¹ *
          𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * φ (x i) (t i))
        ≤ (Fintype.card κ : ℝ)⁻¹ *
            (L * 𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * t i) :=
          mul_le_mul_of_nonneg_left hcontr hnn
      _ = L * ((Fintype.card κ : ℝ)⁻¹ *
            𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * t i) := by ring
      _ ≤ L * 𝔼 ε : κ → ℤˣ, sSup ((fun u ↦ rad ε u) '' ℱ) :=
          mul_le_mul_of_nonneg_left hrhs hL
  linarith [hlhs.trans hmid]

/-- **Pointwise Ledoux–Talagrand Lipschitz contraction** (one-sided) for
`empiricalRademacherComplexity`. -/
theorem empiricalRademacherComplexity_comp_pointwise_lipschitz_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (φ : α → ℝ → ℝ) (hφ : ∀ a u v, |φ a u - φ a v| ≤ L * |u - v|) :
    empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ≤
      L * empiricalRademacherComplexity ℱ x :=
  emp_pointwise_contr_on hbdd hL φ fun i ↦ hφ (x i)

private lemma continuous_of_lipschitz_bound {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : ∀ u v, |g u - g v| ≤ L * |u - v|) : Continuous g := by
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε / (L + 1), by positivity, fun v hv ↦ ?_⟩
  rw [Real.dist_eq] at hv ⊢
  calc |g v - g u| ≤ L * |v - u| := hg v u
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hv.le hL
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
    _ = ε := mul_div_cancel₀ ε (by linarith : L + 1 ≠ 0)

/-- **Pointwise Ledoux–Talagrand Lipschitz contraction** (one-sided) for
`populationRademacherComplexity`. -/
theorem populationRademacherComplexity_comp_pointwise_lipschitz_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (φ : α → ℝ → ℝ) (hφ : ∀ a u v, |φ a u - φ a v| ≤ L * |u - v|)
    (hmeas_φ : ∀ f ∈ ℱ, Measurable fun a ↦ φ a (f a))
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ C)
    {M : ℝ} (hbdd_φ : ∀ f ∈ ℱ, ∀ a, |φ a (f a)| ≤ M) :
    populationRademacherComplexity κ P ((fun f a ↦ φ a (f a)) '' ℱ) ≤
      L * populationRademacherComplexity κ P ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ a₀)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd_φ f₀ hf₀ a₀)
  let ℱ' : Set (α → ℝ) := (fun f a ↦ φ a (f a)) '' ℱ
  have hsep' : HasCountablePointwiseDense ℱ' :=
    hsep.comp_pointwise φ fun a ↦ continuous_of_lipschitz_bound hL (hφ a)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  obtain ⟨ℱ'₀, hsub', hcnt', hlim'⟩ := hsep'
  have hbdd' : ∀ g ∈ ℱ', ∀ a, |g a| ≤ M := by
    rintro _ ⟨f, hf, rfl⟩ a; exact hbdd_φ f hf a
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ a, |f a| ≤ C := fun f hf ↦ hbdd f (hsub hf)
  have hm'₀ : ∀ g ∈ ℱ'₀, Measurable g := by
    intro g hg; obtain ⟨f, hf, rfl⟩ := hsub' hg; exact hmeas_φ f hf
  have hbd'₀ : ∀ g ∈ ℱ'₀, ∀ a, |g a| ≤ M := fun g hg ↦ hbdd' g (hsub' hg)
  rw [populationRademacherComplexity_eq_of_pointwiseDense P κ hsub' hbdd' hlim',
    populationRademacherComplexity_eq_of_pointwiseDense P κ hsub hbdd hlim,
    populationRademacherComplexity_def, populationRademacherComplexity_def, ← integral_const_mul]
  refine integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd P hcnt' hm'₀ hM hbd'₀)
    ((integrable_empiricalRademacherComplexity_of_bdd P hcnt hm₀ hC hbd₀).const_mul L)
    fun x ↦ ?_
  dsimp only
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub' hbdd' hlim' x,
    ← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact empiricalRademacherComplexity_comp_pointwise_lipschitz_le
    ⟨C, fun f hf i ↦ hbdd f hf (x i)⟩ hL φ hφ

end PointwiseContraction

/-! ### 2. One-Sided PAC Rademacher Generalization Bounds -/

section OneSidedPAC

/-- Pointwise negation preserves `populationRademacherComplexity`. -/
private theorem populationRademacherComplexity_neg {α : Type*} [MeasurableSpace α] (P : Measure α)
    (κ : Type*) [Fintype κ] (ℱ : Set (α → ℝ)) :
    populationRademacherComplexity κ P ((-·) '' ℱ) = populationRademacherComplexity κ P ℱ := by
  simp_rw [populationRademacherComplexity_def, empiricalRademacherComplexity_neg]

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B :=
    (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

/-- One-sided high-probability PAC Rademacher generalization bound for `empiricalSupExcess`. -/
theorem measureReal_empiricalSupExcess_le_two_mul_rad_add_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ M)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupExcess P ℱ x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          M * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · have huniv : {x : Fin n → α | empiricalSupExcess P ∅ x ≤
        2 * populationRademacherComplexity (Fin n) P ∅ +
          M * √(Real.log (1 / δ) / (2 * (n : ℝ)))} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, empiricalSupExcess_empty,
        populationRademacherComplexity_empty, mul_zero, zero_add]
      positivity
    rw [huniv, probReal_univ]; linarith
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ a₀)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ a : α, |f a| ≤ C := fun f hf ↦ hbdd f (hsub hf)
  have hosc₀ : ∀ f ∈ ℱ₀, ∀ a b : α, |f a - f b| ≤ M := fun f hf ↦ hosc f (hsub hf)
  have hint₀ : ∀ f ∈ ℱ₀, Integrable f P := fun f hf ↦
    Integrable.of_bound (hm₀ f hf).aestronglyMeasurable C
      (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbd₀ f hf a))
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hrad_nn : 0 ≤ populationRademacherComplexity (Fin n) P ℱ := by
      rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
        populationRademacherComplexity_def]
      exact integral_nonneg fun x ↦
        empiricalRademacherComplexity_nonneg ⟨C, fun f hf i ↦ hbd₀ f hf (x i)⟩
    have hexcess0 : ∀ x : Fin n → α, empiricalSupExcess P ℱ x = 0 := fun x ↦ by
      rw [empiricalSupExcess_def]
      have hzero : ∀ f ∈ ℱ, empiricalExpectation x f - ∫ a, f a ∂P = 0 := fun f hf ↦ by
        have hconst : ∀ a : α, f a = f a₀ := fun a ↦
          sub_eq_zero.mp (abs_nonpos_iff.mp (hosc f hf a a₀))
        have hfun : f = fun _ ↦ f a₀ := funext hconst
        have h1 : empiricalExpectation x f = f a₀ := by rw [hfun, empiricalExpectation_const]
        have h2 : ∫ a, f a ∂P = f a₀ := by
          rw [hfun, integral_const, probReal_univ, one_smul]
        rw [h1, h2, sub_self]
      have himg : (fun f ↦ empiricalExpectation x f - ∫ a, f a ∂P) '' ℱ = {0} := by
        ext r; simp only [mem_image, mem_singleton_iff]
        exact ⟨by rintro ⟨f, hf, rfl⟩; exact hzero f hf, fun hr ↦ ⟨f₀, hf₀, hr ▸ hzero f₀ hf₀⟩⟩
      rw [himg, csSup_singleton]
    have huniv : {x : Fin n → α | empiricalSupExcess P ℱ x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          0 * √(Real.log (1 / δ) / (2 * (n : ℝ)))} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, hexcess0 x, zero_mul, add_zero]
      linarith
    rw [huniv, probReal_univ]; linarith
  · let t : ℝ := M * √(Real.log (1 / δ) / (2 * (n : ℝ)))
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    have ht_nn : 0 ≤ t := mul_nonneg hM_pos.le (Real.sqrt_nonneg _)
    have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hC hbd₀
    have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) P hcnt hm₀ hint₀
      hM_pos hosc₀ ht_nn
    have heq_sup := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) P hsub hmeas hbdd hlim
    have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim
    have hsub_set : {x : Fin n → α | 2 * populationRademacherComplexity (Fin n) P ℱ + t ≤
          empiricalSupExcess P ℱ x} ⊆
        {x : Fin n → α | t ≤ empiricalSupExcess P ℱ₀ x -
          ∫ y, empiricalSupExcess P ℱ₀ y ∂Measure.pi (fun _ : Fin n ↦ P)} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, heq_sup, heq_rad] at hx ⊢; linarith
    have hexp : Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / M ^ 2) = δ := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have harg : -2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / M ^ 2 = -Real.log (1 / δ) := by
        simp only [Fintype.card_fin, t, mul_pow]
        rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]; field_simp
    exact measureReal_compl_ge_one_sub
      (fun x _ ↦ (le_total (empiricalSupExcess P ℱ x) _).elim Or.inl Or.inr)
      (((measureReal_mono hsub_set).trans hmc).trans_eq hexp)

/-- One-sided high-probability PAC Rademacher generalization bound for the negated class
`(-·) '' ℱ`, bounding $\sup_{f \in \mathcal{F}} (\int f\,\mathrm{d}P - \hat{P}_x f)$. -/
theorem measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ M)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupExcess P ((-·) '' ℱ) x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          M * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  have hmeas_neg : ∀ g ∈ (-·) '' ℱ, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg
  have hosc_neg : ∀ g ∈ (-·) '' ℱ, ∀ a b : α, |g a - g b| ≤ M := by
    rintro _ ⟨f, hf, rfl⟩ a b
    change |-f a - -f b| ≤ M
    rw [neg_sub_neg, abs_sub_comm]
    exact hosc f hf a b
  have hbdd_neg : ∀ g ∈ (-·) '' ℱ, ∀ a : α, |g a| ≤ C := by
    rintro _ ⟨f, hf, rfl⟩ a
    simpa [Pi.neg_apply, abs_neg] using hbdd f hf a
  simpa only [populationRademacherComplexity_neg] using
    measureReal_empiricalSupExcess_le_two_mul_rad_add_ge P hn hsep.neg hmeas_neg hM hosc_neg
      hbdd_neg hδ hδ1

/-- Sharp `[0, B]`-bounded one-sided PAC Rademacher bound for `empiricalSupExcess P ((-·) '' ℱ)`
with coefficient `1 * B * √(log (1 / δ) / (2 * n))`. -/
theorem measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge_of_nonneg_le
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, 0 ≤ f a ∧ f a ≤ B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupExcess P ((-·) '' ℱ) x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          B * √(Real.log (1 / δ) / (2 * (n : ℝ)))} :=
  measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge P hn hsep hmeas hB
    (fun f hf a b ↦ abs_le.mpr
      ⟨by linarith [(hbdd f hf a).1, (hbdd f hf b).2],
       by linarith [(hbdd f hf a).2, (hbdd f hf b).1]⟩)
    (fun f hf a ↦ (abs_of_nonneg (hbdd f hf a).1).trans_le (hbdd f hf a).2) hδ hδ1

/-- Relaxed `[0, B]`-bounded one-sided PAC Rademacher bound with population Rademacher complexity
and confidence term `3 * B * √(log (2 / δ) / (2 * n))`, weakening
`measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge_of_nonneg_le`. -/
theorem measureReal_empiricalSupExcess_neg_le_three_mul_rad_add_ge
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, 0 ≤ f a ∧ f a ≤ B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | empiricalSupExcess P ((-·) '' ℱ) x ≤
        2 * populationRademacherComplexity (Fin n) P ℱ +
          3 * B * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  have hsharp := measureReal_empiricalSupExcess_neg_le_two_mul_rad_add_ge_of_nonneg_le
    P hn hsep hmeas hB hbdd hδ hδ1
  have hlog : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have hsqrt : B * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
      3 * B * √(Real.log (2 / δ) / (2 * (n : ℝ))) := by
    have h1 := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hlog (mul_nonneg zero_le_two (Nat.cast_nonneg n)))
    exact (mul_le_mul_of_nonneg_left h1 hB).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine hsharp.trans (measureReal_mono fun x hx ↦ ?_)
  have hx' : empiricalSupExcess P ((-·) '' ℱ) x ≤
      2 * populationRademacherComplexity (Fin n) P ℱ +
        B * √(Real.log (1 / δ) / (2 * (n : ℝ))) := by simpa only [Set.mem_ofPred_eq] using hx
  exact hx'.trans (add_le_add le_rfl hsqrt)

end OneSidedPAC

/-! ### 3. Pseudo-Dimension Rademacher Complexity Upper Bounds -/

section PseudoDimRademacherBounds

/-- Every function class with pseudo-dimension `0` (`HasPseudoDimLe ℱ 0`) is a subsingleton. -/
theorem HasPseudoDimLe.subsingleton_of_zero {α : Type*} {ℱ : Set (α → ℝ)}
    (hpdim : HasPseudoDimLe ℱ 0) : ℱ.Subsingleton := by
  intro f hf g hg
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  have hpair : ∀ {u v : α → ℝ}, u ∈ ℱ → v ∈ ℱ → u a < v a → False := fun {u v} hu hv huv ↦ by
    have h0 : ¬ (u a + v a) / 2 < u a := by linarith
    have h1 : (u a + v a) / 2 < v a := by linarith
    refine hasPseudoDimLe_iff.mp hpdim (fun _ ↦ a) (fun _ ↦ (u a + v a) / 2) fun γ ↦ ?_
    by_cases hγ : γ 0 = true
    · exact ⟨v, hv, fun i ↦ by fin_cases i; simp [hγ, h1]⟩
    · exact ⟨u, hu, fun i ↦ by fin_cases i; simp [hγ, h0]⟩
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · exact hpair hf hg hlt
  · exact hpair hg hf hgt

/-- Any function class with pseudo-dimension `0` has vanishing `empiricalRademacherComplexity`. -/
theorem HasPseudoDimLe.empiricalRademacherComplexity_of_zero {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} (hpdim : HasPseudoDimLe ℱ 0) (x : κ → α) :
    empiricalRademacherComplexity ℱ x = 0 := by
  rcases hpdim.subsingleton_of_zero.eq_empty_or_singleton with rfl | ⟨f₀, rfl⟩ <;> simp

/-- Any function class with pseudo-dimension `0` has vanishing `populationRademacherComplexity`. -/
theorem HasPseudoDimLe.populationRademacherComplexity_of_zero {α : Type*} [MeasurableSpace α]
    (P : Measure α) (κ : Type*) [Fintype κ] {ℱ : Set (α → ℝ)} (hpdim : HasPseudoDimLe ℱ 0) :
    populationRademacherComplexity κ P ℱ = 0 := by
  rcases hpdim.subsingleton_of_zero.eq_empty_or_singleton with rfl | ⟨f₀, rfl⟩ <;> simp

/-- **Empirical Rademacher complexity upper bound via pseudo-dimension**:
if `HasPseudoDimLe ℱ d` with `1 ≤ d ≤ n` and $|f(a)| \le B$ uniformly, then
$\widehat{\mathfrak{R}}_x(\mathcal{F}) \le 3 B \sqrt{d \log(e n / d) / n}$. -/
theorem HasPseudoDimLe.empiricalRademacherComplexity_le_log_div {α : Type*} {ℱ : Set (α → ℝ)}
    {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d) (hd : 1 ≤ d) (hdn : d ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (x : Fin n → α) :
    empiricalRademacherComplexity ℱ x ≤
      3 * B * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hle : empiricalRademacherComplexity ℱ x ≤ 0 :=
      (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨0, fun f hf i ↦ hbdd f hf (x i)⟩).trans
        (absEmpiricalRademacherComplexity_le_of_bdd le_rfl fun f hf i ↦ hbdd f hf (x i))
    simpa using hle
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · rw [empiricalRademacherComplexity_empty]; positivity
  have : Nonempty (Fin n) := ⟨⟨0, hd.trans hdn⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hd.trans hdn)
  set q : ℝ := (n : ℝ) / (d : ℝ)
  have hq_ge : 1 ≤ q := (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
  have hq_pos : 0 < q := by positivity
  let ε₀ : ℝ≥0 := ⟨B * √((d : ℝ) / (n : ℝ)), mul_nonneg hB_pos.le (Real.sqrt_nonneg _)⟩
  have hε₀_pos : 0 < (ε₀ : ℝ) := by
    change 0 < B * √((d : ℝ) / (n : ℝ))
    exact mul_pos hB_pos (Real.sqrt_pos.mpr (div_pos hd_pos hn_pos))
  have hε₀_le : (ε₀ : ℝ) ≤ 2 * B := by
    have hsqrt_le : √((d : ℝ) / (n : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
    change B * √((d : ℝ) / (n : ℝ)) ≤ 2 * B; nlinarith
  have hcov_ne := hpdim.coveringNumber_evalSet_ne_top hbdd hε₀_pos x
  have hrad_cov := empiricalRademacherComplexity_le_of_coveringNumber_evalSet x hB_pos.le
    (fun f hf i ↦ hbdd f hf (x i)) hcov_ne
  rw [Fintype.card_fin] at hrad_cov
  set N : ℕ := (Metric.coveringNumber ε₀ (evalSet ℱ x)).toNat
  have hN_pos : 1 ≤ N := by
    have hpos : 0 < Metric.coveringNumber ε₀ (evalSet ℱ x) :=
      Metric.coveringNumber_pos_iff.mpr ((evalSet_nonempty_iff (x := x)).mpr hℱ)
    have hne0 : N ≠ 0 := fun h0 ↦
      hpos.ne' (by rw [← ENat.natCast_toNat hcov_ne]; simpa [N] using h0)
    omega
  have hN_le := hpdim.coveringNumber_evalSet_le_exp_mul_div_pow hbdd hd hdn hε₀_pos hε₀_le x
  have hratio_eq : 2 * Real.exp 1 * (n : ℝ) * B / ((ε₀ : ℝ) * (d : ℝ)) =
      2 * Real.exp 1 * q * √q := by
    have hsqrt_inv : √((d : ℝ) / (n : ℝ)) * √q = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      dsimp [q]
      rw [div_mul_div_cancel₀ hn_pos.ne', div_self hd_pos.ne', Real.sqrt_one]
    change 2 * Real.exp 1 * (n : ℝ) * B / (B * √((d : ℝ) / (n : ℝ)) * (d : ℝ)) =
      2 * Real.exp 1 * q * √q
    calc 2 * Real.exp 1 * (n : ℝ) * B / (B * √((d : ℝ) / (n : ℝ)) * (d : ℝ))
        = (2 * Real.exp 1 * ((n : ℝ) / (d : ℝ))) / √((d : ℝ) / (n : ℝ)) := by
            field_simp [hB_pos.ne', hd_pos.ne']
      _ = 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * √((n : ℝ) / (d : ℝ)) := by
            rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (div_pos hd_pos hn_pos))]
            calc 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ))
                = 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * 1 := (mul_one _).symm
              _ = 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) *
                    (√((d : ℝ) / (n : ℝ)) * √((n : ℝ) / (d : ℝ))) := by rw [hsqrt_inv]
              _ = 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * √((n : ℝ) / (d : ℝ)) *
                    √((d : ℝ) / (n : ℝ)) := by ring
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hlog_N : Real.log (N : ℝ) ≤ (d : ℝ) * Real.log (2 * Real.exp 1 * q * √q) := by
    have h := Real.log_le_log hN_cast_pos (hratio_eq ▸ hN_le)
    rwa [Real.log_pow] at h
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt_q_le : √q ≤ q := by
    rw [Real.sqrt_le_left hq_pos.le]; nlinarith
  have hpoly_le : 2 * Real.exp 1 * q * √q ≤ (Real.exp 1 * q) ^ 2 := by
    calc 2 * Real.exp 1 * q * √q
        ≤ Real.exp 1 * Real.exp 1 * q * q := by gcongr
      _ = (Real.exp 1 * q) ^ 2 := by ring
  have hlog_poly : Real.log (2 * Real.exp 1 * q * √q) ≤ 2 * Real.log (Real.exp 1 * q) := by
    have h := Real.log_le_log (by positivity) hpoly_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_N2 : 2 * Real.log (N : ℝ) ≤ 4 * ((d : ℝ) * Real.log (Real.exp 1 * q)) := by
    have := mul_le_mul_of_nonneg_left hlog_poly hd_pos.le
    linarith
  have hlog_eq_pos : 1 ≤ Real.log (Real.exp 1 * q) := by
    have hge : Real.exp 1 ≤ Real.exp 1 * q := le_mul_of_one_le_right (Real.exp_pos 1).le hq_ge
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hge
  have hterm1 : (ε₀ : ℝ) ≤ B * √((d : ℝ) * Real.log (Real.exp 1 * q) / (n : ℝ)) := by
    change B * √((d : ℝ) / (n : ℝ)) ≤ _
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hB_pos.le
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hd_pos.le hlog_eq_pos) hn_pos.le
  have hterm2 : B * √(2 * Real.log (N : ℝ) / (n : ℝ)) ≤
      2 * B * √((d : ℝ) * Real.log (Real.exp 1 * q) / (n : ℝ)) := by
    have h4 : √(2 * Real.log (N : ℝ) / (n : ℝ)) ≤
        √(4 * ((d : ℝ) * Real.log (Real.exp 1 * q) / (n : ℝ))) :=
      Real.sqrt_le_sqrt
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog_N2 hn_pos.le)
    have hsqrt : √(2 * Real.log (N : ℝ) / (n : ℝ)) ≤
        2 * √((d : ℝ) * Real.log (Real.exp 1 * q) / (n : ℝ)) :=
      h4.trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
    exact (mul_le_mul_of_nonneg_left hsqrt hB_pos.le).trans_eq (by ring)
  have hcomb : empiricalRademacherComplexity ℱ x ≤
      3 * B * √((d : ℝ) * Real.log (Real.exp 1 * q) / (n : ℝ)) := by
    linarith
  simpa [q, mul_div_assoc] using hcomb

/-- **Population Rademacher complexity upper bound via pseudo-dimension** ($1 \le d \le n$):
if `HasPseudoDimLe ℱ d` with `1 ≤ d ≤ n`, `HasCountablePointwiseDense ℱ`, and $|f(a)| \le B$, then
$\mathfrak{R}_{n, P}(\mathcal{F}) \le 3 B \sqrt{d \log(e n / d) / n}$. -/
theorem HasPseudoDimLe.populationRademacherComplexity_le_log_div {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hd : 1 ≤ d) (hdn : d ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) :
    populationRademacherComplexity (Fin n) P ℱ ≤
      3 * B * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  refine (integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf)) hB
      (fun f hf ↦ hbdd f (hsub hf)))
    (integrable_const _) fun x ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  dsimp only
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
  exact hpdim.empiricalRademacherComplexity_le_log_div hd hdn hB hbdd x

/-- **Population Rademacher complexity upper bound via pseudo-dimension** for all $0 \le d \le n$,
yielding `0` when `d = 0` and $3 B \sqrt{d \log(e n / d) / n}$ when `1 ≤ d`. -/
theorem HasPseudoDimLe.populationRademacherComplexity_le_of_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hdn : d ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) :
    populationRademacherComplexity (Fin n) P ℱ ≤
      if d = 0 then 0
      else 3 * B * √((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hpdim.populationRademacherComplexity_of_zero P (Fin n)]
  · simpa [Nat.ne_of_gt hd] using
      hpdim.populationRademacherComplexity_le_log_div P hsep hmeas hd hdn hB hbdd

end PseudoDimRademacherBounds

end ProbabilityTheory
