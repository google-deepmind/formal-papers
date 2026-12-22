module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicWeakLaw
import Mathlib.Probability.Independence.Integration

/-!
# Elementary High-Moment Bounds and Product-Measure Partial Expectations

Foundations (under standard Lean axioms) for high-moment resolvent expansions (fluctuation averaging
and isotropic
local law):
1. Elementary `L^m` moment inequalities (Jensen, Finset Minkowski, generalized Hölder, and
   good/bad-event splitting) without `Lp`/`ENNReal` boilerplate.
2. Strictly pointwise partial expectations `partialExp` and partial fluctuations `partialFluct` on
   finite product probability measures `Measure.pi ν`, with measurability, independence
   preservation, Fubini invariance, orthogonality, conjugation, and `L^m` contraction.
3. Hermitian upper-triangular Wigner product pushforward `upperMatrix` / `wignerEntryMeasures`,
   pointwise identification of `partialFluct` on `(G^{(T)}_{ii})⁻¹` with `H_{ii} - diagFluct`,
   and explicit `L^q` moment bounds on `(G^{(T)}_{ii})⁻¹`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary `L^m` moment inequalities -/

section ElementaryMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a finite measure space, `L^q` integrability (`1 ≤ m ≤ q`) implies `L^m` integrability. -/
theorem integrable_norm_pow_of_le_pow [IsFiniteMeasure μ] {f : Ω → ℂ} {m q : ℕ}
    (hmq : m ≤ q) (hf : AEStronglyMeasurable f μ)
    (hq : Integrable (fun ω ↦ ‖f ω‖ ^ q) μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ m) μ :=
  integrable_norm_pow_of_le hf hmq hq

/-- On a finite measure space, `L^m` integrability (`1 ≤ m`) implies Bochner integrability. -/
theorem integrable_of_integrable_norm_pow [IsFiniteMeasure μ] {f : Ω → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AEStronglyMeasurable f μ) (hmf : Integrable (fun ω ↦ ‖f ω‖ ^ m) μ) :
    Integrable f μ := by
  have h1 := integrable_norm_pow_of_le hf hm hmf
  simp only [pow_one] at h1
  exact h1.mono' hf (.of_forall fun _ ↦ le_rfl)

/-- Jensen inequality `‖∫ f‖^m ≤ ∫ ‖f‖^m` on a probability measure space. -/
theorem norm_integral_pow_le_integral_norm_pow [IsProbabilityMeasure μ] {f : Ω → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AEStronglyMeasurable f μ) (hmf : Integrable (fun ω ↦ ‖f ω‖ ^ m) μ) :
    ‖∫ ω, f ω ∂μ‖ ^ m ≤ ∫ ω, ‖f ω‖ ^ m ∂μ := by
  have hI_nn : 0 ≤ ∫ ω, ‖f ω‖ ^ m ∂μ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) m
  have hf_int : Integrable f μ := integrable_of_integrable_norm_pow hm hf hmf
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hae : ∀ᵐ ω ∂μ, ‖f ω‖ ^ m = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) m) hmf).mp hI0.symm
    have hf0 : f =ᵐ[μ] fun _ ↦ (0 : ℂ) := hae.mono fun ω hω ↦ by
      have : ‖f ω‖ = 0 := (pow_eq_zero_iff (by omega : m ≠ 0)).mp hω
      exact norm_eq_zero.mp this
    rw [integral_congr_ae hf0, integral_zero, norm_zero, zero_pow (by omega), ← hI0]
  · set I : ℝ := ∫ ω, ‖f ω‖ ^ m ∂μ
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    set t : ℝ := I ^ ((m : ℝ)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hI_pos _
    have ht_pow : t ^ m = I := by
      rw [← Real.rpow_natCast t m, ← Real.rpow_mul hI_pos.le, inv_mul_cancel₀ hm_pos.ne',
        Real.rpow_one]
    have hpt (ω : Ω) : ‖f ω‖ / t ≤ (m : ℝ)⁻¹ * (‖f ω‖ ^ m / I) + (1 - (m : ℝ)⁻¹) := by
      have hw1 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
      have hw2 : (0 : ℝ) ≤ 1 - (m : ℝ)⁻¹ := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
        linarith
      have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (p₁ := (‖f ω‖ / t) ^ m) (p₂ := 1) (by positivity) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, div_pow, ht_pow] at hy
      have hlhs : ((‖f ω‖ ^ m / I) ^ (m : ℝ)⁻¹) = ‖f ω‖ / t := by
        rw [← ht_pow, ← div_pow, ← Real.rpow_natCast (‖f ω‖ / t) m,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
      rwa [hlhs] at hy
    have hrhs_int : Integrable (fun ω ↦ (m : ℝ)⁻¹ * (‖f ω‖ ^ m / I) + (1 - (m : ℝ)⁻¹)) μ :=
      ((hmf.div_const I).const_mul (m : ℝ)⁻¹).add (integrable_const _)
    have hint_le : (∫ ω, ‖f ω‖ ∂μ) / t ≤ 1 := by
      have h1 := integral_mono (hf_int.norm.div_const t) hrhs_int hpt
      rw [integral_div, integral_add ((hmf.div_const I).const_mul _) (integrable_const _),
        integral_const_mul, integral_div, integral_const, probReal_univ, one_smul,
        div_self hI_pos.ne', mul_one, add_sub_cancel] at h1
      exact h1
    have hnorm_le : ‖∫ ω, f ω ∂μ‖ ≤ t := by
      have htri : ‖∫ ω, f ω ∂μ‖ ≤ ∫ ω, ‖f ω‖ ∂μ := norm_integral_le_integral_norm f
      have h2 : ∫ ω, ‖f ω‖ ∂μ ≤ t := by rwa [div_le_one ht_pos] at hint_le
      exact htri.trans h2
    calc ‖∫ ω, f ω ∂μ‖ ^ m ≤ t ^ m := pow_le_pow_left₀ (norm_nonneg _) hnorm_le m
      _ = I := ht_pow

/-- Finset Minkowski `L^m` bound: if `∫ ‖f i‖^m ≤ (B i)^m` with `0 < B i` for `i ∈ s`, then
`‖∑ i ∈ s, f i‖^m` is integrable and `∫ ‖∑ i ∈ s, f i‖^m ≤ (∑ i ∈ s, B i)^m`. -/
theorem integral_norm_sum_pow_le {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ} {B : ι → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hB : ∀ i ∈ s, 0 < B i)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ ‖f i ω‖ ^ m) μ)
    (hbd : ∀ i ∈ s, ∫ ω, ‖f i ω‖ ^ m ∂μ ≤ B i ^ m) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, f i ω‖ ^ m) μ ∧
      ∫ ω, ‖∑ i ∈ s, f i ω‖ ^ m ∂μ ≤ (∑ i ∈ s, B i) ^ m := by
  by_cases hs : s = ∅
  · subst hs; simp [zero_pow (by omega : m ≠ 0)]
  · set S : ℝ := ∑ i ∈ s, B i
    have hS_pos : 0 < S := Finset.sum_pos hB (Finset.ne_empty_iff_nonempty.mp hs)
    let w : ι → ℝ := fun i ↦ B i / S
    have hw_nn (i : ι) (hi : i ∈ s) : 0 ≤ w i := div_nonneg (hB i hi).le hS_pos.le
    have hw_sum : ∑ i ∈ s, w i = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hS_pos.ne'
    have hpt (ω : Ω) :
        ‖∑ i ∈ s, f i ω‖ ^ m ≤ S ^ m * ∑ i ∈ s, w i * (‖f i ω‖ ^ m / B i ^ m) := by
      have hconv := (convexOn_pow m).map_sum_le hw_nn hw_sum
        (p := fun i ↦ ‖f i ω‖ / B i) (fun i hi ↦ div_nonneg (norm_nonneg _) (hB i hi).le)
      have hsum_eq : ∑ i ∈ s, w i * (‖f i ω‖ / B i) = (∑ i ∈ s, ‖f i ω‖) / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        dsimp only [w]
        field_simp [(hB i hi).ne', hS_pos.ne']
      simp only [smul_eq_mul, hsum_eq, div_pow] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hS_pos.le m)
      rw [mul_div_cancel₀ _ (pow_pos hS_pos m).ne'] at hmul
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i ↦ f i ω)) m).trans hmul
    have hrhs_int : Integrable (fun ω ↦ S ^ m * ∑ i ∈ s, w i * (‖f i ω‖ ^ m / B i ^ m)) μ :=
      (integrable_finsetSum s fun i hi ↦
        ((hint i hi).div_const (B i ^ m)).const_mul (w i)).const_mul (S ^ m)
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖∑ i ∈ s, f i ω‖ ^ m) μ :=
      (Finset.aestronglyMeasurable_fun_sum s hf).norm.pow m
    have hlhs_int : Integrable (fun ω ↦ ‖∑ i ∈ s, f i ω‖ ^ m) μ :=
      hrhs_int.mono' hmeas (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt ω)
    refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans ?_⟩
    rw [integral_const_mul,
      integral_finsetSum s fun i hi ↦ ((hint i hi).div_const (B i ^ m)).const_mul (w i)]
    calc S ^ m * ∑ i ∈ s, ∫ ω, w i * (‖f i ω‖ ^ m / B i ^ m) ∂μ
        ≤ S ^ m * ∑ i ∈ s, w i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
            (pow_nonneg hS_pos.le m)
          rw [integral_const_mul, integral_div]
          have hdiv : (∫ ω, ‖f i ω‖ ^ m ∂μ) / B i ^ m ≤ 1 :=
            (div_le_one (pow_pos (hB i hi) m)).mpr (hbd i hi)
          have := mul_le_mul_of_nonneg_left hdiv (hw_nn i hi)
          rwa [mul_one] at this
      _ = S ^ m := by rw [hw_sum, mul_one]

/-- Generalized Hölder bound for a product of `m` factors (`1 ≤ m`): proves both integrability of
the product and `‖∫ ∏ a, f a‖ ≤ ∏ a, B a`. -/
theorem integral_prod_norm_le_prod_bound {m : ℕ} (hm : 1 ≤ m)
    {f : Fin m → Ω → ℂ} {B : Fin m → ℝ}
    (hB : ∀ a, 0 < B a) (hf : ∀ a, AEStronglyMeasurable (f a) μ)
    (hint : ∀ a, Integrable (fun ω ↦ ‖f a ω‖ ^ m) μ)
    (hbd : ∀ a, ∫ ω, ‖f a ω‖ ^ m ∂μ ≤ B a ^ m) :
    Integrable (fun ω ↦ ∏ a : Fin m, f a ω) μ ∧
      ‖∫ ω, (∏ a : Fin m, f a ω) ∂μ‖ ≤ ∏ a : Fin m, B a := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set P : ℝ := ∏ a : Fin m, B a
  have hP_pos : 0 < P := Finset.prod_pos fun a _ ↦ hB a
  have hpt (ω : Ω) :
      ‖∏ a : Fin m, f a ω‖ ≤ P * ∑ a : Fin m, (m : ℝ)⁻¹ * (‖f a ω‖ ^ m / B a ^ m) := by
    have ham := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
      (w := fun _ : Fin m ↦ (m : ℝ)⁻¹) (z := fun a ↦ (‖f a ω‖ / B a) ^ m)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne'])
      (fun a _ ↦ pow_nonneg (div_nonneg (norm_nonneg _) (hB a).le) m)
    have hlhs : ∏ a : Fin m, ((‖f a ω‖ / B a) ^ m) ^ (m : ℝ)⁻¹ =
        (∏ a : Fin m, ‖f a ω‖) / P := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [← Real.rpow_natCast (‖f a ω‖ / B a) m, ← Real.rpow_mul (div_nonneg (norm_nonneg _)
        (hB a).le), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    simp_rw [hlhs, div_pow] at ham
    have hmul := mul_le_mul_of_nonneg_left ham hP_pos.le
    rw [mul_div_cancel₀ _ hP_pos.ne', ← norm_prod] at hmul
    exact hmul
  have hrhs_int : Integrable (fun ω ↦ P * ∑ a : Fin m, (m : ℝ)⁻¹ * (‖f a ω‖ ^ m / B a ^ m)) μ :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      ((hint a).div_const (B a ^ m)).const_mul (m : ℝ)⁻¹).const_mul P
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∏ a : Fin m, f a ω) μ :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun a _ ↦ hf a
  have hprod_int : Integrable (fun ω ↦ ∏ a : Fin m, f a ω) μ :=
    hrhs_int.mono' hmeas (.of_forall hpt)
  refine ⟨hprod_int, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono hprod_int.norm hrhs_int hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦
    ((hint a).div_const (B a ^ m)).const_mul (m : ℝ)⁻¹]
  calc P * ∑ a : Fin m, ∫ ω, (m : ℝ)⁻¹ * (‖f a ω‖ ^ m / B a ^ m) ∂μ
      ≤ P * ∑ _ : Fin m, (m : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hP_pos.le
        rw [integral_const_mul, integral_div]
        have hdiv : (∫ ω, ‖f a ω‖ ^ m ∂μ) / B a ^ m ≤ 1 :=
          (div_le_one (pow_pos (hB a) m)).mpr (hbd a)
        have := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
        rwa [mul_one] at this
    _ = P := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']

/-- Two-factor `L^m` product bound from `L^{2m}` bounds via AM-GM. -/
theorem integral_norm_pow_mul_le {f g : Ω → ℂ} {B₁ B₂ : ℝ} {m : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hif : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * m)) μ)
    (hig : Integrable (fun ω ↦ ‖g ω‖ ^ (2 * m)) μ)
    (hbf : ∫ ω, ‖f ω‖ ^ (2 * m) ∂μ ≤ B₁ ^ (2 * m))
    (hbg : ∫ ω, ‖g ω‖ ^ (2 * m) ∂μ ≤ B₂ ^ (2 * m)) :
    Integrable (fun ω ↦ ‖f ω * g ω‖ ^ m) μ ∧
      ∫ ω, ‖f ω * g ω‖ ^ m ∂μ ≤ (B₁ * B₂) ^ m := by
  have hB1m : 0 < B₁ ^ m := pow_pos hB₁ m
  have hB2m : 0 < B₂ ^ m := pow_pos hB₂ m
  have hpt (ω : Ω) :
      ‖f ω * g ω‖ ^ m ≤
        (1 / 2 : ℝ) * ((B₂ / B₁) ^ m * ‖f ω‖ ^ (2 * m) + (B₁ / B₂) ^ m * ‖g ω‖ ^ (2 * m)) := by
    rw [norm_mul, mul_pow]
    have hsq : 0 ≤ (‖f ω‖ ^ m / B₁ ^ m - ‖g ω‖ ^ m / B₂ ^ m) ^ 2 := sq_nonneg _
    have hmul := mul_nonneg (mul_nonneg hB1m.le hB2m.le) hsq
    have hid : B₁ ^ m * B₂ ^ m * (‖f ω‖ ^ m / B₁ ^ m - ‖g ω‖ ^ m / B₂ ^ m) ^ 2 =
        (B₂ / B₁) ^ m * ‖f ω‖ ^ (2 * m) + (B₁ / B₂) ^ m * ‖g ω‖ ^ (2 * m) -
          2 * (‖f ω‖ ^ m * ‖g ω‖ ^ m) := by
      rw [div_pow, div_pow, show 2 * m = m * 2 by ring, pow_mul, pow_mul]
      field_simp [hB1m.ne', hB2m.ne']; ring
    linarith
  have hrhs_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ((B₂ / B₁) ^ m * ‖f ω‖ ^ (2 * m) + (B₁ / B₂) ^ m * ‖g ω‖ ^ (2 * m))) μ :=
    ((hif.const_mul _).add (hig.const_mul _)).const_mul _
  have hlhs_int : Integrable (fun ω ↦ ‖f ω * g ω‖ ^ m) μ :=
    hrhs_int.mono' ((hf.mul hg).norm.pow m) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt ω)
  refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (hif.const_mul _) (hig.const_mul _),
    integral_const_mul, integral_const_mul]
  have h1 : (B₂ / B₁) ^ m * ∫ ω, ‖f ω‖ ^ (2 * m) ∂μ ≤ (B₁ * B₂) ^ m := by
    refine (mul_le_mul_of_nonneg_left hbf (by positivity)).trans ?_
    rw [div_pow, mul_pow, show 2 * m = m + m by ring, pow_add]
    field_simp [hB1m.ne']; rfl
  have h2 : (B₁ / B₂) ^ m * ∫ ω, ‖g ω‖ ^ (2 * m) ∂μ ≤ (B₁ * B₂) ^ m := by
    refine (mul_le_mul_of_nonneg_left hbg (by positivity)).trans ?_
    rw [div_pow, mul_pow, show 2 * m = m + m by ring, pow_add]
    field_simp [hB2m.ne']; exact le_rfl
  linarith

/-- Good/bad-event `L^m` splitting bound: if `‖f‖ ≤ b` on measurable `E`,
`∫ ‖f‖^{2m} ≤ M^{2m}`, and `μ.real Eᶜ ≤ δ`, then `∫ ‖f‖^m ≤ b^m + M^m * √δ`. -/
theorem integral_norm_pow_split_event [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℂ} {m : ℕ} {b M δ : ℝ} (hm : 1 ≤ m) (hb : 0 ≤ b) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hf : AEStronglyMeasurable f μ)
    (h2m : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * m)) μ)
    (hgood : ∀ ω ∈ E, ‖f ω‖ ≤ b)
    (hbad_mom : ∫ ω, ‖f ω‖ ^ (2 * m) ∂μ ≤ M ^ (2 * m))
    (hbad_prob : μ.real Eᶜ ≤ δ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ m) μ ∧
      ∫ ω, ‖f ω‖ ^ m ∂μ ≤ b ^ m + M ^ m * Real.sqrt δ := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ m) μ :=
    integrable_norm_pow_of_le hf (by omega) h2m
  refine ⟨hint, ?_⟩
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hzero : μ Eᶜ = 0 := by
      have hreal : μ.real Eᶜ = 0 := le_antisymm hbad_prob measureReal_nonneg
      rw [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top μ Eᶜ)
    have hae : ∀ᵐ ω ∂μ, ω ∈ E := by
      rw [ae_iff]; simpa only [Set.compl_def] using hzero
    have hle : ∀ᵐ ω ∂μ, ‖f ω‖ ^ m ≤ b ^ m :=
      hae.mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) (hgood ω hω) m
    have := integral_mono_ae hint (integrable_const (b ^ m)) hle
    simpa [probReal_univ] using this
  · rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have h0 : ∫ ω, ‖f ω‖ ^ (2 * m) ∂μ = 0 := by
        rw [zero_pow (by omega : 2 * m ≠ 0)] at hbad_mom
        exact le_antisymm hbad_mom (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      have hae : ∀ᵐ ω ∂μ, ‖f ω‖ ^ (2 * m) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) _) h2m).mp h0
      have hae' : (fun ω ↦ ‖f ω‖ ^ m) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae.mono fun ω hω ↦ by
        have hnf : ‖f ω‖ = 0 := (pow_eq_zero_iff (by omega : 2 * m ≠ 0)).mp hω
        dsimp only
        rw [hnf, zero_pow (by omega)]
      rw [integral_congr_ae hae', integral_zero]
      positivity
    · set t : ℝ := M ^ m / Real.sqrt δ
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      have ht_pos : 0 < t := div_pos (pow_pos hM_pos m) hsqrt_pos
      have hpt (ω : Ω) :
          ‖f ω‖ ^ m ≤ b ^ m + (1 / (2 * t)) * ‖f ω‖ ^ (2 * m) +
            (t / 2) * Eᶜ.indicator (1 : Ω → ℝ) ω := by
        by_cases hω : ω ∈ E
        · have h1 : ‖f ω‖ ^ m ≤ b ^ m := pow_le_pow_left₀ (norm_nonneg _) (hgood ω hω) m
          have h2 : 0 ≤ (1 / (2 * t)) * ‖f ω‖ ^ (2 * m) := by positivity
          have h3 : 0 ≤ (t / 2) * Eᶜ.indicator (1 : Ω → ℝ) ω := by
            rw [Set.indicator_of_notMem (by simpa using hω)]; simp
          linarith
        · have hind : Eᶜ.indicator (1 : Ω → ℝ) ω = 1 := Set.indicator_of_mem hω _
          rw [hind, mul_one]
          have hsq : 0 ≤ (‖f ω‖ ^ m - t) ^ 2 := sq_nonneg _
          have hpow : (‖f ω‖ ^ m) ^ 2 = ‖f ω‖ ^ (2 * m) := by rw [← pow_mul, mul_comm]
          have hdiv := div_nonneg hsq (mul_nonneg zero_le_two ht_pos.le)
          have hid : (‖f ω‖ ^ m - t) ^ 2 / (2 * t) =
              1 / (2 * t) * ‖f ω‖ ^ (2 * m) + t / 2 - ‖f ω‖ ^ m := by
            rw [sub_sq, hpow]; field_simp [ht_pos.ne']; ring
          have hb_nn : 0 ≤ b ^ m := pow_nonneg hb m
          linarith
      have hind_int : Integrable (Eᶜ.indicator (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hE.compl
      have hpart1 : Integrable (fun ω ↦ b ^ m + 1 / (2 * t) * ‖f ω‖ ^ (2 * m)) μ :=
        (integrable_const (b ^ m)).add (h2m.const_mul (1 / (2 * t)))
      have hpart2 : Integrable (fun ω ↦ t / 2 * Eᶜ.indicator (1 : Ω → ℝ) ω) μ :=
        hind_int.const_mul (t / 2)
      have hrhs_int : Integrable (fun ω ↦
          b ^ m + (1 / (2 * t)) * ‖f ω‖ ^ (2 * m) +
            (t / 2) * Eᶜ.indicator (1 : Ω → ℝ) ω) μ := hpart1.add hpart2
      refine (integral_mono hint hrhs_int hpt).trans ?_
      rw [integral_add hpart1 hpart2,
        integral_add (integrable_const (b ^ m)) (h2m.const_mul (1 / (2 * t))),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_indicator_one hE.compl]
      have h1 : 1 / (2 * t) * ∫ ω, ‖f ω‖ ^ (2 * m) ∂μ ≤ (1 / 2) * (M ^ m * Real.sqrt δ) := by
        refine (mul_le_mul_of_nonneg_left hbad_mom (by positivity)).trans ?_
        dsimp only [t]
        rw [show 2 * m = m + m by ring, pow_add]
        field_simp [(pow_pos hM_pos m).ne', hsqrt_pos.ne']; rfl
      have h2 : t / 2 * μ.real Eᶜ ≤ (1 / 2) * (M ^ m * Real.sqrt δ) := by
        refine (mul_le_mul_of_nonneg_left hbad_prob (by positivity)).trans ?_
        dsimp only [t]
        have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
        field_simp [hsqrt_pos.ne']; nlinarith
      linarith

end ElementaryMoments

/-! ### Pointwise partial expectations on finite product probability spaces -/

section ProductPartialExpectation

variable {ι : Type*} [DecidableEq ι]

/-- Replace coordinates in `S` of `u : ι → α` by `v : {p // p ∈ S} → α`. -/
def replaceSet {α : Type*} (S : Finset ι) (u : ι → α) (v : {p // p ∈ S} → α) : ι → α :=
  fun p ↦ if h : p ∈ S then v ⟨p, h⟩ else u p

@[simp] theorem replaceSet_of_mem {α : Type*} (S : Finset ι) (u : ι → α)
    (v : {p // p ∈ S} → α) {p : ι} (hp : p ∈ S) : replaceSet S u v p = v ⟨p, hp⟩ := by
  simp [replaceSet, hp]

@[simp] theorem replaceSet_of_notMem {α : Type*} (S : Finset ι) (u : ι → α)
    (v : {p // p ∈ S} → α) {p : ι} (hp : p ∉ S) : replaceSet S u v p = u p := by
  simp [replaceSet, hp]

theorem measurable_replaceSet (S : Finset ι) :
    Measurable fun uv : (ι → ℂ) × ({p // p ∈ S} → ℂ) ↦ replaceSet S uv.1 uv.2 := by
  refine Measurable.of_eval fun p ↦ ?_
  dsimp only [replaceSet]
  split_ifs with h
  · exact (measurable_pi_apply (⟨p, h⟩ : {p // p ∈ S})).comp measurable_snd
  · exact (measurable_pi_apply p).comp measurable_fst

/-- Coordinate independence predicate: `f u` does not depend on coordinates `u p` for `p ∈ S`. -/
@[expose] def IndepOf (S : Finset ι) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ u v, f (replaceSet S u v) = f u

@[simp] theorem indepOf_const (S : Finset ι) (c : ℂ) : IndepOf S (fun _ ↦ c) := fun _ _ ↦ rfl

theorem IndepOf.mono {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) {f : (ι → ℂ) → ℂ}
    (hf : IndepOf S₂ f) : IndepOf S₁ f := fun u v ↦ by
  let w : {p // p ∈ S₂} → ℂ := fun q ↦ if h : q.val ∈ S₁ then v ⟨q.val, h⟩ else u q.val
  have heq : replaceSet S₁ u v = replaceSet S₂ u w := by
    ext p
    by_cases h1 : p ∈ S₁
    · simp [replaceSet, h1, hsub h1, w]
    · by_cases h2 : p ∈ S₂ <;> simp [replaceSet, h1, h2, w]
  rw [heq]; exact hf u w

theorem IndepOf.add {S : Finset ι} {f g : (ι → ℂ) → ℂ} (hf : IndepOf S f) (hg : IndepOf S g) :
    IndepOf S (fun u ↦ f u + g u) := fun u v ↦ by dsimp only; rw [hf u v, hg u v]

theorem IndepOf.sub {S : Finset ι} {f g : (ι → ℂ) → ℂ} (hf : IndepOf S f) (hg : IndepOf S g) :
    IndepOf S (fun u ↦ f u - g u) := fun u v ↦ by dsimp only; rw [hf u v, hg u v]

theorem IndepOf.neg {S : Finset ι} {f : (ι → ℂ) → ℂ} (hf : IndepOf S f) :
    IndepOf S (fun u ↦ -f u) := fun u v ↦ by dsimp only; rw [hf u v]

theorem IndepOf.mul {S : Finset ι} {f g : (ι → ℂ) → ℂ} (hf : IndepOf S f) (hg : IndepOf S g) :
    IndepOf S (fun u ↦ f u * g u) := fun u v ↦ by dsimp only; rw [hf u v, hg u v]

theorem IndepOf.conj {S : Finset ι} {f : (ι → ℂ) → ℂ} (hf : IndepOf S f) :
    IndepOf S (fun u ↦ star (f u)) := fun u v ↦ by dsimp only; rw [hf u v]

theorem IndepOf.finset_prod {α : Type*} {S : Finset ι} {s : Finset α}
    {f : α → (ι → ℂ) → ℂ} (hf : ∀ a ∈ s, IndepOf S (f a)) :
    IndepOf S (fun u ↦ ∏ a ∈ s, f a u) := fun u v ↦
  Finset.prod_congr rfl fun a ha ↦ hf a ha u v

theorem IndepOf.finset_sum {α : Type*} {S : Finset ι} {s : Finset α}
    {f : α → (ι → ℂ) → ℂ} (hf : ∀ a ∈ s, IndepOf S (f a)) :
    IndepOf S (fun u ↦ ∑ a ∈ s, f a u) := fun u v ↦
  Finset.sum_congr rfl fun a ha ↦ hf a ha u v

/-- Strictly pointwise partial expectation integrating out the coordinates in `S`. -/
@[expose] def partialExp (ν : ι → Measure ℂ) (S : Finset ι) (f : (ι → ℂ) → ℂ) (u : ι → ℂ) : ℂ :=
  ∫ v, f (replaceSet S u v) ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p)

/-- Definitional expansion of `partialExp`. -/
theorem partialExp_def (ν : ι → Measure ℂ) (S : Finset ι) (f : (ι → ℂ) → ℂ) (u : ι → ℂ) :
    partialExp ν S f u =
      ∫ v, f (replaceSet S u v) ∂(Measure.pi fun p : {p // p ∈ S} ↦ ν p) := rfl

/-- Strictly pointwise partial fluctuation `Q_S f = f - E_S f`. -/
def partialFluct (ν : ι → Measure ℂ) (S : Finset ι) (f : (ι → ℂ) → ℂ) (u : ι → ℂ) : ℂ :=
  f u - partialExp ν S f u

theorem partialExp_stronglyMeasurable (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset ι) {f : (ι → ℂ) → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (partialExp ν S f) :=
  (hf.comp_measurable (measurable_replaceSet S)).integral_prod_right'

theorem partialFluct_stronglyMeasurable (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset ι) {f : (ι → ℂ) → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (partialFluct ν S f) :=
  hf.sub (partialExp_stronglyMeasurable ν S hf)

@[simp] theorem partialExp_of_indepOf (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    {S : Finset ι} {f : (ι → ℂ) → ℂ} (hf : IndepOf S f) (u : ι → ℂ) :
    partialExp ν S f u = f u := by
  simp only [partialExp, hf u, integral_const, probReal_univ, one_smul]

@[simp] theorem partialFluct_of_indepOf (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    {S : Finset ι} {f : (ι → ℂ) → ℂ} (hf : IndepOf S f) (u : ι → ℂ) :
    partialFluct ν S f u = 0 := by
  simp [partialFluct, hf]

theorem partialExp_mul_of_indepOf_right (ν : ι → Measure ℂ) {S : Finset ι}
    {f g : (ι → ℂ) → ℂ} (hg : IndepOf S g) (u : ι → ℂ) :
    partialExp ν S (fun x ↦ f x * g x) u = partialExp ν S f u * g u := by
  simp only [partialExp, hg u, integral_mul_const]

theorem partialExp_mul_of_indepOf_left (ν : ι → Measure ℂ) {S : Finset ι}
    {f g : (ι → ℂ) → ℂ} (hf : IndepOf S f) (u : ι → ℂ) :
    partialExp ν S (fun x ↦ f x * g x) u = f u * partialExp ν S g u := by
  simp only [partialExp, hf u, integral_const_mul]

theorem partialFluct_mul_of_indepOf_right (ν : ι → Measure ℂ) {S : Finset ι}
    {f g : (ι → ℂ) → ℂ} (hg : IndepOf S g) (u : ι → ℂ) :
    partialFluct ν S (fun x ↦ f x * g x) u = partialFluct ν S f u * g u := by
  simp only [partialFluct, partialExp_mul_of_indepOf_right ν hg u, sub_mul]

/-- Partial expectation preserves independence from ANY coordinate set `S'`. -/
theorem indepOf_partialExp (ν : ι → Measure ℂ) (S S' : Finset ι)
    {f : (ι → ℂ) → ℂ} (hf : IndepOf S' f) : IndepOf S' (partialExp ν S f) := by
  intro u w
  dsimp only [partialExp]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  let w' : {p // p ∈ S'} → ℂ := fun q ↦ if h : q.val ∈ S then v ⟨q.val, h⟩ else w q
  have heq : replaceSet S (replaceSet S' u w) v = replaceSet S' (replaceSet S u v) w' := by
    ext p
    by_cases h1 : p ∈ S
    · by_cases h2 : p ∈ S' <;> simp [replaceSet, h1, h2, w']
    · by_cases h2 : p ∈ S' <;> simp [replaceSet, h1, h2, w']
  rw [heq, hf (replaceSet S u v) w']

/-- Partial fluctuation preserves independence from ANY coordinate set `S'`. -/
theorem indepOf_partialFluct (ν : ι → Measure ℂ) (S S' : Finset ι)
    {f : (ι → ℂ) → ℂ} (hf : IndepOf S' f) : IndepOf S' (partialFluct ν S f) :=
  hf.sub (indepOf_partialExp ν S S' hf)

theorem partialExp_conj (ν : ι → Measure ℂ) (S : Finset ι) (f : (ι → ℂ) → ℂ) (u : ι → ℂ) :
    partialExp ν S (fun x ↦ star (f x)) u = star (partialExp ν S f u) := by
  simpa only [partialExp, RCLike.star_def] using
    (integral_conj (μ := Measure.pi fun p : {p // p ∈ S} ↦ ν p) (f := fun v ↦ f (replaceSet S u v)))

theorem partialFluct_conj (ν : ι → Measure ℂ) (S : Finset ι) (f : (ι → ℂ) → ℂ) (u : ι → ℂ) :
    partialFluct ν S (fun x ↦ star (f x)) u = star (partialFluct ν S f u) := by
  simp only [partialFluct, partialExp_conj, star_sub]

private lemma replaceSet_piEquiv_symm (S : Finset ι)
    (v₀ v : {p // p ∈ S} → ℂ) (w : {p // p ∉ S} → ℂ) :
    replaceSet S ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ S)).symm (v₀, w)) v =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ S)).symm (v, w) := by
  ext p
  by_cases h : p ∈ S <;> simp [replaceSet, h]

private lemma pi_subtype_fintype_eq [Fintype ι] (ν : ι → Measure ℂ) (S : Finset ι) :
    @Measure.pi {p // p ∈ S} (fun _ ↦ ℂ) (Subtype.fintype (· ∈ S)) _ (fun p ↦ ν p.val) =
      Measure.pi fun p : {p // p ∈ S} ↦ ν p.val := by
  congr 1; exact Subsingleton.elim _ _

private lemma measurePreserving_split_finset [Fintype ι] (ν : ι → Measure ℂ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ S))
      (Measure.pi ν)
      ((Measure.pi fun p : {p // p ∈ S} ↦ ν p).prod (Measure.pi fun p : {p // p ∉ S} ↦ ν p)) := by
  have h := measurePreserving_piEquivPiSubtypeProd ν (· ∈ S)
  rwa [pi_subtype_fintype_eq ν S] at h

/-- For `Measure.pi ν`-integrable `f`, the inner slice `v ↦ f (replaceSet S u v)` is integrable
for a.e. `u`. -/
theorem ae_integrable_replaceSet [Fintype ι] (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset ι) {E : Type*} [NormedAddCommGroup E]
    {f : (ι → ℂ) → E} (hf : Integrable f (Measure.pi ν)) :
    ∀ᵐ u ∂Measure.pi ν,
      Integrable (fun v ↦ f (replaceSet S u v)) (Measure.pi fun p : {p // p ∈ S} ↦ ν p) := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ S)
  set μS := Measure.pi fun p : {p // p ∈ S} ↦ ν p
  set μSc := Measure.pi fun p : {p // p ∉ S} ↦ ν p
  have hmp := measurePreserving_split_finset ν S
  have hprod : Integrable (fun vw ↦ f (e.symm vw)) (μS.prod μSc) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hae_w : ∀ᵐ w ∂μSc, Integrable (fun v ↦ f (e.symm (v, w))) μS := hprod.prod_left_ae
  have hae_prod : ∀ᵐ vw : ({p // p ∈ S} → ℂ) × ({p // p ∉ S} → ℂ) ∂(μS.prod μSc),
      Integrable (fun v ↦ f (e.symm (v, vw.2))) μS :=
    Measure.quasiMeasurePreserving_snd.ae hae_w
  have hae_u := hmp.quasiMeasurePreserving.ae hae_prod
  refine hae_u.mono fun u hu ↦ ?_
  have heq : (fun v ↦ f (replaceSet S u v)) = fun v ↦ f (e.symm (v, (e u).2)) := by
    funext v
    have hu_eq : u = e.symm (e u) := (e.symm_apply_apply u).symm
    conv_lhs => rw [hu_eq]
    exact congr_arg f (replaceSet_piEquiv_symm S (e u).1 v (e u).2)
  rwa [heq]

/-- Integrability and integral invariance of `partialExp ν S f` on `Measure.pi ν`. -/
theorem integrable_and_integral_partialExp [Fintype ι] (ν : ι → Measure ℂ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) {f : (ι → ℂ) → ℂ}
    (hf : Integrable f (Measure.pi ν)) :
    Integrable (partialExp ν S f) (Measure.pi ν) ∧
      ∫ u, partialExp ν S f u ∂Measure.pi ν = ∫ u, f u ∂Measure.pi ν := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ S)
  set μS := Measure.pi fun p : {p // p ∈ S} ↦ ν p
  set μSc := Measure.pi fun p : {p // p ∉ S} ↦ ν p
  have hmp := measurePreserving_split_finset ν S
  have hprod : Integrable (fun vw ↦ f (e.symm vw)) (μS.prod μSc) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hint_w : Integrable (fun w ↦ ∫ v, f (e.symm (v, w)) ∂μS) μSc := hprod.integral_prod_right
  have hint_prod : Integrable (fun vw : ({p // p ∈ S} → ℂ) × ({p // p ∉ S} → ℂ) ↦
      ∫ v, f (e.symm (v, vw.2)) ∂μS) (μS.prod μSc) :=
    hint_w.comp_snd μS
  have hcomp_eq : (partialExp ν S f ∘ e.symm) = fun vw ↦ ∫ v, f (e.symm (v, vw.2)) ∂μS := by
    funext ⟨v₀, w⟩
    change ∫ v, f (replaceSet S (e.symm (v₀, w)) v) ∂μS = _
    congr 1; funext v; exact congr_arg f (replaceSet_piEquiv_symm S v₀ v w)
  have hint_u : Integrable (partialExp ν S f) (Measure.pi ν) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp (hcomp_eq.symm ▸ hint_prod)
  refine ⟨hint_u, ?_⟩
  rw [← hmp.symm.integral_comp' (g := partialExp ν S f), ← hmp.symm.integral_comp' (g := f)]
  have h1 : (fun vw ↦ partialExp ν S f (e.symm vw)) = fun vw ↦ ∫ v, f (e.symm (v, vw.2)) ∂μS :=
    hcomp_eq
  rw [h1, integral_prod_symm _ hint_prod, integral_prod_symm _ hprod]
  simp only [integral_const, probReal_univ, one_smul]

theorem integrable_partialFluct [Fintype ι] (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset ι) {f : (ι → ℂ) → ℂ} (hf : Integrable f (Measure.pi ν)) :
    Integrable (partialFluct ν S f) (Measure.pi ν) :=
  hf.sub (integrable_and_integral_partialExp ν S hf).1

theorem partialFluct_add_ae [Fintype ι] (ν : ι → Measure ℂ) [∀ p, IsProbabilityMeasure (ν p)]
    (S : Finset ι) {f g : (ι → ℂ) → ℂ}
    (hf : Integrable f (Measure.pi ν)) (hg : Integrable g (Measure.pi ν)) :
    ∀ᵐ u ∂Measure.pi ν,
      partialFluct ν S (fun x ↦ f x + g x) u = partialFluct ν S f u + partialFluct ν S g u := by
  filter_upwards [ae_integrable_replaceSet ν S hf, ae_integrable_replaceSet ν S hg] with u hfu hgu
  simp only [partialFluct, partialExp, integral_add hfu hgu]; ring

theorem partialFluct_finset_sum_ae [Fintype ι] {α : Type*} (ν : ι → Measure ℂ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) (s : Finset α)
    {f : α → (ι → ℂ) → ℂ} (hf : ∀ a ∈ s, Integrable (f a) (Measure.pi ν)) :
    ∀ᵐ u ∂Measure.pi ν,
      partialFluct ν S (fun x ↦ ∑ a ∈ s, f a x) u = ∑ a ∈ s, partialFluct ν S (f a) u := by
  have hall : ∀ᵐ u ∂Measure.pi ν, ∀ a ∈ s,
      Integrable (fun v ↦ f a (replaceSet S u v)) (Measure.pi fun p : {p // p ∈ S} ↦ ν p) :=
    (ae_ball_iff s.countable_toSet).mpr fun a ha ↦ ae_integrable_replaceSet ν S (hf a ha)
  filter_upwards [hall] with u hu
  simp only [partialFluct, partialExp, integral_finsetSum s hu, Finset.sum_sub_distrib]

/-- **Orthogonality**: `∫ partialFluct ν S f * g = 0` whenever `g` is `S`-independent. -/
theorem integral_partialFluct_mul_eq_zero [Fintype ι] (ν : ι → Measure ℂ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) {f g : (ι → ℂ) → ℂ} (hg : IndepOf S g)
    (hfg : Integrable (fun u ↦ f u * g u) (Measure.pi ν)) :
    ∫ u, partialFluct ν S f u * g u ∂Measure.pi ν = 0 := by
  have heq : (fun u ↦ partialFluct ν S f u * g u) =
      fun u ↦ f u * g u - partialExp ν S (fun x ↦ f x * g x) u := by
    funext u; rw [partialExp_mul_of_indepOf_right ν hg u, partialFluct, sub_mul]
  rw [heq]
  have ⟨hint, heq_int⟩ := integrable_and_integral_partialExp ν S hfg
  rw [integral_sub hfg hint, heq_int, sub_self]

/-- `L^m` contraction of `partialExp ν S`: `∫ ‖partialExp ν S f‖^m ≤ ∫ ‖f‖^m`. -/
theorem integral_norm_pow_partialExp_le [Fintype ι] (ν : ι → Measure ℂ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) {f : (ι → ℂ) → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : StronglyMeasurable f) (hmf : Integrable (fun u ↦ ‖f u‖ ^ m) (Measure.pi ν)) :
    Integrable (fun u ↦ ‖partialExp ν S f u‖ ^ m) (Measure.pi ν) ∧
      ∫ u, ‖partialExp ν S f u‖ ^ m ∂Measure.pi ν ≤ ∫ u, ‖f u‖ ^ m ∂Measure.pi ν := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ S)
  set μS := Measure.pi fun p : {p // p ∈ S} ↦ ν p
  set μSc := Measure.pi fun p : {p // p ∉ S} ↦ ν p
  have hmp := measurePreserving_split_finset ν S
  have hprod : Integrable (fun vw ↦ ‖f (e.symm vw)‖ ^ m) (μS.prod μSc) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hmf
  let g : (ι → ℂ) → ℝ := fun u ↦ ∫ v, ‖f (replaceSet S u v)‖ ^ m ∂μS
  have hg_comp : (g ∘ e.symm) = fun vw ↦ ∫ v, ‖f (e.symm (v, vw.2))‖ ^ m ∂μS := by
    funext ⟨v₀, w⟩
    change ∫ v, ‖f (replaceSet S (e.symm (v₀, w)) v)‖ ^ m ∂μS = _
    congr 1; funext v; rw [replaceSet_piEquiv_symm S v₀ v w]
  have hg_prod_int : Integrable (fun vw : ({p // p ∈ S} → ℂ) × ({p // p ∉ S} → ℂ) ↦
      ∫ v, ‖f (e.symm (v, vw.2))‖ ^ m ∂μS) (μS.prod μSc) :=
    hprod.integral_prod_right.comp_snd μS
  have hg_int : Integrable g (Measure.pi ν) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp (hg_comp.symm ▸ hg_prod_int)
  have hg_int_eq : ∫ u, g u ∂Measure.pi ν = ∫ u, ‖f u‖ ^ m ∂Measure.pi ν := by
    rw [← hmp.symm.integral_comp' (g := g), ← hmp.symm.integral_comp' (g := fun u ↦ ‖f u‖ ^ m)]
    have h1 : (fun vw ↦ g (e.symm vw)) = fun vw ↦ ∫ v, ‖f (e.symm (v, vw.2))‖ ^ m ∂μS := hg_comp
    rw [h1, integral_prod_symm _ hg_prod_int, integral_prod_symm _ hprod]
    simp only [integral_const, probReal_univ, one_smul]
  have hae_bd : ∀ᵐ u ∂Measure.pi ν, ‖partialExp ν S f u‖ ^ m ≤ g u := by
    filter_upwards [ae_integrable_replaceSet ν S hmf] with u hu
    have hmeas_v : StronglyMeasurable fun v ↦ f (replaceSet S u v) :=
      hf.comp_measurable ((measurable_replaceSet S).comp (measurable_const.prodMk measurable_id))
    exact norm_integral_pow_le_integral_norm_pow hm hmeas_v.aestronglyMeasurable hu
  have hmeas_lhs : AEStronglyMeasurable (fun u ↦ ‖partialExp ν S f u‖ ^ m) (Measure.pi ν) :=
    ((partialExp_stronglyMeasurable ν S hf).aestronglyMeasurable.norm).pow m
  have hlhs_int : Integrable (fun u ↦ ‖partialExp ν S f u‖ ^ m) (Measure.pi ν) :=
    hg_int.mono' hmeas_lhs
      (hae_bd.mono fun u hu ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hu)
  exact ⟨hlhs_int, (integral_mono_ae hlhs_int hg_int hae_bd).trans hg_int_eq.le⟩

/-- `L^m` contraction of `partialFluct ν S`: `∫ ‖partialFluct ν S f‖^m ≤ 2^m * ∫ ‖f‖^m`. -/
theorem integral_norm_pow_partialFluct_le [Fintype ι] (ν : ι → Measure ℂ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Finset ι) {f : (ι → ℂ) → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : StronglyMeasurable f) (hmf : Integrable (fun u ↦ ‖f u‖ ^ m) (Measure.pi ν)) :
    Integrable (fun u ↦ ‖partialFluct ν S f u‖ ^ m) (Measure.pi ν) ∧
      ∫ u, ‖partialFluct ν S f u‖ ^ m ∂Measure.pi ν ≤
        2 ^ m * ∫ u, ‖f u‖ ^ m ∂Measure.pi ν := by
  have ⟨hexp_int, hexp_le⟩ := integral_norm_pow_partialExp_le ν S hm hf hmf
  have hpt (u : ι → ℂ) :
      ‖partialFluct ν S f u‖ ^ m ≤ 2 ^ (m - 1) * (‖f u‖ ^ m + ‖partialExp ν S f u‖ ^ m) := by
    have hconv := (convexOn_pow (𝕜 := ℝ) m).2 (norm_nonneg (f u))
      (norm_nonneg (partialExp ν S f u)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg zero_le_two m)
    have hlhs : 2 ^ m * (1 / 2 * ‖f u‖ + 1 / 2 * ‖partialExp ν S f u‖) ^ m =
        (‖f u‖ + ‖partialExp ν S f u‖) ^ m := by
      rw [← mul_pow]; congr 1; ring
    have hrhs : 2 ^ m * (1 / 2 * ‖f u‖ ^ m + 1 / 2 * ‖partialExp ν S f u‖ ^ m) =
        2 ^ (m - 1) * (‖f u‖ ^ m + ‖partialExp ν S f u‖ ^ m) := by
      have hm1 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hm1]; ring
    rw [hlhs, hrhs] at hmul
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f u) (partialExp ν S f u)) m).trans hmul
  have hrhs_int : Integrable (fun u ↦
      2 ^ (m - 1) * (‖f u‖ ^ m + ‖partialExp ν S f u‖ ^ m)) (Measure.pi ν) :=
    (hmf.add hexp_int).const_mul _
  have hmeas_lhs : AEStronglyMeasurable (fun u ↦ ‖partialFluct ν S f u‖ ^ m) (Measure.pi ν) :=
    ((partialFluct_stronglyMeasurable ν S hf).aestronglyMeasurable.norm).pow m
  have hlhs_int : Integrable (fun u ↦ ‖partialFluct ν S f u‖ ^ m) (Measure.pi ν) :=
    hrhs_int.mono' hmeas_lhs (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]; exact hpt u)
  refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hmf hexp_int]
  have hm1 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hm1]
  have h2_nn : (0 : ℝ) ≤ 2 ^ (m - 1) := by positivity
  nlinarith

end ProductPartialExpectation

/-! ### Wigner upper-triangular product model and diagonal resolvent `Q_i` -/

section WignerProductModel

variable {N : ℕ}

/-- Unconditionally Hermitian matrix reconstructed from upper-triangular coordinates
`u : IsoUIdx N → ℂ`, taking the real part on the diagonal. -/
def upperMatrix (u : IsoUIdx N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if h : i < j then u ⟨(i, j), h.le⟩
    else if h' : j < i then star (u ⟨(j, i), h'.le⟩)
    else ((u ⟨(i, i), le_rfl⟩).re : ℂ)

theorem upperMatrix_apply_of_lt (u : IsoUIdx N → ℂ) {i j : Fin N} (h : i < j) :
    upperMatrix u i j = u ⟨(i, j), h.le⟩ := by
  simp [upperMatrix, h]

theorem upperMatrix_apply_of_gt (u : IsoUIdx N → ℂ) {i j : Fin N} (h : j < i) :
    upperMatrix u i j = star (u ⟨(j, i), h.le⟩) := by
  simp [upperMatrix, not_lt.mpr h.le, h]

@[simp] theorem upperMatrix_apply_self (u : IsoUIdx N → ℂ) (i : Fin N) :
    upperMatrix u i i = ((u ⟨(i, i), le_rfl⟩).re : ℂ) := by
  simp [upperMatrix]

/-- Every `upperMatrix u` is unconditionally Hermitian. -/
theorem isHermitian_upperMatrix (u : IsoUIdx N → ℂ) : (upperMatrix u).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [upperMatrix_apply_of_gt u h, upperMatrix_apply_of_lt u h, star_star]
  · simp [upperMatrix_apply_self]
  · rw [upperMatrix_apply_of_lt u h, upperMatrix_apply_of_gt u h]

/-- For any Hermitian matrix `A`, `upperMatrix` recovers `A` identically from its upper triangle. -/
theorem upperMatrix_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    upperMatrix (fun p : IsoUIdx N ↦ A p.val.1 p.val.2) = A := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [upperMatrix_apply_of_lt _ h]
  · rw [upperMatrix_apply_self]
    have hself : star (A i i) = A i i := hA.apply i i
    have him : (A i i).im = 0 := by
      have := congr_arg Complex.im hself
      simp at this; linarith
    exact Complex.ext rfl (by simp [him])
  · rw [upperMatrix_apply_of_gt _ h]
    exact hA.apply i j

theorem measurable_upperMatrix_apply (i j : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ upperMatrix u i j := by
  dsimp only [upperMatrix, Matrix.of_apply]
  split_ifs
  · exact measurable_pi_apply _
  · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
  · exact Complex.continuous_ofReal.measurable.comp
      (Complex.continuous_re.measurable.comp (measurable_pi_apply _))

/-- Upper-triangular coordinates touching vertex `i`. -/
def upperTouchSet (i : Fin N) : Finset (IsoUIdx N) :=
  Finset.univ.filter fun p ↦ p.val.1 = i ∨ p.val.2 = i

theorem mem_upperTouchSet_iff (i : Fin N) (p : IsoUIdx N) :
    p ∈ upperTouchSet i ↔ p.val.1 = i ∨ p.val.2 = i := by
  simp [upperTouchSet]

theorem upperPair_mem_upperTouchSet_left (i j : Fin N) : isoUPair i j ∈ upperTouchSet i := by
  rw [mem_upperTouchSet_iff]
  by_cases h : i ≤ j
  · simp [iso_upperPair_of_le h]
  · simp [iso_upperPair_of_lt (not_le.mp h)]

theorem upperPair_mem_upperTouchSet_right (i j : Fin N) : isoUPair j i ∈ upperTouchSet i := by
  rw [mem_upperTouchSet_iff]
  by_cases h : j ≤ i
  · simp [iso_upperPair_of_le h]
  · simp [iso_upperPair_of_lt (not_le.mp h)]

/-- `minorResolvent (upperMatrix u) T z a b` is independent of `upperTouchSet i` whenever
`i ∈ T`. -/
theorem indepOf_minorResolvent_of_mem {T : Finset (Fin N)} {i : Fin N} (hi : i ∈ T)
    (z : ℂ) (a b : Fin N) :
    IndepOf (upperTouchSet i)
      (fun u : IsoUIdx N → ℂ ↦ minorResolvent (upperMatrix u) T z a b) := by
  intro u v
  dsimp only
  by_cases ha : a ∈ T
  · rw [minorResolvent_apply_of_mem_left _ _ _ ha, minorResolvent_apply_of_mem_left _ _ _ ha]
  · by_cases hb : b ∈ T
    · rw [minorResolvent_apply_of_mem_right _ _ _ a hb,
        minorResolvent_apply_of_mem_right _ _ _ a hb]
    · rw [minorResolvent_apply_of_notMem _ _ _ ha hb, minorResolvent_apply_of_notMem _ _ _ ha hb]
      have hsub : minorSubmatrix (upperMatrix (replaceSet (upperTouchSet i) u v)) T =
          minorSubmatrix (upperMatrix u) T := by
        ext x y
        rw [minorSubmatrix_apply, minorSubmatrix_apply]
        have hx : x.val ≠ i := fun h ↦ x.property (h ▸ hi)
        have hy : y.val ≠ i := fun h ↦ y.property (h ▸ hi)
        rcases lt_trichotomy x.val y.val with hlt | heq | hgt
        · have hnot : (⟨(x.val, y.val), hlt.le⟩ : IsoUIdx N) ∉ upperTouchSet i := by
            rw [mem_upperTouchSet_iff]; tauto
          rw [upperMatrix_apply_of_lt _ hlt, upperMatrix_apply_of_lt _ hlt,
            replaceSet_of_notMem _ _ _ hnot]
        · have hnot : (⟨(x.val, x.val), le_rfl⟩ : IsoUIdx N) ∉ upperTouchSet i := by
            rw [mem_upperTouchSet_iff]; tauto
          rw [heq, upperMatrix_apply_self, upperMatrix_apply_self]
          have hnot' : (⟨(y.val, y.val), le_rfl⟩ : IsoUIdx N) ∉ upperTouchSet i := by
            rw [mem_upperTouchSet_iff]; tauto
          rw [replaceSet_of_notMem _ _ _ hnot']
        · have hnot : (⟨(y.val, x.val), hgt.le⟩ : IsoUIdx N) ∉ upperTouchSet i := by
            rw [mem_upperTouchSet_iff]; tauto
          rw [upperMatrix_apply_of_gt _ hgt, upperMatrix_apply_of_gt _ hgt,
            replaceSet_of_notMem _ _ _ hnot]
      rw [hsub]

theorem indepOf_inv_minorResolvent_of_mem {T : Finset (Fin N)} {i : Fin N} (hi : i ∈ T)
    (z : ℂ) (a : Fin N) :
    IndepOf (upperTouchSet i)
      (fun u : IsoUIdx N → ℂ ↦ (minorResolvent (upperMatrix u) T z a a)⁻¹) := fun u v ↦ by
  dsimp only
  exact congr_arg Inv.inv (indepOf_minorResolvent_of_mem hi z a a u v)

theorem measurable_minorResolvent_upperMatrix (T : Finset (Fin N)) (z : ℂ) (a b : Fin N) :
    Measurable fun u : IsoUIdx N → ℂ ↦ minorResolvent (upperMatrix u) T z a b := by
  have heq : (fun u : IsoUIdx N → ℂ ↦ minorResolvent (upperMatrix u) T z a b) =
      fun u ↦ minorResolventOfUpper T z
        (fun p : {p : IsoUIdx N // p ∈ upperDisjointSet T} ↦ upperMatrix u p.val.val.1 p.val.val.2)
        a b := by
    funext u
    exact congr_fun (congr_fun
      (minorResolvent_eq_minorResolventOfUpper (isHermitian_upperMatrix u) T z) a) b
  rw [heq]
  refine ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
    (measurable_minorResolventOfUpper T z))).comp ?_
  exact Measurable.of_eval fun p : {p : IsoUIdx N // p ∈ upperDisjointSet T} ↦
    measurable_upperMatrix_apply p.val.val.1 p.val.val.2

/-- Extraction of upper-triangular entries `ω ↦ (p ↦ H ω p.1.1 p.1.2)`. -/
def wignerUpper {Ω : Type*} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) : IsoUIdx N → ℂ :=
  fun p ↦ H ω p.val.1 p.val.2

theorem upperMatrix_wignerUpper {Ω : Type*} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {ω : Ω}
    (hA : (H ω).IsHermitian) : upperMatrix (wignerUpper H ω) = H ω :=
  upperMatrix_of_isHermitian hA

/-- Marginal laws of upper-triangular entries of `H` under `P`. -/
@[expose] def wignerEntryMeasures {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) : IsoUIdx N → Measure ℂ :=
  fun p ↦ P.map (fun ω ↦ H ω p.val.1 p.val.2)

instance isProbabilityMeasure_wignerEntryMeasures {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) [IsProbabilityMeasure P] (p : IsoUIdx N) :
    IsProbabilityMeasure (wignerEntryMeasures H P p) := by
  dsimp only [wignerEntryMeasures]; infer_instance

/-- `wignerUpper H` is measure-preserving from `P` to `Measure.pi (wignerEntryMeasures H P)`. -/
theorem measurePreserving_wignerUpper {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    MeasurePreserving (wignerUpper H) P (Measure.pi (wignerEntryMeasures H P)) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hmeas (p : IsoUIdx N) : Measurable fun ω ↦ H ω p.val.1 p.val.2 :=
      hWd.2.2.2.2.1 p.val.1 p.val.2
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun p : IsoUIdx N ↦ (hmeas p).aemeasurable)).mp
    hWd.2.2.2.2.2.1
  exact ⟨Measurable.of_eval hmeas, hmap⟩

theorem integral_upperMatrix_self_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i : Fin N) :
    ∫ x, ((x.re : ℝ) : ℂ) ∂(wignerEntryMeasures H P ⟨(i, i), le_rfl⟩) = 0 := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hmeas : Measurable fun ω ↦ H ω i i := hWd.2.2.2.2.1 i i
  have hmap := integral_map (μ := P) (φ := fun ω ↦ H ω i i)
    (f := fun x : ℂ ↦ ((x.re : ℝ) : ℂ)) hmeas.aemeasurable
    (Complex.continuous_ofReal.comp Complex.continuous_re).aestronglyMeasurable
  change ∫ x, ((x.re : ℝ) : ℂ) ∂P.map (fun ω ↦ H ω i i) = 0
  rw [hmap]
  have heq : (fun ω ↦ (((H ω i i).re : ℝ) : ℂ)) = fun ω ↦ H ω i i := by
    funext ω
    have hself := (hW.isHermitian ω).apply i i
    have him : (H ω i i).im = 0 := by have := congr_arg Complex.im hself; simp at this; linarith
    exact Complex.ext rfl (by simp [him])
  rw [heq]
  exact hWd.2.2.2.2.2.2.2.1 i i

theorem integral_wignerEntryMeasures_id_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : IsoUIdx N) :
    ∫ x, x ∂(wignerEntryMeasures H P p) = 0 := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hmeas : Measurable fun ω ↦ H ω p.val.1 p.val.2 := hWd.2.2.2.2.1 p.val.1 p.val.2
  have hmap := integral_map (μ := P) (φ := fun ω ↦ H ω p.val.1 p.val.2) (f := fun x : ℂ ↦ x)
    hmeas.aemeasurable aestronglyMeasurable_id
  change ∫ x, x ∂P.map (fun ω ↦ H ω p.val.1 p.val.2) = 0
  rw [hmap]
  exact hWd.2.2.2.2.2.2.2.1 p.val.1 p.val.2

theorem integrable_wignerEntryMeasures_id {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : IsoUIdx N) :
    Integrable (fun x : ℂ ↦ x) (wignerEntryMeasures H P p) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hmeas : Measurable fun ω ↦ H ω p.val.1 p.val.2 := hWd.2.2.2.2.1 p.val.1 p.val.2
  have hint : Integrable (fun ω ↦ H ω p.val.1 p.val.2) P :=
    (hWd.2.2.2.2.2.2.1 p.val.1 p.val.2).integrable one_le_two
  exact (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).mpr hint

theorem integrable_wignerEntryMeasures_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : IsoUIdx N) :
    Integrable (fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) (wignerEntryMeasures H P p) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hmeas : Measurable fun ω ↦ H ω p.val.1 p.val.2 := hWd.2.2.2.2.1 p.val.1 p.val.2
  have hsq : Integrable (fun ω ↦ ‖H ω p.val.1 p.val.2‖ ^ 2) P :=
    (hWd.2.2.2.2.2.2.1 p.val.1 p.val.2).integrable_norm_pow (by norm_num)
  have hof : Integrable (fun ω ↦ ((‖H ω p.val.1 p.val.2‖ ^ 2 : ℝ) : ℂ)) P := hsq.ofReal
  exact (integrable_map_measure
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable
    hmeas.aemeasurable).mpr hof

private lemma integral_replaceSet_offDiag_pair {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (i a b : Fin N) (ha : a ≠ i) (hb : b ≠ i) (u : IsoUIdx N → ℂ) :
    let ν := wignerEntryMeasures H P
    let μS := Measure.pi fun p : {p // p ∈ upperTouchSet i} ↦ ν p
    Integrable (fun v ↦ upperMatrix (replaceSet (upperTouchSet i) u v) i a *
        upperMatrix (replaceSet (upperTouchSet i) u v) b i) μS ∧
      ∫ v, upperMatrix (replaceSet (upperTouchSet i) u v) i a *
          upperMatrix (replaceSet (upperTouchSet i) u v) b i ∂μS =
        if a = b then (wignerEntryVar H P i a : ℂ) else 0 := by
  intro ν μS
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hpa : isoUPair i a ∈ upperTouchSet i := upperPair_mem_upperTouchSet_left i a
  have hval (x : Fin N) (hx : x ≠ i) (v : {p // p ∈ upperTouchSet i} → ℂ) :
      upperMatrix (replaceSet (upperTouchSet i) u v) i x =
        if i < x then v ⟨isoUPair i x, upperPair_mem_upperTouchSet_left i x⟩
        else star (v ⟨isoUPair i x, upperPair_mem_upperTouchSet_left i x⟩) := by
    have hx_mem : isoUPair i x ∈ upperTouchSet i := upperPair_mem_upperTouchSet_left i x
    rcases lt_or_gt_of_ne hx.symm with h | h
    · rw [upperMatrix_apply_of_lt _ h, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      have hp : (⟨(i, x), h.le⟩ : IsoUIdx N) = isoUPair i x := (iso_upperPair_of_le h.le).symm
      rw [replaceSet_of_mem _ _ _ (hp ▸ hx_mem)]
      congr 1; exact Subtype.ext hp
    · rw [upperMatrix_apply_of_gt _ h, ite_eq_right_iff.mpr fun hc ↦ absurd h (not_lt.mpr hc.le)]
      have hp : (⟨(x, i), h.le⟩ : IsoUIdx N) = isoUPair i x := (iso_upperPair_of_lt h).symm
      rw [replaceSet_of_mem _ _ _ (hp ▸ hx_mem)]
      congr 2; exact Subtype.ext hp
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hprod_eq (v : {p // p ∈ upperTouchSet i} → ℂ) :
        upperMatrix (replaceSet (upperTouchSet i) u v) i a *
          upperMatrix (replaceSet (upperTouchSet i) u v) a i =
        ((‖v ⟨isoUPair i a, hpa⟩‖ ^ 2 : ℝ) : ℂ) := by
      have hher := (isHermitian_upperMatrix (replaceSet (upperTouchSet i) u v)).apply a i
      rw [← hher, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hval a ha v]
      split_ifs <;> simp
    simp_rw [hprod_eq]
    have hmp := measurePreserving_eval (fun p : {p // p ∈ upperTouchSet i} ↦ ν p)
      ⟨isoUPair i a, hpa⟩
    have hint_f := integrable_wignerEntryMeasures_norm_sq hW (isoUPair i a)
    refine ⟨hmp.integrable_comp_of_integrable hint_f, ?_⟩
    have hcont : Continuous (fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.pow 2)
    have hcomp_eq : ∫ v, ((‖v ⟨isoUPair i a, hpa⟩‖ ^ 2 : ℝ) : ℂ) ∂μS =
        ∫ x, ((‖x‖ ^ 2 : ℝ) : ℂ) ∂(ν (isoUPair i a)) := by
      have h1 := integral_map (μ := μS)
        (φ := Function.eval (⟨isoUPair i a, hpa⟩ : {p // p ∈ upperTouchSet i}))
        (f := fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
        (measurable_pi_apply _).aemeasurable hcont.aestronglyMeasurable
      rw [hmp.map_eq] at h1
      exact h1.symm
    rw [hcomp_eq]
    have hmeas : Measurable fun ω ↦ H ω (isoUPair i a).val.1 (isoUPair i a).val.2 :=
      hWd.2.2.2.2.1 _ _
    have hmap2 := integral_map (μ := P)
      (φ := fun ω ↦ H ω (isoUPair i a).val.1 (isoUPair i a).val.2)
      (f := fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
      hmeas.aemeasurable hcont.aestronglyMeasurable
    change ∫ x, ((‖x‖ ^ 2 : ℝ) : ℂ) ∂P.map (fun ω ↦ H ω (isoUPair i a).val.1
        (isoUPair i a).val.2) = _
    rw [hmap2, integral_complex_ofReal, wignerEntryVar_def]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    by_cases h : i ≤ a
    · simp [iso_upperPair_of_le h]
    · rw [iso_upperPair_of_lt (not_le.mp h)]
      have hher := (hW.isHermitian ω).apply i a
      rw [← hher, norm_star]
  · simp only [hab, ↓reduceIte]
    have hneq_pair : (⟨isoUPair i a, hpa⟩ : {p // p ∈ upperTouchSet i}) ≠
        ⟨isoUPair i b, upperPair_mem_upperTouchSet_left i b⟩ := by
      intro heq
      have hval_eq : isoUPair i a = isoUPair i b := congr_arg Subtype.val heq
      have hset : ({(isoUPair i a).val.1, (isoUPair i a).val.2} : Finset (Fin N)) =
          {(isoUPair i b).val.1, (isoUPair i b).val.2} := by rw [hval_eq]
      have h1 : ({(isoUPair i a).val.1, (isoUPair i a).val.2} : Finset (Fin N)) = {i, a} := by
        by_cases h : i ≤ a
        · simp [iso_upperPair_of_le h]
        · rw [iso_upperPair_of_lt (not_le.mp h)]; ext x; simp [or_comm]
      have h2 : ({(isoUPair i b).val.1, (isoUPair i b).val.2} : Finset (Fin N)) = {i, b} := by
        by_cases h : i ≤ b
        · simp [iso_upperPair_of_le h]
        · rw [iso_upperPair_of_lt (not_le.mp h)]; ext x; simp [or_comm]
      rw [h1, h2] at hset
      have ha_mem : a ∈ ({i, b} : Finset (Fin N)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      exact ha_mem.elim ha hab
    let g₁ : ℂ → ℂ := fun x ↦ if i < a then x else star x
    let g₂ : ℂ → ℂ := fun x ↦ if i < b then star x else x
    have hprod_eq (v : {p // p ∈ upperTouchSet i} → ℂ) :
        upperMatrix (replaceSet (upperTouchSet i) u v) i a *
          upperMatrix (replaceSet (upperTouchSet i) u v) b i =
        g₁ (v ⟨isoUPair i a, hpa⟩) *
          g₂ (v ⟨isoUPair i b, upperPair_mem_upperTouchSet_left i b⟩) := by
      have hher := (isHermitian_upperMatrix (replaceSet (upperTouchSet i) u v)).apply b i
      rw [← hher, hval a ha v, hval b hb v]
      dsimp only [g₁, g₂]
      split_ifs <;> simp
    simp_rw [hprod_eq]
    have hg₁ : Measurable g₁ := by dsimp only [g₁]; split_ifs <;> fun_prop
    have hg₂ : Measurable g₂ := by dsimp only [g₂]; split_ifs <;> fun_prop
    have hind : IndepFun (fun v : {p // p ∈ upperTouchSet i} → ℂ ↦ g₁ (v ⟨isoUPair i a, hpa⟩))
        (fun v ↦ g₂ (v ⟨isoUPair i b, upperPair_mem_upperTouchSet_left i b⟩)) μS := by
      have hpi : iIndepFun (fun p (v : {p // p ∈ upperTouchSet i} → ℂ) ↦ v p) μS :=
        iIndepFun_pi (X := fun _ ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id
      exact (hpi.indepFun hneq_pair).comp hg₁ hg₂
    have hmp₁ := measurePreserving_eval (fun p : {p // p ∈ upperTouchSet i} ↦ ν p)
      ⟨isoUPair i a, hpa⟩
    have hmp₂ := measurePreserving_eval (fun p : {p // p ∈ upperTouchSet i} ↦ ν p)
      ⟨isoUPair i b, upperPair_mem_upperTouchSet_left i b⟩
    have hint_g₁ : Integrable g₁ (ν (isoUPair i a)) := by
      dsimp only [g₁]; split_ifs
      · exact integrable_wignerEntryMeasures_id hW _
      · exact (integrable_wignerEntryMeasures_id hW _).norm.mono'
          Complex.continuous_conj.aestronglyMeasurable (.of_forall fun x ↦ by simp)
    have hint_g₂ : Integrable g₂ (ν (isoUPair i b)) := by
      dsimp only [g₂]; split_ifs
      · exact (integrable_wignerEntryMeasures_id hW _).norm.mono'
          Complex.continuous_conj.aestronglyMeasurable (.of_forall fun x ↦ by simp)
      · exact integrable_wignerEntryMeasures_id hW _
    have hint1 : Integrable (fun v ↦ g₁ (v ⟨isoUPair i a, hpa⟩)) μS :=
      hmp₁.integrable_comp_of_integrable hint_g₁
    have hint2 : Integrable (fun v ↦ g₂ (v ⟨isoUPair i b, upperPair_mem_upperTouchSet_left i b⟩))
        μS := hmp₂.integrable_comp_of_integrable hint_g₂
    refine ⟨hind.integrable_mul hint1 hint2, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable hint2.aestronglyMeasurable]
    have hzero : ∫ v, g₁ (v ⟨isoUPair i a, hpa⟩) ∂μS = 0 := by
      have h1 := integral_map (μ := μS)
        (φ := Function.eval (⟨isoUPair i a, hpa⟩ : {p // p ∈ upperTouchSet i}))
        (f := g₁) (measurable_pi_apply _).aemeasurable hg₁.aestronglyMeasurable
      rw [hmp₁.map_eq] at h1
      rw [← h1]
      dsimp only [g₁]; split_ifs
      · exact integral_wignerEntryMeasures_id_eq_zero hW _
      · rw [show (fun x : ℂ ↦ star x) = fun x ↦ starRingEnd ℂ x from rfl, integral_conj,
          integral_wignerEntryMeasures_id_eq_zero hW _, map_zero]
    rw [hzero, zero_mul]

/-- **Exact pointwise identity for `Q_i((G^{(T)}_{ii})⁻¹)`**: on the product space,
`partialFluct` on `(G^{(T)}_{ii})⁻¹` equals `H_{ii} - (∑_{a,b} H_{ia} G^{(iT)}_{ab} H_{bi} -
∑_a S_{ia} G^{(iT)}_{aa})` at EVERY point `u`. -/
theorem partialFluct_inv_minorResolvent_self_eq {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T)
    (u : IsoUIdx N → ℂ) :
    partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
        (fun x ↦ (minorResolvent (upperMatrix x) T z i i)⁻¹) u =
      upperMatrix u i i -
        ((∑ a : Fin N, ∑ b : Fin N,
            upperMatrix u i a * minorResolvent (upperMatrix u) (insert i T) z a b *
              upperMatrix u b i) -
          ∑ a : Fin N, (wignerEntryVar H P i a : ℂ) *
            minorResolvent (upperMatrix u) (insert i T) z a a) := by
  let ν := wignerEntryMeasures H P
  let μS := Measure.pi fun p : {p // p ∈ upperTouchSet i} ↦ ν p
  have hexp : partialExp ν (upperTouchSet i)
      (fun x ↦ (minorResolvent (upperMatrix x) T z i i)⁻¹) u =
      -z - ∑ a : Fin N, (wignerEntryVar H P i a : ℂ) *
        minorResolvent (upperMatrix u) (insert i T) z a a := by
    dsimp only [partialExp]
    have hfun (v : {p // p ∈ upperTouchSet i} → ℂ) :
        (minorResolvent (upperMatrix (replaceSet (upperTouchSet i) u v)) T z i i)⁻¹ =
          upperMatrix (replaceSet (upperTouchSet i) u v) i i - z -
            ∑ a : Fin N, ∑ b : Fin N,
              minorResolvent (upperMatrix u) (insert i T) z a b *
                (upperMatrix (replaceSet (upperTouchSet i) u v) i a *
                  upperMatrix (replaceSet (upperTouchSet i) u v) b i) := by
      rw [inv_minorResolvent_self_eq (isHermitian_upperMatrix _) T hz hi]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hind := indepOf_minorResolvent_of_mem (Finset.mem_insert_self i T) z a b u v
      dsimp only at hind
      rw [hind]; ring
    simp_rw [hfun]
    have hmem_ii : (⟨(i, i), le_rfl⟩ : IsoUIdx N) ∈ upperTouchSet i := by
      rw [mem_upperTouchSet_iff]; left; rfl
    have hmp_ii := measurePreserving_eval (fun p : {p // p ∈ upperTouchSet i} ↦ ν p)
      ⟨⟨(i, i), le_rfl⟩, hmem_ii⟩
    have hdiag_eq (v : {p // p ∈ upperTouchSet i} → ℂ) :
        upperMatrix (replaceSet (upperTouchSet i) u v) i i =
          (((v ⟨⟨(i, i), le_rfl⟩, hmem_ii⟩).re : ℝ) : ℂ) := by
      rw [upperMatrix_apply_self, replaceSet_of_mem]
    have hdiag_int :
        Integrable (fun v ↦ upperMatrix (replaceSet (upperTouchSet i) u v) i i) μS := by
      simp_rw [hdiag_eq]
      have hbase : Integrable (fun x : ℂ ↦ ((x.re : ℝ) : ℂ)) (ν ⟨(i, i), le_rfl⟩) := by
        have h1 := integrable_wignerEntryMeasures_id hW ⟨(i, i), le_rfl⟩
        exact h1.norm.mono'
          (Complex.continuous_ofReal.comp Complex.continuous_re).aestronglyMeasurable
          (.of_forall fun x ↦ by simpa using Complex.abs_re_le_norm x)
      exact hmp_ii.integrable_comp_of_integrable hbase
    have hdiag_zero : ∫ v, upperMatrix (replaceSet (upperTouchSet i) u v) i i ∂μS = 0 := by
      simp_rw [hdiag_eq]
      have h1 := integral_map (μ := μS)
        (φ := Function.eval (⟨⟨(i, i), le_rfl⟩, hmem_ii⟩ : {p // p ∈ upperTouchSet i}))
        (f := fun x : ℂ ↦ ((x.re : ℝ) : ℂ))
        (measurable_pi_apply _).aemeasurable
        (Complex.continuous_ofReal.comp Complex.continuous_re).aestronglyMeasurable
      rw [hmp_ii.map_eq] at h1
      rw [← h1]
      exact integral_upperMatrix_self_eq_zero hW i
    have hterm_int (a b : Fin N) :
        Integrable (fun v ↦ minorResolvent (upperMatrix u) (insert i T) z a b *
          (upperMatrix (replaceSet (upperTouchSet i) u v) i a *
            upperMatrix (replaceSet (upperTouchSet i) u v) b i)) μS := by
      by_cases ha : a = i
      · rw [ha]; simp [minorResolvent_apply_of_mem_left _ _ _ (Finset.mem_insert_self i T)]
      · by_cases hb : b = i
        · rw [hb]
          simp [minorResolvent_apply_of_mem_right _ _ _ a (Finset.mem_insert_self i T)]
        · exact (integral_replaceSet_offDiag_pair hW i a b ha hb u).1.const_mul _
    have hsum_int : Integrable (fun v ↦ ∑ a : Fin N, ∑ b : Fin N,
        minorResolvent (upperMatrix u) (insert i T) z a b *
          (upperMatrix (replaceSet (upperTouchSet i) u v) i a *
            upperMatrix (replaceSet (upperTouchSet i) u v) b i)) μS :=
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b
    have hsub_int : Integrable (fun v ↦
        upperMatrix (replaceSet (upperTouchSet i) u v) i i - z) μS :=
      hdiag_int.sub (integrable_const z)
    change ∫ v, (upperMatrix (replaceSet (upperTouchSet i) u v) i i - z) -
        ∑ a : Fin N, ∑ b : Fin N,
          minorResolvent (upperMatrix u) (insert i T) z a b *
            (upperMatrix (replaceSet (upperTouchSet i) u v) i a *
              upperMatrix (replaceSet (upperTouchSet i) u v) b i) ∂μS = _
    rw [integral_sub hsub_int hsum_int,
      integral_sub hdiag_int (integrable_const z), integral_const, probReal_univ, one_smul,
      hdiag_zero, zero_sub, integral_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun b _ ↦ hterm_int a b]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hterm_int a b]
    by_cases ha : a = i
    · rw [ha, minorResolvent_apply_of_mem_left _ _ _ (Finset.mem_insert_self i T), mul_zero]
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp [minorResolvent_apply_of_mem_left _ _ _ (Finset.mem_insert_self i T)]
    · rw [Finset.sum_eq_single a]
      · rw [integral_const_mul, (integral_replaceSet_offDiag_pair hW i a a ha ha u).2]
        simp [mul_comm]
      · intro b _ hba
        by_cases hb : b = i
        · rw [hb]
          simp [minorResolvent_apply_of_mem_right _ _ _ a (Finset.mem_insert_self i T)]
        · rw [integral_const_mul, (integral_replaceSet_offDiag_pair hW i a b ha hb u).2,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hba, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
  rw [partialFluct, hexp, inv_minorResolvent_self_eq (isHermitian_upperMatrix u) T hz hi]
  ring

/-- Evaluation of `partialFluct` on `(G^{(T)}_{ii})⁻¹` at `wignerUpper H ω` gives
`H ω i i - diagFluct H P T z i ω` at EVERY `ω : Ω`. -/
theorem partialFluct_inv_minorResolvent_self_comp_wignerUpper {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) (ω : Ω) :
    partialFluct (wignerEntryMeasures H P) (upperTouchSet i)
        (fun x ↦ (minorResolvent (upperMatrix x) T z i i)⁻¹) (wignerUpper H ω) =
      H ω i i - diagFluct H P T z i ω := by
  rw [partialFluct_inv_minorResolvent_self_eq hW T hz hi (wignerUpper H ω),
    upperMatrix_wignerUpper (hW.isHermitian ω), diagFluct_def]

/-- Deterministic bound `‖(G^{(T)}_{ii})⁻¹‖ ≤ ‖z‖ + ‖A i i‖ + (N / |z.im|) * ∑ a, ‖A i a‖²`. -/
theorem norm_inv_minorResolvent_self_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    ‖(minorResolvent A T z i i)⁻¹‖ ≤
      ‖z‖ + ‖A i i‖ + ((N : ℝ) / |z.im|) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by
  rw [inv_minorResolvent_self_eq hA T hz hi]
  have hbil : ‖∑ a : Fin N, ∑ b : Fin N,
      A i a * minorResolvent A (insert i T) z a b * A b i‖ ≤
      ((N : ℝ) / |z.im|) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by
    have h1 : ‖∑ a : Fin N, ∑ b : Fin N,
        A i a * minorResolvent A (insert i T) z a b * A b i‖ ≤
        ∑ a : Fin N, ∑ b : Fin N, |z.im|⁻¹ * (‖A i a‖ * ‖A i b‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
      rw [norm_mul, norm_mul]
      have hbi : ‖A b i‖ = ‖A i b‖ := by rw [← hA.apply b i, norm_star]
      rw [hbi]
      have hG := norm_minorResolvent_apply_le hA (insert i T) hz a b
      calc ‖A i a‖ * ‖minorResolvent A (insert i T) z a b‖ * ‖A i b‖
          ≤ ‖A i a‖ * |z.im|⁻¹ * ‖A i b‖ := by gcongr
        _ = |z.im|⁻¹ * (‖A i a‖ * ‖A i b‖) := by ring
    have h2 : ∑ a : Fin N, ∑ b : Fin N, |z.im|⁻¹ * (‖A i a‖ * ‖A i b‖) =
        |z.im|⁻¹ * (∑ a : Fin N, ‖A i a‖) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hcs : (∑ a : Fin N, ‖A i a‖) ^ 2 ≤ (N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∑ a : Fin N, ∑ b : Fin N, (‖A i a‖ - ‖A i b‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ a : Fin N, ∑ b : Fin N, (‖A i a‖ - ‖A i b‖) ^ 2 =
          2 * ((N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2 - (∑ a : Fin N, ‖A i a‖) ^ 2) := by
        have hsq : ∀ a b : Fin N, (‖A i a‖ - ‖A i b‖) ^ 2 =
            ‖A i a‖ ^ 2 + ‖A i b‖ ^ 2 - 2 * (‖A i a‖ * ‖A i b‖) := fun _ _ ↦ by ring
        simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [sq]; ring
      linarith
    calc _ ≤ |z.im|⁻¹ * (∑ a : Fin N, ‖A i a‖) ^ 2 := h2 ▸ h1
      _ ≤ |z.im|⁻¹ * ((N : ℝ) * ∑ a : Fin N, ‖A i a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((N : ℝ) / |z.im|) * ∑ a : Fin N, ‖A i a‖ ^ 2 := by ring
  have htri1 := norm_sub_le (A i i - z)
    (∑ a : Fin N, ∑ b : Fin N, A i a * minorResolvent A (insert i T) z a b * A b i)
  have htri2 := norm_sub_le (A i i) z
  linarith

/-- Explicit `L^q` moment bound on `(minorResolvent (upperMatrix u) T z i i)⁻¹` on the product
space `Measure.pi (wignerEntryMeasures H P)`. -/
theorem integral_norm_pow_inv_minorResolvent_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hK : 1 ≤ K) {q : ℕ} (hq : 1 ≤ q)
    (hLp : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b) ((2 * q : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K ^ m)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    let μ := Measure.pi (wignerEntryMeasures H P)
    let M_inv : ℝ := ‖z‖ + K + ((N : ℝ) / |z.im|) * K ^ 2
    Integrable (fun u ↦ ‖(minorResolvent (upperMatrix u) T z i i)⁻¹‖ ^ q) μ ∧
      ∫ u, ‖(minorResolvent (upperMatrix u) T z i i)⁻¹‖ ^ q ∂μ ≤ M_inv ^ q := by
  intro μ M_inv
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hmp := measurePreserving_wignerUpper hW
  have hentry_mom (a b : Fin N) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * q) :
      Integrable (fun u ↦ ‖upperMatrix u a b‖ ^ m) μ ∧
        ∫ u, ‖upperMatrix u a b‖ ^ m ∂μ ≤ (K / Real.sqrt N) ^ m := by
    have hcomp : ((fun u ↦ ‖upperMatrix u a b‖ ^ m) ∘ wignerUpper H) =
        fun ω ↦ ‖H ω a b‖ ^ m := by
      funext ω; dsimp only [Function.comp_def]; rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    have hLp_m : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b) (m : ℝ≥0∞) P :=
      (hLp a b).mono_exponent (by exact_mod_cast hm2)
    have hscale_int : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m) P :=
      hLp_m.integrable_norm_pow (by exact_mod_cast (by omega : m ≠ 0))
    have hP_int : Integrable (fun ω ↦ ‖H ω a b‖ ^ m) P := by
      have heq : (fun ω ↦ ‖H ω a b‖ ^ m) =
          fun ω ↦ (Real.sqrt N)⁻¹ ^ m * ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m := by
        funext ω
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
          ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsqrt_pos.ne', one_pow, one_mul]
      rw [heq]; exact hscale_int.const_mul _
    have hmeas : AEStronglyMeasurable (fun u ↦ ‖upperMatrix u a b‖ ^ m) (P.map (wignerUpper H)) :=
      ((measurable_upperMatrix_apply a b).norm.pow_const m).aestronglyMeasurable
    have hμ_int : Integrable (fun u ↦ ‖upperMatrix u a b‖ ^ m) μ := by
      have h := (integrable_map_measure hmeas hmp.measurable.aemeasurable).mpr (hcomp.symm ▸ hP_int)
      rwa [hmp.map_eq] at h
    refine ⟨hμ_int, ?_⟩
    have hint_eq := integral_map (μ := P) (φ := wignerUpper H)
      (f := fun u ↦ ‖upperMatrix u a b‖ ^ m) hmp.measurable.aemeasurable hmeas
    rw [hmp.map_eq] at hint_eq
    have hcomp_pt : (fun ω ↦ ‖upperMatrix (wignerUpper H ω) a b‖ ^ m) = fun ω ↦ ‖H ω a b‖ ^ m :=
      hcomp
    rw [hint_eq, hcomp_pt]
    have heq : (fun ω ↦ ‖H ω a b‖ ^ m) =
        fun ω ↦ (Real.sqrt N)⁻¹ ^ m * ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m := by
      funext ω
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsqrt_pos.ne', one_pow, one_mul]
    rw [heq, integral_const_mul, div_pow, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hmom a b m hm1 hm2) (by positivity)
  have hsum_bd : Integrable (fun u ↦ ‖∑ a : Fin N, ((‖upperMatrix u i a‖ ^ 2 : ℝ) : ℂ)‖ ^ q) μ ∧
      ∫ u, ‖∑ a : Fin N, ((‖upperMatrix u i a‖ ^ 2 : ℝ) : ℂ)‖ ^ q ∂μ ≤ (K ^ 2) ^ q := by
    have hmink := integral_norm_sum_pow_le (μ := μ) (Finset.univ : Finset (Fin N))
      (f := fun a u ↦ ((‖upperMatrix u i a‖ ^ 2 : ℝ) : ℂ))
      (B := fun _ ↦ K ^ 2 / (N : ℝ)) (m := q) hq (fun _ _ ↦ by positivity)
      (fun a _ ↦ (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp
        (measurable_upperMatrix_apply i a) |>.aestronglyMeasurable)
      (fun a _ ↦ by
        have h := (hentry_mom i a (2 * q) (by omega) le_rfl).1
        convert h using 1; funext u
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm])
      (fun a _ ↦ by
        have h := (hentry_mom i a (2 * q) (by omega) le_rfl).2
        have heq_f : (fun u ↦ ‖((‖upperMatrix u i a‖ ^ 2 : ℝ) : ℂ)‖ ^ q) =
            fun u ↦ ‖upperMatrix u i a‖ ^ (2 * q) := by
          funext u
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm]
        rw [heq_f]
        refine h.trans_eq ?_
        rw [div_pow, div_pow, show 2 * q = 2 * q by rfl, pow_mul, pow_mul,
          Real.sq_sqrt hN_pos.le])
    simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_pos.ne'] using hmink
  let terms : Fin 3 → (IsoUIdx N → ℂ) → ℂ := fun k u ↦
    match k with
    | ⟨0, _⟩ => ((‖z‖ : ℝ) : ℂ)
    | ⟨1, _⟩ => ((‖upperMatrix u i i‖ : ℝ) : ℂ)
    | ⟨2, _⟩ => ((((N : ℝ) / |z.im|) * ∑ a : Fin N, ‖upperMatrix u i a‖ ^ 2 : ℝ) : ℂ)
  let B3 : Fin 3 → ℝ := fun k ↦
    match k with
    | ⟨0, _⟩ => ‖z‖
    | ⟨1, _⟩ => K
    | ⟨2, _⟩ => ((N : ℝ) / |z.im|) * K ^ 2
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hz (by simp [h0])
  have hB3_pos (k : Fin 3) : 0 < B3 k := by
    fin_cases k
    · exact hz_pos
    · linarith
    · have : 0 < |z.im| := abs_pos.mpr hz; positivity
  have hmink3 := integral_norm_sum_pow_le (μ := μ) (Finset.univ : Finset (Fin 3))
    (f := terms) (B := B3) hq (fun k _ ↦ hB3_pos k)
    (fun k _ ↦ by
      fin_cases k
      · exact aestronglyMeasurable_const
      · exact (Complex.continuous_ofReal.comp continuous_norm).measurable.comp
          (measurable_upperMatrix_apply i i) |>.aestronglyMeasurable
      · exact (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun a _ ↦
            (measurable_upperMatrix_apply i a).norm.pow_const 2))).aestronglyMeasurable)
    (fun k _ ↦ by
      fin_cases k
      · simp [terms]
      · have h := (hentry_mom i i q hq (by omega)).1
        convert h using 1; funext u; simp [terms]
      · have h := hsum_bd.1.const_mul (((N : ℝ) / |z.im|) ^ q)
        convert h using 1; funext u
        simp only [terms, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ ((N : ℝ) / |z.im|) *
            ∑ a : Fin N, ‖upperMatrix u i a‖ ^ 2 by positivity), mul_pow]
        congr 1
        rw [← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
    (fun k _ ↦ by
      fin_cases k
      · simp [terms, B3]
      · have h := (hentry_mom i i q hq (by omega)).2
        have heq : (fun u ↦ ‖terms 1 u‖ ^ q) = fun u ↦ ‖upperMatrix u i i‖ ^ q := by
          funext u; simp [terms]
        rw [heq]
        refine h.trans (pow_le_pow_left₀ (by positivity) ?_ q)
        exact div_le_self (by linarith) (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
      · have heq : (fun u ↦ ‖terms 2 u‖ ^ q) =
            fun u ↦ ((N : ℝ) / |z.im|) ^ q *
              ‖∑ a : Fin N, ((‖upperMatrix u i a‖ ^ 2 : ℝ) : ℂ)‖ ^ q := by
          funext u
          simp only [terms, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ ((N : ℝ) / |z.im|) *
            ∑ a : Fin N, ‖upperMatrix u i a‖ ^ 2 by positivity), mul_pow]
          congr 1
          rw [← Complex.ofReal_sum, Complex.norm_real,
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [heq, integral_const_mul, show B3 2 = ((N : ℝ) / |z.im|) * K ^ 2 from rfl, mul_pow]
        exact mul_le_mul_of_nonneg_left hsum_bd.2 (by positivity))
  have hsum_B3 : ∑ k : Fin 3, B3 k = M_inv := by
    simp [Fin.sum_univ_three, B3, M_inv, add_assoc]
  rw [hsum_B3] at hmink3
  have hpt (u : IsoUIdx N → ℂ) :
      ‖(minorResolvent (upperMatrix u) T z i i)⁻¹‖ ^ q ≤ ‖∑ k : Fin 3, terms k u‖ ^ q := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ q
    have hsum_t : ‖∑ k : Fin 3, terms k u‖ =
        ‖z‖ + ‖upperMatrix u i i‖ + ((N : ℝ) / |z.im|) * ∑ a : Fin N, ‖upperMatrix u i a‖ ^ 2 := by
      simp only [Fin.sum_univ_three, terms, ← Complex.ofReal_add, Complex.norm_real]
      exact Real.norm_of_nonneg (by positivity)
    rw [hsum_t]
    exact norm_inv_minorResolvent_self_le (isHermitian_upperMatrix u) T hz hi
  have hmeas : AEStronglyMeasurable
      (fun u ↦ ‖(minorResolvent (upperMatrix u) T z i i)⁻¹‖ ^ q) μ :=
    (((measurable_minorResolvent_upperMatrix T z i i).inv.norm).pow_const q).aestronglyMeasurable
  have hlhs_int : Integrable (fun u ↦ ‖(minorResolvent (upperMatrix u) T z i i)⁻¹‖ ^ q) μ :=
    hmink3.1.mono' hmeas (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]; exact hpt u)
  exact ⟨hlhs_int, (integral_mono hlhs_int hmink3.1 hpt).trans hmink3.2⟩

end WignerProductModel

end ProbabilityTheory
