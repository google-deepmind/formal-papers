module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.GainCoeff
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Walsh Hilbert Basis, Parseval's Identity, and Scrambled-Net Variance

This module establishes the $L^2([0, 1]^s; \mathbb{C})$ Hilbert basis and Parseval theory for
multivariate base-`b` Walsh functions (`QMC.walshMultiLp`, `QMC.walshHilbertBasis`,
`QMC.hasSum_sq_norm_walshCoeffMulti`) together with Owen's exact variance decomposition for
scrambled digital nets (`QMC.scrambledQMC`, `QMC.hasSum_variance_scrambledQMC`,
`QMC.variance_scrambledQMC_eq_tsum`) and its Dick–Pillichshammer `(t, m, s)`-net upper bound
(`QMC.variance_scrambledQMC_le_of_isTMSNet`).

## Main declarations

- `QMC.walshMultiLp`, `QMC.walshCoeffMultiLp`: $L^2([0, 1]^s; \mathbb{C})$ Walsh basis vectors and
  coefficients.
- `QMC.integral_walshMulti_mul_star`, `QMC.orthonormal_walshMultiLp`,
  `QMC.orthogonal_span_walshMultiLp_eq_bot`, `QMC.walshHilbertBasis`: orthonormality, completeness
  via `b`-adic cell indicators and $\pi$-system induction, and the multivariate Walsh Hilbert basis.
- `QMC.hasSum_walsh_series_L2`, `QMC.hasSum_sq_norm_walshCoeffMultiLp`,
  `QMC.hasSum_sq_norm_walshCoeffMulti`, `QMC.hasSum_sq_norm_walshCoeffMulti_ne_zero`: $L^2$
  expansion, Parseval's identity, and variance-Parseval identity.
- `QMC.walshShell`, `QMC.walshShellEnergy`, `QMC.hasSum_walshShellEnergy`: base-`b` Walsh
  frequency shells and shell energies $\sigma_{\bm{\ell}}^2(f)$.
- `QMC.scrambledQMC`, `QMC.integral_scrambledQMC`, `QMC.hasSum_variance_scrambledQMC`,
  `QMC.variance_scrambledQMC_eq_tsum`, `QMC.variance_scrambledQMC_le_of_isTMSNet`: Owen-scrambled
  QMC estimator, unbiasedness, exact Walsh–gain variance decomposition, and `(t, m, s)`-net
  variance bounds.
- `QMC.variance_scrambledQMC_hammersley2D_walsh_cancel`,
  `QMC.variance_scrambledQMC_hammersley2D_walsh_pos`: non-vacuous variance cancellation and
  positive-variance witnesses on the 2D Hammersley net.

## References

* Yang Liu, *Integrability of weak mixed first-order derivatives and convergence rates of
  scrambled digital nets*, arXiv:2502.02266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace ProbabilityTheory QMC
open MeasureTheory Set
open PaperLib.MeasureTheory

namespace QMC

/-! ### Unit-cube measure, `L²` Walsh vectors, and Walsh coefficients -/

private lemma unitCube_volume_eq_one (s : ℕ) :
    (volume : Measure (Fin s → ℝ)) (unitCube s) = 1 := by
  rw [unitCube_def, volume_pi_pi]; simp

private lemma unitCube_isCompact (s : ℕ) : IsCompact (unitCube s) := by
  rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma unitCube_measurableSet (s : ℕ) : MeasurableSet (unitCube s) :=
  (unitCube_isCompact s).measurableSet

private lemma unitCube_volume_restrict (s : ℕ) :
    (volume : Measure (Fin s → ℝ)).restrict (unitCube s) =
      Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  change (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)).restrict (unitCube s) = _
  rw [unitCube_def, Measure.restrict_pi_pi]

private lemma unitCube_isProbabilityMeasure (s : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
  ⟨by rw [Measure.restrict_apply_univ, unitCube_volume_eq_one]⟩

private lemma ae_mem_halfOpenUnitCube_unitCube (s : ℕ) :
    ∀ᵐ x ∂((volume : Measure (Fin s → ℝ)).restrict (unitCube s)), x ∈ halfOpenUnitCube s := by
  rw [ae_iff, Measure.restrict_apply' (unitCube_measurableSet s)]
  have hsub : {x : Fin s → ℝ | ¬ x ∈ halfOpenUnitCube s} ∩ unitCube s ⊆
      ⋃ j : Fin s, Set.pi Set.univ (Function.update (fun _ : Fin s ↦ Set.Icc (0 : ℝ) 1) j {1}) := by
    intro x ⟨hnho, hcube⟩
    change ¬ x ∈ halfOpenUnitCube s at hnho
    rw [halfOpenUnitCube_def, Set.mem_pi] at hnho
    rw [unitCube_def, Set.mem_pi] at hcube
    push Not at hnho
    rcases hnho with ⟨j, _, hj⟩
    refine Set.mem_iUnion.2 ⟨j, fun i _ ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Set.mem_singleton_iff]
      have hcc := hcube i (Set.mem_univ i)
      have hne : ¬ x i < 1 := fun hlt ↦ hj ⟨hcc.1, hlt⟩
      linarith [hcc.2]
    · simp only [Function.update_of_ne hij]
      exact hcube i (Set.mem_univ i)
  have hnull : (volume : Measure (Fin s → ℝ))
      (⋃ j : Fin s, Set.pi Set.univ
        (Function.update (fun _ : Fin s ↦ Set.Icc (0 : ℝ) 1) j {1})) = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    rw [volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  exact measure_mono_null hsub hnull

private lemma l2_norm_sq_eq_integral {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h := congrArg Complex.re (L2.inner_def u u)
  change RCLike.re ⟪u, u⟫_ℂ = RCLike.re (∫ a, ⟪u a, u a⟫_ℂ ∂μ) at h
  rw [← norm_sq_eq_re_inner, ← integral_re (L2.integrable_inner u u)] at h
  simpa only [← norm_sq_eq_re_inner] using h

private lemma norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (s : Finset ι) (u : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have hre : RCLike.re ⟪∑ i ∈ s, u i, ∑ j ∈ s, u j⟫_ℂ = ∑ i ∈ s, RCLike.re ⟪u i, u i⟫_ℂ := by
    rw [sum_inner]
    simp_rw [inner_sum]
    have hdiag : ∀ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫_ℂ = ⟪u i, u i⟫_ℂ := fun i hi ↦
      Finset.sum_eq_single_of_mem i hi fun j hj hne ↦ horth i hi j hj hne.symm
    rw [Finset.sum_congr rfl hdiag, map_sum]
  simpa only [← norm_sq_eq_re_inner] using hre

private lemma hasSum_norm_sq_of_orthogonal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : ι → H} {S : H} (hsum : HasSum u S)
    (horth : ∀ i j : ι, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    HasSum (fun i ↦ ‖u i‖ ^ 2) (‖S‖ ^ 2) := by
  have ht : Filter.Tendsto (fun F : Finset ι ↦ ‖∑ i ∈ F, u i‖ ^ 2) Filter.atTop (nhds (‖S‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto S).comp hsum
  exact ht.congr fun F ↦ norm_sum_sq_eq_sum_norm_sq_of_inner_eq_zero F u fun i _ j _ hij ↦
    horth i j hij

private lemma coeFn_finset_sum_lp {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (S : Finset ι) (u : ι → Lp ℂ 2 μ) (f : ι → α → ℂ) (hf : ∀ i ∈ S, (u i : α → ℂ) =ᵐ[μ] f i) :
    (∑ i ∈ S, u i : Lp ℂ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ S, u j),
      hf i (Finset.mem_insert_self i S),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] with x hadd hfi hih
    rw [hadd, Pi.add_apply, hfi, hih, Finset.sum_insert hi]

/-- Every function that is `ContinuousOn` on `[0, 1]^s` belongs to `L^p([0, 1]^s)` for all `p`. -/
lemma memLp_unitCube_of_continuousOn {E : Type*} [NormedAddCommGroup E] {s : ℕ}
    {f : (Fin s → ℝ) → E} (hf : ContinuousOn f (unitCube s)) (p : ℝ≥0∞) :
    MemLp f p ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  obtain ⟨C, hC⟩ := (unitCube_isCompact s).exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable (unitCube_measurableSet s)) C ?_
  filter_upwards [ae_restrict_mem (unitCube_measurableSet s)] with x hx
  exact hC x hx

/-- Real-to-complex coercion preserves `MemLp` on `[0, 1]^s`. -/
lemma memLp_ofReal_unitCube {s : ℕ} {p : ℝ≥0∞} {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f p ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    MemLp (fun x ↦ (f x : ℂ)) p ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
  hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Every multivariate base-`b` Walsh function belongs to `L^p([0, 1]^s; ℂ)`. -/
lemma memLp_walshMulti (b : ℕ) {s : ℕ} (p : ℝ≥0∞) (k : Fin s → ℕ) :
    MemLp (walshMulti b k) p ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  exact MemLp.of_bound (measurable_walshMulti b k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_walshMulti])

/-- Multivariate base-`b` Walsh function `walshMulti b k` viewed in `L²([0, 1]^s; ℂ)`. -/
noncomputable def walshMultiLp (b : ℕ) {s : ℕ} (k : Fin s → ℕ) :
    Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
  (memLp_walshMulti b 2 k).toLp (walshMulti b k)

lemma walshMultiLp_def (b : ℕ) {s : ℕ} (k : Fin s → ℕ) :
    walshMultiLp b k = (memLp_walshMulti b 2 k).toLp (walshMulti b k) := rfl

/-- Almost-everywhere evaluation of `walshMultiLp b k` on `[0, 1]^s`. -/
lemma coeFn_walshMultiLp (b : ℕ) {s : ℕ} (k : Fin s → ℕ) :
    (walshMultiLp b k : (Fin s → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube s)] walshMulti b k :=
  (memLp_walshMulti b 2 k).coeFn_toLp

/-- Complex `L²([0, 1]^s; ℂ)` Walsh coefficient `∫_{[0, 1]^s} f(x) conj(wal_k(x)) dx`. -/
noncomputable def walshCoeffMultiLp (b : ℕ) {s : ℕ} (k : Fin s → ℕ)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) : ℂ :=
  ∫ x in unitCube s, f x * star (walshMulti b k x)

lemma walshCoeffMultiLp_def (b : ℕ) {s : ℕ} (k : Fin s → ℕ)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    walshCoeffMultiLp b k f = ∫ x in unitCube s, f x * star (walshMulti b k x) := rfl

/-- The `L²` inner product `⟪walshMultiLp b k, f⟫_ℂ` equals `walshCoeffMultiLp b k f`. -/
lemma walshCoeffMultiLp_eq_inner (b : ℕ) {s : ℕ} (k : Fin s → ℕ)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    walshCoeffMultiLp b k f = ⟪walshMultiLp b k, f⟫_ℂ := by
  rw [walshCoeffMultiLp_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_walshMultiLp b k] with x hx
  simp only [RCLike.inner_apply, hx]
  rfl

/-- For a real-valued `MemLp` function `F`, `walshCoeffMultiLp` of its complex `L²` lift equals
`walshCoeffMulti b k F`. -/
lemma walshCoeffMultiLp_toLp_ofReal {b s : ℕ} (k : Fin s → ℕ) {F : (Fin s → ℝ) → ℝ}
    (hF : MemLp F 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    walshCoeffMultiLp b k ((memLp_ofReal_unitCube hF).toLp (fun x ↦ (F x : ℂ))) =
      walshCoeffMulti b k F := by
  rw [walshCoeffMultiLp_def, walshCoeffMulti_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ofReal_unitCube hF).coeFn_toLp] with x hx
  rw [hx]

/-! ### Orthonormality, `b`-adic cell indicators, and Walsh Hilbert basis -/

/-- Multivariate base-`b` Walsh functions are orthonormal on `[0, 1]^s` for `1 < b`. -/
theorem integral_walshMulti_mul_star {b s : ℕ} (hb : 1 < b) (k l : Fin s → ℕ) :
    ∫ x in unitCube s, walshMulti b k x * star (walshMulti b l x) =
      if k = l then (1 : ℂ) else 0 := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hrew : (fun x : Fin s → ℝ ↦ walshMulti b k x * star (walshMulti b l x)) =
      fun x ↦ ∏ j : Fin s, (walsh b (k j) (x j) * star (walsh b (l j) (x j))) := by
    ext x; rw [walshMulti_def, walshMulti_def, star_prod, Finset.prod_mul_distrib]
  rw [hrew, unitCube_volume_restrict s,
    integral_fin_nat_prod_eq_prod fun j t ↦ walsh b (k j) t * star (walsh b (l j) t)]
  have h1d : ∀ j : Fin s,
      (∫ t in Set.Icc (0 : ℝ) 1, walsh b (k j) t * star (walsh b (l j) t)) =
        if k j = l j then (1 : ℂ) else 0 := fun j ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact walsh_orthonormal hb (k j) (l j)
  simp_rw [h1d]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hex : ∃ j : Fin s, k j ≠ l j := by
      by_contra hall; push Not at hall; exact hkl (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hkl)]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Inner product of two `walshMultiLp` basis elements for `1 < b`. -/
lemma inner_walshMultiLp {b s : ℕ} (hb : 1 < b) (k l : Fin s → ℕ) :
    ⟪walshMultiLp b k, walshMultiLp b l⟫_ℂ = if k = l then (1 : ℂ) else 0 := by
  rw [← walshCoeffMultiLp_eq_inner, walshCoeffMultiLp_def]
  have hcomm : (fun x : Fin s → ℝ ↦ (walshMultiLp b l : (Fin s → ℝ) → ℂ) x *
      star (walshMulti b k x)) =ᵐ[volume.restrict (unitCube s)]
      fun x ↦ walshMulti b l x * star (walshMulti b k x) := by
    filter_upwards [coeFn_walshMultiLp b l] with x hx; rw [hx]
  rw [integral_congr_ae hcomm, integral_walshMulti_mul_star hb l k]
  simp only [eq_comm]

/-- For `1 < b`, `{walshMultiLp b k}_{k : Fin s → ℕ}` is an orthonormal family in
`L²([0, 1]^s; ℂ)`. -/
theorem orthonormal_walshMultiLp {b s : ℕ} (hb : 1 < b) :
    Orthonormal ℂ (walshMultiLp b (s := s)) := by
  rw [orthonormal_iff_ite]; exact inner_walshMultiLp hb

/-- Multivariate base-`b` Dirichlet kernel over `{k | ∀ j, k j < b ^ ℓ j}`. -/
lemma sum_walshMulti_dirichletKernel {b s : ℕ} (hb : 1 < b) (ℓ : Fin s → ℕ) (x t : Fin s → ℝ) :
    ∑ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ j)),
        walshMulti b k x * star (walshMulti b k t) =
      if ∀ j : Fin s, ∀ a < ℓ j, realDigit b (x j) a = realDigit b (t j) a then
        ((b ^ (∑ j : Fin s, ℓ j) : ℕ) : ℂ)
      else 0 := by
  have hprod :
      (∑ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ j)),
        walshMulti b k x * star (walshMulti b k t)) =
      ∏ j : Fin s, ∑ m ∈ Finset.range (b ^ ℓ j), walsh b m (x j) * star (walsh b m (t j)) := by
    rw [Finset.prod_sum]
    refine (Finset.sum_nbij' (fun k j _ ↦ k j) (fun f j ↦ f j (Finset.mem_univ j))
      (fun k hk ↦ Finset.mem_pi.2 fun j _ ↦ (Fintype.mem_piFinset.1 hk) j)
      (fun f hf ↦ Fintype.mem_piFinset.2 fun j ↦ (Finset.mem_pi.1 hf) j (Finset.mem_univ j))
      (fun _ _ ↦ rfl) (fun _ _ ↦ by ext j _; rfl) fun k _ ↦ ?_)
    simp [walshMulti_def, Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [sum_walsh_dirichletKernel hb]
  by_cases hall : ∀ j : Fin s, ∀ a < ℓ j, realDigit b (x j) a = realDigit b (t j) a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hfac : ∀ j : Fin s,
        (if ∀ a < ℓ j, realDigit b (x j) a = realDigit b (t j) a then
          ((b ^ ℓ j : ℕ) : ℂ) else 0) = ((b ^ ℓ j : ℕ) : ℂ) := fun j ↦
      ite_eq_left_of_eq_true _ _ (eq_true (hall j))
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j, ← Nat.cast_prod, Finset.prod_pow_eq_pow_sum]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    push Not at hall; rcases hall with ⟨j₀, a₀, ha₀, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne (h a₀ ha₀)))

/-- Evaluation of the multivariate base-`b` Dirichlet kernel at the corner of an elementary
interval `elemInterval b s c ℓ` for points `t ∈ [0, 1)^s`. -/
lemma sum_walshMulti_elemInterval {b s : ℕ} (hb : 1 < b) {ℓ c : Fin s → ℕ}
    (hc : ∀ j, c j < b ^ ℓ j) {t : Fin s → ℝ} (ht : t ∈ halfOpenUnitCube s)
    [Decidable (t ∈ elemInterval b s c ℓ)] :
    ∑ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ j)),
        walshMulti b k (fun j ↦ (c j : ℝ) / (b : ℝ) ^ (ℓ j)) * star (walshMulti b k t) =
      if t ∈ elemInterval b s c ℓ then ((b ^ (∑ j : Fin s, ℓ j) : ℕ) : ℂ) else 0 := by
  let x₀ : Fin s → ℝ := fun j ↦ (c j : ℝ) / (b : ℝ) ^ (ℓ j)
  rw [sum_walshMulti_dirichletKernel hb ℓ x₀ t]
  have hiff : (∀ j : Fin s, ∀ a < ℓ j, realDigit b (x₀ j) a = realDigit b (t j) a) ↔
      t ∈ elemInterval b s c ℓ := by
    simp only [mem_elemInterval, Set.mem_Ico]; rw [halfOpenUnitCube_def, Set.mem_pi] at ht
    refine forall_congr' fun j ↦ ?_
    have hbpos : 0 < b := by omega
    have hbp : (0 : ℝ) < (b : ℝ) ^ (ℓ j) := by positivity
    have hx₀_hi : (c j : ℝ) / (b : ℝ) ^ (ℓ j) < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (ℓ j) := by
      gcongr; omega
    have hdig_x₀ : ∀ a < ℓ j, realDigit b (x₀ j) a = digit b (c j) (ℓ j - 1 - a) := fun a ha ↦
      realDigit_of_mem_cell hb ha le_rfl hx₀_hi
    have hcell := mem_bAdicCell_iff_realDigit_eq hb (hc j) (ht j (Set.mem_univ j))
    push_cast at hcell
    rw [hcell]
    exact forall₂_congr fun a ha ↦ by rw [hdig_x₀ a ha, eq_comm]
  by_cases hmem : t ∈ elemInterval b s c ℓ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hmem)),
      ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hmem (hiff.1 h)),
      ite_eq_right_of_eq_false _ _ (eq_false hmem)]

/-- The `L²([0, 1]^s; ℂ)` indicator of every base-`b` elementary interval lies in the linear span
of `{walshMultiLp b k}`. -/
lemma indicatorConstLp_elemInterval_mem_span {b s : ℕ} (hb : 1 < b) {ℓ c : Fin s → ℕ}
    (hc : ∀ j, c j < b ^ ℓ j)
    (hμ : ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) (elemInterval b s c ℓ) ≠ ∞) :
    indicatorConstLp 2 (measurableSet_elemInterval b s c ℓ) hμ (1 : ℂ) ∈
      Submodule.span ℂ (Set.range (walshMultiLp b (s := s))) := by
  classical
  have hbpos : 0 < b := by omega
  let x₀ : Fin s → ℝ := fun j ↦ (c j : ℝ) / (b : ℝ) ^ (ℓ j)
  let B := Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ j))
  let N : ℂ := ((b ^ (∑ j : Fin s, ℓ j) : ℕ) : ℂ)
  let lin : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    N⁻¹ • ∑ k ∈ B, star (walshMulti b k x₀) • walshMultiLp b k
  have hlin_mem : lin ∈ Submodule.span ℂ (Set.range (walshMultiLp b (s := s))) :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hsum_ae : (∑ k ∈ B, star (walshMulti b k x₀) • walshMultiLp b k :
      Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) =ᵐ[
      volume.restrict (unitCube s)]
      fun t ↦ ∑ k ∈ B, star (walshMulti b k x₀) * walshMulti b k t :=
    coeFn_finset_sum_lp B _ _ fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (star (walshMulti b k x₀)) (walshMultiLp b k),
        coeFn_walshMultiLp b k] with t hsmul hk
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hk]
  have hind_ae : (indicatorConstLp 2 (measurableSet_elemInterval b s c ℓ) hμ (1 : ℂ) :
      (Fin s → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube s)]
      (elemInterval b s c ℓ).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  have hlin_eq : indicatorConstLp 2 (measurableSet_elemInterval b s c ℓ) hμ (1 : ℂ) = lin := by
    refine Lp.ext ?_
    filter_upwards [hind_ae,
      Lp.coeFn_smul N⁻¹ (∑ k ∈ B, star (walshMulti b k x₀) • walshMultiLp b k),
      hsum_ae, ae_mem_halfOpenUnitCube_unitCube s] with t hind hsmul hsum_t ht_ho
    rw [hind, hsmul, Pi.smul_apply, smul_eq_mul, hsum_t]
    have hdir_sum : (∑ k ∈ B, star (walshMulti b k x₀) * walshMulti b k t) =
        star (∑ k ∈ B, walshMulti b k x₀ * star (walshMulti b k t)) := by
      simp only [star_sum, star_mul', star_star]
    rw [hdir_sum, sum_walshMulti_elemInterval hb hc ht_ho]
    have hN0 : N ≠ 0 := by dsimp only [N]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hbpos.ne')
    by_cases hmem : t ∈ elemInterval b s c ℓ
    · simp only [hmem, ↓reduceIte, Set.indicator_of_mem, star_natCast]
      exact (inv_mul_cancel₀ hN0).symm
    · simp only [hmem, ↓reduceIte, not_false_eq_true, Set.indicator_of_notMem, star_zero,
        mul_zero]
  rwa [hlin_eq]

private lemma setIntegral_elemInterval_eq_zero_of_ortho {b s : ℕ} (hb : 1 < b)
    {f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))}
    (hf : ∀ k : Fin s → ℕ, ⟪walshMultiLp b k, f⟫_ℂ = 0)
    {ℓ c : Fin s → ℕ} (hc : ∀ j, c j < b ^ ℓ j) :
    ∫ t in elemInterval b s c ℓ, f t ∂((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) =
      0 := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  have hμ : ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))
      (elemInterval b s c ℓ) ≠ ∞ := measure_ne_top _ _
  have hind_mem := indicatorConstLp_elemInterval_mem_span hb hc hμ
  rw [← L2.inner_indicatorConstLp_one (measurableSet_elemInterval b s c ℓ) hμ f]
  have hf_orth : f ∈ (Submodule.span ℂ (Set.range (walshMultiLp b (s := s))))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨k, rfl⟩; exact hf k
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).1 hf_orth _ hind_mem

private lemma setIntegral_Iio_pi_eq_zero_of_ortho {b s : ℕ} (hb : 1 < b)
    {f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))}
    (hf : ∀ k : Fin s → ℕ, ⟪walshMultiLp b k, f⟫_ℂ = 0) (r : Fin s → ℝ) :
    ∫ t in Set.pi Set.univ (fun j ↦ Set.Iio (r j)), f t
        ∂((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) = 0 := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  let ν : Measure (Fin s → ℝ) := (volume : Measure (Fin s → ℝ)).restrict (unitCube s)
  let B := Set.pi Set.univ (fun j ↦ Set.Iio (r j))
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  have hho_meas : MeasurableSet (halfOpenUnitCube s) := by
    rw [halfOpenUnitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  let u : ℕ → Fin s → ℕ := fun N j ↦
    if r j ≤ 0 then 0 else min (b ^ N) (Nat.floor (r j * (b : ℝ) ^ N))
  let cellUnion : ℕ → Set (Fin s → ℝ) := fun N ↦
    ⋃ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (u N j)),
      elemInterval b s k (fun _ ↦ N)
  have hcell_meas : ∀ N, MeasurableSet (cellUnion N) := fun N ↦
    MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦
      measurableSet_elemInterval b s _ _
  have hle_b : ∀ N j, u N j ≤ b ^ N := fun N j ↦ by
    dsimp only [u]; split_ifs <;> [exact Nat.zero_le _; exact Nat.min_le_left _ _]
  have hsub : ∀ N, cellUnion N ⊆ B ∩ halfOpenUnitCube s := by
    intro N y hy
    simp only [cellUnion, Set.mem_iUnion, exists_prop, Fintype.mem_piFinset, Finset.mem_range,
      mem_elemInterval, Set.mem_Ico] at hy
    rcases hy with ⟨k, hk, hyk⟩
    refine ⟨?_, elemInterval_subset_halfOpenUnitCube (by omega)
      (fun j ↦ (hk j).trans_le (hle_b N j)) (by simp [mem_elemInterval, hyk])⟩
    rw [Set.mem_pi]; intro j _
    have hkj := hk j; dsimp only [u] at hkj
    split_ifs at hkj with hr0
    · exact absurd hkj (Nat.not_lt_zero _)
    · have hbpos : 0 < b := by omega
      have hbp : (0 : ℝ) < (b : ℝ) ^ N := by positivity
      have hle_fl : k j + 1 ≤ Nat.floor (r j * (b : ℝ) ^ N) :=
        Nat.succ_le_of_lt (hkj.trans_le (Nat.min_le_right _ _))
      have hle_fl' : (k j : ℝ) + 1 ≤ (Nat.floor (r j * (b : ℝ) ^ N) : ℝ) := by
        exact_mod_cast hle_fl
      have hle_r : ((k j : ℝ) + 1) / (b : ℝ) ^ N ≤ r j :=
        (div_le_iff₀ hbp).2 (le_trans hle_fl'
          (Nat.floor_le (mul_nonneg (not_le.1 hr0).le hbp.le)))
      exact (hyk j).2.trans_le hle_r
  have hf_int : Integrable (f : (Fin s → ℝ) → ℂ) ν := (Lp.memLp f).integrable one_le_two
  have hint_cell : ∀ N, ∫ t in cellUnion N, f t ∂ν = 0 := fun N ↦ by
    have hbpos : 0 < b := by omega
    have hdisj : Set.PairwiseDisjoint
        (Fintype.piFinset (fun j : Fin s ↦ Finset.range (u N j)) : Set (Fin s → ℕ))
        (fun k ↦ elemInterval b s k (fun _ ↦ N)) := fun _ _ _ _ hne ↦
      elemInterval_disjoint hbpos (fun _ ↦ N) hne
    rw [integral_biUnion_finset _ (fun k _ ↦ measurableSet_elemInterval b s k _) hdisj
      (fun k _ ↦ hf_int.integrableOn)]
    exact Finset.sum_eq_zero fun k hk ↦ setIntegral_elemInterval_eq_zero_of_ortho hb hf
      (fun j ↦ (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk) j)).trans_le (hle_b N j))
  have hlim_pt : ∀ y, Filter.Tendsto
      (fun N ↦ (cellUnion N).indicator (f : (Fin s → ℝ) → ℂ) y)
      Filter.atTop (nhds ((B ∩ halfOpenUnitCube s).indicator (f : (Fin s → ℝ) → ℂ) y)) := by
    intro y
    by_cases hy : y ∈ B ∩ halfOpenUnitCube s
    · rcases hy with ⟨hyB, hyho⟩
      rw [Set.mem_pi] at hyB; rw [halfOpenUnitCube_def, Set.mem_pi] at hyho
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have h1b : (1 : ℝ) / (b : ℝ) < 1 := (div_lt_one hbpos).2 (by exact_mod_cast hb)
      have hN_j : ∀ j : Fin s, ∃ N_j : ℕ, (1 : ℝ) / (b : ℝ) ^ N_j ≤ r j - y j := fun j ↦ by
        obtain ⟨N_j, hNj⟩ := exists_pow_lt_of_lt_one (sub_pos.2 (hyB j (Set.mem_univ j))) h1b
        exact ⟨N_j, le_of_lt (by simpa [one_div_pow] using hNj)⟩
      choose N_j hNj using hN_j
      have hev : ∀ᶠ N in Filter.atTop, y ∈ cellUnion N := by
        rw [Filter.eventually_atTop]
        refine ⟨Finset.univ.sup N_j, fun N hN ↦ ?_⟩
        simp only [cellUnion, Set.mem_iUnion, exists_prop, Fintype.mem_piFinset, Finset.mem_range,
          mem_elemInterval, Set.mem_Ico]
        refine ⟨fun j ↦ Nat.floor (y j * (b : ℝ) ^ N), fun j ↦ ?_, fun j ↦ ?_⟩
        · have hyj := hyho j (Set.mem_univ j); have hyr := hyB j (Set.mem_univ j)
          have hr_not : ¬ r j ≤ 0 := not_le.2 (hyj.1.trans_lt hyr)
          have hbp : (0 : ℝ) < (b : ℝ) ^ N := by positivity
          have hN_le : (1 : ℝ) / (b : ℝ) ^ N ≤ r j - y j := by
            have h1 : (b : ℝ) ^ (N_j j) ≤ (b : ℝ) ^ N :=
              pow_le_pow_right₀ (by exact_mod_cast hb.le)
                ((Finset.le_sup (Finset.mem_univ j)).trans hN)
            exact (one_div_le_one_div_of_le (by positivity) h1).trans (hNj j)
          have hfl_lt_b : Nat.floor (y j * (b : ℝ) ^ N) < b ^ N :=
            (Nat.floor_lt (mul_nonneg hyj.1 hbp.le)).2
              (by simpa using mul_lt_of_lt_one_left hbp hyj.2)
          have hfl_lt_r : Nat.floor (y j * (b : ℝ) ^ N) < Nat.floor (r j * (b : ℝ) ^ N) := by
            have hfl_le : (Nat.floor (y j * (b : ℝ) ^ N) : ℝ) ≤ y j * (b : ℝ) ^ N :=
              Nat.floor_le (mul_nonneg hyj.1 hbp.le)
            have hmul : 1 ≤ (r j - y j) * (b : ℝ) ^ N := (div_le_iff₀ hbp).1 hN_le
            exact (Nat.le_floor_iff (mul_nonneg (not_le.1 hr_not).le hbp.le)).2
              (by push_cast; linarith)
          simp only [u, hr_not, ↓reduceIte, lt_min_iff]; exact ⟨hfl_lt_b, hfl_lt_r⟩
        · have hyj := hyho j (Set.mem_univ j); have hbp : (0 : ℝ) < (b : ℝ) ^ N := by positivity
          have hnn : 0 ≤ y j * (b : ℝ) ^ N := mul_nonneg hyj.1 hbp.le
          exact ⟨(div_le_iff₀ hbp).2 (Nat.floor_le hnn),
            (lt_div_iff₀ hbp).2 (Nat.lt_floor_add_one _)⟩
      rw [Set.indicator_of_mem (⟨hyB, hyho⟩ : y ∈ B ∩ halfOpenUnitCube s)]
      exact tendsto_const_nhds.congr' (hev.mono fun N hN ↦ (Set.indicator_of_mem hN _).symm)
    · have hnot : ∀ N, (cellUnion N).indicator (f : (Fin s → ℝ) → ℂ) y = 0 := fun N ↦
        Set.indicator_of_notMem (fun h ↦ hy (hsub N h)) _
      simp only [hnot, Set.indicator_of_notMem hy, tendsto_const_nhds]
  have hdom : Filter.Tendsto
      (fun N ↦ ∫ t, (cellUnion N).indicator (f : (Fin s → ℝ) → ℂ) t ∂ν) Filter.atTop
      (nhds (∫ t, (B ∩ halfOpenUnitCube s).indicator (f : (Fin s → ℝ) → ℂ) t ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun N ↦ hf_int.aestronglyMeasurable.indicator (hcell_meas N)) hf_int.norm
      (fun N ↦ Filter.Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ _)
      (Filter.Eventually.of_forall hlim_pt)
  have hzero_seq : (fun N ↦ ∫ t, (cellUnion N).indicator (f : (Fin s → ℝ) → ℂ) t ∂ν) =
      fun _ ↦ 0 := funext fun N ↦ by rw [integral_indicator (hcell_meas N)]; exact hint_cell N
  rw [hzero_seq] at hdom
  have hI_ho : ∫ t in B ∩ halfOpenUnitCube s, f t ∂ν = 0 := by
    rw [← integral_indicator (hB_meas.inter hho_meas)]
    exact tendsto_nhds_unique hdom tendsto_const_nhds
  have hB_ae : (B.indicator (f : (Fin s → ℝ) → ℂ)) =ᵐ[ν]
      ((B ∩ halfOpenUnitCube s).indicator (f : (Fin s → ℝ) → ℂ)) := by
    filter_upwards [ae_mem_halfOpenUnitCube_unitCube s] with t ht
    by_cases htB : t ∈ B <;> simp [htB, ht]
  rw [← integral_indicator hB_meas, integral_congr_ae hB_ae,
    integral_indicator (hB_meas.inter hho_meas)]
  exact hI_ho

/-- The orthogonal complement of the span of `{walshMultiLp b k}` in `L²([0, 1]^s; ℂ)` is `⊥`
for `1 < b`. -/
theorem orthogonal_span_walshMultiLp_eq_bot {b s : ℕ} (hb : 1 < b) :
    (Submodule.span ℂ (Set.range (walshMultiLp b (s := s))))ᗮ = ⊥ := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  let ν : Measure (Fin s → ℝ) := (volume : Measure (Fin s → ℝ)).restrict (unitCube s)
  rw [Submodule.eq_bot_iff]; intro f hf_orth
  have hf_k : ∀ k : Fin s → ℕ, ⟪walshMultiLp b k, f⟫_ℂ = 0 := fun k ↦
    (Submodule.mem_orthogonal _ _).1 hf_orth _ (Submodule.subset_span ⟨k, rfl⟩)
  have hf_int : Integrable (f : (Fin s → ℝ) → ℂ) ν := (Lp.memLp f).integrable one_le_two
  have hf_univ : ∫ t, f t ∂ν = 0 := by
    have h0 := hf_k 0
    rw [← walshCoeffMultiLp_eq_inner, walshCoeffMultiLp_def] at h0
    simpa only [walshMulti_zero, star_one, mul_one] using h0
  have hC_gen : ∀ _ : Fin s,
      MeasurableSpace.generateFrom (Set.range (Set.Iio : ℝ → Set ℝ)) = Real.measurableSpace :=
    fun _ ↦ (borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm
  have hC_span : ∀ _ : Fin s, IsCountablySpanning (Set.range (Set.Iio : ℝ → Set ℝ)) := fun _ ↦
    ⟨fun n ↦ Set.Iio (n : ℝ), fun n ↦ ⟨(n : ℝ), rfl⟩,
      Set.iUnion_eq_univ_iff.2 fun y ↦ exists_nat_gt y⟩
  have h_eq : (inferInstance : MeasurableSpace (Fin s → ℝ)) =
      MeasurableSpace.generateFrom
        (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin s ↦ Set.range (Set.Iio : ℝ → Set ℝ)) :=
    (generateFrom_eq_pi hC_gen hC_span).symm
  have h_inter : IsPiSystem
      (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin s ↦ Set.range (Set.Iio : ℝ → Set ℝ)) :=
    IsPiSystem.pi fun _ _ ⟨a, ha⟩ _ ⟨b', hb'⟩ _ ↦ by
      subst ha hb'; exact ⟨min a b', Set.Iio_inter_Iio.symm⟩
  have h_all : ∀ S : Set (Fin s → ℝ), MeasurableSet S → ∫ t in S, f t ∂ν = 0 := by
    intro S hS
    induction S, hS using MeasurableSpace.induction_on_inter h_eq h_inter with
    | empty => simp
    | basic t ht =>
      rcases ht with ⟨T, hT, rfl⟩
      choose r hr using fun j ↦ hT j (Set.mem_univ j)
      rw [Set.pi_congr rfl fun j _ ↦ (hr j).symm]
      exact setIntegral_Iio_pi_eq_zero_of_ortho hb hf_k r
    | compl t htm ih =>
      have hadd := integral_add_compl htm hf_int
      rw [ih, zero_add, hf_univ] at hadd
      exact hadd
    | iUnion g g_disj g_meas ih =>
      rw [integral_iUnion g_meas g_disj hf_int.integrableOn]
      simp [ih]
  exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero f ENNReal.ofNat_ne_top
    (fun _ _ _ ↦ hf_int.integrableOn) (fun S hS _ ↦ h_all S hS)).trans
    (Lp.coeFn_zero ℂ 2 ν).symm)

/-- The multivariate base-`b` Walsh Hilbert basis of `L²([0, 1]^s; ℂ)` for `1 < b`. -/
noncomputable def walshHilbertBasis {b s : ℕ} (hb : 1 < b) :
    HilbertBasis (Fin s → ℕ) ℂ (Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_walshMultiLp hb)
    (orthogonal_span_walshMultiLp_eq_bot hb)

@[simp, grind =]
lemma coe_walshHilbertBasis {b s : ℕ} (hb : 1 < b) :
    ⇑(walshHilbertBasis hb (s := s)) = walshMultiLp b :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Coefficient representation of `f ∈ L²([0, 1]^s; ℂ)` in `walshHilbertBasis hb`. -/
lemma walshHilbertBasis_repr {b s : ℕ} (hb : 1 < b)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) (k : Fin s → ℕ) :
    (walshHilbertBasis hb).repr f k = walshCoeffMultiLp b k f := by
  rw [HilbertBasis.repr_apply_apply, coe_walshHilbertBasis, ← walshCoeffMultiLp_eq_inner]

/-- For a real-valued `MemLp` function `F`, its `walshHilbertBasis` coordinate at `k` equals
`walshCoeffMulti b k F`. -/
lemma walshHilbertBasis_repr_ofReal {b s : ℕ} (hb : 1 < b) {F : (Fin s → ℝ) → ℝ}
    (hF : MemLp F 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) (k : Fin s → ℕ) :
    (walshHilbertBasis hb).repr ((memLp_ofReal_unitCube hF).toLp (fun x ↦ (F x : ℂ))) k =
      walshCoeffMulti b k F := by
  rw [walshHilbertBasis_repr, walshCoeffMultiLp_toLp_ofReal k hF]

/-! ### `L²` Walsh expansion and Parseval identities -/

/-- Unconditional `L²([0, 1]^s; ℂ)` convergence of the multivariate Walsh series of `f`. -/
theorem hasSum_walsh_series_L2 {b s : ℕ} (hb : 1 < b)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦ walshCoeffMultiLp b k f • walshMultiLp b k) f := by
  simp_rw [← walshHilbertBasis_repr hb]
  rw [← coe_walshHilbertBasis hb]
  exact HilbertBasis.hasSum_repr (walshHilbertBasis hb) f

/-- **Plancherel's identity** for multivariate base-`b` Walsh coefficients in `L²([0, 1]^s; ℂ)`. -/
theorem hasSum_inner_walshCoeffMultiLp {b s : ℕ} (hb : 1 < b)
    (f g : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦ star (walshCoeffMultiLp b k f) * walshCoeffMultiLp b k g)
      ⟪f, g⟫_ℂ := by
  have h := (walshHilbertBasis hb).hasSum_inner_mul_inner f g
  refine h.congr_fun fun k ↦ ?_
  rw [coe_walshHilbertBasis, ← walshCoeffMultiLp_eq_inner b k g]
  congr 1
  rw [← inner_conj_symm f (walshMultiLp b k), ← walshCoeffMultiLp_eq_inner b k f]
  rfl

/-- **Parseval's identity** in `L²([0, 1]^s; ℂ)` for multivariate base-`b` Walsh functions. -/
theorem hasSum_sq_norm_walshCoeffMultiLp {b s : ℕ} (hb : 1 < b)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦ ‖walshCoeffMultiLp b k f‖ ^ 2) (∫ x in unitCube s, ‖f x‖ ^ 2) := by
  have h := hasSum_inner_walshCoeffMultiLp hb f f
  have hre := Complex.reCLM.hasSum h
  have hlhs : (fun k : Fin s → ℕ ↦
      Complex.reCLM (star (walshCoeffMultiLp b k f) * walshCoeffMultiLp b k f)) =
      fun k ↦ ‖walshCoeffMultiLp b k f‖ ^ 2 := by
    ext k
    rw [Complex.reCLM_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hrhs : Complex.reCLM ⟪f, f⟫_ℂ = ∫ x in unitCube s, ‖f x‖ ^ 2 := by
    rw [Complex.reCLM_apply]
    change RCLike.re ⟪f, f⟫_ℂ = _
    rw [← norm_sq_eq_re_inner, l2_norm_sq_eq_integral]
  rwa [hlhs, hrhs] at hre

/-- `tsum` form of Parseval's identity in `L²([0, 1]^s; ℂ)`. -/
theorem tsum_sq_norm_walshCoeffMultiLp {b s : ℕ} (hb : 1 < b)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    ∑' k : Fin s → ℕ, ‖walshCoeffMultiLp b k f‖ ^ 2 = ∫ x in unitCube s, ‖f x‖ ^ 2 :=
  (hasSum_sq_norm_walshCoeffMultiLp hb f).tsum_eq

/-- **Parseval's identity** for real-valued `F ∈ L²([0, 1]^s)` in the multivariate base-`b` Walsh
basis (`HasSum` form). -/
theorem hasSum_sq_norm_walshCoeffMulti {b s : ℕ} (hb : 1 < b) {F : (Fin s → ℝ) → ℝ}
    (hF : MemLp F 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦ ‖walshCoeffMulti b k F‖ ^ 2) (∫ x in unitCube s, F x ^ 2) := by
  let fLp := (memLp_ofReal_unitCube hF).toLp (fun x ↦ (F x : ℂ))
  have h := hasSum_sq_norm_walshCoeffMultiLp hb fLp
  simp_rw [fLp, walshCoeffMultiLp_toLp_ofReal _ hF] at h
  have hint : ∫ x in unitCube s, ‖((memLp_ofReal_unitCube hF).toLp (fun x ↦ (F x : ℂ)) :
      (Fin s → ℝ) → ℂ) x‖ ^ 2 = ∫ x in unitCube s, F x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ofReal_unitCube hF).coeFn_toLp] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [hint] at h

/-- **Parseval's identity** for real-valued `F ∈ L²([0, 1]^s)` (`tsum` form). -/
theorem tsum_sq_norm_walshCoeffMulti {b s : ℕ} (hb : 1 < b) {F : (Fin s → ℝ) → ℝ}
    (hF : MemLp F 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    ∑' k : Fin s → ℕ, ‖walshCoeffMulti b k F‖ ^ 2 = ∫ x in unitCube s, F x ^ 2 :=
  (hasSum_sq_norm_walshCoeffMulti hb hF).tsum_eq

/-- **Variance Parseval identity** for real-valued `F ∈ L²([0, 1]^s)`: summing
`‖walshCoeffMulti b k F‖^2` over `k ≠ 0` equals
`∫_{[0, 1]^s} F(x)^2 dx - (∫_{[0, 1]^s} F(x) dx)^2`. -/
theorem hasSum_sq_norm_walshCoeffMulti_ne_zero {b s : ℕ} (hb : 1 < b) {F : (Fin s → ℝ) → ℝ}
    (hF : MemLp F 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦ if k = 0 then 0 else ‖walshCoeffMulti b k F‖ ^ 2)
      ((∫ x in unitCube s, F x ^ 2) - (∫ x in unitCube s, F x) ^ 2) := by
  have hfull := hasSum_sq_norm_walshCoeffMulti hb hF
  have hzero : HasSum (fun k : Fin s → ℕ ↦ if k = 0 then ‖walshCoeffMulti b 0 F‖ ^ 2 else 0)
      (‖walshCoeffMulti b 0 F‖ ^ 2) := hasSum_ite_eq 0 (‖walshCoeffMulti b 0 F‖ ^ 2)
  have hsub := hfull.sub hzero
  have h0_eq : ‖walshCoeffMulti b (0 : Fin s → ℕ) F‖ ^ 2 = (∫ x in unitCube s, F x) ^ 2 := by
    rw [walshCoeffMulti_zero, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h0_eq] at hsub
  refine hsub.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp [h0_eq]
  · simp [hk]

/-- `tsum` form of the variance Parseval identity for real-valued `F ∈ L²([0, 1]^s)`. -/
theorem tsum_sq_norm_walshCoeffMulti_ne_zero {b s : ℕ} (hb : 1 < b) {F : (Fin s → ℝ) → ℝ}
    (hF : MemLp F 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    ∑' k : Fin s → ℕ, (if k = 0 then 0 else ‖walshCoeffMulti b k F‖ ^ 2) =
      (∫ x in unitCube s, F x ^ 2) - (∫ x in unitCube s, F x) ^ 2 :=
  (hasSum_sq_norm_walshCoeffMulti_ne_zero hb hF).tsum_eq

/-- Pythagorean tail Parseval identity outside a finite index set `S : Finset (Fin s → ℕ)`. -/
theorem hasSum_sq_norm_walshCoeffMultiLp_tail {b s : ℕ} (hb : 1 < b)
    (f : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) (S : Finset (Fin s → ℕ)) :
    HasSum (fun k : Fin s → ℕ ↦ if k ∈ S then 0 else ‖walshCoeffMultiLp b k f‖ ^ 2)
      (‖f - ∑ k ∈ S, walshCoeffMultiLp b k f • walshMultiLp b k‖ ^ 2) := by
  let proj : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    ∑ k ∈ S, walshCoeffMultiLp b k f • walshMultiLp b k
  have htail := (hasSum_walsh_series_L2 hb f).sub
    (hasSum_sum_of_ne_finset_zero (f := fun k ↦ if k ∈ S then
      walshCoeffMultiLp b k f • walshMultiLp b k else 0) fun _ hk ↦ ite_eq_right_of_eq_false _ _
        (eq_false hk))
  have hproj_eq : ∑ i ∈ S, (if i ∈ S then walshCoeffMultiLp b i f • walshMultiLp b i else 0) =
      proj := Finset.sum_congr rfl fun k hk ↦ ite_eq_left_of_eq_true _ _ (eq_true hk)
  rw [hproj_eq] at htail
  refine (hasSum_norm_sq_of_orthogonal htail ?_).congr_fun fun k ↦ ?_
  · intro k₁ k₂ hne
    by_cases hk₁ : k₁ ∈ S <;> by_cases hk₂ : k₂ ∈ S <;>
      simp [hk₁, hk₂, inner_smul_left, inner_smul_right, inner_walshMultiLp hb k₁ k₂, hne]
  · by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk, norm_smul, (orthonormal_walshMultiLp hb).1 k]

/-! ### Walsh frequency shells and Owen's scrambled-net variance decomposition -/

/-- The finite shell of multivariate Walsh frequency indices `k : Fin s → ℕ` whose coordinatewise
base-`b` digit lengths equal `ℓ : Fin s → ℕ`. -/
def walshShell (b : ℕ) {s : ℕ} (ℓ : Fin s → ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun j ↦
    if ℓ j = 0 then {0} else Finset.Ico (b ^ (ℓ j - 1)) (b ^ (ℓ j))

lemma walshShell_def (b : ℕ) {s : ℕ} (ℓ : Fin s → ℕ) :
    walshShell b ℓ =
      Fintype.piFinset fun j ↦
        if ℓ j = 0 then {0} else Finset.Ico (b ^ (ℓ j - 1)) (b ^ (ℓ j)) := rfl

/-- Membership in `walshShell b ℓ` characterizes exact coordinatewise digit lengths (`1 < b`). -/
@[simp, grind =]
lemma mem_walshShell {b s : ℕ} (hb : 1 < b) {ℓ k : Fin s → ℕ} :
    k ∈ walshShell b ℓ ↔ ∀ j : Fin s, digitLen b (k j) = ℓ j := by
  rw [walshShell_def, Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  by_cases hj : ℓ j = 0
  · simp only [hj, ↓reduceIte, Finset.mem_singleton]
    constructor
    · intro hk; simp [hk]
    · intro hlen; by_contra hne
      rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hne)] at hlen; omega
  · simp only [hj, ↓reduceIte, Finset.mem_Ico]
    have hpred : ℓ j - 1 + 1 = ℓ j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)
    constructor
    · rintro ⟨hlo, hhi⟩
      have hpos : 0 < k j := lt_of_lt_of_le (pow_pos (by omega) _) hlo
      have hlog : Nat.log b (k j) = ℓ j - 1 :=
        (Nat.log_eq_iff (Or.inr ⟨hb, hpos.ne'⟩)).2 ⟨hlo, by simpa only [hpred] using hhi⟩
      rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hpos.ne'), hlog, hpred]
    · intro hlen
      have hne : k j ≠ 0 := fun h0 ↦ hj (by simpa [h0] using hlen.symm)
      rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hne)] at hlen
      have hbounds := (Nat.log_eq_iff (Or.inr ⟨hb, hne⟩)).1 (by omega : Nat.log b (k j) = ℓ j - 1)
      rwa [hpred] at hbounds

@[simp, grind =]
lemma walshShell_zero (b s : ℕ) : walshShell b (0 : Fin s → ℕ) = {0} := by
  ext k; rw [walshShell_def, Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]; simp

lemma mem_walshShell_digitLen {b s : ℕ} (hb : 1 < b) (k : Fin s → ℕ) :
    k ∈ walshShell b (fun j ↦ digitLen b (k j)) :=
  (mem_walshShell hb).2 fun _ ↦ rfl

lemma walshShell_disjoint {b s : ℕ} (hb : 1 < b) {ℓ₁ ℓ₂ : Fin s → ℕ} (h : ℓ₁ ≠ ℓ₂) :
    Disjoint (walshShell b ℓ₁) (walshShell b ℓ₂) := by
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  exact h (funext fun j ↦ ((mem_walshShell hb).1 hk₁ j).symm.trans ((mem_walshShell hb).1 hk₂ j))

/-- Shell energy `σ_ℓ^2(f) = ∑_{k ∈ walshShell b ℓ} ‖walshCoeffMulti b k f‖^2`. -/
noncomputable def walshShellEnergy (b : ℕ) {s : ℕ} (ℓ : Fin s → ℕ)
    (f : (Fin s → ℝ) → ℝ) : ℝ :=
  ∑ k ∈ walshShell b ℓ, ‖walshCoeffMulti b k f‖ ^ 2

lemma walshShellEnergy_def (b : ℕ) {s : ℕ} (ℓ : Fin s → ℕ) (f : (Fin s → ℝ) → ℝ) :
    walshShellEnergy b ℓ f = ∑ k ∈ walshShell b ℓ, ‖walshCoeffMulti b k f‖ ^ 2 := rfl

lemma walshShellEnergy_nonneg (b : ℕ) {s : ℕ} (ℓ : Fin s → ℕ) (f : (Fin s → ℝ) → ℝ) :
    0 ≤ walshShellEnergy b ℓ f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
lemma walshShellEnergy_zero (b s : ℕ) (f : (Fin s → ℝ) → ℝ) :
    walshShellEnergy b (0 : Fin s → ℕ) f = (∫ x in unitCube s, f x) ^ 2 := by
  rw [walshShellEnergy_def, walshShell_zero, Finset.sum_singleton, walshCoeffMulti_zero,
    integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma hasSum_fiberwise_walshShell {b s : ℕ} (hb : 1 < b) (g : (Fin s → ℕ) → ℝ)
    {S : ℝ} (hg : HasSum g S) :
    HasSum (fun ℓ : Fin s → ℕ ↦ ∑ k ∈ walshShell b ℓ, g k) S := by
  let φ : (Fin s → ℕ) → (Fin s → ℕ) := fun k j ↦ digitLen b (k j)
  refine (hg.tsum_fiberwise φ).congr_fun fun ℓ ↦ ?_
  have heq : ∀ k, k ∈ φ ⁻¹' {ℓ} ↔ k ∈ (walshShell b ℓ : Set (Fin s → ℕ)) := fun k ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_walshShell hb,
      funext_iff, φ]
  rw [tsum_congr_subtype g heq, Finset.tsum_subtype' (walshShell b ℓ) g]

/-- Parseval decomposition of `∫_{[0, 1]^s} f(x)^2 dx` over base-`b` Walsh frequency shells. -/
theorem hasSum_walshShellEnergy {b s : ℕ} (hb : 1 < b) {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun ℓ : Fin s → ℕ ↦ walshShellEnergy b ℓ f) (∫ x in unitCube s, f x ^ 2) :=
  hasSum_fiberwise_walshShell hb _ (hasSum_sq_norm_walshCoeffMulti hb hf)

/-- Owen-scrambled QMC integration estimator `b^{-m} ∑_{i < b^m} f(owenScramble b ω (P i))`. -/
noncomputable def scrambledQMC (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (ω : OwenSpace b s) : ℝ :=
  ((b ^ m : ℝ))⁻¹ * ∑ i : Fin (b ^ m), f (owenScramble b ω (P i))

lemma scrambledQMC_def (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (ω : OwenSpace b s) :
    scrambledQMC b m s P f ω = ((b ^ m : ℝ))⁻¹ * ∑ i : Fin (b ^ m), f (owenScramble b ω (P i)) :=
  rfl

/-- For `1 < b` and `f ∈ L²([0, 1]^s)`, the Owen-scrambled estimator belongs to
`L²(owenMeasure b s)`. -/
lemma memLp_scrambledQMC {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    MemLp (scrambledQMC b m s P f) 2 (owenMeasure b s) :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    hf.comp_measurePreserving (measurePreserving_owenScramble hb (P i))).const_mul _

/-- **Unbiasedness of Owen-scrambled QMC**: for `1 < b` and any integrable `f` on `[0, 1]^s`,
`𝔼[scrambledQMC b m s P f] = ∫_{[0, 1]^s} f`. -/
theorem integral_scrambledQMC {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (unitCube s) volume) :
    ∫ ω, scrambledQMC b m s P f ω ∂(owenMeasure b s) = ∫ x in unitCube s, f x := by
  have hbpos : 0 < b := by omega
  have hint_i : ∀ i : Fin (b ^ m),
      Integrable (fun ω ↦ f (owenScramble b ω (P i))) (owenMeasure b s) := fun i ↦
    (measurePreserving_owenScramble hb (P i)).integrable_comp_of_integrable hf
  have hint_eq : ∀ i : Fin (b ^ m),
      ∫ ω, f (owenScramble b ω (P i)) ∂(owenMeasure b s) = ∫ x in unitCube s, f x := fun i ↦ by
    have hmp := measurePreserving_owenScramble hb (P i)
    have hmap := integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hf.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  simp_rw [scrambledQMC_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
  simp_rw [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbm : ((b ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero m hbpos.ne')
  push_cast; field_simp

private noncomputable def owenAvgCLM {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ) :
    Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) →L[ℂ]
      Lp ℂ 2 (owenMeasure b s) :=
  (((b ^ m : ℕ) : ℂ)⁻¹) •
    ∑ i : Fin (b ^ m),
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
        (fun ω ↦ owenScramble b ω (P i))
        (measurePreserving_owenScramble hb (P i))).toContinuousLinearMap

private lemma coeFn_owenAvgCLM {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {g : (Fin s → ℝ) → ℂ}
    (hg : MemLp g 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    (owenAvgCLM hb P (hg.toLp g) : OwenSpace b s → ℂ) =ᵐ[owenMeasure b s]
      fun ω ↦ (((b ^ m : ℕ) : ℂ)⁻¹) * ∑ i : Fin (b ^ m), g (owenScramble b ω (P i)) := by
  let T : Fin (b ^ m) → Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) →L[ℂ]
      Lp ℂ 2 (owenMeasure b s) := fun i ↦
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
      (fun ω ↦ owenScramble b ω (P i))
      (measurePreserving_owenScramble hb (P i))).toContinuousLinearMap
  have hsum_ae := coeFn_finset_sum_lp Finset.univ (fun i ↦ T i (hg.toLp g))
    (fun i ω ↦ g (owenScramble b ω (P i))) fun i _ ↦
      (Lp.coeFn_compMeasurePreserving (hg.toLp g) (measurePreserving_owenScramble hb (P i))).trans
        ((measurePreserving_owenScramble hb (P i)).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
  have hclm_eq : owenAvgCLM hb P (hg.toLp g) =
      (((b ^ m : ℕ) : ℂ)⁻¹) • ∑ i : Fin (b ^ m), T i (hg.toLp g) := by
    simp only [owenAvgCLM, smul_apply, sum_apply, T]
  rw [hclm_eq]
  filter_upwards [Lp.coeFn_smul (((b ^ m : ℕ) : ℂ)⁻¹) (∑ i : Fin (b ^ m), T i (hg.toLp g)),
    hsum_ae] with ω hsmul hsum
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hsum]

private lemma inner_owenAvgCLM_walshMultiLp {b m s : ℕ} (hb : 1 < b)
    (P : Fin (b ^ m) → Fin s → ℝ) (k k' : Fin s → ℕ) :
    ⟪owenAvgCLM hb P (walshMultiLp b k), owenAvgCLM hb P (walshMultiLp b k')⟫_ℂ =
      if k = k' then ((owenGainCoeff b m s P (fun j ↦ digitLen b (k j)) : ℝ) : ℂ) else 0 := by
  have h1 := coeFn_owenAvgCLM hb P (memLp_walshMulti b 2 k)
  have h2 := coeFn_owenAvgCLM hb P (memLp_walshMulti b 2 k')
  rw [walshMultiLp_def, walshMultiLp_def, L2.inner_def]
  have hint_prod : ∀ i₁ i₂ : Fin (b ^ m),
      Integrable (fun ω ↦ walshMulti b k' (owenScramble b ω (P i₂)) *
        star (walshMulti b k (owenScramble b ω (P i₁)))) (owenMeasure b s) := fun i₁ i₂ ↦
    Integrable.of_bound
      (((measurable_walshMulti b k').comp (measurable_owenScramble b s (P i₂))).mul
        (continuous_star.measurable.comp ((measurable_walshMulti b k).comp
          (measurable_owenScramble b s (P i₁))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_star, norm_walshMulti, norm_walshMulti, mul_one])
  have hae : (fun ω ↦ ⟪(owenAvgCLM hb P ((memLp_walshMulti b 2 k).toLp (walshMulti b k)) :
        OwenSpace b s → ℂ) ω,
      (owenAvgCLM hb P ((memLp_walshMulti b 2 k').toLp (walshMulti b k')) :
        OwenSpace b s → ℂ) ω⟫_ℂ) =ᵐ[owenMeasure b s]
      fun ω ↦ ((((b ^ m : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
        walshMulti b k' (owenScramble b ω (P i₂)) *
          star (walshMulti b k (owenScramble b ω (P i₁))) := by
    filter_upwards [h1, h2] with ω hω₁ hω₂
    rw [hω₁, hω₂]
    simp only [RCLike.inner_apply, map_mul, Complex.star_def, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [map_sum, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    push_cast
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hint_prod i₁ i₂]
  simp_rw [integral_finsetSum _ fun i₂ _ ↦ hint_prod _ i₂,
    integral_owenScramble_walshMulti_mul_star hb k' k]
  by_cases hkk' : k = k'
  · subst hkk'
    simp only [↓reduceIte, owenGainCoeff_def, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      congrArg Complex.ofReal (Finset.prod_congr rfl fun j _ ↦ owenKernel1D_symm b _ _ _)
  · have hne : k' ≠ k := fun h ↦ hkk' h.symm
    simp [hkk', hne]

private lemma hasSum_owenAvgCLM_norm_sq {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    (g : Lp ℂ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦
        owenGainCoeff b m s P (fun j ↦ digitLen b (k j)) * ‖walshCoeffMultiLp b k g‖ ^ 2)
      (‖owenAvgCLM hb P g‖ ^ 2) := by
  have hsum : HasSum
      (fun k : Fin s → ℕ ↦ walshCoeffMultiLp b k g • owenAvgCLM hb P (walshMultiLp b k))
      (owenAvgCLM hb P g) := by
    simpa only [map_smul] using (owenAvgCLM hb P).hasSum (hasSum_walsh_series_L2 hb g)
  have horth : ∀ k k' : Fin s → ℕ, k ≠ k' →
      ⟪walshCoeffMultiLp b k g • owenAvgCLM hb P (walshMultiLp b k),
        walshCoeffMultiLp b k' g • owenAvgCLM hb P (walshMultiLp b k')⟫_ℂ = 0 := by
    intro k k' hne
    rw [inner_smul_left, inner_smul_right, inner_owenAvgCLM_walshMultiLp hb P k k',
      ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero, mul_zero]
  refine (hasSum_norm_sq_of_orthogonal hsum horth).congr_fun fun k ↦ ?_
  have hsq : ‖owenAvgCLM hb P (walshMultiLp b k)‖ ^ 2 =
      owenGainCoeff b m s P (fun j ↦ digitLen b (k j)) := by
    have hre := congrArg RCLike.re (inner_owenAvgCLM_walshMultiLp hb P k k)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ← norm_sq_eq_re_inner] at hre
    simpa using hre
  rw [norm_smul, mul_pow, hsq, mul_comm]

/-- Second moment of the Owen-scrambled estimator `scrambledQMC b m s P f` expanded over Walsh
modes. -/
theorem hasSum_integral_sq_scrambledQMC {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦
        owenGainCoeff b m s P (fun j ↦ digitLen b (k j)) * ‖walshCoeffMulti b k f‖ ^ 2)
      (∫ ω, scrambledQMC b m s P f ω ^ 2 ∂(owenMeasure b s)) := by
  let g := (memLp_ofReal_unitCube hf).toLp (fun x ↦ (f x : ℂ))
  have h := hasSum_owenAvgCLM_norm_sq hb P g
  simp_rw [g, walshCoeffMultiLp_toLp_ofReal _ hf] at h
  have hnorm_eq : ‖owenAvgCLM hb P g‖ ^ 2 =
      ∫ ω, scrambledQMC b m s P f ω ^ 2 ∂(owenMeasure b s) := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_owenAvgCLM hb P (memLp_ofReal_unitCube hf)] with ω hω
    rw [show g = (memLp_ofReal_unitCube hf).toLp (fun x ↦ (f x : ℂ)) from rfl, hω,
      scrambledQMC_def]
    have hcast : (((b ^ m : ℕ) : ℂ)⁻¹) * ∑ i : Fin (b ^ m), (f (owenScramble b ω (P i)) : ℂ) =
        (((((b ^ m : ℝ))⁻¹ * ∑ i : Fin (b ^ m), f (owenScramble b ω (P i)) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [hnorm_eq] at h

/-- **Owen's mode-wise variance identity** for `scrambledQMC b m s P f` under `owenMeasure b s`. -/
theorem hasSum_variance_scrambledQMC_mode {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun k : Fin s → ℕ ↦
        if k = 0 then 0 else
          owenGainCoeff b m s P (fun j ↦ digitLen b (k j)) * ‖walshCoeffMulti b k f‖ ^ 2)
      Var[scrambledQMC b m s P f; owenMeasure b s] := by
  have hbpos : 0 < b := by omega
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  have hsub := (hasSum_integral_sq_scrambledQMC hb P hf).sub
    (hasSum_ite_eq 0 ((∫ x in unitCube s, f x) ^ 2))
  have hvar : Var[scrambledQMC b m s P f; owenMeasure b s] =
      (∫ ω, scrambledQMC b m s P f ω ^ 2 ∂(owenMeasure b s)) - (∫ x in unitCube s, f x) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub (memLp_scrambledQMC hb P hf),
      integral_scrambledQMC hb P (hf.integrable one_le_two)]
    rfl
  rw [← hvar] at hsub
  refine hsub.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hlen : (fun j : Fin s ↦ digitLen b ((0 : Fin s → ℕ) j)) = 0 :=
      funext fun _ ↦ digitLen_zero b
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), hlen,
      owenGainCoeff_zero hbpos P, one_mul, walshCoeffMulti_zero, integral_complex_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_self]
  · simp [hk]

/-- **Owen's scrambled-net variance decomposition** (`HasSum` form):
`Var[I_N] = ∑' ℓ, if ℓ = 0 then 0 else Γ_ℓ(P) σ_ℓ^2(f)`. -/
theorem hasSum_variance_scrambledQMC {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    HasSum (fun ℓ : Fin s → ℕ ↦
        if ℓ = 0 then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f)
      Var[scrambledQMC b m s P f; owenMeasure b s] := by
  refine (hasSum_fiberwise_walshShell hb _ (hasSum_variance_scrambledQMC_mode hb P hf)).congr_fun
    fun ℓ ↦ ?_
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hℓ), walshShellEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlen : (fun j ↦ digitLen b (k j)) = ℓ := funext ((mem_walshShell hb).1 hk)
    have hk0 : k ≠ 0 := fun h0 ↦ hℓ (by rw [← hlen, h0]; ext j; simp)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk0), hlen]

/-- **Owen's scrambled-net variance decomposition** (`tsum` form):
`Var[I_N] = ∑' ℓ ≠ 0, Γ_ℓ(P) σ_ℓ^2(f)`. -/
theorem variance_scrambledQMC_eq_tsum {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    Var[scrambledQMC b m s P f; owenMeasure b s] =
      ∑' ℓ : Fin s → ℕ,
        if ℓ = 0 then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f :=
  (hasSum_variance_scrambledQMC hb P hf).tsum_eq.symm

/-- Centered-integrand form of Owen's variance decomposition:
`Var[I_N] = ∑' ℓ, Γ_ℓ(P) σ_ℓ^2(f - ∫ f)`. -/
theorem variance_scrambledQMC_eq_tsum_centered {b m s : ℕ} (hb : 1 < b)
    (P : Fin (b ^ m) → Fin s → ℝ) {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    Var[scrambledQMC b m s P f; owenMeasure b s] =
      ∑' ℓ : Fin s → ℕ,
        owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ (fun x ↦ f x - ∫ y in unitCube s, f y) := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  let μ : ℝ := ∫ y in unitCube s, f y
  let f₀ : (Fin s → ℝ) → ℝ := fun x ↦ f x - μ
  have hf₀ : MemLp f₀ 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    hf.sub (memLp_const μ)
  have hμ_int : ∫ x in unitCube s, f₀ x = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const μ)]; simp [μ]
  have hvar : Var[scrambledQMC b m s P f₀; owenMeasure b s] =
      Var[scrambledQMC b m s P f; owenMeasure b s] := by
    have hbpos : 0 < b := by omega
    have hbm : ((b ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero m hbpos.ne')
    have hfun : scrambledQMC b m s P f₀ = fun ω ↦ scrambledQMC b m s P f ω - μ := by
      ext ω
      simp only [scrambledQMC_def, f₀, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
      congr 1; push_cast; field_simp
    rw [hfun]
    exact ProbabilityTheory.variance_sub_const (memLp_scrambledQMC hb P hf).aestronglyMeasurable μ
  rw [← hvar, variance_scrambledQMC_eq_tsum hb P hf₀]
  refine tsum_congr fun ℓ ↦ ?_
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [show (fun x ↦ f x - ∫ y in unitCube s, f y) = f₀ from rfl, hμ_int]
  · simp [hℓ, f₀, μ]

/-! ### Scrambled `(t, m, s)`-net variance reduction and bounds -/

/-- For a `(t, m, s)`-net in base `b`, only Walsh shells with `m - t < ∑ j, ℓ j` contribute to
the scrambled QMC variance. -/
theorem variance_scrambledQMC_eq_tsum_gt_of_isTMSNet {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    Var[scrambledQMC b m s P f; owenMeasure b s] =
      ∑' ℓ : Fin s → ℕ,
        if ∑ j, ℓ j ≤ m - t then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f := by
  rw [variance_scrambledQMC_eq_tsum hb P hf]
  refine tsum_congr fun ℓ ↦ ?_
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · by_cases hsum : ∑ j, ℓ j ≤ m - t
    · simp [hℓ, hsum, owenGainCoeff_eq_zero_of_isTMSNet hb hnet hℓ hsum]
    · simp [hℓ, hsum]

/-- **Dick–Pillichshammer scrambled `(t, m, s)`-net variance bound** in terms of `Var[f]`:
`Var[I_N] ≤ ((b + 1) / (b - 1))^s * b^t / b^m * Var[f]`. -/
theorem variance_scrambledQMC_le_of_isTMSNet {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      ((b + 1 : ℝ) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ) *
        Var[f; (volume : Measure (Fin s → ℝ)).restrict (unitCube s)] := by
  have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) :=
    unitCube_isProbabilityMeasure s
  let C : ℝ := ((b + 1 : ℝ) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ)
  have hsum_f : HasSum (fun ℓ : Fin s → ℕ ↦ if ℓ = 0 then 0 else walshShellEnergy b ℓ f)
      Var[f; (volume : Measure (Fin s → ℝ)).restrict (unitCube s)] := by
    have hsub := (hasSum_walshShellEnergy hb hf).sub (hasSum_ite_eq 0 (walshShellEnergy b 0 f))
    have hvar : Var[f; (volume : Measure (Fin s → ℝ)).restrict (unitCube s)] =
        (∫ x in unitCube s, f x ^ 2) - (∫ x in unitCube s, f x) ^ 2 := by
      rw [ProbabilityTheory.variance_eq_sub hf]; rfl
    rw [walshShellEnergy_zero, ← hvar] at hsub
    exact hsub.congr_fun fun ℓ ↦ by by_cases hℓ : ℓ = 0 <;> simp [hℓ]
  have hsum_var := hasSum_variance_scrambledQMC hb P hf
  have hle : ∀ ℓ : Fin s → ℕ,
      (if ℓ = 0 then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f) ≤
        C * (if ℓ = 0 then 0 else walshShellEnergy b ℓ f) := fun ℓ ↦ by
    by_cases hℓ : ℓ = 0
    · simp [hℓ]
    · simp only [hℓ, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (owenGainCoeff_le_of_isTMSNet hb hnet hℓ)
        (walshShellEnergy_nonneg b ℓ f)
  calc Var[scrambledQMC b m s P f; owenMeasure b s]
      = ∑' ℓ : Fin s → ℕ, if ℓ = 0 then 0 else owenGainCoeff b m s P ℓ * walshShellEnergy b ℓ f :=
        hsum_var.tsum_eq.symm
    _ ≤ ∑' ℓ : Fin s → ℕ, C * (if ℓ = 0 then 0 else walshShellEnergy b ℓ f) :=
        hsum_var.summable.tsum_le_tsum hle (hsum_f.summable.mul_left C)
    _ = C * Var[f; (volume : Measure (Fin s → ℝ)).restrict (unitCube s)] := by
        rw [tsum_mul_left, hsum_f.tsum_eq]

/-- Simplified `3^s` scrambled `(t, m, s)`-net variance bound:
`Var[I_N] ≤ 3^s * b^t / b^m * Var[f]`. -/
theorem variance_scrambledQMC_le_three_pow_of_isTMSNet {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) {f : (Fin s → ℝ) → ℝ}
    (hf : MemLp f 2 ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    Var[scrambledQMC b m s P f; owenMeasure b s] ≤
      (3 : ℝ) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ) *
        Var[f; (volume : Measure (Fin s → ℝ)).restrict (unitCube s)] := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hle3 : ((b : ℝ) + 1) / ((b : ℝ) - 1) ≤ 3 := by rw [div_le_iff₀ hb1]; linarith
  have hpow : (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s ≤ (3 : ℝ) ^ s :=
    pow_le_pow_left₀ (by positivity) hle3 s
  refine (variance_scrambledQMC_le_of_isTMSNet hb hnet hf).trans ?_
  have hvar0 : 0 ≤ Var[f; (volume : Measure (Fin s → ℝ)).restrict (unitCube s)] :=
    ProbabilityTheory.variance_nonneg _ _
  gcongr

/-! ### Non-vacuous variance witnesses on the 2D Hammersley net -/

private lemma walsh_two_ofReal_re (k : ℕ) (x : ℝ) : ((walsh 2 k x).re : ℂ) = walsh 2 k x := by
  have hroot : walshRoot 2 = (-1 : ℂ) := by
    rw [walshRoot_def]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  rw [walsh_def, hroot]
  have hprod : ∏ j ∈ Finset.range (digitLen 2 k), (-1 : ℂ) ^ (digit 2 k j * realDigit 2 x j) =
      ((∏ j ∈ Finset.range (digitLen 2 k),
        (-1 : ℝ) ^ (digit 2 k j * realDigit 2 x j) : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, Complex.ofReal_re]

private lemma memLp_walsh_two_coord0 (k : ℕ) :
    MemLp (fun x : Fin 2 → ℝ ↦ (walsh 2 k (x 0)).re) 2
      ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) := by
  have : IsProbabilityMeasure ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) :=
    unitCube_isProbabilityMeasure 2
  refine MemLp.of_bound ((Complex.continuous_re.measurable.comp
    ((measurable_walsh 2 k).comp (measurable_pi_apply 0))).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (norm_walsh 2 k (x 0))

private lemma walshCoeffMulti_walsh_two_coord0 (k₀ : ℕ) (k : Fin 2 → ℕ) :
    walshCoeffMulti 2 k (fun x : Fin 2 → ℝ ↦ (walsh 2 k₀ (x 0)).re) =
      if ![k₀, 0] = k then 1 else 0 := by
  rw [walshCoeffMulti_def]
  have hfun : (fun x : Fin 2 → ℝ ↦ ((walsh 2 k₀ (x 0)).re : ℂ) * star (walshMulti 2 k x)) =
      fun x ↦ walshMulti 2 ![k₀, 0] x * star (walshMulti 2 k x) := by
    ext x
    rw [walsh_two_ofReal_re]
    nth_rw 2 [walshMulti_def]
    simp [Fin.prod_univ_two, walsh_zero]
  rw [hfun]
  exact integral_walshMulti_mul_star (by norm_num) ![k₀, 0] k

/-- Non-vacuous cancellation witness: for the base-`2` Hammersley `(0, m, 2)`-net with `m ≥ 1`,
the Owen-scrambled variance of the low-frequency Walsh mode `x ↦ (walsh 2 1 (x 0)).re` vanishes
identically. -/
theorem variance_scrambledQMC_hammersley2D_walsh_cancel {m : ℕ} (hm : 1 ≤ m) :
    Var[scrambledQMC 2 m 2 (hammersley2D 2 m) (fun x : Fin 2 → ℝ ↦ (walsh 2 1 (x 0)).re);
      owenMeasure 2 2] = 0 := by
  have hb : (1 : ℕ) < 2 := by norm_num
  have hnet := isTMSNet_hammersley2D hb m
  rw [variance_scrambledQMC_eq_tsum_gt_of_isTMSNet hb hnet (memLp_walsh_two_coord0 1)]
  have hlen : (fun j ↦ digitLen 2 ((![1, 0] : Fin 2 → ℕ) j)) = ![1, 0] := by
    ext j; fin_cases j <;> simp [digitLen_def]
  have hzero : ∀ ℓ : Fin 2 → ℕ,
      (if ∑ j, ℓ j ≤ m - 0 then 0 else owenGainCoeff 2 m 2 (hammersley2D 2 m) ℓ *
        walshShellEnergy 2 ℓ (fun x : Fin 2 → ℝ ↦ (walsh 2 1 (x 0)).re)) = 0 := fun ℓ ↦ by
    split_ifs with hsum
    · rfl
    · have hEn0 : walshShellEnergy 2 ℓ (fun x : Fin 2 → ℝ ↦ (walsh 2 1 (x 0)).re) = 0 := by
        rw [walshShellEnergy_def]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [walshCoeffMulti_walsh_two_coord0 1 k]
        have hne : ![1, 0] ≠ k := fun heq ↦ hsum <| by
          have hℓ_eq : ℓ = ![1, 0] := by
            subst heq; rw [← hlen]; exact funext fun j ↦ ((mem_walshShell hb).1 hk j).symm
          rw [hℓ_eq, Fin.sum_univ_two]; simpa using hm
        simp [hne]
      rw [hEn0, mul_zero]
  simp_rw [hzero, tsum_zero]

/-- Non-vacuous positive-variance witness: for the base-`2` Hammersley `(0, 1, 2)`-net, the
Owen-scrambled variance of `x ↦ (walsh 2 2 (x 0)).re` equals `1 / 2`. -/
theorem variance_scrambledQMC_hammersley2D_walsh_pos :
    Var[scrambledQMC 2 1 2 (hammersley2D 2 1) (fun x : Fin 2 → ℝ ↦ (walsh 2 2 (x 0)).re);
      owenMeasure 2 2] = 1 / 2 := by
  have hb : (1 : ℕ) < 2 := by norm_num
  rw [variance_scrambledQMC_eq_tsum hb (hammersley2D 2 1) (memLp_walsh_two_coord0 2)]
  have hlen : (fun j ↦ digitLen 2 ((![2, 0] : Fin 2 → ℕ) j)) = ![2, 0] := by
    ext j; fin_cases j
    · simp [digitLen_def, Nat.log_of_one_lt_of_le]
    · simp [digitLen_def]
  have hcoeff : ∀ k : Fin 2 → ℕ,
      ‖walshCoeffMulti 2 k (fun x : Fin 2 → ℝ ↦ (walsh 2 2 (x 0)).re)‖ ^ 2 =
        if ![2, 0] = k then 1 else 0 := fun k ↦ by
    rw [walshCoeffMulti_walsh_two_coord0 2 k]; split_ifs <;> simp
  have hterm : ∀ ℓ : Fin 2 → ℕ,
      (if ℓ = 0 then 0 else owenGainCoeff 2 1 2 (hammersley2D 2 1) ℓ *
        walshShellEnergy 2 ℓ (fun x : Fin 2 → ℝ ↦ (walsh 2 2 (x 0)).re)) =
      if ℓ = ![2, 0] then 1 / 2 else 0 := fun ℓ ↦ by
    have hℓ_ne0 : (![2, 0] : Fin 2 → ℕ) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    by_cases hℓ : ℓ = ![2, 0]
    · subst hℓ
      have hmem : (![2, 0] : Fin 2 → ℕ) ∈ walshShell 2 ![2, 0] := by
        rw [mem_walshShell hb]; intro j; exact congrFun hlen j
      have hEn : walshShellEnergy 2 ![2, 0] (fun x : Fin 2 → ℝ ↦ (walsh 2 2 (x 0)).re) = 1 := by
        rw [walshShellEnergy_def]; simp_rw [hcoeff]
        exact Finset.sum_eq_single_of_mem ![2, 0] hmem fun k _ hne ↦ by simp [hne.symm]
      simp only [hℓ_ne0, ↓reduceIte, hEn, mul_one]
      simpa using owenGainCoeff_hammersley2D (b := 2) (m := 1) hb
    · have hEn0 : walshShellEnergy 2 ℓ (fun x : Fin 2 → ℝ ↦ (walsh 2 2 (x 0)).re) = 0 := by
        rw [walshShellEnergy_def]; simp_rw [hcoeff]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : ![2, 0] ≠ k := fun heq ↦ hℓ (by
          subst heq; rw [← hlen]; exact funext fun j ↦ ((mem_walshShell hb).1 hk j).symm)
        simp [hne]
      simp [hℓ, hEn0]
  simp_rw [hterm, tsum_ite_eq]

end QMC
