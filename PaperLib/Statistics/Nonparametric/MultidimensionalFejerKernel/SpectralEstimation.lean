module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.TensorKernel
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Bartlett Lag Tapering, Periodogram Expectation, and Spectral Density Estimation

This module develops the harmonic-analytic and statistical theory of Bartlett lag-window tapering,
multidimensional periodograms, empirical autocovariances, and expected-periodogram Fejér
convolution on the `d`-dimensional additive unit torus `UnitAddTorus d = (ℝ / ℤ)^d`:

1. **Subtraction-positive-definiteness of Bartlett lag weights versus boxcar truncation**:
   univariate (`PaperLib.AddCircle.isPositiveDefiniteSub_bartlettWeight`) and anisotropic
   multidimensional (`PaperLib.UnitAddTorus.isPositiveDefiniteSub_mBartlettWeight`) Bartlett
   weights are subtraction-positive-definite, whereas the unit rectangular Dirichlet boxcar
   indicator `PaperLib.UnitAddTorus.dirichletBoxIndicator` fails subtraction-positive-definiteness
   on every nonempty finite index type
   (`PaperLib.UnitAddTorus.not_isPositiveDefiniteSub_dirichletBoxIndicator`).
2. **Bochner–Bartlett spectral positivity**: for every subtraction-positive-definite covariance
   sequence `γ : (d → ℤ) → ℂ`, the Bartlett-tapered covariance `mBartlettWeight N * γ` remains
   subtraction-positive-definite and the Bartlett–Fejér spectral density estimator
   `PaperLib.UnitAddTorus.bartlettSpectralEstimator N γ` is everywhere real and nonnegative on
   `UnitAddTorus d`, whereas the untapered Dirichlet spectral sum
   `PaperLib.UnitAddTorus.dirichletSpectralSum` can take strictly negative real values even for
   positive bandwidths and subtraction-positive-definite `γ`.
3. **Multidimensional periodogram, empirical autocovariance, and expected periodogram**:
   the finite-grid periodogram `PaperLib.UnitAddTorus.mPeriodogram` and empirical autocovariance
   `PaperLib.UnitAddTorus.mSampleAutocov` satisfy the exact empirical periodogram–correlogram
   identity `PaperLib.UnitAddTorus.ofReal_mPeriodogram_eq_sum_mSampleAutocov` and empirical
   subtraction-positive definiteness `PaperLib.UnitAddTorus.isPositiveDefiniteSub_mSampleAutocov`.
   Under second-order stationarity on the observation grid `∏ i, {0, …, N i - 1}`, the expected
   empirical autocovariance equals `mBartlettWeight N k * γ k`, the expected periodogram equals
   `bartlettSpectralEstimator N γ x`, and when `γ` has Haar-integrable spectral density `f`, both
   equal the Fejér–Cesàro convolution `mFejerConv N f x`.

## Main declarations

* `PaperLib.AddCircle.isPositiveDefiniteSub_bartlettWeight`: univariate Bartlett lag weights are
  subtraction-positive-definite on `ℤ`.
* `PaperLib.UnitAddTorus.isPositiveDefiniteSub_mBartlettWeight`: multidimensional Bartlett lag
  weights are subtraction-positive-definite on `d → ℤ`.
* `PaperLib.UnitAddTorus.dirichletBoxIndicator`,
  `PaperLib.UnitAddTorus.not_isPositiveDefiniteSub_dirichletBoxIndicator`: unit rectangular boxcar
  lag indicator and failure of subtraction-positive-definiteness for `[Nonempty d]`.
* `PaperLib.UnitAddTorus.bartlettSpectralEstimator`, `PaperLib.UnitAddTorus.dirichletSpectralSum`:
  Bartlett–Fejér lag-window spectral density estimator and untapered rectangular Dirichlet spectral
  sum.
* `PaperLib.UnitAddTorus.isPositiveDefiniteSub_mBartlettWeight_mul`,
  `PaperLib.UnitAddTorus.bartlettSpectralEstimator_nonneg`,
  `PaperLib.UnitAddTorus.exists_dirichletSpectralSum_lt_zero`: Bochner–Bartlett spectral positivity
  vs. Dirichlet negativity.
* `PaperLib.UnitAddTorus.mPeriodogram`, `PaperLib.UnitAddTorus.mSampleAutocov`,
  `PaperLib.UnitAddTorus.ofReal_mPeriodogram_eq_sum_mSampleAutocov`,
  `PaperLib.UnitAddTorus.isPositiveDefiniteSub_mSampleAutocov`: multidimensional periodogram,
  empirical autocovariance, periodogram–correlogram expansion, and empirical positive-definiteness.
* `PaperLib.UnitAddTorus.integrable_mSampleAutocov`,
  `PaperLib.UnitAddTorus.integral_mSampleAutocov`, `PaperLib.UnitAddTorus.integrable_mPeriodogram`,
  `PaperLib.UnitAddTorus.integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator`,
  `PaperLib.UnitAddTorus.bartlettSpectralEstimator_eq_mFejerConv`,
  `PaperLib.UnitAddTorus.integral_ofReal_mPeriodogram_eq_mFejerConv`: Bartlett expectation formula
  and Fejér–Cesàro spectral convolution representation of the expected periodogram.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal Finset Topology

/-! ### Internal integral-positivity helper -/

private lemma isPositiveDefiniteSub_of_integral_nonneg {G α : Type*} [AddCommGroup G]
    [MeasurableSpace α] (μ : Measure α) {g : α → ℝ} (hg_int : Integrable g μ)
    (hg_nonneg : ∀ x, 0 ≤ g x) {χ : G → α → ℂ}
    (hχ_meas : ∀ k, AEStronglyMeasurable (χ k) μ)
    (hχ_bdd : ∀ k x, ‖χ k x‖ ≤ 1)
    (hχ_sub : ∀ a b x, χ (a - b) x = χ a x * conj (χ b x))
    {F : G → ℂ} (hF : ∀ k, F k = ∫ x, χ k x * (g x : ℂ) ∂μ) :
    TauCeti.IsPositiveDefiniteSub F := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hint_term (r s : Fin n) :
      Integrable (fun x ↦ c r * conj (c s) * (χ (v r - v s) x * (g x : ℂ))) μ := by
    have hgi : Integrable (fun x ↦ (g x : ℂ)) μ := Complex.ofRealCLM.integrable_comp hg_int
    have hmul : Integrable (fun x ↦ χ (v r - v s) x * (g x : ℂ)) μ :=
      hgi.bdd_mul (hχ_meas (v r - v s)) (Eventually.of_forall (hχ_bdd (v r - v s)))
    exact hmul.const_mul (c r * conj (c s))
  have hsum_eq : (∑ r : Fin n, ∑ s : Fin n, c r * conj (c s) * F (v r - v s)) =
      ∫ x, (∑ r : Fin n, ∑ s : Fin n,
        c r * conj (c s) * (χ (v r - v s) x * (g x : ℂ))) ∂μ := by
    simp_rw [hF, ← integral_const_mul]
    have hinner (r : Fin n) :
        (∑ s : Fin n, ∫ x, c r * conj (c s) * (χ (v r - v s) x * (g x : ℂ)) ∂μ) =
          ∫ x, (∑ s : Fin n, c r * conj (c s) * (χ (v r - v s) x * (g x : ℂ))) ∂μ :=
      (integral_finsetSum Finset.univ fun s _ ↦ hint_term r s).symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint_term r s).symm
  have hpt (x : α) :
      (∑ r : Fin n, ∑ s : Fin n, c r * conj (c s) * (χ (v r - v s) x * (g x : ℂ))) =
        ((g x * ‖∑ r : Fin n, c r * χ (v r) x‖ ^ 2 : ℝ) : ℂ) := by
    set S : ℂ := ∑ r : Fin n, c r * χ (v r) x
    have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * conj S := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rw [Complex.ofReal_mul, hnorm]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, hχ_sub (v r) (v s) x]
    ring
  rw [hsum_eq]
  simp_rw [hpt]
  have hint_real : Integrable (fun x ↦ g x * ‖∑ r : Fin n, c r * χ (v r) x‖ ^ 2) μ := by
    have h := integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint_term r s
    refine (Complex.reCLM.integrable_comp h).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.reCLM_apply, hpt x, Complex.ofReal_re]
  rw [show (∫ x, ((g x * ‖∑ r : Fin n, c r * χ (v r) x‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ x, g x * ‖∑ r : Fin n, c r * χ (v r) x‖ ^ 2 ∂μ : ℝ) : ℂ) from
    Complex.ofRealCLM.integral_comp_comm hint_real]
  rw [Complex.nonneg_iff]
  exact ⟨integral_nonneg fun x ↦ mul_nonneg (hg_nonneg x) (sq_nonneg _), rfl⟩

namespace PaperLib.AddCircle

/-- **Univariate Bartlett positive-definiteness**: for every bandwidth `N : ℕ`, the univariate
Bartlett lag weight `k ↦ (bartlettWeight N k : ℂ)` is subtraction-positive-definite on `ℤ`. -/
theorem isPositiveDefiniteSub_bartlettWeight (N : ℕ) :
    TauCeti.IsPositiveDefiniteSub (fun k : ℤ ↦ (bartlettWeight N k : ℂ)) := by
  refine isPositiveDefiniteSub_of_integral_nonneg AddCircle.haarAddCircle
    ((continuous_fejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fejerKernel_nonneg N)
    (fun k ↦ (AddCircle.fourier (-k)).continuous.aestronglyMeasurable)
    (fun k x ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe])
    (fun a b x ↦ ?_)
    (fun k ↦ ?_)
  · have hb : conj (AddCircle.fourier (-b) x) = AddCircle.fourier b x := by
      rw [AddCircle.fourier_neg, Complex.conj_conj]
    rw [hb, ← AddCircle.fourier_add]
    congr 2
    omega
  · rw [← fourierCoeff_fejerKernel N k, AddCircle.fourierCoeff]
    rfl

end PaperLib.AddCircle

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

section PositiveDefiniteAndTapering

variable {d : Type*} [Fintype d]

private lemma piFinset_eq_of_decidableEq {δ : d → Type*} (inst₁ inst₂ : DecidableEq d)
    (t : ∀ i, Finset (δ i)) :
    @Fintype.piFinset d inst₁ _ δ t = @Fintype.piFinset d inst₂ _ δ t := by
  ext k
  simp only [Fintype.mem_piFinset]

private lemma sub_mem_piFinset_Icc [DecidableEq d] (N : d → ℕ) {p : (d → ℕ) × (d → ℕ)}
    (hp : p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
      (Fintype.piFinset fun i ↦ Finset.range (N i))) :
    (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) ∈
      Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)) := by
  simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Icc] at hp ⊢
  exact fun i ↦ ⟨by have := hp.2 i; omega, by have := hp.1 i; omega⟩

private lemma sum_piFinset_Icc_neg [DecidableEq d] {M : Type*} [AddCommMonoid M] (N : d → ℕ)
    (g : (d → ℤ) → M) :
    ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)), g (-k) =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)), g k := by
  refine Finset.sum_nbij (fun k ↦ -k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hk ⊢
    intro i
    have hi := hk i
    omega
  · intro k₁ _ k₂ _ h
    exact neg_inj.mp h
  · intro k hk
    refine ⟨-k, ?_, neg_neg k⟩
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hk ⊢
    intro i
    have hi := hk i
    omega

private lemma prod_mul_mBartlettWeight_eq_card_diag [DecidableEq d] (N : d → ℕ) (k : d → ℤ) :
    (∏ i : d, (N i : ℝ)) * mBartlettWeight N k =
      (#{p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
            (Fintype.piFinset fun i ↦ Finset.range (N i)) |
          (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k} : ℝ) := by
  rw [mBartlettWeight_def, ← Finset.prod_mul_distrib]
  simp_rw [AddCircle.mul_bartlettWeight_eq_card_diag]
  rw [← Nat.cast_prod]
  congr 1
  let s : d → Finset (ℕ × ℕ) := fun i ↦
    {q ∈ Finset.range (N i) ×ˢ Finset.range (N i) | (q.1 : ℤ) - q.2 = k i}
  rw [show (∏ i : d, #(s i)) = #(Fintype.piFinset s) from (Fintype.card_piFinset s).symm]
  refine Finset.card_bij (fun f _ ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ?_ ?_ ?_
  · intro f hf
    simp only [s, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hf
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨fun i ↦ (hf i).1.1, fun i ↦ (hf i).1.2⟩, funext fun i ↦ (hf i).2⟩
  · intro f₁ _ f₂ _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    ext i
    exacts [congr_fun h₁ i, congr_fun h₂ i]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    refine ⟨fun i ↦ (p.1 i, p.2 i), ?_, Prod.ext rfl rfl⟩
    simp only [s, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact fun i ↦ ⟨⟨hp.1.1 i, hp.1.2 i⟩, congr_fun hp.2 i⟩

private lemma mBartlettWeight_eq_inv_prod_mul_card_diag [DecidableEq d] (N : d → ℕ) (k : d → ℤ) :
    mBartlettWeight N k =
      (∏ i : d, (N i : ℝ))⁻¹ *
        (#{p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
              (Fintype.piFinset fun i ↦ Finset.range (N i)) |
            (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k} : ℝ) := by
  by_cases hzero : ∃ i : d, N i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hw : mBartlettWeight N k = 0 :=
      mBartlettWeight_eq_zero_of_exists_le ⟨i₀, by omega⟩
    have hp : (∏ i : d, (N i : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hw, hp, inv_zero, zero_mul]
  · push Not at hzero
    have hprod_ne : (∏ i : d, (N i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hzero i)
    rw [← prod_mul_mBartlettWeight_eq_card_diag, inv_mul_cancel_left₀ hprod_ne]

/-! ### 1. Subtraction-positive-definiteness of Bartlett lag weights vs. boxcar truncation -/

/-- **Multidimensional Bartlett positive-definiteness**: for every finite index type `d` and
bandwidth tuple `N : d → ℕ`, the multidimensional Bartlett lag weight
`k ↦ (mBartlettWeight N k : ℂ)` is subtraction-positive-definite on `d → ℤ`. -/
theorem isPositiveDefiniteSub_mBartlettWeight (N : d → ℕ) :
    TauCeti.IsPositiveDefiniteSub (fun k : d → ℤ ↦ (mBartlettWeight N k : ℂ)) := by
  have h : (fun k : d → ℤ ↦ (mBartlettWeight N k : ℂ)) =
      fun k : d → ℤ ↦ ∏ i : d, (AddCircle.bartlettWeight (N i) (k i) : ℂ) := by
    ext k
    rw [mBartlettWeight_def, Complex.ofReal_prod]
  rw [h]
  exact TauCeti.IsPositiveDefiniteSub.prod fun i _ ↦
    (AddCircle.isPositiveDefiniteSub_bartlettWeight (N i)).comp_addMonoidHom
      (Pi.evalAddMonoidHom (fun _ : d ↦ ℤ) i)

/-- Unit rectangular **Dirichlet boxcar indicator** on `d → ℤ`, taking value `1` on the hypercube
`{k : ∀ i, |k i| ≤ 1}` and `0` outside. -/
def dirichletBoxIndicator (k : d → ℤ) : ℝ :=
  if ∀ i : d, (k i).natAbs ≤ 1 then 1 else 0

/-- Definitional unfolding of `PaperLib.UnitAddTorus.dirichletBoxIndicator`. -/
theorem dirichletBoxIndicator_def (k : d → ℤ) :
    dirichletBoxIndicator k = if ∀ i : d, (k i).natAbs ≤ 1 then 1 else 0 := by
  rfl

/-- At the zero lag `0`, the unit rectangular Dirichlet boxcar indicator equals `1`. -/
@[simp, grind =]
theorem dirichletBoxIndicator_zero : dirichletBoxIndicator (0 : d → ℤ) = 1 := by
  simp [dirichletBoxIndicator]

/-- The unit rectangular Dirichlet boxcar indicator is even in the multi-index lag `k`. -/
@[simp, grind =]
theorem dirichletBoxIndicator_neg (k : d → ℤ) :
    dirichletBoxIndicator (-k) = dirichletBoxIndicator k := by
  simp [dirichletBoxIndicator]

/-- `dirichletBoxIndicator k = 1` whenever every coordinate lag satisfies `|k i| ≤ 1`. -/
theorem dirichletBoxIndicator_of_forall_le {k : d → ℤ} (hk : ∀ i : d, (k i).natAbs ≤ 1) :
    dirichletBoxIndicator k = 1 := by
  simp [dirichletBoxIndicator, hk]

/-- `dirichletBoxIndicator k = 0` whenever some coordinate lag satisfies `1 < |k i|`. -/
theorem dirichletBoxIndicator_of_exists_gt {k : d → ℤ} (hk : ∃ i : d, 1 < (k i).natAbs) :
    dirichletBoxIndicator k = 0 := by
  obtain ⟨i, hi⟩ := hk
  have hnot : ¬ ∀ j : d, (k j).natAbs ≤ 1 := fun hall ↦ Nat.not_lt.mpr (hall i) hi
  simp [dirichletBoxIndicator, hnot]

/-- `dirichletBoxIndicator` is everywhere nonnegative. -/
theorem dirichletBoxIndicator_nonneg (k : d → ℤ) : 0 ≤ dirichletBoxIndicator k := by
  by_cases h : ∀ i : d, (k i).natAbs ≤ 1 <;> simp [dirichletBoxIndicator, h]

/-- `dirichletBoxIndicator` is bounded above by `1`. -/
theorem dirichletBoxIndicator_le_one (k : d → ℤ) : dirichletBoxIndicator k ≤ 1 := by
  by_cases h : ∀ i : d, (k i).natAbs ≤ 1 <;> simp [dirichletBoxIndicator, h]

/-- **Failure of positive-definiteness for rectangular boxcar truncation**: whenever the finite
index type `d` is nonempty, the unit Dirichlet boxcar indicator `dirichletBoxIndicator` is *not*
subtraction-positive-definite on `d → ℤ`. -/
theorem not_isPositiveDefiniteSub_dirichletBoxIndicator [Nonempty d] :
    ¬ TauCeti.IsPositiveDefiniteSub (fun k : d → ℤ ↦ (dirichletBoxIndicator k : ℂ)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  intro hpd
  let e : d → ℤ := Pi.single i₀ 1
  have he : dirichletBoxIndicator e = 1 := by
    apply dirichletBoxIndicator_of_forall_le
    intro i
    by_cases hi : i = i₀ <;> simp [e, hi]
  have h2e : dirichletBoxIndicator (e + e) = 0 :=
    dirichletBoxIndicator_of_exists_gt ⟨i₀, by simp [e]⟩
  let c : Fin 3 → ℂ := fun | 0 => 1 | 1 => -1 | 2 => 1
  let v : Fin 3 → d → ℤ := fun | 0 => 0 | 1 => e | 2 => e + e
  have hform := TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hpd 3 c v
  have hval : (∑ r : Fin 3, ∑ s : Fin 3,
      c r * conj (c s) * (dirichletBoxIndicator (v r - v s) : ℂ)) = -1 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    dsimp only [c, v]
    simp only [sub_self, zero_sub, sub_zero, sub_add_cancel_left, add_sub_cancel_right,
      dirichletBoxIndicator_zero, dirichletBoxIndicator_neg, he, h2e]
    norm_num
  rw [hval] at hform
  have hre := (Complex.nonneg_iff.mp hform).1
  norm_num at hre

/-- Domain-authentic two-dimensional positive witness for `TauCeti.IsPositiveDefiniteSub` on
`PaperLib.UnitAddTorus.mBartlettWeight`. -/
theorem isPositiveDefiniteSub_mBartlettWeight_fin_two :
    TauCeti.IsPositiveDefiniteSub (fun k : Fin 2 → ℤ ↦ (mBartlettWeight (fun _ ↦ 2) k : ℂ)) :=
  isPositiveDefiniteSub_mBartlettWeight _

/-- Domain-authentic two-dimensional negative witness for `TauCeti.IsPositiveDefiniteSub` on
`PaperLib.UnitAddTorus.dirichletBoxIndicator`. -/
theorem not_isPositiveDefiniteSub_dirichletBoxIndicator_fin_two :
    ¬ TauCeti.IsPositiveDefiniteSub (fun k : Fin 2 → ℤ ↦ (dirichletBoxIndicator k : ℂ)) :=
  not_isPositiveDefiniteSub_dirichletBoxIndicator

/-! ### 2. Bartlett–Fejér lag-window spectral estimator & Bochner–Bartlett positivity -/

/-- **Multidimensional Bartlett–Fejér lag-window spectral density estimator** on `UnitAddTorus d`
at bandwidth tuple `N : d → ℕ` for an autocovariance sequence `γ : (d → ℤ) → ℂ`, summing
`mBartlettWeight N k * γ k * mFourier (-k) x` over `∏ i, [-N i, N i]`. -/
def bartlettSpectralEstimator (N : d → ℕ) (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℂ := by
  classical
  exact ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
    (mBartlettWeight N k : ℂ) * γ k * mFourier (-k) x

/-- Definitional unfolding of `PaperLib.UnitAddTorus.bartlettSpectralEstimator` for any
`[DecidableEq d]`. -/
theorem bartlettSpectralEstimator_def [DecidableEq d] (N : d → ℕ) (γ : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    bartlettSpectralEstimator N γ x =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
        (mBartlettWeight N k : ℂ) * γ k * mFourier (-k) x :=
  congrArg (∑ k ∈ ·, (mBartlettWeight N k : ℂ) * γ k * mFourier (-k) x)
    (piFinset_eq_of_decidableEq _ _ _)

/-- The Bartlett spectral estimator vanishes identically for the zero autocovariance sequence. -/
@[simp, grind =]
theorem bartlettSpectralEstimator_zero_right (N : d → ℕ) (x : UnitAddTorus d) :
    bartlettSpectralEstimator N 0 x = 0 := by
  classical
  rw [bartlettSpectralEstimator_def]
  simp

/-- `bartlettSpectralEstimator N γ x` vanishes whenever at least one coordinate bandwidth `N i` is
zero. -/
theorem bartlettSpectralEstimator_eq_zero_of_exists_zero {N : d → ℕ} (h : ∃ i, N i = 0)
    (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) : bartlettSpectralEstimator N γ x = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  rw [bartlettSpectralEstimator_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hw : mBartlettWeight N k = 0 :=
    mBartlettWeight_eq_zero_of_exists_le ⟨i₀, by omega⟩
  simp [hw]

/-- At zero bandwidth tuple `0 : d → ℕ` on a nonempty index type `d`, `bartlettSpectralEstimator`
vanishes identically. -/
@[simp, grind =]
theorem bartlettSpectralEstimator_zero_left [Nonempty d] (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    bartlettSpectralEstimator 0 γ x = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  exact bartlettSpectralEstimator_eq_zero_of_exists_zero ⟨i₀, rfl⟩ γ x

/-- For the constant unit autocovariance sequence `fun _ ↦ 1`, `bartlettSpectralEstimator N`
reduces to `mFejerKernel N`. -/
@[simp, grind =]
theorem bartlettSpectralEstimator_const_one (N : d → ℕ) (x : UnitAddTorus d) :
    bartlettSpectralEstimator N (fun _ ↦ 1) x = mFejerKernel N x := by
  classical
  rw [bartlettSpectralEstimator_def, ofReal_mFejerKernel_eq_sum_mBartlettWeight,
    ← sum_piFinset_Icc_neg N (fun k ↦ (mBartlettWeight N k : ℂ) * mFourier k x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mBartlettWeight_neg]

/-- `bartlettSpectralEstimator N γ` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_bartlettSpectralEstimator (N : d → ℕ) (γ : (d → ℤ) → ℂ) :
    Continuous (bartlettSpectralEstimator N γ) := by
  classical
  rw [show bartlettSpectralEstimator N γ = _ from funext (bartlettSpectralEstimator_def N γ)]
  fun_prop

/-- **Untapered rectangular Dirichlet spectral sum** of `γ : (d → ℤ) → ℂ` at bandwidth tuple
`N : d → ℕ` on `UnitAddTorus d`, summing `γ k * mFourier (-k) x` over `∏ i, [-N i, N i]`. -/
def dirichletSpectralSum (N : d → ℕ) (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℂ := by
  classical
  exact ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
    γ k * mFourier (-k) x

/-- Definitional unfolding of `PaperLib.UnitAddTorus.dirichletSpectralSum` for any `[DecidableEq
d]`. -/
theorem dirichletSpectralSum_def [DecidableEq d] (N : d → ℕ) (γ : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    dirichletSpectralSum N γ x =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
        γ k * mFourier (-k) x :=
  congrArg (∑ k ∈ ·, γ k * mFourier (-k) x) (piFinset_eq_of_decidableEq _ _ _)

/-- The untapered Dirichlet spectral sum vanishes identically for the zero sequence. -/
@[simp, grind =]
theorem dirichletSpectralSum_zero_right (N : d → ℕ) (x : UnitAddTorus d) :
    dirichletSpectralSum N 0 x = 0 := by
  classical
  rw [dirichletSpectralSum_def]
  simp

/-- At zero bandwidth tuple `0 : d → ℕ`, `dirichletSpectralSum 0 γ x = γ 0`. -/
@[simp, grind =]
theorem dirichletSpectralSum_zero_left (γ : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    dirichletSpectralSum 0 γ x = γ 0 := by
  classical
  rw [dirichletSpectralSum_def]
  have hbox : (Fintype.piFinset fun i : d ↦ Finset.Icc (-(((0 : d → ℕ) i) : ℤ)) ((0 : d → ℕ) i)) =
      {0} := by
    ext k
    simp [funext_iff]
  rw [hbox, Finset.sum_singleton, neg_zero, mFourier_zero, one_apply, mul_one]

/-- For the constant unit sequence `fun _ ↦ 1`, `dirichletSpectralSum N` reduces to
`mDirichletKernel N`. -/
@[simp, grind =]
theorem dirichletSpectralSum_const_one (N : d → ℕ) (x : UnitAddTorus d) :
    dirichletSpectralSum N (fun _ ↦ 1) x = mDirichletKernel N x := by
  classical
  rw [dirichletSpectralSum_def, ofReal_mDirichletKernel_eq_sum_mFourier,
    ← sum_piFinset_Icc_neg N (fun k ↦ mFourier k x)]
  simp

/-- `dirichletSpectralSum N γ` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_dirichletSpectralSum (N : d → ℕ) (γ : (d → ℤ) → ℂ) :
    Continuous (dirichletSpectralSum N γ) := by
  classical
  rw [show dirichletSpectralSum N γ = _ from funext (dirichletSpectralSum_def N γ)]
  fun_prop

/-- **Schur-product positive-definiteness of Bartlett-tapered autocovariances**: for every
bandwidth tuple `N : d → ℕ` and subtraction-positive-definite sequence `γ : (d → ℤ) → ℂ`, the
tapered sequence `k ↦ mBartlettWeight N k * γ k` is subtraction-positive-definite on `d → ℤ`. -/
theorem isPositiveDefiniteSub_mBartlettWeight_mul (N : d → ℕ) {γ : (d → ℤ) → ℂ}
    (hγ : TauCeti.IsPositiveDefiniteSub γ) :
    TauCeti.IsPositiveDefiniteSub (fun k : d → ℤ ↦ (mBartlettWeight N k : ℂ) * γ k) :=
  (isPositiveDefiniteSub_mBartlettWeight N).mul hγ

/-- **Bochner–Bartlett spectral positivity**: for every bandwidth tuple `N : d → ℕ`, every
subtraction-positive-definite autocovariance sequence `γ : (d → ℤ) → ℂ`, and every frequency
`x : UnitAddTorus d`, `bartlettSpectralEstimator N γ x` is real and nonnegative (`0 ≤ z` in
`ComplexOrder`). -/
theorem bartlettSpectralEstimator_nonneg (N : d → ℕ) {γ : (d → ℤ) → ℂ}
    (hγ : TauCeti.IsPositiveDefiniteSub γ) (x : UnitAddTorus d) :
    0 ≤ bartlettSpectralEstimator N γ x := by
  classical
  set grid : Finset (d → ℕ) := Fintype.piFinset fun i ↦ Finset.range (N i)
  set box : Finset (d → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)
  have hmaps : ∀ p ∈ grid ×ˢ grid, (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) ∈ box :=
    fun _ hp ↦ sub_mem_piFinset_Icc N hp
  have hrew : bartlettSpectralEstimator N γ x =
      (((∏ i : d, (N i : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ a ∈ grid, ∑ b ∈ grid,
          mFourier (-(fun i ↦ (a i : ℤ))) x *
            conj (mFourier (-(fun i ↦ (b i : ℤ))) x) *
            γ ((fun i ↦ (a i : ℤ)) - (fun i ↦ (b i : ℤ))) := by
    rw [bartlettSpectralEstimator_def, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mBartlettWeight_eq_inv_prod_mul_card_diag, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_assoc, mul_assoc]
    congr 1
    trans ∑ _p ∈ {p ∈ grid ×ˢ grid | (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k},
        γ k * mFourier (-k) x
    · simp [grid]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpk : (fun i ↦ (p.1 i : ℤ)) - (fun i ↦ (p.2 i : ℤ)) = k := (Finset.mem_filter.mp hp).2
      rw [← hpk, mFourier_neg (n := fun i ↦ (p.2 i : ℤ)), Complex.conj_conj, ← mFourier_add]
      have hneg : -(fun i ↦ (p.1 i : ℤ)) + (fun i ↦ (p.2 i : ℤ)) =
          -((fun i ↦ (p.1 i : ℤ)) - (fun i ↦ (p.2 i : ℤ))) := by
        ext i
        simp [sub_eq_add_neg, add_comm]
      rw [hneg]
      ring
  rw [hrew]
  have hsum_nonneg : 0 ≤ ∑ a ∈ grid, ∑ b ∈ grid,
      mFourier (-(fun i ↦ (a i : ℤ))) x *
        conj (mFourier (-(fun i ↦ (b i : ℤ))) x) *
        γ ((fun i ↦ (a i : ℤ)) - (fun i ↦ (b i : ℤ))) := by
    let term : (d → ℕ) → (d → ℕ) → ℂ := fun a b ↦
      mFourier (-(fun i ↦ (a i : ℤ))) x *
        conj (mFourier (-(fun i ↦ (b i : ℤ))) x) *
        γ ((fun i ↦ (a i : ℤ)) - (fun i ↦ (b i : ℤ)))
    have hsub : 0 ≤ ∑ a : grid, ∑ b : grid, term a.val b.val :=
      hγ.sum_nonneg
        (fun a : grid ↦ mFourier (-(fun i ↦ (a.val i : ℤ))) x)
        (fun a : grid ↦ (fun i ↦ (a.val i : ℤ)))
    have hinner (a : grid) : (∑ b : grid, term a.val b.val) = ∑ b ∈ grid, term a.val b := by
      rw [Finset.univ_eq_attach]
      exact grid.sum_attach (fun b ↦ term a.val b)
    simp_rw [hinner] at hsub
    rw [Finset.univ_eq_attach, grid.sum_attach (fun a ↦ ∑ b ∈ grid, term a b)] at hsub
    exact hsub
  have hinv_nonneg : (0 : ℝ) ≤ (∏ i : d, (N i : ℝ))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (N i))
  rw [Complex.nonneg_iff] at hsum_nonneg ⊢
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg hinv_nonneg hsum_nonneg.1
  · rw [Complex.im_ofReal_mul, ← hsum_nonneg.2, mul_zero]

/-- For subtraction-positive-definite `γ`, `bartlettSpectralEstimator N γ x` has zero imaginary
part. -/
theorem bartlettSpectralEstimator_im_eq_zero (N : d → ℕ) {γ : (d → ℤ) → ℂ}
    (hγ : TauCeti.IsPositiveDefiniteSub γ) (x : UnitAddTorus d) :
    (bartlettSpectralEstimator N γ x).im = 0 :=
  ((Complex.nonneg_iff.mp (bartlettSpectralEstimator_nonneg N hγ x)).2).symm

/-- For subtraction-positive-definite `γ`, `bartlettSpectralEstimator N γ x` has nonnegative real
part. -/
theorem bartlettSpectralEstimator_re_nonneg (N : d → ℕ) {γ : (d → ℤ) → ℂ}
    (hγ : TauCeti.IsPositiveDefiniteSub γ) (x : UnitAddTorus d) :
    0 ≤ (bartlettSpectralEstimator N γ x).re :=
  (Complex.nonneg_iff.mp (bartlettSpectralEstimator_nonneg N hγ x)).1

/-- **Sign-indefiniteness of the untapered Dirichlet spectral sum**: whenever the finite index type
`d` is nonempty, there exist a subtraction-positive-definite covariance sequence `γ : (d → ℤ) → ℂ`,
positive bandwidths `N : d → ℕ` (`∀ i, 0 < N i`), and a frequency `x : UnitAddTorus d` such that
`dirichletSpectralSum N γ x` is real and strictly negative. -/
theorem exists_dirichletSpectralSum_lt_zero [Nonempty d] :
    ∃ (γ : (d → ℤ) → ℂ) (N : d → ℕ) (x : UnitAddTorus d),
      TauCeti.IsPositiveDefiniteSub γ ∧ (∀ i, 0 < N i) ∧
        (dirichletSpectralSum N γ x).im = 0 ∧ (dirichletSpectralSum N γ x).re < 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let x : UnitAddTorus d := Function.update 0 i₀ ((1 / 2 : ℝ) : UnitAddCircle)
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, x, TauCeti.isPositiveDefiniteSub_const zero_le_one,
    fun _ ↦ Nat.zero_lt_one, ?_, ?_⟩
  · rw [dirichletSpectralSum_const_one, Complex.ofReal_im]
  · rw [dirichletSpectralSum_const_one, Complex.ofReal_re, mDirichletKernel_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : AddCircle.dirichletKernel 1 (x i₀) = -1 := by
      have hx₀ : x i₀ = ((1 / 2 : ℝ) : UnitAddCircle) :=
        Function.update_self i₀ ((1 / 2 : ℝ) : UnitAddCircle) (0 : UnitAddTorus d)
      rw [hx₀, AddCircle.dirichletKernel_one_half]
    have hrest : ∏ j ∈ Finset.univ.erase i₀, AddCircle.dirichletKernel 1 (x j) =
        ∏ _j ∈ Finset.univ.erase i₀, (3 : ℝ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp only [x, Function.update_of_ne hj_ne, Pi.zero_apply,
        AddCircle.dirichletKernel_zero_right]
      norm_num
    rw [hi₀, hrest]
    have hpos : (0 : ℝ) < ∏ _j ∈ Finset.univ.erase i₀, (3 : ℝ) :=
      Finset.prod_pos fun _ _ ↦ by norm_num
    linarith

end PositiveDefiniteAndTapering

/-! ### 3. Multidimensional periodogram, empirical autocovariance & expected periodogram -/

section Periodogram

variable {d : Type*} [Fintype d]

/-- **Multidimensional periodogram** of a complex signal `X : (d → ℤ) → ℂ` observed on the finite
grid `∏ i, {0, …, N i - 1}` at frequency `x : UnitAddTorus d`, taking value `0` whenever at least
one coordinate bandwidth `N i` vanishes. -/
def mPeriodogram (N : d → ℕ) (X : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℝ := by
  classical
  exact (∏ i : d, (N i : ℝ))⁻¹ *
    ‖∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)),
      X (fun i ↦ (m i : ℤ)) * mFourier (-(fun i ↦ (m i : ℤ))) x‖ ^ 2

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mPeriodogram` for any `[DecidableEq d]`. -/
theorem mPeriodogram_def [DecidableEq d] (N : d → ℕ) (X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    mPeriodogram N X x =
      (∏ i : d, (N i : ℝ))⁻¹ *
        ‖∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)),
          X (fun i ↦ (m i : ℤ)) * mFourier (-(fun i ↦ (m i : ℤ))) x‖ ^ 2 := by
  rw [mPeriodogram, piFinset_eq_of_decidableEq _ ‹DecidableEq d›]

/-- The multidimensional periodogram vanishes identically for the zero signal. -/
@[simp, grind =]
theorem mPeriodogram_zero_right (N : d → ℕ) (x : UnitAddTorus d) :
    mPeriodogram N 0 x = 0 := by
  classical
  rw [mPeriodogram_def]
  simp

/-- `mPeriodogram N X x` vanishes whenever some coordinate bandwidth `N i` is zero. -/
theorem mPeriodogram_eq_zero_of_exists_zero {N : d → ℕ} (h : ∃ i, N i = 0) (X : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) : mPeriodogram N X x = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  rw [mPeriodogram_def, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), inv_zero,
    zero_mul]

/-- At zero bandwidth tuple `0 : d → ℕ` on a nonempty index type `d`, `mPeriodogram` vanishes
identically. -/
@[simp, grind =]
theorem mPeriodogram_zero_left [Nonempty d] (X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    mPeriodogram 0 X x = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  exact mPeriodogram_eq_zero_of_exists_zero ⟨i₀, rfl⟩ X x

/-- The multidimensional periodogram is everywhere nonnegative. -/
theorem mPeriodogram_nonneg (N : d → ℕ) (X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    0 ≤ mPeriodogram N X x := by
  classical
  rw [mPeriodogram_def]
  exact mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (N i)))
    (sq_nonneg _)

/-- `mPeriodogram N X` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_mPeriodogram (N : d → ℕ) (X : (d → ℤ) → ℂ) :
    Continuous (mPeriodogram N X) := by
  classical
  rw [show mPeriodogram N X = _ from funext (mPeriodogram_def N X)]
  fun_prop

/-- For the constant unit signal `X ≡ 1`, the multidimensional periodogram coincides with the
multidimensional Fejér kernel `mFejerKernel N`. -/
@[simp, grind =]
theorem mPeriodogram_const_one (N : d → ℕ) (x : UnitAddTorus d) :
    mPeriodogram N (fun _ ↦ 1) x = mFejerKernel N x := by
  classical
  rw [mPeriodogram_def, mFejerKernel_eq_inv_prod_mul_norm_sum_sq]
  congr 2
  have hconj : (∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)),
      (1 : ℂ) * mFourier (-(fun i ↦ (m i : ℤ))) x) =
      conj (∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)),
        mFourier (fun i ↦ (m i : ℤ)) x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_mul, mFourier_neg]
  rw [hconj, Complex.norm_conj]

/-- **Multidimensional empirical (sample) autocovariance** of `X : (d → ℤ) → ℂ` observed on
`∏ i, {0, …, N i - 1}` at lag `k : d → ℤ`, taking value `0` whenever some `N i = 0` or
`N i ≤ |k i|`. -/
def mSampleAutocov (N : d → ℕ) (X : (d → ℤ) → ℂ) (k : d → ℤ) : ℂ := by
  classical
  exact ((∏ i : d, (N i : ℝ))⁻¹ : ℂ) *
    ∑ p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
        (Fintype.piFinset fun i ↦ Finset.range (N i)) with
      (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k,
      X (fun i ↦ (p.1 i : ℤ)) * conj (X (fun i ↦ (p.2 i : ℤ)))

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mSampleAutocov` for any `[DecidableEq d]`. -/
theorem mSampleAutocov_def [DecidableEq d] (N : d → ℕ) (X : (d → ℤ) → ℂ) (k : d → ℤ) :
    mSampleAutocov N X k =
      ((∏ i : d, (N i : ℝ))⁻¹ : ℂ) *
        ∑ p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
            (Fintype.piFinset fun i ↦ Finset.range (N i)) with
          (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k,
          X (fun i ↦ (p.1 i : ℤ)) * conj (X (fun i ↦ (p.2 i : ℤ))) := by
  rw [mSampleAutocov, piFinset_eq_of_decidableEq _ ‹DecidableEq d›]

/-- The empirical autocovariance vanishes identically for the zero signal. -/
@[simp, grind =]
theorem mSampleAutocov_zero_right (N : d → ℕ) (k : d → ℤ) :
    mSampleAutocov N 0 k = 0 := by
  classical
  rw [mSampleAutocov_def]
  simp

/-- `mSampleAutocov N X k` vanishes whenever some coordinate bandwidth `N i` is zero. -/
theorem mSampleAutocov_eq_zero_of_exists_zero {N : d → ℕ} (h : ∃ i, N i = 0) (X : (d → ℤ) → ℂ)
    (k : d → ℤ) : mSampleAutocov N X k = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  rw [mSampleAutocov_def, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), inv_zero,
    zero_mul]

/-- At zero bandwidth tuple `0 : d → ℕ` on a nonempty index type `d`, `mSampleAutocov` vanishes
identically. -/
@[simp, grind =]
theorem mSampleAutocov_zero_left [Nonempty d] (X : (d → ℤ) → ℂ) (k : d → ℤ) :
    mSampleAutocov 0 X k = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  exact mSampleAutocov_eq_zero_of_exists_zero ⟨i₀, rfl⟩ X k

/-- `mSampleAutocov N X k` vanishes outside the open bandwidth box (`∃ i, N i ≤ |k i|`). -/
theorem mSampleAutocov_eq_zero_of_exists_le {N : d → ℕ} {k : d → ℤ} (h : ∃ i, N i ≤ (k i).natAbs)
    (X : (d → ℤ) → ℂ) : mSampleAutocov N X k = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  rw [mSampleAutocov_def]
  suffices hemp :
      {p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
            (Fintype.piFinset fun i ↦ Finset.range (N i)) |
        (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k} = ∅ by
    rw [hemp, Finset.sum_empty, mul_zero]
  rw [Finset.filter_eq_empty_iff]
  intro p hp heq
  simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hp
  have h₁ := hp.1 i₀
  have h₂ := hp.2 i₀
  have hdiff : (p.1 i₀ : ℤ) - (p.2 i₀ : ℤ) = k i₀ := congr_fun heq i₀
  omega

/-- Hermitian symmetry of the empirical autocovariance:
`mSampleAutocov N X (-k) = conj (mSampleAutocov N X k)`. -/
@[simp, grind =]
theorem mSampleAutocov_neg (N : d → ℕ) (X : (d → ℤ) → ℂ) (k : d → ℤ) :
    mSampleAutocov N X (-k) = conj (mSampleAutocov N X k) := by
  classical
  rw [mSampleAutocov_def, mSampleAutocov_def, map_mul, map_inv₀, map_prod, map_sum]
  simp only [Complex.conj_ofReal]
  congr 1
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, funext fun i ↦ ?_⟩
    have hi := congr_fun hp.2 i
    simp only [Pi.neg_apply] at hi
    omega
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, funext fun i ↦ ?_⟩
    have hi := congr_fun hp.2 i
    simp only [Prod.fst_swap, Prod.snd_swap, Pi.neg_apply]
    omega
  · intro p _
    simp [mul_comm]

/-- For the constant unit signal `X ≡ 1`, the empirical autocovariance equals the multidimensional
Bartlett lag weight `mBartlettWeight N`. -/
@[simp, grind =]
theorem mSampleAutocov_const_one (N : d → ℕ) (k : d → ℤ) :
    mSampleAutocov N (fun _ ↦ 1) k = mBartlettWeight N k := by
  classical
  rw [mSampleAutocov_def, mBartlettWeight_eq_inv_prod_mul_card_diag]
  push_cast
  simp

/-- **Empirical periodogram–correlogram identity**: the multidimensional periodogram is the
Fourier polynomial of the empirical autocovariance over `∏ i, [-N i, N i]`. -/
theorem ofReal_mPeriodogram_eq_sum_mSampleAutocov [DecidableEq d] (N : d → ℕ) (X : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    (mPeriodogram N X x : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
        mSampleAutocov N X k * mFourier (-k) x := by
  set grid : Finset (d → ℕ) := Fintype.piFinset fun i ↦ Finset.range (N i)
  set box : Finset (d → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)
  set S : ℂ := ∑ m ∈ grid, X (fun i ↦ (m i : ℤ)) * mFourier (-(fun i ↦ (m i : ℤ))) x
  have hmaps : ∀ p ∈ grid ×ˢ grid, (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) ∈ box :=
    fun _ hp ↦ sub_mem_piFinset_Icc N hp
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ grid ×ˢ grid,
        X (fun i ↦ (p.1 i : ℤ)) * conj (X (fun i ↦ (p.2 i : ℤ))) *
          mFourier (-(fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ))) x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [S, map_sum, map_mul, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmode : mFourier (-(fun i ↦ (p.1 i : ℤ))) x *
        conj (mFourier (-(fun i ↦ (p.2 i : ℤ))) x) =
        mFourier (-(fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ))) x := by
      rw [mFourier_neg (n := fun i ↦ (p.2 i : ℤ)), Complex.conj_conj, ← mFourier_add]
      congr 2
      ext i
      simp [sub_eq_add_neg]
      ring
    calc
      X (fun i ↦ (p.1 i : ℤ)) * mFourier (-(fun i ↦ (p.1 i : ℤ))) x *
          (conj (X (fun i ↦ (p.2 i : ℤ))) * conj (mFourier (-(fun i ↦ (p.2 i : ℤ))) x))
          = X (fun i ↦ (p.1 i : ℤ)) * conj (X (fun i ↦ (p.2 i : ℤ))) *
              (mFourier (-(fun i ↦ (p.1 i : ℤ))) x *
                conj (mFourier (-(fun i ↦ (p.2 i : ℤ))) x)) := by ring
      _ = X (fun i ↦ (p.1 i : ℤ)) * conj (X (fun i ↦ (p.2 i : ℤ))) *
            mFourier (-(fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ))) x := by rw [hmode]
  rw [mPeriodogram_def, Complex.ofReal_mul, hnorm, ← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mSampleAutocov_def, mul_assoc]
  congr 1
  · push_cast
    rfl
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]

/-- **Fourier coefficients of the multidimensional periodogram**: the `k`-th Fourier coefficient of
`mPeriodogram N X` equals `mSampleAutocov N X (-k)`. -/
theorem mFourierCoeff_ofReal_mPeriodogram (N : d → ℕ) (X : (d → ℤ) → ℂ) (k : d → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus d ↦ (mPeriodogram N X x : ℂ)) k =
      mSampleAutocov N X (-k) := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [ofReal_mPeriodogram_eq_sum_mSampleAutocov N X, smul_eq_mul, Finset.mul_sum]
  set box : Finset (d → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)
  rw [integral_finsetSum box (f := fun m z ↦
    mFourier (-k) z * (mSampleAutocov N X m * mFourier (-m) z)) fun m _ ↦
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  have hterm (m : d → ℤ) :
      ∫ x : UnitAddTorus d, mFourier (-k) x * (mSampleAutocov N X m * mFourier (-m) x) =
        mSampleAutocov N X m * if k = -m then 1 else 0 := by
    have hmul : (fun x : UnitAddTorus d ↦
          mFourier (-k) x * (mSampleAutocov N X m * mFourier (-m) x)) =
        fun x ↦ mSampleAutocov N X m * (mFourier (-k) x • mFourier (-m) x) := by
      ext x
      rw [smul_eq_mul]
      ring
    rw [hmul, integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  simp_rw [hterm]
  by_cases hk : -k ∈ box
  · rw [Finset.sum_eq_single (-k)]
    · simp
    · intro m _ hmk
      have hne : k ≠ -m := fun h ↦ hmk (by rw [h, neg_neg])
      simp [hne]
    · intro hk'
      exact absurd hk hk'
  · rw [Finset.sum_eq_zero]
    · have hex : ∃ i : d, N i ≤ ((-k) i).natAbs := by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk
        obtain ⟨i, hi⟩ := hk
        exact ⟨i, by omega⟩
      exact (mSampleAutocov_eq_zero_of_exists_le hex X).symm
    · intro m hm
      have hne : k ≠ -m := fun h ↦ hk (by simpa [h] using hm)
      simp [hne]

/-- **Empirical autocovariance positive-definiteness**: for every bandwidth tuple `N : d → ℕ` and
deterministic signal `X : (d → ℤ) → ℂ`, `mSampleAutocov N X` is subtraction-positive-definite on
`d → ℤ`. -/
theorem isPositiveDefiniteSub_mSampleAutocov (N : d → ℕ) (X : (d → ℤ) → ℂ) :
    TauCeti.IsPositiveDefiniteSub (mSampleAutocov N X) := by
  refine isPositiveDefiniteSub_of_integral_nonneg volume
    ((continuous_mPeriodogram N X).integrable_of_hasCompactSupport (.of_compactSpace _))
    (mPeriodogram_nonneg N X)
    (fun k ↦ (mFourier k).continuous.aestronglyMeasurable)
    (fun k x ↦ (norm_mFourier_apply k x).le)
    (fun a b x ↦ ?_)
    (fun k ↦ ?_)
  · rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
  · have h := (mFourierCoeff_ofReal_mPeriodogram N X (-k)).symm
    rw [neg_neg, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg] at h
    simpa only [smul_eq_mul] using h

end Periodogram

/-! ### 4. Expected periodogram & Fejér–Cesàro spectral convolution -/

private lemma mem_grid_bounds {ι : Type*} {N : ι → ℕ} {m : ι → ℕ}
    (hm : ∀ i, m i < N i) (i : ι) :
    0 ≤ (m i : ℤ) ∧ (m i : ℤ) < N i :=
  ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (hm i)⟩

section ExpectedPeriodogram

variable {d : Type*} [Fintype d]

/-- Under pairwise second-order integrability on the observation grid `∏ i, {0, …, N i - 1}`, the
empirical autocovariance `ω ↦ mSampleAutocov N (X · ω) k` is `P`-integrable at every lag `k`. -/
theorem integrable_mSampleAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : d → ℕ)
    {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (k : d → ℤ) :
    Integrable (fun ω ↦ mSampleAutocov N (fun m ↦ X m ω) k) P := by
  classical
  simp_rw [mSampleAutocov_def]
  refine (integrable_finsetSum _ fun p hp ↦ ?_).const_mul _
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hp
  exact hint _ _ (mem_grid_bounds hp.1.1) (mem_grid_bounds hp.1.2)

/-- **Bartlett expectation formula for the empirical autocovariance**: for a random field `X`
with covariance `∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b)` on `∏ i, {0, …, N i - 1}`, the expected
empirical autocovariance at lag `k` equals `(mBartlettWeight N k : ℂ) * γ k`. -/
theorem integral_mSampleAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : d → ℕ)
    {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (k : d → ℤ) :
    ∫ ω, mSampleAutocov N (fun m ↦ X m ω) k ∂P = (mBartlettWeight N k : ℂ) * γ k := by
  classical
  simp_rw [mSampleAutocov_def]
  rw [integral_const_mul, integral_finsetSum _ fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    exact hint _ _ (mem_grid_bounds hp.1.1) (mem_grid_bounds hp.1.2)]
  set diag := {p ∈ (Fintype.piFinset fun i ↦ Finset.range (N i)) ×ˢ
      (Fintype.piFinset fun i ↦ Finset.range (N i)) |
      (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) = k}
  have hsum : ∑ p ∈ diag, ∫ ω, X (fun i ↦ (p.1 i : ℤ)) ω * conj (X (fun i ↦ (p.2 i : ℤ)) ω) ∂P =
      (#diag : ℂ) * γ k := by
    trans ∑ _p ∈ diag, γ k
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [diag, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range] at hp
      rw [hcov _ _ (mem_grid_bounds hp.1.1) (mem_grid_bounds hp.1.2)]
      exact congrArg γ hp.2
    · simp
  rw [hsum, ← mul_assoc, mBartlettWeight_eq_inv_prod_mul_card_diag]
  push_cast
  rfl

/-- Under pairwise second-order integrability on `∏ i, {0, …, N i - 1}`, the periodogram
`ω ↦ mPeriodogram N (X · ω) x` is `P`-integrable at every frequency `x : UnitAddTorus d`. -/
theorem integrable_mPeriodogram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : d → ℕ)
    {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (x : UnitAddTorus d) :
    Integrable (fun ω ↦ mPeriodogram N (fun m ↦ X m ω) x) P := by
  classical
  have hcplx : Integrable (fun ω ↦ (mPeriodogram N (fun m ↦ X m ω) x : ℂ)) P := by
    simp_rw [ofReal_mPeriodogram_eq_sum_mSampleAutocov]
    exact integrable_finsetSum _ fun k _ ↦ (integrable_mSampleAutocov P N hint k).mul_const _
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hcplx

/-- **Bartlett expectation formula for the periodogram**: for a random field `X` with covariance
`∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b)` on `∏ i, {0, …, N i - 1}`, the expected periodogram at
frequency `x` equals the Bartlett–Fejér spectral estimator `bartlettSpectralEstimator N γ x`. -/
theorem integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (N : d → ℕ) {X : (d → ℤ) → Ω → ℂ}
    {γ : (d → ℤ) → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (x : UnitAddTorus d) :
    ∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P = bartlettSpectralEstimator N γ x := by
  classical
  simp_rw [ofReal_mPeriodogram_eq_sum_mSampleAutocov]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_mSampleAutocov P N hint k).mul_const _,
    bartlettSpectralEstimator_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, integral_mSampleAutocov P N hint hcov k]

/-- **Spectral convolution representation of the Bartlett–Fejér estimator**: if `γ` admits a
Haar-integrable spectral density `f : UnitAddTorus d → ℂ` via
`γ k = ∫ y, mFourier k y * f y`, then `bartlettSpectralEstimator N γ x = mFejerConv N f x` for
every bandwidth tuple `N : d → ℕ` and frequency `x : UnitAddTorus d`. -/
theorem bartlettSpectralEstimator_eq_mFejerConv (N : d → ℕ) {γ : (d → ℤ) → ℂ}
    {f : UnitAddTorus d → ℂ} (hf : Integrable f)
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y) (x : UnitAddTorus d) :
    bartlettSpectralEstimator N γ x = mFejerConv N f x := by
  classical
  rw [bartlettSpectralEstimator_def, mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff hf,
    ← sum_piFinset_Icc_neg N
      (fun k ↦ (mBartlettWeight N k : ℂ) * mFourierCoeff f k * mFourier k x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : γ k = mFourierCoeff f (-k) := by
    rw [hspec k, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg]
    rfl
  rw [mBartlettWeight_neg, hcoeff]

/-- **Expected periodogram equals Fejér–Cesàro spectral convolution**: if `X` is second-order
stationary on `∏ i, {0, …, N i - 1}` with covariance `γ` represented by a Haar-integrable spectral
density `f : UnitAddTorus d → ℂ` via `γ k = ∫ y, mFourier k y * f y`, then
`∫ ω, (mPeriodogram N (X · ω) x : ℂ) ∂P = mFejerConv N f x`. -/
theorem integral_ofReal_mPeriodogram_eq_mFejerConv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : d → ℕ) {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (hf : Integrable f) (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    (x : UnitAddTorus d) :
    ∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P = mFejerConv N f x :=
  (integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator P N hint hcov x).trans
    (bartlettSpectralEstimator_eq_mFejerConv N hf hspec x)

end ExpectedPeriodogram

end PaperLib.UnitAddTorus
