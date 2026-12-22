module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicSobolevTools
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Periodic 1D Free Schr\"odinger Group, Cubic NLS Nonlinearity, and Tame Sobolev Estimates

Pointwise complex conjugation `conjSobolev`, the unitary free Schr\"odinger group
`schrodingerGroup` on the periodic Sobolev scale $H^s(\mathbb{T}_L; \mathbb{C})$ ($L > 0$), the
focusing cubic NLS nonlinearity `cubicNLSRHS`, tame product and cubic Sobolev estimates for
$s \ge 1$, and the scalar 1D periodic Gagliardo--Nirenberg inequality on $H^1(\mathbb{T}_L;
\mathbb{C})$. All results are proved under standard Lean axioms.

## Main declarations

- **Complex conjugation**: `VortexFilament.conjSobolev`,
  `VortexFilament.toContinuousMap_conjSobolev`, `VortexFilament.conjSobolev_mul`.
- **Free Schr\"odinger group**: `VortexFilament.schrodingerGroup`,
  `VortexFilament.continuous_schrodingerGroup`,
  `VortexFilament.hasDerivAt_inclusion_schrodingerGroup`.
- **Focusing cubic nonlinearity and tame estimates**: `VortexFilament.cubicNLSRHS`,
  `VortexFilament.toContinuousMap_cubicNLSRHS`, `VortexFilament.norm_cubicNLSRHS_sub_le`,
  `VortexFilament.tame_norm_mul_le`, `VortexFilament.tame_norm_cubicNLSRHS_le`.
- **Scalar $L^2$/$L^4$ identities and 1D Gagliardo--Nirenberg**:
  `VortexFilament.intervalIntegral_norm_toContinuousMap_scalar_sq`,
  `VortexFilament.intervalIntegral_norm_toContinuousMap_scalar_pow_four`,
  `VortexFilament.norm_toContinuousMap_scalar_sq_le`.
-/

public section

namespace VortexFilament

open Complex Filter Real TauCeti TauCeti.CircleSobolev

open scoped DiscreteConvolution ENNReal Topology

/-! ### 1. Complex Conjugation on Periodic Scalar Sobolev Spaces -/

section ConjSobolev

private lemma memℓp_conjSobolev {s : ℝ} (u : CircleSobolev s ℂ) :
    Memℓp (fun n : ℤ ↦ weight s n • starRingEnd ℂ (u.coeff (-n))) 2 := by
  rw [memℓp_weight_smul_iff]
  have hsum := (hasSum_sq_weight_mul_norm_coeff u).summable
  have hneg := hsum.comp_injective neg_injective
  refine hneg.congr fun n ↦ ?_
  simp only [Function.comp_apply, weight_neg_right, Complex.norm_conj]

/-- Pointwise complex conjugation $u \mapsto \bar{u}$ on $H^s(\mathbb{T}_L; \mathbb{C})$, given in
Fourier modes by $(\bar{u})_n = \overline{u_{-n}}$. -/
noncomputable def conjSobolev {s : ℝ} (u : CircleSobolev s ℂ) : CircleSobolev s ℂ where
  coeff n := starRingEnd ℂ (u.coeff (-n))
  memℓp_weight_smul_coeff := memℓp_conjSobolev u

@[simp] theorem coeff_conjSobolev {s : ℝ} (u : CircleSobolev s ℂ) (n : ℤ) :
    (conjSobolev u).coeff n = starRingEnd ℂ (u.coeff (-n)) := by rfl

@[simp] theorem norm_conjSobolev {s : ℝ} (u : CircleSobolev s ℂ) :
    ‖conjSobolev u‖ = ‖u‖ := by
  have h1 := hasSum_norm_sq (conjSobolev u)
  have h2 := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_norm_sq u)
  have hsq : ‖conjSobolev u‖ ^ 2 = ‖u‖ ^ 2 := by
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    simp only [Function.comp_apply, Equiv.neg_apply, coeff_conjSobolev, weight_neg_right,
      Complex.norm_conj]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

@[simp] theorem conjSobolev_conjSobolev {s : ℝ} (u : CircleSobolev s ℂ) :
    conjSobolev (conjSobolev u) = u := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

@[simp] theorem conjSobolev_zero {s : ℝ} :
    conjSobolev (0 : CircleSobolev s ℂ) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

theorem conjSobolev_add {s : ℝ} (u v : CircleSobolev s ℂ) :
    conjSobolev (u + v) = conjSobolev u + conjSobolev v := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

theorem conjSobolev_neg {s : ℝ} (u : CircleSobolev s ℂ) :
    conjSobolev (-u) = -conjSobolev u := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

theorem conjSobolev_sub {s : ℝ} (u v : CircleSobolev s ℂ) :
    conjSobolev (u - v) = conjSobolev u - conjSobolev v := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

theorem conjSobolev_smul {s : ℝ} (c : ℂ) (u : CircleSobolev s ℂ) :
    conjSobolev (c • u) = (starRingEnd ℂ c) • conjSobolev u := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

theorem conjSobolev_inclusion {s t : ℝ} (h : t ≤ s) (u : CircleSobolev s ℂ) :
    conjSobolev (CircleSobolev.inclusion h u) = CircleSobolev.inclusion h (conjSobolev u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp

theorem isometry_conjSobolev {s : ℝ} : Isometry (conjSobolev (s := s)) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← conjSobolev_sub, norm_conjSobolev]

theorem continuous_conjSobolev {s : ℝ} : Continuous (conjSobolev (s := s)) :=
  isometry_conjSobolev.continuous

private lemma conj_fourier_mode {L : ℝ} (n : ℤ) (θ : AddCircle L) :
    starRingEnd ℂ (AddCircle.fourier n θ) = AddCircle.fourier (-n) θ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [AddCircle.fourier_coe_apply, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  congr 1; ring

theorem toContinuousMap_conjSobolev (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) (θ : AddCircle L) :
    toContinuousMap L hs (conjSobolev u) θ = starRingEnd ℂ (toContinuousMap L hs u θ) := by
  have hsum : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • u.coeff n)
      (toContinuousMap L hs u θ) := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply] using
      (hasSum_toContinuousMap L hs u).mapL (ContinuousMap.evalCLM ℂ θ)
  have hsum_c : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • (conjSobolev u).coeff n)
      (toContinuousMap L hs (conjSobolev u) θ) := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply] using
      (hasSum_toContinuousMap L hs (conjSobolev u)).mapL (ContinuousMap.evalCLM ℂ θ)
  have hconj := hsum.mapL Complex.conjCLE.toContinuousLinearMap
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hsum_c
  have heq : toContinuousMap L hs (conjSobolev u) θ =
      Complex.conjCLE (toContinuousMap L hs u θ) := by
    refine hneg.unique (hconj.congr_fun fun n ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Function.comp_apply,
      Equiv.neg_apply, smul_eq_mul, map_mul, conj_fourier_mode, coeff_conjSobolev, neg_neg]
  simpa [Complex.conjCLE_apply] using heq

theorem conjSobolev_mul {s : ℝ} [hs : Fact (1 / 2 < s)] (u v : CircleSobolev s ℂ) :
    conjSobolev (u * v) = conjSobolev u * conjSobolev v := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine toContinuousMap_injective 1 hs.out (ContinuousMap.ext fun θ ↦ ?_)
  rw [toContinuousMap_conjSobolev, toContinuousMap_mul, mul_apply, map_mul,
    toContinuousMap_mul, mul_apply, toContinuousMap_conjSobolev,
    toContinuousMap_conjSobolev]

end ConjSobolev

/-! ### 2. Unitary Free Schr\"odinger Group on $H^s(\mathbb{T}_L; \mathbb{C})$ -/

section SchrodingerGroup

private noncomputable def schrodingerPhase (L t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * ((2 * π * (n : ℝ) / L : ℝ) : ℂ) ^ 2)

private lemma norm_schrodingerPhase (L t : ℝ) (n : ℤ) :
    ‖schrodingerPhase L t n‖ = 1 := by
  unfold schrodingerPhase
  have harg : -Complex.I * (t : ℂ) * ((2 * π * (n : ℝ) / L : ℝ) : ℂ) ^ 2 =
      ((-(t * (2 * π * (n : ℝ) / L) ^ 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma schrodingerPhase_zero (L : ℝ) (n : ℤ) :
    schrodingerPhase L 0 n = 1 := by
  simp [schrodingerPhase]

private lemma schrodingerPhase_add (L t₁ t₂ : ℝ) (n : ℤ) :
    schrodingerPhase L (t₁ + t₂) n = schrodingerPhase L t₁ n * schrodingerPhase L t₂ n := by
  unfold schrodingerPhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma memℓp_schrodingerGroup (L t : ℝ) {s : ℝ} (u : CircleSobolev s ℂ) :
    Memℓp (fun n : ℤ ↦ weight s n • (schrodingerPhase L t n * u.coeff n)) 2 := by
  refine memℓp_of_forall_le (a := u) (C := 1) fun n ↦ ?_
  rw [norm_mul, norm_schrodingerPhase, one_mul, one_mul]

private noncomputable def schrodingerGroupRaw (L : ℝ) (s t : ℝ) (u : CircleSobolev s ℂ) :
    CircleSobolev s ℂ where
  coeff n := schrodingerPhase L t n * u.coeff n
  memℓp_weight_smul_coeff := memℓp_schrodingerGroup L t u

private lemma norm_schrodingerGroupRaw (L s t : ℝ) (u : CircleSobolev s ℂ) :
    ‖schrodingerGroupRaw L s t u‖ = ‖u‖ := by
  have h1 := hasSum_norm_sq (schrodingerGroupRaw L s t u)
  have h2 := hasSum_norm_sq u
  have hsq : ‖schrodingerGroupRaw L s t u‖ ^ 2 = ‖u‖ ^ 2 := by
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    change weight (2 * s) n * ‖schrodingerPhase L t n * u.coeff n‖ ^ 2 =
      weight (2 * s) n * ‖u.coeff n‖ ^ 2
    rw [norm_mul, norm_schrodingerPhase, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Free periodic Schr\"odinger unitary group $S(t) = \mathrm{e}^{\mathrm{i} t \partial_s^2}$ on
$H^s(\mathbb{T}_L; \mathbb{C})$, acting on Fourier mode $n$ by
$\exp(-\mathrm{i} t (2 \pi n / L)^2)$. -/
noncomputable def schrodingerGroup (L : ℝ) (s t : ℝ) :
    CircleSobolev s ℂ ≃ₗᵢ[ℂ] CircleSobolev s ℂ where
  toFun := schrodingerGroupRaw L s t
  invFun := schrodingerGroupRaw L s (-t)
  map_add' u v := CircleSobolev.ext (funext fun n ↦ by
    change schrodingerPhase L t n * (u.coeff n + v.coeff n) =
      schrodingerPhase L t n * u.coeff n + schrodingerPhase L t n * v.coeff n
    ring)
  map_smul' c u := CircleSobolev.ext (funext fun n ↦ by
    change schrodingerPhase L t n * (c * u.coeff n) = c * (schrodingerPhase L t n * u.coeff n)
    ring)
  left_inv u := CircleSobolev.ext (funext fun n ↦ by
    change schrodingerPhase L (-t) n * (schrodingerPhase L t n * u.coeff n) = u.coeff n
    rw [← mul_assoc, ← schrodingerPhase_add, neg_add_cancel, schrodingerPhase_zero, one_mul])
  right_inv u := CircleSobolev.ext (funext fun n ↦ by
    change schrodingerPhase L t n * (schrodingerPhase L (-t) n * u.coeff n) = u.coeff n
    rw [← mul_assoc, ← schrodingerPhase_add, add_neg_cancel, schrodingerPhase_zero, one_mul])
  norm_map' u := norm_schrodingerGroupRaw L s t u

@[simp] theorem coeff_schrodingerGroup (L : ℝ) (s t : ℝ)
    (u : CircleSobolev s ℂ) (n : ℤ) :
    (schrodingerGroup L s t u).coeff n =
      Complex.exp (-Complex.I * (t : ℂ) * ((2 * π * (n : ℝ) / L : ℝ) : ℂ) ^ 2) * u.coeff n := by
  rfl

@[simp] theorem schrodingerGroup_zero (L : ℝ) (s : ℝ) (u : CircleSobolev s ℂ) :
    schrodingerGroup L s 0 u = u := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp [coeff_schrodingerGroup]

theorem schrodingerGroup_add (L : ℝ) (s t₁ t₂ : ℝ) (u : CircleSobolev s ℂ) :
    schrodingerGroup L s (t₁ + t₂) u =
      schrodingerGroup L s t₁ (schrodingerGroup L s t₂ u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  change schrodingerPhase L (t₁ + t₂) n * u.coeff n =
    schrodingerPhase L t₁ n * (schrodingerPhase L t₂ n * u.coeff n)
  rw [schrodingerPhase_add, mul_assoc]

@[simp] theorem schrodingerGroup_symm (L : ℝ) (s t : ℝ) :
    (schrodingerGroup L s t).symm = schrodingerGroup L s (-t) := by
  ext u n
  rfl

theorem inclusion_schrodingerGroup (L : ℝ) {s t : ℝ} (h : t ≤ s) (τ : ℝ)
    (u : CircleSobolev s ℂ) :
    CircleSobolev.inclusion h (schrodingerGroup L s τ u) =
      schrodingerGroup L t τ (CircleSobolev.inclusion h u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp [coeff_schrodingerGroup]

theorem derivative_schrodingerGroup (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + 1 ≤ t) (τ : ℝ)
    (u : CircleSobolev t ℂ) :
    CircleSobolev.derivative L h (schrodingerGroup L t τ u) =
      schrodingerGroup L s τ (CircleSobolev.derivative L h u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_derivative, coeff_schrodingerGroup, smul_eq_mul]
  ring

theorem derivIter_schrodingerGroup (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (τ : ℝ) (u : CircleSobolev t ℂ) :
    derivIter L j h (schrodingerGroup L t τ u) =
      schrodingerGroup L s τ (derivIter L j h u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_derivIter, coeff_schrodingerGroup, smul_eq_mul]
  ring

theorem continuous_schrodingerGroup_apply (L : ℝ) (s : ℝ)
    (u : CircleSobolev s ℂ) :
    Continuous fun t : ℝ ↦ schrodingerGroup L s t u := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine tendsto_of_tendsto_coeff
    (bound := fun n ↦ 4 * (weight (2 * s) n * ‖u.coeff n‖ ^ 2))
    ((hasSum_norm_sq u).summable.mul_left 4)
    (fun n ↦ ?_) (Filter.Eventually.of_forall fun t n ↦ ?_)
  · simp only [coeff_schrodingerGroup]
    have hcont : Continuous fun τ : ℝ ↦
        Complex.exp (-Complex.I * (τ : ℂ) * ((2 * π * (n : ℝ) / L : ℝ) : ℂ) ^ 2) *
          u.coeff n := by
      fun_prop
    exact hcont.continuousAt.tendsto
  · have hws : weight s n ^ 2 = weight (2 * s) n := by rw [sq, ← weight_add, two_mul]
    have hdiff : ‖(schrodingerGroup L s t u).coeff n - (schrodingerGroup L s t₀ u).coeff n‖ ≤
        2 * ‖u.coeff n‖ := by
      change ‖schrodingerPhase L t n * u.coeff n - schrodingerPhase L t₀ n * u.coeff n‖ ≤ _
      calc ‖schrodingerPhase L t n * u.coeff n - schrodingerPhase L t₀ n * u.coeff n‖
          ≤ ‖schrodingerPhase L t n * u.coeff n‖ + ‖schrodingerPhase L t₀ n * u.coeff n‖ :=
            norm_sub_le _ _
        _ = ‖u.coeff n‖ + ‖u.coeff n‖ := by
            rw [norm_mul, norm_mul, norm_schrodingerPhase, norm_schrodingerPhase, one_mul]
        _ = 2 * ‖u.coeff n‖ := by ring
    calc (weight s n *
            ‖(schrodingerGroup L s t u).coeff n - (schrodingerGroup L s t₀ u).coeff n‖) ^ 2
        = weight (2 * s) n *
            ‖(schrodingerGroup L s t u).coeff n - (schrodingerGroup L s t₀ u).coeff n‖ ^ 2 := by
            rw [mul_pow, hws]
      _ ≤ weight (2 * s) n * (2 * ‖u.coeff n‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (weight_nonneg _ _)
      _ = 4 * (weight (2 * s) n * ‖u.coeff n‖ ^ 2) := by ring

/-- Joint continuity of $(t, u) \mapsto S(t) u$ on $\mathbb{R} \times H^s(\mathbb{T}_L;
\mathbb{C})$, deduced from strong continuity and the isometry property of $S(t)$. -/
theorem continuous_schrodingerGroup (L : ℝ) (s : ℝ) :
    Continuous fun p : ℝ × CircleSobolev s ℂ ↦ schrodingerGroup L s p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hstrong := Metric.continuousAt_iff.mp
    ((continuous_schrodingerGroup_apply L s u₀).continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hclose⟩ := hstrong
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), ?_⟩
  rintro ⟨t, u⟩ htu
  have ht : dist t t₀ < δ₁ :=
    (le_max_left (dist t t₀) (dist u u₀)).trans_lt (htu.trans_le (min_le_left _ _))
  have hu : dist u u₀ < ε / 2 :=
    (le_max_right (dist t t₀) (dist u u₀)).trans_lt (htu.trans_le (min_le_right _ _))
  calc dist (schrodingerGroup L s t u) (schrodingerGroup L s t₀ u₀)
      ≤ dist (schrodingerGroup L s t u) (schrodingerGroup L s t u₀) +
          dist (schrodingerGroup L s t u₀) (schrodingerGroup L s t₀ u₀) := dist_triangle _ _ _
    _ = dist u u₀ + dist (schrodingerGroup L s t u₀) (schrodingerGroup L s t₀ u₀) := by
          rw [(schrodingerGroup L s t).isometry.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hu (hclose ht)
    _ = ε := add_halves ε

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ∫ τ in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (τ : ℂ)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)))
      (f' := fun τ : ℝ ↦ Complex.I * Complex.exp (Complex.I * (τ : ℂ)))
      (a := 0) (b := θ)
      (fun τ _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I τ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I
        simpa [mul_comm] using hlin.cexp)
      ((by fun_prop : Continuous fun τ : ℝ ↦
        Complex.I * Complex.exp (Complex.I * (τ : ℂ))).intervalIntegrable
        (μ := MeasureTheory.volume) 0 θ)
    simpa [mul_zero, Complex.exp_zero] using hftc.symm
  rw [h1]
  have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) θ,
      ‖Complex.I * Complex.exp (Complex.I * (τ : ℂ))‖ ≤ 1 := fun τ _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) hbd
  simpa [sub_zero, one_mul] using hle

/-- Differentiability of the free Schr\"odinger group from $H^{s+2}$ into $H^s$:
$\frac{\mathrm{d}}{\mathrm{d} t} S(t) u = \mathrm{i} \partial_s^2 S(t) u$. -/
theorem hasDerivAt_inclusion_schrodingerGroup (L : ℝ) [hL : Fact (0 < L)] (s t : ℝ)
    (u : CircleSobolev (s + 2) ℂ) :
    HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
        (schrodingerGroup L (s + 2) τ u))
      (Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (schrodingerGroup L (s + 2) t u))
      t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hL0 : 0 < L := hL.out
  let C : ℝ := 4 * (2 * π / L) ^ 4
  have hbound : Summable fun n : ℤ ↦ C * (weight (2 * (s + 2)) n * ‖u.coeff n‖ ^ 2) :=
    (hasSum_norm_sq u).summable.mul_left C
  have hslope_coeff (τ : ℝ) (n : ℤ) :
      (slope (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
        (schrodingerGroup L (s + 2) τ u)) t τ).coeff n =
      slope (fun τ ↦ schrodingerPhase L τ n * u.coeff n) t τ := by
    rw [slope_def_module, slope_def_module,
      coeff_real_smul, coeff_sub, coeff_inclusion, coeff_inclusion]
    rfl
  refine tendsto_of_tendsto_coeff (bound := fun n ↦ C * (weight (2 * (s + 2)) n * ‖u.coeff n‖ ^ 2))
    hbound (fun n ↦ ?_) ?_
  · let ω : ℝ := 2 * π * (n : ℝ) / L
    have hd : HasDerivAt (fun τ : ℝ ↦ schrodingerPhase L τ n * u.coeff n)
        ((-Complex.I * (ω : ℂ) ^ 2) * (schrodingerPhase L t n * u.coeff n)) t := by
      have hlin : HasDerivAt
          (fun τ : ℝ ↦ -Complex.I * (τ : ℂ) * (ω : ℂ) ^ 2)
          (-Complex.I * (ω : ℂ) ^ 2) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.const_mul (-Complex.I)).mul_const ((ω : ℂ) ^ 2)
        simpa [mul_one, mul_assoc] using h2
      have hexp : HasDerivAt (fun τ : ℝ ↦ schrodingerPhase L τ n)
          ((-Complex.I * (ω : ℂ) ^ 2) * schrodingerPhase L t n) t := by
        simpa [schrodingerPhase, ω, mul_comm] using hlin.cexp
      simpa [mul_assoc] using hexp.mul_const (u.coeff n)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have htarget : (Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (schrodingerGroup L (s + 2) t u)).coeff n =
        (-Complex.I * (ω : ℂ) ^ 2) * (schrodingerPhase L t n * u.coeff n) := by
      change Complex.I * (((2 * π * Complex.I * (n : ℂ) / (L : ℂ)) ^ 2) *
          (schrodingerPhase L t n * u.coeff n)) = _
      have hI : ((2 * π * Complex.I * (n : ℂ) / (L : ℂ)) : ℂ) ^ 2 =
          -((2 * π * (n : ℝ) / L : ℝ) : ℂ) ^ 2 := by
        push_cast
        calc (2 * (π : ℂ) * Complex.I * (n : ℂ) / (L : ℂ)) ^ 2
            = Complex.I ^ 2 * (2 * (π : ℂ) * (n : ℂ) / (L : ℂ)) ^ 2 := by ring
          _ = -(2 * (π : ℂ) * (n : ℂ) / (L : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
      rw [hI]
      simp only [ω]; ring
    rw [htarget]
    exact hslope.congr fun τ ↦ (hslope_coeff τ n).symm
  · refine Filter.Eventually.of_forall fun τ n ↦ ?_
    let ω : ℝ := 2 * π * (n : ℝ) / L
    have htarget : (Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (schrodingerGroup L (s + 2) t u)).coeff n =
        (-Complex.I * (ω : ℂ) ^ 2) * (schrodingerPhase L t n * u.coeff n) := by
      change Complex.I * (((2 * π * Complex.I * (n : ℂ) / (L : ℂ)) ^ 2) *
          (schrodingerPhase L t n * u.coeff n)) = _
      have hI : ((2 * π * Complex.I * (n : ℂ) / (L : ℂ)) : ℂ) ^ 2 =
          -((2 * π * (n : ℝ) / L : ℝ) : ℂ) ^ 2 := by
        push_cast
        calc (2 * (π : ℂ) * Complex.I * (n : ℂ) / (L : ℂ)) ^ 2
            = Complex.I ^ 2 * (2 * (π : ℂ) * (n : ℂ) / (L : ℂ)) ^ 2 := by ring
          _ = -(2 * (π : ℂ) * (n : ℂ) / (L : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
      rw [hI]
      simp only [ω]; ring
    have htarget_norm : ‖(Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
        (schrodingerGroup L (s + 2) t u)).coeff n‖ = ω ^ 2 * ‖u.coeff n‖ := by
      rw [htarget, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_schrodingerPhase, one_mul]
    have hslope_norm : ‖(slope (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
        (schrodingerGroup L (s + 2) τ u)) t τ).coeff n‖ ≤ ω ^ 2 * ‖u.coeff n‖ := by
      rw [hslope_coeff]
      by_cases hτ : τ = t
      · subst hτ
        simp only [slope_same, norm_zero]
        positivity
      · rw [slope_def_module, ← sub_mul]
        have hdiff : schrodingerPhase L τ n - schrodingerPhase L t n =
            schrodingerPhase L t n *
              (Complex.exp (Complex.I * ((-(τ - t) * ω ^ 2 : ℝ) : ℂ)) - 1) := by
          have hadd : schrodingerPhase L τ n =
              schrodingerPhase L t n * Complex.exp (Complex.I * ((-(τ - t) * ω ^ 2 : ℝ) : ℂ)) := by
            unfold schrodingerPhase
            rw [← Complex.exp_add]
            congr 1; simp only [ω]; push_cast; ring
          rw [hadd]; ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, norm_mul, norm_mul,
          norm_schrodingerPhase, one_mul]
        have hexp := norm_exp_I_mul_sub_one_le (-(τ - t) * ω ^ 2)
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ω)] at hexp
        have hne : |τ - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hτ)
        calc |τ - t|⁻¹ * (‖Complex.exp (Complex.I * ((-(τ - t) * ω ^ 2 : ℝ) : ℂ)) - 1‖ *
                ‖u.coeff n‖)
            ≤ |τ - t|⁻¹ * (|τ - t| * ω ^ 2 * ‖u.coeff n‖) := by gcongr
          _ = ω ^ 2 * ‖u.coeff n‖ := by field_simp [hne]
    have hω_le : 4 * ω ^ 4 ≤ C * weight 4 n := by
      have habs : |(n : ℝ)| ≤ 1 + |(n : ℝ)| := by linarith
      have h1 : |ω| ≤ (2 * π / L) * (1 + |(n : ℝ)|) := by
        simp only [ω, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_pos hL0]
        calc 2 * π * |(n : ℝ)| / L = (2 * π / L) * |(n : ℝ)| := by ring
          _ ≤ (2 * π / L) * (1 + |(n : ℝ)|) :=
              mul_le_mul_of_nonneg_left habs (by positivity)
      have h4 : |ω| ^ 4 ≤ ((2 * π / L) * (1 + |(n : ℝ)|)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 4
      have hw4 : weight 4 n = (1 + |(n : ℝ)|) ^ (4 : ℕ) := by
        rw [weight_def]; norm_cast
      have hω4 : ω ^ 4 = |ω| ^ 4 := by
        calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
          _ = (|ω| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |ω| ^ 4 := by ring
      rw [hw4, hω4]
      calc 4 * |ω| ^ 4 ≤ 4 * ((2 * π / L) * (1 + |(n : ℝ)|)) ^ 4 := by gcongr
        _ = C * (1 + |(n : ℝ)|) ^ (4 : ℕ) := by simp only [C]; ring
    have hw_split : weight (2 * (s + 2)) n = weight (2 * s) n * weight 4 n := by
      rw [show (2 : ℝ) * (s + 2) = 2 * s + 4 by ring, weight_add]
    have hws_sq : weight s n ^ 2 = weight (2 * s) n := by
      rw [sq, ← weight_add, two_mul]
    have hws_nonneg : 0 ≤ weight (2 * s) n := weight_nonneg _ _
    have hdiff_norm : ‖(slope (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
        (schrodingerGroup L (s + 2) τ u)) t τ).coeff n -
        (Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
          (schrodingerGroup L (s + 2) t u)).coeff n‖ ≤ 2 * ω ^ 2 * ‖u.coeff n‖ := by
      calc _ ≤ ‖(slope (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
              (schrodingerGroup L (s + 2) τ u)) t τ).coeff n‖ +
            ‖(Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
              (schrodingerGroup L (s + 2) t u)).coeff n‖ := norm_sub_le _ _
        _ ≤ ω ^ 2 * ‖u.coeff n‖ + ω ^ 2 * ‖u.coeff n‖ := by rw [htarget_norm]; linarith
        _ = 2 * ω ^ 2 * ‖u.coeff n‖ := by ring
    calc (weight s n *
            ‖(slope (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
              (schrodingerGroup L (s + 2) τ u)) t τ).coeff n -
              (Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
                (schrodingerGroup L (s + 2) t u)).coeff n‖) ^ 2
        = weight (2 * s) n *
            ‖(slope (fun τ ↦ CircleSobolev.inclusion (by linarith : s ≤ s + 2)
              (schrodingerGroup L (s + 2) τ u)) t τ).coeff n -
              (Complex.I • derivIter L 2 (by push_cast; linarith : s + (2 : ℕ) ≤ s + 2)
                (schrodingerGroup L (s + 2) t u)).coeff n‖ ^ 2 := by
            rw [mul_pow, hws_sq]
      _ ≤ weight (2 * s) n * (2 * ω ^ 2 * ‖u.coeff n‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2) hws_nonneg
      _ = weight (2 * s) n * (4 * ω ^ 4) * ‖u.coeff n‖ ^ 2 := by ring
      _ ≤ weight (2 * s) n * (C * weight 4 n) * ‖u.coeff n‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hω_le hws_nonneg) (sq_nonneg _)
      _ = C * (weight (2 * (s + 2)) n * ‖u.coeff n‖ ^ 2) := by rw [hw_split]; ring

end SchrodingerGroup

/-! ### 3. Focusing Cubic NLS Nonlinearity and Tame Sobolev Product Estimates -/

section CubicNonlinear

/-- Focusing cubic NLS nonlinearity $\frac{\mathrm{i}}{2} |u|^2 u = \frac{\mathrm{i}}{2} u^2
\bar{u}$ on $H^s(\mathbb{T}_L; \mathbb{C})$ for $s > 1/2$. -/
noncomputable def cubicNLSRHS {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    CircleSobolev s ℂ :=
  have : Fact (1 / 2 < s) := ⟨hs⟩
  (Complex.I / 2 : ℂ) • (u * u * conjSobolev u)

theorem cubicNLSRHS_def {s : ℝ} [hs : Fact (1 / 2 < s)] (u : CircleSobolev s ℂ) :
    cubicNLSRHS hs.out u = (Complex.I / 2 : ℂ) • (u * u * conjSobolev u) := by
  rfl

theorem toContinuousMap_cubicNLSRHS (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) (θ : AddCircle L) :
    toContinuousMap L hs (cubicNLSRHS hs u) θ =
      (Complex.I / 2) * ((Complex.normSq (toContinuousMap L hs u θ) : ℝ) : ℂ) *
        toContinuousMap L hs u θ := by
  have : Fact (1 / 2 < s) := ⟨hs⟩
  rw [cubicNLSRHS_def, map_smul, smul_apply, smul_eq_mul,
    toContinuousMap_mul, toContinuousMap_mul, mul_apply, mul_apply,
    toContinuousMap_conjSobolev]
  have hnsq : toContinuousMap L hs u θ * starRingEnd ℂ (toContinuousMap L hs u θ) =
      ((Complex.normSq (toContinuousMap L hs u θ) : ℝ) : ℂ) :=
    Complex.mul_conj (toContinuousMap L hs u θ)
  calc (Complex.I / 2) * (toContinuousMap L hs u θ * toContinuousMap L hs u θ *
          starRingEnd ℂ (toContinuousMap L hs u θ))
      = (Complex.I / 2) * (toContinuousMap L hs u θ *
          starRingEnd ℂ (toContinuousMap L hs u θ)) * toContinuousMap L hs u θ := by ring
    _ = (Complex.I / 2) * ((Complex.normSq (toContinuousMap L hs u θ) : ℝ) : ℂ) *
          toContinuousMap L hs u θ := by rw [hnsq]

theorem cubicNLSRHS_inclusion {s t : ℝ} (ht : 1 / 2 < t) (h : t ≤ s) (u : CircleSobolev s ℂ) :
    cubicNLSRHS ht (CircleSobolev.inclusion h u) =
      CircleSobolev.inclusion h (cubicNLSRHS (ht.trans_le h) u) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine toContinuousMap_injective 1 ht (ContinuousMap.ext fun θ ↦ ?_)
  rw [toContinuousMap_cubicNLSRHS, toContinuousMap_inclusion, toContinuousMap_inclusion,
    toContinuousMap_cubicNLSRHS]

theorem norm_cubicNLSRHS_le {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    ‖cubicNLSRHS hs u‖ ≤ (1 / 2) * mulConst s ^ 2 * ‖u‖ ^ 3 := by
  have : Fact (1 / 2 < s) := ⟨hs⟩
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [cubicNLSRHS_def, norm_smul, hI]
  have h1 := norm_mul_le_mulConst (u * u) (conjSobolev u)
  have h2 := norm_mul_le_mulConst u u
  rw [norm_conjSobolev] at h1
  have hmc : 0 ≤ mulConst s := by linarith [one_le_mulConst (s := s)]
  calc (1 / 2) * ‖u * u * conjSobolev u‖
      ≤ (1 / 2) * (mulConst s * ‖u * u‖ * ‖u‖) := by gcongr
    _ ≤ (1 / 2) * (mulConst s * (mulConst s * ‖u‖ * ‖u‖) * ‖u‖) := by gcongr
    _ = (1 / 2) * mulConst s ^ 2 * ‖u‖ ^ 3 := by ring

/-- Local Lipschitz estimate for `cubicNLSRHS` on $H^s(\mathbb{T}_L; \mathbb{C})$ ($s > 1/2$). -/
theorem norm_cubicNLSRHS_sub_le {s : ℝ} (hs : 1 / 2 < s) (u v : CircleSobolev s ℂ) :
    ‖cubicNLSRHS hs u - cubicNLSRHS hs v‖ ≤
      (1 / 2) * mulConst s ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  have : Fact (1 / 2 < s) := ⟨hs⟩
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hmc : 0 ≤ mulConst s := by linarith [one_le_mulConst (s := s)]
  have hdecomp : u * u * conjSobolev u - v * v * conjSobolev v =
      (u - v) * u * conjSobolev u + v * (u - v) * conjSobolev u +
        v * v * conjSobolev (u - v) := by
    rw [conjSobolev_sub]; ring
  have hterm1 : ‖(u - v) * u * conjSobolev u‖ ≤ mulConst s ^ 2 * ‖u‖ ^ 2 * ‖u - v‖ := by
    calc ‖(u - v) * u * conjSobolev u‖
        ≤ mulConst s * ‖(u - v) * u‖ * ‖conjSobolev u‖ := norm_mul_le_mulConst _ _
      _ ≤ mulConst s * (mulConst s * ‖u - v‖ * ‖u‖) * ‖u‖ := by
            rw [norm_conjSobolev]; gcongr; exact norm_mul_le_mulConst _ _
      _ = mulConst s ^ 2 * ‖u‖ ^ 2 * ‖u - v‖ := by ring
  have hterm2 : ‖v * (u - v) * conjSobolev u‖ ≤ mulConst s ^ 2 * (‖u‖ * ‖v‖) * ‖u - v‖ := by
    calc ‖v * (u - v) * conjSobolev u‖
        ≤ mulConst s * ‖v * (u - v)‖ * ‖conjSobolev u‖ := norm_mul_le_mulConst _ _
      _ ≤ mulConst s * (mulConst s * ‖v‖ * ‖u - v‖) * ‖u‖ := by
            rw [norm_conjSobolev]; gcongr; exact norm_mul_le_mulConst _ _
      _ = mulConst s ^ 2 * (‖u‖ * ‖v‖) * ‖u - v‖ := by ring
  have hterm3 : ‖v * v * conjSobolev (u - v)‖ ≤ mulConst s ^ 2 * ‖v‖ ^ 2 * ‖u - v‖ := by
    calc ‖v * v * conjSobolev (u - v)‖
        ≤ mulConst s * ‖v * v‖ * ‖conjSobolev (u - v)‖ := norm_mul_le_mulConst _ _
      _ ≤ mulConst s * (mulConst s * ‖v‖ * ‖v‖) * ‖u - v‖ := by
            rw [norm_conjSobolev]; gcongr; exact norm_mul_le_mulConst _ _
      _ = mulConst s ^ 2 * ‖v‖ ^ 2 * ‖u - v‖ := by ring
  rw [cubicNLSRHS_def, cubicNLSRHS_def, ← smul_sub, norm_smul, hI, hdecomp]
  have htri : ‖(u - v) * u * conjSobolev u + v * (u - v) * conjSobolev u +
      v * v * conjSobolev (u - v)‖ ≤
      ‖(u - v) * u * conjSobolev u‖ + ‖v * (u - v) * conjSobolev u‖ +
        ‖v * v * conjSobolev (u - v)‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  calc (1 / 2) * ‖(u - v) * u * conjSobolev u + v * (u - v) * conjSobolev u +
          v * v * conjSobolev (u - v)‖
      ≤ (1 / 2) * (mulConst s ^ 2 * ‖u‖ ^ 2 * ‖u - v‖ +
          mulConst s ^ 2 * (‖u‖ * ‖v‖) * ‖u - v‖ +
          mulConst s ^ 2 * ‖v‖ ^ 2 * ‖u - v‖) := by
          gcongr; linarith
    _ = (1 / 2) * mulConst s ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by ring

theorem continuous_cubicNLSRHS {s : ℝ} (hs : 1 / 2 < s) :
    Continuous (cubicNLSRHS hs) := by
  have : Fact (1 / 2 < s) := ⟨hs⟩
  have hfun : cubicNLSRHS hs =
      fun u : CircleSobolev s ℂ ↦ (Complex.I / 2 : ℂ) • (u * u * conjSobolev u) :=
    funext fun u ↦ cubicNLSRHS_def u
  rw [hfun]
  exact Continuous.const_smul
    (((continuous_id (X := CircleSobolev s ℂ)).mul continuous_id).mul continuous_conjSobolev)
    (Complex.I / 2 : ℂ)

/-- **Tame Sobolev product estimate** for $s \ge 1$:
$\|a b\|_{H^s} \le C_s \bigl(\|a\|_{H^s} \|b\|_{H^1} + \|a\|_{H^1} \|b\|_{H^s}\bigr)$. -/
theorem tame_norm_mul_le {s : ℝ} (hs : 1 ≤ s) [hfact : Fact (1 / 2 < s)] :
    ∃ C > 0, ∀ a b : CircleSobolev s ℂ,
      ‖a * b‖ ≤ C * (‖a‖ * ‖CircleSobolev.inclusion hs b‖ +
        ‖CircleSobolev.inclusion hs a‖ * ‖b‖) := by
  let C₁ : ℝ := √(∑' k : ℤ, weight (-(2 * (1 : ℝ))) k)
  have hC₁_pos : 0 < C₁ := by
    refine Real.sqrt_pos.mpr ?_
    have hsum := summable_weight_iff.mpr (by norm_num : -(2 * (1 : ℝ)) < -1)
    exact lt_of_lt_of_le (weight_pos _ 0) (Summable.le_tsum hsum 0 fun k _ ↦ weight_nonneg _ k)
  let C : ℝ := Real.sqrt 2 * 2 ^ s * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun a b ↦ ?_⟩
  let ω : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (weight s n)
  let α : ℤ → ℝ≥0∞ := fun n ↦ ‖a.coeff n‖ₑ
  let β : ℤ → ℝ≥0∞ := fun n ↦ ‖b.coeff n‖ₑ
  have hω (m n : ℤ) : ω (m + n) ≤ ENNReal.ofReal (2 ^ s) * (ω m + ω n) := by
    simp only [ω, weight_def]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have hle := TauCeti.one_add_norm_add_rpow_le (show (0 : ℝ) ≤ s by linarith) m n
    simpa [Int.norm_eq_abs] using ENNReal.ofReal_le_ofReal hle
  have hpt (n : ℤ) : ‖(a * b).coeff n‖ₑ ≤ (α ⋆ᵣ₊ β) n := by
    rw [coeff_mul, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    simp [α, β]
  have ha_l1 : ∑' n : ℤ, α n ≤ ENNReal.ofReal (C₁ * ‖CircleSobolev.inclusion hs a‖) := by
    have hsum := summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) (CircleSobolev.inclusion hs a)
    have hbd := tsum_norm_coeff_le (by norm_num : (1 / 2 : ℝ) < 1) (CircleSobolev.inclusion hs a)
    have heq : ∑' n : ℤ, α n = ENNReal.ofReal (∑' n : ℤ, ‖a.coeff n‖) := by
      simp only [α, ← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (by simpa [coeff_inclusion] using hsum)).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (by simpa [coeff_inclusion, C₁] using hbd)
  have hb_l1 : ∑' n : ℤ, β n ≤ ENNReal.ofReal (C₁ * ‖CircleSobolev.inclusion hs b‖) := by
    have hsum := summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) (CircleSobolev.inclusion hs b)
    have hbd := tsum_norm_coeff_le (by norm_num : (1 / 2 : ℝ) < 1) (CircleSobolev.inclusion hs b)
    have heq : ∑' n : ℤ, β n = ENNReal.ofReal (∑' n : ℤ, ‖b.coeff n‖) := by
      simp only [β, ← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (by simpa [coeff_inclusion] using hsum)).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (by simpa [coeff_inclusion, C₁] using hbd)
  have hnorm_enn (u : CircleSobolev s ℂ) :
      ∑' n : ℤ, (ω n * ‖u.coeff n‖ₑ) ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [ofReal_norm_sq_eq_tsum u]
    refine tsum_congr fun n ↦ ?_
    have hw2 : weight (2 * s) n = weight s n ^ 2 := by rw [two_mul, weight_add, sq]
    rw [hw2, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (weight_nonneg _ _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_pow]
  have hmain : ENNReal.ofReal (‖a * b‖ ^ 2) ≤
      ENNReal.ofReal ((C * (‖a‖ * ‖CircleSobolev.inclusion hs b‖ +
        ‖CircleSobolev.inclusion hs a‖ * ‖b‖)) ^ 2) := by
    rw [← hnorm_enn (a * b)]
    calc ∑' n : ℤ, (ω n * ‖(a * b).coeff n‖ₑ) ^ 2
        ≤ ∑' n : ℤ, (ω n * (α ⋆ᵣ₊ β) n) ^ 2 :=
            _root_.tsum_le_tsum fun n ↦ by gcongr; exact hpt n
      _ ≤ 2 * ENNReal.ofReal (2 ^ s) ^ 2 *
            ((∑' n : ℤ, β n) ^ 2 * (∑' n : ℤ, (ω n * α n) ^ 2) +
              (∑' n : ℤ, α n) ^ 2 * ∑' n : ℤ, (ω n * β n) ^ 2) :=
            DiscreteConvolution.tsum_sq_mul_addRingConvolution_le hω α β
      _ ≤ 2 * ENNReal.ofReal (2 ^ s) ^ 2 *
            (ENNReal.ofReal (C₁ * ‖CircleSobolev.inclusion hs b‖) ^ 2 * ENNReal.ofReal (‖a‖ ^ 2) +
              ENNReal.ofReal (C₁ * ‖CircleSobolev.inclusion hs a‖) ^ 2 *
                ENNReal.ofReal (‖b‖ ^ 2)) := by
            rw [hnorm_enn a, hnorm_enn b]; gcongr
      _ = ENNReal.ofReal (2 * (2 ^ s) ^ 2 *
            ((C₁ * ‖CircleSobolev.inclusion hs b‖) ^ 2 * ‖a‖ ^ 2 +
              (C₁ * ‖CircleSobolev.inclusion hs a‖) ^ 2 * ‖b‖ ^ 2)) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((C * (‖a‖ * ‖CircleSobolev.inclusion hs b‖ +
            ‖CircleSobolev.inclusion hs a‖ * ‖b‖)) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hCsq : C ^ 2 = 2 * (2 ^ s) ^ 2 * C₁ ^ 2 := by
              simp only [C]; rw [mul_pow, mul_pow, hsq2]
            have hxy : 0 ≤ ‖a‖ * ‖CircleSobolev.inclusion hs b‖ *
                (‖CircleSobolev.inclusion hs a‖ * ‖b‖) := by positivity
            have hcoef : 0 ≤ 2 * ((2 : ℝ) ^ s) ^ 2 * C₁ ^ 2 := by positivity
            rw [mul_pow, mul_pow]
            conv_rhs => rw [mul_pow, hCsq]
            nlinarith [mul_nonneg hcoef hxy]
  have hsq_le : ‖a * b‖ ^ 2 ≤ (C * (‖a‖ * ‖CircleSobolev.inclusion hs b‖ +
      ‖CircleSobolev.inclusion hs a‖ * ‖b‖)) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hmain
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_le

/-- **Tame cubic estimate** for $s \ge 1$:
$\|\mathrm{cubicNLSRHS}(u)\|_{H^s} \le K_s \|u\|_{H^1}^2 \|u\|_{H^s}$. -/
theorem tame_norm_cubicNLSRHS_le {s : ℝ} (hs : 1 ≤ s) :
    ∃ K > 0, ∀ u : CircleSobolev s ℂ,
      ‖cubicNLSRHS (by linarith : 1 / 2 < s) u‖ ≤
        K * ‖CircleSobolev.inclusion hs u‖ ^ 2 * ‖u‖ := by
  have : Fact (1 / 2 < s) := ⟨by linarith⟩
  have : Fact ((1 / 2 : ℝ) < 1) := ⟨by norm_num⟩
  obtain ⟨C, hC, hmul⟩ := tame_norm_mul_le (s := s) hs
  have hmc : 0 ≤ mulConst 1 := by linarith [one_le_mulConst (s := 1)]
  let K : ℝ := (1 / 2) * C * (2 * C + mulConst 1)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun u ↦ ?_⟩
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [cubicNLSRHS_def, norm_smul, hI]
  have hsq_s : ‖u * u‖ ≤ 2 * C * ‖CircleSobolev.inclusion hs u‖ * ‖u‖ := by
    have h := hmul u u
    linarith
  have hsq_1 : ‖CircleSobolev.inclusion hs (u * u)‖ ≤
      mulConst 1 * ‖CircleSobolev.inclusion hs u‖ ^ 2 := by
    have hinc : CircleSobolev.inclusion hs (u * u) =
        CircleSobolev.inclusion hs u * CircleSobolev.inclusion hs u := by
      rw [mul_def, mul_def, convolution_inclusion (by norm_num : (1 / 2 : ℝ) < 1) hs]
    rw [hinc]
    calc ‖CircleSobolev.inclusion hs u * CircleSobolev.inclusion hs u‖
        ≤ mulConst 1 * ‖CircleSobolev.inclusion hs u‖ * ‖CircleSobolev.inclusion hs u‖ :=
          norm_mul_le_mulConst _ _
      _ = mulConst 1 * ‖CircleSobolev.inclusion hs u‖ ^ 2 := by ring
  have hcub := hmul (u * u) (conjSobolev u)
  rw [norm_conjSobolev, ← conjSobolev_inclusion, norm_conjSobolev] at hcub
  calc (1 / 2) * ‖u * u * conjSobolev u‖
      ≤ (1 / 2) * (C * (‖u * u‖ * ‖CircleSobolev.inclusion hs u‖ +
          ‖CircleSobolev.inclusion hs (u * u)‖ * ‖u‖)) := by gcongr
    _ ≤ (1 / 2) * (C * ((2 * C * ‖CircleSobolev.inclusion hs u‖ * ‖u‖) *
            ‖CircleSobolev.inclusion hs u‖ +
          (mulConst 1 * ‖CircleSobolev.inclusion hs u‖ ^ 2) * ‖u‖)) := by gcongr
    _ = K * ‖CircleSobolev.inclusion hs u‖ ^ 2 * ‖u‖ := by simp only [K]; ring

end CubicNonlinear

/-! ### 4. Scalar $L^2$/$L^4$ Integral Identities and 1D Gagliardo--Nirenberg -/

section ScalarGagliardoNirenberg

theorem intervalIntegral_norm_toContinuousMap_scalar_sq (L : ℝ) [hL : Fact (0 < L)]
    {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ) :
    (∫ ξ in (0 : ℝ)..L, ‖toContinuousMap L hs u (ξ : AddCircle L)‖ ^ 2) =
      l2Norm L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u) ^ 2 := by
  have h1 : ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u‖ ^ 2 =
      ∫ θ : AddCircle L, ‖toContinuousMap L hs u θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← ofContinuousMap_toContinuousMap L hs u, norm_ofContinuousMap_sq]
  rw [l2Norm_sq hL.out.le, h1, AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hL.out.ne', one_mul, ← AddCircle.intervalIntegral_preimage L 0, zero_add]

theorem intervalIntegral_norm_toContinuousMap_scalar_pow_four (L : ℝ) [hL : Fact (0 < L)]
    {s : ℝ} [hs : Fact (1 / 2 < s)] (u : CircleSobolev s ℂ) :
    (∫ ξ in (0 : ℝ)..L, ‖toContinuousMap L hs.out u (ξ : AddCircle L)‖ ^ 4) =
      L * ‖CircleSobolev.inclusion (by linarith [hs.out] : (0 : ℝ) ≤ s) (u * u)‖ ^ 2 := by
  have h1 := intervalIntegral_norm_toContinuousMap_scalar_sq L hs.out (u * u)
  rw [l2Norm_sq hL.out.le] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [toContinuousMap_mul, mul_apply, norm_mul]
  ring

private lemma norm_toContinuousMap_scalar_sq_le_h2 (L : ℝ) [hL : Fact (0 < L)]
    (u : CircleSobolev 2 ℂ) (θ : AddCircle L) :
    ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u θ‖ ^ 2 ≤
      (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) ^ 2 +
        2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) *
          l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u) := by
  have hL0 : 0 < L := hL.out
  let f : ℝ → ℂ := fun s ↦ toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u (s : AddCircle L)
  let f' : ℝ → ℂ := fun s ↦
    toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u) (s : AddCircle L)
  have hf_cont : Continuous f :=
    (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u).continuous.comp
      QuotientAddGroup.continuous_mk
  have hf'_cont : Continuous f' :=
    (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u)).continuous.comp
      QuotientAddGroup.continuous_mk
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s :=
    hasDerivAt_toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) u s
  -- Minimum of `‖f ·‖ ^ 2` on `[0, L]` is bounded by the average `(1/L) ∫_0^L ‖f‖^2`
  have hnonempty : (Set.Icc (0 : ℝ) L).Nonempty := ⟨0, le_rfl, hL0.le⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hnonempty
    (by fun_prop : Continuous fun s : ℝ ↦ ‖f s‖ ^ 2).continuousOn
  have hf_l2 : ∫ τ in (0 : ℝ)..L, ‖f τ‖ ^ 2 =
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) ^ 2 :=
    intervalIntegral_norm_toContinuousMap_scalar_sq L (by norm_num : (1 / 2 : ℝ) < 2) u
  have hf'_l2 : ∫ τ in (0 : ℝ)..L, ‖f' τ‖ ^ 2 =
      l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u) ^ 2 := by
    have hinc : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u) =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [← hinc]
    exact intervalIntegral_norm_toContinuousMap_scalar_sq L (by norm_num : (1 / 2 : ℝ) < 1) _
  have hmin_le : ‖f s₀‖ ^ 2 ≤ (1 / L) *
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) ^ 2 := by
    have hconst : L * ‖f s₀‖ ^ 2 ≤ ∫ τ in (0 : ℝ)..L, ‖f τ‖ ^ 2 := by
      have h1 : ∫ τ in (0 : ℝ)..L, ‖f s₀‖ ^ 2 = L * ‖f s₀‖ ^ 2 := by
        simp [sub_zero]
      rw [← h1]
      refine intervalIntegral.integral_mono_on hL0.le intervalIntegrable_const
        ((by fun_prop : Continuous fun τ : ℝ ↦ ‖f τ‖ ^ 2).intervalIntegrable 0 L)
        fun τ hτ ↦ hmin hτ
    rw [hf_l2] at hconst
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hL0]
    exact hconst
  -- Choose representative `s ∈ [0, L]` of `θ`
  obtain ⟨s_raw, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let k : ℤ := ⌊s_raw / L⌋
  let s : ℝ := s_raw - k * L
  have hs_mem : s ∈ Set.Icc (0 : ℝ) L := by
    have h1 : (k : ℝ) ≤ s_raw / L := Int.floor_le (s_raw / L)
    have h2 : s_raw / L < (k : ℝ) + 1 := Int.lt_floor_add_one (s_raw / L)
    exact ⟨by have := (le_div_iff₀ hL0).mp h1; linarith,
      by have := (div_lt_iff₀ hL0).mp h2; linarith⟩
  have hs_coe : (s : AddCircle L) = (s_raw : AddCircle L) := by
    have hmem : s - s_raw ∈ AddSubgroup.zmultiples L := ⟨-k, by simp [s, zsmul_eq_mul]⟩
    exact (QuotientAddGroup.eq).mpr (by simpa [sub_eq_add_neg, add_comm] using
      (AddSubgroup.neg_mem _ hmem))
  -- Apply FTC to `‖f ·‖ ^ 2` between `s₀` and `s`
  have hderiv_sq (τ : ℝ) :
      HasDerivAt (fun x : ℝ ↦ ‖f x‖ ^ 2) (2 * inner ℝ (f τ) (f' τ)) τ := by
    have h := (hf_deriv τ).norm_sq
    simpa [real_inner_comm] using h
  have hcont_d : Continuous fun τ : ℝ ↦ 2 * inner ℝ (f τ) (f' τ) :=
    continuous_const.mul (hf_cont.inner hf'_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s₀) (b := s)
    (fun τ _ ↦ hderiv_sq τ) (hcont_d.intervalIntegrable s₀ s)
  have hsub_int : |∫ τ in s₀..s, 2 * inner ℝ (f τ) (f' τ)| ≤
      ∫ τ in (0 : ℝ)..L, |2 * inner ℝ (f τ) (f' τ)| := by
    have habs_cont : Continuous fun τ : ℝ ↦ |2 * inner ℝ (f τ) (f' τ)| := hcont_d.abs
    rcases le_total s₀ s with hle | hle
    · calc |∫ τ in s₀..s, 2 * inner ℝ (f τ) (f' τ)|
          ≤ ∫ τ in s₀..s, |2 * inner ℝ (f τ) (f' τ)| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ τ in (0 : ℝ)..s, |2 * inner ℝ (f τ) (f' τ)| := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (habs_cont.intervalIntegrable 0 s₀) (habs_cont.intervalIntegrable s₀ s)]
            exact le_add_of_nonneg_left
              (intervalIntegral.integral_nonneg hs₀.1 fun _ _ ↦ abs_nonneg _)
        _ ≤ ∫ τ in (0 : ℝ)..L, |2 * inner ℝ (f τ) (f' τ)| := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (habs_cont.intervalIntegrable 0 s) (habs_cont.intervalIntegrable s L)]
            exact le_add_of_nonneg_right
              (intervalIntegral.integral_nonneg hs_mem.2 fun _ _ ↦ abs_nonneg _)
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ τ in s..s₀, 2 * inner ℝ (f τ) (f' τ)|
          ≤ ∫ τ in s..s₀, |2 * inner ℝ (f τ) (f' τ)| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ τ in (0 : ℝ)..s₀, |2 * inner ℝ (f τ) (f' τ)| := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (habs_cont.intervalIntegrable 0 s) (habs_cont.intervalIntegrable s s₀)]
            exact le_add_of_nonneg_left
              (intervalIntegral.integral_nonneg hs_mem.1 fun _ _ ↦ abs_nonneg _)
        _ ≤ ∫ τ in (0 : ℝ)..L, |2 * inner ℝ (f τ) (f' τ)| := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (habs_cont.intervalIntegrable 0 s₀) (habs_cont.intervalIntegrable s₀ L)]
            exact le_add_of_nonneg_right
              (intervalIntegral.integral_nonneg hs₀.2 fun _ _ ↦ abs_nonneg _)
  -- Cauchy--Schwarz for `∫_0^L ‖f‖ * ‖f'‖ ≤ A * B`
  set A := l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
  set B := l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) u)
  have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hcs_int : ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ ≤ A * B := by
    by_cases hA : A = 0
    · have h0 : ∫ τ in (0 : ℝ)..L, ‖f τ‖ ^ 2 = 0 := by rw [hf_l2, hA, zero_pow two_ne_zero]
      have hzero : ∀ τ ∈ Set.Icc (0 : ℝ) L, ‖f τ‖ = 0 := fun τ hτ ↦ by
        by_contra hne
        have := intervalIntegral.integral_pos hL0
          (by fun_prop : Continuous fun x ↦ ‖f x‖ ^ 2).continuousOn
          (fun x _ ↦ sq_nonneg _) ⟨τ, hτ, sq_pos_of_ne_zero hne⟩
        linarith
      have : ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ = 0 := by
        refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hL0.le] at hτ
        simp [hzero τ hτ]
      rw [this, hA, zero_mul]
    · by_cases hB : B = 0
      · have h0 : ∫ τ in (0 : ℝ)..L, ‖f' τ‖ ^ 2 = 0 := by rw [hf'_l2, hB, zero_pow two_ne_zero]
        have hzero : ∀ τ ∈ Set.Icc (0 : ℝ) L, ‖f' τ‖ = 0 := fun τ hτ ↦ by
          by_contra hne
          have := intervalIntegral.integral_pos hL0
            (by fun_prop : Continuous fun x ↦ ‖f' x‖ ^ 2).continuousOn
            (fun x _ ↦ sq_nonneg _) ⟨τ, hτ, sq_pos_of_ne_zero hne⟩
          linarith
        have : ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ = 0 := by
          refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [Set.uIcc_of_le hL0.le] at hτ
          simp [hzero τ hτ]
        rw [this, hB, mul_zero]
      · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
        have hpt (τ : ℝ) :
            ‖f τ‖ * ‖f' τ‖ ≤ (B / (2 * A)) * ‖f τ‖ ^ 2 + (A / (2 * B)) * ‖f' τ‖ ^ 2 := by
          have h2AB : 0 < 2 * A * B := by positivity
          have hdiff : 0 ≤ (B * ‖f τ‖ - A * ‖f' τ‖) ^ 2 := sq_nonneg _
          have hr : 2 * A * B * ((B / (2 * A)) * ‖f τ‖ ^ 2 + (A / (2 * B)) * ‖f' τ‖ ^ 2) =
              B ^ 2 * ‖f τ‖ ^ 2 + A ^ 2 * ‖f' τ‖ ^ 2 := by field_simp [hA, hB]
          exact le_of_mul_le_mul_left (by nlinarith) h2AB
        have hci1 : Continuous fun τ : ℝ ↦ B / (2 * A) * ‖f τ‖ ^ 2 := by fun_prop
        have hci2 : Continuous fun τ : ℝ ↦ A / (2 * B) * ‖f' τ‖ ^ 2 := by fun_prop
        have hmono := intervalIntegral.integral_mono hL0.le
          ((by fun_prop : Continuous fun τ : ℝ ↦ ‖f τ‖ * ‖f' τ‖).intervalIntegrable
            (μ := MeasureTheory.volume) 0 L)
          ((hci1.add hci2).intervalIntegrable (μ := MeasureTheory.volume) 0 L) hpt
        have hadd := intervalIntegral.integral_add
          (hci1.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          (hci2.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
        dsimp only [Pi.add_apply] at hmono
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hf_l2, hf'_l2] at hmono
        have hrhs : B / (2 * A) * A ^ 2 + A / (2 * B) * B ^ 2 = A * B := by
          field_simp [hA, hB]; ring
        linarith
  have hdiff_le : ‖f s‖ ^ 2 - ‖f s₀‖ ^ 2 ≤ 2 * A * B := by
    calc ‖f s‖ ^ 2 - ‖f s₀‖ ^ 2
        = ∫ τ in s₀..s, 2 * inner ℝ (f τ) (f' τ) := hftc.symm
      _ ≤ |∫ τ in s₀..s, 2 * inner ℝ (f τ) (f' τ)| := le_abs_self _
      _ ≤ ∫ τ in (0 : ℝ)..L, |2 * inner ℝ (f τ) (f' τ)| := hsub_int
      _ ≤ ∫ τ in (0 : ℝ)..L, 2 * (‖f τ‖ * ‖f' τ‖) := by
          refine intervalIntegral.integral_mono hL0.le
            (hcont_d.abs.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
            ((by fun_prop : Continuous fun τ : ℝ ↦ 2 * (‖f τ‖ * ‖f' τ‖)).intervalIntegrable
              (μ := MeasureTheory.volume) 0 L)
            fun τ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (f τ) (f' τ)) (by norm_num)
      _ = 2 * ∫ τ in (0 : ℝ)..L, ‖f τ‖ * ‖f' τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_left hcs_int (by norm_num)
      _ = 2 * A * B := by ring
  change ‖f s_raw‖ ^ 2 ≤ (1 / L) * A ^ 2 + 2 * A * B
  have hfs : f s_raw = f s := by simp only [f, hs_coe]
  rw [hfs]
  linarith

/-- **1D periodic scalar Gagliardo--Nirenberg inequality** on $H^1(\mathbb{T}_L; \mathbb{C})$:
for every $u \in H^1(\mathbb{T}_L; \mathbb{C})$ and $\theta \in \mathbb{T}_L$,
$|u(\theta)|^2 \le \frac{1}{L} \|u\|_{L^2}^2 + 2 \|u\|_{L^2} \|\partial_s u\|_{L^2}$. -/
theorem norm_toContinuousMap_scalar_sq_le (L : ℝ) [Fact (0 < L)]
    (u : CircleSobolev 1 ℂ) (θ : AddCircle L) :
    ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u θ‖ ^ 2 ≤
      (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 2 +
        2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) *
          l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) u) := by
  let lhs : CircleSobolev 1 ℂ → ℝ :=
    fun v ↦ ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) v θ‖ ^ 2
  let rhs : CircleSobolev 1 ℂ → ℝ := fun v ↦
    (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) ^ 2 +
      2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) *
        l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) v)
  have hlhs_cont : Continuous lhs := by
    have hev : Continuous fun v : CircleSobolev 1 ℂ ↦
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) v θ :=
      (ContinuousMap.evalCLM ℂ θ).continuous.comp
        (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)).continuous
    exact hev.norm.pow 2
  have hrhs_cont : Continuous rhs := by
    have h0 : Continuous fun v : CircleSobolev 1 ℂ ↦
        l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) :=
      continuous_const.mul (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.norm
    have h1 : Continuous fun v : CircleSobolev 1 ℂ ↦
        l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) v) :=
      continuous_const.mul
        (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)).continuous.norm
    exact (continuous_const.mul (h0.pow 2)).add ((continuous_const.mul h0).mul h1)
  have hclosed : IsClosed {v : CircleSobolev 1 ℂ | lhs v ≤ rhs v} :=
    isClosed_le hlhs_cont hrhs_cont
  have hsub : {v : CircleSobolev 1 ℂ | (Function.support v.coeff).Finite} ⊆
      {v : CircleSobolev 1 ℂ | lhs v ≤ rhs v} := by
    intro v hv
    let v2 : CircleSobolev 2 ℂ := ∑ n ∈ hv.toFinset, CircleSobolev.single n (v.coeff n)
    have hv_eq : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) v2 = v := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      simp only [v2, coeff_inclusion, coeff_sum, Finset.sum_apply, coeff_single]
      by_cases hn : n ∈ hv.toFinset
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Pi.single_eq_of_ne (Ne.symm hkn)]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · have : v.coeff n = 0 := by
            by_contra hne
            exact hn (hv.mem_toFinset.mpr (Function.mem_support.mpr hne))
          exact this.symm
        · intro k hk
          have hkn : n ≠ k := fun h ↦ hn (h ▸ hk)
          simp [Pi.single_eq_of_ne hkn]
    have hbd := norm_toContinuousMap_scalar_sq_le_h2 L v2 θ
    have h1 : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) v θ =
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) v2 θ := by
      rw [← hv_eq, toContinuousMap_inclusion]
    have h2 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) v2 := by
      rw [← hv_eq, inclusion_inclusion]
    have h3 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) v =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 2) v2 := by
      rw [← hv_eq, derivative_inclusion]
    change ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) v θ‖ ^ 2 ≤
      (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) ^ 2 +
        2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) *
          l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) v)
    rw [h1, h2, h3]
    exact hbd
  have hall : (Set.univ : Set (CircleSobolev 1 ℂ)) ⊆ {v | lhs v ≤ rhs v} := by
    rw [← dense_finite_support_coeff.closure_eq]
    exact closure_minimal hsub hclosed
  exact hall (Set.mem_univ u)

/-- $L^4$ Gagliardo--Nirenberg consequence on $H^1(\mathbb{T}_L; \mathbb{C})$:
$\int_0^L |u(\xi)|^4\,\mathrm{d}\xi \le \frac{1}{L} \|u\|_{L^2}^4 +
2 \|u\|_{L^2}^3 \|\partial_s u\|_{L^2}$. -/
theorem l2Norm_sq_mul_self_le (L : ℝ) [hL : Fact (0 < L)]
    (u : CircleSobolev 1 ℂ) :
    (∫ ξ in (0 : ℝ)..L,
        ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 4) ≤
      (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 4 +
        2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 3 *
          l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) u) := by
  set M := (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 2 +
    2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) *
      l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) u)
  have hf_cont : Continuous fun ξ : ℝ ↦
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 2 :=
    ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u).continuous.comp
      QuotientAddGroup.continuous_mk).norm.pow 2
  have hf4_cont : Continuous fun ξ : ℝ ↦
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 4 :=
    ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u).continuous.comp
      QuotientAddGroup.continuous_mk).norm.pow 4
  have hmono : (∫ ξ in (0 : ℝ)..L,
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 4) ≤
      ∫ ξ in (0 : ℝ)..L,
        M * ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 2 := by
    refine intervalIntegral.integral_mono hL.out.le
      (hf4_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
      ((continuous_const.mul hf_cont).intervalIntegrable (μ := MeasureTheory.volume) 0 L)
      fun ξ ↦ ?_
    have hgn := norm_toContinuousMap_scalar_sq_le L u (ξ : AddCircle L)
    calc ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 4
        = ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 2 *
            ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 2 := by ring
      _ ≤ M * ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hgn (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_norm_toContinuousMap_scalar_sq L (by norm_num : (1 / 2 : ℝ) < 1) u] at hmono
  calc (∫ ξ in (0 : ℝ)..L,
          ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) u (ξ : AddCircle L)‖ ^ 4)
      ≤ M * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 2 := hmono
    _ = (1 / L) * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 4 +
          2 * l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u) ^ 3 *
            l2Norm L (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) u) := by
        simp only [M]; ring

end ScalarGagliardoNirenberg

end VortexFilament

end
