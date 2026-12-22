module

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.Basic
public import Mathlib.Analysis.Polynomial.MahlerMeasure

import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Multivariate Mahler Measure, Log-Integrability, Multiplicativity, and Landau's Inequality

Multivariate logarithmic and exponential Mahler measures $m(P)$ and $M(P)$ for complex polynomials
$P \in \mathbb{C}[X_i : i \in \sigma]$ over `UnitAddTorus σ`, building on
`MvPolynomial.toUnitAddTorus`, `Polynomial.mahlerMeasure`, and
`MvPolynomial.measure_pi_setOfPred_eval_eq_zero`.

## Main declarations

* `MvPolynomial.logMahlerMeasure`, `MvPolynomial.mahlerMeasure`,
  `MvPolynomial.logMahlerMeasure_aeval_X`, `MvPolynomial.mahlerMeasure_aeval_X`: definitions,
  basic properties, renaming invariance, and univariate embedding bridges.
* `MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero`,
  `MvPolynomial.integrable_log_norm_toUnitAddTorus`,
  `MvPolynomial.integrable_logMahlerMeasure_map_finSuccEquiv`,
  `MvPolynomial.logMahlerMeasure_eq_integral_finSuccEquiv`: zero-locus nullity, torus
  log-integrability, and the Fubini slice formula along `finSuccEquiv`.
* `MvPolynomial.logMahlerMeasure_mul`, `MvPolynomial.mahlerMeasure_mul`,
  `MvPolynomial.mahlerMeasure_prod`, `MvPolynomial.mahlerMeasure_pow`,
  `MvPolynomial.mahlerMeasure_le_l2Norm`, `MvPolynomial.mahlerMeasure_le_l1Norm`:
  multiplicativity and Landau's inequality $M(P) \le \ell_2(P) \le \ell_1(P)$.
-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle Real UnitAddTorus
open scoped ENNReal NNReal

namespace MvPolynomial

/-! ### Multivariate Mahler measure, log-integrability, and multiplicativity -/

section MahlerMeasure

section BasicMahler
variable {σ : Type*} [Fintype σ]

/-- The multivariate logarithmic Mahler measure
$m(P) = \int_{\mathbb{T}^\sigma} \log \lvert \mathrm{ev}_{\mathbb{T}^\sigma}(P)(\theta) \rvert\,
d\mu_{\mathbb{T}^\sigma}(\theta)$ on `UnitAddTorus σ`. -/
def logMahlerMeasure (P : MvPolynomial σ ℂ) : ℝ := ∫ θ : UnitAddTorus σ, log ‖toUnitAddTorus σ P θ‖

/-- Defining formula for `MvPolynomial.logMahlerMeasure`. -/
theorem logMahlerMeasure_def (P : MvPolynomial σ ℂ) :
    P.logMahlerMeasure = ∫ θ : UnitAddTorus σ, log ‖toUnitAddTorus σ P θ‖ := rfl

/-- The multivariate (exponential) Mahler measure $M(P) = \exp(m(P))$ for $P \neq 0$, and $0$ for
$P = 0$. -/
def mahlerMeasure (P : MvPolynomial σ ℂ) : ℝ :=
  let _ := Classical.propDecidable (P ≠ 0)
  if P ≠ 0 then exp P.logMahlerMeasure else 0

/-- Defining formula for `MvPolynomial.mahlerMeasure`. -/
theorem mahlerMeasure_def (P : MvPolynomial σ ℂ) :
    P.mahlerMeasure =
      (let _ := Classical.propDecidable (P ≠ 0)
      if P ≠ 0 then exp P.logMahlerMeasure else 0) := rfl

/-- For a nonzero polynomial `P`, `P.mahlerMeasure = exp P.logMahlerMeasure`. -/
theorem mahlerMeasure_eq_exp_logMahlerMeasure {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    P.mahlerMeasure = exp P.logMahlerMeasure := by simp [mahlerMeasure, hP]

/-- The logarithmic Mahler measure of the zero polynomial is `0`. -/
@[simp, grind =] theorem logMahlerMeasure_zero : (0 : MvPolynomial σ ℂ).logMahlerMeasure = 0 := by
  simp [logMahlerMeasure]

/-- The logarithmic Mahler measure of `1` is `0`. -/
@[simp, grind =] theorem logMahlerMeasure_one : (1 : MvPolynomial σ ℂ).logMahlerMeasure = 0 := by
  simp [logMahlerMeasure]

/-- The logarithmic Mahler measure of a constant polynomial `C c` equals `log ‖c‖`. -/
@[simp, grind =] theorem logMahlerMeasure_C (c : ℂ) :
    (C c : MvPolynomial σ ℂ).logMahlerMeasure = log ‖c‖ := by simp [logMahlerMeasure]

/-- The logarithmic Mahler measure of an indeterminate `X i` is `0`. -/
@[simp, grind =] theorem logMahlerMeasure_X (i : σ) :
    (X i : MvPolynomial σ ℂ).logMahlerMeasure = 0 := by simp [logMahlerMeasure]

/-- The logarithmic Mahler measure of a monomial `monomial α c` equals `log ‖c‖`. -/
@[simp, grind =] theorem logMahlerMeasure_monomial (α : σ →₀ ℕ) (c : ℂ) :
    (monomial α c).logMahlerMeasure = log ‖c‖ := by
  have hnorm (θ : UnitAddTorus σ) : ‖toUnitAddTorus σ (monomial α c) θ‖ = ‖c‖ := by
    rw [toUnitAddTorus_monomial, FunLike.coe_smul, Pi.smul_apply, norm_smul, mFourier,
      ContinuousMap.coe_mk, norm_prod,
      Finset.prod_eq_one fun _ _ ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe], mul_one]
  rw [logMahlerMeasure]; simp_rw [hnorm]; simp

/-- The multivariate Mahler measure of the zero polynomial is `0`. -/
@[simp, grind =] theorem mahlerMeasure_zero : (0 : MvPolynomial σ ℂ).mahlerMeasure = 0 := by
  simp [mahlerMeasure]

/-- The multivariate Mahler measure of `1` is `1`. -/
@[simp, grind =] theorem mahlerMeasure_one : (1 : MvPolynomial σ ℂ).mahlerMeasure = 1 := by
  simp [mahlerMeasure]

/-- The multivariate Mahler measure of a monomial `monomial α c` equals `‖c‖`. -/
@[simp, grind =] theorem mahlerMeasure_monomial (α : σ →₀ ℕ) (c : ℂ) :
    (monomial α c).mahlerMeasure = ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [mahlerMeasure_eq_exp_logMahlerMeasure (by simp [monomial_eq_zero, hc]),
      logMahlerMeasure_monomial, exp_log (norm_pos_iff.mpr hc)]

/-- The multivariate Mahler measure of a constant polynomial `C c` equals `‖c‖`. -/
@[simp, grind =] theorem mahlerMeasure_C (c : ℂ) :
    (C c : MvPolynomial σ ℂ).mahlerMeasure = ‖c‖ := by rw [← monomial_zero', mahlerMeasure_monomial]

/-- The multivariate Mahler measure of an indeterminate `X i` is `1`. -/
@[simp, grind =] theorem mahlerMeasure_X (i : σ) : (X i : MvPolynomial σ ℂ).mahlerMeasure = 1 := by
  rw [X, mahlerMeasure_monomial, norm_one]

/-- The multivariate Mahler measure is nonnegative. -/
theorem mahlerMeasure_nonneg (P : MvPolynomial σ ℂ) : 0 ≤ P.mahlerMeasure := by
  by_cases hP : P = 0 <;> simp [hP, mahlerMeasure_eq_exp_logMahlerMeasure, exp_nonneg]

/-- The multivariate Mahler measure of a nonzero polynomial is strictly positive. -/
theorem mahlerMeasure_pos_of_ne_zero {P : MvPolynomial σ ℂ} (hP : P ≠ 0) : 0 < P.mahlerMeasure :=
  mahlerMeasure_eq_exp_logMahlerMeasure hP ▸ exp_pos _

/-- The multivariate Mahler measure of `P` vanishes if and only if `P = 0`. -/
@[simp, grind =] theorem mahlerMeasure_eq_zero_iff (P : MvPolynomial σ ℂ) :
    P.mahlerMeasure = 0 ↔ P = 0 :=
  ⟨fun h ↦ by by_contra hP; exact (mahlerMeasure_pos_of_ne_zero hP).ne' h, fun h ↦ by simp [h]⟩

/-- Relationship $m(P) = \log M(P)$ between logarithmic and exponential Mahler measures. -/
theorem logMahlerMeasure_eq_log_mahlerMeasure (P : MvPolynomial σ ℂ) :
    P.logMahlerMeasure = log P.mahlerMeasure := by
  by_cases hP : P = 0 <;> simp [hP, mahlerMeasure_eq_exp_logMahlerMeasure]

end BasicMahler

private lemma fourier_one_coe_eq_circleMap (x : ℝ) :
    AddCircle.fourier 1 (x : UnitAddCircle) = circleMap 0 1 (2 * π * x) := by
  rw [AddCircle.fourier_coe_apply, circleMap]
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, zero_add, one_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; ring_nf

private lemma integral_unitAddCircle_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ θ : UnitAddCircle, f (AddCircle.fourier 1 θ) = circleAverage f 0 1 := by
  have h1 :=
    AddCircle.intervalIntegral_preimage 1 0 (fun θ : UnitAddCircle ↦ f (AddCircle.fourier 1 θ))
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ f (circleMap 0 1 x)) Real.two_pi_pos.ne' (a := 0) (b := 1)
  simp only [zero_add, mul_zero, mul_one] at h1 h2
  rw [← h1, circleAverage_def, ← h2]; congr 1 with x; rw [fourier_one_coe_eq_circleMap]

private lemma integrable_log_norm_eval_unitAddCircle (p : Polynomial ℂ) :
    Integrable (fun θ : UnitAddCircle ↦ log ‖p.eval (AddCircle.fourier 1 θ)‖) volume := by
  refine ⟨(Real.measurable_log.comp
    (p.continuous.comp (AddCircle.fourier 1).continuous).norm.measurable).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_def, ← UnitAddCircle.lintegral_preimage 0, zero_add]
  have hint := p.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2 * π)
    eNorm_ne_top eNorm_ne_top
  simp only [zero_div, div_self Real.two_pi_pos.ne',
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  exact lt_of_eq_of_lt (lintegral_congr fun x ↦ by simp only [fourier_one_coe_eq_circleMap]) hint.2

private lemma toUnitAddTorus_piFinSuccAbove_symm (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (θ₀ : UnitAddCircle) (θ' : UnitAddTorus (Fin n)) :
    toUnitAddTorus (Fin (n + 1)) P
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm (θ₀, θ')) =
      (Polynomial.map (eval fun j ↦ AddCircle.fourier 1 (θ' j)) (finSuccEquiv ℂ n P)).eval
        (AddCircle.fourier 1 θ₀) := by
  rw [toUnitAddTorus_apply, ← eval_eq_eval_mv_eval']; congr 2; ext i
  refine Fin.cases ?_ ?_ i <;>
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma integral_log_norm_toUnitAddTorus_piFinSuccAbove_symm (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (θ' : UnitAddTorus (Fin n)) :
    (∫ θ₀ : UnitAddCircle,
      log ‖toUnitAddTorus (Fin (n + 1)) P
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm
          (θ₀, θ'))‖) =
      (Polynomial.map (eval fun j ↦ AddCircle.fourier 1 (θ' j))
        (finSuccEquiv ℂ n P)).logMahlerMeasure := by
  let q : Polynomial ℂ :=
    Polynomial.map (eval fun j ↦ AddCircle.fourier 1 (θ' j)) (finSuccEquiv ℂ n P)
  simp_rw [show ∀ θ₀, toUnitAddTorus (Fin (n + 1)) P
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm (θ₀, θ')) =
      q.eval (AddCircle.fourier 1 θ₀) from
    fun θ₀ ↦ toUnitAddTorus_piFinSuccAbove_symm n P θ₀ θ']
  rw [integral_unitAddCircle_eq_circleAverage (fun z ↦ log ‖q.eval z‖),
    ← Polynomial.logMahlerMeasure_def]

/-- Invariance of `logMahlerMeasure` under bijective variable equivalences. -/
theorem logMahlerMeasure_renameEquiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (P : MvPolynomial σ ℂ) : (rename e P).logMahlerMeasure = P.logMahlerMeasure := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : τ ↦ UnitAddCircle) e)
      (volume : Measure (UnitAddTorus σ)) (volume : Measure (UnitAddTorus τ)) :=
    measurePreserving_piCongrLeft (fun _ : τ ↦ (volume : Measure UnitAddCircle)) e
  rw [logMahlerMeasure, logMahlerMeasure, ← hmp.integral_comp']
  congr 1 with θ
  rw [toUnitAddTorus_rename, show (MeasurableEquiv.piCongrLeft (fun _ : τ ↦ UnitAddCircle) e θ) ∘
    e = θ by ext i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]]

/-- Invariance of `mahlerMeasure` under bijective variable equivalences. -/
theorem mahlerMeasure_renameEquiv {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (P : MvPolynomial σ ℂ) : (rename e P).mahlerMeasure = P.mahlerMeasure := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [mahlerMeasure_eq_exp_logMahlerMeasure
      ((map_ne_zero_iff _ (rename_injective _ e.injective)).mpr hP),
      mahlerMeasure_eq_exp_logMahlerMeasure hP, logMahlerMeasure_renameEquiv]

/-- Invariance of `logMahlerMeasure` under any injective variable renaming `f : σ → τ`. -/
theorem logMahlerMeasure_rename_of_injective {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℂ) :
    (rename f P).logMahlerMeasure = P.logMahlerMeasure := by
  classical
  let s : Set τ := Set.range f
  let e₁ : σ ≃ s := Equiv.ofInjective f hf
  let e₂ : s ⊕ (sᶜ : Set τ) ≃ τ := Equiv.Set.sumCompl s
  rw [show f = e₂ ∘ Sum.inl ∘ e₁ from rfl, ← rename_rename, ← rename_rename,
    logMahlerMeasure_renameEquiv e₂, logMahlerMeasure]
  let esum := (MeasurableEquiv.sumPiEquivProdPi (fun _ : s ⊕ (sᶜ : Set τ) ↦ UnitAddCircle)).symm
  have hmp : MeasurePreserving esum
      ((volume : Measure (UnitAddTorus s)).prod (volume : Measure (UnitAddTorus (sᶜ : Set τ))))
      (volume : Measure (UnitAddTorus (s ⊕ (sᶜ : Set τ)))) :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : s ⊕ (sᶜ : Set τ) ↦ UnitAddCircle)).symm
  rw [← hmp.integral_comp', show (fun p : UnitAddTorus s × UnitAddTorus (sᶜ : Set τ) ↦
      log ‖toUnitAddTorus (s ⊕ (sᶜ : Set τ)) (rename Sum.inl (rename e₁ P)) (esum p)‖) =
    fun p ↦ (fun θ₁ ↦ log ‖toUnitAddTorus s (rename e₁ P) θ₁‖) p.1 *
      (fun _ : UnitAddTorus (sᶜ : Set τ) ↦ (1 : ℝ)) p.2 by
      ext ⟨θ₁, θ₂⟩; rw [mul_one, toUnitAddTorus_rename]; rfl,
    integral_prod_mul (μ := (volume : Measure (UnitAddTorus s)))
      (ν := (volume : Measure (UnitAddTorus (sᶜ : Set τ))))
      (fun θ₁ ↦ log ‖toUnitAddTorus s (rename e₁ P) θ₁‖) (fun _ ↦ (1 : ℝ)),
    integral_const, probReal_univ, one_smul, mul_one, ← logMahlerMeasure_def,
    logMahlerMeasure_renameEquiv e₁]

/-- Invariance of `mahlerMeasure` under any injective variable renaming `f : σ → τ`. -/
theorem mahlerMeasure_rename {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℂ) :
    (rename f P).mahlerMeasure = P.mahlerMeasure := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [mahlerMeasure_eq_exp_logMahlerMeasure ((map_ne_zero_iff _ (rename_injective _ hf)).mpr hP),
      mahlerMeasure_eq_exp_logMahlerMeasure hP, logMahlerMeasure_rename_of_injective hf P]

/-- Univariate bridge for `logMahlerMeasure`: `(Polynomial.aeval (X i) p).logMahlerMeasure =
p.logMahlerMeasure`. -/
@[simp, grind =] theorem logMahlerMeasure_aeval_X {σ : Type*} [Fintype σ] (i : σ)
    (p : Polynomial ℂ) :
    (Polynomial.aeval (X i : MvPolynomial σ ℂ) p).logMahlerMeasure = p.logMahlerMeasure := by
  rw [← rename_polynomial_aeval_X ℂ (fun _ : Unit ↦ i) () p,
    logMahlerMeasure_rename_of_injective (fun _ _ _ ↦ Subsingleton.elim _ _), logMahlerMeasure]
  let eu := (MeasurableEquiv.piUnique (fun _ : Unit ↦ UnitAddCircle)).symm
  have hmp : MeasurePreserving eu (volume : Measure UnitAddCircle)
      (volume : Measure (UnitAddTorus Unit)) :=
    (measurePreserving_piUnique (fun _ : Unit ↦ (volume : Measure UnitAddCircle))).symm
  rw [← hmp.integral_comp']
  have heval (θ : UnitAddCircle) :
      log ‖toUnitAddTorus Unit (Polynomial.aeval (X () : MvPolynomial Unit ℂ) p) (eu θ)‖ =
        (fun z : ℂ ↦ log ‖p.eval z‖) (AddCircle.fourier 1 θ) := by
    rw [toUnitAddTorus_apply]; change log ‖MvPolynomial.eval _ (p.toMvPolynomial ())‖ = _
    rw [MvPolynomial.eval_toMvPolynomial]; rfl
  simp_rw [heval]
  rw [integral_unitAddCircle_eq_circleAverage (fun z : ℂ ↦ log ‖p.eval z‖),
    Polynomial.logMahlerMeasure_def]

/-- Univariate bridge for `mahlerMeasure`: `(Polynomial.aeval (X i) p).mahlerMeasure =
p.mahlerMeasure`. -/
@[simp, grind =] theorem mahlerMeasure_aeval_X {σ : Type*} [Fintype σ] (i : σ) (p : Polynomial ℂ) :
    (Polynomial.aeval (X i : MvPolynomial σ ℂ) p).mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  · have haeval : Polynomial.aeval (X i : MvPolynomial σ ℂ) p ≠ 0 := fun h ↦
      hp (Polynomial.toMvPolynomial_injective i (h.trans (map_zero _).symm))
    rw [mahlerMeasure_eq_exp_logMahlerMeasure haeval, logMahlerMeasure_aeval_X,
      Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hp)]

/-- The zero locus `{θ ∈ UnitAddTorus σ | toUnitAddTorus σ P θ = 0}` of a nonzero polynomial
`P : MvPolynomial σ ℂ` has Haar `volume` zero. -/
theorem volume_setOfPred_toUnitAddTorus_eq_zero {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    volume {θ : UnitAddTorus σ | toUnitAddTorus σ P θ = 0} = 0 := by
  let μ : Measure ℂ := Measure.map (AddCircle.fourier 1) (volume : Measure UnitAddCircle)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (AddCircle.fourier 1).continuous.measurable MeasurableSet.univ]; simp⟩
  have hnull_sing : NullSingletonClass μ := ⟨fun z ↦ by
    rw [Measure.map_apply (AddCircle.fourier 1).continuous.measurable (measurableSet_singleton z)]
    rcases Set.eq_empty_or_nonempty ((AddCircle.fourier 1 : UnitAddCircle → ℂ) ⁻¹' {z}) with
      he | ⟨θ₀, hθ₀⟩
    · simp [he]
    · refine nonpos_iff_eq_zero.mp ((measure_mono (t := Metric.closedBall θ₀ 0) fun θ hθ ↦ ?_
        ).trans_eq (by simp))
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hθ hθ₀
      simp [AddCircle.injective_toCircle one_ne_zero
        (Subtype.ext (by simpa [AddCircle.fourier_one] using hθ.trans hθ₀.symm))]⟩
  have hpi := MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ : σ ↦ μ) P hP
  have hmp : MeasurePreserving (fun (θ : UnitAddTorus σ) (i : σ) ↦ AddCircle.fourier 1 (θ i))
      volume (Measure.pi fun _ : σ ↦ μ) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨(AddCircle.fourier 1).continuous.measurable, rfl⟩
  rw [← hmp.measure_preimage (measurableSet_setOfPred_eval_eq_zero P).nullMeasurableSet] at hpi
  convert hpi using 2; ext θ; simp

private lemma integrable_log_norm_toUnitAddTorus_fin :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      Integrable (fun θ : UnitAddTorus (Fin n) ↦ log ‖toUnitAddTorus (Fin n) P θ‖) volume := by
  intro n; induction n with
  | zero =>
    intro P _; obtain ⟨c, rfl⟩ := C_surjective (Fin 0) P
    exact (integrable_const (log ‖c‖)).congr (Filter.Eventually.of_forall fun θ ↦ by simp)
  | succ n ih =>
    intro P hP
    set Q := finSuccEquiv ℂ n P with hQdef
    have hQ : Q ≠ 0 := by simpa [hQdef] using hP
    have hpos : Integrable
        (fun θ : UnitAddTorus (Fin (n + 1)) ↦ log⁺ ‖toUnitAddTorus (Fin (n + 1)) P θ‖) volume :=
      (continuous_posLog.comp
        (toUnitAddTorus (Fin (n + 1)) P).continuous.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    suffices hneg : Integrable (fun θ : UnitAddTorus (Fin (n + 1)) ↦
        log⁺ ‖toUnitAddTorus (Fin (n + 1)) P θ‖ - log ‖toUnitAddTorus (Fin (n + 1)) P θ‖) volume by
      convert hpos.sub hneg using 1; ext θ; simp
    have hmeas_neg : Measurable (fun θ : UnitAddTorus (Fin (n + 1)) ↦
        log⁺ ‖toUnitAddTorus (Fin (n + 1)) P θ‖ - log ‖toUnitAddTorus (Fin (n + 1)) P θ‖) :=
      (continuous_posLog.comp (toUnitAddTorus _ P).continuous.norm).measurable.sub
        (Real.measurable_log.comp (toUnitAddTorus _ P).continuous.norm.measurable)
    refine ⟨hmeas_neg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm
    have hmp : MeasurePreserving e
        ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin n))))
        (volume : Measure (UnitAddTorus (Fin (n + 1)))) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm
    rw [← hmp.lintegral_comp hmeas_neg.eNorm,
      lintegral_prod_symm (fun p ↦ ‖log⁺ ‖toUnitAddTorus (Fin (n + 1)) P (e p)‖ -
        log ‖toUnitAddTorus (Fin (n + 1)) P (e p)‖‖ₑ)
        (hmeas_neg.eNorm.comp e.measurable).aemeasurable]
    have hA_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hae_bound : ∀ᵐ (θ' : UnitAddTorus (Fin n)) ∂volume,
        (∫⁻ θ₀ : UnitAddCircle,
          ‖log⁺ ‖toUnitAddTorus (Fin (n + 1)) P (e (θ₀, θ'))‖ -
            log ‖toUnitAddTorus (Fin (n + 1)) P (e (θ₀, θ'))‖‖ₑ) ≤
        ENNReal.ofReal
          ((∫ θ₀ : UnitAddCircle, log⁺ ‖toUnitAddTorus (Fin (n + 1)) P (e (θ₀, θ'))‖) -
            log ‖toUnitAddTorus (Fin n) Q.leadingCoeff θ'‖) := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_setOfPred_toUnitAddTorus_eq_zero hA_ne)]
        with θ' hθ'
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθ'
      let q : Polynomial ℂ := Polynomial.map (eval fun j ↦ AddCircle.fourier 1 (θ' j)) Q
      simp_rw [show ∀ θ₀, toUnitAddTorus (Fin (n + 1)) P (e (θ₀, θ')) =
          q.eval (AddCircle.fourier 1 θ₀) from
        fun θ₀ ↦ toUnitAddTorus_piFinSuccAbove_symm n P θ₀ θ']
      have hq_lc : q.leadingCoeff = toUnitAddTorus (Fin n) Q.leadingCoeff θ' := by
        rw [toUnitAddTorus_apply]
        exact Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _
          (by rwa [← toUnitAddTorus_apply])
      have hq_pos :
          Integrable (fun θ₀ : UnitAddCircle ↦ log⁺ ‖q.eval (AddCircle.fourier 1 θ₀)‖) volume :=
        (continuous_posLog.comp
          (q.continuous.comp (AddCircle.fourier 1).continuous).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hq_log := integrable_log_norm_eval_unitAddCircle q
      have hnonneg (θ₀ : UnitAddCircle) :
          0 ≤ log⁺ ‖q.eval (AddCircle.fourier 1 θ₀)‖ - log ‖q.eval (AddCircle.fourier 1 θ₀)‖ :=
        sub_nonneg.mpr (le_max_right 0 _)
      have hq_sub : Integrable
          (fun θ₀ : UnitAddCircle ↦
            log⁺ ‖q.eval (AddCircle.fourier 1 θ₀)‖ - log ‖q.eval (AddCircle.fourier 1 θ₀)‖)
          volume := hq_pos.sub hq_log
      rw [lintegral_congr fun θ₀ ↦ Real.eNorm_eq_ofReal (hnonneg θ₀),
        ← ofReal_integral_eq_lintegral_ofReal hq_sub (Filter.Eventually.of_forall hnonneg),
        integral_sub hq_pos hq_log]
      refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _)
      rw [integral_unitAddCircle_eq_circleAverage (fun z ↦ log ‖q.eval z‖),
        ← Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_le_log (norm_pos_iff.mpr hθ') (hq_lc ▸ q.leadingCoeff_le_mahlerMeasure)
    refine lt_of_le_of_lt (lintegral_mono_ae hae_bound) ?_
    have hpos_prod : Integrable
        (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦
          log⁺ ‖toUnitAddTorus (Fin (n + 1)) P (e p)‖)
        ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin n)))) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hpos
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
      (hpos_prod.integral_prod_right.sub (ih Q.leadingCoeff hA_ne)).2

/-- **Log-integrability on the unit torus**: for every nonzero multivariate polynomial `P`,
`θ ↦ log ‖toUnitAddTorus σ P θ‖` is integrable against Haar `volume` on `UnitAddTorus σ`. -/
theorem integrable_log_norm_toUnitAddTorus {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) : Integrable (fun θ : UnitAddTorus σ ↦ log ‖toUnitAddTorus σ P θ‖) volume := by
  let e := Fintype.equivFin σ
  have hint := integrable_log_norm_toUnitAddTorus_fin (Fintype.card σ) (rename e P)
    ((map_ne_zero_iff _ (rename_injective _ e.injective)).mpr hP)
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) ↦ UnitAddCircle) e)
      (volume : Measure (UnitAddTorus σ))
      (volume : Measure (UnitAddTorus (Fin (Fintype.card σ)))) :=
    measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card σ) ↦ (volume : Measure UnitAddCircle)) e
  refine ((hmp.integrable_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding).mpr
    hint).congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [toUnitAddTorus_rename, show (MeasurableEquiv.piCongrLeft
    (fun _ : Fin (Fintype.card σ) ↦ UnitAddCircle) e θ) ∘ e = θ by
    ext i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]]

private lemma integrable_log_norm_toUnitAddTorus_prod {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin n) ↦
      log ‖toUnitAddTorus (Fin (n + 1)) P
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm p)‖)
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin n)))) :=
  (((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm
    ).integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mpr
      (integrable_log_norm_toUnitAddTorus hP)

/-- Integrability of the univariate slice logarithmic Mahler measure on `UnitAddTorus (Fin n)`
for any nonzero polynomial `P` in `n + 1` variables. -/
theorem integrable_logMahlerMeasure_map_finSuccEquiv {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    Integrable (fun θ' : UnitAddTorus (Fin n) ↦
      (Polynomial.map (eval fun j ↦ AddCircle.fourier 1 (θ' j))
        (finSuccEquiv ℂ n P)).logMahlerMeasure)
      volume :=
  (integrable_log_norm_toUnitAddTorus_prod hP).integral_prod_right.congr
    (Filter.Eventually.of_forall fun θ' ↦
      integral_log_norm_toUnitAddTorus_piFinSuccAbove_symm n P θ')

/-- Fubini slice formula for `logMahlerMeasure`: for a nonzero polynomial in `n + 1` variables,
its logarithmic Mahler measure equals the torus integral of the univariate logarithmic Mahler
measures of its `X 0`-slices. -/
theorem logMahlerMeasure_eq_integral_finSuccEquiv {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    P.logMahlerMeasure =
      ∫ θ' : UnitAddTorus (Fin n),
        (Polynomial.map (eval fun j ↦ AddCircle.fourier 1 (θ' j))
          (finSuccEquiv ℂ n P)).logMahlerMeasure := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin n))))
      (volume : Measure (UnitAddTorus (Fin (n + 1)))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) 0).symm
  rw [logMahlerMeasure_def, ← hmp.integral_comp' (fun θ ↦ log ‖toUnitAddTorus (Fin (n + 1)) P θ‖),
    integral_prod_symm _ (integrable_log_norm_toUnitAddTorus_prod hP)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦
    integral_log_norm_toUnitAddTorus_piFinSuccAbove_symm n P θ')

/-- Additivity of `logMahlerMeasure` on nonzero products. -/
theorem logMahlerMeasure_mul {σ : Type*} [Fintype σ] {P Q : MvPolynomial σ ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).logMahlerMeasure = P.logMahlerMeasure + Q.logMahlerMeasure := by
  rw [logMahlerMeasure, logMahlerMeasure, logMahlerMeasure,
    ← integral_add (integrable_log_norm_toUnitAddTorus hP) (integrable_log_norm_toUnitAddTorus hQ)]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (volume_setOfPred_toUnitAddTorus_eq_zero hP),
    compl_mem_ae_iff.mpr (volume_setOfPred_toUnitAddTorus_eq_zero hQ)] with θ hθP hθQ
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθP hθQ
  rw [map_mul, mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hθP) (norm_ne_zero_iff.mpr hθQ)]

/-- **Multiplicativity of multivariate Mahler measure**: `M(P * Q) = M(P) * M(Q)`. -/
@[simp, grind =] theorem mahlerMeasure_mul {σ : Type*} [Fintype σ] (P Q : MvPolynomial σ ℂ) :
    (P * Q).mahlerMeasure = P.mahlerMeasure * Q.mahlerMeasure := by
  by_cases hP : P = 0; · simp [hP]
  by_cases hQ : Q = 0; · simp [hQ]
  rw [mahlerMeasure_eq_exp_logMahlerMeasure (mul_ne_zero hP hQ),
    mahlerMeasure_eq_exp_logMahlerMeasure hP, mahlerMeasure_eq_exp_logMahlerMeasure hQ,
    logMahlerMeasure_mul hP hQ, exp_add]

/-- Multiplicativity of `mahlerMeasure` over finite products. -/
@[simp, grind =] theorem mahlerMeasure_prod {σ ι : Type*} [Fintype σ] (s : Finset ι)
    (P : ι → MvPolynomial σ ℂ) :
    (∏ k ∈ s, P k).mahlerMeasure = ∏ k ∈ s, (P k).mahlerMeasure := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.prod_cons, mahlerMeasure_mul, ih]

/-- The multivariate Mahler measure of `P ^ n` equals `P.mahlerMeasure ^ n`. -/
@[simp, grind =] theorem mahlerMeasure_pow {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (n : ℕ) :
    (P ^ n).mahlerMeasure = P.mahlerMeasure ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mahlerMeasure_mul, ih]

/-- **Multivariate Landau inequality**: the Mahler measure is bounded above by the $\ell^2$
coefficient norm, $M(P) \le \ell_2(P)$. -/
theorem mahlerMeasure_le_l2Norm {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    P.mahlerMeasure ≤ P.l2Norm := by
  by_cases hP : P = 0; · simp [hP]
  have hae_exp : ∀ᵐ (θ : UnitAddTorus σ) ∂volume,
      exp (log ‖toUnitAddTorus σ P θ‖) = ‖toUnitAddTorus σ P θ‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_setOfPred_toUnitAddTorus_eq_zero hP)] with θ hθ
    exact exp_log (norm_pos_iff.mpr hθ)
  have hcont : Continuous (fun θ : UnitAddTorus σ ↦ ‖toUnitAddTorus σ P θ‖) :=
    (toUnitAddTorus σ P).continuous.norm
  have hint_norm : Integrable (fun θ : UnitAddTorus σ ↦ ‖toUnitAddTorus σ P θ‖) volume :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sq : Integrable (fun θ : UnitAddTorus σ ↦ ‖toUnitAddTorus σ P θ‖ ^ 2) volume :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen1 : exp (∫ θ : UnitAddTorus σ, log ‖toUnitAddTorus σ P θ‖) ≤
      ∫ θ : UnitAddTorus σ, ‖toUnitAddTorus σ P θ‖ := by
    simpa only [average_eq_integral, Function.comp_def, integral_congr_ae hae_exp] using
      convexOn_exp.map_average_le continuousOn_exp isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
        (integrable_log_norm_toUnitAddTorus hP) ((integrable_congr hae_exp).mpr hint_norm)
  have hjensen2 : (∫ θ : UnitAddTorus σ, ‖toUnitAddTorus σ P θ‖) ^ 2 ≤
      ∫ θ : UnitAddTorus σ, ‖toUnitAddTorus σ P θ‖ ^ 2 := by
    simpa only [average_eq_integral, Function.comp_def] using
      (convexOn_pow 2).map_average_le (continuousOn_pow 2) isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_norm hint_sq
  rw [mahlerMeasure_eq_exp_logMahlerMeasure hP, logMahlerMeasure]
  exact hjensen1.trans (((Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt hjensen2)).trans_eq
    (by rw [integral_norm_sq_toUnitAddTorus, Real.sqrt_sq P.l2Norm_nonneg]))

/-- Upper bound $M(P) \le \ell_1(P)$ from Landau's inequality. -/
theorem mahlerMeasure_le_l1Norm {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    P.mahlerMeasure ≤ P.l1Norm :=
  P.mahlerMeasure_le_l2Norm.trans P.l2Norm_le_l1Norm

end MahlerMeasure
end MvPolynomial
end
