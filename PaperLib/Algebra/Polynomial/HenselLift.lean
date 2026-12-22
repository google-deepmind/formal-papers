module

public import PaperLib.Algebra.Polynomial.BivariateResultantExt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Bivariate Newton Iteration and Quadratic Hensel Lifting

Paper-independent, universe-polymorphic computational algebra for univariate Newton iteration and
quadratic Hensel lifting on `R[X][Y]` over commutative rings and fields:

1. **Power-series Newton iteration**: `evalPowerSeries`, Taylor remainders, `newtonStepPowerSeries`.
2. **Polynomial Newton iteration**: `newtonStepPoly`, `newtonIterPoly`, exact root recovery.
3. **Quadratic Hensel lifting**: `henselQuadStep`, `bivarXIdeal`, `henselQuadIter`, degree bounds
   `d * 5 ^ i`, and bounded-degree unit equivalence `exists_henselQuadIter_unit_factors`.
4. **Sharpness and concrete witnesses**: `m = 0` sharpness and quadratic lifting over `ZMod 3`.

## Main declarations

* `Polynomial.Bivariate.evalPowerSeries`, `Polynomial.Bivariate.newtonStepPowerSeries`,
  `Polynomial.Bivariate.X_pow_succ_dvd_evalPowerSeries_newtonStep`,
  `Polynomial.Bivariate.X_pow_succ_dvd_sub_newtonStepPowerSeries_of_lift`.
* `Polynomial.Bivariate.newtonStepPoly`, `Polynomial.Bivariate.newtonIterPoly`,
  `Polynomial.Bivariate.newtonIterPoly_eq_of_eval_eq_zero`.
* `Polynomial.Bivariate.henselQuadStep`, `Polynomial.Bivariate.bivarXIdeal`,
  `Polynomial.Bivariate.henselQuadIter`, `Polynomial.Bivariate.totDeg_henselQuadIter_le`,
  `Polynomial.Bivariate.exists_henselQuadIter_unit_factors`.

## References

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, arXiv:2511.05176 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped Polynomial Polynomial.Bivariate

namespace Polynomial.Bivariate

private lemma sq_dvd_add_pow_sub_linear {S : Type*} [CommRing S] (φ δ : S) :
    ∀ k : ℕ, δ ^ 2 ∣ ((φ + δ) ^ k - (φ ^ k + (k : S) * φ ^ (k - 1) * δ))
  | 0 => by simp
  | 1 => by convert dvd_zero (δ ^ 2) using 1; ring
  | n + 2 => by
    obtain ⟨r, hr⟩ := sq_dvd_add_pow_sub_linear φ δ (n + 1)
    have hpow : (φ + δ) ^ (n + 1) = φ ^ (n + 1) + ((n + 1 : ℕ) : S) * φ ^ n * δ + δ ^ 2 * r := by
      simpa [Nat.add_sub_cancel] using eq_add_of_sub_eq' hr
    refine ⟨((n + 1 : ℕ) : S) * φ ^ n + r * (φ + δ), ?_⟩
    rw [pow_succ (φ + δ) (n + 1), hpow]; push_cast; ring

private lemma sq_dvd_eval₂_add_sub {R S : Type*} [CommRing R] [CommRing S] (f : R[X] →+* S)
    (Q : R[X][Y]) (φ δ : S) :
    δ ^ 2 ∣ (Q.eval₂ f (φ + δ) - (Q.eval₂ f φ + (Polynomial.derivative Q).eval₂ f φ * δ)) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ =>
    convert dvd_add h₁ h₂ using 1; simp only [Polynomial.eval₂_add, Polynomial.derivative_add]; ring
  | monomial k c =>
    obtain ⟨r, hr⟩ := sq_dvd_add_pow_sub_linear φ δ k; refine ⟨f c * r, ?_⟩
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial, map_mul, map_natCast]; linear_combination f c * hr

private lemma pow_succ_dvd_sub_linear_const {S : Type*} [CommRing S] {π δ Q_add Q₀ D₀ c : S}
    {m : ℕ} (hm : 1 ≤ m) (hδ : π ^ m ∣ δ)
    (htaylor : δ ^ 2 ∣ (Q_add - (Q₀ + D₀ * δ))) (hderiv : π ∣ (D₀ - c)) :
    π ^ (m + 1) ∣ (Q_add - (Q₀ + c * δ)) := by
  have h2m : π ^ (2 * m) ∣ δ ^ 2 := by rw [Nat.two_mul, pow_add, sq]; exact mul_dvd_mul hδ hδ
  have h1 := dvd_trans (pow_dvd_pow π (show m + 1 ≤ 2 * m by omega)) (dvd_trans h2m htaylor)
  have h2 : π ^ (m + 1) ∣ (D₀ - c) * δ := by rw [pow_succ']; exact mul_dvd_mul hderiv hδ
  convert dvd_add h1 h2 using 1; ring

private lemma newton_eval_abstract {F S : Type*} [Field F] [CommRing S] (ι : F →+* S) {c : F}
    (hc : c ≠ 0) {π δ Q_add Q₀ D₀ : S} {m : ℕ} (hm : 1 ≤ m) (hδ : π ^ m ∣ δ)
    (htaylor : δ ^ 2 ∣ (Q_add - (Q₀ + D₀ * δ))) (hderiv : π ∣ (D₀ - ι c))
    (hraw : π ^ (m + 1) ∣ (δ + ι c⁻¹ * Q₀)) : π ^ (m + 1) ∣ Q_add := by
  have hstep := pow_succ_dvd_sub_linear_const hm hδ htaylor hderiv
  have hcc : ι c * ι c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  convert dvd_add hstep (dvd_mul_of_dvd_right hraw (ι c)) using 1; linear_combination -Q₀ * hcc

private lemma newton_unique_abstract {F S : Type*} [Field F] [CommRing S] (ι : F →+* S) {c : F}
    (hc : c ≠ 0) {π φ φ' φ'' Q_add Q₀ D₀ : S} {m : ℕ} (hm : 1 ≤ m) (hδ : π ^ m ∣ (φ'' - φ))
    (htaylor : (φ'' - φ) ^ 2 ∣ (Q_add - (Q₀ + D₀ * (φ'' - φ)))) (hderiv : π ∣ (D₀ - ι c))
    (heval : π ^ (m + 1) ∣ Q_add) (hraw : π ^ (m + 1) ∣ (φ' - (φ - ι c⁻¹ * Q₀))) :
    π ^ (m + 1) ∣ (φ'' - φ') := by
  have hstep := pow_succ_dvd_sub_linear_const hm hδ htaylor hderiv
  have hcc : ι c⁻¹ * ι c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  convert dvd_sub (dvd_mul_of_dvd_right (dvd_sub heval hstep) (ι c⁻¹)) hraw using 1
  linear_combination -(φ'' - φ) * hcc

section PowerSeriesEval
variable {R : Type*} [CommRing R]

/-- Bivariate specialization `Q(X, φ(X)) ∈ PowerSeries R` evaluating inner coefficients via
`Polynomial.coeToPowerSeries.ringHom` and the outer indeterminate `Y` at `φ : PowerSeries R`. -/
def evalPowerSeries (φ : PowerSeries R) (Q : R[X][Y]) : PowerSeries R :=
  Q.eval₂ Polynomial.coeToPowerSeries.ringHom φ

theorem evalPowerSeries_def (φ : PowerSeries R) :
    evalPowerSeries φ = fun Q ↦ Q.eval₂ Polynomial.coeToPowerSeries.ringHom φ := by rfl

theorem evalPowerSeries_apply (φ : PowerSeries R) (Q : R[X][Y]) :
    evalPowerSeries φ Q = Q.eval₂ Polynomial.coeToPowerSeries.ringHom φ := by rfl

@[simp, grind =] theorem evalPowerSeries_zero (φ : PowerSeries R) :
    evalPowerSeries φ 0 = 0 := by simp [evalPowerSeries_apply]

@[simp, grind =] theorem evalPowerSeries_one (φ : PowerSeries R) :
    evalPowerSeries φ 1 = 1 := by simp [evalPowerSeries_apply]

@[simp, grind =] theorem evalPowerSeries_add (φ : PowerSeries R) (P Q : R[X][Y]) :
    evalPowerSeries φ (P + Q) = evalPowerSeries φ P + evalPowerSeries φ Q := by
  simp [evalPowerSeries_apply, Polynomial.eval₂_add]

@[simp, grind =] theorem evalPowerSeries_neg (φ : PowerSeries R) (Q : R[X][Y]) :
    evalPowerSeries φ (-Q) = -evalPowerSeries φ Q := by
  simp [evalPowerSeries_apply, Polynomial.eval₂_neg]

@[simp, grind =] theorem evalPowerSeries_sub (φ : PowerSeries R) (P Q : R[X][Y]) :
    evalPowerSeries φ (P - Q) = evalPowerSeries φ P - evalPowerSeries φ Q := by
  simp [evalPowerSeries_apply, Polynomial.eval₂_sub]

@[simp, grind =] theorem evalPowerSeries_mul (φ : PowerSeries R) (P Q : R[X][Y]) :
    evalPowerSeries φ (P * Q) = evalPowerSeries φ P * evalPowerSeries φ Q := by
  simp [evalPowerSeries_apply, Polynomial.eval₂_mul]

@[simp, grind =] theorem evalPowerSeries_pow (φ : PowerSeries R) (Q : R[X][Y]) (n : ℕ) :
    evalPowerSeries φ (Q ^ n) = (evalPowerSeries φ Q) ^ n := by
  simp [evalPowerSeries_apply, Polynomial.eval₂_pow]

@[simp, grind =] theorem evalPowerSeries_C (φ : PowerSeries R) (f : R[X]) :
    evalPowerSeries φ (C f) = f.toPowerSeries := by simp [evalPowerSeries_apply]

@[simp, grind =] theorem evalPowerSeries_Y (φ : PowerSeries R) :
    evalPowerSeries φ (Y : R[X][Y]) = φ := by simp [evalPowerSeries_apply]

@[simp, grind =] theorem evalPowerSeries_bivarX (φ : PowerSeries R) :
    evalPowerSeries φ (bivarX : R[X][Y]) = PowerSeries.X := by simp [bivarX_def]

@[simp, grind =] theorem constantCoeff_evalPowerSeries (φ : PowerSeries R) (Q : R[X][Y]) :
    PowerSeries.constantCoeff (evalPowerSeries φ Q) =
      Q.evalEval 0 (PowerSeries.constantCoeff φ) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [evalPowerSeries_add, map_add, Polynomial.evalEval_add, hP, hQ]
  | monomial k f =>
    rw [evalPowerSeries_apply, Polynomial.eval₂_monomial, map_mul, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X]

/-- Taylor remainder divisibility by `δ ^ 2` for `evalPowerSeries` in `PowerSeries R`. -/
theorem sq_dvd_evalPowerSeries_add_sub (Q : R[X][Y]) (φ δ : PowerSeries R) :
    δ ^ 2 ∣ (evalPowerSeries (φ + δ) Q -
      (evalPowerSeries φ Q + evalPowerSeries φ (Polynomial.derivative Q) * δ)) := by
  exact sq_dvd_eval₂_add_sub Polynomial.coeToPowerSeries.ringHom Q φ δ

/-- If `X ^ m ∣ δ`, then `X ^ (2 * m)` divides the Taylor remainder of `evalPowerSeries`. -/
theorem X_pow_two_mul_dvd_evalPowerSeries_add_sub {Q : R[X][Y]} {φ δ : PowerSeries R} {m : ℕ}
    (hδ : (PowerSeries.X : PowerSeries R) ^ m ∣ δ) :
    (PowerSeries.X : PowerSeries R) ^ (2 * m) ∣ (evalPowerSeries (φ + δ) Q -
      (evalPowerSeries φ Q + evalPowerSeries φ (Polynomial.derivative Q) * δ)) := by
  refine dvd_trans ?_ (sq_dvd_evalPowerSeries_add_sub Q φ δ)
  rw [Nat.two_mul, pow_add, sq]; exact mul_dvd_mul hδ hδ

/-- For `1 ≤ m` and `X ^ m ∣ δ`, `X ^ (m + 1)` divides the Taylor remainder of `evalPowerSeries`. -/
theorem X_pow_succ_dvd_evalPowerSeries_add_sub {Q : R[X][Y]} {φ δ : PowerSeries R} {m : ℕ}
    (hm : 1 ≤ m) (hδ : (PowerSeries.X : PowerSeries R) ^ m ∣ δ) :
    (PowerSeries.X : PowerSeries R) ^ (m + 1) ∣ (evalPowerSeries (φ + δ) Q -
      (evalPowerSeries φ Q + evalPowerSeries φ (Polynomial.derivative Q) * δ)) :=
  dvd_trans (pow_dvd_pow _ (show m + 1 ≤ 2 * m by omega))
    (X_pow_two_mul_dvd_evalPowerSeries_add_sub hδ)
end PowerSeriesEval
section FieldNewton
variable {F : Type*} [Field F]

/-- Single power-series Newton step for `Q : F[X][Y]` at `φ : PowerSeries F`. -/
def newtonStepPowerSeries (Q : F[X][Y]) (φ : PowerSeries F) : PowerSeries F :=
  φ - PowerSeries.C (((Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ))⁻¹) *
    evalPowerSeries φ Q

theorem newtonStepPowerSeries_def (Q : F[X][Y]) :
    newtonStepPowerSeries Q = fun φ ↦
      φ - PowerSeries.C (((Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ))⁻¹) *
        evalPowerSeries φ Q := by rfl

theorem newtonStepPowerSeries_apply (Q : F[X][Y]) (φ : PowerSeries F) :
    newtonStepPowerSeries Q φ =
      φ - PowerSeries.C (((Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ))⁻¹) *
        evalPowerSeries φ Q := by rfl

/-- If `X ^ m ∣ evalPowerSeries φ Q`, then `newtonStepPowerSeries Q φ` agrees with `φ` mod `X^m`. -/
theorem X_pow_dvd_newtonStepPowerSeries_sub {Q : F[X][Y]} {φ : PowerSeries F} {m : ℕ}
    (hdvd : (PowerSeries.X : PowerSeries F) ^ m ∣ evalPowerSeries φ Q) :
    (PowerSeries.X : PowerSeries F) ^ m ∣ (newtonStepPowerSeries Q φ - φ) := by
  rw [newtonStepPowerSeries_apply, sub_sub_cancel_left, dvd_neg]; exact dvd_mul_of_dvd_right hdvd _

/-- One power-series Newton step lifts `X ^ m ∣ evalPowerSeries φ Q` (`1 ≤ m`) to `X ^ (m + 1)`. -/
theorem X_pow_succ_dvd_evalPowerSeries_newtonStep {Q : F[X][Y]} {φ : PowerSeries F} {m : ℕ}
    (hm : 1 ≤ m) (hdvd : (PowerSeries.X : PowerSeries F) ^ m ∣ evalPowerSeries φ Q)
    (hderiv : (Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ) ≠ 0) :
    (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣
      evalPowerSeries (newtonStepPowerSeries Q φ) Q := by
  have ht := sq_dvd_evalPowerSeries_add_sub Q φ (newtonStepPowerSeries Q φ - φ)
  rw [add_sub_cancel] at ht
  refine newton_eval_abstract PowerSeries.C hderiv hm (X_pow_dvd_newtonStepPowerSeries_sub hdvd) ht
    ?_ ?_
  · rw [PowerSeries.X_dvd_iff, map_sub, constantCoeff_evalPowerSeries, PowerSeries.constantCoeff_C,
      sub_self]
  · rw [newtonStepPowerSeries_apply, sub_sub_cancel_left, neg_add_cancel]; exact dvd_zero _

/-- Sharp uniqueness of the power-series Newton step modulo `X ^ (m + 1)`. -/
theorem X_pow_succ_dvd_sub_newtonStepPowerSeries_of_lift {Q : F[X][Y]} {φ φ'' : PowerSeries F}
    {m : ℕ} (hm : 1 ≤ m)
    (hderiv : (Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ) ≠ 0)
    (heval'' : (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣ evalPowerSeries φ'' Q)
    (hsub : (PowerSeries.X : PowerSeries F) ^ m ∣ (φ'' - φ)) :
    (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣ (φ'' - newtonStepPowerSeries Q φ) := by
  have ht := sq_dvd_evalPowerSeries_add_sub Q φ (φ'' - φ); rw [add_sub_cancel] at ht
  refine newton_unique_abstract PowerSeries.C hderiv hm hsub ht ?_ heval'' ?_
  · rw [PowerSeries.X_dvd_iff, map_sub, constantCoeff_evalPowerSeries, PowerSeries.constantCoeff_C,
      sub_self]
  · rw [newtonStepPowerSeries_apply, sub_self]; exact dvd_zero _

/-- Uniqueness corollary modulo `X ^ m` for `newtonStepPowerSeries`. -/
theorem X_pow_dvd_sub_newtonStepPowerSeries_of_lift {Q : F[X][Y]} {φ φ'' : PowerSeries F}
    {m : ℕ} (hm : 1 ≤ m)
    (hderiv : (Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ) ≠ 0)
    (heval'' : (PowerSeries.X : PowerSeries F) ^ (m + 1) ∣ evalPowerSeries φ'' Q)
    (hsub : (PowerSeries.X : PowerSeries F) ^ m ∣ (φ'' - φ)) :
    (PowerSeries.X : PowerSeries F) ^ m ∣ (φ'' - newtonStepPowerSeries Q φ) :=
  dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
    (X_pow_succ_dvd_sub_newtonStepPowerSeries_of_lift hm hderiv heval'' hsub)

private lemma eval_eval_eq_evalEval (P : F[X][Y]) (φ : F[X]) (α : F) :
    (P.eval φ).eval α = P.evalEval α (φ.eval α) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.evalEval_add, h₁, h₂]
  | monomial k g =>
    rw [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.evalEval_mul, Polynomial.evalEval_C,
      Polynomial.evalEval_pow, Polynomial.evalEval_X]

private lemma sq_dvd_eval_add_sub (Q : F[X][Y]) (φ δ : F[X]) :
    δ ^ 2 ∣ (Q.eval (φ + δ) - (Q.eval φ + (Polynomial.derivative Q).eval φ * δ)) := by
  have hid : ∀ (P : F[X][Y]) (ψ : F[X]), P.eval ψ = P.eval₂ (RingHom.id F[X]) ψ := fun P ψ ↦ by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ => rw [Polynomial.eval_add, Polynomial.eval₂_add, h₁, h₂]
    | monomial k g => rw [Polynomial.eval_monomial, Polynomial.eval₂_monomial]; rfl
  rw [hid, hid, hid]; exact sq_dvd_eval₂_add_sub (RingHom.id F[X]) Q φ δ

/-- Shifted univariate polynomial Newton step around `α : F` modulo `(X - C α) ^ (m + 1)`. -/
def newtonStepPoly (Q : F[X][Y]) (α : F) (m : ℕ) (φ : F[X]) : F[X] :=
  (φ - C (((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹) * Q.eval φ) %ₘ ((X - C α) ^ (m + 1))

theorem newtonStepPoly_def (Q : F[X][Y]) (α : F) (m : ℕ) :
    newtonStepPoly Q α m = fun φ ↦
      (φ - C (((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹) * Q.eval φ) %ₘ
        ((X - C α) ^ (m + 1)) := by rfl

theorem newtonStepPoly_apply (Q : F[X][Y]) (α : F) (m : ℕ) (φ : F[X]) :
    newtonStepPoly Q α m φ =
      (φ - C (((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹) * Q.eval φ) %ₘ
        ((X - C α) ^ (m + 1)) := by rfl

private lemma dvd_newtonStepPoly_sub_raw (Q : F[X][Y]) (α : F) (m : ℕ) (φ : F[X]) :
    (X - C α) ^ (m + 1) ∣ (newtonStepPoly Q α m φ -
      (φ - C (((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹) * Q.eval φ)) := by
  set raw := φ - C (((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹) * Q.eval φ
  refine ⟨-(raw /ₘ ((X - C α) ^ (m + 1))), ?_⟩
  have hdiv := Polynomial.modByMonic_add_div raw ((X - C α) ^ (m + 1))
  change raw %ₘ ((X - C α) ^ (m + 1)) - raw = ((X - C α) ^ (m + 1)) * -(raw /ₘ _)
  linear_combination hdiv

/-- The truncated polynomial Newton step has `natDegree` strictly below `m + 1`. -/
theorem natDegree_newtonStepPoly_lt (Q : F[X][Y]) (α : F) (m : ℕ) (φ : F[X]) :
    (newtonStepPoly Q α m φ).natDegree < m + 1 := by
  by_cases h0 : newtonStepPoly Q α m φ = 0
  · simp [h0]
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    have hdeg : ((X - C α) ^ (m + 1)).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
    rw [newtonStepPoly_apply, ← hdeg]
    exact Polynomial.degree_modByMonic_lt _ ((Polynomial.monic_X_sub_C α).pow (m + 1))

/-- The truncated polynomial Newton step has `natDegree ≤ m`. -/
theorem natDegree_newtonStepPoly_le (Q : F[X][Y]) (α : F) (m : ℕ) (φ : F[X]) :
    (newtonStepPoly Q α m φ).natDegree ≤ m :=
  Nat.lt_succ_iff.mp (natDegree_newtonStepPoly_lt Q α m φ)

/-- If `(X - C α) ^ m ∣ Q.eval φ`, `newtonStepPoly Q α m φ` agrees with `φ` mod `(X - C α)^m`. -/
theorem X_sub_C_pow_dvd_newtonStepPoly_sub {Q : F[X][Y]} {α : F} {m : ℕ} {φ : F[X]}
    (hdvd : (X - C α) ^ m ∣ Q.eval φ) :
    (X - C α) ^ m ∣ (newtonStepPoly Q α m φ - φ) := by
  have hmod := dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) (dvd_newtonStepPoly_sub_raw Q α m φ)
  convert dvd_sub hmod (dvd_mul_of_dvd_right hdvd
    (C ((Polynomial.derivative Q).evalEval α (φ.eval α))⁻¹)) using 1; ring

/-- For `1 ≤ m` and `(X - C α) ^ m ∣ Q.eval φ`, `newtonStepPoly Q α m φ` preserves `φ.eval α`. -/
theorem eval_newtonStepPoly {Q : F[X][Y]} {α : F} {m : ℕ} {φ : F[X]} (hm : 1 ≤ m)
    (hdvd : (X - C α) ^ m ∣ Q.eval φ) :
    (newtonStepPoly Q α m φ).eval α = φ.eval α := by
  have hdvd1 : (X - C α) ∣ (newtonStepPoly Q α m φ - φ) := by
    simpa only [pow_one] using
      dvd_trans (pow_dvd_pow (X - C α) hm) (X_sub_C_pow_dvd_newtonStepPoly_sub hdvd)
  have hroot := Polynomial.dvd_iff_isRoot.mp hdvd1
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub] at hroot; exact sub_eq_zero.mp hroot

/-- One shifted polynomial Newton step lifts `(X - C α) ^ m ∣ Q.eval φ` (`1 ≤ m`) to `m + 1`. -/
theorem X_sub_C_pow_succ_dvd_eval_newtonStepPoly {Q : F[X][Y]} {α : F} {m : ℕ} {φ : F[X]}
    (hm : 1 ≤ m) (hdvd : (X - C α) ^ m ∣ Q.eval φ)
    (hderiv : (Polynomial.derivative Q).evalEval α (φ.eval α) ≠ 0) :
    (X - C α) ^ (m + 1) ∣ Q.eval (newtonStepPoly Q α m φ) := by
  have ht := sq_dvd_eval_add_sub Q φ (newtonStepPoly Q α m φ - φ); rw [add_sub_cancel] at ht
  refine newton_eval_abstract C hderiv hm (X_sub_C_pow_dvd_newtonStepPoly_sub hdvd) ht ?_ ?_
  · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      eval_eval_eq_evalEval, Polynomial.eval_C, sub_self]
  · convert dvd_newtonStepPoly_sub_raw Q α m φ using 1; ring

/-- Uniqueness of the shifted polynomial Newton step modulo `(X - C α) ^ (m + 1)`. -/
theorem X_sub_C_pow_succ_dvd_sub_newtonStepPoly {Q : F[X][Y]} {α : F} {m : ℕ} {φ f : F[X]}
    (hm : 1 ≤ m) (hderiv : (Polynomial.derivative Q).evalEval α (φ.eval α) ≠ 0)
    (hf : (X - C α) ^ (m + 1) ∣ Q.eval f) (hsub : (X - C α) ^ m ∣ (f - φ)) :
    (X - C α) ^ (m + 1) ∣ (f - newtonStepPoly Q α m φ) := by
  have ht := sq_dvd_eval_add_sub Q φ (f - φ); rw [add_sub_cancel] at ht
  refine newton_unique_abstract C hderiv hm hsub ht ?_ hf (dvd_newtonStepPoly_sub_raw Q α m φ)
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
    eval_eval_eq_evalEval, Polynomial.eval_C, sub_self]

/-- Iterated polynomial Newton lift around `(α, β) : F × F`. -/
def newtonIterPoly (Q : F[X][Y]) (α β : F) : ℕ → F[X]
  | 0 => C β
  | i + 1 => newtonStepPoly Q α (i + 1) (newtonIterPoly Q α β i)

@[simp, grind =] theorem newtonIterPoly_zero (Q : F[X][Y]) (α β : F) :
    newtonIterPoly Q α β 0 = C β := by rfl

@[simp, grind =] theorem newtonIterPoly_succ (Q : F[X][Y]) (α β : F) (i : ℕ) :
    newtonIterPoly Q α β (i + 1) = newtonStepPoly Q α (i + 1) (newtonIterPoly Q α β i) := by rfl

/-- At step `i`, `newtonIterPoly Q α β i` has `natDegree` strictly below `i + 1`. -/
theorem natDegree_newtonIterPoly_lt (Q : F[X][Y]) (α β : F) :
    ∀ i : ℕ, (newtonIterPoly Q α β i).natDegree < i + 1
  | 0 => by simp
  | i + 1 => natDegree_newtonStepPoly_lt Q α (i + 1) (newtonIterPoly Q α β i)

/-- At step `i`, `newtonIterPoly Q α β i` has `natDegree ≤ i`. -/
theorem natDegree_newtonIterPoly_le (Q : F[X][Y]) (α β : F) (i : ℕ) :
    (newtonIterPoly Q α β i).natDegree ≤ i :=
  Nat.lt_succ_iff.mp (natDegree_newtonIterPoly_lt Q α β i)

private lemma newtonIterPoly_invariants {Q : F[X][Y]} {α β : F} (hQ : Q.evalEval α β = 0)
    (hderiv : (Polynomial.derivative Q).evalEval α β ≠ 0) :
    ∀ i : ℕ, (newtonIterPoly Q α β i).eval α = β ∧
      (X - C α) ^ (i + 1) ∣ Q.eval (newtonIterPoly Q α β i)
  | 0 => ⟨by simp, by
      rw [pow_one, newtonIterPoly_zero, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
        eval_eval_eq_evalEval, Polynomial.eval_C]; exact hQ⟩
  | i + 1 => by
    obtain ⟨heval_i, hdvd_i⟩ := newtonIterPoly_invariants hQ hderiv i
    exact ⟨by rw [newtonIterPoly_succ, eval_newtonStepPoly (Nat.succ_pos i) hdvd_i, heval_i],
      by rw [newtonIterPoly_succ]; exact
        X_sub_C_pow_succ_dvd_eval_newtonStepPoly (Nat.succ_pos i) hdvd_i (by rwa [heval_i])⟩

/-- From a simple fiber root `(α, β)`, `(X - C α) ^ (i + 1) ∣ Q.eval (newtonIterPoly Q α β i)`. -/
theorem X_sub_C_pow_dvd_eval_newtonIterPoly {Q : F[X][Y]} {α β : F} (hQ : Q.evalEval α β = 0)
    (hderiv : (Polynomial.derivative Q).evalEval α β ≠ 0) (i : ℕ) :
    (X - C α) ^ (i + 1) ∣ Q.eval (newtonIterPoly Q α β i) :=
  (newtonIterPoly_invariants hQ hderiv i).2

/-- Exact polynomial root recovery via iterated shifted Newton lifting: if `(α, β)` is a simple
fiber root of `Q` and `f : F[X]` satisfies `Q.eval f = 0`, `f.eval α = β`, and
`f = 0 ∨ f.natDegree < k`, then `newtonIterPoly Q α β (k - 1) = f`. -/
theorem newtonIterPoly_eq_of_eval_eq_zero {Q : F[X][Y]} {α β : F} {f : F[X]} {k : ℕ}
    (hQ : Q.evalEval α β = 0) (hderiv : (Polynomial.derivative Q).evalEval α β ≠ 0)
    (hf_eval : Q.eval f = 0) (hf_α : f.eval α = β) (hf_deg : f = 0 ∨ f.natDegree < k) :
    newtonIterPoly Q α β (k - 1) = f := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hf_deg with rfl | hlt
    · simp only [Polynomial.eval_zero] at hf_α; subst hf_α; simp
    · exact absurd hlt (Nat.not_lt_zero _)
  · have hdvd_all : ∀ i : ℕ, (X - C α) ^ (i + 1) ∣ (f - newtonIterPoly Q α β i) := fun i ↦ by
      induction i with
      | zero =>
        rw [pow_one, newtonIterPoly_zero, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, hf_α, sub_self]
      | succ j ih =>
        obtain ⟨heval_j, _⟩ := newtonIterPoly_invariants hQ hderiv j; rw [newtonIterPoly_succ]
        exact X_sub_C_pow_succ_dvd_sub_newtonStepPoly (Nat.succ_pos j)
          (by rwa [heval_j]) (by simp [hf_eval]) ih
    have hdvd_k : (X - C α) ^ k ∣ (f - newtonIterPoly Q α β (k - 1)) := by
      simpa [Nat.sub_add_cancel hk] using hdvd_all (k - 1)
    have hf_lt : f.natDegree < k := hf_deg.elim (fun h ↦ by simpa [h] using hk) id
    have hiter_lt : (newtonIterPoly Q α β (k - 1)).natDegree < k := by
      simpa [Nat.sub_add_cancel hk] using natDegree_newtonIterPoly_lt Q α β (k - 1)
    by_contra hne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_k (sub_ne_zero.mpr (Ne.symm hne))
    have hpow_deg : ((X - C α) ^ k).natDegree = k := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hsub_lt := (Polynomial.natDegree_sub_le f _).trans_lt (max_lt hf_lt hiter_lt); omega

end FieldNewton

section QuadraticHensel
variable {R : Type*} [CommRing R]

/-- Single quadratic Hensel lifting step in a commutative ring `R`, simultaneously updating
factors `(g, h) ↦ (g', h')` and Bézout multipliers `(a, b) ↦ (a', b')`. -/
def henselQuadStep (P g h a b : R) : R × R × R × R :=
  let e := P - g * h; let g' := g + b * e; let h' := h + a * e; let q := a * g' + b * h' - 1
  (g', h', a - a * q, b - b * q)

theorem henselQuadStep_def (P g h a b : R) :
    henselQuadStep P g h a b =
      let e := P - g * h; let g' := g + b * e; let h' := h + a * e; let q := a * g' + b * h' - 1
      (g', h', a - a * q, b - b * q) := by rfl

@[simp, grind =] theorem henselQuadStep_fst (P g h a b : R) :
    (henselQuadStep P g h a b).1 = g + b * (P - g * h) := by rfl

@[simp, grind =] theorem henselQuadStep_snd_fst (P g h a b : R) :
    (henselQuadStep P g h a b).2.1 = h + a * (P - g * h) := by rfl

@[simp, grind =] theorem henselQuadStep_snd_snd_fst (P g h a b : R) :
    (henselQuadStep P g h a b).2.2.1 =
      a - a * (a * (g + b * (P - g * h)) + b * (h + a * (P - g * h)) - 1) := by rfl

@[simp, grind =] theorem henselQuadStep_snd_snd_snd (P g h a b : R) :
    (henselQuadStep P g h a b).2.2.2 =
      b - b * (a * (g + b * (P - g * h)) + b * (h + a * (P - g * h)) - 1) := by rfl

private lemma mul_mem_pow_two_mul {I : Ideal R} {m : ℕ} {x y : R} (hx : x ∈ I ^ m)
    (hy : y ∈ I ^ m) : x * y ∈ I ^ (2 * m) := by
  rw [Nat.two_mul, pow_add]; exact Ideal.mul_mem_mul hx hy

/-- Quadratic Hensel lifting modulo powers of an ideal `I : Ideal R`. -/
theorem henselQuadStep_mem_pow {I : Ideal R} {m : ℕ} {P g h a b : R}
    (he : P - g * h ∈ I ^ m) (hbez : a * g + b * h - 1 ∈ I ^ m) :
    let t := henselQuadStep P g h a b
    P - t.1 * t.2.1 ∈ I ^ (2 * m) ∧ t.1 - g ∈ I ^ m ∧ t.2.1 - h ∈ I ^ m ∧
      t.2.2.1 * t.1 + t.2.2.2 * t.2.1 - 1 ∈ I ^ (2 * m) := by
  dsimp only [henselQuadStep]
  have hq : a * (g + b * (P - g * h)) + b * (h + a * (P - g * h)) - 1 ∈ I ^ m := by
    convert add_mem hbez (Ideal.mul_mem_left _ (2 * a * b) he) using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert neg_mem (add_mem (mul_mem_pow_two_mul hbez he)
      (Ideal.mul_mem_left _ (a * b) (mul_mem_pow_two_mul he he))) using 1; ring
  · rw [add_sub_cancel_left]; exact Ideal.mul_mem_left _ b he
  · rw [add_sub_cancel_left]; exact Ideal.mul_mem_left _ a he
  · convert neg_mem (mul_mem_pow_two_mul hq hq) using 1; ring

/-- Uniqueness of quadratic Hensel lifting up to `1 + I ^ m` units modulo `I ^ (2 * m)`. -/
theorem henselQuadStep_unique {I : Ideal R} {m : ℕ} {P g h a b g_star h_star : R}
    (he : P - g * h ∈ I ^ m) (hbez : a * g + b * h - 1 ∈ I ^ m)
    (hP_star : P - g_star * h_star ∈ I ^ (2 * m))
    (hg_star : g_star - g ∈ I ^ m) (hh_star : h_star - h ∈ I ^ m) :
    let t := henselQuadStep P g h a b
    let u := t.2.2.1 * (g_star - t.1) - t.2.2.2 * (h_star - t.2.1)
    u ∈ I ^ m ∧ g_star - t.1 * (1 + u) ∈ I ^ (2 * m) ∧ h_star - t.2.1 * (1 - u) ∈ I ^ (2 * m) := by
  obtain ⟨hP', hg', hh', hbez'⟩ := henselQuadStep_mem_pow he hbez
  dsimp only at hP' hg' hh' hbez' ⊢; set t := henselQuadStep P g h a b
  have hdg : g_star - t.1 ∈ I ^ m := by convert sub_mem hg_star hg' using 1; ring
  have hdh : h_star - t.2.1 ∈ I ^ m := by convert sub_mem hh_star hh' using 1; ring
  have hs : t.1 * (h_star - t.2.1) + t.2.1 * (g_star - t.1) ∈ I ^ (2 * m) := by
    convert sub_mem (sub_mem hP' hP_star) (mul_mem_pow_two_mul hdg hdh) using 1; ring
  refine ⟨sub_mem (Ideal.mul_mem_left _ _ hdg) (Ideal.mul_mem_left _ _ hdh), ?_, ?_⟩
  · convert sub_mem (Ideal.mul_mem_left _ t.2.2.2 hs)
      (Ideal.mul_mem_right (g_star - t.1) _ hbez') using 1; ring
  · convert sub_mem (Ideal.mul_mem_left _ t.2.2.1 hs)
      (Ideal.mul_mem_right (h_star - t.2.1) _ hbez') using 1; ring

/-- Principal bivariate ideal `⟨(bivarX - C (C α)) ^ m⟩` in `R[X][Y]`. -/
def bivarXIdeal (α : R) (m : ℕ) : Ideal R[X][Y] := Ideal.span {(bivarX - C (C α)) ^ m}

theorem bivarXIdeal_def (α : R) (m : ℕ) :
    bivarXIdeal α m = Ideal.span {(bivarX - C (C α)) ^ m} := by rfl

@[simp, grind =] theorem mem_bivarXIdeal_iff {α : R} {m : ℕ} {Q : R[X][Y]} :
    Q ∈ bivarXIdeal α m ↔ C ((X - C α) ^ m) ∣ Q := by
  rw [bivarXIdeal_def, bivarX_def, ← map_sub, ← map_pow, Ideal.mem_span_singleton]

@[simp, grind =] theorem bivarXIdeal_one_pow (α : R) (m : ℕ) :
    (bivarXIdeal α 1) ^ m = bivarXIdeal α m := by
  rw [bivarXIdeal_def, pow_one, Ideal.span_singleton_pow, ← bivarXIdeal_def]

/-- Monotonicity of `bivarXIdeal α m` in the exponent `m`. -/
theorem bivarXIdeal_antitone (α : R) {m n : ℕ} (hmn : m ≤ n) :
    bivarXIdeal α n ≤ bivarXIdeal α m := fun _ hQ ↦ by
  rw [mem_bivarXIdeal_iff] at hQ ⊢; obtain ⟨q, hq⟩ := pow_dvd_pow (X - C α) hmn
  exact dvd_trans ⟨C q, by rw [hq, map_mul]⟩ hQ

/-- Iterated quadratic Hensel lifting on `R[X][Y]`. -/
def henselQuadIter (P g₀ h₀ a₀ b₀ : R[X][Y]) : ℕ → R[X][Y] × R[X][Y] × R[X][Y] × R[X][Y]
  | 0 => (g₀, h₀, a₀, b₀)
  | i + 1 => let t := henselQuadIter P g₀ h₀ a₀ b₀ i; henselQuadStep P t.1 t.2.1 t.2.2.1 t.2.2.2

@[simp, grind =] theorem henselQuadIter_zero (P g₀ h₀ a₀ b₀ : R[X][Y]) :
    henselQuadIter P g₀ h₀ a₀ b₀ 0 = (g₀, h₀, a₀, b₀) := by rfl

@[simp, grind =] theorem henselQuadIter_succ (P g₀ h₀ a₀ b₀ : R[X][Y]) (i : ℕ) :
    henselQuadIter P g₀ h₀ a₀ b₀ (i + 1) =
      let t := henselQuadIter P g₀ h₀ a₀ b₀ i; henselQuadStep P t.1 t.2.1 t.2.2.1 t.2.2.2 := by rfl

/-- Congruence invariants of `henselQuadIter` modulo `bivarXIdeal α (2 ^ i)`. -/
theorem henselQuadIter_mem_bivarXIdeal {α : R} {P g₀ h₀ a₀ b₀ : R[X][Y]}
    (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1) (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1) :
    ∀ i : ℕ, let t := henselQuadIter P g₀ h₀ a₀ b₀ i
      P - t.1 * t.2.1 ∈ bivarXIdeal α (2 ^ i) ∧
        t.2.2.1 * t.1 + t.2.2.2 * t.2.1 - 1 ∈ bivarXIdeal α (2 ^ i)
  | 0 => ⟨by simpa using hP₀, by simpa using hbez₀⟩
  | i + 1 => by
    obtain ⟨hPi, hbezi⟩ := henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ i
    rw [← bivarXIdeal_one_pow] at hPi hbezi
    obtain ⟨hP', _, _, hbez'⟩ := henselQuadStep_mem_pow hPi hbezi
    rw [bivarXIdeal_one_pow, ← pow_succ'] at hP' hbez'; exact ⟨hP', hbez'⟩

/-- Stepwise Cauchy congruence of `henselQuadIter` modulo `bivarXIdeal α (2 ^ (i - 1))`. -/
theorem henselQuadIter_sub_pred_mem_bivarXIdeal {α : R} {P g₀ h₀ a₀ b₀ : R[X][Y]}
    (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1) (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1)
    {i : ℕ} (hi : 1 ≤ i) :
    let ti := henselQuadIter P g₀ h₀ a₀ b₀ i; let tpred := henselQuadIter P g₀ h₀ a₀ b₀ (i - 1)
    ti.1 - tpred.1 ∈ bivarXIdeal α (2 ^ (i - 1)) ∧
      ti.2.1 - tpred.2.1 ∈ bivarXIdeal α (2 ^ (i - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨hPk, hbezk⟩ := henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ k
  rw [← bivarXIdeal_one_pow] at hPk hbezk
  obtain ⟨_, hg', hh', _⟩ := henselQuadStep_mem_pow hPk hbezk
  rw [bivarXIdeal_one_pow] at hg' hh'; exact ⟨hg', hh'⟩

/-- Base congruence of `henselQuadIter`: `g_i - g₀` and `h_i - h₀` lie in `bivarXIdeal α 1`. -/
theorem henselQuadIter_sub_zero_mem_bivarXIdeal {α : R} {P g₀ h₀ a₀ b₀ : R[X][Y]}
    (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1) (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1) :
    ∀ i : ℕ, (henselQuadIter P g₀ h₀ a₀ b₀ i).1 - g₀ ∈ bivarXIdeal α 1 ∧
      (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 - h₀ ∈ bivarXIdeal α 1
  | 0 => by simp [zero_mem]
  | i + 1 => by
    obtain ⟨hgi, hhi⟩ := henselQuadIter_sub_zero_mem_bivarXIdeal hP₀ hbez₀ i
    obtain ⟨hdg, hdh⟩ := henselQuadIter_sub_pred_mem_bivarXIdeal hP₀ hbez₀ (Nat.le_add_left 1 i)
    change (henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)).1 -
      (henselQuadIter P g₀ h₀ a₀ b₀ i).1 ∈ bivarXIdeal α (2 ^ i) at hdg
    change (henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)).2.1 -
      (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 ∈ bivarXIdeal α (2 ^ i) at hdh
    have hle := bivarXIdeal_antitone α (Nat.one_le_pow i 2 (by decide))
    exact ⟨by convert add_mem (hle hdg) hgi using 1; ring,
      by convert add_mem (hle hdh) hhi using 1; ring⟩

private lemma totDeg_henselQuadStep_le {P g h a b : R[X][Y]} {B : ℕ} (hP : totDeg P ≤ B)
    (hg : totDeg g ≤ B) (hh : totDeg h ≤ B) (ha : totDeg a ≤ B) (hb : totDeg b ≤ B) :
    let t := henselQuadStep P g h a b
    totDeg t.1 ≤ 3 * B ∧ totDeg t.2.1 ≤ 3 * B ∧
      totDeg t.2.2.1 ≤ 5 * B ∧ totDeg t.2.2.2 ≤ 5 * B := by
  have he : totDeg (P - g * h) ≤ 2 * B :=
    (totDeg_sub_le P (g * h)).trans (max_le (by omega) ((totDeg_mul_le g h).trans (by omega)))
  have hg' : totDeg (g + b * (P - g * h)) ≤ 3 * B :=
    (totDeg_add_le _ _).trans (max_le (by omega) ((totDeg_mul_le _ _).trans (by omega)))
  have hh' : totDeg (h + a * (P - g * h)) ≤ 3 * B :=
    (totDeg_add_le _ _).trans (max_le (by omega) ((totDeg_mul_le _ _).trans (by omega)))
  have hq : totDeg (a * (g + b * (P - g * h)) + b * (h + a * (P - g * h)) - 1) ≤ 4 * B :=
    (totDeg_sub_le _ 1).trans (max_le ((totDeg_add_le _ _).trans
      (max_le ((totDeg_mul_le _ _).trans (by omega)) ((totDeg_mul_le _ _).trans (by omega))))
      (by rw [totDeg_one]; omega))
  exact ⟨hg', hh',
    (totDeg_sub_le _ _).trans (max_le (by omega) ((totDeg_mul_le _ _).trans (by omega))),
    (totDeg_sub_le _ _).trans (max_le (by omega) ((totDeg_mul_le _ _).trans (by omega)))⟩

/-- Explicit total-degree bound `d * 5 ^ i` for all four components of `henselQuadIter`. -/
theorem totDeg_henselQuadIter_le {P g₀ h₀ a₀ b₀ : R[X][Y]} {d : ℕ}
    (hdP : totDeg P ≤ d) (hdg₀ : totDeg g₀ ≤ d) (hdh₀ : totDeg h₀ ≤ d)
    (hda₀ : totDeg a₀ ≤ d) (hdb₀ : totDeg b₀ ≤ d) :
    ∀ i : ℕ, let t := henselQuadIter P g₀ h₀ a₀ b₀ i
      totDeg t.1 ≤ d * 5 ^ i ∧ totDeg t.2.1 ≤ d * 5 ^ i ∧
        totDeg t.2.2.1 ≤ d * 5 ^ i ∧ totDeg t.2.2.2 ≤ d * 5 ^ i
  | 0 => by simp [hdg₀, hdh₀, hda₀, hdb₀]
  | i + 1 => by
    obtain ⟨hgi, hhi, hai, hbi⟩ := totDeg_henselQuadIter_le hdP hdg₀ hdh₀ hda₀ hdb₀ i
    have hPi := hdP.trans (Nat.le_mul_of_pos_right d (Nat.one_le_pow i 5 (by decide)))
    obtain ⟨hg', hh', ha', hb'⟩ := totDeg_henselQuadStep_le hPi hgi hhi hai hbi
    have hpow : d * 5 ^ (i + 1) = 5 * (d * 5 ^ i) := by ring
    exact ⟨hg'.trans (by omega), hh'.trans (by omega), ha'.trans_eq hpow.symm,
      hb'.trans_eq hpow.symm⟩

private def henselUnitStepU (P g₀ h₀ a₀ b₀ : R[X][Y]) (g' h' : ℕ → R[X][Y]) (i : ℕ)
    (W M : R[X][Y]) : R[X][Y] :=
  let t := henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)
  t.2.2.1 * (g' (i + 1) * (M * (2 - W * M)) - t.1) - t.2.2.2 * (h' (i + 1) * W - t.2.1)

private def henselUnitWM (P g₀ h₀ a₀ b₀ : R[X][Y]) (g' h' : ℕ → R[X][Y]) :
    ℕ → R[X][Y] × R[X][Y]
  | 0 => (1, 1)
  | i + 1 =>
    let wm := henselUnitWM P g₀ h₀ a₀ b₀ g' h' i
    let u := henselUnitStepU P g₀ h₀ a₀ b₀ g' h' i wm.1 wm.2
    (wm.1 * (1 + u), wm.2 * (2 - wm.1 * wm.2) * (1 - u))

private lemma henselUnit_deg_arith {d D i nW nM nu nWu nMu : ℕ}
    (hu : nu ≤ d * 5 ^ (i + 1) + max (D + 2 * nM + nW) (d * 5 ^ (i + 1)))
    (hWu : nWu ≤ nW + nu) (hMu : nMu ≤ 2 * nM + nW + nu)
    (hdeg : (i = 0 ∧ nW = 0 ∧ nM = 0) ∨
      (1 ≤ i ∧ 2 * nW ≤ 3 * (d + D) * 10 ^ i ∧ 2 * nM ≤ 3 * (d + D) * 10 ^ i)) :
    nu ≤ (d + D) * 10 ^ (i + 1) ∧ 2 * nWu ≤ 3 * (d + D) * 10 ^ (i + 1) ∧
      2 * nMu ≤ 3 * (d + D) * 10 ^ (i + 1) := by
  rcases hdeg with ⟨rfl, rfl, rfl⟩ | ⟨hi_pos, hW_le, hM_le⟩
  · have hmax : max (D + 2 * 0 + 0) (d * 5 ^ 1) ≤ D + 5 * d := max_le (by omega) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi_pos
    have h5_le_10 : 5 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k
    have h1_le_10 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    have h10k : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    have hpow5 : 2 * (d * 5 ^ (k + 1 + 1)) ≤ 5 * ((d + D) * 10 ^ (k + 1)) := by
      have : 2 * 5 ^ (k + 1 + 1) = 50 * 5 ^ k := by ring
      nlinarith
    have h2D : 2 * D ≤ (d + D) * 10 ^ (k + 1) := by nlinarith
    have hW' : 2 * nW ≤ 3 * ((d + D) * 10 ^ (k + 1)) := by linear_combination hW_le
    have hM' : 2 * nM ≤ 3 * ((d + D) * 10 ^ (k + 1)) := by linear_combination hM_le
    have hmax2 : 2 * max (D + 2 * nM + nW) (d * 5 ^ (k + 1 + 1)) ≤
        10 * ((d + D) * 10 ^ (k + 1)) := by
      rcases le_total (D + 2 * nM + nW) (d * 5 ^ (k + 1 + 1)) with hle | hle <;>
        [rw [max_eq_right hle]; rw [max_eq_left hle]] <;> omega
    have hpow10 : (d + D) * 10 ^ (k + 1 + 1) = 10 * ((d + D) * 10 ^ (k + 1)) := by ring
    have h3pow10 : 3 * (d + D) * 10 ^ (k + 1 + 1) = 30 * ((d + D) * 10 ^ (k + 1)) := by ring
    exact ⟨by omega, by omega, by omega⟩

/-- Bounded-degree unit equivalence for coherent Hensel factorization sequences: any sequence
`(g' i, h' i)` of `totDeg ≤ D` coherent modulo `bivarXIdeal α (2 ^ i)` and agreeing with `(g₀, h₀)`
modulo `bivarXIdeal α 1` differs from `henselQuadIter P g₀ h₀ a₀ b₀ i` by partial-product units
`∏ j < i, (1 + u j)` and inverse multipliers `M i` of total degree `≤ 2 * (d + D) * 10 ^ i`, with
increments `u i ∈ bivarXIdeal α (2 ^ i)` of total degree `≤ (d + D) * 10 ^ (i + 1)`. -/
theorem exists_henselQuadIter_unit_factors {α : R} {P g₀ h₀ a₀ b₀ : R[X][Y]} {d D : ℕ}
    {g' h' : ℕ → R[X][Y]} (hP₀ : P - g₀ * h₀ ∈ bivarXIdeal α 1)
    (hbez₀ : a₀ * g₀ + b₀ * h₀ - 1 ∈ bivarXIdeal α 1)
    (hdP : totDeg P ≤ d) (hdg₀ : totDeg g₀ ≤ d) (hdh₀ : totDeg h₀ ≤ d)
    (hda₀ : totDeg a₀ ≤ d) (hdb₀ : totDeg b₀ ≤ d)
    (hdg' : ∀ i, totDeg (g' i) ≤ D) (hdh' : ∀ i, totDeg (h' i) ≤ D)
    (hP' : ∀ i, P - g' i * h' i ∈ bivarXIdeal α (2 ^ i))
    (hstep_g' : ∀ i, g' (i + 1) - g' i ∈ bivarXIdeal α (2 ^ i))
    (hstep_h' : ∀ i, h' (i + 1) - h' i ∈ bivarXIdeal α (2 ^ i))
    (hbase_g' : g' 0 - g₀ ∈ bivarXIdeal α 1) (hbase_h' : h' 0 - h₀ ∈ bivarXIdeal α 1) :
    ∃ u M : ℕ → R[X][Y], ∀ i : ℕ,
      let t := henselQuadIter P g₀ h₀ a₀ b₀ i; let W := ∏ j ∈ Finset.range i, (1 + u j)
      u i ∈ bivarXIdeal α (2 ^ i) ∧ totDeg (u i) ≤ (d + D) * 10 ^ (i + 1) ∧
        totDeg W ≤ 2 * (d + D) * 10 ^ i ∧ totDeg (M i) ≤ 2 * (d + D) * 10 ^ i ∧
        W * M i - 1 ∈ bivarXIdeal α (2 ^ i) ∧ g' i - t.1 * W ∈ bivarXIdeal α (2 ^ i) ∧
        h' i - t.2.1 * M i ∈ bivarXIdeal α (2 ^ i) ∧ h' i * W - t.2.1 ∈ bivarXIdeal α (2 ^ i) := by
  have hstep_congr : ∀ (i : ℕ) {W M : R[X][Y]}, W * M - 1 ∈ bivarXIdeal α (2 ^ i) →
      g' i - (henselQuadIter P g₀ h₀ a₀ b₀ i).1 * W ∈ bivarXIdeal α (2 ^ i) →
      h' i * W - (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 ∈ bivarXIdeal α (2 ^ i) →
      let u_i := henselUnitStepU P g₀ h₀ a₀ b₀ g' h' i W M
      let t' := henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)
      u_i ∈ bivarXIdeal α (2 ^ i) ∧
        (W * (1 + u_i)) * (M * (2 - W * M) * (1 - u_i)) - 1 ∈ bivarXIdeal α (2 ^ (i + 1)) ∧
        g' (i + 1) - t'.1 * (W * (1 + u_i)) ∈ bivarXIdeal α (2 ^ (i + 1)) ∧
        h' (i + 1) - t'.2.1 * (M * (2 - W * M) * (1 - u_i)) ∈ bivarXIdeal α (2 ^ (i + 1)) ∧
        h' (i + 1) * (W * (1 + u_i)) - t'.2.1 ∈ bivarXIdeal α (2 ^ (i + 1)) := by
    intro i W M hWM hg_i hhW_i; dsimp only; set I := bivarXIdeal α 1; set m := 2 ^ i
    have hIm : bivarXIdeal α m = I ^ m := (bivarXIdeal_one_pow α m).symm
    have hI2m : bivarXIdeal α (2 ^ (i + 1)) = I ^ (2 * m) := by
      rw [pow_succ', ← bivarXIdeal_one_pow]
    obtain ⟨hP_i, hbez_i⟩ := henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ i
    have hP'_next := hP' (i + 1); have hsg := hstep_g' i; have hsh := hstep_h' i
    rw [hIm] at hWM hg_i hhW_i hsg hsh hP_i hbez_i; rw [hI2m] at hP'_next; set Mt := M * (2 - W * M)
    have hWMt : W * Mt - 1 ∈ I ^ (2 * m) := by
      convert neg_mem (mul_mem_pow_two_mul hWM hWM) using 1; simp only [Mt]; ring
    have hMd : Mt - M ∈ I ^ m := by
      convert neg_mem (Ideal.mul_mem_left _ M hWM) using 1; simp only [Mt]; ring
    have hPt : P - (g' (i + 1) * Mt) * (h' (i + 1) * W) ∈ I ^ (2 * m) := by
      convert sub_mem hP'_next (Ideal.mul_mem_left _ (g' (i + 1) * h' (i + 1)) hWMt) using 1; ring
    have hgt : g' (i + 1) * Mt - (henselQuadIter P g₀ h₀ a₀ b₀ i).1 ∈ I ^ m := by
      convert add_mem (add_mem (add_mem (Ideal.mul_mem_left _ (g' (i + 1)) hMd)
        (Ideal.mul_mem_right M _ hsg)) (Ideal.mul_mem_right M _ hg_i))
        (Ideal.mul_mem_left _ (henselQuadIter P g₀ h₀ a₀ b₀ i).1 hWM) using 1; ring
    have hht : h' (i + 1) * W - (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 ∈ I ^ m := by
      convert add_mem (Ideal.mul_mem_right W _ hsh) hhW_i using 1; ring
    obtain ⟨hu_mem, hg_u, hh_u⟩ := henselQuadStep_unique hP_i hbez_i hPt hgt hht
    set u_i := henselUnitStepU P g₀ h₀ a₀ b₀ g' h' i W M
    set t' := henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)
    change u_i ∈ I ^ m at hu_mem; change g' (i + 1) * Mt - t'.1 * (1 + u_i) ∈ I ^ (2 * m) at hg_u
    change h' (i + 1) * W - t'.2.1 * (1 - u_i) ∈ I ^ (2 * m) at hh_u
    rw [hIm, hI2m]; refine ⟨hu_mem, ?_, ?_, ?_, ?_⟩
    · convert sub_mem (Ideal.mul_mem_right (1 - u_i * u_i) _ hWMt)
        (mul_mem_pow_two_mul hu_mem hu_mem) using 1; ring
    · convert sub_mem (Ideal.mul_mem_left _ W hg_u)
        (Ideal.mul_mem_left _ (g' (i + 1)) hWMt) using 1; ring
    · convert sub_mem (Ideal.mul_mem_left _ Mt hh_u)
        (Ideal.mul_mem_left _ (h' (i + 1)) hWMt) using 1; ring
    · convert sub_mem (Ideal.mul_mem_left _ (1 + u_i) hh_u)
        (Ideal.mul_mem_left _ t'.2.1 (mul_mem_pow_two_mul hu_mem hu_mem)) using 1; ring
  have h20 : totDeg (2 : R[X][Y]) = 0 := by
    rw [← map_ofNat C 2, totDeg_C, ← map_ofNat C 2, Polynomial.natDegree_C]
  have hstep_deg : ∀ (i : ℕ) (W M : R[X][Y]),
      ((i = 0 ∧ totDeg W = 0 ∧ totDeg M = 0) ∨
        (1 ≤ i ∧ 2 * totDeg W ≤ 3 * (d + D) * 10 ^ i ∧ 2 * totDeg M ≤ 3 * (d + D) * 10 ^ i)) →
      let u_i := henselUnitStepU P g₀ h₀ a₀ b₀ g' h' i W M
      totDeg u_i ≤ (d + D) * 10 ^ (i + 1) ∧
        2 * totDeg (W * (1 + u_i)) ≤ 3 * (d + D) * 10 ^ (i + 1) ∧
        2 * totDeg (M * (2 - W * M) * (1 - u_i)) ≤ 3 * (d + D) * 10 ^ (i + 1) := by
    intro i W M hdeg; dsimp only
    have hMt : totDeg (M * (2 - W * M)) ≤ 2 * totDeg M + totDeg W := by
      have h2 : totDeg (2 - W * M) ≤ totDeg W + totDeg M :=
        (totDeg_sub_le 2 (W * M)).trans (max_le (by rw [h20]; omega) (totDeg_mul_le W M))
      have := totDeg_mul_le M (2 - W * M); omega
    obtain ⟨hdg_n, hdh_n, hda_n, hdb_n⟩ := totDeg_henselQuadIter_le hdP hdg₀ hdh₀ hda₀ hdb₀ (i + 1)
    have h_g' := hdg' (i + 1); have h_h' := hdh' (i + 1)
    set u_i := henselUnitStepU P g₀ h₀ a₀ b₀ g' h' i W M
    have hu_le : totDeg u_i ≤ d * 5 ^ (i + 1) +
        max (D + 2 * totDeg M + totDeg W) (d * 5 ^ (i + 1)) := by
      set B := max (D + 2 * totDeg M + totDeg W) (d * 5 ^ (i + 1))
      have hs1 : totDeg (g' (i + 1) * (M * (2 - W * M)) -
          (henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)).1) ≤ B :=
        (totDeg_sub_le _ _).trans (max_le ((totDeg_mul_le _ _).trans (by omega)) (by omega))
      have hs2 : totDeg (h' (i + 1) * W - (henselQuadIter P g₀ h₀ a₀ b₀ (i + 1)).2.1) ≤ B :=
        (totDeg_sub_le _ _).trans (max_le ((totDeg_mul_le _ _).trans (by omega)) (by omega))
      exact (totDeg_sub_le _ _).trans (max_le ((totDeg_mul_le _ _).trans (by omega))
        ((totDeg_mul_le _ _).trans (by omega)))
    have h1pu : totDeg (1 + u_i) ≤ totDeg u_i :=
      (totDeg_add_le 1 u_i).trans (max_le (by rw [totDeg_one]; exact Nat.zero_le _) le_rfl)
    have h1mu : totDeg (1 - u_i) ≤ totDeg u_i :=
      (totDeg_sub_le 1 u_i).trans (max_le (by rw [totDeg_one]; exact Nat.zero_le _) le_rfl)
    have hWu : totDeg (W * (1 + u_i)) ≤ totDeg W + totDeg u_i :=
      (totDeg_mul_le _ _).trans (Nat.add_le_add_left h1pu _)
    have hMu : totDeg (M * (2 - W * M) * (1 - u_i)) ≤ 2 * totDeg M + totDeg W + totDeg u_i := by
      have := totDeg_mul_le (M * (2 - W * M)) (1 - u_i); omega
    exact henselUnit_deg_arith hu_le hWu hMu hdeg
  let wm := henselUnitWM P g₀ h₀ a₀ b₀ g' h'
  let u : ℕ → R[X][Y] := fun i ↦ henselUnitStepU P g₀ h₀ a₀ b₀ g' h' i (wm i).1 (wm i).2
  let M : ℕ → R[X][Y] := fun i ↦ (wm i).2
  have hW_eq : ∀ i : ℕ, (wm i).1 = ∏ j ∈ Finset.range i, (1 + u j) := fun i ↦ by
    induction i with
    | zero => simp [wm, henselUnitWM]
    | succ k ih =>
      change (wm k).1 * (1 + u k) = ∏ j ∈ Finset.range (k + 1), (1 + u j)
      rw [Finset.prod_range_succ, ih]
  have hall : ∀ i : ℕ,
      ((i = 0 ∧ totDeg (wm i).1 = 0 ∧ totDeg (wm i).2 = 0) ∨
        (1 ≤ i ∧ 2 * totDeg (wm i).1 ≤ 3 * (d + D) * 10 ^ i ∧
          2 * totDeg (wm i).2 ≤ 3 * (d + D) * 10 ^ i)) ∧
      (wm i).1 * (wm i).2 - 1 ∈ bivarXIdeal α (2 ^ i) ∧
      g' i - (henselQuadIter P g₀ h₀ a₀ b₀ i).1 * (wm i).1 ∈ bivarXIdeal α (2 ^ i) ∧
      h' i - (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 * (wm i).2 ∈ bivarXIdeal α (2 ^ i) ∧
      h' i * (wm i).1 - (henselQuadIter P g₀ h₀ a₀ b₀ i).2.1 ∈ bivarXIdeal α (2 ^ i) := fun i ↦ by
    induction i with
    | zero =>
      exact ⟨Or.inl ⟨rfl, by simp [wm, henselUnitWM], by simp [wm, henselUnitWM]⟩,
        by simp [wm, henselUnitWM, zero_mem], by simpa [wm, henselUnitWM] using hbase_g',
        by simpa [wm, henselUnitWM] using hbase_h', by simpa [wm, henselUnitWM] using hbase_h'⟩
    | succ k ih =>
      obtain ⟨hdeg_k, hWM_k, hg_k, _, hhW_k⟩ := ih
      obtain ⟨_, hWM', hg', hh', hhW'⟩ := hstep_congr k hWM_k hg_k hhW_k
      obtain ⟨_, hW_d, hM_d⟩ := hstep_deg k (wm k).1 (wm k).2 hdeg_k
      exact ⟨Or.inr ⟨Nat.succ_pos k, hW_d, hM_d⟩, hWM', hg', hh', hhW'⟩
  refine ⟨u, M, fun i ↦ ?_⟩; obtain ⟨hdeg_i, hWM_i, hg_i, hh_i, hhW_i⟩ := hall i
  have hu_mem := (hstep_congr i hWM_i hg_i hhW_i).1
  have hu_deg := (hstep_deg i (wm i).1 (wm i).2 hdeg_i).1
  have h34 : 3 * (d + D) * 10 ^ i ≤ 2 * (2 * (d + D) * 10 ^ i) := by
    have : 4 * ((d + D) * 10 ^ i) = 2 * (2 * (d + D) * 10 ^ i) := by ring
    have : 3 * (d + D) * 10 ^ i = 3 * ((d + D) * 10 ^ i) := by ring
    omega
  have hW_deg : totDeg (∏ j ∈ Finset.range i, (1 + u j) : R[X][Y]) ≤ 2 * (d + D) * 10 ^ i := by
    rw [← hW_eq i]; rcases hdeg_i with ⟨_, h0, _⟩ | ⟨_, hle, _⟩ <;> [rw [h0]; skip] <;> omega
  have hM_deg : totDeg (M i) ≤ 2 * (d + D) * 10 ^ i := by
    change totDeg (wm i).2 ≤ _
    rcases hdeg_i with ⟨_, _, h0⟩ | ⟨_, _, hle⟩ <;> [rw [h0]; skip] <;> omega
  rw [hW_eq i] at hWM_i hg_i hhW_i
  exact ⟨hu_mem, hu_deg, hW_deg, hM_deg, hWM_i, hg_i, hh_i, hhW_i⟩

end QuadraticHensel

/-- Sharpness witness for `1 ≤ m` in `X_pow_succ_dvd_evalPowerSeries_newtonStep` at `m = 0` over
`ZMod 3`: `Q = Y ^ 2`, `φ = 1` has `(∂_Y Q)(0, φ(0)) = 2 ≠ 0` yet `X ^ 1 ∤ Q(X, φ')`. -/
theorem newtonStepPowerSeries_zero_not_dvd_witness :
    let Q : (ZMod 3)[X][Y] := Y ^ 2; let φ : PowerSeries (ZMod 3) := 1
    (PowerSeries.X : PowerSeries (ZMod 3)) ^ 0 ∣ evalPowerSeries φ Q ∧
      (Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ) ≠ 0 ∧
      ¬ ((PowerSeries.X : PowerSeries (ZMod 3)) ^ 1 ∣
        evalPowerSeries (newtonStepPowerSeries Q φ) Q) := by
  dsimp only; set Q : (ZMod 3)[X][Y] := Y ^ 2; set φ : PowerSeries (ZMod 3) := 1
  have hderiv_val : (Polynomial.derivative Q).evalEval 0 (PowerSeries.constantCoeff φ) = 2 := by
    change (Polynomial.derivative (Y ^ 2 : (ZMod 3)[X][Y])).evalEval 0
      (PowerSeries.constantCoeff (1 : PowerSeries (ZMod 3))) = 2
    rw [Polynomial.derivative_X_pow, PowerSeries.constantCoeff_one]
    have h2 : (C 2 : (ZMod 3)[X][Y]).evalEval 0 1 = 2 := by
      rw [← map_ofNat C 2, Polynomial.evalEval_C, Polynomial.eval_C]
    simp [Polynomial.evalEval_mul, Polynomial.evalEval_X, h2]
  refine ⟨by rw [pow_zero]; exact one_dvd _, by rw [hderiv_val]; decide, ?_⟩
  rw [pow_one, PowerSeries.X_dvd_iff, constantCoeff_evalPowerSeries]
  have hinv2 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have hc_step : PowerSeries.constantCoeff (newtonStepPowerSeries Q φ) = 2 := by
    rw [newtonStepPowerSeries_apply, map_sub, map_mul, PowerSeries.constantCoeff_C,
      constantCoeff_evalPowerSeries, hderiv_val, hinv2]
    simp only [Q, φ, PowerSeries.constantCoeff_one, Polynomial.evalEval_pow, Polynomial.evalEval_X]
    decide
  rw [hc_step]; simp only [Q, Polynomial.evalEval_pow, Polynomial.evalEval_X]; decide

/-- Concrete quadratic Hensel lift witness over `ZMod 3`: lifting `P = Y * (Y - 1) + bivarX` from
`g₀ = Y`, `h₀ = Y - 1`, `a₀ = 1`, `b₀ = -1` at `α = 0` yields quadratic convergence from
`bivarXIdeal 0 1 \ bivarXIdeal 0 2` to `bivarXIdeal 0 2` and `bivarXIdeal 0 4`. -/
theorem henselQuadIter_zmod3_witness :
    let P : (ZMod 3)[X][Y] := Y * (Y - 1) + bivarX
    let t₁ := henselQuadIter P Y (Y - 1) 1 (-1) 1; let t₂ := henselQuadIter P Y (Y - 1) 1 (-1) 2
    P - Y * (Y - 1) ∈ bivarXIdeal (0 : ZMod 3) 1 ∧ P - Y * (Y - 1) ∉ bivarXIdeal (0 : ZMod 3) 2 ∧
      t₁.1 = Y - bivarX ∧ t₁.2.1 = Y - 1 + bivarX ∧
      P - t₁.1 * t₁.2.1 ∈ bivarXIdeal (0 : ZMod 3) 2 ∧
      P - t₂.1 * t₂.2.1 ∈ bivarXIdeal (0 : ZMod 3) 4 := by
  dsimp only; set P : (ZMod 3)[X][Y] := Y * (Y - 1) + bivarX
  have hP₀ : P - Y * (Y - 1) ∈ bivarXIdeal (0 : ZMod 3) 1 := by
    rw [mem_bivarXIdeal_iff, show P - Y * (Y - 1) = C ((X - C (0 : ZMod 3)) ^ 1) by
      simp [P, bivarX_def]]
  have hbez₀ : (1 : (ZMod 3)[X][Y]) * Y + (-1) * (Y - 1) - 1 ∈ bivarXIdeal (0 : ZMod 3) 1 := by
    rw [show (1 : (ZMod 3)[X][Y]) * Y + (-1) * (Y - 1) - 1 = 0 by ring]; exact zero_mem _
  have hnot2 : P - Y * (Y - 1) ∉ bivarXIdeal (0 : ZMod 3) 2 := by
    rw [mem_bivarXIdeal_iff]; rintro ⟨q, hq⟩
    have heq : P - Y * (Y - 1) = C X := by simp [P, bivarX_def]
    rw [heq, map_zero, sub_zero] at hq
    have hc0 := congr_arg (fun F : (ZMod 3)[X][Y] ↦ (F.coeff 0).coeff 1) hq
    rw [Polynomial.coeff_C_zero, Polynomial.coeff_X_one, Polynomial.C_mul',
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul'] at hc0
    simp at hc0
  have ht₁_g : (henselQuadIter P Y (Y - 1) 1 (-1) 1).1 = Y - bivarX := by
    simp only [henselQuadIter_succ, henselQuadIter_zero, henselQuadStep_fst, P]; ring
  have ht₁_h : (henselQuadIter P Y (Y - 1) 1 (-1) 1).2.1 = Y - 1 + bivarX := by
    simp only [henselQuadIter_succ, henselQuadIter_zero, henselQuadStep_snd_fst, P]; ring
  exact ⟨hP₀, hnot2, ht₁_g, ht₁_h, (henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ 1).1,
    (henselQuadIter_mem_bivarXIdeal hP₀ hbez₀ 2).1⟩

end Polynomial.Bivariate
end
