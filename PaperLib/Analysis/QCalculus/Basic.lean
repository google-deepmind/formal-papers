module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Jackson $q$-Calculus, $q$-Difference Wronskians, and Basic Hypergeometric Series

Foundational Layer 3 development of $q$-analysis on top of `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, `QAnalogue.qInt`, and `QAnalogue.qFactorial`:

1. **$q$-Gamma and Pochhammer bridges**: `qGammaNat`, bridge formulas linking
   `TauCeti.qPochhammer`, `QAnalogue.qInt`, and `QAnalogue.qFactorial`, finite truncation vanishing
   at negative powers $q^{-n}$, and nonvanishing/positivity bounds for $\lVert q \rVert < 1$ and
   $0 \le q$.
2. **Jackson $q$-derivatives and dual operator $D_{q^{-1}}$**: `qDeriv`, `qDerivInv`, duality and
   commutation identities, linearity, product/reciprocal/quotient/scaling/power rules, shift
   helpers, and infinite $q$-Pochhammer derivative formulas.
3. **Indefinite and Jackson $q$-integrals and Fundamental Theorem of $q$-Calculus**:
   `IsIndefiniteQIntegral` (with non-vacuity and non-tautology witnesses on `(0, ∞)`),
   `jacksonIntegral`, $D_q$/$D_{q^{-1}}$ differentiation of Jackson integrals, telescoping finite
   sums, and convergence of Jackson $q$-integrals of $q$-derivatives.
4. **Second-order $q$-difference equations, Lagrangian Wronskians, and Conway ODE analogues**:
   `IsQDiffSolutionI`, `IsQIntegratingFactorI`, `IsQDiffSolutionII`, `IsQIntegratingFactorII`,
   Lagrangian Wronskians `lagrangianWronskianI` and `lagrangianWronskianII`, and classical Conway
   ODE and Riccati predicates (`IsClassicalODESolution`, `IsClassicalIntegratingFactor`,
   `IsClassicalBernoulliFragment`, `IsClassicalLinearFragment`, `conwayWronskian`,
   `conwayRiccatiWronskian`).
5. **Gasper--Rahman basic hypergeometric series**: `basicHypergeomTerm`, `basicHypergeom`,
   specializations `phi01`, `phi11`, `phi21`, `phi32`, and polynomial truncation formulas at
   $a_i = q^{-n}$.

## Main declarations

* `QCalculus.qGammaNat`, `QCalculus.qInt_eq_one_sub_pow_div`,
  `QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial`,
  `QCalculus.qPochhammer_inv_pow_eq_zero_of_lt`, `QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt`,
  `QCalculus.qInt_ne_zero_of_norm_lt_one`, `QCalculus.qFactorial_ne_zero_of_norm_lt_one`,
  `QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one`, `QCalculus.qInt_pos`,
  `QCalculus.qFactorial_pos`, `QCalculus.qGammaNat_pos`.
* `QCalculus.qDeriv`, `QCalculus.qDerivInv`, `QCalculus.qDerivInv_eq_qDeriv_div`,
  `QCalculus.qDeriv_eq_qDerivInv_mul`, `QCalculus.qDeriv_qDerivInv_comm`,
  `QCalculus.qDeriv_qPochhammerInf_linear`, `QCalculus.qDerivInv_qPochhammerInf_sq`,
  `QCalculus.qDeriv_qPochhammerInf_sq`.
* `QCalculus.IsIndefiniteQIntegral`, `QCalculus.jacksonIntegral`,
  `QCalculus.qDeriv_jacksonIntegral`, `QCalculus.qDerivInv_jacksonIntegral`,
  `QCalculus.sum_range_qDeriv_eq`, `QCalculus.hasSum_qDeriv_of_tendsto`,
  `QCalculus.jacksonIntegral_qDeriv_of_tendsto`,
  `QCalculus.jacksonIntegral_qDeriv_of_continuousAt_zero`,
  `QCalculus.jacksonIntegral_qDeriv_of_differentiableAt_zero`.
* `QCalculus.IsQDiffSolutionI`, `QCalculus.IsQIntegratingFactorI`,
  `QCalculus.IsQDiffSolutionII`, `QCalculus.IsQIntegratingFactorII`,
  `QCalculus.lagrangianWronskianI`, `QCalculus.lagrangianWronskianII`,
  `QCalculus.qDeriv_lagrangianWronskianI`, `QCalculus.isIndefiniteQIntegral_lagrangianI`,
  `QCalculus.qDeriv_lagrangianWronskianII`, `QCalculus.isIndefiniteQIntegral_lagrangianII`.
* `QCalculus.IsClassicalODESolution`, `QCalculus.IsClassicalIntegratingFactor`,
  `QCalculus.IsClassicalBernoulliFragment`, `QCalculus.IsClassicalLinearFragment`,
  `QCalculus.conwayWronskian`, `QCalculus.conwayRiccatiWronskian`,
  `QCalculus.deriv_conwayWronskian`, `QCalculus.deriv_conwayRiccatiWronskian`.
* `QCalculus.basicHypergeomTerm`, `QCalculus.basicHypergeom`, `QCalculus.phi01`,
  `QCalculus.phi11`, `QCalculus.phi21`, `QCalculus.phi32`,
  `QCalculus.basicHypergeom_eq_sum_range_of_inv_pow`, `QCalculus.phi11_inv_pow_eq_sum_range`,
  `QCalculus.phi21_inv_pow_eq_sum_range`, `QCalculus.phi32_inv_pow_eq_sum_range`.

## References

* G. E. Heragy, Z. S. I. Mansour, K. M. Oraby, *Indefinite $q$-integrals from a method using
  $q$-Ricatti equations*, arXiv:2203.01739 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### $q$-Gamma at natural numbers and Pochhammer/factorial bridges -/

section Bridges

/-- The natural-number $q$-Gamma function $\Gamma_q(n) = [n - 1]_q!$ over a semiring `A`. -/
def qGammaNat {A : Type*} [Semiring A] (q : A) (n : ℕ) : A := QAnalogue.qFactorial q (n - 1)

theorem qGammaNat_def {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qGammaNat q n = QAnalogue.qFactorial q (n - 1) := rfl

@[simp, grind =] theorem qGammaNat_zero {A : Type*} [Semiring A] (q : A) : qGammaNat q 0 = 1 := rfl

@[simp, grind =] theorem qGammaNat_one {A : Type*} [Semiring A] (q : A) : qGammaNat q 1 = 1 := rfl

@[grind =] theorem qGammaNat_succ {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qGammaNat q (n + 1) = QAnalogue.qFactorial q n := rfl

/-- Closed form $[n]_q = (1 - q^n) / (1 - q)$ in a field `K` when `q ≠ 1`. -/
theorem qInt_eq_one_sub_pow_div {K : Type*} [Field K] {q : K} (hq : q ≠ 1) (n : ℕ) :
    QAnalogue.qInt q n = (1 - q ^ n) / (1 - q) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hq.symm) (by rw [mul_comm, QAnalogue.one_sub_mul_qInt])

/-- Bridge identity $(q; q)_n = (1 - q)^n [n]_q!$ between `TauCeti.qPochhammer` and
`QAnalogue.qFactorial` in any commutative ring `R`. -/
theorem qPochhammer_self_eq_one_sub_pow_mul_qFactorial {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    TauCeti.qPochhammer q q n = (1 - q) ^ n * QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, ih, QAnalogue.qFactorial_succ, ← pow_succ',
      ← QAnalogue.one_sub_mul_qInt, pow_succ]
    ring

/-- Truncation vanishing $(q^{-n}; q)_k = 0$ for $n < k$ in a field `K` with `q ≠ 0`. -/
theorem qPochhammer_inv_pow_eq_zero_of_lt {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n k : ℕ} (hnk : n < k) : TauCeti.qPochhammer ((q ^ n)⁻¹) q k = 0 :=
  TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n, hnk, inv_mul_cancel₀ (pow_ne_zero n hq)⟩

/-- Integer-power truncation vanishing $(q^{-n}; q)_k = 0$ for $n < k$ in a field `K` with
`q ≠ 0`. -/
theorem qPochhammer_zpow_neg_eq_zero_of_lt {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n k : ℕ} (hnk : n < k) : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k = 0 := by
  rw [zpow_neg, zpow_natCast]; exact qPochhammer_inv_pow_eq_zero_of_lt hq hnk

/-- Nonvanishing $[n]_q \ne 0$ for `‖q‖ < 1` and `n ≠ 0` in a normed field `𝕜`. -/
theorem qInt_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {n : ℕ} (hn : n ≠ 0) : QAnalogue.qInt q n ≠ 0 := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have hqn : q ^ n ≠ 1 := fun h ↦ by
    have hlt : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn
    rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [qInt_eq_one_sub_pow_div hq1]
  exact div_ne_zero (sub_ne_zero.mpr hqn.symm) (sub_ne_zero.mpr hq1.symm)

/-- Nonvanishing $[n]_q! \ne 0$ for `‖q‖ < 1` in a normed field `𝕜`. -/
theorem qFactorial_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) : QAnalogue.qFactorial q n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_ne_zero ih (qInt_ne_zero_of_norm_lt_one hq (Nat.succ_ne_zero n))

/-- Nonvanishing $(q; q)_n \ne 0$ for `‖q‖ < 1` in a normed field `𝕜`. -/
theorem qPochhammer_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h
  have hlt : ‖q * q ^ k‖ < 1 := by
    rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Strict positivity $0 < [n]_q$ over `ℝ` for $0 \le q$ and $0 < n$. -/
theorem qInt_pos {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : 0 < n) : 0 < QAnalogue.qInt q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [QAnalogue.qInt_succ']
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (ih (Nat.succ_pos m)).le)

/-- Strict positivity $0 < [n]_q!$ over `ℝ` for $0 \le q$. -/
theorem qFactorial_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 < QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [QAnalogue.qFactorial_succ]; exact mul_pos ih (qInt_pos hq (Nat.succ_pos n))

/-- Strict positivity $0 < \Gamma_q(n)$ over `ℝ` for $0 \le q$. -/
theorem qGammaNat_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 < qGammaNat q n := qFactorial_pos hq (n - 1)

end Bridges

/-! ### Jackson $q$-derivatives $D_q$ and $D_{q^{-1}}$ -/

section QDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Jackson's $q$-derivative $(D_q f)(x) = \frac{f(x) - f(qx)}{(1 - q)x}$ for $x \ne 0$ and
$(D_q f)(0) = f'(0)$ at $x = 0$. -/
noncomputable def qDeriv (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  by classical exact if x = 0 then deriv f 0 else (f x - f (q * x)) / ((1 - q) * x)

/-- The inverse-base Jackson $q$-derivative $(D_{q^{-1}} f)(x)$. -/
noncomputable def qDerivInv (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 := qDeriv q⁻¹ f x

theorem qDeriv_def (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    qDeriv q f x =
      (by classical exact if x = 0 then deriv f 0 else (f x - f (q * x)) / ((1 - q) * x)) := rfl

theorem qDeriv_of_ne_zero {q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q f x = (f x - f (q * x)) / ((1 - q) * x) := by classical simp [qDeriv_def, hx]

@[simp, grind =] theorem qDeriv_zero (q : 𝕜) (f : 𝕜 → 𝕜) : qDeriv q f 0 = deriv f 0 := by
  classical simp [qDeriv_def]

theorem qDerivInv_def (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : qDerivInv q f x = qDeriv q⁻¹ f x := rfl

theorem qDerivInv_of_ne_zero {q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q f x = (f x - f (q⁻¹ * x)) / ((1 - q⁻¹) * x) := qDeriv_of_ne_zero hx

@[simp, grind =] theorem qDerivInv_zero (q : 𝕜) (f : 𝕜 → 𝕜) : qDerivInv q f 0 = deriv f 0 :=
  qDeriv_zero q⁻¹ f

/-- Duality $(D_{q^{-1}} f)(x) = (D_q f)(x / q)$ for $x \ne 0$ and $q \ne 0$. -/
theorem qDerivInv_eq_qDeriv_div (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) :
    qDerivInv q f x = qDeriv q f (x / q) := by
  rw [qDerivInv_of_ne_zero hx, qDeriv_of_ne_zero (div_ne_zero hx hq)]
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [mul_div_cancel₀ x hq, inv_mul_eq_div q x]
    field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr (inv_ne_one.mpr hq1)]; ring

/-- Duality $(D_q f)(x) = (D_{q^{-1}} f)(qx)$ for $x \ne 0$ and $q \ne 0$. -/
theorem qDeriv_eq_qDerivInv_mul (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) :
    qDeriv q f x = qDerivInv q f (q * x) := by
  rw [qDerivInv_eq_qDeriv_div q f (mul_ne_zero hq hx) hq, mul_div_cancel_left₀ x hq]

/-- Commutation law $D_q D_{q^{-1}} f(x) = q^{-1} D_{q^{-1}} D_q f(x)$ for $x \ne 0$ and
$q \ne 0$. -/
theorem qDeriv_qDerivInv_comm (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) :
    qDeriv q (qDerivInv q f) x = q⁻¹ * qDerivInv q (qDeriv q f) x := by
  rw [qDeriv_of_ne_zero hx, qDerivInv_of_ne_zero (f := qDeriv q f) hx,
    qDerivInv_eq_qDeriv_div q f hx hq, ← qDeriv_eq_qDerivInv_mul q f hx hq, inv_mul_eq_div q x]
  by_cases hq1 : q = 1
  · subst hq1; simp
  · field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr (inv_ne_one.mpr hq1)]; ring

@[simp, grind =] theorem qDeriv_one_of_ne_zero (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv 1 f x = 0 := by simp [qDeriv_of_ne_zero hx]

@[simp, grind =] theorem qDerivInv_one_of_ne_zero (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv 1 f x = 0 := by simp [qDerivInv_def, qDeriv_one_of_ne_zero f hx]

/-- Constant functions have zero $q$-derivative everywhere. -/
@[simp] theorem qDeriv_const (q c : 𝕜) (x : 𝕜) : qDeriv q (fun _ ↦ c) x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [qDeriv_of_ne_zero hx]

/-- Constant functions have zero $D_{q^{-1}}$-derivative everywhere. -/
@[simp] theorem qDerivInv_const (q c : 𝕜) (x : 𝕜) : qDerivInv q (fun _ ↦ c) x = 0 :=
  qDeriv_const q⁻¹ c x

/-- The $q$-derivative of the identity function is `1` whenever `q ≠ 1`. -/
theorem qDeriv_id {q : 𝕜} (hq : q ≠ 1) (x : 𝕜) : qDeriv q id x = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [qDeriv_of_ne_zero hx, id_eq, id_eq, ← one_sub_mul]
    exact div_self (mul_ne_zero (sub_ne_zero.mpr hq.symm) hx)

/-- The $D_{q^{-1}}$-derivative of the identity function is `1` whenever `q ≠ 1`. -/
theorem qDerivInv_id {q : 𝕜} (hq : q ≠ 1) (x : 𝕜) : qDerivInv q id x = 1 :=
  qDeriv_id (inv_ne_one.mpr hq) x

/-- Additivity of `QCalculus.qDeriv` away from zero. -/
theorem qDeriv_add (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ f t + g t) x = qDeriv q f x + qDeriv q g x := by
  simp only [qDeriv_of_ne_zero hx]; rw [← add_div]; congr 1; ring

/-- Additivity of `QCalculus.qDerivInv` away from zero. -/
theorem qDerivInv_add (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ f t + g t) x = qDerivInv q f x + qDerivInv q g x :=
  qDeriv_add q⁻¹ f g hx

/-- Subtractivity of `QCalculus.qDeriv` away from zero. -/
theorem qDeriv_sub (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ f t - g t) x = qDeriv q f x - qDeriv q g x := by
  simp only [qDeriv_of_ne_zero hx]; rw [← sub_div]; congr 1; ring

/-- Subtractivity of `QCalculus.qDerivInv` away from zero. -/
theorem qDerivInv_sub (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ f t - g t) x = qDerivInv q f x - qDerivInv q g x :=
  qDeriv_sub q⁻¹ f g hx

/-- Negation rule for `QCalculus.qDeriv` away from zero. -/
theorem qDeriv_neg (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ -f t) x = -qDeriv q f x := by
  simp only [qDeriv_of_ne_zero hx]; rw [← neg_div]; congr 1; ring

/-- Negation rule for `QCalculus.qDerivInv` away from zero. -/
theorem qDerivInv_neg (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ -f t) x = -qDerivInv q f x := qDeriv_neg q⁻¹ f hx

/-- Left scalar linearity of `QCalculus.qDeriv` away from zero. -/
theorem qDeriv_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ c * f t) x = c * qDeriv q f x := by
  simp only [qDeriv_of_ne_zero hx, ← mul_sub, mul_div_assoc']

/-- Left scalar linearity of `QCalculus.qDerivInv` away from zero. -/
theorem qDerivInv_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ c * f t) x = c * qDerivInv q f x := qDeriv_const_mul q⁻¹ c f hx

/-- Right scalar linearity of `QCalculus.qDeriv` away from zero. -/
theorem qDeriv_mul_const (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ f t * c) x = qDeriv q f x * c := by
  simp only [mul_comm _ c]; exact qDeriv_const_mul q c f hx

/-- Right scalar linearity of `QCalculus.qDerivInv` away from zero. -/
theorem qDerivInv_mul_const (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ f t * c) x = qDerivInv q f x * c := qDeriv_mul_const q⁻¹ c f hx

/-- Finite-sum linearity of `QCalculus.qDeriv` away from zero. -/
theorem qDeriv_fun_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, qDeriv q (f i) x := by
  simp only [qDeriv_of_ne_zero hx, ← Finset.sum_sub_distrib, ← Finset.sum_div]

/-- Finite-sum linearity of `QCalculus.qDerivInv` away from zero. -/
theorem qDerivInv_fun_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, qDerivInv q (f i) x :=
  qDeriv_fun_sum s q⁻¹ f hx

/-- First symmetric $q$-product rule $D_q(fg)(x) = (D_q f)(x) g(x) + f(qx) (D_q g)(x)$ for
$x \ne 0$. -/
theorem qDeriv_mul (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ f t * g t) x = qDeriv q f x * g x + f (q * x) * qDeriv q g x := by
  simp only [qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · field_simp [sub_ne_zero.mpr hq]; ring

/-- Second symmetric $q$-product rule $D_q(fg)(x) = f(x) (D_q g)(x) + (D_q f)(x) g(qx)$ for
$x \ne 0$. -/
theorem qDeriv_mul' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ f t * g t) x = f x * qDeriv q g x + qDeriv q f x * g (q * x) := by
  rw [show (fun t ↦ f t * g t) = fun t ↦ g t * f t from funext fun t ↦ mul_comm _ _,
    qDeriv_mul q g f hx]; ring

/-- First symmetric $D_{q^{-1}}$-product rule away from zero. -/
theorem qDerivInv_mul (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ f t * g t) x =
      qDerivInv q f x * g x + f (q⁻¹ * x) * qDerivInv q g x := qDeriv_mul q⁻¹ f g hx

/-- Second symmetric $D_{q^{-1}}$-product rule away from zero. -/
theorem qDerivInv_mul' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ f t * g t) x =
      f x * qDerivInv q g x + qDerivInv q f x * g (q⁻¹ * x) := qDeriv_mul' q⁻¹ f g hx

/-- $q$-reciprocal rule $D_q(1/f)(x) = -(D_q f)(x) / (f(x) f(qx))$ away from zero. -/
theorem qDeriv_inv (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hfx : f x ≠ 0) (hfqx : f (q * x) ≠ 0) :
    qDeriv q (fun t ↦ (f t)⁻¹) x = -qDeriv q f x / (f x * f (q * x)) := by
  simp only [qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · field_simp [sub_ne_zero.mpr hq]; ring

/-- $D_{q^{-1}}$-reciprocal rule away from zero. -/
theorem qDerivInv_inv (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hfx : f x ≠ 0) (hfqx : f (q⁻¹ * x) ≠ 0) :
    qDerivInv q (fun t ↦ (f t)⁻¹) x = -qDerivInv q f x / (f x * f (q⁻¹ * x)) :=
  qDeriv_inv q⁻¹ f hx hfx hfqx

/-- First symmetric $q$-quotient rule away from zero. -/
theorem qDeriv_div (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hgx : g x ≠ 0) (hgqx : g (q * x) ≠ 0) :
    qDeriv q (fun t ↦ f t / g t) x =
      (qDeriv q f x * g x - f x * qDeriv q g x) / (g x * g (q * x)) := by
  simp only [qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · field_simp [sub_ne_zero.mpr hq]; ring

/-- Second symmetric $q$-quotient rule away from zero. -/
theorem qDeriv_div' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hgx : g x ≠ 0) (hgqx : g (q * x) ≠ 0) :
    qDeriv q (fun t ↦ f t / g t) x =
      (qDeriv q f x * g (q * x) - f (q * x) * qDeriv q g x) / (g x * g (q * x)) := by
  simp only [qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · field_simp [sub_ne_zero.mpr hq]; ring

/-- First symmetric $D_{q^{-1}}$-quotient rule away from zero. -/
theorem qDerivInv_div (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hgx : g x ≠ 0) (hgqx : g (q⁻¹ * x) ≠ 0) :
    qDerivInv q (fun t ↦ f t / g t) x =
      (qDerivInv q f x * g x - f x * qDerivInv q g x) / (g x * g (q⁻¹ * x)) :=
  qDeriv_div q⁻¹ f g hx hgx hgqx

/-- Second symmetric $D_{q^{-1}}$-quotient rule away from zero. -/
theorem qDerivInv_div' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hgx : g x ≠ 0) (hgqx : g (q⁻¹ * x) ≠ 0) :
    qDerivInv q (fun t ↦ f t / g t) x =
      (qDerivInv q f x * g (q⁻¹ * x) - f (q⁻¹ * x) * qDerivInv q g x) / (g x * g (q⁻¹ * x)) :=
  qDeriv_div' q⁻¹ f g hx hgx hgqx

/-- Scaling rule $D_q(t \mapsto f(c t))(x) = c (D_q f)(cx)$ for $x \ne 0$. -/
theorem qDeriv_comp_mul_left (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ f (c * t)) x = c * qDeriv q f (c * x) := by
  by_cases hc : c = 0
  · subst hc; simp [qDeriv_of_ne_zero hx]
  · rw [qDeriv_of_ne_zero hx, qDeriv_of_ne_zero (mul_ne_zero hc hx), mul_left_comm c q x]
    by_cases hq : q = 1
    · subst hq; simp
    · field_simp [sub_ne_zero.mpr hq]

/-- Scaling rule $D_{q^{-1}}(t \mapsto f(c t))(x) = c (D_{q^{-1}} f)(cx)$ for $x \ne 0$. -/
theorem qDerivInv_comp_mul_left (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ f (c * t)) x = c * qDerivInv q f (c * x) :=
  qDeriv_comp_mul_left q⁻¹ c f hx

/-- Power rule $D_q(t \mapsto t^n)(x) = [n]_q x^{n - 1}$ for $q \ne 1$. -/
theorem qDeriv_pow {q : 𝕜} (hq : q ≠ 1) (n : ℕ) (x : 𝕜) :
    qDeriv q (fun t ↦ t ^ n) x = QAnalogue.qInt q n * x ^ (n - 1) := by
  by_cases hx : x = 0
  · subst hx; rcases n with _ | _ | n <;> simp
  · rw [qDeriv_of_ne_zero hx, qInt_eq_one_sub_pow_div hq]
    rcases n with _ | n
    · simp
    · rw [Nat.succ_sub_one, mul_pow, pow_succ (a := x) n]; field_simp [sub_ne_zero.mpr hq.symm]

/-- Power rule $D_{q^{-1}}(t \mapsto t^n)(x) = [n]_{q^{-1}} x^{n - 1}$ for $q \ne 1$. -/
theorem qDerivInv_pow {q : 𝕜} (hq : q ≠ 1) (n : ℕ) (x : 𝕜) :
    qDerivInv q (fun t ↦ t ^ n) x = QAnalogue.qInt q⁻¹ n * x ^ (n - 1) :=
  qDeriv_pow (inv_ne_one.mpr hq) n x

/-- Reciprocal monomial rule $D_q(t \mapsto t^{-1})(x) = -(q x^2)^{-1}$ for $q \ne 0, 1$ and
$x \ne 0$. -/
theorem qDeriv_inv_id {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ t⁻¹) x = -(q * x ^ 2)⁻¹ := by
  rw [qDeriv_of_ne_zero hx]; field_simp [sub_ne_zero.mpr hq₁]; ring

/-- Reciprocal monomial rule $D_{q^{-1}}(t \mapsto t^{-1})(x) = -q / x^2$ for $q \ne 0, 1$ and
$x \ne 0$. -/
theorem qDerivInv_inv_id {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ t⁻¹) x = -q / x ^ 2 := by
  rw [qDerivInv_def, qDeriv_inv_id (inv_ne_zero hq₀) (inv_ne_one.mpr hq₁) hx]; field_simp

/-- Real power rule $D_q(t \mapsto t^\alpha)(x) = \frac{1 - q^\alpha}{1 - q} x^{\alpha - 1}$ on
`ℝ` for $0 \le q$, $q \ne 1$, and $0 < x$. -/
theorem qDeriv_rpow {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≠ 1) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    qDeriv q (fun t ↦ t ^ α) x = ((1 - q ^ α) / (1 - q)) * x ^ (α - 1) := by
  rw [qDeriv_of_ne_zero hx.ne', Real.mul_rpow hq hx.le, ← one_sub_mul, Real.rpow_sub_one hx.ne']
  field_simp [sub_ne_zero.mpr hq₁.symm]

/-- Real power rule for $D_{q^{-1}}$ on `ℝ` for $0 \le q$, $q \ne 1$, and $0 < x$. -/
theorem qDerivInv_rpow {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≠ 1) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    qDerivInv q (fun t ↦ t ^ α) x = ((1 - (q⁻¹) ^ α) / (1 - q⁻¹)) * x ^ (α - 1) :=
  qDeriv_rpow (inv_nonneg.mpr hq) (inv_ne_one.mpr hq₁) α hx

/-- Shift identity $f(qx) = f(x) - (1 - q) x (D_q f)(x)$, valid unconditionally. -/
theorem apply_mul_eq_sub_qDeriv (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    f (q * x) = f x - (1 - q) * x * qDeriv q f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [qDeriv_of_ne_zero hx]
    by_cases hq : q = 1
    · subst hq; simp
    · rw [mul_div_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hq)) hx)]; ring

/-- Shift identity $f(x/q) = f(x) + (1 - q) (x / q) (D_{q^{-1}} f)(x)$ for $q \ne 0$. -/
theorem apply_div_eq_add_qDerivInv {q : 𝕜} (hq : q ≠ 0) (f : 𝕜 → 𝕜) (x : 𝕜) :
    f (x / q) = f x + (1 - q) * (x / q) * qDerivInv q f x := by
  have h := apply_mul_eq_sub_qDeriv q⁻¹ f x
  rw [inv_mul_eq_div] at h
  rw [qDerivInv_def, h, show (1 : 𝕜) - q⁻¹ = -((1 - q) / q) by field_simp; ring]; ring

/-- Difference identity $(D_q f)(x) - (D_{q^{-1}} f)(x) = (q - 1) x (D_q D_{q^{-1}} f)(x)$ for
$x \ne 0$ and $q \ne 0$. -/
theorem sub_qDeriv_qDerivInv_eq (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) :
    qDeriv q f x - qDerivInv q f x = (q - 1) * x * qDeriv q (qDerivInv q f) x := by
  rw [qDeriv_of_ne_zero (f := qDerivInv q f) hx, ← qDeriv_eq_qDerivInv_mul q f hx hq]
  by_cases hq1 : q = 1
  · subst hq1; simp [qDeriv_one_of_ne_zero _ hx, qDerivInv_one_of_ne_zero _ hx]
  · field_simp [sub_ne_zero.mpr hq1]; ring

section QPochhammerInfDeriv

variable [CompleteSpace 𝕜]

/-- Linear $q$-Pochhammer derivative: for $\lVert q \rVert < 1$ and $x \ne 0$,
$D_q\big(t \mapsto (ct; q)_\infty\big)(x) = \frac{-c}{1 - q} (cqx; q)_\infty$. -/
theorem qDeriv_qPochhammerInf_linear {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ TauCeti.qPochhammerInf (c * t) q) x =
      (-c / (1 - q)) * TauCeti.qPochhammerInf (c * (q * x)) q := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [qDeriv_of_ne_zero hx]
  have hs := TauCeti.qPochhammerInf_eq_mul_shift hq (c * x)
  rw [mul_assoc c x q, mul_comm x q, ← mul_assoc c q x] at hs
  rw [hs]; field_simp; ring

/-- Quadratic $q^2$-Pochhammer $D_q$-derivative: for $\lVert q \rVert < 1$ and $x \ne 0$,
$D_q\big(t \mapsto (c t^2; q^2)_\infty\big)(x) = \frac{-cx}{1 - q} (c (qx)^2; q^2)_\infty$. -/
theorem qDeriv_qPochhammerInf_sq {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ TauCeti.qPochhammerInf (c * t ^ 2) (q ^ 2)) x =
      (-c * x / (1 - q)) * TauCeti.qPochhammerInf (c * (q * x) ^ 2) (q ^ 2) := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [qDeriv_of_ne_zero hx]
  have hs := TauCeti.qPochhammerInf_eq_mul_shift hq2 (c * x ^ 2)
  rw [show c * x ^ 2 * q ^ 2 = c * (q * x) ^ 2 by ring] at hs
  rw [hs]; field_simp; ring

/-- Quadratic $q^2$-Pochhammer $D_{q^{-1}}$-derivative: for $\lVert q \rVert < 1$, $q \ne 0$, and
$x \ne 0$, $D_{q^{-1}}\big(t \mapsto (c t^2; q^2)_\infty\big)(x) =
  -\frac{cx}{q(1 - q)} (c x^2; q^2)_\infty$. -/
theorem qDerivInv_qPochhammerInf_sq {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (c : 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    qDerivInv q (fun t ↦ TauCeti.qPochhammerInf (c * t ^ 2) (q ^ 2)) x =
      -(c * x / (q * (1 - q))) * TauCeti.qPochhammerInf (c * x ^ 2) (q ^ 2) := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [qDerivInv_eq_qDeriv_div q _ hx hq₀, qDeriv_qPochhammerInf_sq hq c (div_ne_zero hx hq₀),
    mul_div_cancel₀ x hq₀]
  field_simp

end QPochhammerInfDeriv

end QDeriv

/-! ### Indefinite $q$-integrals, Jackson $q$-integrals, and Fundamental Theorem of $q$-Calculus -/

section QIntegral

section Indefinite

/-- `F` is an indefinite $q$-integral of `f` on `I` if $D_q F(x) = f(x)$ for every $x \in I$. -/
def IsIndefiniteQIntegral {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (f F : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, qDeriv q F x = f x

theorem isIndefiniteQIntegral_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (f F : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsIndefiniteQIntegral q f F I ↔ ∀ x ∈ I, qDeriv q F x = f x := Iff.rfl

@[simp, grind =] theorem isIndefiniteQIntegral_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜) (f F : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsIndefiniteQIntegral q f F I ↔ ∀ x ∈ I, qDeriv q F x = f x := Iff.rfl

/-- Domain monotonicity for `QCalculus.IsIndefiniteQIntegral`. -/
theorem IsIndefiniteQIntegral.mono {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} {f F : 𝕜 → 𝕜} {I J : Set 𝕜} (h : IsIndefiniteQIntegral q f F I) (hJI : J ⊆ I) :
    IsIndefiniteQIntegral q f F J := fun x hx ↦ h x (hJI hx)

/-- Left integrand congruence on `I` for `QCalculus.IsIndefiniteQIntegral`. -/
theorem IsIndefiniteQIntegral.congr_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} {f g F : 𝕜 → 𝕜} {I : Set 𝕜} (h : IsIndefiniteQIntegral q f F I)
    (hfg : ∀ x ∈ I, f x = g x) :
    IsIndefiniteQIntegral q g F I := fun x hx ↦ (h x hx).trans (hfg x hx)

/-- Additivity of indefinite $q$-integrals on domains `I` avoiding `0`. -/
theorem IsIndefiniteQIntegral.add {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} {f g F G : 𝕜 → 𝕜} {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I)
    (hF : IsIndefiniteQIntegral q f F I) (hG : IsIndefiniteQIntegral q g G I) :
    IsIndefiniteQIntegral q (fun t ↦ f t + g t) (fun t ↦ F t + G t) I := fun x hx ↦ by
  rw [qDeriv_add q F G (fun h ↦ h0 (h ▸ hx)), hF x hx, hG x hx]

/-- Subtractivity of indefinite $q$-integrals on domains `I` avoiding `0`. -/
theorem IsIndefiniteQIntegral.sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q : 𝕜} {f g F G : 𝕜 → 𝕜} {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I)
    (hF : IsIndefiniteQIntegral q f F I) (hG : IsIndefiniteQIntegral q g G I) :
    IsIndefiniteQIntegral q (fun t ↦ f t - g t) (fun t ↦ F t - G t) I := fun x hx ↦ by
  rw [qDeriv_sub q F G (fun h ↦ h0 (h ▸ hx)), hF x hx, hG x hx]

/-- Scalar multiplication of indefinite $q$-integrals on domains `I` avoiding `0`. -/
theorem IsIndefiniteQIntegral.const_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q c : 𝕜} {f F : 𝕜 → 𝕜} {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I)
    (hF : IsIndefiniteQIntegral q f F I) :
    IsIndefiniteQIntegral q (fun t ↦ c * f t) (fun t ↦ c * F t) I := fun x hx ↦ by
  rw [qDeriv_const_mul q c F (fun h ↦ h0 (h ▸ hx)), hF x hx]

/-- Positive non-vacuity witness on `(0, ∞)`: `id` is an indefinite `(1/2)`-integral of `1`. -/
theorem isIndefiniteQIntegral_witness_pos :
    IsIndefiniteQIntegral (1 / 2 : ℝ) (fun _ ↦ 1) id (Set.Ioi (0 : ℝ)) :=
  fun x _ ↦ qDeriv_id (by norm_num) x

/-- Negative non-tautology witness on `(0, ∞)`: `0` is not an indefinite `(1/2)`-integral of
`1`. -/
theorem not_isIndefiniteQIntegral_witness_neg :
    ¬ IsIndefiniteQIntegral (1 / 2 : ℝ) (fun _ ↦ 1) (fun _ ↦ 0) (Set.Ioi (0 : ℝ)) := fun h ↦ by
  have h1 := h 1 (Set.mem_Ioi.mpr zero_lt_one); rw [qDeriv_const] at h1; norm_num at h1

end Indefinite

section Jackson

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Jackson's definite $q$-integral $\int_0^a f(t)\,d_q t = (1 - q) a \sum_{n=0}^\infty q^n
f(a q^n)$ over a normed field `𝕜`. -/
noncomputable def jacksonIntegral (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) : 𝕜 :=
  (1 - q) * a * ∑' n : ℕ, q ^ n * f (a * q ^ n)

theorem jacksonIntegral_def (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegral q f a = (1 - q) * a * ∑' n : ℕ, q ^ n * f (a * q ^ n) := rfl

@[simp, grind =] theorem jacksonIntegral_zero_right (q : 𝕜) (f : 𝕜 → 𝕜) :
    jacksonIntegral q f 0 = 0 := by simp [jacksonIntegral_def]

@[simp, grind =] theorem jacksonIntegral_one_left (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegral 1 f a = 0 := by simp [jacksonIntegral_def]

end Jackson

section FTC

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Differentiation of Jackson's integral: $D_q \big(\int_0^x f(t)\,d_q t\big) = f(x)$ at $x = a$
for $a \ne 0$, $q \ne 1$, assuming the defining series at `a` is summable. -/
theorem qDeriv_jacksonIntegral {q : 𝕜} (hq : q ≠ 1) (f : 𝕜 → 𝕜) {a : 𝕜} (ha : a ≠ 0)
    (hs : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n)) :
    qDeriv q (jacksonIntegral q f) a = f a := by
  have hshift : jacksonIntegral q f (q * a) =
      (1 - q) * a * ∑' n : ℕ, q ^ (n + 1) * f (a * q ^ (n + 1)) := by
    rw [jacksonIntegral_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', show q * a * q ^ n = a * (q * q ^ n) by ring]; ring
  rw [qDeriv_of_ne_zero ha, hshift, jacksonIntegral_def, hs.tsum_eq_zero_add,
    pow_zero, one_mul, mul_one]
  have h1q : (1 - q) * a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq.symm) ha
  field_simp; ring

/-- Dual differentiation of Jackson's integral:
$D_{q^{-1}} \big(\int_0^x f(t)\,d_q t\big) = f(x / q)$ at $x = a$ for $q \ne 0, 1$, $a \ne 0$,
assuming the defining series at `a` is summable. -/
theorem qDerivInv_jacksonIntegral {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (f : 𝕜 → 𝕜)
    {a : 𝕜} (ha : a ≠ 0) (hs : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n)) :
    qDerivInv q (jacksonIntegral q f) a = f (a / q) := by
  rw [qDerivInv_eq_qDeriv_div q _ ha hq₀]
  refine qDeriv_jacksonIntegral hq₁ f (div_ne_zero ha hq₀) ?_
  rw [← summable_nat_add_iff 1]
  refine (hs.mul_left q).congr fun n ↦ ?_
  rw [pow_succ', show a / q * (q * q ^ n) = a * q ^ n by field_simp]; ring

/-- Single-step telescoping identity for $(1 - q) a q^n (D_q f)(a q^n)$. -/
theorem mul_pow_qDeriv_eq_sub (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) (n : ℕ) :
    (1 - q) * a * (q ^ n * qDeriv q f (a * q ^ n)) = f (a * q ^ n) - f (a * q ^ (n + 1)) := by
  have h := apply_mul_eq_sub_qDeriv q f (a * q ^ n)
  rw [show q * (a * q ^ n) = a * q ^ (n + 1) by rw [pow_succ']; ring] at h
  rw [h]; ring

/-- Finite-sum telescoping identity for the Fundamental Theorem of $q$-Calculus. -/
theorem sum_range_qDeriv_eq (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) (N : ℕ) :
    (1 - q) * a * ∑ n ∈ Finset.range N, q ^ n * qDeriv q f (a * q ^ n) =
      f a - f (a * q ^ N) := by
  rw [Finset.mul_sum]
  calc ∑ n ∈ Finset.range N, (1 - q) * a * (q ^ n * qDeriv q f (a * q ^ n))
      = ∑ n ∈ Finset.range N, (f (a * q ^ n) - f (a * q ^ (n + 1))) :=
        Finset.sum_congr rfl fun n _ ↦ mul_pow_qDeriv_eq_sub q f a n
    _ = f (a * q ^ 0) - f (a * q ^ N) := Finset.sum_range_sub' (fun n ↦ f (a * q ^ n)) N
    _ = f a - f (a * q ^ N) := by simp

/-- Convergence of finite Jackson sums of $D_q f$ whenever $f(a q^N) \to L$. -/
theorem tendsto_sum_range_qDeriv_of_tendsto {q : 𝕜} {f : 𝕜 → 𝕜} {a L : 𝕜}
    (hL : Filter.Tendsto (fun N : ℕ ↦ f (a * q ^ N)) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 - q) * a * ∑ n ∈ Finset.range N, q ^ n * qDeriv q f (a * q ^ n))
      Filter.atTop (nhds (f a - L)) := by
  simpa only [sum_range_qDeriv_eq] using tendsto_const_nhds.sub hL

/-- Convergence of finite Jackson sums of $D_q f$ for $\lVert q \rVert < 1$ when `f` is continuous
at `0`. -/
theorem tendsto_sum_range_qDeriv_of_continuousAt_zero {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} (hf : ContinuousAt f 0) (a : 𝕜) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 - q) * a * ∑ n ∈ Finset.range N, q ^ n * qDeriv q f (a * q ^ n))
      Filter.atTop (nhds (f a - f 0)) := by
  have harg : Filter.Tendsto (fun N : ℕ ↦ a * q ^ N) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  exact tendsto_sum_range_qDeriv_of_tendsto (hf.tendsto.comp harg)

/-- `HasSum` form of the Fundamental Theorem of $q$-Calculus when the defining series is summable
and $f(a q^N) \to L$. -/
theorem hasSum_qDeriv_of_tendsto {q : 𝕜} {f : 𝕜 → 𝕜} {a L : 𝕜}
    (hs : Summable fun n : ℕ ↦ q ^ n * qDeriv q f (a * q ^ n))
    (hL : Filter.Tendsto (fun N : ℕ ↦ f (a * q ^ N)) Filter.atTop (nhds L)) :
    HasSum (fun n : ℕ ↦ (1 - q) * a * (q ^ n * qDeriv q f (a * q ^ n))) (f a - L) := by
  have hs' := hs.mul_left ((1 - q) * a)
  have hlim := tendsto_nhds_unique hs'.hasSum.tendsto_sum_nat
    (by simpa only [Finset.mul_sum] using tendsto_sum_range_qDeriv_of_tendsto hL)
  exact hlim ▸ hs'.hasSum

/-- Fundamental Theorem of $q$-Calculus: $\int_0^a D_q f(t)\,d_q t = f(a) - L$ when the
Jackson series is summable and $f(a q^N) \to L$. -/
theorem jacksonIntegral_qDeriv_of_tendsto {q : 𝕜} {f : 𝕜 → 𝕜} {a L : 𝕜}
    (hs : Summable fun n : ℕ ↦ q ^ n * qDeriv q f (a * q ^ n))
    (hL : Filter.Tendsto (fun N : ℕ ↦ f (a * q ^ N)) Filter.atTop (nhds L)) :
    jacksonIntegral q (qDeriv q f) a = f a - L := by
  rw [jacksonIntegral_def, ← tsum_mul_left]; exact (hasSum_qDeriv_of_tendsto hs hL).tsum_eq

/-- Fundamental Theorem of $q$-Calculus at `0` for `f` continuous at `0` and summable
$q^n D_q f(a q^n)$ with $\lVert q \rVert < 1$. -/
theorem jacksonIntegral_qDeriv_of_continuousAt_zero {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} (hf : ContinuousAt f 0) {a : 𝕜}
    (hs : Summable fun n : ℕ ↦ q ^ n * qDeriv q f (a * q ^ n)) :
    jacksonIntegral q (qDeriv q f) a = f a - f 0 := by
  have harg : Filter.Tendsto (fun N : ℕ ↦ a * q ^ N) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  exact jacksonIntegral_qDeriv_of_tendsto hs (hf.tendsto.comp harg)

/-- Automatic summability of $q^n D_q f(a q^n)$ for $\lVert q \rVert < 1$ when `f` is
differentiable at `0` over a complete nontrivially normed field `𝕜`. -/
theorem summable_pow_mul_qDeriv_of_differentiableAt_zero [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {f : 𝕜 → 𝕜} (hf : DifferentiableAt 𝕜 f 0) (a : 𝕜) :
    Summable fun n : ℕ ↦ q ^ n * qDeriv q f (a * q ^ n) := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have hlim : Filter.Tendsto (fun x : 𝕜 ↦ qDeriv q f x) (nhds 0) (nhds (deriv f 0)) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hdiff := (hasDerivAt_iff_isLittleO_nhds_zero.mp hf.hasDerivAt).bound
      (show 0 < ε * ‖1 - q‖ / (2 * (1 + ‖q‖)) by positivity)
    simp only [zero_add, smul_eq_mul] at hdiff
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp hdiff
    refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
    rw [dist_zero_right] at hx; rw [dist_eq_norm]
    by_cases hx0 : x = 0
    · subst hx0; simpa using hε
    · have hqx : dist (q * x) 0 < δ := by
        rw [dist_zero_right, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg x) hq.le).trans_lt hx
      have hsub : qDeriv q f x - deriv f 0 =
          ((f x - f 0 - x * deriv f 0) - (f (q * x) - f 0 - (q * x) * deriv f 0)) /
            ((1 - q) * x) := by rw [qDeriv_of_ne_zero hx0]; field_simp; ring
      have hnum : ‖(f x - f 0 - x * deriv f 0) - (f (q * x) - f 0 - (q * x) * deriv f 0)‖ ≤
          ε * ‖1 - q‖ / (2 * (1 + ‖q‖)) * (‖x‖ + ‖q * x‖) := by
        have h1 := hδ_bound (by rwa [dist_zero_right])
        have h2 := hδ_bound hqx
        calc _ ≤ ‖f x - f 0 - x * deriv f 0‖ + ‖f (q * x) - f 0 - (q * x) * deriv f 0‖ :=
              norm_sub_le _ _
          _ ≤ _ := by linarith
      rw [hsub, norm_div, norm_mul]
      have hden : 0 < ‖1 - q‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hq1) (norm_pos_iff.mpr hx0)
      calc _ ≤ (ε * ‖1 - q‖ / (2 * (1 + ‖q‖)) * (‖x‖ + ‖q * x‖)) / (‖1 - q‖ * ‖x‖) :=
            div_le_div_of_nonneg_right hnum hden.le
        _ = ε / 2 := by
            rw [norm_mul]
            have h1q_pos : ‖1 - q‖ ≠ 0 := norm_ne_zero_iff.mpr hq1
            have hx_pos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
            have hq_pos : 1 + ‖q‖ ≠ 0 := by positivity
            field_simp
        _ < ε := half_lt_self hε
  have harg : Filter.Tendsto (fun N : ℕ ↦ a * q ^ N) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  have hbdd : ∀ᶠ n : ℕ in Filter.atTop, ‖qDeriv q f (a * q ^ n)‖ ≤ ‖deriv f 0‖ + 1 := by
    filter_upwards [(hlim.comp harg).eventually (Metric.ball_mem_nhds (deriv f 0) one_pos)]
      with n hn
    change dist (qDeriv q f (a * q ^ n)) (deriv f 0) < 1 at hn
    rw [dist_eq_norm] at hn
    linarith [norm_le_norm_sub_add (qDeriv q f (a * q ^ n)) (deriv f 0)]
  refine Summable.of_norm_bounded_eventually (g := fun n ↦ (‖deriv f 0‖ + 1) * ‖q‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖deriv f 0‖ + 1)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hbdd] with n hn
  rw [norm_mul, norm_pow, mul_comm (‖deriv f 0‖ + 1)]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (norm_nonneg q) n)

/-- Fundamental Theorem of $q$-Calculus at `0` for `f` differentiable at `0` over a complete
nontrivially normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem jacksonIntegral_qDeriv_of_differentiableAt_zero [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {f : 𝕜 → 𝕜} (hf : DifferentiableAt 𝕜 f 0) (a : 𝕜) :
    jacksonIntegral q (qDeriv q f) a = f a - f 0 :=
  jacksonIntegral_qDeriv_of_continuousAt_zero hq hf.continuousAt
    (summable_pow_mul_qDeriv_of_differentiableAt_zero hq hf a)

end FTC

end QIntegral

/-! ### Type I & Type II linear $q$-difference equations and Lagrangian Wronskians -/

section QDiffEq

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Type I second-order linear $q$-difference equation:
$q^{-1} D_{q^{-1}} D_q y(x) + p(x) D_{q^{-1}} y(x) + r(x) y(x) = 0$ on `I`. -/
def IsQDiffSolutionI (q : 𝕜) (p r y : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, q⁻¹ * qDerivInv q (qDeriv q y) x + p x * qDerivInv q y x + r x * y x = 0

theorem isQDiffSolutionI_def (q : 𝕜) (p r y : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQDiffSolutionI q p r y I ↔
      ∀ x ∈ I, q⁻¹ * qDerivInv q (qDeriv q y) x + p x * qDerivInv q y x + r x * y x = 0 :=
  Iff.rfl

@[simp, grind =] theorem isQDiffSolutionI_iff (q : 𝕜) (p r y : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQDiffSolutionI q p r y I ↔
      ∀ x ∈ I, q⁻¹ * qDerivInv q (qDeriv q y) x + p x * qDerivInv q y x + r x * y x = 0 :=
  Iff.rfl

theorem IsQDiffSolutionI.mono {q : 𝕜} {p r y : 𝕜 → 𝕜} {I J : Set 𝕜}
    (h : IsQDiffSolutionI q p r y I) (hJI : J ⊆ I) : IsQDiffSolutionI q p r y J :=
  fun x hx ↦ h x (hJI hx)

/-- Type I $q$-integrating factor equation: $q^{-1} D_{q^{-1}} f(x) = p(x) f(x)$ on `I`. -/
def IsQIntegratingFactorI (q : 𝕜) (p f : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, q⁻¹ * qDerivInv q f x = p x * f x

theorem isQIntegratingFactorI_def (q : 𝕜) (p f : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQIntegratingFactorI q p f I ↔ ∀ x ∈ I, q⁻¹ * qDerivInv q f x = p x * f x := Iff.rfl

@[simp, grind =] theorem isQIntegratingFactorI_iff (q : 𝕜) (p f : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQIntegratingFactorI q p f I ↔ ∀ x ∈ I, q⁻¹ * qDerivInv q f x = p x * f x := Iff.rfl

theorem IsQIntegratingFactorI.mono {q : 𝕜} {p f : 𝕜 → 𝕜} {I J : Set 𝕜}
    (h : IsQIntegratingFactorI q p f I) (hJI : J ⊆ I) : IsQIntegratingFactorI q p f J :=
  fun x hx ↦ h x (hJI hx)

/-- Type II second-order linear $q$-difference equation:
$q^{-1} D_{q^{-1}} D_q y(x) + p(x) D_q y(x) + r(x) y(x) = 0$ on `I`. -/
def IsQDiffSolutionII (q : 𝕜) (p r y : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, q⁻¹ * qDerivInv q (qDeriv q y) x + p x * qDeriv q y x + r x * y x = 0

theorem isQDiffSolutionII_def (q : 𝕜) (p r y : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQDiffSolutionII q p r y I ↔
      ∀ x ∈ I, q⁻¹ * qDerivInv q (qDeriv q y) x + p x * qDeriv q y x + r x * y x = 0 :=
  Iff.rfl

@[simp, grind =] theorem isQDiffSolutionII_iff (q : 𝕜) (p r y : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQDiffSolutionII q p r y I ↔
      ∀ x ∈ I, q⁻¹ * qDerivInv q (qDeriv q y) x + p x * qDeriv q y x + r x * y x = 0 :=
  Iff.rfl

theorem IsQDiffSolutionII.mono {q : 𝕜} {p r y : 𝕜 → 𝕜} {I J : Set 𝕜}
    (h : IsQDiffSolutionII q p r y I) (hJI : J ⊆ I) : IsQDiffSolutionII q p r y J :=
  fun x hx ↦ h x (hJI hx)

/-- Type II $q$-integrating factor equation: $D_q F(x) = p(x) F(x)$ on `I`. -/
def IsQIntegratingFactorII (q : 𝕜) (p F : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, qDeriv q F x = p x * F x

theorem isQIntegratingFactorII_def (q : 𝕜) (p F : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQIntegratingFactorII q p F I ↔ ∀ x ∈ I, qDeriv q F x = p x * F x := Iff.rfl

@[simp, grind =] theorem isQIntegratingFactorII_iff (q : 𝕜) (p F : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsQIntegratingFactorII q p F I ↔ ∀ x ∈ I, qDeriv q F x = p x * F x := Iff.rfl

theorem IsQIntegratingFactorII.mono {q : 𝕜} {p F : 𝕜 → 𝕜} {I J : Set 𝕜}
    (h : IsQIntegratingFactorII q p F I) (hJI : J ⊆ I) : IsQIntegratingFactorII q p F J :=
  fun x hx ↦ h x (hJI hx)

/-- Type I Lagrangian Wronskian
$f(x/q) \big(y(x/q) D_{q^{-1}} h(x) - h(x/q) D_{q^{-1}} y(x)\big)$. -/
noncomputable def lagrangianWronskianI (q : 𝕜) (f y h : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  f (x / q) * (y (x / q) * qDerivInv q h x - h (x / q) * qDerivInv q y x)

theorem lagrangianWronskianI_def (q : 𝕜) (f y h : 𝕜 → 𝕜) :
    lagrangianWronskianI q f y h =
      fun x ↦ f (x / q) * (y (x / q) * qDerivInv q h x - h (x / q) * qDerivInv q y x) := rfl

@[simp, grind =] theorem lagrangianWronskianI_apply (q : 𝕜) (f y h : 𝕜 → 𝕜) (x : 𝕜) :
    lagrangianWronskianI q f y h x =
      f (x / q) * (y (x / q) * qDerivInv q h x - h (x / q) * qDerivInv q y x) := rfl

/-- Type II Lagrangian Wronskian $F(x) \big(y(x) D_{q^{-1}} k(x) - k(x) D_{q^{-1}} y(x)\big)$. -/
noncomputable def lagrangianWronskianII (q : 𝕜) (F y k : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  F x * (y x * qDerivInv q k x - k x * qDerivInv q y x)

theorem lagrangianWronskianII_def (q : 𝕜) (F y k : 𝕜 → 𝕜) :
    lagrangianWronskianII q F y k =
      fun x ↦ F x * (y x * qDerivInv q k x - k x * qDerivInv q y x) := rfl

@[simp, grind =] theorem lagrangianWronskianII_apply (q : 𝕜) (F y k : 𝕜 → 𝕜) (x : 𝕜) :
    lagrangianWronskianII q F y k x =
      F x * (y x * qDerivInv q k x - k x * qDerivInv q y x) := rfl

private theorem qDeriv_wronskianCore {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (y h : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    qDeriv q (fun t ↦ y t * qDerivInv q h t - h t * qDerivInv q y t) x =
      y x * (q⁻¹ * qDerivInv q (qDeriv q h) x) - h x * (q⁻¹ * qDerivInv q (qDeriv q y) x) := by
  have h1q : (1 - q) * x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq₁.symm) hx
  have hstep : ∀ g : 𝕜 → 𝕜, qDerivInv q g x - qDerivInv q g (q * x) =
      q⁻¹ * qDerivInv q (qDeriv q g) x * ((1 - q) * x) := fun g ↦ by
    have hc := qDeriv_qDerivInv_comm q g hx hq₀
    rw [qDeriv_of_ne_zero hx] at hc
    exact (div_eq_iff h1q).mp hc
  rw [qDeriv_of_ne_zero hx]
  have hy_sub := apply_mul_eq_sub_qDeriv q y x
  have hh_sub := apply_mul_eq_sub_qDeriv q h x
  rw [qDeriv_eq_qDerivInv_mul q y hx hq₀] at hy_sub
  rw [qDeriv_eq_qDerivInv_mul q h hx hq₀] at hh_sub
  rw [hy_sub, hh_sub]
  linear_combination (norm := (field_simp; ring))
    (y x / ((1 - q) * x)) * hstep h - (h x / ((1 - q) * x)) * hstep y

/-- Type I Lagrangian Wronskian identity: if $y$ solves the Type I $q$-difference equation and $f$
is a Type I $q$-integrating factor on `I`, then for $x \in I$ ($x \ne 0$, $q \ne 0, 1$),
$D_q \big(W_I(f, y, h)\big)(x) =
  f(x) \big(q^{-1} D_{q^{-1}} D_q h(x) + p(x) D_{q^{-1}} h(x) + r(x) h(x)\big) y(x)$. -/
theorem qDeriv_lagrangianWronskianI {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    {p r y f : 𝕜 → 𝕜} (h : 𝕜 → 𝕜) {I : Set 𝕜}
    (hy : IsQDiffSolutionI q p r y I) (hf : IsQIntegratingFactorI q p f I)
    {x : 𝕜} (hx : x ∈ I) (hx0 : x ≠ 0) :
    qDeriv q (lagrangianWronskianI q f y h) x =
      f x * (q⁻¹ * qDerivInv q (qDeriv q h) x + p x * qDerivInv q h x + r x * h x) * y x := by
  have hW : lagrangianWronskianI q f y h =
      fun t ↦ f (t / q) * (y t * qDerivInv q h t - h t * qDerivInv q y t) := by
    ext t; rw [lagrangianWronskianI_apply, apply_div_eq_add_qDerivInv hq₀ y t,
      apply_div_eq_add_qDerivInv hq₀ h t]; ring
  rw [hW, qDeriv_mul q (fun t ↦ f (t / q)) (fun t ↦ y t * qDerivInv q h t - h t * qDerivInv q y t)
    hx0]
  have hf_div : qDeriv q (fun t ↦ f (t / q)) x = q⁻¹ * qDerivInv q f x := by
    rw [qDeriv_of_ne_zero hx0, qDerivInv_of_ne_zero hx0, mul_div_cancel_left₀ x hq₀]
    field_simp [sub_ne_zero.mpr hq₁.symm, sub_ne_zero.mpr (inv_ne_one.mpr hq₁).symm]; ring
  rw [hf_div, mul_div_cancel_left₀ x hq₀, hf x hx, qDeriv_wronskianCore hq₀ hq₁ y h hx0]
  linear_combination (norm := ring) -(f x * h x) * hy x hx

/-- Indefinite $q$-integral formulation of the Type I Lagrangian Wronskian identity on any domain
`I` avoiding `0`. -/
theorem isIndefiniteQIntegral_lagrangianI {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    {p r y f : 𝕜 → 𝕜} (h : 𝕜 → 𝕜) {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I)
    (hy : IsQDiffSolutionI q p r y I) (hf : IsQIntegratingFactorI q p f I) :
    IsIndefiniteQIntegral q
      (fun t ↦ f t * (q⁻¹ * qDerivInv q (qDeriv q h) t + p t * qDerivInv q h t + r t * h t) * y t)
      (lagrangianWronskianI q f y h) I :=
  fun _ hx ↦ qDeriv_lagrangianWronskianI hq₀ hq₁ h hy hf hx (fun hzero ↦ h0 (hzero ▸ hx))

/-- Type II Lagrangian Wronskian identity: if $y$ solves the Type II $q$-difference equation and $F$
is a Type II $q$-integrating factor on `I`, then for $x \in I$ ($x \ne 0$, $q \ne 0, 1$),
$D_q \big(W_{II}(F, y, k)\big)(x) =
  F(x) \big(q^{-1} D_{q^{-1}} D_q k(x) + p(x) D_q k(x) + r(x) k(x)\big) y(x)$. -/
theorem qDeriv_lagrangianWronskianII {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    {p r y F : 𝕜 → 𝕜} (k : 𝕜 → 𝕜) {I : Set 𝕜}
    (hy : IsQDiffSolutionII q p r y I) (hF : IsQIntegratingFactorII q p F I)
    {x : 𝕜} (hx : x ∈ I) (hx0 : x ≠ 0) :
    qDeriv q (lagrangianWronskianII q F y k) x =
      F x * (q⁻¹ * qDerivInv q (qDeriv q k) x + p x * qDeriv q k x + r x * k x) * y x := by
  have hW : lagrangianWronskianII q F y k =
      fun t ↦ F t * (y t * qDerivInv q k t - k t * qDerivInv q y t) := rfl
  rw [hW, qDeriv_mul' q F (fun t ↦ y t * qDerivInv q k t - k t * qDerivInv q y t) hx0,
    hF x hx, qDeriv_wronskianCore hq₀ hq₁ y k hx0]
  have hBmul : y (q * x) * qDerivInv q k (q * x) - k (q * x) * qDerivInv q y (q * x) =
      y x * qDeriv q k x - k x * qDeriv q y x := by
    rw [← qDeriv_eq_qDerivInv_mul q k hx0 hq₀, ← qDeriv_eq_qDerivInv_mul q y hx0 hq₀,
      apply_mul_eq_sub_qDeriv q y x, apply_mul_eq_sub_qDeriv q k x]; ring
  rw [hBmul]
  linear_combination (norm := ring) -(F x * k x) * hy x hx

/-- Indefinite $q$-integral formulation of the Type II Lagrangian Wronskian identity on any domain
`I` avoiding `0`. -/
theorem isIndefiniteQIntegral_lagrangianII {q : 𝕜} (hq₀ : q ≠ 0) (hq₁ : q ≠ 1)
    {p r y F : 𝕜 → 𝕜} (k : 𝕜 → 𝕜) {I : Set 𝕜} (h0 : (0 : 𝕜) ∉ I)
    (hy : IsQDiffSolutionII q p r y I) (hF : IsQIntegratingFactorII q p F I) :
    IsIndefiniteQIntegral q
      (fun t ↦ F t * (q⁻¹ * qDerivInv q (qDeriv q k) t + p t * qDeriv q k t + r t * k t) * y t)
      (lagrangianWronskianII q F y k) I :=
  fun _ hx ↦ qDeriv_lagrangianWronskianII hq₀ hq₁ k hy hF hx (fun hzero ↦ h0 (hzero ▸ hx))

/-- Positive non-vacuity witness on `(0, ∞)` satisfying Type I and Type II solution and integrating
factor equations simultaneously (with `q = 1 / 2` and non-constant coefficients/solutions). -/
theorem isQDiff_witness_pos :
    IsQDiffSolutionI (1 / 2 : ℝ) (fun x ↦ 2 / x) (fun x ↦ -2 / x ^ 2) id (Set.Ioi (0 : ℝ)) ∧
    IsQIntegratingFactorI (1 / 2 : ℝ) (fun x ↦ 2 / x) id (Set.Ioi (0 : ℝ)) ∧
    IsQDiffSolutionII (1 / 2 : ℝ) (fun x ↦ 1 / x) (fun x ↦ -1 / x ^ 2) id (Set.Ioi (0 : ℝ)) ∧
    IsQIntegratingFactorII (1 / 2 : ℝ) (fun x ↦ 1 / x) id (Set.Ioi (0 : ℝ)) := by
  have hd : qDeriv (1 / 2 : ℝ) id = fun _ ↦ 1 := funext (qDeriv_id (by norm_num))
  have hdi : ∀ x : ℝ, qDerivInv (1 / 2 : ℝ) id x = 1 := qDerivInv_id (by norm_num)
  have hd2 : ∀ x : ℝ, qDerivInv (1 / 2 : ℝ) (qDeriv (1 / 2 : ℝ) id) x = 0 := fun x ↦ by
    rw [hd]; exact qDerivInv_const _ _ _
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [hd2 x, hdi x, id_eq]; field_simp; ring
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [hdi x, id_eq]; field_simp
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [hd2 x, congrFun hd x, id_eq]; field_simp; ring
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [congrFun hd x, id_eq]; field_simp

/-- Negative non-tautology witnesses on `(0, ∞)` for Type I and Type II predicates. -/
theorem not_isQDiff_witness_neg :
    ¬ IsQDiffSolutionI (1 / 2 : ℝ) (fun _ ↦ 1) (fun _ ↦ 0) id (Set.Ioi (0 : ℝ)) ∧
    ¬ IsQIntegratingFactorI (1 / 2 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1) (Set.Ioi (0 : ℝ)) ∧
    ¬ IsQDiffSolutionII (1 / 2 : ℝ) (fun _ ↦ 1) (fun _ ↦ 0) id (Set.Ioi (0 : ℝ)) ∧
    ¬ IsQIntegratingFactorII (1 / 2 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1) (Set.Ioi (0 : ℝ)) := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
  have hd : qDeriv (1 / 2 : ℝ) id = fun _ ↦ 1 := funext (qDeriv_id (by norm_num))
  have hdi : ∀ x : ℝ, qDerivInv (1 / 2 : ℝ) id x = 1 := qDerivInv_id (by norm_num)
  have hd2 : qDerivInv (1 / 2 : ℝ) (qDeriv (1 / 2 : ℝ) id) 1 = 0 := by
    rw [hd]; exact qDerivInv_const _ _ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h 1 h1; rw [hd2, hdi] at h0; norm_num at h0
  · have h0 := h 1 h1; rw [qDerivInv_const] at h0; norm_num at h0
  · have h0 := h 1 h1; rw [hd2, congrFun hd 1] at h0; norm_num at h0
  · have h0 := h 1 h1; rw [qDeriv_const] at h0; norm_num at h0

end QDiffEq

/-! ### Classical Conway ODE and Riccati analogues -/

section ClassicalConway

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Second-order linear ODE $y''(x) + p(x) y'(x) + r(x) y(x) = 0$ on `I`. -/
def IsClassicalODESolution (p r y : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, deriv (deriv y) x + p x * deriv y x + r x * y x = 0

theorem isClassicalODESolution_def (p r y : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalODESolution p r y I ↔
      ∀ x ∈ I, deriv (deriv y) x + p x * deriv y x + r x * y x = 0 := Iff.rfl

@[simp, grind =] theorem isClassicalODESolution_iff (p r y : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalODESolution p r y I ↔
      ∀ x ∈ I, deriv (deriv y) x + p x * deriv y x + r x * y x = 0 := Iff.rfl

theorem IsClassicalODESolution.mono {p r y : 𝕜 → 𝕜} {I J : Set 𝕜}
    (h : IsClassicalODESolution p r y I) (hJI : J ⊆ I) : IsClassicalODESolution p r y J :=
  fun x hx ↦ h x (hJI hx)

/-- Classical integrating factor equation $f'(x) = p(x) f(x)$ on `I`. -/
def IsClassicalIntegratingFactor (p f : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, deriv f x = p x * f x

theorem isClassicalIntegratingFactor_def (p f : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalIntegratingFactor p f I ↔ ∀ x ∈ I, deriv f x = p x * f x := Iff.rfl

@[simp, grind =] theorem isClassicalIntegratingFactor_iff (p f : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalIntegratingFactor p f I ↔ ∀ x ∈ I, deriv f x = p x * f x := Iff.rfl

theorem IsClassicalIntegratingFactor.mono {p f : 𝕜 → 𝕜} {I J : Set 𝕜}
    (h : IsClassicalIntegratingFactor p f I) (hJI : J ⊆ I) :
    IsClassicalIntegratingFactor p f J := fun x hx ↦ h x (hJI hx)

/-- Classical Riccati Bernoulli fragment $u'(x) + u(x)^2 + p(x) u(x) = 0$ on `I`. -/
def IsClassicalBernoulliFragment (p u : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, deriv u x + u x ^ 2 + p x * u x = 0

theorem isClassicalBernoulliFragment_def (p u : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalBernoulliFragment p u I ↔ ∀ x ∈ I, deriv u x + u x ^ 2 + p x * u x = 0 := Iff.rfl

@[simp, grind =] theorem isClassicalBernoulliFragment_iff (p u : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalBernoulliFragment p u I ↔ ∀ x ∈ I, deriv u x + u x ^ 2 + p x * u x = 0 := Iff.rfl

/-- Classical Riccati linear fragment $u'(x) + p(x) u(x) + r(x) = 0$ on `I`. -/
def IsClassicalLinearFragment (p r u : 𝕜 → 𝕜) (I : Set 𝕜) : Prop :=
  ∀ x ∈ I, deriv u x + p x * u x + r x = 0

theorem isClassicalLinearFragment_def (p r u : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalLinearFragment p r u I ↔ ∀ x ∈ I, deriv u x + p x * u x + r x = 0 := Iff.rfl

@[simp, grind =] theorem isClassicalLinearFragment_iff (p r u : 𝕜 → 𝕜) (I : Set 𝕜) :
    IsClassicalLinearFragment p r u I ↔ ∀ x ∈ I, deriv u x + p x * u x + r x = 0 := Iff.rfl

/-- Classical Conway Wronskian $f(x) \big(h'(x) y(x) - h(x) y'(x)\big)$. -/
noncomputable def conwayWronskian (f y h : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  f x * (deriv h x * y x - h x * deriv y x)

theorem conwayWronskian_def (f y h : 𝕜 → 𝕜) :
    conwayWronskian f y h = fun x ↦ f x * (deriv h x * y x - h x * deriv y x) := rfl

@[simp, grind =] theorem conwayWronskian_apply (f y h : 𝕜 → 𝕜) (x : 𝕜) :
    conwayWronskian f y h x = f x * (deriv h x * y x - h x * deriv y x) := rfl

/-- Classical Conway Riccati Wronskian $f(x) h(x) \big(u(x) y(x) - y'(x)\big)$. -/
noncomputable def conwayRiccatiWronskian (f h y u : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  f x * h x * (u x * y x - deriv y x)

theorem conwayRiccatiWronskian_def (f h y u : 𝕜 → 𝕜) :
    conwayRiccatiWronskian f h y u = fun x ↦ f x * h x * (u x * y x - deriv y x) := rfl

@[simp, grind =] theorem conwayRiccatiWronskian_apply (f h y u : 𝕜 → 𝕜) (x : 𝕜) :
    conwayRiccatiWronskian f h y u x = f x * h x * (u x * y x - deriv y x) := rfl

/-- Conway's classical Lagrangian Wronskian derivative identity:
$\frac{d}{dx}\big(f(x)(h'(x) y(x) - h(x) y'(x))\big) =
  f(x)(h''(x) + p(x) h'(x) + r(x) h(x)) y(x)$. -/
theorem deriv_conwayWronskian {p r y f : 𝕜 → 𝕜} (h : 𝕜 → 𝕜) {I : Set 𝕜}
    (hy : IsClassicalODESolution p r y I) (hf : IsClassicalIntegratingFactor p f I)
    {x : 𝕜} (hx : x ∈ I)
    (hf_diff : DifferentiableAt 𝕜 f x) (hy_diff : DifferentiableAt 𝕜 y x)
    (hdy_diff : DifferentiableAt 𝕜 (deriv y) x) (hh_diff : DifferentiableAt 𝕜 h x)
    (hdh_diff : DifferentiableAt 𝕜 (deriv h) x) :
    deriv (conwayWronskian f y h) x =
      f x * (deriv (deriv h) x + p x * deriv h x + r x * h x) * y x := by
  have hmain := hf_diff.hasDerivAt.mul
    ((hdh_diff.hasDerivAt.mul hy_diff.hasDerivAt).sub (hh_diff.hasDerivAt.mul hdy_diff.hasDerivAt))
  have hderiv : deriv (conwayWronskian f y h) x =
      deriv f x * (deriv h x * y x - h x * deriv y x) +
        f x * ((deriv (deriv h) x * y x + deriv h x * deriv y x) -
          (deriv h x * deriv y x + h x * deriv (deriv y) x)) := hmain.deriv
  rw [hderiv, hf x hx]; linear_combination (norm := ring) -(f x * h x) * hy x hx

/-- Conway's classical Riccati Wronskian derivative identity:
when $h'(x) = u(x) h(x)$, $f'(x) = p(x) f(x)$, and $y'' + p y' + r y = 0$,
$\frac{d}{dx}\big(f(x) h(x) (u(x) y(x) - y'(x))\big) =
  f(x) h(x) (u'(x) + u(x)^2 + p(x) u(x) + r(x)) y(x)$. -/
theorem deriv_conwayRiccatiWronskian {p r y f h u : 𝕜 → 𝕜} {I : Set 𝕜}
    (hy : IsClassicalODESolution p r y I) (hf : IsClassicalIntegratingFactor p f I)
    (hh : IsClassicalIntegratingFactor u h I) {x : 𝕜} (hx : x ∈ I)
    (hf_diff : DifferentiableAt 𝕜 f x) (hh_diff : DifferentiableAt 𝕜 h x)
    (hy_diff : DifferentiableAt 𝕜 y x) (hdy_diff : DifferentiableAt 𝕜 (deriv y) x)
    (hu_diff : DifferentiableAt 𝕜 u x) :
    deriv (conwayRiccatiWronskian f h y u) x =
      f x * h x * (deriv u x + u x ^ 2 + p x * u x + r x) * y x := by
  have hfh := hf_diff.hasDerivAt.mul hh_diff.hasDerivAt
  have huy := (hu_diff.hasDerivAt.mul hy_diff.hasDerivAt).sub hdy_diff.hasDerivAt
  have hderiv : deriv (conwayRiccatiWronskian f h y u) x =
      (deriv f x * h x + f x * deriv h x) * (u x * y x - deriv y x) +
        f x * h x * (deriv u x * y x + u x * deriv y x - deriv (deriv y) x) :=
    (hfh.mul huy).deriv
  rw [hderiv, hf x hx, hh x hx]; linear_combination (norm := ring) -(f x * h x) * hy x hx

/-- Positive non-vacuity witnesses on `(0, ∞)` for the four classical Conway ODE predicates. -/
theorem isClassical_witness_pos :
    IsClassicalODESolution (fun _ ↦ (1 : ℝ)) (fun x ↦ -x⁻¹) id (Set.Ioi (0 : ℝ)) ∧
    IsClassicalIntegratingFactor (fun _ ↦ (1 : ℝ)) Real.exp (Set.Ioi (0 : ℝ)) ∧
    IsClassicalBernoulliFragment (fun _ ↦ (0 : ℝ)) (fun x ↦ x⁻¹) (Set.Ioi (0 : ℝ)) ∧
    IsClassicalLinearFragment (fun _ ↦ (1 : ℝ)) (fun x ↦ -(1 + x)) id (Set.Ioi (0 : ℝ)) := by
  refine ⟨fun x hx ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have h1 : deriv (deriv (id : ℝ → ℝ)) x = 0 := by simp
    rw [h1, deriv_id, id_eq, zero_add, one_mul, neg_mul, inv_mul_cancel₀ hx0, add_neg_cancel]
  · simp [Real.deriv_exp]
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [(hasDerivAt_inv hx0).deriv, zero_mul, add_zero, inv_pow, neg_add_cancel]
  · rw [deriv_id, id_eq]; ring

/-- Negative non-tautology witnesses on `(0, ∞)` for the four classical Conway ODE predicates. -/
theorem not_isClassical_witness_neg :
    ¬ IsClassicalODESolution (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) id (Set.Ioi (0 : ℝ)) ∧
    ¬ IsClassicalIntegratingFactor (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (Set.Ioi (0 : ℝ)) ∧
    ¬ IsClassicalBernoulliFragment (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (Set.Ioi (0 : ℝ)) ∧
    ¬ IsClassicalLinearFragment (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) (Set.Ioi (0 : ℝ)) := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have := h 1 h1; simp at this

end ClassicalConway

/-! ### Gasper--Rahman basic hypergeometric series -/

section BasicHypergeom

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $k$-th term of the Gasper--Rahman basic hypergeometric series ${}_r\phi_s$:
$\frac{(a_1, \dots, a_r; q)_k}{(q, b_1, \dots, b_s; q)_k}
\big((-1)^k q^{\binom{k}{2}}\big)^{1 + s - r} z^k$. -/
noncomputable def basicHypergeomTerm {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) (k : ℕ) : 𝕜 :=
  ((∏ i, TauCeti.qPochhammer (a i) q k) /
      (TauCeti.qPochhammer q q k * ∏ j, TauCeti.qPochhammer (b j) q k)) *
    ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) ^ ((1 : ℤ) + s - r) * z ^ k

theorem basicHypergeomTerm_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm a b q z k =
      ((∏ i, TauCeti.qPochhammer (a i) q k) /
          (TauCeti.qPochhammer q q k * ∏ j, TauCeti.qPochhammer (b j) q k)) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) ^ ((1 : ℤ) + s - r) * z ^ k := rfl

/-- Gasper--Rahman basic hypergeometric series
${}_r\phi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, z) = \sum_{k=0}^\infty \dots$ over `𝕜`. -/
noncomputable def basicHypergeom {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) : 𝕜 :=
  ∑' k : ℕ, basicHypergeomTerm a b q z k

theorem basicHypergeom_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) :
    basicHypergeom a b q z = ∑' k : ℕ, basicHypergeomTerm a b q z k := rfl

/-- Specialization ${}_0\phi_1(-; b; q, z)$. -/
noncomputable def phi01 (b q z : 𝕜) : 𝕜 := basicHypergeom ![] ![b] q z

theorem phi01_def (b q z : 𝕜) : phi01 b q z = basicHypergeom ![] ![b] q z := rfl

/-- Specialization ${}_1\phi_1(a; b; q, z)$. -/
noncomputable def phi11 (a b q z : 𝕜) : 𝕜 := basicHypergeom ![a] ![b] q z

theorem phi11_def (a b q z : 𝕜) : phi11 a b q z = basicHypergeom ![a] ![b] q z := rfl

/-- Specialization ${}_2\phi_1(a_1, a_2; b; q, z)$. -/
noncomputable def phi21 (a₁ a₂ b q z : 𝕜) : 𝕜 := basicHypergeom ![a₁, a₂] ![b] q z

theorem phi21_def (a₁ a₂ b q z : 𝕜) : phi21 a₁ a₂ b q z = basicHypergeom ![a₁, a₂] ![b] q z := rfl

/-- Specialization ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2; q, z)$. -/
noncomputable def phi32 (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) : 𝕜 :=
  basicHypergeom ![a₁, a₂, a₃] ![b₁, b₂] q z

theorem phi32_def (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = basicHypergeom ![a₁, a₂, a₃] ![b₁, b₂] q z := rfl

@[simp, grind =] theorem basicHypergeomTerm_zero {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) : basicHypergeomTerm a b q z 0 = 1 := by simp [basicHypergeomTerm_def]

/-- Vanishing of `basicHypergeomTerm` for $k > n$ when some numerator parameter equals $q^{-n}$. -/
theorem basicHypergeomTerm_eq_zero_of_lt {r s : ℕ} {a : Fin r → 𝕜} (b : Fin s → 𝕜)
    {q : 𝕜} (hq : q ≠ 0) (z : 𝕜) {n k : ℕ} (hnk : n < k)
    (i₀ : Fin r) (hi : a i₀ = (q ^ n)⁻¹) :
    basicHypergeomTerm a b q z k = 0 := by
  rw [basicHypergeomTerm_def]
  have hp : ∏ i, TauCeti.qPochhammer (a i) q k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (hi ▸ qPochhammer_inv_pow_eq_zero_of_lt hq hnk)
  rw [hp, zero_div, zero_mul, zero_mul]

/-- Terminating basic hypergeometric reduction when an upper parameter equals $q^{-n}$. -/
theorem basicHypergeom_eq_sum_range_of_inv_pow {r s : ℕ} {a : Fin r → 𝕜} (b : Fin s → 𝕜)
    {q : 𝕜} (hq : q ≠ 0) (z : 𝕜) (n : ℕ) (i₀ : Fin r) (hi : a i₀ = (q ^ n)⁻¹) :
    basicHypergeom a b q z = ∑ k ∈ Finset.range (n + 1), basicHypergeomTerm a b q z k := by
  rw [basicHypergeom_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact basicHypergeomTerm_eq_zero_of_lt b hq z hk i₀ hi

private theorem basicHypergeomTerm_phi01 (b q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![] ![b] q z k =
      (q ^ (k * (k - 1)) / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (0 : ℕ)) = (2 : ℤ) := rfl
  have hcho : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hsq : ((-1 : 𝕜) ^ k * q ^ k.choose 2) ^ (2 : ℤ) = q ^ (k * (k - 1)) := by
    rw [zpow_two, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      ← pow_add, ← two_mul, hcho]
  rw [hexp, hsq]; simp only [Matrix.cons_val_zero]; ring

private theorem basicHypergeomTerm_phi11 (a b q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![a] ![b] q z k =
      (TauCeti.qPochhammer a q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) := rfl
  rw [hexp, zpow_one]; simp only [Matrix.cons_val_zero]

private theorem basicHypergeomTerm_phi21 (a₁ a₂ b q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![a₁, a₂] ![b] q z k =
      (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
  rw [hexp, zpow_zero, mul_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem basicHypergeomTerm_phi32 (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![a₁, a₂, a₃] ![b₁, b₂] q z k =
      (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k * TauCeti.qPochhammer a₃ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k))) * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two]
  have hexp : ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = (0 : ℤ) := rfl
  rw [hexp, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc]

/-- Explicit `tsum` formula for ${}_0\phi_1(-; b; q, z)$. -/
theorem phi01_eq_tsum (b q z : 𝕜) :
    phi01 b q z =
      ∑' k : ℕ, (q ^ (k * (k - 1)) /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k :=
  tsum_congr (basicHypergeomTerm_phi01 b q z)

/-- Explicit `tsum` formula for ${}_1\phi_1(a; b; q, z)$. -/
theorem phi11_eq_tsum (a b q z : 𝕜) :
    phi11 a b q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k :=
  tsum_congr (basicHypergeomTerm_phi11 a b q z)

/-- Explicit `tsum` formula for ${}_2\phi_1(a_1, a_2; b; q, z)$. -/
theorem phi21_eq_tsum (a₁ a₂ b q z : 𝕜) :
    phi21 a₁ a₂ b q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k :=
  tsum_congr (basicHypergeomTerm_phi21 a₁ a₂ b q z)

/-- Explicit `tsum` formula for ${}_3\phi_2(a_1, a_2, a_3; b_1, b_2; q, z)$. -/
theorem phi32_eq_tsum (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k *
          TauCeti.qPochhammer a₃ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k))) * z ^ k :=
  tsum_congr (basicHypergeomTerm_phi32 a₁ a₂ a₃ b₁ b₂ q z)

/-- Terminating polynomial formula for ${}_1\phi_1(q^{-n}; b; q, z)$ when $q \ne 0$. -/
theorem phi11_inv_pow_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (b z : 𝕜) :
    phi11 ((q ^ n)⁻¹) b q z =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) *
          ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k := by
  rw [phi11_def, basicHypergeom_eq_sum_range_of_inv_pow _ hq z n 0 rfl]
  exact Finset.sum_congr rfl fun k _ ↦ basicHypergeomTerm_phi11 _ b q z k

/-- Terminating polynomial formula for ${}_2\phi_1(q^{-n}, a_2; b; q, z)$ when $q \ne 0$. -/
theorem phi21_inv_pow_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (a₂ b z : 𝕜) :
    phi21 ((q ^ n)⁻¹) a₂ b q z =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a₂ q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k := by
  rw [phi21_def, basicHypergeom_eq_sum_range_of_inv_pow _ hq z n 0 rfl]
  exact Finset.sum_congr rfl fun k _ ↦ basicHypergeomTerm_phi21 _ a₂ b q z k

/-- Terminating polynomial formula for ${}_3\phi_2(q^{-n}, a_2, a_3; b_1, b_2; q, z)$ when
$q \ne 0$. -/
theorem phi32_inv_pow_eq_sum_range {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (a₂ a₃ b₁ b₂ z : 𝕜) :
    phi32 ((q ^ n)⁻¹) a₂ a₃ b₁ b₂ q z =
      ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a₂ q k *
            TauCeti.qPochhammer a₃ q k /
          (TauCeti.qPochhammer q q k *
            (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k))) * z ^ k := by
  rw [phi32_def, basicHypergeom_eq_sum_range_of_inv_pow _ hq z n 0 rfl]
  exact Finset.sum_congr rfl fun k _ ↦ basicHypergeomTerm_phi32 _ a₂ a₃ b₁ b₂ q z k

end BasicHypergeom

end QCalculus
