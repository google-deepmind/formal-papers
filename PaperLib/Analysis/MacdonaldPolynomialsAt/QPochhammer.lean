module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Finite and Infinite q-Pochhammer Symbols and Macdonald Weight Factors

This module extends the finite $q$-Pochhammer symbol `TauCeti.qPochhammer` from
`TauCeti.Algebra.Ring.QPochhammer.Basic` with star-ring, nonvanishing, and strict-positivity
results, and develops the infinite $q$-Pochhammer symbol
$(a; q)_\infty = (1 - a) \prod_{n=1}^\infty (1 - q^n a)$ over normed fields (bridging directly to
the infinite products and Jacobi theta product `TauCeti.qTheta` from
`TauCeti.Analysis.SpecialFunctions.QPochhammer`), together with the bivariate Macdonald weight
factor $\Delta_{q,t}(w) = (w; q)_\infty / (t w; q)_\infty$ that governs the Macdonald torus inner
product and its Hall--Littlewood ($q = 0$), Schur ($t = q$), Jack ($t \to 1$), and $t = q^k$
polynomial truncations.

## Main declarations

* `TauCeti.qPochhammer_zero_right`, `TauCeti.star_qPochhammer`, `TauCeti.qPochhammer_ne_zero_iff`,
  `TauCeti.qPochhammer_pos`: Hall--Littlewood branch formula, `StarRing` compatibility,
  nonvanishing criterion over rings without zero divisors, and strict positivity over strict
  ordered commutative rings for $a < 1$ (including $a < 0$) and $0 \le q \le 1$.
* `TauCeti.qPochhammerInf`: the infinite $q$-Pochhammer symbol
  `qPochhammerInf a q = (1 - a) * ∏' n: ℕ, (1 - q ^ (n + 1) * a)` over a normed field.
* `TauCeti.norm_qPochhammerInf_le`, `TauCeti.tendsto_qPochhammerInf_of_tendsto_zero`: exponential
  norm bound and convergence $(w(x); q)_\infty \to 1$ as $w(x) \to 0$ for fixed
  $\lVert q \rVert < 1$ without completeness assumptions.
* `TauCeti.qPochhammerInf_ne_zero`, `TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one`,
  `TauCeti.qPochhammerInf_ne_zero_of_norm_le_one`: nonvanishing criteria for $(a; q)_\infty$ when
  $\lVert q \rVert < 1$.
* `TauCeti.qPochhammerInf_eq_mul_shift`, `TauCeti.qPochhammerInf_eq_qPochhammer_mul`,
  `TauCeti.qTheta_eq_qPochhammerInf_mul`, `TauCeti.tendsto_qPochhammer`: shift factorization
  $(a; q)_\infty = (a; q)_m (a q^m; q)_\infty$, Jacobi theta factorization
  $\theta_q(a) = (a; q)_\infty (q a^{-1}; q)_\infty$, and convergence
  $(a; q)_m \to (a; q)_\infty$ as $m \to \infty$ over complete normed fields.
* `TauCeti.star_qPochhammerInf`, `TauCeti.differentiable_qPochhammerInf_left`,
  `TauCeti.continuous_qPochhammerInf_left`: conjugation equivariance, holomorphy, and continuity of
  $a \mapsto (a; q)_\infty$ on $\mathbb{C}$ for $\lVert q \rVert < 1$.
* `TauCeti.macdonaldFactor`: the Macdonald weight factor
  `macdonaldFactor q t w = qPochhammerInf w q / qPochhammerInf (t * w) q`.
* `TauCeti.macdonaldFactor_pow_eq_qPochhammer`,
  `TauCeti.macdonaldFactor_pow_succ_of_norm_le_one`,
  `TauCeti.macdonaldFactor_self_of_norm_le_one`: finite-product collapse
  $\Delta_{q, q^k}(w) = (w; q)_k$ and Schur specialization $\Delta_{q, q}(w) = 1 - w$.
* `TauCeti.star_macdonaldFactor`, `TauCeti.continuousOn_macdonaldFactor`,
  `TauCeti.tendsto_macdonaldFactor_one`: conjugation symmetry, continuity on the closed unit disk
  for $\lVert t \rVert < 1$, and $t \to 1$ limit $\Delta_{q, t}(w) \to 1$ for
  $\lVert w \rVert \le 1$, $w \ne 1$.
* `TauCeti.macdonaldFactor_one_half_ne_zero`, `TauCeti.macdonaldFactor_one_half_one_eq_zero`,
  `TauCeti.exists_macdonaldFactor_ne_zero_and_eq_zero`: concrete non-vacuity and non-tautology
  witnesses on $\mathbb{C}$.

## Source correspondence

* `TauCeti.qPochhammerInf`, `TauCeti.macdonaldFactor`.
* `TauCeti.qPochhammerInf`, `TauCeti.qPochhammerInf_def`, `TauCeti.macdonaldFactor`,
  `TauCeti.macdonaldFactor_def`.
* `TauCeti.qPochhammerInf_zero_left`,
  `TauCeti.qPochhammerInf_zero_right`.
* `TauCeti.qPochhammer_zero_right`, `TauCeti.star_qPochhammer`,
  `TauCeti.qPochhammer_ne_zero_iff`, `TauCeti.qPochhammer_pos`.
* `TauCeti.qPochhammerInf_zero_left`,
  `TauCeti.qPochhammerInf_one_left`, `TauCeti.qPochhammerInf_zero_right`,
  `TauCeti.norm_qPochhammerInf_le`, `TauCeti.tendsto_qPochhammerInf_of_tendsto_zero`,
  `TauCeti.qPochhammerInf_ne_zero`, `TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one`,
  `TauCeti.qPochhammerInf_ne_zero_of_norm_le_one`, `TauCeti.qPochhammerInf_eq_mul_shift`,
  `TauCeti.qPochhammerInf_eq_qPochhammer_mul`, `TauCeti.qTheta_eq_qPochhammerInf_mul`,
  `TauCeti.tendsto_qPochhammer`, `TauCeti.star_qPochhammerInf`,
  `TauCeti.differentiable_qPochhammerInf_left`, `TauCeti.continuous_qPochhammerInf_left`.
* `TauCeti.macdonaldFactor_zero_right`,
  `TauCeti.macdonaldFactor_zero_mid`, `TauCeti.macdonaldFactor_zero_left`,
  `TauCeti.macdonaldFactor_one_right`, `TauCeti.macdonaldFactor_one_mid`,
  `TauCeti.macdonaldFactor_pow_eq_qPochhammer`,
  `TauCeti.macdonaldFactor_pow_succ_of_norm_le_one`,
  `TauCeti.macdonaldFactor_self_of_norm_le_one`, `TauCeti.star_macdonaldFactor`,
  `TauCeti.continuousOn_macdonaldFactor`, `TauCeti.tendsto_macdonaldFactor_one`,
  `TauCeti.macdonaldFactor_one_half_ne_zero`, `TauCeti.macdonaldFactor_one_half_one_eq_zero`,
  `TauCeti.exists_macdonaldFactor_ne_zero_and_eq_zero`.

## References

* Emad-Eldin AA Aly, Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the
  backward approach*, arXiv:2103.10471 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

/-! ### Finite q-Pochhammer symbol complements -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Hall--Littlewood specialization $(a; 0)_m$ at $q = 0$ for arbitrary length `m : ℕ`. -/
theorem qPochhammer_zero_right (a : R) (m : ℕ) :
    qPochhammer a 0 m = if m = 0 then 1 else 1 - a := by
  cases m <;> simp [qPochhammer_base_zero_succ]

/-- Star-ring involutions commute with the finite $q$-Pochhammer symbol on commutative rings. -/
theorem star_qPochhammer [StarRing R] (a q : R) (m : ℕ) :
    star (qPochhammer a q m) = qPochhammer (star a) (star q) m :=
  map_qPochhammer (starRingEnd R) a q m

/-- Over a nontrivial commutative ring without zero divisors, $(a; q)_m \ne 0$ if and only if
$a q^k \ne 1$ for all $k < m$. -/
theorem qPochhammer_ne_zero_iff [NoZeroDivisors R] [Nontrivial R] {a q : R} {m : ℕ} :
    qPochhammer a q m ≠ 0 ↔ ∀ k < m, a * q ^ k ≠ 1 := by
  simp [qPochhammer_eq_zero_iff]

/-- Over a strict linearly ordered commutative ring, $(a; q)_m > 0$ whenever $a < 1$ and
$0 \le q \le 1$ (covering both $0 \le a < 1$ and $a < 0$). -/
theorem qPochhammer_pos [LinearOrder R] [IsStrictOrderedRing R] {a q : R}
    (ha : a < 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (m : ℕ) :
    0 < qPochhammer a q m := by
  rw [qPochhammer_def]
  refine Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_
  rcases le_or_gt 0 a with ha₀ | ha₀
  · exact (mul_le_of_le_one_right ha₀ (pow_le_one₀ hq₀ hq₁)).trans_lt ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha₀.le (pow_nonneg hq₀ k)).trans_lt zero_lt_one

end CommRing

/-! ### Infinite q-Pochhammer symbol and Macdonald weight factor over normed fields -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The infinite $q$-Pochhammer symbol $(a; q)_\infty = (1 - a) \prod_{n=1}^\infty (1 - q^n a)$
over a normed field `𝕜`. The infinite product converges for `‖q‖ < 1`. -/
noncomputable def qPochhammerInf (a q : 𝕜) : 𝕜 :=
  (1 - a) * ∏' n : ℕ, (1 - q ^ (n + 1) * a)

/-- Explicit infinite-product expansion of `qPochhammerInf a q`. -/
theorem qPochhammerInf_def (a q : 𝕜) :
    qPochhammerInf a q = (1 - a) * ∏' n : ℕ, (1 - q ^ (n + 1) * a) :=
  rfl

/-- Evaluating the infinite $q$-Pochhammer symbol at $a = 0$ gives $(0; q)_\infty = 1$. -/
@[simp, grind =]
theorem qPochhammerInf_zero_left (q : 𝕜) : qPochhammerInf 0 q = 1 := by
  simp [qPochhammerInf_def]

/-- Evaluating the infinite $q$-Pochhammer symbol at $a = 1$ gives $(1; q)_\infty = 0$. -/
@[simp, grind =]
theorem qPochhammerInf_one_left (q : 𝕜) : qPochhammerInf 1 q = 0 := by
  simp [qPochhammerInf_def]

/-- Hall--Littlewood specialization $(a; 0)_\infty = 1 - a$ at $q = 0$. -/
@[simp, grind =]
theorem qPochhammerInf_zero_right (a : 𝕜) : qPochhammerInf a 0 = 1 - a := by
  simp [qPochhammerInf_def]

/-- For `‖q‖ < 1`, the infinite $q$-Pochhammer symbol satisfies the exponential norm bound
`‖(a; q)_∞‖ ≤ ‖1 - a‖ * exp (‖q‖ * ‖a‖ / (1 - ‖q‖))`. -/
theorem norm_qPochhammerInf_le {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    ‖qPochhammerInf a q‖ ≤ ‖1 - a‖ * Real.exp (‖q‖ * ‖a‖ / (1 - ‖q‖)) := by
  rw [qPochhammerInf_def, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_tprod_one_sub_pow_mul_le hq a) (norm_nonneg _)

/-- For fixed `‖q‖ < 1` (without assuming completeness of `𝕜`), `(w x; q)_∞ → 1` along any filter
along which `w x → 0`. -/
theorem tendsto_qPochhammerInf_of_tendsto_zero {α : Type*} {l : Filter α} {q : 𝕜}
    (hq : ‖q‖ < 1) {w : α → 𝕜} (hw : Filter.Tendsto w l (nhds 0)) :
    Filter.Tendsto (fun x ↦ qPochhammerInf (w x) q) l (nhds 1) := by
  have h1 : Filter.Tendsto (fun x ↦ 1 - w x) l (nhds 1) := by
    simpa using tendsto_const_nhds.sub hw
  have hwnorm : Filter.Tendsto (fun x ↦ ‖w x‖) l (nhds 0) := by
    simpa using hw.norm
  have hbound : Filter.Tendsto
      (fun x ↦ Real.exp (‖q‖ * ‖w x‖ / (1 - ‖q‖)) - 1) l (nhds 0) := by
    have hlin : Filter.Tendsto (fun x ↦ ‖q‖ * ‖w x‖ / (1 - ‖q‖)) l (nhds 0) := by
      simpa using (hwnorm.const_mul ‖q‖).div_const (1 - ‖q‖)
    simpa using ((Real.continuous_exp.tendsto 0).comp hlin).sub_const 1
  have h2 : Filter.Tendsto (fun x ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * w x)) l (nhds 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun x ↦ norm_tprod_one_sub_pow_mul_sub_one_le hq (w x)) hbound
  simpa only [qPochhammerInf_def, mul_one] using h1.mul h2

/-- For `‖q‖ < 1`, if $a q^k \ne 1$ for all $k \in \mathbb{N}$, then $(a; q)_\infty \ne 0$. -/
theorem qPochhammerInf_ne_zero {a q : 𝕜} (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, a * q ^ k ≠ 1) :
    qPochhammerInf a q ≠ 0 := by
  rw [qPochhammerInf_def]
  refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ ha 0 (by simp [← h])) ?_
  refine tprod_one_sub_pow_mul_ne_zero hq fun n h ↦ ha (n + 1) ?_
  rw [mul_comm a, (sub_eq_zero.mp h).symm]

/-- For `‖q‖ < 1` and `‖a‖ < 1`, the infinite $q$-Pochhammer symbol $(a; q)_\infty$ is nonzero. -/
theorem qPochhammerInf_ne_zero_of_norm_lt_one {a q : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    qPochhammerInf a q ≠ 0 := by
  refine qPochhammerInf_ne_zero hq fun k hk ↦ ?_
  have hle : ‖a * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
  rw [hk, norm_one] at hle
  exact lt_irrefl 1 hle

/-- For `‖q‖ < 1`, `‖a‖ ≤ 1`, and `a ≠ 1`, the infinite $q$-Pochhammer symbol $(a; q)_\infty$ is
nonzero. -/
theorem qPochhammerInf_ne_zero_of_norm_le_one {a q : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1)
    (ha₁ : a ≠ 1) : qPochhammerInf a q ≠ 0 := by
  refine qPochhammerInf_ne_zero hq fun k hk ↦ ?_
  cases k with
  | zero =>
    rw [pow_zero, mul_one] at hk
    exact ha₁ hk
  | succ k =>
    have hlt : ‖a * q ^ (k + 1)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt
        (norm_pow_lt_one hq k.succ_ne_zero)
    rw [hk, norm_one] at hlt
    exact lt_irrefl 1 hlt

/-- The bivariate Macdonald weight factor $\Delta_{q, t}(w) = (w; q)_\infty / (t w; q)_\infty$
over a normed field `𝕜`. -/
noncomputable def macdonaldFactor (q t w : 𝕜) : 𝕜 :=
  qPochhammerInf w q / qPochhammerInf (t * w) q

/-- Defining quotient expression of `macdonaldFactor q t w`. -/
theorem macdonaldFactor_def (q t w : 𝕜) :
    macdonaldFactor q t w = qPochhammerInf w q / qPochhammerInf (t * w) q :=
  rfl

/-- At $w = 0$, the Macdonald weight factor evaluates to `1`. -/
@[simp, grind =]
theorem macdonaldFactor_zero_right (q t : 𝕜) : macdonaldFactor q t 0 = 1 := by
  simp [macdonaldFactor_def]

/-- At $t = 0$ ($q$-Whittaker specialization), $\Delta_{q, 0}(w) = (w; q)_\infty$. -/
@[simp, grind =]
theorem macdonaldFactor_zero_mid (q w : 𝕜) : macdonaldFactor q 0 w = qPochhammerInf w q := by
  simp [macdonaldFactor_def]

/-- At $q = 0$ (Hall--Littlewood specialization), $\Delta_{0, t}(w) = (1 - w) / (1 - t w)$. -/
@[simp, grind =]
theorem macdonaldFactor_zero_left (t w : 𝕜) : macdonaldFactor 0 t w = (1 - w) / (1 - t * w) := by
  simp [macdonaldFactor_def]

/-- At $w = 1$, the Macdonald weight factor vanishes because $(1; q)_\infty = 0$. -/
@[simp, grind =]
theorem macdonaldFactor_one_right (q t : 𝕜) : macdonaldFactor q t 1 = 0 := by
  simp [macdonaldFactor_def]

/-- At $t = 1$, the Macdonald weight factor evaluates to `1` whenever $(w; q)_\infty \ne 0$. -/
theorem macdonaldFactor_one_mid {q w : 𝕜} (hw : qPochhammerInf w q ≠ 0) :
    macdonaldFactor q 1 w = 1 := by
  rw [macdonaldFactor_def, one_mul, div_self hw]

variable [CompleteSpace 𝕜]

/-- Single-step shift factorization $(a; q)_\infty = (1 - a) (a q; q)_\infty$ for `‖q‖ < 1` in a
complete normed field. -/
theorem qPochhammerInf_eq_mul_shift {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q := by
  rw [qPochhammerInf_def, qPochhammerInf_def, tprod_one_sub_pow_mul_eq hq a, mul_comm q a]

/-- Finite-prefix factorization $(a; q)_\infty = (a; q)_m (a q^m; q)_\infty$ for `‖q‖ < 1` in a
complete normed field. -/
theorem qPochhammerInf_eq_qPochhammer_mul {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (m : ℕ) :
    qPochhammerInf a q = qPochhammer a q m * qPochhammerInf (a * q ^ m) q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, qPochhammerInf_eq_mul_shift hq (a * q ^ m), qPochhammer_succ, mul_assoc, mul_assoc,
      pow_succ]

/-- Factorization of the Jacobi theta product `TauCeti.qTheta` into two infinite $q$-Pochhammer
symbols: $\theta_q(a) = (a; q)_\infty (q a^{-1}; q)_\infty$ for `‖q‖ < 1` in a complete normed
field. -/
theorem qTheta_eq_qPochhammerInf_mul {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    qTheta q a = qPochhammerInf a q * qPochhammerInf (q * a⁻¹) q := by
  rw [qTheta_eq_mul_tprod_mul_tprod hq a, qPochhammerInf_def, qPochhammerInf_def, ← mul_assoc,
    tprod_one_sub_pow_mul_eq hq a⁻¹]

/-- For `‖q‖ < 1` in a complete normed field, the finite $q$-Pochhammer symbols $(a; q)_m$
converge to $(a; q)_\infty$ as $m \to \infty$. -/
theorem tendsto_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    Filter.Tendsto (qPochhammer a q) Filter.atTop (nhds (qPochhammerInf a q)) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ a * q ^ m) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  have hrem : Filter.Tendsto (fun m : ℕ ↦ qPochhammerInf (a * q ^ m) q)
      Filter.atTop (nhds 1) :=
    tendsto_qPochhammerInf_of_tendsto_zero hq hpow
  have hne : ∀ᶠ m : ℕ in Filter.atTop, qPochhammerInf (a * q ^ m) q ≠ 0 :=
    hrem.eventually_ne one_ne_zero
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ qPochhammerInf a q / qPochhammerInf (a * q ^ m) q)
      Filter.atTop (nhds (qPochhammerInf a q)) := by
    simpa only [Pi.div_def, div_one] using
      (tendsto_const_nhds (x := qPochhammerInf a q)).div hrem one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [hne] with m hm
  rw [qPochhammerInf_eq_qPochhammer_mul hq a m, mul_div_cancel_right₀ _ hm]

/-- When `‖q‖ < 1` and $(w q^k; q)_\infty \ne 0$ in a complete normed field, specializing $t = q^k$
collapses the Macdonald weight factor to the finite $q$-Pochhammer symbol $(w; q)_k$. -/
theorem macdonaldFactor_pow_eq_qPochhammer {q w : 𝕜} {k : ℕ} (hq : ‖q‖ < 1)
    (h : qPochhammerInf (w * q ^ k) q ≠ 0) :
    macdonaldFactor q (q ^ k) w = qPochhammer w q k := by
  rw [macdonaldFactor_def, mul_comm (q ^ k) w, qPochhammerInf_eq_qPochhammer_mul hq w k,
    mul_div_cancel_right₀ _ h]

/-- For `‖q‖ < 1`, `‖w‖ ≤ 1`, and $k \in \mathbb{N}$ in a complete normed field,
$\Delta_{q, q^{k+1}}(w) = (w; q)_{k+1}$. -/
theorem macdonaldFactor_pow_succ_of_norm_le_one {q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    macdonaldFactor q (q ^ (k + 1)) w = qPochhammer w q (k + 1) := by
  refine macdonaldFactor_pow_eq_qPochhammer hq (qPochhammerInf_ne_zero_of_norm_lt_one hq ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt (norm_pow_lt_one hq k.succ_ne_zero)

/-- Schur specialization ($t = q$): for `‖q‖ < 1` and `‖w‖ ≤ 1` in a complete normed field,
$\Delta_{q, q}(w) = 1 - w$. -/
theorem macdonaldFactor_self_of_norm_le_one {q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) :
    macdonaldFactor q q w = 1 - w := by
  simpa using macdonaldFactor_pow_succ_of_norm_le_one hq hw 0

end NormedField

/-! ### Complex analyticity, conjugation symmetry, and non-vacuity witnesses -/

section Complex

/-- Complex conjugation commutes with the infinite $q$-Pochhammer symbol for `‖q‖ < 1`. -/
theorem star_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    star (qPochhammerInf a q) = qPochhammerInf (star a) (star q) := by
  have h1 : Filter.Tendsto (fun m ↦ star (qPochhammer a q m))
      Filter.atTop (nhds (star (qPochhammerInf a q))) :=
    (continuous_star.tendsto _).comp (tendsto_qPochhammer hq a)
  have hq' : ‖star q‖ < 1 := by simpa only [norm_star] using hq
  have h2 : Filter.Tendsto (fun m ↦ star (qPochhammer a q m))
      Filter.atTop (nhds (qPochhammerInf (star a) (star q))) := by
    simpa only [star_qPochhammer] using tendsto_qPochhammer hq' (star a)
  exact tendsto_nhds_unique h1 h2

/-- For `‖q‖ < 1` in `ℂ`, the map $a \mapsto (a; q)_\infty$ is entire. -/
theorem differentiable_qPochhammerInf_left {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ fun a : ℂ ↦ qPochhammerInf a q := by
  have htprod : Differentiable ℂ fun a : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1) * a) :=
    differentiableOn_univ.mp <|
      differentiableOn_tprod_one_sub_pow_mul isOpen_univ (differentiableOn_const q)
        (fun _ _ ↦ hq) differentiableOn_id
  have hmul := ((differentiable_const (1 : ℂ)).fun_sub differentiable_id).fun_mul htprod
  simpa only [qPochhammerInf_def, id_eq] using hmul

/-- For `‖q‖ < 1` in `ℂ`, the map $a \mapsto (a; q)_\infty$ is continuous on `ℂ`. -/
theorem continuous_qPochhammerInf_left {q : ℂ} (hq : ‖q‖ < 1) :
    Continuous fun a : ℂ ↦ qPochhammerInf a q :=
  (differentiable_qPochhammerInf_left hq).continuous

/-- Complex conjugation commutes with the Macdonald weight factor for `‖q‖ < 1`. -/
theorem star_macdonaldFactor {q : ℂ} (hq : ‖q‖ < 1) (t w : ℂ) :
    star (macdonaldFactor q t w) = macdonaldFactor (star q) (star t) (star w) := by
  rw [macdonaldFactor_def, macdonaldFactor_def, star_div₀, star_qPochhammerInf hq,
    star_qPochhammerInf hq, star_mul, mul_comm (star w) (star t)]

/-- For `‖q‖ < 1` and `‖t‖ < 1` in `ℂ`, the Macdonald weight factor $w \mapsto \Delta_{q, t}(w)$ is
continuous on the closed unit disk `Metric.closedBall 0 1`. -/
theorem continuousOn_macdonaldFactor {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    ContinuousOn (fun w : ℂ ↦ macdonaldFactor q t w) (Metric.closedBall 0 1) := by
  have hnum : ContinuousOn (fun w : ℂ ↦ qPochhammerInf w q) (Metric.closedBall 0 1) :=
    (continuous_qPochhammerInf_left hq).continuousOn
  have hden : ContinuousOn (fun w : ℂ ↦ qPochhammerInf (t * w) q) (Metric.closedBall 0 1) :=
    ((continuous_qPochhammerInf_left hq).comp (continuous_const.mul continuous_id)).continuousOn
  refine hnum.div hden fun w hw ↦ qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg t) hw).trans_lt ht

/-- For `‖q‖ < 1`, `‖w‖ ≤ 1`, and `w ≠ 1` in `ℂ`, $\Delta_{q, t}(w) \to 1$ as $t \to 1$. -/
theorem tendsto_macdonaldFactor_one {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) (hw₁ : w ≠ 1) :
    Filter.Tendsto (fun t : ℂ ↦ macdonaldFactor q t w) (nhds 1) (nhds 1) := by
  have hne : qPochhammerInf w q ≠ 0 := qPochhammerInf_ne_zero_of_norm_le_one hq hw hw₁
  have hcont : Continuous fun t : ℂ ↦ qPochhammerInf (t * w) q :=
    (continuous_qPochhammerInf_left hq).comp (continuous_id.mul continuous_const)
  have hden : Filter.Tendsto (fun t : ℂ ↦ qPochhammerInf (t * w) q)
      (nhds 1) (nhds (qPochhammerInf w q)) := by
    simpa only [one_mul] using hcont.tendsto 1
  simpa only [macdonaldFactor_def, Pi.div_def, div_self hne] using
    (tendsto_const_nhds (x := qPochhammerInf w q)).div hden hne

/-- Concrete nonvanishing witness for `macdonaldFactor` on `ℂ` at
$(q, t, w) = (1/2, 1/4, 1/2)$. -/
theorem macdonaldFactor_one_half_ne_zero :
    macdonaldFactor (1 / 2 : ℂ) (1 / 4) (1 / 2) ≠ 0 := by
  rw [macdonaldFactor_def]
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hw : ‖(1 / 4 : ℂ) * (1 / 2)‖ < 1 := by norm_num
  exact div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq hw)

/-- Concrete vanishing witness for `macdonaldFactor` on `ℂ` at $(q, t, w) = (1/2, 1/4, 1)$. -/
theorem macdonaldFactor_one_half_one_eq_zero :
    macdonaldFactor (1 / 2 : ℂ) (1 / 4) 1 = 0 :=
  macdonaldFactor_one_right _ _

/-- Domain-authentic non-vacuity and non-tautology witness on `ℂ` showing that
`w ↦ macdonaldFactor (1 / 2) (1 / 4) w` takes both nonzero and zero values on the closed unit
disk. -/
theorem exists_macdonaldFactor_ne_zero_and_eq_zero :
    (∃ w : ℂ, macdonaldFactor (1 / 2 : ℂ) (1 / 4) w ≠ 0) ∧
      (∃ w : ℂ, macdonaldFactor (1 / 2 : ℂ) (1 / 4) w = 0) :=
  ⟨⟨1 / 2, macdonaldFactor_one_half_ne_zero⟩, ⟨1, macdonaldFactor_one_half_one_eq_zero⟩⟩

end Complex

end TauCeti
