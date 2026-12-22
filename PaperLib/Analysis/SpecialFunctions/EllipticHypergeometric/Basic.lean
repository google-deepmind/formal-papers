module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import PaperLib.Analysis.EllipticGamma.OddTheta

/-!
# Modified Jacobi Theta Function, Elliptic Factorials, and Euler Telescoping

This module builds the foundational elliptic hypergeometric toolkit directly on top of
`TauCeti.qTheta`, `TauCeti.qPochhammer`, and `TauCeti.qPochhammerInf`:

1. **Modified Jacobi theta function on $\mathbb{C}$**:
   quasi-periodicity, inversion $\theta_p(a^{-1}) = -a^{-1} \theta_p(a)$, reflection
   $\theta_p(p / a) = \theta_p(a)$ for $0 < \lVert p \rVert < 1$, integral nome-shift formula
   $\theta_p(p^k a) = (-1)^k p^{-k(k-1)/2} a^{-k} \theta_p(a)$, exact zero set
   $\theta_p(a) = 0 \iff \exists k \in \mathbb{Z},\, a = p^k$, and Weierstrass's three-term addition
   formula (both 4-variable multiplicative and 5-variable rational forms), proved unconditionally
   for all $\lVert p \rVert < 1$ via `EllipticGamma.oddTheta_riemann_addition`.
2. **Theta-shifted (elliptic) factorials (`PaperLib.EllipticHypergeometric.thetaPochhammer`)**:
   $(a; q, p)_k = \prod_{j=0}^{k-1} \theta_p(a q^j)$ with recurrence, addition, nome-$0$ collapse
   to `TauCeti.qPochhammer`, zero locus, and base/argument inversion formulas.
3. **Euler's telescoping lemma (`PaperLib.EllipticHypergeometric.euler_telescoping` and
   `PaperLib.EllipticHypergeometric.euler_telescoping_unnormalized`)**:
   finite-product telescoping identities over any field $K$ and their collapsing shift
   specialization.
4. **Domain-authentic witnesses and sharpness counterexamples**:
   positive examples for Weierstrass addition at $p = 1/2$ and $p = 0$, a sharpness example
   showing $p \ne 0$ is necessary in $\theta_p(p / a) = \theta_p(a)$, and concrete
   non-tautological examples for `thetaPochhammer` and `euler_telescoping`.

## Main declarations

* `PaperLib.EllipticHypergeometric.theta_zero_left`,
  `PaperLib.EllipticHypergeometric.theta_zero_right`,
  `PaperLib.EllipticHypergeometric.theta_eq_qPochhammerInf_mul`,
  `PaperLib.EllipticHypergeometric.theta_inv`,
  `PaperLib.EllipticHypergeometric.theta_eq_neg_mul_inv`,
  `PaperLib.EllipticHypergeometric.theta_div_left`,
  `PaperLib.EllipticHypergeometric.theta_zpow`,
  `PaperLib.EllipticHypergeometric.theta_zpow_mul`,
  `PaperLib.EllipticHypergeometric.theta_eq_zero_iff`,
  `PaperLib.EllipticHypergeometric.theta_ne_zero_iff`:
  algebraic and analytic API for `TauCeti.qTheta` on $\mathbb{C}$.
* `PaperLib.EllipticHypergeometric.weierstrass_theta_addition`,
  `PaperLib.EllipticHypergeometric.weierstrass_theta_addition_five`: Weierstrass's three-term
  theta addition identities for $\lVert p \rVert < 1$.
* `PaperLib.EllipticHypergeometric.thetaPochhammer`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_def`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_zero`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_one`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_succ`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_succ_left`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_add`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_zero_left`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_one_left_succ`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_zero_nome`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_eq_zero_iff`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_ne_zero_iff`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_inv`,
  `PaperLib.EllipticHypergeometric.thetaPochhammer_div_inv`: elliptic shifted factorial API.
* `PaperLib.EllipticHypergeometric.euler_telescoping_unnormalized`,
  `PaperLib.EllipticHypergeometric.euler_telescoping`,
  `PaperLib.EllipticHypergeometric.euler_telescoping_shift`,
  `PaperLib.EllipticHypergeometric.euler_telescoping_unnormalized_of_shift`:
  Euler's finite-product telescoping identities over arbitrary fields.
* Concrete non-vacuity and sharpness examples are included at the end of the module.

## References

* Gaurav Bhatnagar, Archna Kumari, Michael J. Schlosser, *An esoteric identity with many
  parameters and other elliptic extensions of elementary identities*, arXiv:2310.20219 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EllipticHypergeometric

/-! ### Modified Jacobi theta function on ℂ -/

section ModifiedTheta

/-- Specialization of the modified Jacobi theta product at nome `p = 0`:
`θ_0(a) = 1 - a`. -/
theorem theta_zero_left (a : ℂ) : TauCeti.qTheta 0 a = 1 - a := by
  simp [TauCeti.qTheta_def]

/-- Evaluation of the modified Jacobi theta product at argument `a = 0`:
`θ_p(0) = 1`. -/
theorem theta_zero_right (p : ℂ) : TauCeti.qTheta p 0 = 1 := by
  simp [TauCeti.qTheta_def]

scoped[PaperLib.EllipticHypergeometric] attribute [simp, grind =] theta_zero_left theta_zero_right

/-- Infinite $q$-Pochhammer factorization of the modified Jacobi theta function:
$\theta_p(a) = (a; p)_\infty (p / a; p)_\infty$ for `‖p‖ < 1`. -/
theorem theta_eq_qPochhammerInf_mul {p : ℂ} (hp : ‖p‖ < 1) (a : ℂ) :
    TauCeti.qTheta p a =
      TauCeti.qPochhammerInf a p * TauCeti.qPochhammerInf (p / a) p := by
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hp a, div_eq_mul_inv]

/-- Inversion symmetry $\theta_p(a^{-1}) = -a^{-1} \theta_p(a)$ for $a \ne 0$. -/
theorem theta_inv (p : ℂ) {a : ℂ} (ha : a ≠ 0) :
    TauCeti.qTheta p a⁻¹ = -a⁻¹ * TauCeti.qTheta p a := by
  rw [TauCeti.qTheta_def, TauCeti.qTheta_def]
  have hprod : (∏' n : ℕ, (1 - p ^ (n + 1) * a⁻¹) * (1 - p ^ (n + 1) * a⁻¹⁻¹)) =
      ∏' n : ℕ, (1 - p ^ (n + 1) * a) * (1 - p ^ (n + 1) * a⁻¹) :=
    tprod_congr fun _ ↦ by rw [inv_inv, mul_comm]
  have h1 : 1 - a⁻¹ = -a⁻¹ * (1 - a) := by
    field_simp [ha]
    ring
  rw [hprod, h1, mul_assoc]

/-- Reflected inversion symmetry $\theta_p(a) = -a \theta_p(a^{-1})$ for $a \ne 0$. -/
theorem theta_eq_neg_mul_inv (p : ℂ) {a : ℂ} (ha : a ≠ 0) :
    TauCeti.qTheta p a = -a * TauCeti.qTheta p a⁻¹ := by
  rw [theta_inv p ha]
  field_simp [ha]

/-- Reflection identity $\theta_p(p / a) = \theta_p(a)$ for `‖p‖ < 1`, $p \ne 0$, and $a \ne 0$. -/
theorem theta_div_left {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    TauCeti.qTheta p (p / a) = TauCeti.qTheta p a := by
  rw [div_eq_mul_inv, TauCeti.qTheta_mul_left hp hp₀ (inv_ne_zero ha), inv_inv, theta_inv p ha]
  field_simp [ha]

/-- Vanishing of $\theta_p(p^k)$ for `‖p‖ < 1`, $p \ne 0$, and $k \in \mathbb{Z}$. -/
theorem theta_zpow {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (k : ℤ) :
    TauCeti.qTheta p (p ^ k) = 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hp₀, mul_comm,
      TauCeti.qTheta_mul_left hp hp₀ (zpow_ne_zero _ hp₀), ih, mul_zero]
  | pred k ih =>
    have hstep := TauCeti.qTheta_mul_left hp hp₀ (zpow_ne_zero (-(k : ℤ) - 1) hp₀)
    have hmul : p * p ^ (-(k : ℤ) - 1) = p ^ (-(k : ℤ)) := by
      rw [← zpow_one_add₀ hp₀]
      congr 1
      ring
    rw [hmul, ih] at hstep
    exact (mul_eq_zero.mp hstep.symm).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero (zpow_ne_zero _ hp₀)))

/-- General integer nome-shift law for the modified Jacobi theta function: for `‖p‖ < 1`,
$p \ne 0$, $a \ne 0$, and $k \in \mathbb{Z}$,
$\theta_p(p^k a) = (-1)^k p^{-k(k-1)/2} a^{-k} \theta_p(a)$. -/
theorem theta_zpow_mul {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) {a : ℂ} (ha : a ≠ 0) (k : ℤ) :
    TauCeti.qTheta p (p ^ k * a) =
      (-1 : ℂ) ^ k * p ^ (-(k * (k - 1) / 2)) * a ^ (-k) * TauCeti.qTheta p a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have harg : p ^ ((k : ℤ) + 1) * a = p * (p ^ (k : ℤ) * a) := by
      rw [zpow_add_one₀ hp₀]
      ring
    have hstep := TauCeti.qTheta_mul_left hp hp₀ (mul_ne_zero (zpow_ne_zero (k : ℤ) hp₀) ha)
    rw [← harg] at hstep
    rw [hstep, ih]
    have hexp : -(((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2) =
        -(k : ℤ) + -((k : ℤ) * ((k : ℤ) - 1) / 2) := by
      have hdiv : ((k : ℤ) * ((k : ℤ) - 1) + 2 * (k : ℤ)) / 2 =
          (k : ℤ) * ((k : ℤ) - 1) / 2 + (k : ℤ) := by
        rw [Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
      have hmul : ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) = (k : ℤ) * ((k : ℤ) - 1) + 2 * (k : ℤ) := by
        ring
      rw [hmul, hdiv]
      ring
    have hp_pow : p ^ (-(((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2)) =
        p ^ (-(k : ℤ)) * p ^ (-((k : ℤ) * ((k : ℤ) - 1) / 2)) := by
      rw [hexp, zpow_add₀ hp₀]
    have ha_pow : a ^ (-((k : ℤ) + 1)) = a⁻¹ * a ^ (-(k : ℤ)) := by
      rw [show -((k : ℤ) + 1) = -1 + -(k : ℤ) by ring, zpow_add₀ ha, zpow_neg_one]
    have hsign : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) * (-1 : ℂ) ^ (k : ℤ) := by
      rw [zpow_add_one₀ (by norm_num), mul_comm]
    rw [hp_pow, ha_pow, hsign, mul_inv, ← zpow_neg]
    ring
  | pred k ih =>
    have harg : p * (p ^ (-(k : ℤ) - 1) * a) = p ^ (-(k : ℤ)) * a := by
      rw [← mul_assoc, ← zpow_one_add₀ hp₀]
      congr 2
      ring
    have hmul_ne : p ^ (-(k : ℤ) - 1) * a ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp₀) ha
    have hstep := TauCeti.qTheta_mul_left hp hp₀ hmul_ne
    rw [harg, ih] at hstep
    have hsolve : TauCeti.qTheta p (p ^ (-(k : ℤ) - 1) * a) =
        -(p ^ (-(k : ℤ) - 1) * a) *
          ((-1 : ℂ) ^ (-(k : ℤ)) * p ^ (-(-(k : ℤ) * (-(k : ℤ) - 1) / 2)) * a ^ (-(-(k : ℤ))) *
            TauCeti.qTheta p a) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hmul_ne))
      rw [← hstep]
      field_simp [hmul_ne]
    rw [hsolve]
    have hexp : -((-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2) =
        (-(k : ℤ) - 1) + -(-(k : ℤ) * (-(k : ℤ) - 1) / 2) := by
      have hdiv : ((-(k : ℤ) * (-(k : ℤ) - 1)) + 2 * ((k : ℤ) + 1)) / 2 =
          -(k : ℤ) * (-(k : ℤ) - 1) / 2 + ((k : ℤ) + 1) := by
        rw [Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
      have hmul : (-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) =
          -(k : ℤ) * (-(k : ℤ) - 1) + 2 * ((k : ℤ) + 1) := by
        ring
      rw [hmul, hdiv]
      ring
    have hp_pow : p ^ (-((-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2)) =
        p ^ (-(k : ℤ) - 1) * p ^ (-(-(k : ℤ) * (-(k : ℤ) - 1) / 2)) := by
      rw [hexp, zpow_add₀ hp₀]
    have ha_pow : a ^ (-(-(k : ℤ) - 1)) = a * a ^ (-(-(k : ℤ))) := by
      rw [show -(-(k : ℤ) - 1) = 1 + -(-(k : ℤ)) by ring, zpow_add₀ ha, zpow_one]
    have hsign : (-1 : ℂ) ^ (-(k : ℤ) - 1) = (-1 : ℂ) * (-1 : ℂ) ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, mul_comm]
      norm_num
    rw [hp_pow, ha_pow, hsign]
    ring

/-- Exact zero locus of the modified Jacobi theta function: for `‖p‖ < 1` and $a \ne 0$,
$\theta_p(a) = 0$ if and only if $a = p^k$ for some $k \in \mathbb{Z}$. -/
theorem theta_eq_zero_iff {p : ℂ} (hp : ‖p‖ < 1) {a : ℂ} (ha : a ≠ 0) :
    TauCeti.qTheta p a = 0 ↔ ∃ k : ℤ, a = p ^ k := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact TauCeti.qTheta_ne_zero hp hne h0
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne p 0 with rfl | hp₀
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · exfalso
        exact ha (zero_zpow k hk)
    · exact theta_zpow hp hp₀ k

/-- Exact nonvanishing criterion for the modified Jacobi theta function: for `‖p‖ < 1` and
$a \ne 0$, $\theta_p(a) \ne 0$ if and only if $a \ne p^k$ for all $k \in \mathbb{Z}$. -/
theorem theta_ne_zero_iff {p : ℂ} (hp : ‖p‖ < 1) {a : ℂ} (ha : a ≠ 0) :
    TauCeti.qTheta p a ≠ 0 ↔ ∀ k : ℤ, a ≠ p ^ k := by
  simp [theta_eq_zero_iff hp ha]

end ModifiedTheta

/-! ### Weierstrass three-term theta addition formula -/

section WeierstrassAddition

open Complex
open scoped Real

private theorem oddTheta_one_pair_factor (σ τ p a b c d : ℂ)
    (hτ : τ = -1 / σ) (hσ : σ ≠ 0) (hp : cexp (2 * π * I * σ) = p) :
    EllipticGamma.oddTheta 1 τ (a + b) * EllipticGamma.oddTheta 1 τ (a - b) *
        EllipticGamma.oddTheta 1 τ (c + d) * EllipticGamma.oddTheta 1 τ (c - d) =
      (∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 *
        cexp (π * I * σ * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - 2 * a - 2 * c)) *
        (TauCeti.qTheta p (cexp (2 * π * I * σ * (a + b))) *
          TauCeti.qTheta p (cexp (2 * π * I * σ * (a - b))) *
          TauCeti.qTheta p (cexp (2 * π * I * σ * (c + d))) *
          TauCeti.qTheta p (cexp (2 * π * I * σ * (c - d)))) := by
  have hsingle (w : ℂ) :
      EllipticGamma.oddTheta 1 τ w =
        cexp (π * I * σ * (w ^ 2 - w)) *
          (TauCeti.qTheta p (cexp (2 * π * I * σ * w)) * ∏' n : ℕ, (1 - p ^ (n + 1))) := by
    rw [EllipticGamma.oddTheta_def, EllipticGamma.jacobiThetaProd_def]
    have h₁ : -(π * I / (1 * τ)) * (w ^ 2 / 1 - w) = π * I * σ * (w ^ 2 - w) := by
      rw [hτ]
      field_simp [hσ]
    have h₂ : -2 * π * I / τ = 2 * π * I * σ := by
      rw [hτ]
      field_simp [hσ]
    have h₃ : -2 * π * I * w / (1 * τ) = 2 * π * I * σ * w := by
      rw [hτ]
      field_simp [hσ]
    rw [h₁, h₂, h₃, hp]
  rw [hsingle (a + b), hsingle (a - b), hsingle (c + d), hsingle (c - d)]
  have hexp :
      cexp (π * I * σ * ((a + b) ^ 2 - (a + b))) *
          cexp (π * I * σ * ((a - b) ^ 2 - (a - b))) *
          cexp (π * I * σ * ((c + d) ^ 2 - (c + d))) *
          cexp (π * I * σ * ((c - d) ^ 2 - (c - d))) =
        cexp (π * I * σ * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - 2 * a - 2 * c)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    cexp (π * I * σ * ((a + b) ^ 2 - (a + b))) *
          (TauCeti.qTheta p (cexp (2 * π * I * σ * (a + b))) * ∏' n : ℕ, (1 - p ^ (n + 1))) *
        (cexp (π * I * σ * ((a - b) ^ 2 - (a - b))) *
          (TauCeti.qTheta p (cexp (2 * π * I * σ * (a - b))) * ∏' n : ℕ, (1 - p ^ (n + 1)))) *
        (cexp (π * I * σ * ((c + d) ^ 2 - (c + d))) *
          (TauCeti.qTheta p (cexp (2 * π * I * σ * (c + d))) * ∏' n : ℕ, (1 - p ^ (n + 1)))) *
        (cexp (π * I * σ * ((c - d) ^ 2 - (c - d))) *
          (TauCeti.qTheta p (cexp (2 * π * I * σ * (c - d))) * ∏' n : ℕ, (1 - p ^ (n + 1))))
      = (∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 *
          (cexp (π * I * σ * ((a + b) ^ 2 - (a + b))) *
            cexp (π * I * σ * ((a - b) ^ 2 - (a - b))) *
            cexp (π * I * σ * ((c + d) ^ 2 - (c + d))) *
            cexp (π * I * σ * ((c - d) ^ 2 - (c - d)))) *
          (TauCeti.qTheta p (cexp (2 * π * I * σ * (a + b))) *
            TauCeti.qTheta p (cexp (2 * π * I * σ * (a - b))) *
            TauCeti.qTheta p (cexp (2 * π * I * σ * (c + d))) *
            TauCeti.qTheta p (cexp (2 * π * I * σ * (c - d)))) := by ring
    _ = _ := by rw [hexp]

/-- **Weierstrass's three-term theta addition formula** for the modified Jacobi theta function:
for `‖p‖ < 1` and nonzero $x, y, u, v \in \mathbb{C}$,
$\theta_p(xy)\theta_p(x/y)\theta_p(uv)\theta_p(u/v) -
\theta_p(xv)\theta_p(x/v)\theta_p(uy)\theta_p(u/y) =
(u/y)\,\theta_p(yv)\theta_p(y/v)\theta_p(xu)\theta_p(x/u)$. -/
theorem weierstrass_theta_addition {p x y u v : ℂ} (hp : ‖p‖ < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    TauCeti.qTheta p (x * y) * TauCeti.qTheta p (x / y) *
        TauCeti.qTheta p (u * v) * TauCeti.qTheta p (u / v) -
      TauCeti.qTheta p (x * v) * TauCeti.qTheta p (x / v) *
        TauCeti.qTheta p (u * y) * TauCeti.qTheta p (u / y) =
      (u / y) * (TauCeti.qTheta p (y * v) * TauCeti.qTheta p (y / v) *
        TauCeti.qTheta p (x * u) * TauCeti.qTheta p (x / u)) := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp only [theta_zero_left]
    field_simp
    ring
  · set σ : ℂ := Complex.log p / (2 * π * I)
    have hσ_im : 0 < σ.im := by
      have hlog : Real.log ‖p‖ < 0 := Real.log_neg (norm_pos_iff.mpr hp₀) hp
      have him : σ.im = -Real.log ‖p‖ / (2 * π) := by
        have hσeq : σ = (-(I / (2 * π : ℂ))) * Complex.log p := by
          simp only [σ]
          field_simp [Real.pi_ne_zero, I_ne_zero]
          rw [I_sq]
          ring
        rw [hσeq, Complex.mul_im]
        have hre : (-(I / (2 * π : ℂ))).re = 0 := by
          simp [div_eq_mul_inv]
        have him' : (-(I / (2 * π : ℂ))).im = -(2 * π)⁻¹ := by
          simp [div_eq_mul_inv]
        rw [hre, him', zero_mul, zero_add, Complex.log_re]
        ring
      rw [him]
      exact div_pos (neg_pos.mpr hlog) Real.two_pi_pos
    have hσ₀ : σ ≠ 0 := fun h ↦ by simp [h] at hσ_im
    have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hc₀ : 2 * π * I * σ ≠ 0 := mul_ne_zero h2piI hσ₀
    have hexp_σ : cexp (2 * π * I * σ) = p := by
      rw [show 2 * π * I * σ = Complex.log p by simp only [σ]; field_simp [h2piI]]
      exact Complex.exp_log hp₀
    set τ : ℂ := -1 / σ
    have hτ_im : 0 < τ.im := by
      simpa [τ, neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨σ, hσ_im⟩
    set c : ℂ := 2 * π * I * σ
    set α : ℂ := Complex.log x / c
    set β : ℂ := Complex.log y / c
    set γ : ℂ := Complex.log u / c
    set δ : ℂ := Complex.log v / c
    have hx_exp : cexp (c * α) = x := by
      rw [mul_div_cancel₀ _ hc₀]
      exact Complex.exp_log hx
    have hy_exp : cexp (c * β) = y := by
      rw [mul_div_cancel₀ _ hc₀]
      exact Complex.exp_log hy
    have hu_exp : cexp (c * γ) = u := by
      rw [mul_div_cancel₀ _ hc₀]
      exact Complex.exp_log hu
    have hv_exp : cexp (c * δ) = v := by
      rw [mul_div_cancel₀ _ hc₀]
      exact Complex.exp_log hv
    have hexp_add (a b : ℂ) : cexp (c * (a + b)) = cexp (c * a) * cexp (c * b) := by
      rw [mul_add, Complex.exp_add]
    have hexp_sub (a b : ℂ) : cexp (c * (a - b)) = cexp (c * a) / cexp (c * b) := by
      rw [mul_sub, Complex.exp_sub]
    have hriem := EllipticGamma.oddTheta_riemann_addition one_ne_zero hτ_im α β γ δ
    rw [oddTheta_one_pair_factor σ τ p α β γ δ rfl hσ₀ hexp_σ,
      oddTheta_one_pair_factor σ τ p α γ β δ rfl hσ₀ hexp_σ,
      oddTheta_one_pair_factor σ τ p α δ β γ rfl hσ₀ hexp_σ] at hriem
    simp only [← show c = 2 * π * I * σ from rfl, hexp_add, hexp_sub,
      hx_exp, hy_exp, hu_exp, hv_exp] at hriem
    have hinv_yu : TauCeti.qTheta p (y / u) = -(y / u) * TauCeti.qTheta p (u / y) := by
      simpa only [inv_div] using theta_inv p (div_ne_zero hu hy)
    have hshift :
        cexp (π * I * σ * (2 * (α ^ 2 + γ ^ 2 + β ^ 2 + δ ^ 2) - 2 * α - 2 * β)) =
          cexp (π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ)) *
            (u / y) := by
      have harg : π * I * σ * (2 * (α ^ 2 + γ ^ 2 + β ^ 2 + δ ^ 2) - 2 * α - 2 * β) =
          π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ) +
            (c * γ - c * β) := by
        simp only [c]
        ring
      rw [harg, Complex.exp_add, Complex.exp_sub, hu_exp, hy_exp]
    have hshift' :
        cexp (π * I * σ * (2 * (α ^ 2 + δ ^ 2 + β ^ 2 + γ ^ 2) - 2 * α - 2 * β)) =
          cexp (π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ)) *
            (u / y) := by
      simpa [add_comm, add_left_comm, add_assoc] using hshift
    rw [hshift, hshift', hinv_yu] at hriem
    have hE : (∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (TauCeti.tprod_one_sub_pow_ne_zero hp)
    have hcommon : (∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 *
        cexp (π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ)) ≠ 0 :=
      mul_ne_zero hE (Complex.exp_ne_zero _)
    have hcancel := mul_left_cancel₀ hcommon (by
      calc
        (∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 *
              cexp (π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ)) *
              (TauCeti.qTheta p (x * y) * TauCeti.qTheta p (x / y) *
                TauCeti.qTheta p (u * v) * TauCeti.qTheta p (u / v))
          = (∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 *
              cexp (π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ)) *
              ((u / y) * (TauCeti.qTheta p (y * v) * TauCeti.qTheta p (y / v) *
                  TauCeti.qTheta p (x * u) * TauCeti.qTheta p (x / u)) +
                TauCeti.qTheta p (x * v) * TauCeti.qTheta p (x / v) *
                  TauCeti.qTheta p (u * y) * TauCeti.qTheta p (u / y)) := by
            rw [hriem]
            have huv : u / y * -(y / u) = -1 := by field_simp [hu, hy]
            have hyu : y * u = u * y := mul_comm y u
            rw [hyu]
            linear_combination
              -((∏' n : ℕ, (1 - p ^ (n + 1))) ^ 4 *
                cexp (π * I * σ * (2 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) - 2 * α - 2 * γ)) *
                TauCeti.qTheta p (x * v) * TauCeti.qTheta p (x / v) *
                TauCeti.qTheta p (u * y) * TauCeti.qTheta p (u / y)) * huv)
    linear_combination hcancel

/-- Square-root-free five-variable rational form of **Weierstrass's three-term theta addition
formula**: for `‖p‖ < 1` and nonzero $\lambda, a, b, c, d \in \mathbb{C}$,
$\theta_p(\lambda a b)\theta_p(a/b)\theta_p(\lambda c d)\theta_p(c/d) -
\theta_p(\lambda a d)\theta_p(a/d)\theta_p(\lambda b c)\theta_p(c/b) =
(c/b)\,\theta_p(\lambda b d)\theta_p(b/d)\theta_p(\lambda a c)\theta_p(a/c)$. -/
theorem weierstrass_theta_addition_five {p lam a b c d : ℂ} (hp : ‖p‖ < 1)
    (hlam : lam ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    TauCeti.qTheta p (lam * a * b) * TauCeti.qTheta p (a / b) *
        TauCeti.qTheta p (lam * c * d) * TauCeti.qTheta p (c / d) -
      TauCeti.qTheta p (lam * a * d) * TauCeti.qTheta p (a / d) *
        TauCeti.qTheta p (lam * b * c) * TauCeti.qTheta p (c / b) =
      (c / b) * (TauCeti.qTheta p (lam * b * d) * TauCeti.qTheta p (b / d) *
        TauCeti.qTheta p (lam * a * c) * TauCeti.qTheta p (a / c)) := by
  set r : ℂ := Complex.exp (Complex.log lam / 2)
  have hr₀ : r ≠ 0 := Complex.exp_ne_zero _
  have hr2 : r * r = lam := by
    rw [← Complex.exp_add, add_halves]
    exact Complex.exp_log hlam
  have h := weierstrass_theta_addition hp
    (mul_ne_zero hr₀ ha) (mul_ne_zero hr₀ hb) (mul_ne_zero hr₀ hc) (mul_ne_zero hr₀ hd)
  have hxy : r * a * (r * b) = lam * a * b := by
    calc r * a * (r * b) = (r * r) * a * b := by ring
      _ = lam * a * b := by rw [hr2]
  have huv : r * c * (r * d) = lam * c * d := by
    calc r * c * (r * d) = (r * r) * c * d := by ring
      _ = lam * c * d := by rw [hr2]
  have hxv : r * a * (r * d) = lam * a * d := by
    calc r * a * (r * d) = (r * r) * a * d := by ring
      _ = lam * a * d := by rw [hr2]
  have huy : r * c * (r * b) = lam * b * c := by
    calc r * c * (r * b) = (r * r) * b * c := by ring
      _ = lam * b * c := by rw [hr2]
  have hyv : r * b * (r * d) = lam * b * d := by
    calc r * b * (r * d) = (r * r) * b * d := by ring
      _ = lam * b * d := by rw [hr2]
  have hxu : r * a * (r * c) = lam * a * c := by
    calc r * a * (r * c) = (r * r) * a * c := by ring
      _ = lam * a * c := by rw [hr2]
  have hd1 : r * a / (r * b) = a / b := mul_div_mul_left a b hr₀
  have hd2 : r * c / (r * d) = c / d := mul_div_mul_left c d hr₀
  have hd3 : r * a / (r * d) = a / d := mul_div_mul_left a d hr₀
  have hd4 : r * c / (r * b) = c / b := mul_div_mul_left c b hr₀
  have hd5 : r * b / (r * d) = b / d := mul_div_mul_left b d hr₀
  have hd6 : r * a / (r * c) = a / c := mul_div_mul_left a c hr₀
  rwa [hxy, huv, hxv, huy, hyv, hxu, hd1, hd2, hd3, hd4, hd5, hd6] at h

end WeierstrassAddition

/-! ### Theta-shifted (elliptic) factorials -/

section ThetaPochhammer

/-- The theta-shifted (elliptic) factorial
$(a; q, p)_k = \prod_{j=0}^{k-1} \theta_p(a q^j)$. -/
noncomputable def thetaPochhammer (a q p : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, TauCeti.qTheta p (a * q ^ j)

/-- Defining finite-product formula for `thetaPochhammer`. -/
theorem thetaPochhammer_def (a q p : ℂ) (k : ℕ) :
    thetaPochhammer a q p k = ∏ j ∈ Finset.range k, TauCeti.qTheta p (a * q ^ j) :=
  by rfl

/-- At length `0`, the theta-shifted factorial $(a; q, p)_0$ equals `1`. -/
@[simp, grind =]
theorem thetaPochhammer_zero (a q p : ℂ) : thetaPochhammer a q p 0 = 1 := by
  simp [thetaPochhammer_def]

/-- At length `1`, the theta-shifted factorial $(a; q, p)_1$ equals $\theta_p(a)$. -/
@[simp, grind =]
theorem thetaPochhammer_one (a q p : ℂ) : thetaPochhammer a q p 1 = TauCeti.qTheta p a := by
  simp [thetaPochhammer_def]

/-- Rightward recurrence $(a; q, p)_{k+1} = (a; q, p)_k \theta_p(a q^k)$. -/
theorem thetaPochhammer_succ (a q p : ℂ) (k : ℕ) :
    thetaPochhammer a q p (k + 1) = thetaPochhammer a q p k * TauCeti.qTheta p (a * q ^ k) := by
  rw [thetaPochhammer_def, thetaPochhammer_def, Finset.prod_range_succ]

/-- Leftward shift recurrence $(a; q, p)_{k+1} = \theta_p(a) (a q; q, p)_k$. -/
theorem thetaPochhammer_succ_left (a q p : ℂ) (k : ℕ) :
    thetaPochhammer a q p (k + 1) = TauCeti.qTheta p a * thetaPochhammer (a * q) q p k := by
  rw [thetaPochhammer_def, thetaPochhammer_def, Finset.prod_range_succ', pow_zero, mul_one,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pow_succ', ← mul_assoc]

/-- Multiplicative addition law
$(a; q, p)_{m+n} = (a; q, p)_m (a q^m; q, p)_n$. -/
theorem thetaPochhammer_add (a q p : ℂ) (m n : ℕ) :
    thetaPochhammer a q p (m + n) =
      thetaPochhammer a q p m * thetaPochhammer (a * q ^ m) q p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, thetaPochhammer_succ, ih, thetaPochhammer_succ, mul_assoc, mul_assoc, pow_add]

/-- At $a = 0$, $(0; q, p)_k = 1$. -/
@[simp, grind =]
theorem thetaPochhammer_zero_left (q p : ℂ) (k : ℕ) : thetaPochhammer 0 q p k = 1 := by
  simp [thetaPochhammer_def]

/-- At $a = 1$ and positive length `k + 1`, $(1; q, p)_{k+1} = 0$. -/
@[simp, grind =]
theorem thetaPochhammer_one_left_succ (q p : ℂ) (k : ℕ) :
    thetaPochhammer 1 q p (k + 1) = 0 := by
  rw [thetaPochhammer_succ_left, TauCeti.qTheta_one, zero_mul]

/-- At elliptic nome $p = 0$, `thetaPochhammer` collapses to the classical finite $q$-Pochhammer
symbol `TauCeti.qPochhammer`. -/
@[simp, grind =]
theorem thetaPochhammer_zero_nome (a q : ℂ) (k : ℕ) :
    thetaPochhammer a q 0 k = TauCeti.qPochhammer a q k := by
  simp [thetaPochhammer_def, TauCeti.qPochhammer_def]

/-- Exact vanishing criterion for `thetaPochhammer`: for `‖p‖ < 1`, $a \ne 0$, and $q \ne 0$,
$(a; q, p)_k = 0$ if and only if $a q^j = p^m$ for some $j < k$ and $m \in \mathbb{Z}$. -/
theorem thetaPochhammer_eq_zero_iff {a q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hq : q ≠ 0)
    (k : ℕ) :
    thetaPochhammer a q p k = 0 ↔ ∃ j < k, ∃ m : ℤ, a * q ^ j = p ^ m := by
  simp only [thetaPochhammer_def, Finset.prod_eq_zero_iff, Finset.mem_range]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  exact theta_eq_zero_iff hp (mul_ne_zero ha (pow_ne_zero j hq))

/-- Exact nonvanishing criterion for `thetaPochhammer`: for `‖p‖ < 1`, $a \ne 0$, and $q \ne 0$,
$(a; q, p)_k \ne 0$ if and only if $a q^j \ne p^m$ for all $j < k$ and $m \in \mathbb{Z}$. -/
theorem thetaPochhammer_ne_zero_iff {a q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hq : q ≠ 0)
    (k : ℕ) :
    thetaPochhammer a q p k ≠ 0 ↔ ∀ j < k, ∀ m : ℤ, a * q ^ j ≠ p ^ m := by
  simp [thetaPochhammer_eq_zero_iff hp ha hq k]

/-- Inversion law for theta-shifted factorials: for $a \ne 0$ and $q \ne 0$,
$(a; q, p)_k = (-a)^k q^{k(k-1)/2} (a^{-1}; q^{-1}, p)_k$. -/
theorem thetaPochhammer_inv (p : ℂ) {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    thetaPochhammer a q p k =
      (-a) ^ k * q ^ (k * (k - 1) / 2) * thetaPochhammer a⁻¹ q⁻¹ p k := by
  rw [thetaPochhammer_def, thetaPochhammer_def]
  have hterm : ∀ j ∈ Finset.range k,
      TauCeti.qTheta p (a * q ^ j) =
        ((-a) * q ^ j) * TauCeti.qTheta p (a⁻¹ * (q⁻¹) ^ j) := fun j _ ↦ by
    have hne : a * q ^ j ≠ 0 := mul_ne_zero ha (pow_ne_zero j hq)
    rw [theta_eq_neg_mul_inv p hne, mul_inv, inv_pow]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

/-- Quotient inversion law for theta-shifted factorials: for $a \ne 0$, $b \ne 0$, and $q \ne 0$,
$(a; q, p)_k / (b; q, p)_k = (a / b)^k \bigl((a^{-1}; q^{-1}, p)_k / (b^{-1}; q^{-1}, p)_k\bigr)$.
-/
theorem thetaPochhammer_div_inv (p : ℂ) {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (k : ℕ) :
    thetaPochhammer a q p k / thetaPochhammer b q p k =
      (a / b) ^ k * (thetaPochhammer a⁻¹ q⁻¹ p k / thetaPochhammer b⁻¹ q⁻¹ p k) := by
  rw [thetaPochhammer_inv p ha hq k, thetaPochhammer_inv p hb hq k]
  have hne_q : q ^ (k * (k - 1) / 2) ≠ 0 := pow_ne_zero _ hq
  rw [mul_div_mul_comm, mul_div_mul_comm, div_self hne_q, mul_one, ← div_pow, neg_div_neg_eq]

end ThetaPochhammer

/-! ### Euler's telescoping lemma -/

section EulerTelescoping

private theorem prod_Icc_one_succ {K : Type*} [CommMonoid K] (v : ℕ → K) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (n + 1), v j = (∏ j ∈ Finset.Icc 1 n, v j) * v (n + 1) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- **Unnormalized Euler telescoping identity** over an arbitrary field $K$: if
$t_k = u_k - v_k$ for all $k \le n$ and $v_j \ne 0$ for all $1 \le j \le n$, then
$\sum_{k=0}^n t_k \frac{\prod_{j=0}^{k-1} u_j}{\prod_{j=1}^k v_j} =
\frac{\prod_{j=0}^n u_j}{\prod_{j=1}^n v_j} - v_0$. -/
theorem euler_telescoping_unnormalized {K : Type*} [Field K] (u v t : ℕ → K) (n : ℕ)
    (ht : ∀ k ≤ n, t k = u k - v k) (hv : ∀ j ∈ Finset.Icc 1 n, v j ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        t k * ((∏ j ∈ Finset.range k, u j) / (∏ j ∈ Finset.Icc 1 k, v j)) =
      (∏ j ∈ Finset.range (n + 1), u j) / (∏ j ∈ Finset.Icc 1 n, v j) - v 0 := by
  induction n with
  | zero =>
    have h0 := ht 0 le_rfl
    simp [h0]
  | succ n ih =>
    have hih := ih (fun k hk ↦ ht k (hk.trans (Nat.le_succ n)))
      (fun j hj ↦ hv j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩))
    rw [Finset.sum_range_succ, hih, ht (n + 1) le_rfl]
    have hV : ∏ j ∈ Finset.Icc 1 n, v j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hv j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
    have hvn1 : v (n + 1) ≠ 0 := hv (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    have hU : ∏ j ∈ Finset.range (n + 2), u j = (∏ j ∈ Finset.range (n + 1), u j) * u (n + 1) :=
      Finset.prod_range_succ u (n + 1)
    rw [prod_Icc_one_succ v n, hU]
    field_simp [hV, hvn1]
    ring

private theorem prod_range_succ_eq_zero_mul_Icc {K : Type*} [CommMonoid K] (u : ℕ → K) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), u j = u 0 * ∏ j ∈ Finset.Icc 1 n, u j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, prod_Icc_one_succ u n, mul_assoc]

/-- **Normalized Euler telescoping identity** over an arbitrary field $K$: if
$t_k = u_k - v_k$ for all $k \le n$, $t_0 \ne 0$, $u_0 \ne 0$, and $v_j \ne 0$ for all
$1 \le j \le n$, then
$\sum_{k=0}^n \frac{t_k}{t_0} \frac{\prod_{j=0}^{k-1} u_j}{\prod_{j=1}^k v_j} =
\frac{u_0}{t_0} \left(\frac{\prod_{j=1}^n u_j}{\prod_{j=1}^n v_j} - \frac{v_0}{u_0}\right)$. -/
theorem euler_telescoping {K : Type*} [Field K] (u v t : ℕ → K) (n : ℕ)
    (ht : ∀ k ≤ n, t k = u k - v k) (ht0 : t 0 ≠ 0) (hu0 : u 0 ≠ 0)
    (hv : ∀ j ∈ Finset.Icc 1 n, v j ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (t k / t 0) * ((∏ j ∈ Finset.range k, u j) / (∏ j ∈ Finset.Icc 1 k, v j)) =
      (u 0 / t 0) * ((∏ j ∈ Finset.Icc 1 n, u j) / (∏ j ∈ Finset.Icc 1 n, v j) - v 0 / u 0) := by
  have h := euler_telescoping_unnormalized u v t n ht hv
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (t k / t 0) * ((∏ j ∈ Finset.range k, u j) / (∏ j ∈ Finset.Icc 1 k, v j)) =
        (t 0)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          t k * ((∏ j ∈ Finset.range k, u j) / (∏ j ∈ Finset.Icc 1 k, v j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hV : ∏ j ∈ Finset.Icc 1 n, v j ≠ 0 := Finset.prod_ne_zero_iff.mpr hv
  rw [hsum, h, prod_range_succ_eq_zero_mul_Icc]
  field_simp [ht0, hu0, hV]

/-- Additive collapsing case of Euler telescoping when $v_{k+1} = u_k$ for all $k < n$:
$\sum_{k=0}^n (u_k - v_k) = u_n - v_0$. -/
theorem euler_telescoping_shift {K : Type*} [AddCommGroup K] (u v t : ℕ → K) (n : ℕ)
    (ht : ∀ k ≤ n, t k = u k - v k) (hshift : ∀ k < n, v (k + 1) = u k) :
    ∑ k ∈ Finset.range (n + 1), t k = u n - v 0 := by
  induction n with
  | zero =>
    simp [ht 0 le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ,
      ih (fun k hk ↦ ht k (hk.trans (Nat.le_succ n)))
        (fun k hk ↦ hshift k (hk.trans (Nat.lt_succ_self n))),
      ht (n + 1) le_rfl, hshift n (Nat.lt_succ_self n)]
    abel

/-- Collapsing specialization of `euler_telescoping_unnormalized` when $v_{k+1} = u_k \ne 0$ for
all $k < n$. -/
theorem euler_telescoping_unnormalized_of_shift {K : Type*} [Field K] (u v t : ℕ → K) (n : ℕ)
    (ht : ∀ k ≤ n, t k = u k - v k) (hu : ∀ j < n, u j ≠ 0)
    (hshift : ∀ k < n, v (k + 1) = u k) :
    ∑ k ∈ Finset.range (n + 1),
        t k * ((∏ j ∈ Finset.range k, u j) / (∏ j ∈ Finset.Icc 1 k, v j)) =
      u n - v 0 := by
  have hprod : ∀ m ≤ n, ∏ j ∈ Finset.Icc 1 m, v j = ∏ j ∈ Finset.range m, u j := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [prod_Icc_one_succ v m, Finset.prod_range_succ,
        ihm (Nat.le_of_succ_le hm), hshift m (Nat.lt_of_succ_le hm)]
  have hv : ∀ j ∈ Finset.Icc 1 n, v j ≠ 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hkn : k < n := by omega
    rw [hshift k hkn]
    exact hu k hkn
  have h := euler_telescoping_unnormalized u v t n ht hv
  rw [hprod n le_rfl, Finset.prod_range_succ, mul_div_cancel_left₀ _
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hu j (Finset.mem_range.mp hj))] at h
  exact h

end EulerTelescoping

/-! ### Domain-authentic witnesses and hypothesis sharpness -/

section Witnesses

private theorem qTheta_half_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    TauCeti.qTheta (1 / 2) z ≠ 0 := by
  refine TauCeti.qTheta_ne_zero (by norm_num) fun k hk ↦ hz ?_
  rw [hk, show ((1 / 2 : ℂ) ^ k) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_im]

-- Sharpness counterexample showing that the hypothesis $p \ne 0$ cannot be omitted from
-- `theta_div_left`: at $p = 0$ and $a = 2$, $\theta_0(0 / 2) = 1 \ne -1 = \theta_0(2)$.
example :
    TauCeti.qTheta 0 (0 / (2 : ℂ)) ≠ TauCeti.qTheta 0 2 := by
  simp
  norm_num

-- Non-degenerate witness for `weierstrass_theta_addition` at $p = 0$ with all three terms
-- explicitly nonzero.
example :
    TauCeti.qTheta (0 : ℂ) (2 * 3) * TauCeti.qTheta (0 : ℂ) (2 / 3) *
          TauCeti.qTheta (0 : ℂ) (5 * 7) * TauCeti.qTheta (0 : ℂ) (5 / 7) -
        TauCeti.qTheta (0 : ℂ) (2 * 7) * TauCeti.qTheta (0 : ℂ) (2 / 7) *
          TauCeti.qTheta (0 : ℂ) (5 * 3) * TauCeti.qTheta (0 : ℂ) (5 / 3) =
      (5 / 3 : ℂ) * (TauCeti.qTheta (0 : ℂ) (3 * 7) * TauCeti.qTheta (0 : ℂ) (3 / 7) *
          TauCeti.qTheta (0 : ℂ) (2 * 5) * TauCeti.qTheta (0 : ℂ) (2 / 5)) ∧
      (5 / 3 : ℂ) * (TauCeti.qTheta (0 : ℂ) (3 * 7) * TauCeti.qTheta (0 : ℂ) (3 / 7) *
          TauCeti.qTheta (0 : ℂ) (2 * 5) * TauCeti.qTheta (0 : ℂ) (2 / 5)) ≠ 0 := by
  refine ⟨weierstrass_theta_addition (p := (0 : ℂ)) (x := (2 : ℂ)) (y := (3 : ℂ))
    (u := (5 : ℂ)) (v := (7 : ℂ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  simp only [theta_zero_left]
  norm_num

-- Non-degenerate witness for `weierstrass_theta_addition` at $p = 1/2$ ($\lVert 1/2 \rVert < 1$)
-- with genuinely complex arguments $(1+i, 2+i, 4+i, 8+i)$ and every term nonzero.
example :
    ‖(1 / 2 : ℂ)‖ < 1 ∧
      let x : ℂ := 1 + Complex.I
      let y : ℂ := 2 + Complex.I
      let u : ℂ := 4 + Complex.I
      let v : ℂ := 8 + Complex.I
      (TauCeti.qTheta (1 / 2) (x * y) * TauCeti.qTheta (1 / 2) (x / y) *
            TauCeti.qTheta (1 / 2) (u * v) * TauCeti.qTheta (1 / 2) (u / v) -
          TauCeti.qTheta (1 / 2) (x * v) * TauCeti.qTheta (1 / 2) (x / v) *
            TauCeti.qTheta (1 / 2) (u * y) * TauCeti.qTheta (1 / 2) (u / y) =
        (u / y) * (TauCeti.qTheta (1 / 2) (y * v) * TauCeti.qTheta (1 / 2) (y / v) *
            TauCeti.qTheta (1 / 2) (x * u) * TauCeti.qTheta (1 / 2) (x / u))) ∧
      TauCeti.qTheta (1 / 2) (x * y) * TauCeti.qTheta (1 / 2) (x / y) *
          TauCeti.qTheta (1 / 2) (u * v) * TauCeti.qTheta (1 / 2) (u / v) ≠ 0 ∧
      TauCeti.qTheta (1 / 2) (x * v) * TauCeti.qTheta (1 / 2) (x / v) *
          TauCeti.qTheta (1 / 2) (u * y) * TauCeti.qTheta (1 / 2) (u / y) ≠ 0 ∧
      (u / y) * (TauCeti.qTheta (1 / 2) (y * v) * TauCeti.qTheta (1 / 2) (y / v) *
          TauCeti.qTheta (1 / 2) (x * u) * TauCeti.qTheta (1 / 2) (x / u)) ≠ 0 := by
  have hp : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hx : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hy : (2 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hu : (4 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hv : (8 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have him_mul (a b : ℝ) (hab : a + b ≠ 0) :
      (((a : ℂ) + Complex.I) * ((b : ℂ) + Complex.I)).im ≠ 0 := by
    simp [Complex.mul_im, hab]
  have him_div (a b : ℝ) (hab : a ≠ b) :
      (((a : ℂ) + Complex.I) / ((b : ℂ) + Complex.I)).im ≠ 0 := by
    intro h
    have him : b / (b ^ 2 + 1) - a / (b ^ 2 + 1) = 0 := by
      simpa [Complex.div_im, Complex.normSq_apply, sq] using h
    have hba : (b - a) / (b ^ 2 + 1) = 0 := by
      rw [sub_div]
      exact him
    exact hab (by linarith [(div_eq_zero_iff.mp hba).resolve_right (by positivity)])
  have hpair_ne (a b c d : ℝ) (hab : a + b ≠ 0) (hab' : a ≠ b)
      (hcd : c + d ≠ 0) (hcd' : c ≠ d) :
      TauCeti.qTheta (1 / 2) (((a : ℂ) + Complex.I) * ((b : ℂ) + Complex.I)) *
          TauCeti.qTheta (1 / 2) (((a : ℂ) + Complex.I) / ((b : ℂ) + Complex.I)) *
          TauCeti.qTheta (1 / 2) (((c : ℂ) + Complex.I) * ((d : ℂ) + Complex.I)) *
          TauCeti.qTheta (1 / 2) (((c : ℂ) + Complex.I) / ((d : ℂ) + Complex.I)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (qTheta_half_ne_zero_of_im_ne_zero (him_mul a b hab))
          (qTheta_half_ne_zero_of_im_ne_zero (him_div a b hab')))
        (qTheta_half_ne_zero_of_im_ne_zero (him_mul c d hcd)))
      (qTheta_half_ne_zero_of_im_ne_zero (him_div c d hcd'))
  refine ⟨hp, weierstrass_theta_addition hp hx hy hu hv, ?_, ?_, ?_⟩
  · simpa using hpair_ne 1 2 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa using hpair_ne 1 8 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mul_ne_zero (div_ne_zero hu hy) <| by
      simpa using hpair_ne 2 8 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Concrete nonvanishing and vanishing witnesses for `thetaPochhammer` at $p = 1/2$.
example :
    thetaPochhammer (1 + Complex.I) (2 + Complex.I) (1 / 2) 2 ≠ 0 ∧
      thetaPochhammer 1 (2 + Complex.I) (1 / 2) 2 = 0 := by
  refine ⟨?_, thetaPochhammer_one_left_succ (2 + Complex.I) (1 / 2) 1⟩
  rw [thetaPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one,
    mul_one]
  refine mul_ne_zero (qTheta_half_ne_zero_of_im_ne_zero (by norm_num))
    (qTheta_half_ne_zero_of_im_ne_zero ?_)
  simp [Complex.mul_im]
  norm_num

-- Concrete nome-$0$ evaluation witness for `thetaPochhammer`:
-- $(1/2; 1/3, 0)_2 = (1 - 1/2)(1 - 1/6) = 5/12$.
example :
    thetaPochhammer (1 / 2) (1 / 3) 0 2 = 5 / 12 := by
  rw [thetaPochhammer_zero_nome, TauCeti.qPochhammer_def, Finset.prod_range_succ,
    Finset.prod_range_one]
  norm_num

-- Non-tautological rational witness for `euler_telescoping` with $u_k = k^2 + 2$, $v_k = k + 1$,
-- $t_k = k^2 - k + 1$, and $n = 2$.
example :
    let u : ℕ → ℚ := fun k ↦ (k : ℚ) ^ 2 + 2
    let v : ℕ → ℚ := fun k ↦ (k : ℚ) + 1
    let t : ℕ → ℚ := fun k ↦ (k : ℚ) ^ 2 - (k : ℚ) + 1
    ∑ k ∈ Finset.range 3,
        (t k / t 0) * ((∏ j ∈ Finset.range k, u j) / (∏ j ∈ Finset.Icc 1 k, v j)) = 5 ∧
      (u 0 / t 0) *
        ((∏ j ∈ Finset.Icc 1 2, u j) / (∏ j ∈ Finset.Icc 1 2, v j) - v 0 / u 0) = 5 := by
  intro u v t
  have htel := euler_telescoping u v t 2
    (fun k _ ↦ by simp only [u, v, t]; ring)
    (by simp [t]) (by simp [u])
    (fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      positivity)
  have hrhs : (u 0 / t 0) *
      ((∏ j ∈ Finset.Icc 1 2, u j) / (∏ j ∈ Finset.Icc 1 2, v j) - v 0 / u 0) = 5 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [u, v, t, hIcc]
    norm_num
  exact ⟨htel.trans hrhs, hrhs⟩

end Witnesses

end PaperLib.EllipticHypergeometric
