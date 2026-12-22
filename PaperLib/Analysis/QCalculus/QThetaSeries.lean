module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Canonical $q$-Theta Series and Riemann's Four-Term Theta Identity

Analytic theory of the canonical bilateral $q$-theta series `QCalculus.qThetaSeries` and Riemann's
four-term theta identity on top of `TauCeti.qPochhammerInf`, `TauCeti.qTheta`,
`QCalculus.tsum_jacobi_triple_product_pos`, and `UpperHalfPlane.jacobiOddTheta`:

1. **Canonical $q$-theta series `QCalculus.qThetaSeries`**: Jacobi triple product factorization,
   equivalence with `TauCeti.qTheta`, $q$-shift, inversion, and integer-power quasi-periodicity
   laws, exact zero locus $x = -q^k$, connection to `UpperHalfPlane.jacobiOddTheta`, holomorphy on
   $\mathbb{C} \setminus \{0\}$, and derivative $(q; q)_\infty^3$ at $x = -1$.
2. **Riemann's four-term theta identity**: proved by double-periodicity and Liouville's theorem
   after cancelling simple lattice poles, in both cleared multiplicative and quotient forms.

## Main declarations

* Canonical $q$-theta series: `QCalculus.qThetaSeries`, `QCalculus.qThetaSeries_def`,
  `QCalculus.qThetaSeries_zero_left`, `QCalculus.qThetaSeries_zero_right`,
  `QCalculus.summable_norm_qThetaSeries`, `QCalculus.summable_qThetaSeries`,
  `QCalculus.qThetaSeries_eq_tripleProduct`, `QCalculus.qThetaSeries_eq_qPochhammerInf_mul_qTheta`,
  `QCalculus.qThetaSeries_mul_q`, `QCalculus.qThetaSeries_inv`, `QCalculus.qThetaSeries_mul_zpow`,
  `QCalculus.qThetaSeries_eq_zero_iff`, `QCalculus.qThetaSeries_neg_one`,
  `QCalculus.qThetaSeries_neg_cexp_eq_jacobiOddTheta`, `QCalculus.differentiableOn_qThetaSeries`,
  `QCalculus.hasDerivAt_qThetaSeries_neg_one`.
* Riemann's four-term theta identity: `QCalculus.riemann_theta_identity_mul`,
  `QCalculus.riemann_theta_identity`.

## References

* G. Shibukawa, S. Tsuchimi, *A generalization of Zwegers' multivariable $μ$-function*,
  arXiv:2503.11955 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Canonical $q$-theta series `qThetaSeries` -/

section QThetaSeries

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The canonical bilateral $q$-theta series $\theta_q(x) = \sum_{n \in \mathbb{Z}} x^n
q^{n(n - 1)/2}$ over a normed field `𝕜`. -/
noncomputable def qThetaSeries (q x : 𝕜) : 𝕜 :=
  ∑' n : ℤ, x ^ n * q ^ (n * (n - 1) / 2)

/-- Defining bilateral series for `QCalculus.qThetaSeries`. -/
theorem qThetaSeries_def (q x : 𝕜) :
    qThetaSeries q x = ∑' n : ℤ, x ^ n * q ^ (n * (n - 1) / 2) := by rfl

/-- Degenerate base evaluation $\theta_0(x) = 1 + x$ over any normed field `𝕜`. -/
@[simp, grind =]
theorem qThetaSeries_zero_left (x : 𝕜) : qThetaSeries 0 x = 1 + x := by
  rw [qThetaSeries_def, tsum_eq_sum (s := {(0 : ℤ), (1 : ℤ)})]
  · simp
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : 0 < n * (n - 1) / 2 := by
      have hge : 2 ≤ n * (n - 1) := by
        rcases Int.lt_or_gt_of_ne hn.1 with h0 | h0
        · have : n ≤ -1 := by omega
          nlinarith
        · have : 2 ≤ n := by omega
          nlinarith
      omega
    rw [zero_zpow _ hpos.ne', mul_zero]

/-- At argument $x = 0$, the bilateral series reduces to the $n = 0$ term: $\theta_q(0) = 1$. -/
@[simp, grind =]
theorem qThetaSeries_zero_right (q : 𝕜) : qThetaSeries q 0 = 1 := by
  rw [qThetaSeries_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    rw [zero_zpow n hn, zero_mul]

section Complete

variable [CompleteSpace 𝕜]

/-- Absolute summability of `QCalculus.qThetaSeries` for $\lVert q \rVert < 1$ and $x \ne 0$. -/
theorem summable_norm_qThetaSeries {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun n : ℤ ↦ ‖x ^ n * q ^ (n * (n - 1) / 2)‖ := by
  refine (summable_norm_jacobi_triple_product hq (neg_ne_zero.mpr hx)).congr fun n ↦ ?_
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  ring

/-- Summability of `QCalculus.qThetaSeries` for $\lVert q \rVert < 1$ and $x \ne 0$. -/
theorem summable_qThetaSeries {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun n : ℤ ↦ x ^ n * q ^ (n * (n - 1) / 2) :=
  (summable_norm_qThetaSeries hq hx).of_norm

/-- Jacobi triple product factorization of `QCalculus.qThetaSeries`: for $\lVert q \rVert < 1$ and
$x \ne 0$, $\theta_q(x) = (q; q)_\infty (-x; q)_\infty (-q / x; q)_\infty$. -/
theorem qThetaSeries_eq_tripleProduct {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    qThetaSeries q x =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-x) q *
        TauCeti.qPochhammerInf (-q / x) q := by
  rw [qThetaSeries_def, ← tsum_jacobi_triple_product_pos hq hx]
  exact tsum_congr fun n ↦ mul_comm _ _

/-- Product-theta factorization $\theta_q(x) = (q; q)_\infty \theta_q^{\mathrm{TC}}(-x)$ for
$\lVert q \rVert < 1$ and $x \ne 0$. -/
theorem qThetaSeries_eq_qPochhammerInf_mul_qTheta {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    qThetaSeries q x = TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-x) := by
  rw [qThetaSeries_eq_tripleProduct hq hx, TauCeti.qTheta_eq_qPochhammerInf_mul hq (-x)]
  have hdiv : q * (-x)⁻¹ = -q / x := by ring
  rw [hdiv, mul_assoc]

/-- Quasi-periodicity under $q$-shift: $\theta_q(x) = x\,\theta_q(x q)$ for $\lVert q \rVert < 1$,
$q \ne 0$, and $x \ne 0$. -/
theorem qThetaSeries_mul_q {q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0) :
    qThetaSeries q x = x * qThetaSeries q (x * q) := by
  have hxq : x * q ≠ 0 := mul_ne_zero hx hq0
  rw [qThetaSeries_eq_qPochhammerInf_mul_qTheta hq hx,
    qThetaSeries_eq_qPochhammerInf_mul_qTheta hq hxq]
  have hstep := TauCeti.qTheta_mul_left hq hq0 (neg_ne_zero.mpr hx)
  rw [show q * (-x) = -(x * q) by ring, inv_neg] at hstep
  rw [hstep]
  field_simp [hx]

/-- Inversion identity $\theta_q(x) = x\,\theta_q(x^{-1})$ for $\lVert q \rVert < 1$ and
$x \ne 0$. -/
theorem qThetaSeries_inv {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    qThetaSeries q x = x * qThetaSeries q x⁻¹ := by
  rw [qThetaSeries_eq_tripleProduct hq hx, qThetaSeries_eq_tripleProduct hq (inv_ne_zero hx)]
  have h1 := TauCeti.qPochhammerInf_eq_mul_shift hq (-x)
  have h2 := TauCeti.qPochhammerInf_eq_mul_shift hq (-x⁻¹)
  rw [show -x * q = -q / x⁻¹ by field_simp [hx]] at h1
  rw [show -x⁻¹ * q = -q / x by field_simp [hx]] at h2
  rw [h1, h2]
  have hfac : x * (1 - -x⁻¹) = 1 - -x := by field_simp [hx]; ring
  calc TauCeti.qPochhammerInf q q * ((1 - -x) * TauCeti.qPochhammerInf (-q / x⁻¹) q) *
        TauCeti.qPochhammerInf (-q / x) q
      = (1 - -x) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q / x⁻¹) q *
          TauCeti.qPochhammerInf (-q / x) q) := by ring
    _ = x * (TauCeti.qPochhammerInf q q * ((1 - -x⁻¹) * TauCeti.qPochhammerInf (-q / x) q) *
          TauCeti.qPochhammerInf (-q / x⁻¹) q) := by rw [← hfac]; ring

/-- Integer-power quasi-periodicity
$\theta_q(x q^k) = x^{-k} q^{-k(k - 1)/2} \theta_q(x)$ for $\lVert q \rVert < 1$, $q \ne 0$,
$x \ne 0$, and $k \in \mathbb{Z}$. -/
theorem qThetaSeries_mul_zpow {q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0) (k : ℤ) :
    qThetaSeries q (x * q ^ k) =
      x ^ (-k) * q ^ (-(k * (k - 1) / 2)) * qThetaSeries q x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hxm : x * q ^ (m : ℤ) ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hq0)
    have hadd : x * q ^ ((m : ℤ) + 1) = (x * q ^ (m : ℤ)) * q := by
      rw [zpow_add₀ hq0, zpow_one, mul_assoc]
    have hstep := qThetaSeries_mul_q hq hq0 hxm
    rw [← hadd] at hstep
    have hinv : qThetaSeries q (x * q ^ ((m : ℤ) + 1)) =
        (x * q ^ (m : ℤ))⁻¹ * qThetaSeries q (x * q ^ (m : ℤ)) := by
      rw [hstep, inv_mul_cancel_left₀ hxm]
    rw [hinv, ih]
    have hexp : -(((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2) =
        -((m : ℤ) * ((m : ℤ) - 1) / 2) + (-(m : ℤ)) := by
      have hm1 : ((m : ℤ) + 1) * (m : ℤ) = (m : ℤ) * ((m : ℤ) - 1) + 2 * (m : ℤ) := by ring
      rw [add_sub_cancel_right, hm1, Int.add_mul_ediv_left _ _ (by norm_num)]
      ring
    have hpow_x : x ^ (-((m : ℤ) + 1)) = x⁻¹ * x ^ (-(m : ℤ)) := by
      rw [neg_add, zpow_add₀ hx, zpow_neg_one x, mul_comm]
    have hpow_q : q ^ (-(((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2)) =
        (q ^ (m : ℤ))⁻¹ * q ^ (-((m : ℤ) * ((m : ℤ) - 1) / 2)) := by
      rw [hexp, add_comm, zpow_add₀ hq0, zpow_neg]
    rw [hpow_x, hpow_q]
    have hx_ne : x ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ hx
    have hq_ne : q ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ hq0
    field_simp [hx, hq0, hx_ne, hq_ne]
  | pred m ih =>
    set k' : ℤ := -(m : ℤ) - 1
    have hk1 : k' + 1 = -(m : ℤ) := by omega
    have hxk : x * q ^ k' ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hq0)
    have hadd : (x * q ^ k') * q = x * q ^ (-(m : ℤ)) := by
      rw [← hk1, zpow_add₀ hq0, zpow_one, mul_assoc]
    rw [qThetaSeries_mul_q hq hq0 hxk, hadd, ih]
    have hexp : (k' : ℤ) + -( -(m : ℤ) * (-(m : ℤ) - 1) / 2) = -(k' * (k' - 1) / 2) := by
      have hm1 : (-(m : ℤ)) * (-(m : ℤ) - 1) = k' * (k' - 1) + 2 * k' := by
        dsimp only [k']; ring
      rw [hm1, Int.add_mul_ediv_left _ _ (by norm_num)]
      ring
    have hpow_x : (x * q ^ k') * x ^ (-(-(m : ℤ))) = x ^ (-k') * q ^ k' := by
      rw [← hk1, neg_add, zpow_add₀ hx, zpow_neg_one x]
      field_simp [hx]
    rw [← hexp, zpow_add₀ hq0]
    calc (x * q ^ k') * (x ^ (-(-(m : ℤ))) * q ^ (-(-(m : ℤ) * (-(m : ℤ) - 1) / 2)) *
          qThetaSeries q x)
        = ((x * q ^ k') * x ^ (-(-(m : ℤ)))) * q ^ (-(-(m : ℤ) * (-(m : ℤ) - 1) / 2)) *
            qThetaSeries q x := by ring
      _ = x ^ (-k') * (q ^ k' * q ^ (-(-(m : ℤ) * (-(m : ℤ) - 1) / 2))) *
            qThetaSeries q x := by rw [hpow_x]; ring

private lemma qPochhammerInf_eq_zero_iff {a q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = 0 ↔ ∃ k : ℕ, a * q ^ k = 1 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact TauCeti.qPochhammerInf_ne_zero hq hne h0
  · rintro ⟨k, hk⟩
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a (k + 1)
    have hpk : TauCeti.qPochhammer a q (k + 1) = 0 :=
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨k, Nat.lt_succ_self k, hk⟩
    rw [hfac, hpk, zero_mul]

/-- Exact zero locus of `QCalculus.qThetaSeries`: for $\lVert q \rVert < 1$, $q \ne 0$, and
$x \ne 0$, $\theta_q(x) = 0$ if and only if $x = -q^k$ for some $k \in \mathbb{Z}$. -/
theorem qThetaSeries_eq_zero_iff {q x : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0) :
    qThetaSeries q x = 0 ↔ ∃ k : ℤ, x = -(q ^ k) := by
  rw [qThetaSeries_eq_tripleProduct hq hx, mul_eq_zero, mul_eq_zero,
    or_iff_right (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq),
    qPochhammerInf_eq_zero_iff hq, qPochhammerInf_eq_zero_iff hq]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨-(k : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
      have h1 : (-x) = (q ^ k)⁻¹ := eq_inv_of_mul_eq_one_left hk
      exact neg_eq_iff_eq_neg.mp h1
    · refine ⟨(k + 1 : ℕ), ?_⟩
      have h1 : (-q / x) * q ^ k = 1 := hk
      have h2 : -(q ^ (k + 1)) = x := by
        rw [pow_succ']
        calc -(q * q ^ k) = -q * q ^ k := by ring
          _ = x * ((-q / x) * q ^ k) := by field_simp [hx]
          _ = x := by rw [h1, mul_one]
      rw [zpow_natCast, h2]
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n =>
      rcases n with _ | m
      · left; refine ⟨0, by simp⟩
      · right; refine ⟨m, ?_⟩
        have hq0' : q ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq0
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ']
        field_simp [hq0']
    | negSucc n =>
      left; refine ⟨n + 1, ?_⟩
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
      simp [pow_ne_zero (n + 1) hq0]

/-- Vanishing at $-1$: $\theta_q(-1) = 0$ for $\lVert q \rVert < 1$. -/
@[simp]
theorem qThetaSeries_neg_one {q : 𝕜} (hq : ‖q‖ < 1) : qThetaSeries q (-1) = 0 := by
  rw [qThetaSeries_eq_qPochhammerInf_mul_qTheta hq (by norm_num : (-1 : 𝕜) ≠ 0), neg_neg,
    TauCeti.qTheta_one, mul_zero]

end Complete

end QThetaSeries

/-! ### Complex-analytic properties of `qThetaSeries` and link to `UpperHalfPlane.jacobiOddTheta` -/

section ComplexQTheta

open Complex
open scoped Real UpperHalfPlane

/-- Relation between `QCalculus.qThetaSeries` and `UpperHalfPlane.jacobiOddTheta`: for $\tau \in
\mathbb{H}$ and $u \in \mathbb{C}$,
$\theta_{e^{2\pi i \tau}}(-e^{2\pi i u}) = i e^{\pi i u - \pi i \tau / 4} \vartheta(\tau, u)$.
-/
theorem qThetaSeries_neg_cexp_eq_jacobiOddTheta (τ : ℍ) (u : ℂ) :
    qThetaSeries (cexp (2 * π * I * (τ : ℂ))) (-cexp (2 * π * I * u)) =
      I * cexp (π * I * u - π * I * (τ : ℂ) / 4) * τ.jacobiOddTheta u := by
  have hs := ((UpperHalfPlane.hasSum_jacobiOddTheta τ u).mul_left
    (I * cexp (π * I * u - π * I * (τ : ℂ) / 4)))
  have hs' := (Equiv.addRight (1 : ℤ)).symm.hasSum_iff.mpr hs
  rw [qThetaSeries_def]
  refine (tsum_congr fun m ↦ ?_).trans hs'.tsum_eq
  dsimp only [Function.comp_apply]
  set n : ℤ := (Equiv.addRight (1 : ℤ)).symm m
  have hm : (m : ℂ) = (n : ℂ) + 1 := by
    have hn : m = n + 1 := ((Equiv.addRight (1 : ℤ)).apply_symm_apply m).symm
    exact_mod_cast hn
  have hI : I = cexp (π * I / 2) := by
    rw [show π * I / 2 = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have heven : ((m * (m - 1) / 2 : ℤ) : ℂ) * 2 = (m : ℂ) * ((m : ℂ) - 1) := by
    have h2 : (m * (m - 1) / 2) * 2 = m * (m - 1) :=
      Int.ediv_mul_cancel (Int.even_mul_pred_self m).two_dvd
    exact_mod_cast h2
  have hterm : (-cexp (2 * π * I * u)) ^ m =
      cexp (π * I * (m : ℂ)) * cexp (2 * π * I * u * (m : ℂ)) := by
    rw [neg_eq_neg_one_mul, mul_zpow, ← Complex.exp_pi_mul_I, ← exp_intCast_mul,
      ← exp_intCast_mul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hqpow : (cexp (2 * π * I * (τ : ℂ))) ^ (m * (m - 1) / 2) =
      cexp (π * I * (m : ℂ) * ((m : ℂ) - 1) * (τ : ℂ)) := by
    rw [← exp_intCast_mul]
    congr 1
    calc ((m * (m - 1) / 2 : ℤ) : ℂ) * (2 * π * I * (τ : ℂ))
        = π * I * (((m * (m - 1) / 2 : ℤ) : ℂ) * 2) * (τ : ℂ) := by ring
      _ = π * I * (m : ℂ) * ((m : ℂ) - 1) * (τ : ℂ) := by rw [heven]; ring
  have hpref : I * cexp (π * I * u - π * I * (τ : ℂ) / 4) =
      cexp (π * I / 2 + (π * I * u - π * I * (τ : ℂ) / 4)) := by
    rw [Complex.exp_add, ← hI]
  rw [hterm, hqpow, hpref, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hm]
  ring

/-- For $\lVert q \rVert < 1$, `QCalculus.qThetaSeries q` is holomorphic on $\mathbb{C} \setminus
\{0\}$. -/
theorem differentiableOn_qThetaSeries {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (qThetaSeries q) {0}ᶜ := by
  have hdiff : DifferentiableOn ℂ (fun x : ℂ ↦ TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-x))
      {0}ᶜ := by
    refine ((TauCeti.differentiableOn_qTheta hq).comp differentiableOn_id.neg ?_).const_mul _
    intro x hx
    exact neg_ne_zero.mpr hx
  refine hdiff.congr fun x hx ↦ ?_
  exact qThetaSeries_eq_qPochhammerInf_mul_qTheta hq hx

/-- Derivative of `QCalculus.qThetaSeries q` at $x = -1$ for $\lVert q \rVert < 1$:
$\theta_q'(-1) = (q; q)_\infty^3$. -/
theorem hasDerivAt_qThetaSeries_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (qThetaSeries q) (TauCeti.qPochhammerInf q q ^ 3) (-1) := by
  have hθ := TauCeti.hasDerivAt_qTheta_one hq
  have hcomp : HasDerivAt (fun x : ℂ ↦ TauCeti.qTheta q (-x))
      ((-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) * (-1)) (-1) :=
    hθ.comp_of_eq (-1 : ℂ) ((hasDerivAt_id (-1 : ℂ)).neg) (by norm_num)
  have hmul : HasDerivAt (fun x : ℂ ↦ TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-x))
      (TauCeti.qPochhammerInf q q * ((-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) * (-1))) (-1) :=
    hcomp.const_mul (TauCeti.qPochhammerInf q q)
  have hqinf : (∏' n : ℕ, (1 - q ^ (n + 1))) = TauCeti.qPochhammerInf q q := by
    rw [TauCeti.qPochhammerInf_def]
    simpa only [mul_one] using TauCeti.tprod_one_sub_pow_mul_eq hq (1 : ℂ)
  have hval : TauCeti.qPochhammerInf q q * ((-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) * (-1)) =
      TauCeti.qPochhammerInf q q ^ 3 := by
    rw [hqinf]; ring
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (by norm_num : (-1 : ℂ) ∈ ({0}ᶜ : Set ℂ))]
    with x hx
  exact qThetaSeries_eq_qPochhammerInf_mul_qTheta hq hx

end ComplexQTheta

/-! ### Riemann's four-term theta identity -/

section RiemannTheta

open Complex Filter Topology
open scoped Real UpperHalfPlane

private lemma exists_upperHalfPlane_cexp_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℍ, cexp (2 * π * I * (τ : ℂ)) = q := by
  set z : ℂ := Complex.log q / (2 * π * I)
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have him : 0 < z.im := by
    have hlog : Complex.log q = (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * I := by
      simpa [Complex.log_re, Complex.log_im] using (Complex.re_add_im (Complex.log q)).symm
    have hzim : z.im = -Real.log ‖q‖ / (2 * π) := by
      have hz' : z = ((Complex.arg q / (2 * π) : ℝ) : ℂ) +
          ((-Real.log ‖q‖ / (2 * π) : ℝ) : ℂ) * I := by
        dsimp only [z]
        rw [hlog]
        push_cast
        have hI2 : I ^ 2 = -1 := I_sq
        field_simp [h2pi, Real.pi_ne_zero]
        linear_combination (Real.log ‖q‖ : ℂ) * hI2
      rw [hz']
      simp only [add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
    rw [hzim]
    exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hq0) hq)) (by positivity)
  refine ⟨UpperHalfPlane.mk z him, ?_⟩
  rw [UpperHalfPlane.coe_mk]
  dsimp only [z]
  rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hq0]

private lemma exists_cexp_eq {z : ℂ} (hz : z ≠ 0) : ∃ w : ℂ, cexp (2 * π * I * w) = z := by
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨Complex.log z / (2 * π * I), ?_⟩
  rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hz]

private lemma cexp_two_pi_i_add_one (w : ℂ) :
    cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w) := by
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma cexp_two_pi_i_add_tau {q : ℂ} {τ : ℍ}
    (hqτ : cexp (2 * π * I * (τ : ℂ)) = q) (w : ℂ) :
    cexp (2 * π * I * (w + (τ : ℂ))) = cexp (2 * π * I * w) * q := by
  rw [mul_add, Complex.exp_add, hqτ]

private lemma qThetaSeries_neg_mul_q_inv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    qThetaSeries q (z * q⁻¹) = z * q⁻¹ * qThetaSeries q z := by
  have hzq : z * q⁻¹ ≠ 0 := mul_ne_zero hz (inv_ne_zero hq0)
  have h := qThetaSeries_mul_q hq hq0 hzq
  rw [mul_assoc z q⁻¹ q, inv_mul_cancel₀ hq0, mul_one] at h
  exact h

private lemma qThetaSeries_mul_q_eq_inv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    qThetaSeries q (z * q) = z⁻¹ * qThetaSeries q z := by
  have h := qThetaSeries_mul_q hq hq0 hz
  calc qThetaSeries q (z * q) = z⁻¹ * (z * qThetaSeries q (z * q)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = z⁻¹ * qThetaSeries q z := by rw [← h]

private lemma differentiableAt_qThetaSeries_comp {q : ℂ} (hq : ‖q‖ < 1) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ qThetaSeries q (g w)) z :=
  ((differentiableOn_qThetaSeries hq).differentiableAt
    (isOpen_compl_singleton.mem_nhds hg0)).comp z hg

private lemma hasDerivAt_qThetaSeries_neg_cexp_sub {q : ℂ} (hq : ‖q‖ < 1) (u₀ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ qThetaSeries q (-cexp (2 * π * I * (w - u₀))))
      (-(2 * π * I) * TauCeti.qPochhammerInf q q ^ 3) u₀ := by
  have harg : HasDerivAt (fun w : ℂ ↦ 2 * π * I * (w - u₀)) (2 * π * I * 1) u₀ :=
    ((hasDerivAt_id u₀).sub_const u₀).const_mul (2 * π * I)
  have hlin : HasDerivAt (fun w : ℂ ↦ -cexp (2 * π * I * (w - u₀))) (-(2 * π * I)) u₀ := by
    have h1 := harg.cexp.neg
    rw [sub_self, mul_zero, Complex.exp_zero, mul_one, one_mul] at h1
    exact h1
  have hcomp := (hasDerivAt_qThetaSeries_neg_one hq).comp_of_eq u₀ hlin
    (by simp [sub_self, mul_zero, Complex.exp_zero])
  rwa [mul_comm (TauCeti.qPochhammerInf q q ^ 3)] at hcomp

private lemma eq_zero_of_dense_eq_zero {F : ℂ → ℂ} {s : Set ℂ} (hs : Dense s)
    {z : ℂ} (hcont : ContinuousAt F z) (hzero : ∀ w ∈ s, F w = 0) : F z = 0 := by
  have hne : (𝓝[s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs z)
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦ (hzero w hw).symm))

private lemma continuousOn_qThetaSeries {q : ℂ} (hq : ‖q‖ < 1) :
    ContinuousOn (qThetaSeries q) {0}ᶜ :=
  (differentiableOn_qThetaSeries hq).continuousOn

private lemma continuousAt_qThetaSeries_comp {q : ℂ} (hq : ‖q‖ < 1) {g : ℂ → ℂ} {z : ℂ}
    (hg : ContinuousAt g z) (hg0 : g z ≠ 0) :
    ContinuousAt (fun w ↦ qThetaSeries q (g w)) z :=
  ((continuousOn_qThetaSeries hq).continuousAt (isOpen_compl_singleton.mem_nhds hg0)).comp
    (f := g) hg

private lemma riemann_theta_identity_mul_generic {q a x₀ x₁ y : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hx₀_q : ∀ m : ℤ, x₀ ≠ q ^ m) (hx₁_q : ∀ m : ℤ, x₁ ≠ q ^ m)
    (hx₀₁_q : ∀ m : ℤ, x₀ * x₁ ≠ q ^ m)
    (hy_x₀ : ∀ m : ℤ, y ≠ x₀ * q ^ m) (hy_x₁ : ∀ m : ℤ, y ≠ x₁⁻¹ * q ^ m) :
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁) *
        qThetaSeries q (-x₀ / y) * qThetaSeries q (-x₁ * y) -
      qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y) *
        qThetaSeries q (-x₀) * qThetaSeries q (-x₁) =
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * y / x₀) * (-x₀ / y) := by
  obtain ⟨τ, hqτ⟩ := exists_upperHalfPlane_cexp_eq hq hq0
  obtain ⟨u₀, hu₀⟩ := exists_cexp_eq hx₀
  obtain ⟨u₁, hu₁⟩ := exists_cexp_eq hx₁
  obtain ⟨w_y, hwy⟩ := exists_cexp_eq hy
  set L : PeriodPair := τ.periodPair
  set C₁ : ℂ := qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁)
  set C₂ : ℂ := qThetaSeries q (-x₀) * qThetaSeries q (-x₁)
  have hθx₀ : qThetaSeries q (-x₀) ≠ 0 := by
    intro h0
    rw [qThetaSeries_eq_zero_iff hq hq0 (neg_ne_zero.mpr hx₀)] at h0
    obtain ⟨m, hm⟩ := h0
    exact hx₀_q m (neg_inj.mp hm)
  have hθx₁ : qThetaSeries q (-x₁) ≠ 0 := by
    intro h0
    rw [qThetaSeries_eq_zero_iff hq hq0 (neg_ne_zero.mpr hx₁)] at h0
    obtain ⟨m, hm⟩ := h0
    exact hx₁_q m (neg_inj.mp hm)
  have hC₂ : C₂ ≠ 0 := mul_ne_zero hθx₀ hθx₁
  have hθx₀₁ : qThetaSeries q (-x₁ * x₀) ≠ 0 := by
    intro h0
    rw [show -x₁ * x₀ = -(x₁ * x₀) by ring,
      qThetaSeries_eq_zero_iff hq hq0 (neg_ne_zero.mpr (mul_ne_zero hx₁ hx₀))] at h0
    obtain ⟨m, hm⟩ := h0
    exact hx₀₁_q m ((mul_comm x₀ x₁).trans (neg_inj.mp hm))
  have hθx₀₁_inv : qThetaSeries q (-(x₀ * x₁)⁻¹) ≠ 0 := by
    intro h0
    rw [qThetaSeries_eq_zero_iff hq hq0 (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hx₀ hx₁)))] at h0
    obtain ⟨m, hm⟩ := h0
    apply hx₀₁_q (-m)
    have h1 : (x₀ * x₁)⁻¹ = q ^ m := neg_inj.mp hm
    calc x₀ * x₁ = ((x₀ * x₁)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (q ^ m)⁻¹ := by rw [h1]
      _ = q ^ (-m) := (zpow_neg q m).symm
  have hu₀_notMem : u₀ ∉ L.lattice := by
    intro hmem
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    apply hx₀_q m
    rw [← hu₀, ← hmn, mul_add, Complex.exp_add]
    have hm1 : cexp (2 * π * I * ((m : ℂ) * (τ : ℂ))) = q ^ m := by
      rw [show 2 * π * I * ((m : ℂ) * (τ : ℂ)) = (m : ℂ) * (2 * π * I * (τ : ℂ)) by ring,
        exp_intCast_mul, hqτ]
    have hn1 : cexp (2 * π * I * ((n : ℂ) * 1)) = 1 := by
      rw [show 2 * π * I * ((n : ℂ) * 1) = (n : ℂ) * (2 * π * I) by ring,
        exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hm1, hn1, mul_one]
  have hu₁_notMem : u₁ ∉ L.lattice := by
    intro hmem
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    apply hx₁_q m
    rw [← hu₁, ← hmn, mul_add, Complex.exp_add]
    have hm1 : cexp (2 * π * I * ((m : ℂ) * (τ : ℂ))) = q ^ m := by
      rw [show 2 * π * I * ((m : ℂ) * (τ : ℂ)) = (m : ℂ) * (2 * π * I * (τ : ℂ)) by ring,
        exp_intCast_mul, hqτ]
    have hn1 : cexp (2 * π * I * ((n : ℂ) * 1)) = 1 := by
      rw [show 2 * π * I * ((n : ℂ) * 1) = (n : ℂ) * (2 * π * I) by ring,
        exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hm1, hn1, mul_one]
  have hu₀₁_notMem : u₀ + u₁ ∉ L.lattice := by
    intro hmem
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    apply hx₀₁_q m
    rw [← hu₀, ← hu₁, ← Complex.exp_add, ← mul_add, ← hmn, mul_add, Complex.exp_add]
    have hm1 : cexp (2 * π * I * ((m : ℂ) * (τ : ℂ))) = q ^ m := by
      rw [show 2 * π * I * ((m : ℂ) * (τ : ℂ)) = (m : ℂ) * (2 * π * I * (τ : ℂ)) by ring,
        exp_intCast_mul, hqτ]
    have hn1 : cexp (2 * π * I * ((n : ℂ) * 1)) = 1 := by
      rw [show 2 * π * I * ((n : ℂ) * 1) = (n : ℂ) * (2 * π * I) by ring,
        exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hm1, hn1, mul_one]
  let Y : ℂ → ℂ := fun w ↦ cexp (2 * π * I * w)
  let A : ℂ → ℂ := fun w ↦
    C₂ * (-Y w / x₀) * qThetaSeries q (-a * x₀ / Y w) * qThetaSeries q (-a * x₁ * Y w) +
      qThetaSeries q (-a) * qThetaSeries q (-Y w) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * Y w / x₀)
  let B : ℂ → ℂ := fun w ↦
    C₂ * qThetaSeries q (-Y w / x₀) * qThetaSeries q (-x₁ * Y w)
  have hY_ne : ∀ w : ℂ, Y w ≠ 0 := fun w ↦ Complex.exp_ne_zero _
  have hY_diff : Differentiable ℂ Y := fun w ↦
    ((hasDerivAt_id w).const_mul (2 * π * I)).cexp.differentiableAt
  have hA_diff : Differentiable ℂ A := by
    have h1 : Differentiable ℂ (fun w ↦ qThetaSeries q (-a * x₀ / Y w)) := fun w ↦ by
      refine differentiableAt_qThetaSeries_comp hq ?_
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₀) (hY_ne w))
      exact (differentiableAt_const _).div (hY_diff w) (hY_ne w)
    have h2 : Differentiable ℂ (fun w ↦ qThetaSeries q (-a * x₁ * Y w)) := fun w ↦ by
      refine differentiableAt_qThetaSeries_comp hq ?_
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₁) (hY_ne w))
      exact (differentiableAt_const _).mul (hY_diff w)
    have h3 : Differentiable ℂ (fun w ↦ qThetaSeries q (-Y w)) := fun w ↦ by
      refine differentiableAt_qThetaSeries_comp hq ?_ (neg_ne_zero.mpr (hY_ne w))
      exact (hY_diff w).neg
    have h4 : Differentiable ℂ (fun w ↦ qThetaSeries q (-x₁ * Y w / x₀)) := fun w ↦ by
      refine differentiableAt_qThetaSeries_comp hq ?_
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx₁) (hY_ne w)) hx₀)
      exact ((differentiableAt_const _).mul (hY_diff w)).div_const x₀
    exact ((((differentiable_const _).mul (hY_diff.neg.div_const x₀)).mul h1).mul h2).add
      ((((((differentiable_const _).mul h3).mul (differentiable_const _)).mul h4)))
  have hB_diff : Differentiable ℂ B := by
    have h1 : Differentiable ℂ (fun w ↦ qThetaSeries q (-Y w / x₀)) := fun w ↦ by
      refine differentiableAt_qThetaSeries_comp hq ?_
        (div_ne_zero (neg_ne_zero.mpr (hY_ne w)) hx₀)
      exact (hY_diff w).neg.div_const x₀
    have h2 : Differentiable ℂ (fun w ↦ qThetaSeries q (-x₁ * Y w)) := fun w ↦ by
      refine differentiableAt_qThetaSeries_comp hq ?_
        (mul_ne_zero (neg_ne_zero.mpr hx₁) (hY_ne w))
      exact (differentiableAt_const _).mul (hY_diff w)
    exact ((differentiable_const C₂).mul h1).mul h2
  have hB_eq_zero_iff : ∀ w : ℂ, B w = 0 ↔ w - u₀ ∈ L.lattice ∨ w + u₁ ∈ L.lattice := by
    intro w
    simp only [B, mul_eq_zero, or_iff_right hC₂]
    have h1 : qThetaSeries q (-Y w / x₀) = 0 ↔ w - u₀ ∈ L.lattice := by
      have heq : -Y w / x₀ = -cexp (2 * π * I * (w - u₀)) := by
        simp only [Y]
        rw [mul_sub, Complex.exp_sub, hu₀]
        ring
      rw [heq, ← hqτ, qThetaSeries_neg_cexp_eq_jacobiOddTheta τ (w - u₀), mul_eq_zero,
        or_iff_right (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)),
        UpperHalfPlane.jacobiOddTheta_eq_zero_iff]
    have h2 : qThetaSeries q (-x₁ * Y w) = 0 ↔ w + u₁ ∈ L.lattice := by
      have heq : -x₁ * Y w = -cexp (2 * π * I * (w + u₁)) := by
        simp only [Y]
        rw [mul_add, Complex.exp_add, hu₁]
        ring
      rw [heq, ← hqτ, qThetaSeries_neg_cexp_eq_jacobiOddTheta τ (w + u₁), mul_eq_zero,
        or_iff_right (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)),
        UpperHalfPlane.jacobiOddTheta_eq_zero_iff]
    rw [h1, h2]
  have hA_u₀ : A u₀ = 0 := by
    have hYu₀ : Y u₀ = x₀ := hu₀
    simp only [A, hYu₀]
    rw [show -x₀ / x₀ = -1 by field_simp [hx₀], show -a * x₀ / x₀ = -a by field_simp [hx₀],
      show -x₁ * x₀ / x₀ = -x₁ by field_simp [hx₀]]
    simp only [C₂]
    rw [show -a * x₁ * x₀ = -a * x₀ * x₁ by ring]
    ring
  have hA_u₁ : A (-u₁) = 0 := by
    have hYu₁ : Y (-u₁) = x₁⁻¹ := by
      simp only [Y, mul_neg, Complex.exp_neg, hu₁]
    simp only [A, hYu₁]
    have hinv1 : qThetaSeries q (-x₁⁻¹) = (-x₁)⁻¹ * qThetaSeries q (-x₁) := by
      have h := qThetaSeries_inv hq (neg_ne_zero.mpr hx₁)
      rw [inv_neg] at h
      calc qThetaSeries q (-x₁⁻¹) = (-x₁)⁻¹ * ((-x₁) * qThetaSeries q (-x₁⁻¹)) := by
            field_simp [hx₁]
        _ = (-x₁)⁻¹ * qThetaSeries q (-x₁) := by rw [← h]
    have hinv0 : qThetaSeries q (-x₁ * x₁⁻¹ / x₀) = (-x₀)⁻¹ * qThetaSeries q (-x₀) := by
      have h := qThetaSeries_inv hq (neg_ne_zero.mpr hx₀)
      rw [inv_neg] at h
      have heq : -x₁ * x₁⁻¹ / x₀ = -x₀⁻¹ := by field_simp [hx₁, hx₀]
      rw [heq]
      calc qThetaSeries q (-x₀⁻¹) = (-x₀)⁻¹ * ((-x₀) * qThetaSeries q (-x₀⁻¹)) := by
            field_simp [hx₀]
        _ = (-x₀)⁻¹ * qThetaSeries q (-x₀) := by rw [← h]
    rw [hinv1, hinv0]
    have harg1 : -a * x₀ / x₁⁻¹ = -a * x₀ * x₁ := by field_simp [hx₁]
    have harg2 : -a * x₁ * x₁⁻¹ = -a := by field_simp [hx₁]
    rw [harg1, harg2]
    simp only [C₂]
    field_simp [hx₀, hx₁]
    ring
  have hB_u₀ : B u₀ = 0 := (hB_eq_zero_iff u₀).mpr (.inl (by simp [L.lattice.zero_mem]))
  have hB_u₁ : B (-u₁) = 0 := (hB_eq_zero_iff (-u₁)).mpr (.inr (by simp [L.lattice.zero_mem]))
  have hB_deriv_u₀ : ∃ b₀ : ℂ, b₀ ≠ 0 ∧ HasDerivAt B b₀ u₀ := by
    have h1 : HasDerivAt (fun w ↦ qThetaSeries q (-Y w / x₀))
        (-(2 * π * I) * TauCeti.qPochhammerInf q q ^ 3) u₀ := by
      have hfun : (fun w ↦ qThetaSeries q (-Y w / x₀)) =
          fun w ↦ qThetaSeries q (-cexp (2 * π * I * (w - u₀))) := by
        ext w
        simp only [Y, mul_sub, Complex.exp_sub, hu₀]
        ring_nf
      rw [hfun]
      exact hasDerivAt_qThetaSeries_neg_cexp_sub hq u₀
    have h2 : HasDerivAt (fun w ↦ qThetaSeries q (-x₁ * Y w))
        (deriv (fun w ↦ qThetaSeries q (-x₁ * Y w)) u₀) u₀ := by
      refine DifferentiableAt.hasDerivAt ?_
      refine differentiableAt_qThetaSeries_comp hq ?_
        (mul_ne_zero (neg_ne_zero.mpr hx₁) (hY_ne u₀))
      exact (differentiableAt_const _).mul (hY_diff u₀)
    have hprod := (h1.const_mul C₂).mul h2
    have h10 : qThetaSeries q (-Y u₀ / x₀) = 0 := by
      rw [show Y u₀ = x₀ from hu₀, show -x₀ / x₀ = -1 by field_simp [hx₀], qThetaSeries_neg_one hq]
    rw [h10, mul_zero, zero_mul, add_zero, show Y u₀ = x₀ from hu₀] at hprod
    refine ⟨C₂ * (-(2 * π * I) * TauCeti.qPochhammerInf q q ^ 3) *
        qThetaSeries q (-x₁ * x₀), ?_, hprod⟩
    exact mul_ne_zero (mul_ne_zero hC₂ (mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero,
      I_ne_zero])) (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)))) hθx₀₁
  have hB_deriv_u₁ : ∃ b₁ : ℂ, b₁ ≠ 0 ∧ HasDerivAt B b₁ (-u₁) := by
    have h1 : HasDerivAt (fun w ↦ qThetaSeries q (-Y w / x₀))
        (deriv (fun w ↦ qThetaSeries q (-Y w / x₀)) (-u₁)) (-u₁) := by
      refine DifferentiableAt.hasDerivAt ?_
      refine differentiableAt_qThetaSeries_comp hq ?_
        (div_ne_zero (neg_ne_zero.mpr (hY_ne (-u₁))) hx₀)
      exact (hY_diff (-u₁)).neg.div_const x₀
    have h2 : HasDerivAt (fun w ↦ qThetaSeries q (-x₁ * Y w))
        (-(2 * π * I) * TauCeti.qPochhammerInf q q ^ 3) (-u₁) := by
      have hfun : (fun w ↦ qThetaSeries q (-x₁ * Y w)) =
          fun w ↦ qThetaSeries q (-cexp (2 * π * I * (w - (-u₁)))) := by
        ext w
        simp only [Y, sub_neg_eq_add, mul_add, Complex.exp_add, hu₁]
        ring_nf
      rw [hfun]
      exact hasDerivAt_qThetaSeries_neg_cexp_sub hq (-u₁)
    have hprod := (h1.const_mul C₂).mul h2
    have h20 : qThetaSeries q (-x₁ * Y (-u₁)) = 0 := by
      rw [show Y (-u₁) = x₁⁻¹ by simp [Y, mul_neg, Complex.exp_neg, hu₁],
        show -x₁ * x₁⁻¹ = -1 by field_simp [hx₁], qThetaSeries_neg_one hq]
    rw [h20, mul_zero, zero_add, show Y (-u₁) = x₁⁻¹ by simp [Y, mul_neg, Complex.exp_neg, hu₁],
      show -x₁⁻¹ / x₀ = -(x₀ * x₁)⁻¹ by ring] at hprod
    refine ⟨C₂ * qThetaSeries q (-(x₀ * x₁)⁻¹) *
        (-(2 * π * I) * TauCeti.qPochhammerInf q q ^ 3), ?_, hprod⟩
    exact mul_ne_zero (mul_ne_zero hC₂ hθx₀₁_inv)
      (mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero]))
        (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)))
  obtain ⟨b₀, hb₀_ne, hb₀⟩ := hB_deriv_u₀
  obtain ⟨b₁, hb₁_ne, hb₁⟩ := hB_deriv_u₁
  set c₀ : ℂ := deriv A u₀ / b₀
  set c₁ : ℂ := deriv A (-u₁) / b₁
  let H : ℂ → ℂ := fun w ↦ by
    classical
    exact if w - u₀ ∈ L.lattice then C₁ / C₂ - c₀
      else if w + u₁ ∈ L.lattice then C₁ / C₂ - c₁
      else C₁ / C₂ - A w / B w
  have hAB_one : ∀ w : ℂ, A (w + 1) = A w ∧ B (w + 1) = B w := fun w ↦ by
    have hY1 : Y (w + 1) = Y w := cexp_two_pi_i_add_one w
    simp only [A, B, hY1, and_self]
  have hAB_tau : ∀ w : ℂ,
      A (w + (τ : ℂ)) = (x₀ / (x₁ * Y w ^ 2)) * A w ∧
      B (w + (τ : ℂ)) = (x₀ / (x₁ * Y w ^ 2)) * B w := by
    intro w
    have hYτ : Y (w + (τ : ℂ)) = Y w * q := cexp_two_pi_i_add_tau hqτ w
    have h1 : qThetaSeries q (-a * x₀ / (Y w * q)) =
        (-a * x₀ / Y w * q⁻¹) * qThetaSeries q (-a * x₀ / Y w) := by
      rw [show -a * x₀ / (Y w * q) = (-a * x₀ / Y w) * q⁻¹ by ring]
      exact qThetaSeries_neg_mul_q_inv hq hq0
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₀) (hY_ne w))
    have h2 : qThetaSeries q (-a * x₁ * (Y w * q)) =
        (-a * x₁ * Y w)⁻¹ * qThetaSeries q (-a * x₁ * Y w) := by
      rw [show -a * x₁ * (Y w * q) = (-a * x₁ * Y w) * q by ring]
      exact qThetaSeries_mul_q_eq_inv hq hq0
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₁) (hY_ne w))
    have h3 : qThetaSeries q (-(Y w * q)) = (-Y w)⁻¹ * qThetaSeries q (-Y w) := by
      rw [show -(Y w * q) = (-Y w) * q by ring]
      exact qThetaSeries_mul_q_eq_inv hq hq0 (neg_ne_zero.mpr (hY_ne w))
    have h4 : qThetaSeries q (-x₁ * (Y w * q) / x₀) =
        (-x₁ * Y w / x₀)⁻¹ * qThetaSeries q (-x₁ * Y w / x₀) := by
      rw [show -x₁ * (Y w * q) / x₀ = (-x₁ * Y w / x₀) * q by ring]
      exact qThetaSeries_mul_q_eq_inv hq hq0
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx₁) (hY_ne w)) hx₀)
    have h5 : qThetaSeries q (-(Y w * q) / x₀) =
        (-Y w / x₀)⁻¹ * qThetaSeries q (-Y w / x₀) := by
      rw [show -(Y w * q) / x₀ = (-Y w / x₀) * q by ring]
      exact qThetaSeries_mul_q_eq_inv hq hq0 (div_ne_zero (neg_ne_zero.mpr (hY_ne w)) hx₀)
    have h6 : qThetaSeries q (-x₁ * (Y w * q)) =
        (-x₁ * Y w)⁻¹ * qThetaSeries q (-x₁ * Y w) := by
      rw [show -x₁ * (Y w * q) = (-x₁ * Y w) * q by ring]
      exact qThetaSeries_mul_q_eq_inv hq hq0 (mul_ne_zero (neg_ne_zero.mpr hx₁) (hY_ne w))
    constructor
    · simp only [A, hYτ]
      rw [h1, h2, h3, h4]
      field_simp [ha, hx₀, hx₁, hq0, hY_ne w]
    · simp only [B, hYτ]
      rw [h5, h6]
      field_simp [hx₀, hx₁, hY_ne w]
  have hH_per_one : Function.Periodic H 1 := fun w ↦ by
    have h1mem : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    have h1' : w + 1 - u₀ ∈ L.lattice ↔ w - u₀ ∈ L.lattice := by
      rw [show w + 1 - u₀ = (w - u₀) + 1 by ring]
      exact L.lattice.add_mem_iff_left h1mem
    have h2' : w + 1 + u₁ ∈ L.lattice ↔ w + u₁ ∈ L.lattice := by
      rw [show w + 1 + u₁ = (w + u₁) + 1 by ring]
      exact L.lattice.add_mem_iff_left h1mem
    dsimp only [H]
    by_cases hw0 : w - u₀ ∈ L.lattice
    · simp only [hw0, h1'.mpr hw0, ↓reduceIte]
    · by_cases hw1 : w + u₁ ∈ L.lattice
      · simp only [hw0, mt h1'.mp hw0, hw1, h2'.mpr hw1, ↓reduceIte]
      · simp only [hw0, mt h1'.mp hw0, hw1, mt h2'.mp hw1, ↓reduceIte,
          (hAB_one w).1, (hAB_one w).2]
  have hH_per_tau : Function.Periodic H (τ : ℂ) := fun w ↦ by
    have hτmem : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    have h1' : w + (τ : ℂ) - u₀ ∈ L.lattice ↔ w - u₀ ∈ L.lattice := by
      rw [show w + (τ : ℂ) - u₀ = (w - u₀) + (τ : ℂ) by ring]
      exact L.lattice.add_mem_iff_left hτmem
    have h2' : w + (τ : ℂ) + u₁ ∈ L.lattice ↔ w + u₁ ∈ L.lattice := by
      rw [show w + (τ : ℂ) + u₁ = (w + u₁) + (τ : ℂ) by ring]
      exact L.lattice.add_mem_iff_left hτmem
    dsimp only [H]
    by_cases hw0 : w - u₀ ∈ L.lattice
    · simp only [hw0, h1'.mpr hw0, ↓reduceIte]
    · by_cases hw1 : w + u₁ ∈ L.lattice
      · simp only [hw0, mt h1'.mp hw0, hw1, h2'.mpr hw1, ↓reduceIte]
      · simp only [hw0, mt h1'.mp hw0, hw1, mt h2'.mp hw1, ↓reduceIte,
          (hAB_tau w).1, (hAB_tau w).2,
          mul_div_mul_left _ _ (div_ne_zero hx₀ (mul_ne_zero hx₁ (pow_ne_zero 2 (hY_ne w))))]
  have hH_per : ∀ v ∈ L.lattice, Function.Periodic H v := by
    intro v hv
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hv
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    exact hH_per_tau.int_mul_add_int_mul hH_per_one m n
  have hH_diff_u₀ : DifferentiableAt ℂ H u₀ := by
    have hdA : HasDerivAt A (c₀ * b₀) u₀ := by
      rw [div_mul_cancel₀ _ hb₀_ne]
      exact (hA_diff u₀).hasDerivAt
    have hsub : DifferentiableAt ℂ (fun w ↦ C₁ / C₂ - H w) u₀ := by
      refine TauCeti.differentiableAt_of_eventuallyEq_div
        (hA_diff.analyticAt u₀) (hB_diff.analyticAt u₀)
        hA_u₀ hB_u₀ hdA hb₀ hb₀_ne ?_ ?_
      · simp [H, L.lattice.zero_mem]
      · have hlat1 : ∀ᶠ w in 𝓝[≠] u₀, w - u₀ ∉ L.lattice := by
          have h := L.eventually_notMem_lattice 0
          have hev : Tendsto (fun w : ℂ ↦ w - u₀) (𝓝[≠] u₀) (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨((continuous_id.sub continuous_const).tendsto u₀ |>.mono_left
              nhdsWithin_le_nhds).trans (by simp), ?_⟩
            filter_upwards [self_mem_nhdsWithin] with w hw
            exact sub_ne_zero.mpr hw
          exact hev.eventually h
        have hlat2 : ∀ᶠ w in 𝓝[≠] u₀, w + u₁ ∉ L.lattice := by
          have hcont : ContinuousAt (fun w : ℂ ↦ w + u₁) u₀ :=
            continuousAt_id.add continuousAt_const
          refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (p := fun z : ℂ ↦ z ∉ L.lattice) ?_
          exact L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hu₀₁_notMem)
        filter_upwards [hlat1, hlat2] with w hw1 hw2
        simp [H, hw1, hw2]
    have hH_eq : H = fun w ↦ C₁ / C₂ - (C₁ / C₂ - H w) := by ext w; ring
    rw [hH_eq]
    exact (differentiableAt_const _).sub hsub
  have hH_diff_u₁ : DifferentiableAt ℂ H (-u₁) := by
    have hdA : HasDerivAt A (c₁ * b₁) (-u₁) := by
      rw [div_mul_cancel₀ _ hb₁_ne]
      exact (hA_diff (-u₁)).hasDerivAt
    have hsub : DifferentiableAt ℂ (fun w ↦ C₁ / C₂ - H w) (-u₁) := by
      refine TauCeti.differentiableAt_of_eventuallyEq_div
        (hA_diff.analyticAt (-u₁)) (hB_diff.analyticAt (-u₁))
        hA_u₁ hB_u₁ hdA hb₁ hb₁_ne ?_ ?_
      · have hnot : -u₁ - u₀ ∉ L.lattice := by
          intro h
          apply hu₀₁_notMem
          have hneg := L.lattice.neg_mem h
          rwa [show -(-u₁ - u₀) = u₀ + u₁ by ring] at hneg
        simp [H, hnot, L.lattice.zero_mem]
      · have hlat1 : ∀ᶠ w in 𝓝[≠] (-u₁), w - u₀ ∉ L.lattice := by
          have hcont : ContinuousAt (fun w : ℂ ↦ w - u₀) (-u₁) :=
            continuousAt_id.sub continuousAt_const
          refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (p := fun z : ℂ ↦ z ∉ L.lattice) ?_
          refine L.isClosed_lattice.isOpen_compl.mem_nhds ?_
          intro h
          apply hu₀₁_notMem
          have hneg := L.lattice.neg_mem h
          rwa [show -(-u₁ - u₀) = u₀ + u₁ by ring] at hneg
        have hlat2 : ∀ᶠ w in 𝓝[≠] (-u₁), w + u₁ ∉ L.lattice := by
          have h := L.eventually_notMem_lattice 0
          have hev : Tendsto (fun w : ℂ ↦ w + u₁) (𝓝[≠] (-u₁)) (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨((continuous_id.add continuous_const).tendsto (-u₁) |>.mono_left
              nhdsWithin_le_nhds).trans (by simp), ?_⟩
            filter_upwards [self_mem_nhdsWithin] with w hw
            intro h0
            exact hw (eq_neg_of_add_eq_zero_left h0)
          exact hev.eventually h
        filter_upwards [hlat1, hlat2] with w hw1 hw2
        simp [H, hw1, hw2]
    have hH_eq : H = fun w ↦ C₁ / C₂ - (C₁ / C₂ - H w) := by ext w; ring
    rw [hH_eq]
    exact (differentiableAt_const _).sub hsub
  have hH_diff : Differentiable ℂ H := by
    intro w
    by_cases hw0 : w - u₀ ∈ L.lattice
    · have hcomp : H = fun z ↦ H (z - (w - u₀)) := funext fun z ↦ by
        rw [← hH_per (w - u₀) hw0 (z - (w - u₀)), sub_add_cancel]
      rw [hcomp]
      have harg : (w : ℂ) - (w - u₀) = u₀ := by ring
      have hdiff : DifferentiableAt ℂ H (w - (w - u₀)) := by rwa [harg]
      exact hdiff.comp w (differentiableAt_id.sub_const (w - u₀))
    · by_cases hw1 : w + u₁ ∈ L.lattice
      · have hcomp : H = fun z ↦ H (z - (w + u₁)) := funext fun z ↦ by
          rw [← hH_per (w + u₁) hw1 (z - (w + u₁)), sub_add_cancel]
        rw [hcomp]
        have harg : (w : ℂ) - (w + u₁) = -u₁ := by ring
        have hdiff : DifferentiableAt ℂ H (w - (w + u₁)) := by rwa [harg]
        exact hdiff.comp w (differentiableAt_id.sub_const (w + u₁))
      · have hBw : B w ≠ 0 := fun h ↦ ((hB_eq_zero_iff w).mp h).elim hw0 hw1
        have hop1 : IsOpen {z : ℂ | z - u₀ ∉ L.lattice} :=
          L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
        have hop2 : IsOpen {z : ℂ | z + u₁ ∉ L.lattice} :=
          L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
        refine ((differentiableAt_const (C₁ / C₂)).sub
          ((hA_diff w).div (hB_diff w) hBw)).congr_of_eventuallyEq ?_
        filter_upwards [hop1.mem_nhds hw0, hop2.mem_nhds hw1] with z hz0 hz1
        simp [H, hz0, hz1]
  have hH_const : ∀ w : ℂ, H w = H 0 := fun w ↦
    hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
        fun z v hv ↦ hH_per v hv z).isBounded w 0
  have h0_u₀ : (0 : ℂ) - u₀ ∉ L.lattice := by
    simpa [L.lattice.neg_mem_iff] using hu₀_notMem
  have h0_u₁ : (0 : ℂ) + u₁ ∉ L.lattice := by
    simpa using hu₁_notMem
  have hH0 : H 0 = 0 := by
    simp only [H, h0_u₀, ↓reduceIte, h0_u₁]
    have hY0 : Y 0 = 1 := by simp [Y]
    have hA0 : A 0 = C₂ * (-1 / x₀) * C₁ := by
      simp only [A, hY0, div_one, mul_one, qThetaSeries_neg_one hq, zero_mul, mul_zero, add_zero,
        C₁]
      ring
    have hB0 : B 0 = C₂ * (-1 / x₀) * C₂ := by
      simp only [B, hY0, mul_one]
      have hinv0 : qThetaSeries q (-x₀⁻¹) = (-x₀)⁻¹ * qThetaSeries q (-x₀) := by
        have h := qThetaSeries_inv hq (neg_ne_zero.mpr hx₀)
        rw [inv_neg] at h
        calc qThetaSeries q (-x₀⁻¹) = (-x₀)⁻¹ * ((-x₀) * qThetaSeries q (-x₀⁻¹)) := by
              field_simp [hx₀]
          _ = (-x₀)⁻¹ * qThetaSeries q (-x₀) := by rw [← h]
      rw [show -(1 : ℂ) / x₀ = -x₀⁻¹ by ring, hinv0]
      simp only [C₂]
      ring
    rw [hA0, hB0]
    have hfac : C₂ * (-1 / x₀) ≠ 0 := mul_ne_zero hC₂ (div_ne_zero (by norm_num) hx₀)
    rw [mul_div_mul_left _ _ hfac, sub_self]
  have hw_u₀ : w_y - u₀ ∉ L.lattice := by
    intro hmem
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    apply hy_x₀ m
    have hw_eq : w_y = u₀ + ((m : ℂ) * (τ : ℂ) + n) := by linear_combination -hmn
    rw [← hwy, hw_eq, mul_add, mul_add, Complex.exp_add, Complex.exp_add, hu₀]
    have hm1 : cexp (2 * π * I * ((m : ℂ) * (τ : ℂ))) = q ^ m := by
      rw [show 2 * π * I * ((m : ℂ) * (τ : ℂ)) = (m : ℂ) * (2 * π * I * (τ : ℂ)) by ring,
        exp_intCast_mul, hqτ]
    have hn1 : cexp (2 * π * I * (n : ℂ)) = 1 := by
      rw [show 2 * π * I * (n : ℂ) = (n : ℂ) * (2 * π * I) by ring,
        exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hm1, hn1, mul_one]
  have hw_u₁ : w_y + u₁ ∉ L.lattice := by
    intro hmem
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
    apply hy_x₁ m
    have hw_eq : w_y = -u₁ + ((m : ℂ) * (τ : ℂ) + n) := by linear_combination -hmn
    rw [← hwy, hw_eq, mul_add, mul_add, mul_neg, Complex.exp_add, Complex.exp_add,
      Complex.exp_neg, hu₁]
    have hm1 : cexp (2 * π * I * ((m : ℂ) * (τ : ℂ))) = q ^ m := by
      rw [show 2 * π * I * ((m : ℂ) * (τ : ℂ)) = (m : ℂ) * (2 * π * I * (τ : ℂ)) by ring,
        exp_intCast_mul, hqτ]
    have hn1 : cexp (2 * π * I * (n : ℂ)) = 1 := by
      rw [show 2 * π * I * (n : ℂ) = (n : ℂ) * (2 * π * I) by ring,
        exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hm1, hn1, mul_one]
  have hH_wy : H w_y = 0 := (hH_const w_y).trans hH0
  simp only [H, hw_u₀, ↓reduceIte, hw_u₁] at hH_wy
  have hBwy : B w_y ≠ 0 := fun h ↦ ((hB_eq_zero_iff w_y).mp h).elim hw_u₀ hw_u₁
  have hYwy : Y w_y = y := hwy
  have hC1_eq : C₁ * B w_y = C₂ * A w_y := by
    have h1 : C₁ / C₂ = A w_y / B w_y := sub_eq_zero.mp hH_wy
    have h2 : C₁ / C₂ * B w_y = A w_y := by rw [h1, div_mul_cancel₀ _ hBwy]
    calc C₁ * B w_y = (C₂ * (C₁ / C₂)) * B w_y := by rw [mul_div_cancel₀ C₁ hC₂]
      _ = C₂ * (C₁ / C₂ * B w_y) := mul_assoc _ _ _
      _ = C₂ * A w_y := by rw [h2]
  simp only [A, B, hYwy] at hC1_eq
  have hinv_x₀y : qThetaSeries q (-x₀ / y) = (-x₀ / y) * qThetaSeries q (-y / x₀) := by
    have h := qThetaSeries_inv hq (div_ne_zero (neg_ne_zero.mpr hx₀) hy)
    rwa [show (-x₀ / y)⁻¹ = -y / x₀ by field_simp [hx₀, hy]] at h
  rw [hinv_x₀y]
  have hC1_eq' := congrArg (· * (-x₀ / y)) hC1_eq
  have hdiv : (-y / x₀) * (-x₀ / y) = 1 := by field_simp [hx₀, hy]
  rw [mul_add, add_mul] at hC1_eq'
  have hterm : C₂ * (C₂ * (-y / x₀) * qThetaSeries q (-a * x₀ / y) *
      qThetaSeries q (-a * x₁ * y)) * (-x₀ / y) =
      C₂ * (C₂ * qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y)) := by
    calc _ = C₂ * (C₂ * qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y)) *
            ((-y / x₀) * (-x₀ / y)) := by ring
      _ = _ := by rw [hdiv, mul_one]
  rw [hterm] at hC1_eq'
  apply mul_left_cancel₀ hC₂
  simp only [C₁, C₂] at hC1_eq' ⊢
  linear_combination hC1_eq'

private lemma riemann_theta_identity_mul_step1 {q a x₀ x₁ y : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hx₀_q : ∀ m : ℤ, x₀ ≠ q ^ m) (hx₁_q : ∀ m : ℤ, x₁ ≠ q ^ m)
    (hx₀₁_q : ∀ m : ℤ, x₀ * x₁ ≠ q ^ m) :
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁) *
        qThetaSeries q (-x₀ / y) * qThetaSeries q (-x₁ * y) -
      qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y) *
        qThetaSeries q (-x₀) * qThetaSeries q (-x₁) =
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * y / x₀) * (-x₀ / y) := by
  let F : ℂ → ℂ := fun z ↦
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁) *
        qThetaSeries q (-x₀ / z) * qThetaSeries q (-x₁ * z) -
      qThetaSeries q (-a * x₀ / z) * qThetaSeries q (-a * x₁ * z) *
        qThetaSeries q (-x₀) * qThetaSeries q (-x₁) -
      qThetaSeries q (-a) * qThetaSeries q (-z) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * z / x₀) * (-x₀ / z)
  have hcont : ContinuousAt F y := by
    have h1 := continuousAt_qThetaSeries_comp hq (continuousAt_const.div continuousAt_id hy)
      (div_ne_zero (neg_ne_zero.mpr hx₀) hy)
    have h2 := continuousAt_qThetaSeries_comp hq (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (neg_ne_zero.mpr hx₁) hy)
    have h3 := continuousAt_qThetaSeries_comp hq (continuousAt_const.div continuousAt_id hy)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₀) hy)
    have h4 := continuousAt_qThetaSeries_comp hq (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₁) hy)
    have h5 := continuousAt_qThetaSeries_comp hq continuousAt_id.neg (neg_ne_zero.mpr hy)
    have h6 := continuousAt_qThetaSeries_comp hq
      ((continuousAt_const.mul continuousAt_id).div_const x₀)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx₁) hy) hx₀)
    have h7 : ContinuousAt (fun z ↦ -x₀ / z) y := continuousAt_const.div continuousAt_id hy
    exact ((((continuousAt_const.mul h1).mul h2).sub
      (((h3.mul h4).mul continuousAt_const).mul continuousAt_const)).sub
      ((((continuousAt_const.mul h5).mul continuousAt_const).mul h6).mul h7))
  let E : Set ℂ :=
    {0} ∪ Set.range (fun m : ℤ ↦ x₀ * q ^ m) ∪ Set.range (fun m : ℤ ↦ x₁⁻¹ * q ^ m)
  have hE : E.Countable :=
    ((Set.countable_singleton 0).union (Set.countable_range _)).union (Set.countable_range _)
  have hFy : F y = 0 := by
    refine eq_zero_of_dense_eq_zero (Set.Countable.dense_compl (𝕜 := ℂ) hE) hcont fun z hz ↦ ?_
    simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists] at hz
    exact sub_eq_zero.mpr (riemann_theta_identity_mul_generic hq hq0 ha hx₀ hx₁ hz.1.1
      hx₀_q hx₁_q hx₀₁_q (fun m h ↦ hz.1.2 m h.symm) (fun m h ↦ hz.2 m h.symm))
  exact sub_eq_zero.mp hFy

private lemma riemann_theta_identity_mul_step2 {q a x₀ x₁ y : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hx₀_q : ∀ m : ℤ, x₀ ≠ q ^ m) :
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁) *
        qThetaSeries q (-x₀ / y) * qThetaSeries q (-x₁ * y) -
      qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y) *
        qThetaSeries q (-x₀) * qThetaSeries q (-x₁) =
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * y / x₀) * (-x₀ / y) := by
  let F : ℂ → ℂ := fun z ↦
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * z) *
        qThetaSeries q (-x₀ / y) * qThetaSeries q (-z * y) -
      qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * z * y) *
        qThetaSeries q (-x₀) * qThetaSeries q (-z) -
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * x₀ * z) *
        qThetaSeries q (-z * y / x₀) * (-x₀ / y)
  have hcont : ContinuousAt F x₁ := by
    have h1 := continuousAt_qThetaSeries_comp hq (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (neg_ne_zero.mpr ha) hx₁)
    have h2 := continuousAt_qThetaSeries_comp hq (continuousAt_id.neg.mul continuousAt_const)
      (mul_ne_zero (neg_ne_zero.mpr hx₁) hy)
    have h3 := continuousAt_qThetaSeries_comp hq
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₁) hy)
    have h4 := continuousAt_qThetaSeries_comp hq continuousAt_id.neg (neg_ne_zero.mpr hx₁)
    have h5 := continuousAt_qThetaSeries_comp hq (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₀) hx₁)
    have h6 := continuousAt_qThetaSeries_comp hq
      ((continuousAt_id.neg.mul continuousAt_const).div_const x₀)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx₁) hy) hx₀)
    exact (((((continuousAt_const.mul h1).mul continuousAt_const).mul h2).sub
      (((continuousAt_const.mul h3).mul continuousAt_const).mul h4)).sub
      ((((continuousAt_const.mul h5).mul h6).mul continuousAt_const)))
  let E : Set ℂ :=
    {0} ∪ Set.range (fun m : ℤ ↦ q ^ m) ∪ Set.range (fun m : ℤ ↦ x₀⁻¹ * q ^ m)
  have hE : E.Countable :=
    ((Set.countable_singleton 0).union (Set.countable_range _)).union (Set.countable_range _)
  have hFx₁ : F x₁ = 0 := by
    refine eq_zero_of_dense_eq_zero (Set.Countable.dense_compl (𝕜 := ℂ) hE) hcont fun z hz ↦ ?_
    simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists] at hz
    refine sub_eq_zero.mpr (riemann_theta_identity_mul_step1 hq hq0 ha hx₀ hz.1.1 hy
      hx₀_q (fun m h ↦ hz.1.2 m h.symm) (fun m h ↦ hz.2 m ?_))
    calc x₀⁻¹ * q ^ m = x₀⁻¹ * (x₀ * z) := by rw [h]
      _ = z := inv_mul_cancel_left₀ hx₀ z
  exact sub_eq_zero.mp hFx₁

/-- **Riemann's four-term theta identity** in cleared multiplicative form: for
$\lVert q \rVert < 1$, $q \ne 0$, and $a, x_0, x_1, y \ne 0$,
$\theta_q(-a x_0)\theta_q(-a x_1)\theta_q(-x_0/y)\theta_q(-x_1 y) -
  \theta_q(-a x_0/y)\theta_q(-a x_1 y)\theta_q(-x_0)\theta_q(-x_1) =
  (-x_0/y)\,\theta_q(-a)\theta_q(-y)\theta_q(-a x_0 x_1)\theta_q(-x_1 y/x_0)$. -/
theorem riemann_theta_identity_mul {q a x₀ x₁ y : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0) :
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁) *
        qThetaSeries q (-x₀ / y) * qThetaSeries q (-x₁ * y) -
      qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y) *
        qThetaSeries q (-x₀) * qThetaSeries q (-x₁) =
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * y / x₀) * (-x₀ / y) := by
  let F : ℂ → ℂ := fun z ↦
    qThetaSeries q (-a * z) * qThetaSeries q (-a * x₁) *
        qThetaSeries q (-z / y) * qThetaSeries q (-x₁ * y) -
      qThetaSeries q (-a * z / y) * qThetaSeries q (-a * x₁ * y) *
        qThetaSeries q (-z) * qThetaSeries q (-x₁) -
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * z * x₁) *
        qThetaSeries q (-x₁ * y / z) * (-z / y)
  have hcont : ContinuousAt F x₀ := by
    have h1 := continuousAt_qThetaSeries_comp hq (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (neg_ne_zero.mpr ha) hx₀)
    have h2 := continuousAt_qThetaSeries_comp hq (continuousAt_id.neg.div_const y)
      (div_ne_zero (neg_ne_zero.mpr hx₀) hy)
    have h3 := continuousAt_qThetaSeries_comp hq
      ((continuousAt_const.mul continuousAt_id).div_const y)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₀) hy)
    have h4 := continuousAt_qThetaSeries_comp hq continuousAt_id.neg (neg_ne_zero.mpr hx₀)
    have h5 := continuousAt_qThetaSeries_comp hq
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hx₀) hx₁)
    have h6 := continuousAt_qThetaSeries_comp hq (continuousAt_const.div continuousAt_id hx₀)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx₁) hy) hx₀)
    have h7 : ContinuousAt (fun z ↦ -z / y) x₀ := continuousAt_id.neg.div_const y
    exact (((((h1.mul continuousAt_const).mul h2).mul continuousAt_const).sub
      (((h3.mul continuousAt_const).mul h4).mul continuousAt_const)).sub
      ((((continuousAt_const.mul h5).mul h6).mul h7)))
  let E : Set ℂ := {0} ∪ Set.range (fun m : ℤ ↦ q ^ m)
  have hE : E.Countable := (Set.countable_singleton 0).union (Set.countable_range _)
  have hFx₀ : F x₀ = 0 := by
    refine eq_zero_of_dense_eq_zero (Set.Countable.dense_compl (𝕜 := ℂ) hE) hcont fun z hz ↦ ?_
    simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists] at hz
    exact sub_eq_zero.mpr (riemann_theta_identity_mul_step2 hq hq0 ha hz.1 hx₁ hy
      fun m h ↦ hz.2 m h.symm)
  exact sub_eq_zero.mp hFx₀

/-- **Riemann's four-term theta identity** in quotient form: for $\lVert q \rVert < 1$,
$q \ne 0$, and $a, x_0, x_1, y \ne 0$ with nonvanishing theta denominators,
$\frac{\theta_q(-a x_0)\theta_q(-a x_1)}{\theta_q(-x_0)\theta_q(-x_1)} -
  \frac{\theta_q(-a x_0/y)\theta_q(-a x_1 y)}{\theta_q(-x_0/y)\theta_q(-x_1 y)} =
  \frac{\theta_q(-a)\theta_q(-y)\theta_q(-a x_0 x_1)\theta_q(-x_1 y/x_0)}
    {\theta_q(-x_0)\theta_q(-x_1)\theta_q(-y/x_0)\theta_q(-x_1 y)}$. -/
theorem riemann_theta_identity {q a x₀ x₁ y : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hθx₀ : qThetaSeries q (-x₀) ≠ 0) (hθx₁ : qThetaSeries q (-x₁) ≠ 0)
    (hθxy : qThetaSeries q (-x₀ / y) ≠ 0) (hθxy' : qThetaSeries q (-x₁ * y) ≠ 0) :
    qThetaSeries q (-a * x₀) * qThetaSeries q (-a * x₁) /
        (qThetaSeries q (-x₀) * qThetaSeries q (-x₁)) -
      qThetaSeries q (-a * x₀ / y) * qThetaSeries q (-a * x₁ * y) /
        (qThetaSeries q (-x₀ / y) * qThetaSeries q (-x₁ * y)) =
      qThetaSeries q (-a) * qThetaSeries q (-y) * qThetaSeries q (-a * x₀ * x₁) *
        qThetaSeries q (-x₁ * y / x₀) /
        (qThetaSeries q (-x₀) * qThetaSeries q (-x₁) * qThetaSeries q (-y / x₀) *
          qThetaSeries q (-x₁ * y)) := by
  have hinv : qThetaSeries q (-x₀ / y) = (-x₀ / y) * qThetaSeries q (-y / x₀) := by
    have h := qThetaSeries_inv hq (div_ne_zero (neg_ne_zero.mpr hx₀) hy)
    rwa [show (-x₀ / y)⁻¹ = -y / x₀ by field_simp [hx₀, hy]] at h
  have hθyx₀ : qThetaSeries q (-y / x₀) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinv
    exact hθxy hinv
  have hmul := riemann_theta_identity_mul hq hq0 ha hx₀ hx₁ hy
  rw [hinv] at hmul ⊢
  have hden1 : qThetaSeries q (-x₀) * qThetaSeries q (-x₁) ≠ 0 := mul_ne_zero hθx₀ hθx₁
  have hden2 : (-x₀ / y * qThetaSeries q (-y / x₀)) * qThetaSeries q (-x₁ * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hx₀) hy) hθyx₀) hθxy'
  have hden3 : qThetaSeries q (-x₀) * qThetaSeries q (-x₁) * qThetaSeries q (-y / x₀) *
      qThetaSeries q (-x₁ * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hden1 hθyx₀) hθxy'
  rw [div_sub_div _ _ hden1 hden2, div_eq_div_iff (mul_ne_zero hden1 hden2) hden3]
  linear_combination hmul * (qThetaSeries q (-x₀) * qThetaSeries q (-x₁) *
    qThetaSeries q (-y / x₀) * qThetaSeries q (-x₁ * y))

end RiemannTheta

end QCalculus

