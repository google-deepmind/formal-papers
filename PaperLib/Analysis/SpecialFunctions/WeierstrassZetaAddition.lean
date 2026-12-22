module

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Addition, Duplication, and Somos-4 Identities for Weierstrass Functions

This module develops the classical addition, duplication, and Somos-4 recurrence identities for
the Weierstrass elliptic functions `ζ`, `℘`, and `σ` attached to an arbitrary complex period pair
`L : PeriodPair` with lattice `L.lattice = ℤ·L.ω₁ + ℤ·L.ω₂ ⊂ ℂ`:

1. **Addition formulas for Weierstrass `ζ`**: by logarithmic differentiation of the `σ`-quotient
   formula for `℘(w) - ℘(z)` (`PeriodPair.weierstrassP_sub_eq_weierstrassSigma`), we obtain the
   asymmetric three-term formulas for `ζ(w + z) - 2 ζ(w) + ζ(w - z)` and
   `ζ(w + z) - ζ(w - z) - 2 ζ(z)`, and adding them yields the classical Weierstrass `ζ` addition
   formula `ζ(u + v) - ζ(u) - ζ(v) = (℘'(u) - ℘'(v)) / (2 (℘(u) - ℘(v)))`.
2. **Duplication and Frobenius--Stickelberger identities**: differentiating the `σ`-quotient
   formula `℘'(z) = -σ(2z) / σ(z)⁴` yields the duplication formula for `ζ(2z) - 2 ζ(z)`;
   combining the addition theorems for `ζ` and `℘` with analytic continuation across the locus
   `℘(a) = ℘(b)` yields the Frobenius--Stickelberger squared identity
   `(ζ(a) + ζ(b) + ζ(c))² = ℘(a) + ℘(b) + ℘(c)` for `a + b + c = 0`, which specializes at
   `(z, z, -2z)` to the duplication formula for `℘(2z)`.
3. **Somos-4 recurrence and `℘(2z) - ℘(z)` quotient**: specializing Riemann's three-term addition
   identity (`PeriodPair.weierstrassSigma_riemann_addition`) along an arithmetic progression
   `z₀ + n z` gives the bilinear Somos-4 recurrence for `σ`, and substituting `(u, v) = (2z, z)`
   into `PeriodPair.weierstrassP_sub_eq_weierstrassSigma` expresses `℘(2z) - ℘(z)` as a ratio of
   `σ`-values and elliptic divisibility powers.

## Main declarations

* `PeriodPair.weierstrassZeta_add_sub_two_mul`,
  `PeriodPair.weierstrassZeta_add_sub_sub_two_mul`, `PeriodPair.weierstrassZeta_add`:
  asymmetric three-term and symmetric addition formulas for `L.weierstrassZeta`.
* `PeriodPair.weierstrassZeta_two_mul`: duplication formula for `L.weierstrassZeta (2 * z)`.
* `PeriodPair.weierstrassZeta_add_sq`: Frobenius--Stickelberger squared identity for
  `a + b + c = 0` off the lattice.
* `PeriodPair.weierstrassP_two_mul`: duplication formula for `℘[L] (2 * z)`.
* `PeriodPair.weierstrassSigma_somos4`: Somos-4 bilinear recurrence for `L.weierstrassSigma`.
* `PeriodPair.weierstrassP_two_mul_sub_weierstrassP`,
  `PeriodPair.weierstrassP_two_mul_sub_weierstrassP_eq_neg_div`,
  `PeriodPair.weierstrassP_two_mul_sub_weierstrassP_eq_div_pow`: `σ`-quotient formulas for
  `℘[L] (2 * z) - ℘[L] z`.

## References

* Andrew N. W. Hone, *Casting light on shadow Somos sequences*, arXiv:2111.10905 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology

namespace PeriodPair

/-! ### Lattice-Avoidance Helpers -/

private lemma add_notMem_lattice_of_weierstrassP_ne (L : PeriodPair) {u v : ℂ}
    (h℘ : ℘[L] u ≠ ℘[L] v) : u + v ∉ L.lattice := by
  intro huv
  apply h℘
  have hu : u = -v + ((⟨u + v, huv⟩ : L.lattice) : ℂ) := by simp
  rw [hu, L.weierstrassP_add_coe, L.weierstrassP_neg]

private lemma sub_notMem_lattice_of_weierstrassP_ne (L : PeriodPair) {u v : ℂ}
    (h℘ : ℘[L] u ≠ ℘[L] v) : u - v ∉ L.lattice := by
  intro huv
  apply h℘
  have hu : u = v + ((⟨u - v, huv⟩ : L.lattice) : ℂ) := by simp
  rw [hu, L.weierstrassP_add_coe]

private lemma notMem_lattice_of_two_mul_notMem (L : PeriodPair) {z : ℂ}
    (h2z : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h2z
  simpa [two_mul] using L.lattice.add_mem hz hz

/-! ### Addition Theorems for Weierstrass `ζ` -/

/-- Asymmetric addition identity for the Weierstrass $\zeta$-function: for $w, z \notin \Lambda_L$
with $\wp_L(w) \neq \wp_L(z)$,
$\zeta_L(w + z) - 2\zeta_L(w) + \zeta_L(w - z) = \wp'_L(w) / (\wp_L(w) - \wp_L(z))$. -/
theorem weierstrassZeta_add_sub_two_mul (L : PeriodPair) {w z : ℂ}
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice) (h℘ : ℘[L] w ≠ ℘[L] z) :
    L.weierstrassZeta (w + z) - 2 * L.weierstrassZeta w + L.weierstrassZeta (w - z) =
      ℘'[L] w / (℘[L] w - ℘[L] z) := by
  have hwz : w + z ∉ L.lattice := L.add_notMem_lattice_of_weierstrassP_ne h℘
  have hwmz : w - z ∉ L.lattice := L.sub_notMem_lattice_of_weierstrassP_ne h℘
  have hσw : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hw
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have heq :
      (fun x : ℂ ↦ (℘[L] x - ℘[L] z) *
        (L.weierstrassSigma x ^ 2 * L.weierstrassSigma z ^ 2)) =ᶠ[𝓝 w]
      fun x : ℂ ↦ -(L.weierstrassSigma (x + z) * L.weierstrassSigma (x - z)) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with x hx
    have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff x).mp hx
    rw [L.weierstrassP_sub_eq_weierstrassSigma hx hz]
    field_simp [hσx, hσz]
  have hP : HasDerivAt (fun x : ℂ ↦ ℘[L] x - ℘[L] z) (℘'[L] w) w :=
    (L.hasDerivAt_weierstrassP hw).sub_const _
  have hσd : HasDerivAt L.weierstrassSigma (L.weierstrassZeta w * L.weierstrassSigma w) w :=
    L.hasDerivAt_weierstrassSigma_of_notMem_lattice hw
  have hden : HasDerivAt (fun x : ℂ ↦ L.weierstrassSigma x ^ 2 * L.weierstrassSigma z ^ 2)
      (2 * L.weierstrassSigma w * (L.weierstrassZeta w * L.weierstrassSigma w) *
        L.weierstrassSigma z ^ 2) w := by
    convert (hσd.pow 2).mul_const (L.weierstrassSigma z ^ 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hLHS := hP.mul hden
  have h1 : HasDerivAt (fun x : ℂ ↦ L.weierstrassSigma (x + z))
      (L.weierstrassZeta (w + z) * L.weierstrassSigma (w + z)) w := by
    simpa only [Function.comp_def, mul_one] using
      (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hwz).comp w
        ((hasDerivAt_id' w).add_const z)
  have h2 : HasDerivAt (fun x : ℂ ↦ L.weierstrassSigma (x - z))
      (L.weierstrassZeta (w - z) * L.weierstrassSigma (w - z)) w := by
    simpa only [Function.comp_def, mul_one] using
      (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hwmz).comp w
        ((hasDerivAt_id' w).sub_const z)
  have hRHS := (h1.mul h2).neg
  have hderiv := hLHS.unique (hRHS.congr_of_eventuallyEq heq)
  have hprod : -(L.weierstrassSigma (w + z) * L.weierstrassSigma (w - z)) =
      (℘[L] w - ℘[L] z) * (L.weierstrassSigma w ^ 2 * L.weierstrassSigma z ^ 2) := by
    rw [L.weierstrassP_sub_eq_weierstrassSigma hw hz]
    field_simp [hσw, hσz]
  have hne : ℘[L] w - ℘[L] z ≠ 0 := sub_ne_zero.mpr h℘
  have hσsq : L.weierstrassSigma w ^ 2 * L.weierstrassSigma z ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσw) (pow_ne_zero 2 hσz)
  have hclear :
      (℘'[L] w + 2 * (℘[L] w - ℘[L] z) * L.weierstrassZeta w) *
        (L.weierstrassSigma w ^ 2 * L.weierstrassSigma z ^ 2) =
      ((L.weierstrassZeta (w + z) + L.weierstrassZeta (w - z)) * (℘[L] w - ℘[L] z)) *
        (L.weierstrassSigma w ^ 2 * L.weierstrassSigma z ^ 2) := by
    calc
      (℘'[L] w + 2 * (℘[L] w - ℘[L] z) * L.weierstrassZeta w) *
          (L.weierstrassSigma w ^ 2 * L.weierstrassSigma z ^ 2)
          = -(L.weierstrassZeta (w + z) * L.weierstrassSigma (w + z) *
                L.weierstrassSigma (w - z) +
              L.weierstrassSigma (w + z) *
                (L.weierstrassZeta (w - z) * L.weierstrassSigma (w - z))) := by
            linear_combination hderiv
      _ = (L.weierstrassZeta (w + z) + L.weierstrassZeta (w - z)) *
            (-(L.weierstrassSigma (w + z) * L.weierstrassSigma (w - z))) := by ring
      _ = ((L.weierstrassZeta (w + z) + L.weierstrassZeta (w - z)) * (℘[L] w - ℘[L] z)) *
            (L.weierstrassSigma w ^ 2 * L.weierstrassSigma z ^ 2) := by
            rw [hprod]; ring
  have hstep := mul_right_cancel₀ hσsq hclear
  field_simp [hne]
  linear_combination -hstep

/-- Companion asymmetric addition identity for the Weierstrass $\zeta$-function: for
$w, z \notin \Lambda_L$ with $\wp_L(w) \neq \wp_L(z)$,
$\zeta_L(w + z) - \zeta_L(w - z) - 2\zeta_L(z) = \wp'_L(z) / (\wp_L(z) - \wp_L(w))$. -/
theorem weierstrassZeta_add_sub_sub_two_mul (L : PeriodPair) {w z : ℂ}
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice) (h℘ : ℘[L] w ≠ ℘[L] z) :
    L.weierstrassZeta (w + z) - L.weierstrassZeta (w - z) - 2 * L.weierstrassZeta z =
      ℘'[L] z / (℘[L] z - ℘[L] w) := by
  have h := L.weierstrassZeta_add_sub_two_mul hz hw h℘.symm
  have h1 : z + w = w + z := add_comm z w
  have h2 : z - w = -(w - z) := (neg_sub w z).symm
  rw [h1, h2, L.weierstrassZeta_neg] at h
  linear_combination h

/-- **Addition theorem for Weierstrass $\zeta$**: for $u, v \notin \Lambda_L$ with
$\wp_L(u) \neq \wp_L(v)$,
$\zeta_L(u + v) - \zeta_L(u) - \zeta_L(v) = (\wp'_L(u) - \wp'_L(v)) / (2 (\wp_L(u) - \wp_L(v)))$.
-/
theorem weierstrassZeta_add (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (h℘ : ℘[L] u ≠ ℘[L] v) :
    L.weierstrassZeta (u + v) - L.weierstrassZeta u - L.weierstrassZeta v =
      (℘'[L] u - ℘'[L] v) / (2 * (℘[L] u - ℘[L] v)) := by
  have h1 := L.weierstrassZeta_add_sub_two_mul hu hv h℘
  have h2 := L.weierstrassZeta_add_sub_sub_two_mul hu hv h℘
  have h2' : L.weierstrassZeta (u + v) - L.weierstrassZeta (u - v) - 2 * L.weierstrassZeta v =
      -(℘'[L] v) / (℘[L] u - ℘[L] v) := by
    rw [h2, show ℘[L] v - ℘[L] u = -(℘[L] u - ℘[L] v) by ring, div_neg, neg_div]
  have hne : ℘[L] u - ℘[L] v ≠ 0 := sub_ne_zero.mpr h℘
  rw [eq_div_iff (mul_ne_zero two_ne_zero hne)]
  rw [eq_div_iff hne] at h1 h2'
  linear_combination h1 + h2'

/-! ### Duplication and Frobenius--Stickelberger Identities -/

/-- **Duplication formula for Weierstrass $\zeta$**: whenever $2 z \notin \Lambda_L$,
$\zeta_L(2z) - 2\zeta_L(z) = (6\wp_L(z)^2 - g_2(L)/2) / (2\wp'_L(z))$. -/
theorem weierstrassZeta_two_mul (L : PeriodPair) {z : ℂ} (h2z : 2 * z ∉ L.lattice) :
    L.weierstrassZeta (2 * z) - 2 * L.weierstrassZeta z =
      (6 * ℘[L] z ^ 2 - L.g₂ / 2) / (2 * ℘'[L] z) := by
  have hz : z ∉ L.lattice := L.notMem_lattice_of_two_mul_notMem h2z
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have h℘' : ℘'[L] z ≠ 0 := mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mp h2z
  have heq :
      (fun w : ℂ ↦ ℘'[L] w * L.weierstrassSigma w ^ 4) =ᶠ[𝓝 z]
      fun w : ℂ ↦ -L.weierstrassSigma (2 * w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    have hσw : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hw
    rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hw]
    field_simp [hσw]
  have hσd : HasDerivAt L.weierstrassSigma (L.weierstrassZeta z * L.weierstrassSigma z) z :=
    L.hasDerivAt_weierstrassSigma_of_notMem_lattice hz
  have hLHS : HasDerivAt (fun w : ℂ ↦ ℘'[L] w * L.weierstrassSigma w ^ 4)
      ((6 * ℘[L] z ^ 2 - L.g₂ / 2) * L.weierstrassSigma z ^ 4 +
        ℘'[L] z * (4 * L.weierstrassSigma z ^ 3 *
          (L.weierstrassZeta z * L.weierstrassSigma z))) z := by
    convert (L.hasDerivAt_derivWeierstrassP hz).mul (hσd.pow 4) using 1
  have h2σd : HasDerivAt (fun w : ℂ ↦ L.weierstrassSigma (2 * w))
      (L.weierstrassZeta (2 * z) * L.weierstrassSigma (2 * z) * 2) z := by
    have hm : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul 2
    simpa only [Function.comp_def] using
      (L.hasDerivAt_weierstrassSigma_of_notMem_lattice h2z).comp z hm
  have hRHS := h2σd.neg
  have hderiv := hLHS.unique (hRHS.congr_of_eventuallyEq heq)
  have hsig : -L.weierstrassSigma (2 * z) = ℘'[L] z * L.weierstrassSigma z ^ 4 := by
    rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hz]
    field_simp [hσz]
  have hσ4 : L.weierstrassSigma z ^ 4 ≠ 0 := pow_ne_zero 4 hσz
  have hclear :
      ((6 * ℘[L] z ^ 2 - L.g₂ / 2) + 4 * ℘'[L] z * L.weierstrassZeta z) *
        L.weierstrassSigma z ^ 4 =
      (2 * L.weierstrassZeta (2 * z) * ℘'[L] z) * L.weierstrassSigma z ^ 4 := by
    calc
      ((6 * ℘[L] z ^ 2 - L.g₂ / 2) + 4 * ℘'[L] z * L.weierstrassZeta z) *
          L.weierstrassSigma z ^ 4
          = -(L.weierstrassZeta (2 * z) * L.weierstrassSigma (2 * z) * 2) := by
            linear_combination hderiv
      _ = 2 * L.weierstrassZeta (2 * z) * (-L.weierstrassSigma (2 * z)) := by ring
      _ = (2 * L.weierstrassZeta (2 * z) * ℘'[L] z) * L.weierstrassSigma z ^ 4 := by
            rw [hsig]; ring
  have hstep := mul_right_cancel₀ hσ4 hclear
  rw [eq_div_iff (mul_ne_zero two_ne_zero h℘')]
  linear_combination -hstep

private lemma weierstrassZeta_add_sq_of_ne (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (h℘ : ℘[L] u ≠ ℘[L] v) :
    (L.weierstrassZeta u + L.weierstrassZeta v + L.weierstrassZeta (-(u + v))) ^ 2 =
      ℘[L] u + ℘[L] v + ℘[L] (-(u + v)) := by
  rw [L.weierstrassZeta_neg, L.weierstrassP_neg]
  have hζ := L.weierstrassZeta_add hu hv h℘
  have hP := L.weierstrassP_add hu hv h℘
  have hne : ℘[L] u - ℘[L] v ≠ 0 := sub_ne_zero.mpr h℘
  rw [show L.weierstrassZeta u + L.weierstrassZeta v + -L.weierstrassZeta (u + v) =
      -(L.weierstrassZeta (u + v) - L.weierstrassZeta u - L.weierstrassZeta v) by ring,
    neg_sq, hζ, hP]
  field_simp [hne]
  ring

/-- **Frobenius--Stickelberger squared identity**: for $a, b, c \notin \Lambda_L$ with
$a + b + c = 0$, $(\zeta_L(a) + \zeta_L(b) + \zeta_L(c))^2 = \wp_L(a) + \wp_L(b) + \wp_L(c)$. -/
theorem weierstrassZeta_add_sq (L : PeriodPair) {a b c : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice) (hc : c ∉ L.lattice) (habc : a + b + c = 0) :
    (L.weierstrassZeta a + L.weierstrassZeta b + L.weierstrassZeta c) ^ 2 =
      ℘[L] a + ℘[L] b + ℘[L] c := by
  have hc_eq : c = -(a + b) := by linear_combination habc
  subst hc_eq
  let F : ℂ → ℂ := fun u ↦
    (L.weierstrassZeta u + L.weierstrassZeta b + L.weierstrassZeta (-(u + b))) ^ 2 -
      (℘[L] u + ℘[L] b + ℘[L] (-(u + b)))
  have hζ_a : ContinuousAt L.weierstrassZeta a :=
    (L.differentiableOn_weierstrassZeta.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds ha)).continuousAt
  have hζ_c : ContinuousAt (fun u : ℂ ↦ L.weierstrassZeta (-(u + b))) a :=
    (L.differentiableOn_weierstrassZeta.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hc)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const).neg rfl
  have h℘_a : ContinuousAt ℘[L] a := (L.analyticOnNhd_weierstrassP a ha).continuousAt
  have h℘_c : ContinuousAt (fun u : ℂ ↦ ℘[L] (-(u + b))) a :=
    (L.analyticOnNhd_weierstrassP (-(a + b)) hc).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const).neg rfl
  have hF_cont : ContinuousAt F a := by
    dsimp only [F]
    exact (((hζ_a.add continuousAt_const).add hζ_c).pow 2).sub
      ((h℘_a.add continuousAt_const).add h℘_c)
  have han_sub : AnalyticAt ℂ (fun u ↦ ℘[L] u - ℘[L] b) a :=
    (L.analyticOnNhd_weierstrassP a ha).sub analyticAt_const
  have h℘_ne : ∀ᶠ u in 𝓝[≠] a, ℘[L] u ≠ ℘[L] b := by
    rcases han_sub.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
        (L.countable_lattice.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
      have han : AnalyticOnNhd ℂ (fun u ↦ ℘[L] u - ℘[L] b) (L.lattice : Set ℂ)ᶜ :=
        fun w hw ↦ (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
      have heqOn := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn ha hzero
      have h1 := sub_eq_zero.mp (heqOn L.halfPeriod₁_notMem_lattice)
      have h2 := sub_eq_zero.mp (heqOn L.halfPeriod₂_notMem_lattice)
      exact L.e₁_ne_e₂ (by rw [L.e₁_def, L.e₂_def, h1, h2])
    · filter_upwards [hne] with u hu using sub_ne_zero.mp hu
  have hu_notMem : ∀ᶠ u in 𝓝[≠] a, u ∉ L.lattice :=
    nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds ha)
  have hc_notMem : ∀ᶠ u in 𝓝[≠] a, -(u + b) ∉ L.lattice :=
    nhdsWithin_le_nhds (((continuous_id.add continuous_const).neg.continuousAt).eventually
      (L.isClosed_lattice.isOpen_compl.mem_nhds hc))
  have hF_zero : ∀ᶠ u in 𝓝[≠] a, F u = 0 := by
    filter_upwards [hu_notMem, hc_notMem, h℘_ne] with u hu _ h℘
    exact sub_eq_zero.mpr (L.weierstrassZeta_add_sq_of_ne hu hb h℘)
  have hFa : F a = 0 :=
    tendsto_nhds_unique (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hF_zero.mono fun u hu ↦ hu.symm))
  exact sub_eq_zero.mp hFa

/-- **Duplication formula for Weierstrass $\wp$**: whenever $2 z \notin \Lambda_L$,
$\wp_L(2z) = \bigl((6\wp_L(z)^2 - g_2(L)/2) / (2\wp'_L(z))\bigr)^2 - 2\wp_L(z)$. -/
theorem weierstrassP_two_mul (L : PeriodPair) {z : ℂ} (h2z : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = ((6 * ℘[L] z ^ 2 - L.g₂ / 2) / (2 * ℘'[L] z)) ^ 2 - 2 * ℘[L] z := by
  have hz : z ∉ L.lattice := L.notMem_lattice_of_two_mul_notMem h2z
  have hn2z : -(2 * z) ∉ L.lattice := by simpa [neg_mem_iff] using h2z
  have hsq := L.weierstrassZeta_add_sq hz hz hn2z (by ring)
  rw [L.weierstrassZeta_neg, L.weierstrassP_neg] at hsq
  have hζ := L.weierstrassZeta_two_mul h2z
  have hneg : L.weierstrassZeta z + L.weierstrassZeta z + -L.weierstrassZeta (2 * z) =
      -(L.weierstrassZeta (2 * z) - 2 * L.weierstrassZeta z) := by ring
  rw [hneg, neg_sq, hζ] at hsq
  linear_combination -hsq

/-! ### Somos-4 Recurrence and Quotient Formulas for `℘(2z) - ℘(z)` -/

/-- **Somos-4 bilinear recurrence** for the Weierstrass $\sigma$-function along any arithmetic
progression $z_0 + n z$: for all $z_0, z \in \mathbb{C}$ and $n \in \mathbb{Z}$,
$\sigma_L(z_0 + (n + 4)z)\,\sigma_L(z_0 + n z)\,\sigma_L(z)^2 =
\sigma_L(2z)^2\,\sigma_L(z_0 + (n + 3)z)\,\sigma_L(z_0 + (n + 1)z) -
\sigma_L(3z)\,\sigma_L(z)\,\sigma_L(z_0 + (n + 2)z)^2$. -/
theorem weierstrassSigma_somos4 (L : PeriodPair) (z₀ z : ℂ) (n : ℤ) :
    L.weierstrassSigma (z₀ + (n + 4 : ℤ) * z) * L.weierstrassSigma (z₀ + n * z) *
        L.weierstrassSigma z ^ 2 =
      L.weierstrassSigma (2 * z) ^ 2 * L.weierstrassSigma (z₀ + (n + 3 : ℤ) * z) *
          L.weierstrassSigma (z₀ + (n + 1 : ℤ) * z) -
        L.weierstrassSigma (3 * z) * L.weierstrassSigma z *
          L.weierstrassSigma (z₀ + (n + 2 : ℤ) * z) ^ 2 := by
  have h := L.weierstrassSigma_riemann_addition (z₀ + (n + 2 : ℤ) * z) (2 * z) z 0
  have ha1 : z₀ + (n + 2 : ℤ) * z + 2 * z = z₀ + (n + 4 : ℤ) * z := by push_cast; ring
  have ha2 : z₀ + (n + 2 : ℤ) * z - 2 * z = z₀ + n * z := by push_cast; ring
  have ha3 : z₀ + (n + 2 : ℤ) * z + z = z₀ + (n + 3 : ℤ) * z := by push_cast; ring
  have ha4 : z₀ + (n + 2 : ℤ) * z - z = z₀ + (n + 1 : ℤ) * z := by push_cast; ring
  have ha5 : 2 * z + z = 3 * z := by ring
  have ha6 : 2 * z - z = z := by ring
  rw [ha1, ha2, ha3, ha4, ha5, ha6] at h
  simp only [add_zero, sub_zero] at h
  linear_combination h

/-- Difference $\wp_L(2z) - \wp_L(z)$ expressed in terms of Weierstrass $\sigma$: whenever
$2 z \notin \Lambda_L$,
$\wp_L(2z) - \wp_L(z) = -\sigma_L(3z)\,\sigma_L(z) / (\sigma_L(2z)^2\,\sigma_L(z)^2)$. -/
theorem weierstrassP_two_mul_sub_weierstrassP (L : PeriodPair) {z : ℂ} (h2z : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) - ℘[L] z =
      -(L.weierstrassSigma (3 * z) * L.weierstrassSigma z) /
        (L.weierstrassSigma (2 * z) ^ 2 * L.weierstrassSigma z ^ 2) := by
  have hz : z ∉ L.lattice := L.notMem_lattice_of_two_mul_notMem h2z
  have h := L.weierstrassP_sub_eq_weierstrassSigma h2z hz
  rw [show 2 * z + z = 3 * z by ring, show 2 * z - z = z by ring] at h
  exact h

/-- Simplified $\sigma$-quotient form of $\wp_L(2z) - \wp_L(z)$ obtained by cancelling the nonzero
factor $\sigma_L(z)$: whenever $2 z \notin \Lambda_L$,
$\wp_L(2z) - \wp_L(z) = -\sigma_L(3z) / (\sigma_L(2z)^2\,\sigma_L(z))$. -/
theorem weierstrassP_two_mul_sub_weierstrassP_eq_neg_div (L : PeriodPair) {z : ℂ}
    (h2z : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) - ℘[L] z =
      -L.weierstrassSigma (3 * z) /
        (L.weierstrassSigma (2 * z) ^ 2 * L.weierstrassSigma z) := by
  have hz : z ∉ L.lattice := L.notMem_lattice_of_two_mul_notMem h2z
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσ2z : L.weierstrassSigma (2 * z) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff (2 * z)).mp h2z
  rw [L.weierstrassP_two_mul_sub_weierstrassP h2z,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hσ2z) (pow_ne_zero 2 hσz))
      (mul_ne_zero (pow_ne_zero 2 hσ2z) hσz)]
  ring

/-- Elliptic-divisibility normalized form of $\wp_L(2z) - \wp_L(z)$: whenever
$2 z \notin \Lambda_L$,
$\wp_L(2z) - \wp_L(z) = -(\sigma_L(3z) / \sigma_L(z)^9) / (\sigma_L(2z)^2 / \sigma_L(z)^8)$. -/
theorem weierstrassP_two_mul_sub_weierstrassP_eq_div_pow (L : PeriodPair) {z : ℂ}
    (h2z : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) - ℘[L] z =
      -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9) /
        (L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8) := by
  have hz : z ∉ L.lattice := L.notMem_lattice_of_two_mul_notMem h2z
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσ2z : L.weierstrassSigma (2 * z) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff (2 * z)).mp h2z
  rw [L.weierstrassP_two_mul_sub_weierstrassP h2z]
  field_simp [hσz, hσ2z]

end PeriodPair

end
