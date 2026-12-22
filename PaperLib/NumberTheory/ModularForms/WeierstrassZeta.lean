module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series

/-!
# The Odd Jacobi Theta Function, Legendre's Relation, and Completed Weierstrass $\zeta^*$

This module develops the classical odd Jacobi theta function $\vartheta(\tau, z)$, Rolen's
logarithmic-derivative bridge to `PeriodPair.weierstrassZeta`, Legendre's quasi-period relation,
Eisenstein's non-holomorphic completed Weierstrass $\zeta^*$-function, and the Laurent expansions
and simple-pole orders of $\zeta$ and $\zeta^*$.

## Main declarations

- `UpperHalfPlane.jacobiOddTheta`: the odd Jacobi theta function $\vartheta(\tau, z)$, with its
  half-integer series (`UpperHalfPlane.hasSum_jacobiOddTheta`), elliptic shifts
  (`UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int`), lattice zero locus
  (`UpperHalfPlane.jacobiOddTheta_eq_zero_iff`), and nonvanishing derivative at $0$
  (`UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero`).
- `UpperHalfPlane.deriv_jacobiOddTheta_div_eq_weierstrassZeta_sub`: Rolen's identity
  $\vartheta'(\tau, z) / \vartheta(\tau, z) = \zeta_{\Lambda_\tau}(z) - \eta_2(\tau)\,z$.
- `UpperHalfPlane.legendre_relation`, `PeriodPair.legendre_relation`: Legendre's quasi-period
  relation $\eta(\omega_2)\,\omega_1 - \eta(\omega_1)\,\omega_2 = 2\pi i$ for positively oriented
  period pairs (`PeriodPair.orientedArea`).
- `PeriodPair.weierstrassZetaStar`, `PeriodPair.eisensteinS`: Eisenstein's non-holomorphic
  completed Weierstrass $\zeta^*$-function, its decomposition
  `PeriodPair.weierstrassZetaStar_eq_sub_eisensteinS_sub_conj`, exact lattice periodicity
  (`PeriodPair.weierstrassZetaStar_add_coe`), Maass raising-operator formula
  (`UpperHalfPlane.weierstrassZetaStar_periodPair_eq_raising_div`), and weight-$1$ index-$0$
  $\mathrm{SL}_2(\mathbb{Z})$ Jacobi transformation
  (`UpperHalfPlane.weierstrassZetaStar_periodPair_smul`).
- `PeriodPair.hasSum_weierstrassZeta_sub_inv`, `PeriodPair.hasSum_weierstrassZetaStar_sub_inv`,
  `PeriodPair.meromorphicAt_weierstrassZeta`,
  `PeriodPair.meromorphicOrderAt_weierstrassZeta_of_mem_lattice`: Laurent expansions around $0$,
  meromorphicity on $\mathbb{C}$, and simple-pole order $-1$ at every lattice point.

## References

* Claudia Alfes-Neumann, Jens Funke, Michael Mertens, Eugenia Rosu, *On Jacobi--Weierstrass mock
  modular forms*, arXiv:2303.01445 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped ComplexConjugate MatrixGroups Real UpperHalfPlane

namespace UpperHalfPlane

/-- The classical odd Jacobi theta function
$\vartheta(\tau, z) = e^{\pi i \tau / 4 + \pi i (z + 1/2)} \theta(z + (1 + \tau)/2, \tau)$,
whose series over $n \in \mathbb{Z}$ is
$\sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 \tau + 2\pi i (n + 1/2)(z + 1/2)}$. -/
def jacobiOddTheta (τ : ℍ) (z : ℂ) : ℂ :=
  cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) *
    jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ

theorem jacobiOddTheta_def (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z =
      cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) *
        jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ :=
  (rfl)

/-- Half-integer series representation of the odd Jacobi theta function:
$\vartheta(\tau, z) = \sum_{n \in \mathbb{Z}}
  \exp(\pi i (n + 1/2)^2 \tau + 2\pi i (n + 1/2)(z + 1/2))$. -/
theorem hasSum_jacobiOddTheta (τ : ℍ) (z : ℂ) :
    HasSum (fun n : ℤ ↦ cexp (π * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) +
        2 * π * Complex.I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)))
      (τ.jacobiOddTheta z) := by
  rw [jacobiOddTheta_def]
  refine ((hasSum_jacobiTheta₂_term (z + (1 + (τ : ℂ)) / 2) τ.im_pos).mul_left
    (cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)))).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private lemma hasDerivAt_jacobiOddTheta_aux (τ : ℍ) (z : ℂ) :
    HasDerivAt (τ.jacobiOddTheta)
      (cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) *
        (π * Complex.I * jacobiTheta₂ (z + (1 + (τ : ℂ)) / 2) τ +
          jacobiTheta₂' (z + (1 + (τ : ℂ)) / 2) τ)) z := by
  have hexp : HasDerivAt
      (fun w : ℂ ↦ cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (w + 1 / 2)))
      (cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) * (π * Complex.I)) z := by
    have hlin : HasDerivAt
        (fun w : ℂ ↦ π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (w + 1 / 2))
        (π * Complex.I) z := by
      convert (((hasDerivAt_id z).add_const ((1 : ℂ) / 2)).const_mul (π * Complex.I)).const_add
        (π * Complex.I * (τ : ℂ) / 4) using 1
      · ext w; rfl
      · ring
    exact hlin.cexp
  have hθ : HasDerivAt (fun w : ℂ ↦ jacobiTheta₂ (w + (1 + (τ : ℂ)) / 2) τ)
      (jacobiTheta₂' (z + (1 + (τ : ℂ)) / 2) τ) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_jacobiTheta₂_fst (z + (1 + (τ : ℂ)) / 2) τ.im_pos).comp z
        ((hasDerivAt_id z).add_const ((1 + (τ : ℂ)) / 2))
  convert hexp.mul hθ using 1
  · ext w
    exact jacobiOddTheta_def τ w
  · ring

/-- For fixed $\tau \in \mathbb{H}$, the odd Jacobi theta function $z \mapsto \vartheta(\tau, z)$
is entire on $\mathbb{C}$. -/
theorem differentiable_jacobiOddTheta (τ : ℍ) : Differentiable ℂ (τ.jacobiOddTheta) :=
  fun z ↦ (hasDerivAt_jacobiOddTheta_aux τ z).differentiableAt

/-- The odd Jacobi theta function is odd in $z$: $\vartheta(\tau, -z) = -\vartheta(\tau, z)$. -/
@[simp]
theorem jacobiOddTheta_neg (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta (-z) = -τ.jacobiOddTheta z := by
  rw [jacobiOddTheta_def, jacobiOddTheta_def]
  have harg : -z + (1 + (τ : ℂ)) / 2 = -(z + (1 + (τ : ℂ)) / 2) + 1 + (τ : ℂ) := by ring
  rw [harg, jacobiTheta₂_add_left', jacobiTheta₂_add_left, jacobiTheta₂_neg_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have hexp : cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (-z + 1 / 2) +
      -π * Complex.I * ((τ : ℂ) + 2 * (-(z + (1 + (τ : ℂ)) / 2) + 1))) =
      -cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
    calc cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (-z + 1 / 2) +
          -π * Complex.I * ((τ : ℂ) + 2 * (-(z + (1 + (τ : ℂ)) / 2) + 1)))
        = cexp (-(π * Complex.I) +
            (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2))) := by
            congr 1; ring
      _ = cexp (-(π * Complex.I)) *
            cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) :=
            Complex.exp_add _ _
      _ = -cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
            rw [Complex.exp_neg_pi_mul_I, neg_one_mul]
  rw [hexp, neg_mul]

/-- At $z = 0$, the odd Jacobi theta function vanishes: $\vartheta(\tau, 0) = 0$. -/
@[simp]
theorem jacobiOddTheta_zero (τ : ℍ) : τ.jacobiOddTheta 0 = 0 :=
  CharZero.eq_neg_self_iff.mp (by simpa using jacobiOddTheta_neg τ 0)

/-- Translation by $1$ negates the odd Jacobi theta function:
$\vartheta(\tau, z + 1) = -\vartheta(\tau, z)$. -/
@[simp]
theorem jacobiOddTheta_add_one (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta (z + 1) = -τ.jacobiOddTheta z := by
  rw [jacobiOddTheta_def, jacobiOddTheta_def]
  have harg : z + 1 + (1 + (τ : ℂ)) / 2 = z + (1 + (τ : ℂ)) / 2 + 1 := by ring
  rw [harg, jacobiTheta₂_add_left]
  have hexp : cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 + 1 / 2)) =
      -cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
    calc cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 + 1 / 2))
        = cexp (π * Complex.I +
            (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2))) := by
            congr 1; ring
      _ = cexp (π * Complex.I) *
            cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) :=
            Complex.exp_add _ _
      _ = -cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
            rw [Complex.exp_pi_mul_I, neg_one_mul]
  rw [hexp, neg_mul]

/-- Quasi-periodicity of the odd Jacobi theta function under translation by $\tau$:
$\vartheta(\tau, z + \tau) = -e^{-\pi i \tau - 2\pi i z}\,\vartheta(\tau, z)$. -/
theorem jacobiOddTheta_add_tau (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta (z + τ) =
      -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) * τ.jacobiOddTheta z := by
  rw [jacobiOddTheta_def, jacobiOddTheta_def]
  have harg : z + (τ : ℂ) + (1 + (τ : ℂ)) / 2 = z + (1 + (τ : ℂ)) / 2 + (τ : ℂ) := by ring
  rw [harg, jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add]
  have hexp : cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + (τ : ℂ) + 1 / 2) +
      -π * Complex.I * ((τ : ℂ) + 2 * (z + (1 + (τ : ℂ)) / 2))) =
      -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) *
        cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
    calc cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + (τ : ℂ) + 1 / 2) +
          -π * Complex.I * ((τ : ℂ) + 2 * (z + (1 + (τ : ℂ)) / 2)))
        = cexp (-(π * Complex.I) + (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) +
            (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2))) := by
            congr 1; ring
      _ = cexp (-(π * Complex.I)) * cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) *
            cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
            rw [Complex.exp_add, Complex.exp_add]
      _ = -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) *
            cexp (π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (z + 1 / 2)) := by
            rw [Complex.exp_neg_pi_mul_I, neg_one_mul]
  rw [hexp, mul_assoc]

private lemma jacobiOddTheta_add_int (τ : ℍ) (z : ℂ) (n : ℤ) :
    τ.jacobiOddTheta (z + n) = (-1 : ℂ) ^ n * τ.jacobiOddTheta z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : z + (((k : ℤ) + 1 : ℤ) : ℂ) = z + ((k : ℤ) : ℂ) + 1 := by push_cast; ring
    rw [hadd, jacobiOddTheta_add_one, ih, zpow_add₀ (by norm_num), zpow_one]
    ring
  | pred k ih =>
    set n' : ℤ := -(k : ℤ) - 1
    have hn1 : n' + 1 = -(k : ℤ) := by grind
    have hstep := jacobiOddTheta_add_one τ (z + (n' : ℂ))
    have hadd : z + (n' : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) := by
      rw [← hn1]; push_cast; ring
    have hzpow : (-1 : ℂ) ^ (-(k : ℤ) : ℤ) = -((-1 : ℂ) ^ n') := by
      rw [← hn1, zpow_add₀ (by norm_num), zpow_one]; ring
    rw [hadd, ih, hzpow] at hstep
    linear_combination hstep

/-- Full elliptic transformation law of $\vartheta(\tau, z)$ under lattice shifts
$m\tau + n$ ($m, n \in \mathbb{Z}$):
$\vartheta(\tau, z + m\tau + n) = (-1)^{m + n} e^{-\pi i m^2 \tau - 2\pi i m z} \vartheta(\tau, z)$.
-/
theorem jacobiOddTheta_add_int_mul_tau_add_int (τ : ℍ) (z : ℂ) (m n : ℤ) :
    τ.jacobiOddTheta (z + m * (τ : ℂ) + n) =
      (-1 : ℂ) ^ (m + n) * cexp (-π * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * (m : ℂ) * z) * τ.jacobiOddTheta z := by
  rw [jacobiOddTheta_add_int]
  suffices hm : ∀ k : ℤ, τ.jacobiOddTheta (z + k * (τ : ℂ)) =
      (-1 : ℂ) ^ k * cexp (-π * Complex.I * (k : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * (k : ℂ) * z) * τ.jacobiOddTheta z by
    rw [hm m, zpow_add₀ (by norm_num)]
    ring
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ a ih =>
    have hadd : z + (((a : ℤ) + 1 : ℤ) : ℂ) * (τ : ℂ) =
        z + ((a : ℤ) : ℂ) * (τ : ℂ) + (τ : ℂ) := by
      push_cast; ring
    rw [hadd, jacobiOddTheta_add_tau, ih, zpow_add₀ (by norm_num), zpow_one]
    have hexp : cexp (-π * Complex.I * (τ : ℂ) -
          2 * π * Complex.I * (z + ((a : ℤ) : ℂ) * (τ : ℂ))) *
        cexp (-π * Complex.I * ((a : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * ((a : ℤ) : ℂ) * z) =
        cexp (-π * Complex.I * (((a : ℤ) + 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (((a : ℤ) + 1 : ℤ) : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination -((-1 : ℂ) ^ (a : ℤ) * τ.jacobiOddTheta z) * hexp
  | pred a ih =>
    set m' : ℤ := -(a : ℤ) - 1
    have hm1 : m' + 1 = -(a : ℤ) := by grind
    have hstep := jacobiOddTheta_add_tau τ (z + (m' : ℂ) * (τ : ℂ))
    have hadd : z + (m' : ℂ) * (τ : ℂ) + (τ : ℂ) = z + ((-(a : ℤ) : ℤ) : ℂ) * (τ : ℂ) := by
      rw [← hm1]; push_cast; ring
    rw [hadd, ih] at hstep
    have hexp : cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (z + (m' : ℂ) * (τ : ℂ))) *
        cexp (-π * Complex.I * (m' : ℂ) ^ 2 * (τ : ℂ) - 2 * π * Complex.I * (m' : ℂ) * z) =
        cexp (-π * Complex.I * ((-(a : ℤ) : ℤ) : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * ((-(a : ℤ) : ℤ) : ℂ) * z) := by
      rw [← Complex.exp_add, ← hm1]
      congr 1
      push_cast
      ring
    have hzpow : (-1 : ℂ) ^ (-(a : ℤ) : ℤ) = -((-1 : ℂ) ^ m') := by
      rw [← hm1, zpow_add₀ (by norm_num), zpow_one]
      ring
    rw [hzpow, ← hexp] at hstep
    have hne : -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * (z + (m' : ℂ) * (τ : ℂ))) ≠
        0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    apply mul_left_cancel₀ hne
    linear_combination -hstep

/-- Exact zero locus of the odd Jacobi theta function:
$\vartheta(\tau, z) = 0 \iff z \in \mathbb{Z}\tau + \mathbb{Z}$. -/
@[simp]
theorem jacobiOddTheta_eq_zero_iff (τ : ℍ) (z : ℂ) :
    τ.jacobiOddTheta z = 0 ↔ z ∈ τ.periodPair.lattice := by
  rw [jacobiOddTheta_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    jacobiTheta₂_eq_zero_iff τ.im_pos]
  have heq : z + (1 + (τ : ℂ)) / 2 + (1 + (τ : ℂ)) / 2 = z + ((τ : ℂ) + 1) := by ring
  have hmem : (τ : ℂ) + 1 ∈ τ.periodPair.lattice := by
    simpa using intCast_mul_add_intCast_mem_lattice_periodPair τ 1 1
  rw [show (periodPair ⟨(τ : ℂ), τ.im_pos⟩) = τ.periodPair from rfl, heq]
  exact τ.periodPair.lattice.add_mem_iff_left hmem

/-- The $z$-derivative of the odd Jacobi theta function at $z = 0$ is nonzero. -/
theorem deriv_jacobiOddTheta_zero_ne_zero (τ : ℍ) :
    deriv (τ.jacobiOddTheta) 0 ≠ 0 := by
  rw [(hasDerivAt_jacobiOddTheta_aux τ 0).deriv]
  simp only [zero_add]
  have h0 : jacobiTheta₂ ((1 + (τ : ℂ)) / 2) τ = 0 := by
    rw [← jacobiTheta₂_neg_left, ← neg_div]
    exact jacobiTheta₂_neg_one_add_div_two_eq_zero τ.im_pos
  rw [h0, mul_zero, zero_add]
  exact mul_ne_zero (Complex.exp_ne_zero _) (jacobiTheta₂'_one_add_div_two_ne_zero τ.im_pos)

/-! ### Rolen's Logarithmic-Derivative Identity and Legendre's Relation -/

/-- The lattice of `τ.periodPair` contains `(τ : ℂ)`. -/
@[simp]
theorem coe_mem_lattice_periodPair (τ : ℍ) : (τ : ℂ) ∈ τ.periodPair.lattice := by
  simpa using τ.periodPair.ω₁_mem_lattice

/-- The lattice of `τ.periodPair` contains `1`. -/
@[simp]
theorem one_mem_lattice_periodPair (τ : ℍ) : (1 : ℂ) ∈ τ.periodPair.lattice := by
  simpa using τ.periodPair.ω₂_mem_lattice

private lemma deriv_jacobiOddTheta_add_one (τ : ℍ) (z : ℂ) :
    deriv (τ.jacobiOddTheta) (z + 1) = -deriv (τ.jacobiOddTheta) z := by
  have h : HasDerivAt (fun w ↦ τ.jacobiOddTheta (w + 1)) (-deriv (τ.jacobiOddTheta) z) z := by
    have hd := (differentiable_jacobiOddTheta τ z).hasDerivAt.neg
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ jacobiOddTheta_add_one τ w)
  have hcomp : HasDerivAt (fun w ↦ τ.jacobiOddTheta (w + 1))
      (deriv (τ.jacobiOddTheta) (z + 1)) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (differentiable_jacobiOddTheta τ (z + 1)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
  exact hcomp.unique h

private lemma deriv_jacobiOddTheta_add_tau (τ : ℍ) (z : ℂ) :
    deriv (τ.jacobiOddTheta) (z + τ) =
      -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) *
        (deriv (τ.jacobiOddTheta) z - 2 * π * Complex.I * τ.jacobiOddTheta z) := by
  set E : ℂ → ℂ := fun w ↦ cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * w)
  have hE : HasDerivAt E (E z * (-2 * π * Complex.I)) z := by
    have hlin : HasDerivAt (fun w ↦ -π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * w)
        (-2 * π * Complex.I) z := by
      convert ((hasDerivAt_id z).const_mul (2 * π * Complex.I)).const_sub
        (-π * Complex.I * (τ : ℂ)) using 1
      · ext w; rfl
      · ring
    exact hlin.cexp
  have hrhs : HasDerivAt (fun w ↦ -E w * τ.jacobiOddTheta w)
      (-E z * (deriv (τ.jacobiOddTheta) z - 2 * π * Complex.I * τ.jacobiOddTheta z)) z := by
    convert (hE.mul (differentiable_jacobiOddTheta τ z).hasDerivAt).neg using 1
    · ext w
      simp [neg_mul]
    · ring
  have hlhs : HasDerivAt (fun w ↦ τ.jacobiOddTheta (w + τ))
      (deriv (τ.jacobiOddTheta) (z + τ)) z := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (differentiable_jacobiOddTheta τ (z + τ)).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (τ : ℂ))
  exact hlhs.unique
    (hrhs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ jacobiOddTheta_add_tau τ w))

private lemma deriv_jacobiOddTheta_div_add_one (τ : ℍ) (z : ℂ) :
    deriv (τ.jacobiOddTheta) (z + 1) / τ.jacobiOddTheta (z + 1) =
      deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z := by
  rw [deriv_jacobiOddTheta_add_one, jacobiOddTheta_add_one, neg_div_neg_eq]

private lemma deriv_jacobiOddTheta_div_add_tau (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    deriv (τ.jacobiOddTheta) (z + τ) / τ.jacobiOddTheta (z + τ) =
      deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z - 2 * π * Complex.I := by
  have hθ : τ.jacobiOddTheta z ≠ 0 := mt (jacobiOddTheta_eq_zero_iff τ z).mp hz
  have hE : -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) ≠ 0 :=
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [deriv_jacobiOddTheta_add_tau, jacobiOddTheta_add_tau, mul_div_mul_left _ _ hE,
    sub_div, mul_div_cancel_right₀ _ hθ]

private lemma weierstrassZeta_except_zero_eq (L : PeriodPair) (z : ℂ) :
    L.weierstrassZeta z - 1 / z =
      ∑' l : L.lattice, if (l : ℂ) = 0 then 0 else 1 / (z - l) + 1 / l + z / l ^ 2 := by
  have hsum := L.hasSum_weierstrassZeta z
  have h0 : HasSum (fun l : L.lattice ↦ if (l : ℂ) = 0 then (1 / z : ℂ) else 0) (1 / z) :=
    (hasSum_ite_eq (0 : L.lattice) (1 / z : ℂ)).congr_fun fun l ↦ by
      by_cases hl : l = 0
      · subst hl; simp
      · have hcoe : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
        simp [hl, hcoe]
  have hsub := hsum.sub h0
  rw [← hsub.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  by_cases hl : (l : ℂ) = 0 <;> simp [hl]

private lemma differentiableOn_weierstrassZeta_except_zero (L : PeriodPair) :
    DifferentiableOn ℂ
      (fun z ↦ ∑' l : L.lattice,
        if (l : ℂ) = 0 then (0 : ℂ) else 1 / (z - l) + 1 / l + z / l ^ 2)
      (L.lattice \ {0})ᶜ := by
  let f : L.lattice → ℂ → ℂ := fun l z ↦
    if (l : ℂ) = 0 then 0 else 1 / (z - l) + 1 / l + z / l ^ 2
  have hunif : HasSumLocallyUniformly f (fun z ↦ ∑' l, f l z) := by
    refine L.hasSumLocallyUniformly_aux (u := (2 * · ^ 2 * ‖·‖ ^ (-3 : ℝ))) f
      (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r _ ↦
      Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
    rintro _ h s hs l rfl
    dsimp [f]
    split_ifs with hl
    · rw [hl, norm_zero] at h
      have h0 : 0 ≤ ‖s‖ := norm_nonneg s
      linarith
    · exact weierstrassZeta_bound hs h
  refine hunif.hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  dsimp [f]
  split_ifs
  · simp
  · refine .add (.add (.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_) (by fun_prop)) (by fun_prop)
    have hxl : x ≠ l := by rintro rfl; simp_all
    exact sub_ne_zero.mpr hxl

private lemma differentiableAt_weierstrassZeta_sub_inv_zero (L : PeriodPair) :
    DifferentiableAt ℂ
      (fun z ↦ ∑' l : L.lattice,
        if (l : ℂ) = 0 then (0 : ℂ) else 1 / (z - l) + 1 / l + z / l ^ 2) 0 :=
  (differentiableOn_weierstrassZeta_except_zero L).differentiableAt
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)

private lemma differentiableAt_logDeriv_jacobiOddTheta_sub_inv_zero (τ : ℍ) :
    DifferentiableAt ℂ
      (fun z ↦ if z = 0 then (0 : ℂ)
        else deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z - 1 / z) 0 := by
  let g : ℂ → ℂ := dslope (τ.jacobiOddTheta) 0
  have hg_an : ∀ z : ℂ, AnalyticAt ℂ g z := fun z ↦
    ((differentiable_jacobiOddTheta τ).analyticAt z).dslope 0
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z).differentiableAt
  have hg0 : g 0 ≠ 0 := by
    simpa [g] using deriv_jacobiOddTheta_zero_ne_zero τ
  have hfac : ∀ z : ℂ, τ.jacobiOddTheta z = z * g z := fun z ↦ by
    simpa [g, jacobiOddTheta_zero] using (sub_smul_dslope (τ.jacobiOddTheta) 0 z).symm
  have hderiv_fac : ∀ z : ℂ, deriv (τ.jacobiOddTheta) z = g z + z * deriv g z := fun z ↦ by
    have hd : HasDerivAt (fun w ↦ w * g w) (1 * g z + z * deriv g z) z :=
      (hasDerivAt_id z).mul (hg_diff z).hasDerivAt
    rw [one_mul] at hd
    exact (differentiable_jacobiOddTheta τ z).hasDerivAt.unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall hfac))
  have hg0_deriv : deriv g 0 = 0 := by
    have heven : ∀ z : ℂ, g (-z) = g z := fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
        simp only [g, dslope_of_ne _ hnz, dslope_of_ne _ hz, slope_def_field,
          jacobiOddTheta_zero, sub_zero, jacobiOddTheta_neg, neg_div_neg_eq]
    have hd1 : HasDerivAt (fun z ↦ g (-z)) (-deriv g 0) 0 := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg_diff 0).hasDerivAt.comp_of_eq (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
    have hd2 : HasDerivAt (fun z ↦ g (-z)) (deriv g 0) 0 :=
      (hg_diff 0).hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall heven)
    exact CharZero.eq_neg_self_iff.mp (hd2.unique hd1)
  have hquot_diff : DifferentiableAt ℂ (fun z ↦ deriv g z / g z) 0 :=
    (hg_an 0).deriv.differentiableAt.div (hg_diff 0) hg0
  refine hquot_diff.congr_of_eventuallyEq ?_
  filter_upwards [(hg_diff 0).continuousAt.eventually_ne hg0] with z hgz
  by_cases hz : z = 0
  · subst hz
    simp [hg0_deriv]
  · simp only [hz, ↓reduceIte]
    rw [hderiv_fac z, hfac z]
    field_simp
    ring

private lemma rolen_and_legendre_aux (τ : ℍ) :
    (∀ z ∉ τ.periodPair.lattice,
      deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z =
        τ.periodPair.weierstrassZeta z -
          τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z) ∧
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * (τ : ℂ) -
      τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ = 2 * π * Complex.I := by
  classical
  set L := τ.periodPair
  set η₁ : ℂ := L.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩
  set η₂ : ℂ := L.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩
  let f : ℂ → ℂ := fun z ↦
    deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z -
      (L.weierstrassZeta z - η₂ * z)
  have hf_off_an : ∀ x ∉ L.lattice, AnalyticAt ℂ f x := by
    intro x hx
    have hθx : τ.jacobiOddTheta x ≠ 0 := mt (jacobiOddTheta_eq_zero_iff τ x).mp hx
    have hθ_an : AnalyticAt ℂ (τ.jacobiOddTheta) x :=
      (differentiable_jacobiOddTheta τ).analyticAt x
    have hζ_an : AnalyticAt ℂ L.weierstrassZeta x :=
      (L.differentiableOn_weierstrassZeta.analyticOnNhd L.isClosed_lattice.isOpen_compl) x hx
    exact (hθ_an.deriv.div hθ_an hθx).sub (hζ_an.sub (analyticAt_const.mul analyticAt_id))
  have hf_zero : ∃ Q₀ : ℂ → ℂ, AnalyticAt ℂ Q₀ 0 ∧ Q₀ 0 = 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = Q₀ z := by
    let A : ℂ → ℂ := fun z ↦ if z = 0 then 0
      else deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z - 1 / z
    let B : ℂ → ℂ := fun z ↦
      ∑' l : L.lattice, if (l : ℂ) = 0 then (0 : ℂ) else 1 / (z - l) + 1 / l + z / l ^ 2
    let Q₀ : ℂ → ℂ := fun z ↦ A z - B z + η₂ * z
    have hQ₀_diff : DifferentiableOn ℂ Q₀ (L.lattice \ {0})ᶜ := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        exact (((differentiableAt_logDeriv_jacobiOddTheta_sub_inv_zero τ).sub
          (differentiableAt_weierstrassZeta_sub_inv_zero L)).add
          (differentiableAt_id.const_mul η₂)).differentiableWithinAt
      · have hxnot : x ∉ L.lattice := fun h ↦ hx ⟨h, hx0⟩
        refine ((hf_off_an x hxnot).differentiableAt.congr_of_eventuallyEq ?_
          |>.differentiableWithinAt)
        filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy0
        have hy0' : y ≠ 0 := hy0
        have hBeq : B y = L.weierstrassZeta y - 1 / y :=
          (weierstrassZeta_except_zero_eq L y).symm
        simp only [Q₀, f, A, hy0', ↓reduceIte, hBeq]
        ring
    refine ⟨Q₀, (hQ₀_diff.analyticOnNhd L.isOpen_compl_lattice_sdiff) 0 (by simp), ?_, ?_⟩
    · have hB0 : B 0 = 0 := by simp [B]
      simp [Q₀, A, hB0]
    · filter_upwards [self_mem_nhdsWithin] with z hz0
      have hz0' : z ≠ 0 := hz0
      have hBeq : B z = L.weierstrassZeta z - 1 / z :=
        (weierstrassZeta_except_zero_eq L z).symm
      simp only [Q₀, f, A, hz0', ↓reduceIte, hBeq]
      ring
  obtain ⟨Q₀, hQ₀_an, hQ₀_zero, hf_eq_Q₀⟩ := hf_zero
  have hf_one_off : ∀ z ∉ L.lattice, f (z + 1) = f z := by
    intro z hz
    simp only [f]
    rw [deriv_jacobiOddTheta_div_add_one τ z]
    have hζ := L.weierstrassZeta_add_coe z ⟨1, τ.one_mem_lattice_periodPair⟩
    simp only at hζ
    rw [hζ]
    ring
  set c : ℂ := η₂ * (τ : ℂ) - η₁ - 2 * π * Complex.I
  have hf_tau_off : ∀ z ∉ L.lattice, f (z + τ) = f z + c := by
    intro z hz
    simp only [f, c]
    rw [deriv_jacobiOddTheta_div_add_tau τ hz]
    have hζ := L.weierstrassZeta_add_coe z ⟨τ, τ.coe_mem_lattice_periodPair⟩
    simp only at hζ
    rw [hζ]
    ring
  -- Let `H` extend `deriv f` across `L.lattice` by `deriv Q₀ 0`.
  let H : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then deriv Q₀ 0 else deriv f z
  have hderiv_f_one : ∀ z ∉ L.lattice, deriv f (z + 1) = deriv f z := by
    intro z hz
    have hmem : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    have hz1 : z + 1 ∉ L.lattice := fun h ↦ hz ((L.lattice.add_mem_iff_left hmem).mp h)
    have hd1 : HasDerivAt (fun w ↦ f (w + 1)) (deriv f (z + 1)) z := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf_off_an (z + 1) hz1).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
    have hd2 : HasDerivAt (fun w ↦ f (w + 1)) (deriv f z) z := by
      refine (hf_off_an z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact hf_one_off w hw
    exact hd1.unique hd2
  have hderiv_f_tau : ∀ z ∉ L.lattice, deriv f (z + τ) = deriv f z := by
    intro z hz
    have hmem : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    have hzτ : z + (τ : ℂ) ∉ L.lattice := fun h ↦ hz ((L.lattice.add_mem_iff_left hmem).mp h)
    have hd1 : HasDerivAt (fun w ↦ f (w + τ)) (deriv f (z + τ)) z := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf_off_an (z + τ) hzτ).differentiableAt.hasDerivAt.comp z
          ((hasDerivAt_id z).add_const (τ : ℂ))
    have hd2 : HasDerivAt (fun w ↦ f (w + τ)) (deriv f z) z := by
      have hadd := ((hf_off_an z hz).differentiableAt.hasDerivAt).add_const c
      refine hadd.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact hf_tau_off w hw
    exact hd1.unique hd2
  have hH_per_one : Function.Periodic H 1 := fun z ↦ by
    have hmem : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    by_cases hz : z ∈ L.lattice
    · simp [H, hz, L.lattice.add_mem hz hmem]
    · have hz1 : z + 1 ∉ L.lattice := fun h ↦ hz ((L.lattice.add_mem_iff_left hmem).mp h)
      simp [H, hz, hz1, hderiv_f_one z hz]
  have hH_per_tau : Function.Periodic H τ := fun z ↦ by
    have hmem : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    by_cases hz : z ∈ L.lattice
    · simp [H, hz, L.lattice.add_mem hz hmem]
    · have hzτ : z + (τ : ℂ) ∉ L.lattice := fun h ↦ hz ((L.lattice.add_mem_iff_left hmem).mp h)
      simp [H, hz, hzτ, hderiv_f_tau z hz]
  have hH_per : ∀ w ∈ L.lattice, Function.Periodic H w := by
    intro w hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [L, periodPair_ω₁, periodPair_ω₂]
    exact hH_per_tau.int_mul_add_int_mul hH_per_one m n
  have hH_zero : DifferentiableAt ℂ H 0 := by
    refine hQ₀_an.deriv.differentiableAt.congr_of_eventuallyEq ?_
    obtain ⟨U, hU_eq, hU_open, h0U⟩ := eventually_nhds_iff.mp
      ((eventually_nhdsWithin_iff.mp hf_eq_Q₀).and (L.compl_lattice_sdiff_singleton_mem_nhds 0))
    filter_upwards [hU_open.mem_nhds h0U] with z hzU
    by_cases hz0 : z = 0
    · subst hz0
      simp [H, L.lattice.zero_mem]
    · have hnot : z ∉ L.lattice := fun h ↦ (hU_eq z hzU).2 ⟨h, hz0⟩
      simp only [H, hnot, ↓reduceIte]
      have hev : f =ᶠ[𝓝 z] Q₀ := by
        filter_upwards [hU_open.mem_nhds hzU, isOpen_compl_singleton.mem_nhds hz0] with y hyU hy0
        exact (hU_eq y hyU).1 hy0
      exact hev.deriv_eq
  have hH_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ H x := by
    intro x hx
    refine (hf_off_an x hx).deriv.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
    simp [H, show y ∉ L.lattice from hy]
  have hH_diff : Differentiable ℂ H := L.differentiable_of_periodic hH_per hH_zero hH_off
  have hH_const : ∀ z : ℂ, H z = deriv Q₀ 0 := fun z ↦ by
    have := hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
        fun y w hw ↦ hH_per w hw y).isBounded z 0
    simpa [H, L.lattice.zero_mem] using this
  -- On the connected open set `(L.lattice : Set ℂ)ᶜ`, `deriv f` equals `a := deriv Q₀ 0`.
  set a : ℂ := deriv Q₀ 0
  have hderiv_eq : (L.lattice : Set ℂ)ᶜ.EqOn (deriv f) (deriv fun z ↦ a * z) := by
    intro z hz
    have hHz := hH_const z
    simp only [H, show z ∉ L.lattice from hz, ↓reduceIte] at hHz
    rw [hHz, deriv_const_mul_field, deriv_id'', mul_one]
  have hconn : IsConnected (L.lattice : Set ℂ)ᶜ :=
    L.countable_lattice.isConnected_compl_of_one_lt_rank (by simp)
  obtain ⟨b, hb⟩ := L.isClosed_lattice.isOpen_compl.exists_eq_add_of_deriv_eq
    hconn.isPreconnected (fun z hz ↦ (hf_off_an z hz).differentiableAt.differentiableWithinAt)
    (by fun_prop) hderiv_eq
  -- Passing to `z → 0` along `(L.lattice : Set ℂ)ᶜ` gives `b = 0`.
  have hb0 : b = 0 := by
    have hlim1 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hlimQ : Tendsto Q₀ (𝓝[≠] (0 : ℂ)) (𝓝 (Q₀ 0)) :=
        hQ₀_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hQ₀_zero] at hlimQ
      exact hlimQ.congr' (hf_eq_Q₀.mono fun _ h ↦ h.symm)
    have hlim2 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
      have hlin : Tendsto (fun z : ℂ ↦ a * z + b) (𝓝[≠] (0 : ℂ)) (𝓝 (a * 0 + b)) :=
        ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
          |>.mono_left nhdsWithin_le_nhds
      rw [mul_zero, zero_add] at hlin
      exact hlin.congr' ((L.eventually_notMem_lattice 0).mono fun z hz ↦ (hb hz).symm)
    exact tendsto_nhds_unique hlim2 hlim1
  have hhalf_notMem : (1 : ℂ) / 2 ∉ L.lattice := by
    simpa [L] using L.ω₂_div_two_notMem_lattice
  -- Using `f (z + 1) = f z` at `z = -1/2 ∉ L.lattice` gives `a = 0`.
  have ha0 : a = 0 := by
    have hmem : -((1 : ℂ) / 2) ∉ L.lattice := by
      intro h
      have h' := L.lattice.neg_mem h
      rw [neg_neg] at h'
      exact hhalf_notMem h'
    have heq1 := hf_one_off (-((1 : ℂ) / 2)) hmem
    have hadd : -((1 : ℂ) / 2) + 1 = (1 : ℂ) / 2 := by ring
    rw [hadd] at heq1
    have hv1 : f ((1 : ℂ) / 2) = a * ((1 : ℂ) / 2) + b := hb hhalf_notMem
    have hv2 : f (-((1 : ℂ) / 2)) = a * (-((1 : ℂ) / 2)) + b := hb hmem
    rw [hv1, hv2, hb0] at heq1
    linear_combination heq1
  have hf_zero_on : ∀ z ∉ L.lattice, f z = 0 := by
    intro z hz
    have hv : f z = a * z + b := hb hz
    rw [hv, ha0, hb0, zero_mul, add_zero]
  have hc0 : c = 0 := by
    have hmemτ : (1 : ℂ) / 2 + (τ : ℂ) ∉ L.lattice :=
      fun h ↦ hhalf_notMem ((L.lattice.add_mem_iff_left τ.coe_mem_lattice_periodPair).mp h)
    have hstep := hf_tau_off ((1 : ℂ) / 2) hhalf_notMem
    rw [hf_zero_on _ hmemτ, hf_zero_on _ hhalf_notMem, zero_add] at hstep
    exact hstep.symm
  refine ⟨fun z hz ↦ sub_eq_zero.mp (hf_zero_on z hz), ?_⟩
  linear_combination hc0

/-- **Rolen's logarithmic-derivative identity**: away from the lattice
$\mathbb{Z}\tau + \mathbb{Z}$,
$\frac{\vartheta'(\tau, z)}{\vartheta(\tau, z)} = \zeta_{\Lambda_\tau}(z) - \eta_2(\tau)\,z$, where
$\eta_2(\tau) = \eta(1; \mathbb{Z}\tau + \mathbb{Z})$ is the quasi-period of $1$. -/
theorem deriv_jacobiOddTheta_div_eq_weierstrassZeta_sub (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    deriv (τ.jacobiOddTheta) z / τ.jacobiOddTheta z =
      τ.periodPair.weierstrassZeta z -
        τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z :=
  (rolen_and_legendre_aux τ).1 z hz

/-- **Legendre's quasi-period relation on the upper half-plane**: for every $\tau \in \mathbb{H}$,
$\eta(1; \mathbb{Z}\tau + \mathbb{Z})\,\tau - \eta(\tau; \mathbb{Z}\tau + \mathbb{Z}) = 2\pi i$. -/
theorem legendre_relation (τ : ℍ) :
    τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * (τ : ℂ) -
      τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ = 2 * π * Complex.I :=
  (rolen_and_legendre_aux τ).2

end UpperHalfPlane

namespace PeriodPair

/-- The oriented fundamental-domain area $\mathrm{Im}(\overline{\omega_2}\,\omega_1)$ of a period
pair $L = (\omega_1, \omega_2)$. When $L = (\tau, 1)$ for $\tau \in \mathbb{H}$, this equals
$\mathrm{Im}\,\tau > 0$. -/
def orientedArea (L : PeriodPair) : ℝ :=
  (star L.ω₂ * L.ω₁).im

theorem orientedArea_def (L : PeriodPair) :
    L.orientedArea = (star L.ω₂ * L.ω₁).im :=
  (rfl)

/-- For $\tau \in \mathbb{H}$, the oriented area of $\mathbb{Z}\tau + \mathbb{Z}$ equals
$\mathrm{Im}\,\tau$. -/
@[simp]
theorem orientedArea_periodPair (τ : ℍ) :
    τ.periodPair.orientedArea = τ.im := by
  simp [orientedArea_def]

/-- Positivity of the oriented area is equivalent to positive imaginary part of the period ratio
$\omega_1 / \omega_2$. -/
theorem orientedArea_pos_iff (L : PeriodPair) :
    0 < L.orientedArea ↔ 0 < (L.ω₁ / L.ω₂).im := by
  rw [orientedArea_def]
  have hnorm : 0 < Complex.normSq L.ω₂ := Complex.normSq_pos.mpr L.ω₂_ne_zero
  have hmul : (Complex.normSq L.ω₂ : ℂ) = star L.ω₂ * L.ω₂ := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hdiv : L.ω₁ / L.ω₂ = (star L.ω₂ * L.ω₁) / (Complex.normSq L.ω₂ : ℂ) := by
    rw [hmul]
    field_simp [L.ω₂_ne_zero, show star L.ω₂ ≠ 0 from star_ne_zero.mpr L.ω₂_ne_zero]
  rw [hdiv, Complex.div_ofReal_im, div_pos_iff_of_pos_right hnorm]

/-- Because $\omega_1$ and $\omega_2$ are $\mathbb{R}$-linearly independent, the oriented area of a
period pair is never zero. -/
theorem orientedArea_ne_zero (L : PeriodPair) : L.orientedArea ≠ 0 := by
  rw [orientedArea_def]
  have hmul : (Complex.normSq L.ω₂ : ℂ) = star L.ω₂ * L.ω₂ := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hdiv : (L.ω₁ / L.ω₂).im = (star L.ω₂ * L.ω₁).im / Complex.normSq L.ω₂ := by
    have heq : L.ω₁ / L.ω₂ = (star L.ω₂ * L.ω₁) / (Complex.normSq L.ω₂ : ℂ) := by
      rw [hmul]
      field_simp [L.ω₂_ne_zero, show star L.ω₂ ≠ 0 from star_ne_zero.mpr L.ω₂_ne_zero]
    rw [heq, Complex.div_ofReal_im]
  intro h0
  apply L.im_ω₁_div_ω₂_ne_zero
  rw [hdiv, h0, zero_div]

/-- **Legendre's quasi-period relation** for an arbitrary positively oriented period pair
$L = (\omega_1, \omega_2)$ ($\mathrm{Im}(\overline{\omega_2}\,\omega_1) > 0$):
$\eta(\omega_2)\,\omega_1 - \eta(\omega_1)\,\omega_2 = 2\pi i$. -/
theorem legendre_relation (L : PeriodPair) (hL : 0 < L.orientedArea) :
    L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ * L.ω₁ -
      L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ * L.ω₂ = 2 * π * Complex.I := by
  have hτ : 0 < (L.ω₁ / L.ω₂).im := (L.orientedArea_pos_iff).mp hL
  let τ : ℍ := ⟨L.ω₁ / L.ω₂, hτ⟩
  let u : ℂˣ := Units.mk0 L.ω₂ L.ω₂_ne_zero
  have hu : (u : ℂ) = L.ω₂ := rfl
  have hLP : u • τ.periodPair = L := by
    ext
    · simp [u, τ, mul_div_cancel₀ _ L.ω₂_ne_zero]
    · simp [u]
  have hη₂ : L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ =
      L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
    calc L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩
        = L.weierstrassZeta L.ω₂ := (L.weierstrassZeta_coe _).symm
      _ = (u • τ.periodPair).weierstrassZeta ((u : ℂ) * (1 : ℂ)) := by
          rw [hLP, hu, mul_one]
      _ = L.ω₂⁻¹ * τ.periodPair.weierstrassZeta 1 := by
          rw [weierstrassZeta_smul, hu, div_eq_inv_mul]
      _ = L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
          rw [τ.periodPair.weierstrassZeta_coe ⟨1, τ.one_mem_lattice_periodPair⟩]
  have hη₁ : L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ =
      L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ := by
    calc L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩
        = L.weierstrassZeta L.ω₁ := (L.weierstrassZeta_coe _).symm
      _ = (u • τ.periodPair).weierstrassZeta ((u : ℂ) * (τ : ℂ)) := by
          rw [hLP, hu]; congr 1; simp [τ, mul_div_cancel₀ _ L.ω₂_ne_zero]
      _ = L.ω₂⁻¹ * τ.periodPair.weierstrassZeta τ := by
          rw [weierstrassZeta_smul, hu, div_eq_inv_mul]
      _ = L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ := by
          rw [τ.periodPair.weierstrassZeta_coe ⟨τ, τ.coe_mem_lattice_periodPair⟩]
  have hleg := UpperHalfPlane.legendre_relation τ
  have hω₁ : L.ω₁ = L.ω₂ * (τ : ℂ) := by
    simp [τ, mul_div_cancel₀ _ L.ω₂_ne_zero]
  rw [hη₂, hη₁, hω₁]
  have hω₂ : L.ω₂ ≠ 0 := L.ω₂_ne_zero
  calc L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * (L.ω₂ * (τ : ℂ)) -
        L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ * L.ω₂
      = (L.ω₂⁻¹ * L.ω₂) *
          (τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * (τ : ℂ) -
            τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩) := by ring
    _ = 2 * π * Complex.I := by rw [inv_mul_cancel₀ hω₂, one_mul, hleg]

/-! ### Eisenstein's Non-Holomorphic Completed Weierstrass $\zeta^*$ Function -/

/-- **Eisenstein's completed Weierstrass $\zeta^*$-function** of a period pair $L = (\omega_1,
\omega_2)$:
$\zeta^*_L(z) = \zeta_L(z) - \frac{\eta(\omega_2)}{\omega_2}\,z +
  \frac{2\pi i}{\omega_2}\,\frac{\mathrm{Im}(\overline{\omega_2}\,z)}{\mathrm{Area}(L)}$.
When $L$ is positively oriented ($\mathrm{Im}(\overline{\omega_2}\,\omega_1) > 0$), $\zeta^*_L$ is
strictly $L$-periodic on $\mathbb{C}$. -/
def weierstrassZetaStar (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassZeta z - (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / L.ω₂) * z +
    (2 * π * Complex.I / L.ω₂) * (((star L.ω₂ * z).im : ℂ) / (L.orientedArea : ℂ))

theorem weierstrassZetaStar_def (L : PeriodPair) (z : ℂ) :
    L.weierstrassZetaStar z =
      L.weierstrassZeta z - (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / L.ω₂) * z +
        (2 * π * Complex.I / L.ω₂) * (((star L.ω₂ * z).im : ℂ) / (L.orientedArea : ℂ)) :=
  (rfl)

/-- **Eisenstein's constant $S(L)$** associated with a period pair $L = (\omega_1, \omega_2)$,
governing the linear holomorphic term in the decomposition
$\zeta^*_L(z) = \zeta_L(z) - S(L)\,z - \frac{\pi}{\mathrm{Area}(L)}\,\bar{z}$. -/
def eisensteinS (L : PeriodPair) : ℂ :=
  L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / L.ω₂ -
    π * star L.ω₂ / (L.ω₂ * (L.orientedArea : ℂ))

theorem eisensteinS_def (L : PeriodPair) :
    L.eisensteinS =
      L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / L.ω₂ -
        π * star L.ω₂ / (L.ω₂ * (L.orientedArea : ℂ)) :=
  (rfl)

/-- Decomposition of $\zeta^*_L(z)$ into $\zeta_L(z)$, a $\mathbb{C}$-linear term $-S(L)\,z$, and
an anti-holomorphic term $-\frac{\pi}{\mathrm{Area}(L)}\,\bar{z}$. -/
theorem weierstrassZetaStar_eq_sub_eisensteinS_sub_conj (L : PeriodPair) (z : ℂ) :
    L.weierstrassZetaStar z =
      L.weierstrassZeta z - L.eisensteinS * z - (π / (L.orientedArea : ℂ)) * star z := by
  rw [weierstrassZetaStar_def, eisensteinS]
  have him : ((star L.ω₂ * z).im : ℂ) = (star L.ω₂ * z - L.ω₂ * star z) / (2 * Complex.I) := by
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    apply mul_right_cancel₀ h2I
    rw [div_mul_cancel₀ _ h2I]
    apply Complex.ext
    · simp
    · simp; ring
  have hω₂ : L.ω₂ ≠ 0 := L.ω₂_ne_zero
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hterm : (2 * π * Complex.I / L.ω₂) * (((star L.ω₂ * z).im : ℂ) / (L.orientedArea : ℂ)) =
      (π * star L.ω₂ / (L.ω₂ * (L.orientedArea : ℂ))) * z -
        (π / (L.orientedArea : ℂ)) * star z := by
    rw [him]
    by_cases hA : (L.orientedArea : ℂ) = 0
    · simp [hA]
    · field_simp [hω₂, h2I, hA]
  rw [hterm]
  ring

/-- **Exact lattice periodicity of $\zeta^*_L$**: for any positively oriented period pair $L$ and
any lattice point $l \in L$, $\zeta^*_L(z + l) = \zeta^*_L(z)$. -/
@[simp]
theorem weierstrassZetaStar_add_coe (L : PeriodPair) (hL : 0 < L.orientedArea) (z : ℂ)
    (l : L.lattice) :
    L.weierstrassZetaStar (z + l) = L.weierstrassZetaStar z := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l.property
  have hη : L.quasiPeriod l =
      m * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ +
        n * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ :=
    L.quasiPeriod_eq_intCast_mul_add l hmn
  have him_ω₂ : (star L.ω₂ * L.ω₂).im = 0 := by
    simp
    ring
  have him_shift : (star L.ω₂ * (z + (l : ℂ))).im =
      (star L.ω₂ * z).im + (m : ℝ) * L.orientedArea := by
    rw [← hmn, orientedArea_def]
    have hexp : star L.ω₂ * (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
        star L.ω₂ * z + (m : ℂ) * (star L.ω₂ * L.ω₁) + (n : ℂ) * (star L.ω₂ * L.ω₂) := by ring
    rw [hexp, Complex.add_im, Complex.add_im]
    have hm_im : ((m : ℂ) * (star L.ω₂ * L.ω₁)).im = (m : ℝ) * (star L.ω₂ * L.ω₁).im := by simp
    have hn_im : ((n : ℂ) * (star L.ω₂ * L.ω₂)).im = (n : ℝ) * (star L.ω₂ * L.ω₂).im := by simp
    rw [hm_im, hn_im, him_ω₂, mul_zero, add_zero]
  have hA : (L.orientedArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hω₂ : L.ω₂ ≠ 0 := L.ω₂_ne_zero
  have hleg := L.legendre_relation hL
  rw [weierstrassZetaStar_def, weierstrassZetaStar_def, L.weierstrassZeta_add_coe z l, him_shift]
  have hdiv : ((((star L.ω₂ * z).im + (m : ℝ) * L.orientedArea : ℝ) : ℂ) / (L.orientedArea : ℂ)) =
      ((star L.ω₂ * z).im : ℂ) / (L.orientedArea : ℂ) + (m : ℂ) := by
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hA]
  rw [hdiv, hη, ← hmn]
  field_simp [hω₂, hA]
  linear_combination -(m : ℂ) * (L.orientedArea : ℂ) * hleg

/-- Eisenstein's completed Weierstrass $\zeta^*$-function is odd in $z$:
$\zeta^*_L(-z) = -\zeta^*_L(z)$. -/
@[simp]
theorem weierstrassZetaStar_neg (L : PeriodPair) (z : ℂ) :
    L.weierstrassZetaStar (-z) = -L.weierstrassZetaStar z := by
  rw [weierstrassZetaStar_eq_sub_eisensteinS_sub_conj,
    weierstrassZetaStar_eq_sub_eisensteinS_sub_conj, weierstrassZeta_neg, star_neg]
  ring

/-- At $z = 0$, Eisenstein's completed Weierstrass $\zeta^*$-function takes the value $0$. -/
@[simp]
theorem weierstrassZetaStar_zero (L : PeriodPair) :
    L.weierstrassZetaStar 0 = 0 := by
  simp [weierstrassZetaStar_def]

end PeriodPair

namespace UpperHalfPlane

/-- Simplification of Eisenstein's completed Weierstrass $\zeta^*$-function on the normalized
lattice $\mathbb{Z}\tau + \mathbb{Z}$:
$\zeta^*_{\Lambda_\tau}(z) = \zeta_{\Lambda_\tau}(z) - \eta_2(\tau)\,z
  + \frac{2\pi i\,\mathrm{Im}\,z}{\mathrm{Im}\,\tau}$. -/
@[simp]
theorem weierstrassZetaStar_periodPair (τ : ℍ) (z : ℂ) :
    τ.periodPair.weierstrassZetaStar z =
      τ.periodPair.weierstrassZeta z -
        τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z +
          2 * π * Complex.I * (z.im : ℂ) / (τ.im : ℂ) := by
  rw [PeriodPair.weierstrassZetaStar_def]
  have hq : τ.periodPair.quasiPeriod ⟨τ.periodPair.ω₂, τ.periodPair.ω₂_mem_lattice⟩ =
      τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
    congr 1
    ext
    exact periodPair_ω₂ τ
  rw [hq]
  simp [PeriodPair.orientedArea_periodPair, div_one, mul_div_assoc]

/-- Expression of $\zeta^*_{\Lambda_\tau}(z)$ away from the lattice via the Maass-type raising
operator on the odd Jacobi theta function:
$\zeta^*_{\Lambda_\tau}(z) =
  \frac{\vartheta'(\tau, z) + (2\pi i\,\mathrm{Im}\,z / \mathrm{Im}\,\tau)\,\vartheta(\tau, z)}
    {\vartheta(\tau, z)}$. -/
theorem weierstrassZetaStar_periodPair_eq_raising_div (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    τ.periodPair.weierstrassZetaStar z =
      (deriv (τ.jacobiOddTheta) z +
        2 * π * Complex.I * (z.im : ℂ) / (τ.im : ℂ) * τ.jacobiOddTheta z) /
          τ.jacobiOddTheta z := by
  have hθ : τ.jacobiOddTheta z ≠ 0 := mt (jacobiOddTheta_eq_zero_iff τ z).mp hz
  rw [weierstrassZetaStar_periodPair, add_div, mul_div_cancel_right₀ _ hθ,
    deriv_jacobiOddTheta_div_eq_weierstrassZeta_sub τ hz]

/-- **Weight-$1$ index-$0$ Jacobi modular transformation of $\zeta^*$**: for every
$\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$,
$\tau \in \mathbb{H}$, and $z \in \mathbb{C}$,
$\zeta^*_{\Lambda_{\gamma\tau}}\!\left(\frac{z}{c\tau + d}\right)
  = (c\tau + d)\,\zeta^*_{\Lambda_\tau}(z)$. -/
theorem weierstrassZetaStar_periodPair_smul (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    (γ • τ).periodPair.weierstrassZetaStar (z / denom γ τ) =
      denom γ τ * τ.periodPair.weierstrassZetaStar z := by
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hD_eq : denom γ τ = (c : ℂ) * (τ : ℂ) + (d : ℂ) := ModularGroup.denom_apply γ τ
  have hD : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hD_mem : denom γ τ ∈ τ.periodPair.lattice := by
    rw [hD_eq]
    exact intCast_mul_add_intCast_mem_lattice_periodPair τ c d
  -- Step 1: Modular transformation of `η₂(γ • τ)` via `quasiPeriod_periodPair_smul` + Legendre.
  have hη₂_smul :
      (γ • τ).periodPair.quasiPeriod ⟨1, (γ • τ).one_mem_lattice_periodPair⟩ =
        denom γ τ * ((c : ℂ) * τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ +
          (d : ℂ) * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩) := by
    have hq := quasiPeriod_periodPair_smul γ τ ⟨denom γ τ, hD_mem⟩
    have hlhs : (⟨(denom γ τ) / denom γ τ,
        (div_denom_mem_lattice_periodPair_smul_iff γ τ (denom γ τ)).mpr hD_mem⟩ :
          (γ • τ).periodPair.lattice) = ⟨1, (γ • τ).one_mem_lattice_periodPair⟩ := by
      ext
      exact div_self hD
    have hrhs : τ.periodPair.quasiPeriod ⟨denom γ τ, hD_mem⟩ =
        (c : ℂ) * τ.periodPair.quasiPeriod ⟨τ, τ.coe_mem_lattice_periodPair⟩ +
          (d : ℂ) * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
      have hlin := τ.periodPair.quasiPeriod_eq_intCast_mul_add ⟨denom γ τ, hD_mem⟩ (m := c)
        (n := d) (by simp [hD_eq])
      have h1 : (⟨τ.periodPair.ω₁, τ.periodPair.ω₁_mem_lattice⟩ : τ.periodPair.lattice) =
          ⟨τ, τ.coe_mem_lattice_periodPair⟩ := Subtype.ext (periodPair_ω₁ τ)
      have h2 : (⟨τ.periodPair.ω₂, τ.periodPair.ω₂_mem_lattice⟩ : τ.periodPair.lattice) =
          ⟨1, τ.one_mem_lattice_periodPair⟩ := Subtype.ext (periodPair_ω₂ τ)
      rwa [h1, h2] at hlin
    rw [hlhs, hrhs] at hq
    exact hq
  have hη₂_term :
      (γ • τ).periodPair.quasiPeriod ⟨1, (γ • τ).one_mem_lattice_periodPair⟩ * (z / denom γ τ) =
        denom γ τ * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z -
          2 * π * Complex.I * (c : ℂ) * z := by
    have hleg := legendre_relation τ
    rw [hη₂_smul]
    field_simp [hD]
    rw [hD_eq]
    linear_combination -(c : ℂ) * z * hleg
  -- Step 2: Transformation of the non-holomorphic imaginary-part ratio.
  have him_ratio :
      (((z / denom γ τ).im : ℂ) / ((γ • τ).im : ℂ)) =
        denom γ τ * ((z.im : ℂ) / (τ.im : ℂ)) - (c : ℂ) * z := by
    have hnsq_pos : 0 < Complex.normSq (denom γ τ) := Complex.normSq_pos.mpr hD
    have hnsq : (Complex.normSq (denom γ τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_pos.ne'
    have hτ_im : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
    have hdiv_im : (z / denom γ τ).im = (z * star (denom γ τ)).im / Complex.normSq (denom γ τ) := by
      simp only [Complex.div_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiv_im, ModularGroup.im_smul_eq_div_normSq]
    push_cast
    rw [div_div_div_cancel_right₀ hnsq]
    have halg : ((z * star (denom γ τ)).im : ℂ) =
        denom γ τ * (z.im : ℂ) - (c : ℂ) * z * (τ.im : ℂ) := by
      rw [hD_eq]
      apply Complex.ext <;> simp [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] <;> ring
    rw [halg]
    field_simp [hτ_im]
  -- Step 3: Combine holomorphic `ζ`, quasi-periodic `η₂`, and non-holomorphic `Im z / Im τ` parts.
  rw [weierstrassZetaStar_periodPair, weierstrassZetaStar_periodPair,
    weierstrassZeta_periodPair_smul, hη₂_term, mul_div_assoc (2 * π * Complex.I), him_ratio]
  ring

end UpperHalfPlane

/-! ### Laurent Expansions and Simple-Pole Order of $\zeta$ and $\zeta^*$ -/

namespace PeriodPair

/-- Every period pair $L$ admits a positive lower bound $r > 0$ on the norms of nonzero lattice
elements. -/
theorem exists_pos_norm_le_of_ne_zero (L : PeriodPair) :
    ∃ r > 0, ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  refine ⟨r, hr_pos, fun l hl ↦ not_lt.mp fun hlt ↦ ?_⟩
  have hmem : (l : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa using hlt
  exact hball hmem ⟨l.property, hl⟩

private lemma analyticAt_weierstrassZeta_except_zero_zero (L : PeriodPair) :
    AnalyticAt ℂ
      (fun w ↦ ∑' l : L.lattice,
        if (l : ℂ) = 0 then (0 : ℂ) else 1 / (w - l) + 1 / l + w / l ^ 2) 0 :=
  ((UpperHalfPlane.differentiableOn_weierstrassZeta_except_zero L).analyticOnNhd
    L.isOpen_compl_lattice_sdiff) 0 (by simp)

/-- **Laurent expansion of the Weierstrass $\zeta$-function** on any open disk $\lvert z \rvert < r$
avoiding nonzero lattice points:
$\zeta_L(z) - \frac{1}{z} = -\sum_{n = 0}^{\infty} G_{2n + 4}(L)\,z^{2n + 3}$.
(At $z = 0$, both $\zeta_L(0) - 1/0$ and the series evaluate to $0$.) -/
theorem hasSum_weierstrassZeta_sub_inv (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ -(L.G (2 * n + 4) * z ^ (2 * n + 3)))
      (L.weierstrassZeta z - 1 / z) := by
  let F : ℕ → L.lattice → ℂ := fun k l ↦
    if (l : ℂ) = 0 then 0 else -(z ^ (k + 2) / (l : ℂ) ^ (k + 3))
  have hl_hasSum : ∀ l : L.lattice,
      HasSum (fun k : ℕ ↦ F k l)
        (if (l : ℂ) = 0 then 0 else 1 / (z - l) + 1 / l + z / l ^ 2) := by
    intro l
    by_cases hl0 : (l : ℂ) = 0
    · simp [F, hl0]
    · simp only [F, hl0, ↓reduceIte]
      have hrl : r ≤ ‖(l : ℂ)‖ := hr l hl0
      have hlt : ‖z / (l : ℂ)‖ < 1 := by
        rw [norm_div]
        exact (div_lt_one (lt_of_lt_of_le hr0 hrl)).mpr (lt_of_lt_of_le hz hrl)
      have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left (-(z ^ 2 / (l : ℂ) ^ 3))
      have hlim : -(z ^ 2 / (l : ℂ) ^ 3) * (1 - z / (l : ℂ))⁻¹ =
          1 / (z - l) + 1 / l + z / l ^ 2 := by
        have hsub2 : z - (l : ℂ) ≠ 0 := fun h ↦ by
          rw [sub_eq_zero.mp h] at hz
          exact not_lt_of_ge hrl hz
        have hsub3 : (l : ℂ) - z ≠ 0 := fun h ↦ hsub2 (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
        have h1 : (1 : ℂ) - z / (l : ℂ) = ((l : ℂ) - z) / (l : ℂ) := by
          field_simp [hl0]
        rw [h1, inv_div]
        field_simp [hl0, hsub2, hsub3]
        ring
      rw [hlim] at hgeom
      refine hgeom.congr_fun fun k ↦ ?_
      rw [div_pow, pow_add z k 2, pow_add (l : ℂ) k 3]
      field_simp [hl0]
  have hF_summable : Summable (Function.uncurry F) := by
    set ρ : ℝ := ‖z‖ / r
    have hρ_nonneg : 0 ≤ ρ := div_nonneg (norm_nonneg z) hr0.le
    have hρ_lt : ρ < 1 := (div_lt_one hr0).mpr hz
    have h1 : Summable (fun k : ℕ ↦ ρ ^ k) := summable_geometric_of_lt_one hρ_nonneg hρ_lt
    have h2 : Summable (fun l : L.lattice ↦ ‖z‖ ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
      (ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)).mul_left _
    refine (h1.mul_of_nonneg h2 (fun _ ↦ pow_nonneg hρ_nonneg _)
      (fun l ↦ mul_nonneg (pow_nonneg (norm_nonneg z) 2)
        (Real.rpow_nonneg (norm_nonneg _) _))).of_norm_bounded fun p ↦ ?_
    rcases p with ⟨k, l⟩
    dsimp [Function.uncurry, F]
    split_ifs with hl0
    · rw [norm_zero]
      exact mul_nonneg (pow_nonneg hρ_nonneg k)
        (mul_nonneg (pow_nonneg (norm_nonneg z) 2) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hrl : r ≤ ‖(l : ℂ)‖ := hr l hl0
      have hl_pos : 0 < ‖(l : ℂ)‖ := lt_of_lt_of_le hr0 hrl
      rw [norm_neg, norm_div, norm_pow, norm_pow]
      have hpow_k : ‖z‖ ^ (k + 2) / ‖(l : ℂ)‖ ^ (k + 3) =
          (‖z‖ / ‖(l : ℂ)‖) ^ k * (‖z‖ ^ 2 * (‖(l : ℂ)‖ ^ 3)⁻¹) := by
        rw [div_pow, pow_add ‖z‖ k 2, pow_add ‖(l : ℂ)‖ k 3]
        field_simp [hl_pos.ne']
      have hrpow3 : (‖(l : ℂ)‖ ^ 3)⁻¹ = ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
      rw [hpow_k, hrpow3]
      have hle1 : (‖z‖ / ‖(l : ℂ)‖) ^ k ≤ ρ ^ k :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hl_pos.le)
          (div_le_div_of_nonneg_left (norm_nonneg z) hr0 hrl) k
      exact mul_le_mul_of_nonneg_right hle1
        (mul_nonneg (pow_nonneg (norm_nonneg z) 2) (Real.rpow_nonneg (norm_nonneg _) _))
  have hk_eq : ∀ k : ℕ, (∑' l : L.lattice, F k l) = -(L.G (k + 3) * z ^ (k + 2)) := by
    intro k
    have hG : (∑' l : L.lattice, ((l : ℂ) ^ (k + 3))⁻¹) = L.G (k + 3) := by
      have hs := (L.hasSum_sumInvPow 0 (r := k + 3) (by omega)).tsum_eq
      simpa only [sub_zero, L.sumInvPow_zero] using hs
    have hcongr : (fun l : L.lattice ↦ F k l) =
        fun l : L.lattice ↦ -(((l : ℂ) ^ (k + 3))⁻¹ * z ^ (k + 2)) := by
      ext l
      by_cases hl0 : (l : ℂ) = 0
      · simp [F, hl0, zero_pow (by positivity : k + 3 ≠ 0)]
      · simp only [F, hl0, ↓reduceIte, div_eq_inv_mul]
    rw [hcongr, tsum_neg, tsum_mul_right, hG]
  have hsum_all : HasSum (fun k : ℕ ↦ -(L.G (k + 3) * z ^ (k + 2)))
      (L.weierstrassZeta z - 1 / z) := by
    have hprod : HasSum (fun k : ℕ ↦ ∑' l : L.lattice, F k l)
        (∑' l : L.lattice,
          if (l : ℂ) = 0 then (0 : ℂ) else 1 / (z - l) + 1 / l + z / l ^ 2) := by
      have hcomm := hF_summable.tsum_comm
      have h1 : Summable fun k : ℕ ↦ ∑' l : L.lattice, F k l := hF_summable.prod
      refine h1.hasSum_iff.mpr ?_
      rw [← hcomm]
      exact tsum_congr fun l ↦ (hl_hasSum l).tsum_eq
    simpa only [hk_eq, ← UpperHalfPlane.weierstrassZeta_except_zero_eq L z] using hprod
  let g_seq : ℕ → ℂ := fun k ↦ -(L.G (k + 3) * z ^ (k + 2))
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have hg_even : ∀ k ∉ Set.range (fun n : ℕ ↦ 2 * n + 1), g_seq k = 0 := by
    intro k hk
    have hodd3 : Odd (k + 3) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m + 1, by ring⟩
      · exact False.elim (hk ⟨m, rfl⟩)
    simp [g_seq, L.G_eq_zero_of_odd (k + 3) hodd3]
  refine (hinj.hasSum_iff hg_even).mpr hsum_all |>.congr_fun fun n ↦ ?_
  dsimp [g_seq, Function.comp_def]

/-- **Laurent expansion of Eisenstein's completed Weierstrass $\zeta^*$-function** on any open disk
$\lvert z \rvert < r$ avoiding nonzero lattice points:
$\zeta^*_L(z) - \left(\frac{1}{z} - S(L)\,z - \frac{\pi}{\mathrm{Area}(L)}\,\bar{z}\right)
  = -\sum_{n = 0}^{\infty} G_{2n + 4}(L)\,z^{2n + 3}$. -/
theorem hasSum_weierstrassZetaStar_sub_inv (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ -(L.G (2 * n + 4) * z ^ (2 * n + 3)))
      (L.weierstrassZetaStar z -
        (1 / z - L.eisensteinS * z - (π / (L.orientedArea : ℂ)) * star z)) := by
  have heq : L.weierstrassZetaStar z -
      (1 / z - L.eisensteinS * z - (π / (L.orientedArea : ℂ)) * star z) =
        L.weierstrassZeta z - 1 / z := by
    rw [L.weierstrassZetaStar_eq_sub_eisensteinS_sub_conj]
    ring
  rw [heq]
  exact L.hasSum_weierstrassZeta_sub_inv hr0 hr hz

/-- Away from the period lattice $L$, the Weierstrass $\zeta$-function is complex analytic. -/
theorem analyticAt_weierstrassZeta_of_notMem_lattice (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) : AnalyticAt ℂ L.weierstrassZeta z :=
  (L.differentiableOn_weierstrassZeta.analyticOnNhd L.isClosed_lattice.isOpen_compl) z hz

/-- The Weierstrass $\zeta$-function is meromorphic at every point $z \in \mathbb{C}$. -/
@[fun_prop]
theorem meromorphicAt_weierstrassZeta (L : PeriodPair) (z : ℂ) :
    MeromorphicAt L.weierstrassZeta z :=
  L.meromorphic_weierstrassZeta z

/-- At every lattice point $\omega \in L$, the Weierstrass $\zeta$-function has a simple pole
(`meromorphicOrderAt L.weierstrassZeta ω = -1`). -/
theorem meromorphicOrderAt_weierstrassZeta_of_mem_lattice (L : PeriodPair) {ω : ℂ}
    (hω : ω ∈ L.lattice) :
    meromorphicOrderAt L.weierstrassZeta ω = -1 := by
  let B : ℂ → ℂ := fun w ↦
    ∑' l : L.lattice, if (l : ℂ) = 0 then (0 : ℂ) else 1 / (w - l) + 1 / l + w / l ^ 2
  let g : ℂ → ℂ := fun z ↦ 1 + (z - ω) * (B (z - ω) + L.quasiPeriod ⟨ω, hω⟩)
  have hg_an : AnalyticAt ℂ g ω := by
    have hcomp : AnalyticAt ℂ (fun z ↦ B (z - ω)) ω :=
      (L.analyticAt_weierstrassZeta_except_zero_zero).comp_of_eq
        (analyticAt_id.sub analyticAt_const) (sub_self ω)
    exact analyticAt_const.add
      ((analyticAt_id.sub analyticAt_const).mul (hcomp.add analyticAt_const))
  have hg_ne : g ω ≠ 0 := by simp [g]
  trans ↑(-1 : ℤ)
  · rw [meromorphicOrderAt_eq_int_iff (L.meromorphicAt_weierstrassZeta ω)]
    refine ⟨g, hg_an, hg_ne, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzω : z - ω ≠ 0 := sub_ne_zero.mpr hz
    have hBeq : B (z - ω) = L.weierstrassZeta (z - ω) - 1 / (z - ω) :=
      (UpperHalfPlane.weierstrassZeta_except_zero_eq L (z - ω)).symm
    have hshift : L.weierstrassZeta z = L.weierstrassZeta (z - ω) + L.quasiPeriod ⟨ω, hω⟩ :=
      eq_add_of_sub_eq (L.weierstrassZeta_sub_coe z ⟨ω, hω⟩).symm
    simp only [g, smul_eq_mul, zpow_neg_one, hBeq, hshift]
    field_simp [hzω]
    ring
  · simp

end PeriodPair

/-! ### Concrete Non-Vacuity Witnesses at $\tau = i$ -/

namespace UpperHalfPlane

/-- At the Gaussian point $\tau = i \in \mathbb{H}$, the oriented area of $\mathbb{Z}i + \mathbb{Z}$
is $1$. -/
theorem orientedArea_I_periodPair :
    UpperHalfPlane.I.periodPair.orientedArea = 1 := by
  simp

/-- Concrete specialization of Legendre's relation to the Gaussian lattice
$\mathbb{Z}i + \mathbb{Z}$. -/
theorem legendre_relation_I :
    UpperHalfPlane.I.periodPair.quasiPeriod ⟨1, UpperHalfPlane.I.one_mem_lattice_periodPair⟩ *
        Complex.I -
      UpperHalfPlane.I.periodPair.quasiPeriod
        ⟨Complex.I, UpperHalfPlane.I.coe_mem_lattice_periodPair⟩ = 2 * π * Complex.I := by
  simpa using legendre_relation UpperHalfPlane.I

/-- Non-vacuity witness: on the Gaussian lattice $\mathbb{Z}i + \mathbb{Z}$, $\zeta$ has a simple
pole at $0$ and $\zeta^*$ is strictly periodic under shifts by $1$ and $i$. -/
theorem meromorphicOrderAt_weierstrassZeta_I_zero_and_periodic :
    meromorphicOrderAt UpperHalfPlane.I.periodPair.weierstrassZeta 0 = -1 ∧
      (∀ z : ℂ, UpperHalfPlane.I.periodPair.weierstrassZetaStar (z + 1) =
        UpperHalfPlane.I.periodPair.weierstrassZetaStar z) ∧
      (∀ z : ℂ, UpperHalfPlane.I.periodPair.weierstrassZetaStar (z + Complex.I) =
        UpperHalfPlane.I.periodPair.weierstrassZetaStar z) := by
  have hpos : 0 < UpperHalfPlane.I.periodPair.orientedArea := by simp
  refine ⟨UpperHalfPlane.I.periodPair.meromorphicOrderAt_weierstrassZeta_of_mem_lattice
    UpperHalfPlane.I.periodPair.lattice.zero_mem, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact UpperHalfPlane.I.periodPair.weierstrassZetaStar_add_coe hpos z
      ⟨1, UpperHalfPlane.I.one_mem_lattice_periodPair⟩
  · simpa using UpperHalfPlane.I.periodPair.weierstrassZetaStar_add_coe hpos z
      ⟨UpperHalfPlane.I, UpperHalfPlane.I.coe_mem_lattice_periodPair⟩

end UpperHalfPlane

end
