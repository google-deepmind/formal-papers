module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic

/-!
# Real-Invariant and Equianharmonic Weierstrass Elliptic Functions

When a complex period lattice `Λ = ℤ ω₁ + ℤ ω₂` has real invariants `g₂, g₃ ∈ ℝ` with nonzero
discriminant `g₂³ - 27 g₃² ≠ 0`, complex conjugation maps `Λ` onto a period lattice with the same
invariants, so `Λ̄ = Λ` by invariant classification (`PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq`).
Consequently, `℘[L](z̄) = ℘[L](z)̄` and `℘'[L](z̄) = ℘'[L](z)̄`, so both `℘[L]` and `℘'[L]` take
purely real values along the real axis away from the real pole set `Λ ∩ ℝ`.

Furthermore, because `g₂` and `g₃` determine `Λ` uniquely, the real restriction `℘(x; g₂, g₃)` and
its real pole set `Λ ∩ ℝ` depend only on `(g₂, g₃)` and not on the choice of complex period basis.

This module develops:
1. conjugation transport of `℘'` (`PeriodPair.derivWeierstrassP_star`), lattice self-conjugacy
   under real invariants over `star L` (`TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair`),
   and reality of `℘[L]` and `℘'[L]` on `ℝ`;
2. the canonical invariant-indexed real Weierstrass function `Real.weierstrassP x g₂ g₃` and real
   pole set `Real.weierstrassPoleSet g₂ g₃`, together with basis/choice-independence bridges to
   every complex period pair `L` realizing `(g₂, g₃)`;
3. parity, real-periodicity, scaling homogeneity, closedness/countability/nowhere-density of the
   real pole set, real-analytic smoothness (`ContDiffAt ℝ ⊤`, `ContDiffOn ℝ ⊤`, `AnalyticAt ℝ`),
   the real addition theorem, and the first-, second-, and third-order Weierstrass differential
   equations on `ℝ` (including equianharmonic `g₂ = 0` specializations);
4. the concrete equianharmonic witness built from the Eisenstein lattice
   `UpperHalfPlane.ρ.periodPair`, establishing `g₂ = 0`, `Im g₃ = 0`, `Real.equianharmonicG3 ≠ 0`,
   exact real pole set `ℤ`, and non-constant behavior at the real half-period `1 / 2`.

## Main declarations

* `PeriodPair.derivWeierstrassP_star`, `PeriodPair.lattice_star_eq_iff`,
  `PeriodPair.lattice_star_eq_of_im_eq_zero`,
  `PeriodPair.conj_weierstrassP_eq`, `PeriodPair.conj_derivWeierstrassP_eq`,
  `PeriodPair.im_weierstrassP_ofReal_eq_zero`, `PeriodPair.ofReal_re_weierstrassP_ofReal`,
  `PeriodPair.im_derivWeierstrassP_ofReal_eq_zero`,
  `PeriodPair.ofReal_re_derivWeierstrassP_ofReal`: conjugation symmetry of `℘'`, Schwarz reflection,
  and real-axis reality of `℘[L]` and `℘'[L]` when `Im g₂ = Im g₃ = 0`.
* `Real.weierstrassP`, `Real.weierstrassPoleSet`, `Real.weierstrassP_def`,
  `Real.weierstrassPoleSet_def`, `Real.mem_weierstrassPoleSet_iff_of_invariants`,
  `Real.weierstrassP_eq_re_of_invariants`, `Real.ofReal_weierstrassP_eq_of_invariants`:
  invariant-indexed real Weierstrass function, real pole set, and basis-independence bridges.
* `Real.weierstrassP_neg`, `Real.weierstrassP_add_of_mem_weierstrassPoleSet`,
  `Real.weierstrassP_mul_left`, `Real.isClosed_weierstrassPoleSet`,
  `Real.isOpen_compl_weierstrassPoleSet`, `Real.countable_weierstrassPoleSet`,
  `Real.exists_notMem_weierstrassPoleSet_in_Ioo`: symmetry, periodicity, homogeneity, and pole-set
  topology.
* `Real.contDiffAt_weierstrassP`, `Real.contDiffOn_weierstrassP`, `Real.analyticAt_weierstrassP`,
  `Real.ofReal_deriv_weierstrassP_eq_of_invariants`, `Real.deriv_weierstrassP_sq`,
  `Real.hasDerivAt_deriv_weierstrassP`, `Real.iteratedDeriv_two_weierstrassP`,
  `Real.hasDerivAt_iteratedDeriv_two_weierstrassP`, `Real.iteratedDeriv_three_weierstrassP`,
  `Real.iteratedDeriv_two_weierstrassP_zero_left`, `Real.weierstrassP_add`: smoothness, ODEs, and
  addition law on `(Real.weierstrassPoleSet g₂ g₃)ᶜ`.
* `UpperHalfPlane.g₂_periodPair_ρ`, `UpperHalfPlane.im_g₃_periodPair_ρ`, `Real.equianharmonicG3`,
  `Real.equianharmonicG3_ne_zero`, `Real.weierstrassPoleSet_equianharmonic`,
  `Real.one_half_notMem_weierstrassPoleSet_equianharmonic`,
  `Real.deriv_weierstrassP_equianharmonic_one_half`,
  `Real.weierstrassP_equianharmonic_one_half_ne_zero`: concrete equianharmonic real witness.

## References

* Sirendaoreji, *Exponential--Weierstrass type, exponential--Jacobi type and solitary type
  solutions to some conformable fractional equations*, arXiv:2011.05635 (2020) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open Complex Filter Topology
open scoped PeriodPair

/-! ### Conjugate period pairs and Schwarz reflection -/

namespace PeriodPair

/-- Conjugation symmetry of `℘'`: `℘'[star L](z̄) = ℘'[L](z)̄`. -/
@[simp]
theorem derivWeierstrassP_star (L : PeriodPair) (z : ℂ) :
    ℘'[star L] (starRingEnd ℂ z) = starRingEnd ℂ (℘'[L] z) := by
  rw [derivWeierstrassP, derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← L.latticeStarEquiv.tsum_eq]
  congr 1
  refine tsum_congr fun l ↦ ?_
  simp [map_ofNat]

/-- A period lattice is invariant under complex conjugation if and only if both `g₂` and `g₃` are
real (`Im g₂ = 0` and `Im g₃ = 0`). -/
theorem lattice_star_eq_iff {L : PeriodPair} :
    (star L).lattice = L.lattice ↔ L.g₂.im = 0 ∧ L.g₃.im = 0 := by
  rw [lattice_eq_iff_g₂_eq_and_g₃_eq, g₂_star, g₃_star, Complex.conj_eq_iff_im,
    Complex.conj_eq_iff_im]

/-- When `g₂` and `g₃` have zero imaginary part, the period lattice is invariant under complex
conjugation: `(star L).lattice = L.lattice`. -/
theorem lattice_star_eq_of_im_eq_zero {L : PeriodPair} (h₂ : L.g₂.im = 0) (h₃ : L.g₃.im = 0) :
    (star L).lattice = L.lattice :=
  L.lattice_star_eq_iff.mpr ⟨h₂, h₃⟩

/-- Schwarz reflection for `℘[L]` when `g₂, g₃ ∈ ℝ`: `℘[L](z)̄ = ℘[L](z̄)`. -/
theorem conj_weierstrassP_eq {L : PeriodPair} (h₂ : L.g₂.im = 0) (h₃ : L.g₃.im = 0) (z : ℂ) :
    starRingEnd ℂ (℘[L] z) = ℘[L] (starRingEnd ℂ z) := by
  have hlat := L.lattice_star_eq_of_im_eq_zero h₂ h₃
  rw [← L.weierstrassP_star z, weierstrassP_eq_of_lattice_eq hlat]

/-- Schwarz reflection for `℘'[L]` when `g₂, g₃ ∈ ℝ`: `℘'[L](z)̄ = ℘'[L](z̄)`. -/
theorem conj_derivWeierstrassP_eq {L : PeriodPair} (h₂ : L.g₂.im = 0) (h₃ : L.g₃.im = 0)
    (z : ℂ) : starRingEnd ℂ (℘'[L] z) = ℘'[L] (starRingEnd ℂ z) := by
  have hlat := L.lattice_star_eq_of_im_eq_zero h₂ h₃
  rw [← L.derivWeierstrassP_star z, derivWeierstrassP_eq_of_lattice_eq hlat]

/-- When `g₂` and `g₃` are real, `℘[L](x)` has zero imaginary part for every `x : ℝ`. -/
theorem im_weierstrassP_ofReal_eq_zero {L : PeriodPair} (h₂ : L.g₂.im = 0) (h₃ : L.g₃.im = 0)
    (x : ℝ) : (℘[L] (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, L.conj_weierstrassP_eq h₂ h₃, Complex.conj_ofReal]

/-- When `g₂` and `g₃` are real, `℘[L](x)` equals the complex cast of its real part for every
`x : ℝ`. -/
theorem ofReal_re_weierstrassP_ofReal {L : PeriodPair} (h₂ : L.g₂.im = 0) (h₃ : L.g₃.im = 0)
    (x : ℝ) : ((℘[L] (x : ℂ)).re : ℂ) = ℘[L] (x : ℂ) :=
  Complex.ext (by simp) (by simp [L.im_weierstrassP_ofReal_eq_zero h₂ h₃])

/-- When `g₂` and `g₃` are real, `℘'[L](x)` has zero imaginary part for every `x : ℝ`. -/
theorem im_derivWeierstrassP_ofReal_eq_zero {L : PeriodPair} (h₂ : L.g₂.im = 0)
    (h₃ : L.g₃.im = 0) (x : ℝ) : (℘'[L] (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, L.conj_derivWeierstrassP_eq h₂ h₃, Complex.conj_ofReal]

/-- When `g₂` and `g₃` are real, `℘'[L](x)` equals the complex cast of its real part for every
`x : ℝ`. -/
theorem ofReal_re_derivWeierstrassP_ofReal {L : PeriodPair} (h₂ : L.g₂.im = 0)
    (h₃ : L.g₃.im = 0) (x : ℝ) : ((℘'[L] (x : ℂ)).re : ℂ) = ℘'[L] (x : ℂ) :=
  Complex.ext (by simp) (by simp [L.im_derivWeierstrassP_ofReal_eq_zero h₂ h₃])

end PeriodPair

/-! ### Canonical invariant-indexed real Weierstrass function -/

namespace Real

/-- Nonvanishing of the Weierstrass cubic discriminant `g₂³ - 27 g₃²` is preserved under casting
`ℝ → ℂ`. -/
private lemma ofReal_weierstrassDiscriminant_ne_zero_iff {g₂ g₃ : ℝ} :
    (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 ↔ g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by
  norm_cast

/-- The canonical real Weierstrass elliptic function `℘(x; g₂, g₃)` indexed directly by real
invariants `(g₂, g₃)`. When `g₂³ - 27 g₃² ≠ 0`, it evaluates `Re ℘[L](x)` for a complex period
pair `L` realizing `(g₂, g₃)` (independent of the choice of `L` and equal to `℘[L](x)` on `ℝ`);
on the singular locus `g₂³ - 27 g₃² = 0` it defaults to `0`. -/
def weierstrassP (x g₂ g₃ : ℝ) : ℝ :=
  if h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 then
    (℘[(PeriodPair.exists_g₂_g₃_eq h).choose] (x : ℂ)).re
  else 0

/-- The real pole set `{x ∈ ℝ | (x : ℂ) ∈ Λ}` of `Real.weierstrassP · g₂ g₃` when
`g₂³ - 27 g₃² ≠ 0`, and `∅` on the singular locus `g₂³ - 27 g₃² = 0`. -/
def weierstrassPoleSet (g₂ g₃ : ℝ) : Set ℝ :=
  if h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 then
    {x : ℝ | (x : ℂ) ∈ (PeriodPair.exists_g₂_g₃_eq h).choose.lattice}
  else ∅

/-- Definitional unfolding of `Real.weierstrassP`. -/
lemma weierstrassP_def (x g₂ g₃ : ℝ) :
    Real.weierstrassP x g₂ g₃ =
      if h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 then
        (℘[(PeriodPair.exists_g₂_g₃_eq h).choose] (x : ℂ)).re
      else 0 := by
  rfl

/-- Definitional unfolding of `Real.weierstrassPoleSet`. -/
lemma weierstrassPoleSet_def (g₂ g₃ : ℝ) :
    Real.weierstrassPoleSet g₂ g₃ =
      if h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 then
        {x : ℝ | (x : ℂ) ∈ (PeriodPair.exists_g₂_g₃_eq h).choose.lattice}
      else ∅ := by
  rfl

/-- On the singular locus `g₂³ - 27 g₃² = 0`, `Real.weierstrassP` takes the default value `0`. -/
lemma weierstrassP_of_discriminant_eq_zero {g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 = 0) (x : ℝ) :
    Real.weierstrassP x g₂ g₃ = 0 := by
  have hΔ' : ¬ ((g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0) := by
    rwa [ofReal_weierstrassDiscriminant_ne_zero_iff, not_not]
  simp [weierstrassP_def, hΔ']

/-- On the singular locus `g₂³ - 27 g₃² = 0`, `Real.weierstrassPoleSet` is empty. -/
lemma weierstrassPoleSet_of_discriminant_eq_zero {g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 = 0) :
    Real.weierstrassPoleSet g₂ g₃ = ∅ := by
  have hΔ' : ¬ ((g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0) := by
    rwa [ofReal_weierstrassDiscriminant_ne_zero_iff, not_not]
  simp [weierstrassPoleSet_def, hΔ']

/-- Every complex period pair `L` realizing real invariants `(g₂, g₃)` automatically has nonzero
real discriminant `g₂³ - 27 g₃² ≠ 0`. -/
theorem discriminant_ne_zero_of_invariants {L : PeriodPair} {g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ)) :
    g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by
  rw [← ofReal_weierstrassDiscriminant_ne_zero_iff, ← hg₂, ← hg₃, ← L.weierstrassCurve_Δ]
  exact L.weierstrassCurve_Δ_ne_zero

/-- For any `(g₂, g₃) ∈ ℝ²` with `g₂³ - 27 g₃² ≠ 0`, there exists a complex period pair realizing
`(g₂, g₃)`. -/
theorem exists_periodPair_of_discriminant_ne_zero {g₂ g₃ : ℝ}
    (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = (g₂ : ℂ) ∧ L.g₃ = (g₃ : ℂ) :=
  PeriodPair.exists_g₂_g₃_eq (ofReal_weierstrassDiscriminant_ne_zero_iff.mpr hΔ)

private lemma choose_lattice_eq_of_invariants {L : PeriodPair} {g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ))
    (h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0) :
    (PeriodPair.exists_g₂_g₃_eq h).choose.lattice = L.lattice := by
  obtain ⟨h₂, h₃⟩ := (PeriodPair.exists_g₂_g₃_eq h).choose_spec
  exact PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mpr ⟨h₂.trans hg₂.symm, h₃.trans hg₃.symm⟩

/-- **Basis/choice independence of the real pole set**: for every complex period pair `L` with
invariants `(g₂, g₃)`, `Real.weierstrassPoleSet g₂ g₃` is `{x : ℝ | (x : ℂ) ∈ L.lattice}`. -/
theorem weierstrassPoleSet_eq_of_invariants {L : PeriodPair} {g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ)) :
    Real.weierstrassPoleSet g₂ g₃ = {x : ℝ | (x : ℂ) ∈ L.lattice} := by
  have h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 :=
    ofReal_weierstrassDiscriminant_ne_zero_iff.mpr (discriminant_ne_zero_of_invariants hg₂ hg₃)
  rw [weierstrassPoleSet_def, dite_eq_left_of_eq_true (eq_true h),
    choose_lattice_eq_of_invariants hg₂ hg₃ h]

/-- **Basis/choice independence of pole membership**: for every complex period pair `L` with
invariants `(g₂, g₃)`, `x ∈ Real.weierstrassPoleSet g₂ g₃ ↔ (x : ℂ) ∈ L.lattice`. -/
theorem mem_weierstrassPoleSet_iff_of_invariants {L : PeriodPair} {g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ)) {x : ℝ} :
    x ∈ Real.weierstrassPoleSet g₂ g₃ ↔ (x : ℂ) ∈ L.lattice := by
  rw [weierstrassPoleSet_eq_of_invariants hg₂ hg₃]
  rfl

/-- **Basis/choice independence of `Real.weierstrassP` (real part form)**: for every complex
period pair `L` with invariants `(g₂, g₃)`, `Real.weierstrassP x g₂ g₃ = (℘[L] (x : ℂ)).re`. -/
theorem weierstrassP_eq_re_of_invariants {L : PeriodPair} {g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ)) (x : ℝ) :
    Real.weierstrassP x g₂ g₃ = (℘[L] (x : ℂ)).re := by
  have h : (g₂ : ℂ) ^ 3 - 27 * (g₃ : ℂ) ^ 2 ≠ 0 :=
    ofReal_weierstrassDiscriminant_ne_zero_iff.mpr (discriminant_ne_zero_of_invariants hg₂ hg₃)
  rw [weierstrassP_def, dite_eq_left_of_eq_true (eq_true h),
    PeriodPair.weierstrassP_eq_of_lattice_eq (choose_lattice_eq_of_invariants hg₂ hg₃ h)]

/-- **Basis/choice independence of `Real.weierstrassP` (complex cast form)**: for every complex
period pair `L` with invariants `(g₂, g₃)`, `(Real.weierstrassP x g₂ g₃ : ℂ) = ℘[L] (x : ℂ)`. -/
theorem ofReal_weierstrassP_eq_of_invariants {L : PeriodPair} {g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ)) (x : ℝ) :
    (Real.weierstrassP x g₂ g₃ : ℂ) = ℘[L] (x : ℂ) := by
  rw [weierstrassP_eq_re_of_invariants hg₂ hg₃]
  exact L.ofReal_re_weierstrassP_ofReal (by simp [hg₂]) (by simp [hg₃]) x

/-! ### Symmetry, periodicity, homogeneity, and pole-set topology -/

@[simp]
theorem weierstrassP_zero_left (g₂ g₃ : ℝ) : Real.weierstrassP 0 g₂ g₃ = 0 := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    simp [weierstrassP_eq_re_of_invariants hg₂ hg₃]
  · push Not at hΔ
    exact weierstrassP_of_discriminant_eq_zero hΔ 0

/-- At any pole `x ∈ Real.weierstrassPoleSet g₂ g₃`, `Real.weierstrassP` takes the value `0`. -/
theorem weierstrassP_of_mem_weierstrassPoleSet {x g₂ g₃ : ℝ}
    (hx : x ∈ Real.weierstrassPoleSet g₂ g₃) : Real.weierstrassP x g₂ g₃ = 0 := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    have hxL : (x : ℂ) ∈ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).mp hx
    rw [weierstrassP_eq_re_of_invariants hg₂ hg₃, L.weierstrassP_coe ⟨(x : ℂ), hxL⟩,
      Complex.zero_re]
  · push Not at hΔ
    exact weierstrassP_of_discriminant_eq_zero hΔ x

/-- `Real.weierstrassP` is an even function of `x` for all `(g₂, g₃)`. -/
@[simp]
theorem weierstrassP_neg (x g₂ g₃ : ℝ) :
    Real.weierstrassP (-x) g₂ g₃ = Real.weierstrassP x g₂ g₃ := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    rw [weierstrassP_eq_re_of_invariants hg₂ hg₃, weierstrassP_eq_re_of_invariants hg₂ hg₃,
      Complex.ofReal_neg, L.weierstrassP_neg]
  · push Not at hΔ
    simp [weierstrassP_of_discriminant_eq_zero hΔ]

/-- `Real.weierstrassPoleSet` is symmetric under negation. -/
@[simp]
theorem neg_mem_weierstrassPoleSet_iff {x g₂ g₃ : ℝ} :
    -x ∈ Real.weierstrassPoleSet g₂ g₃ ↔ x ∈ Real.weierstrassPoleSet g₂ g₃ := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    rw [mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃,
      mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃, Complex.ofReal_neg, neg_mem_iff]
  · push Not at hΔ
    simp [weierstrassPoleSet_of_discriminant_eq_zero hΔ]

/-- When `g₂³ - 27 g₃² ≠ 0`, `0` belongs to `Real.weierstrassPoleSet g₂ g₃`. -/
theorem zero_mem_weierstrassPoleSet {g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    (0 : ℝ) ∈ Real.weierstrassPoleSet g₂ g₃ := by
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  rw [mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃, Complex.ofReal_zero]
  exact zero_mem L.lattice

/-- `Real.weierstrassPoleSet g₂ g₃` is closed under addition. -/
theorem add_mem_weierstrassPoleSet {x y g₂ g₃ : ℝ}
    (hx : x ∈ Real.weierstrassPoleSet g₂ g₃) (hy : y ∈ Real.weierstrassPoleSet g₂ g₃) :
    x + y ∈ Real.weierstrassPoleSet g₂ g₃ := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    rw [mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃] at hx hy ⊢
    rw [Complex.ofReal_add]
    exact add_mem hx hy
  · push Not at hΔ
    rw [weierstrassPoleSet_of_discriminant_eq_zero hΔ] at hx
    exact hx.elim

/-- `Real.weierstrassPoleSet g₂ g₃` is closed under subtraction. -/
theorem sub_mem_weierstrassPoleSet {x y g₂ g₃ : ℝ}
    (hx : x ∈ Real.weierstrassPoleSet g₂ g₃) (hy : y ∈ Real.weierstrassPoleSet g₂ g₃) :
    x - y ∈ Real.weierstrassPoleSet g₂ g₃ := by
  rw [sub_eq_add_neg]
  exact add_mem_weierstrassPoleSet hx (neg_mem_weierstrassPoleSet_iff.mpr hy)

/-- Any element `ω ∈ Real.weierstrassPoleSet g₂ g₃` is a real period of `Real.weierstrassP`. -/
theorem weierstrassP_add_of_mem_weierstrassPoleSet {x ω g₂ g₃ : ℝ}
    (hω : ω ∈ Real.weierstrassPoleSet g₂ g₃) :
    Real.weierstrassP (x + ω) g₂ g₃ = Real.weierstrassP x g₂ g₃ := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    have hωL : (ω : ℂ) ∈ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).mp hω
    rw [weierstrassP_eq_re_of_invariants hg₂ hg₃, weierstrassP_eq_re_of_invariants hg₂ hg₃,
      Complex.ofReal_add, L.weierstrassP_add_coe (x : ℂ) ⟨(ω : ℂ), hωL⟩]
  · push Not at hΔ
    rw [weierstrassPoleSet_of_discriminant_eq_zero hΔ] at hω
    exact hω.elim

/-- Scaling law for the real pole set under `x ↦ c * x` (`c ≠ 0`). -/
theorem mul_mem_weierstrassPoleSet_iff {c x g₂ g₃ : ℝ} (hc : c ≠ 0) :
    c * x ∈ Real.weierstrassPoleSet (g₂ / c ^ 4) (g₃ / c ^ 6) ↔
      x ∈ Real.weierstrassPoleSet g₂ g₃ := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    let u : ℂˣ := Units.mk0 (c : ℂ) (by simpa using hc)
    have hg₂' : (u • L).g₂ = ((g₂ / c ^ 4 : ℝ) : ℂ) := by
      simp [u, L.g₂_smul, hg₂]
    have hg₃' : (u • L).g₃ = ((g₃ / c ^ 6 : ℝ) : ℂ) := by
      simp [u, L.g₃_smul, hg₃]
    rw [mem_weierstrassPoleSet_iff_of_invariants hg₂' hg₃',
      mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃, Complex.ofReal_mul]
    exact L.mul_mem_lattice_smul_iff u
  · push Not at hΔ
    have hΔ' : (g₂ / c ^ 4) ^ 3 - 27 * (g₃ / c ^ 6) ^ 2 = 0 := by
      calc
        (g₂ / c ^ 4) ^ 3 - 27 * (g₃ / c ^ 6) ^ 2 = (g₂ ^ 3 - 27 * g₃ ^ 2) / c ^ 12 := by ring
        _ = 0 := by rw [hΔ, zero_div]
    simp [weierstrassPoleSet_of_discriminant_eq_zero hΔ,
      weierstrassPoleSet_of_discriminant_eq_zero hΔ']

/-- Homogeneity of `Real.weierstrassP` under real dilations `c ≠ 0`:
`℘(c x; g₂ / c⁴, g₃ / c⁶) = c⁻² ℘(x; g₂, g₃)`. -/
theorem weierstrassP_mul_left {c : ℝ} (hc : c ≠ 0) (x g₂ g₃ : ℝ) :
    Real.weierstrassP (c * x) (g₂ / c ^ 4) (g₃ / c ^ 6) =
      Real.weierstrassP x g₂ g₃ / c ^ 2 := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    let u : ℂˣ := Units.mk0 (c : ℂ) (by simpa using hc)
    have hg₂' : (u • L).g₂ = ((g₂ / c ^ 4 : ℝ) : ℂ) := by
      simp [u, L.g₂_smul, hg₂]
    have hg₃' : (u • L).g₃ = ((g₃ / c ^ 6 : ℝ) : ℂ) := by
      simp [u, L.g₃_smul, hg₃]
    apply Complex.ofReal_injective
    rw [ofReal_weierstrassP_eq_of_invariants hg₂' hg₃', Complex.ofReal_div, Complex.ofReal_pow,
      ofReal_weierstrassP_eq_of_invariants hg₂ hg₃, Complex.ofReal_mul]
    exact L.weierstrassP_smul u (x : ℂ)
  · push Not at hΔ
    have hΔ' : (g₂ / c ^ 4) ^ 3 - 27 * (g₃ / c ^ 6) ^ 2 = 0 := by
      calc
        (g₂ / c ^ 4) ^ 3 - 27 * (g₃ / c ^ 6) ^ 2 = (g₂ ^ 3 - 27 * g₃ ^ 2) / c ^ 12 := by ring
        _ = 0 := by rw [hΔ, zero_div]
    simp [weierstrassP_of_discriminant_eq_zero hΔ, weierstrassP_of_discriminant_eq_zero hΔ']

/-- `Real.weierstrassPoleSet g₂ g₃` is a closed subset of `ℝ`. -/
theorem isClosed_weierstrassPoleSet (g₂ g₃ : ℝ) :
    IsClosed (Real.weierstrassPoleSet g₂ g₃) := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    rw [weierstrassPoleSet_eq_of_invariants hg₂ hg₃]
    exact L.isClosed_lattice.preimage Complex.continuous_ofReal
  · push Not at hΔ
    rw [weierstrassPoleSet_of_discriminant_eq_zero hΔ]
    exact isClosed_empty

/-- The regular domain `(Real.weierstrassPoleSet g₂ g₃)ᶜ` is open in `ℝ`. -/
theorem isOpen_compl_weierstrassPoleSet (g₂ g₃ : ℝ) :
    IsOpen (Real.weierstrassPoleSet g₂ g₃)ᶜ :=
  (isClosed_weierstrassPoleSet g₂ g₃).isOpen_compl

/-- `Real.weierstrassPoleSet g₂ g₃` is countable. -/
theorem countable_weierstrassPoleSet (g₂ g₃ : ℝ) :
    (Real.weierstrassPoleSet g₂ g₃).Countable := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
    rw [weierstrassPoleSet_eq_of_invariants hg₂ hg₃]
    exact L.countable_lattice.preimage Complex.ofReal_injective
  · push Not at hΔ
    rw [weierstrassPoleSet_of_discriminant_eq_zero hΔ]
    exact Set.countable_empty

/-- Every nonempty open interval `(a, b) ⊆ ℝ` contains a regular point avoiding
`Real.weierstrassPoleSet g₂ g₃`. -/
theorem exists_notMem_weierstrassPoleSet_in_Ioo {g₂ g₃ a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, x ∉ Real.weierstrassPoleSet g₂ g₃ := by
  set m : ℝ := (a + b) / 2 with hm_def
  have hm_mem : m ∈ Set.Ioo a b := ⟨by linarith [hm_def], by linarith [hm_def]⟩
  by_cases hm : m ∉ Real.weierstrassPoleSet g₂ g₃
  · exact ⟨m, hm_mem, hm⟩
  push Not at hm
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [weierstrassPoleSet_of_discriminant_eq_zero h0] at hm
    exact hm
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  have hnhds : ((fun x : ℝ ↦ (x : ℂ)) ⁻¹' (↑L.lattice \ {(m : ℂ)})ᶜ) ∈ 𝓝 m :=
    Complex.continuous_ofReal.continuousAt (L.compl_lattice_sdiff_singleton_mem_nhds (m : ℂ))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ : ℝ := min (ε / 2) ((b - a) / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
  refine ⟨m + δ, ⟨by linarith [hm_mem.1], ?_⟩, ?_⟩
  · have hδ_le : δ ≤ (b - a) / 4 := min_le_right _ _
    linarith [hm_def]
  · rw [mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃]
    have hdist : m + δ ∈ Metric.ball m ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hnot : ((m + δ : ℝ) : ℂ) ∉ (↑L.lattice \ {(m : ℂ)} : Set ℂ) := hball hdist
    have hne : ((m + δ : ℝ) : ℂ) ≠ (m : ℂ) :=
      Complex.ofReal_injective.ne (by linarith)
    exact fun hmem ↦ hnot ⟨hmem, hne⟩

/-! ### Smoothness, derivatives, Weierstrass ODEs, and real addition law -/

/-- Away from `Real.weierstrassPoleSet g₂ g₃`, `Real.weierstrassP · g₂ g₃` is `C^ω`
(`ContDiffAt ℝ ⊤`). -/
theorem contDiffAt_weierstrassP {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    ContDiffAt ℝ ⊤ (fun y ↦ Real.weierstrassP y g₂ g₃) x := by
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  have hxL : (x : ℂ) ∉ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).not.mp hx
  have heq : (fun y : ℝ ↦ Real.weierstrassP y g₂ g₃) = fun y : ℝ ↦ (℘[L] (y : ℂ)).re :=
    funext (weierstrassP_eq_re_of_invariants hg₂ hg₃)
  rw [heq]
  exact (L.analyticOnNhd_weierstrassP (x : ℂ) hxL).contDiffAt.real_of_complex

/-- `Real.weierstrassP · g₂ g₃` is `C^ω` (`ContDiffOn ℝ ⊤`) on the open complement of
`Real.weierstrassPoleSet g₂ g₃`. -/
theorem contDiffOn_weierstrassP {g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    ContDiffOn ℝ ⊤ (fun y ↦ Real.weierstrassP y g₂ g₃) (Real.weierstrassPoleSet g₂ g₃)ᶜ :=
  fun _ hx ↦ (contDiffAt_weierstrassP hΔ hx).contDiffWithinAt

/-- Away from `Real.weierstrassPoleSet g₂ g₃`, `Real.weierstrassP · g₂ g₃` is real-analytic at
`x`. -/
theorem analyticAt_weierstrassP {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    AnalyticAt ℝ (fun y ↦ Real.weierstrassP y g₂ g₃) x :=
  (contDiffAt_weierstrassP hΔ hx).analyticAt

/-- For any complex period pair `L` realizing `(g₂, g₃)` and any non-pole `x : ℝ`,
`Real.weierstrassP · g₂ g₃` has derivative `(℘'[L] (x : ℂ)).re` at `x`. -/
theorem hasDerivAt_weierstrassP_of_invariants {L : PeriodPair} {x g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ))
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    HasDerivAt (fun y ↦ Real.weierstrassP y g₂ g₃) (℘'[L] (x : ℂ)).re x := by
  have hxL : (x : ℂ) ∉ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).not.mp hx
  have heq : (fun y : ℝ ↦ Real.weierstrassP y g₂ g₃) = fun y : ℝ ↦ (℘[L] (y : ℂ)).re :=
    funext (weierstrassP_eq_re_of_invariants hg₂ hg₃)
  rw [heq]
  exact (L.hasDerivAt_weierstrassP hxL).real_of_complex

/-- For any complex period pair `L` realizing `(g₂, g₃)` and any non-pole `x : ℝ`, the real
derivative of `Real.weierstrassP · g₂ g₃` at `x` equals `(℘'[L] (x : ℂ)).re`. -/
theorem deriv_weierstrassP_eq_re_of_invariants {L : PeriodPair} {x g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ))
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x = (℘'[L] (x : ℂ)).re :=
  (hasDerivAt_weierstrassP_of_invariants hg₂ hg₃ hx).deriv

/-- **Derivative bridge to complex `℘'`**: for any complex period pair `L` realizing `(g₂, g₃)`
and any `x ∉ Real.weierstrassPoleSet g₂ g₃`,
`(deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x : ℂ) = ℘'[L] (x : ℂ)`. -/
theorem ofReal_deriv_weierstrassP_eq_of_invariants {L : PeriodPair} {x g₂ g₃ : ℝ}
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ))
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    ((deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x : ℝ) : ℂ) = ℘'[L] (x : ℂ) := by
  rw [deriv_weierstrassP_eq_re_of_invariants hg₂ hg₃ hx]
  exact L.ofReal_re_derivWeierstrassP_ofReal (by simp [hg₂]) (by simp [hg₃]) x

/-- Away from `Real.weierstrassPoleSet g₂ g₃`, `Real.weierstrassP · g₂ g₃` is differentiable at
`x`. -/
theorem differentiableAt_weierstrassP {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    DifferentiableAt ℝ (fun y ↦ Real.weierstrassP y g₂ g₃) x :=
  (contDiffAt_weierstrassP hΔ hx).differentiableAt (by simp)

/-- The first derivative of `Real.weierstrassP · g₂ g₃` is odd on `ℝ`. -/
theorem deriv_weierstrassP_neg (x g₂ g₃ : ℝ) :
    deriv (fun y ↦ Real.weierstrassP y g₂ g₃) (-x) =
      -deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x := by
  have heven : (fun y : ℝ ↦ Real.weierstrassP (-y) g₂ g₃) =
      fun y : ℝ ↦ Real.weierstrassP y g₂ g₃ :=
    funext fun y ↦ weierstrassP_neg y g₂ g₃
  have hcomp := deriv_comp_neg (f := fun y : ℝ ↦ Real.weierstrassP y g₂ g₃) (x := x)
  rw [heven] at hcomp
  linarith

/-- **First-order real Weierstrass differential equation**: off the real pole set,
`℘'(x)² = 4 ℘(x)³ - g₂ ℘(x) - g₃`. -/
theorem deriv_weierstrassP_sq {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x ^ 2 =
      4 * Real.weierstrassP x g₂ g₃ ^ 3 - g₂ * Real.weierstrassP x g₂ g₃ - g₃ := by
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  have hxL : (x : ℂ) ∉ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).not.mp hx
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_deriv_weierstrassP_eq_of_invariants hg₂ hg₃ hx,
    ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ x, ← hg₂, ← hg₃]
  exact L.derivWeierstrassP_sq (x : ℂ) hxL

/-- Off the real pole set, `deriv (fun y ↦ Real.weierstrassP y g₂ g₃)` has derivative
`6 ℘(x)² - g₂ / 2` at `x`. -/
theorem hasDerivAt_deriv_weierstrassP {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    HasDerivAt (deriv (fun y ↦ Real.weierstrassP y g₂ g₃))
      (6 * Real.weierstrassP x g₂ g₃ ^ 2 - g₂ / 2) x := by
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  have hxL : (x : ℂ) ∉ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).not.mp hx
  have hcomplex := (L.hasDerivAt_derivWeierstrassP hxL).real_of_complex
  have hval : (6 * ℘[L] (x : ℂ) ^ 2 - L.g₂ / 2).re =
      6 * Real.weierstrassP x g₂ g₃ ^ 2 - g₂ / 2 := by
    rw [← ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ x, hg₂]
    norm_cast
  rw [hval] at hcomplex
  refine hcomplex.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_weierstrassPoleSet g₂ g₃).mem_nhds hx] with y hy
  exact deriv_weierstrassP_eq_re_of_invariants hg₂ hg₃ hy

/-- **Second-order real Weierstrass differential equation**: off the real pole set,
`℘''(x) = 6 ℘(x)² - g₂ / 2`. -/
theorem iteratedDeriv_two_weierstrassP {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    iteratedDeriv 2 (fun y ↦ Real.weierstrassP y g₂ g₃) x =
      6 * Real.weierstrassP x g₂ g₃ ^ 2 - g₂ / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_weierstrassP hΔ hx).deriv

/-- Off the real pole set, `iteratedDeriv 2 (fun y ↦ Real.weierstrassP y g₂ g₃)` has derivative
`12 ℘(x) ℘'(x)` at `x`. -/
theorem hasDerivAt_iteratedDeriv_two_weierstrassP {x g₂ g₃ : ℝ}
    (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    HasDerivAt (iteratedDeriv 2 (fun y ↦ Real.weierstrassP y g₂ g₃))
      (12 * Real.weierstrassP x g₂ g₃ * deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x) x := by
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  have h1 := hasDerivAt_weierstrassP_of_invariants hg₂ hg₃ hx
  rw [← deriv_weierstrassP_eq_re_of_invariants hg₂ hg₃ hx] at h1
  have hrhs : HasDerivAt (fun y ↦ 6 * Real.weierstrassP y g₂ g₃ ^ 2 - g₂ / 2)
      (12 * Real.weierstrassP x g₂ g₃ * deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x) x := by
    convert ((h1.pow 2).const_mul 6).sub_const (g₂ / 2) using 1
    ring
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_weierstrassPoleSet g₂ g₃).mem_nhds hx] with y hy
  exact iteratedDeriv_two_weierstrassP hΔ hy

/-- **Third-order real Weierstrass differential equation**: off the real pole set,
`℘'''(x) = 12 ℘(x) ℘'(x)`. -/
theorem iteratedDeriv_three_weierstrassP {x g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) :
    iteratedDeriv 3 (fun y ↦ Real.weierstrassP y g₂ g₃) x =
      12 * Real.weierstrassP x g₂ g₃ * deriv (fun y ↦ Real.weierstrassP y g₂ g₃) x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_weierstrassP hΔ hx).deriv

/-- **Real addition theorem for `Real.weierstrassP`**: if `g₂³ - 27 g₃² ≠ 0`, `x` and `y` avoid
the real pole set, and `℘(x) ≠ ℘(y)`, then
`℘(x + y) = ((℘'(x) - ℘'(y)) / (℘(x) - ℘(y)))² / 4 - ℘(x) - ℘(y)`. -/
theorem weierstrassP_add {x y g₂ g₃ : ℝ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet g₂ g₃) (hy : y ∉ Real.weierstrassPoleSet g₂ g₃)
    (hxy : Real.weierstrassP x g₂ g₃ ≠ Real.weierstrassP y g₂ g₃) :
    Real.weierstrassP (x + y) g₂ g₃ =
      ((deriv (fun z ↦ Real.weierstrassP z g₂ g₃) x -
          deriv (fun z ↦ Real.weierstrassP z g₂ g₃) y) /
        (Real.weierstrassP x g₂ g₃ - Real.weierstrassP y g₂ g₃)) ^ 2 / 4 -
        Real.weierstrassP x g₂ g₃ - Real.weierstrassP y g₂ g₃ := by
  obtain ⟨L, hg₂, hg₃⟩ := exists_periodPair_of_discriminant_ne_zero hΔ
  have hxL : (x : ℂ) ∉ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).not.mp hx
  have hyL : (y : ℂ) ∉ L.lattice := (mem_weierstrassPoleSet_iff_of_invariants hg₂ hg₃).not.mp hy
  have hxyL : ℘[L] (x : ℂ) ≠ ℘[L] (y : ℂ) := by
    rw [← ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ x,
      ← ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ y]
    exact Complex.ofReal_injective.ne hxy
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ (x + y), Complex.ofReal_add,
    ofReal_deriv_weierstrassP_eq_of_invariants hg₂ hg₃ hx,
    ofReal_deriv_weierstrassP_eq_of_invariants hg₂ hg₃ hy,
    ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ x,
    ofReal_weierstrassP_eq_of_invariants hg₂ hg₃ y]
  exact L.weierstrassP_add hxL hyL hxyL

/-- In the equianharmonic regime (`g₂ = 0`, `g₃ ≠ 0`), the cubic discriminant `0³ - 27 g₃²` is
nonzero. -/
theorem equianharmonic_discriminant_ne_zero {g₃ : ℝ} (hg₃ : g₃ ≠ 0) :
    (0 : ℝ) ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by
  intro h
  apply hg₃
  nlinarith

/-- Equianharmonic (`g₂ = 0`, `g₃ ≠ 0`) first-order ODE: `℘'(x)² = 4 ℘(x)³ - g₃`. -/
theorem deriv_weierstrassP_sq_zero_left {x g₃ : ℝ} (hg₃ : g₃ ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet 0 g₃) :
    deriv (fun y ↦ Real.weierstrassP y 0 g₃) x ^ 2 =
      4 * Real.weierstrassP x 0 g₃ ^ 3 - g₃ := by
  simpa using deriv_weierstrassP_sq (equianharmonic_discriminant_ne_zero hg₃) hx

/-- Equianharmonic (`g₂ = 0`, `g₃ ≠ 0`) second-order ODE: `℘''(x) = 6 ℘(x)²`. -/
theorem iteratedDeriv_two_weierstrassP_zero_left {x g₃ : ℝ} (hg₃ : g₃ ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet 0 g₃) :
    iteratedDeriv 2 (fun y ↦ Real.weierstrassP y 0 g₃) x =
      6 * Real.weierstrassP x 0 g₃ ^ 2 := by
  simpa using iteratedDeriv_two_weierstrassP (equianharmonic_discriminant_ne_zero hg₃) hx

/-- Equianharmonic (`g₂ = 0`, `g₃ ≠ 0`) third-order ODE: `℘'''(x) = 12 ℘(x) ℘'(x)`. -/
theorem iteratedDeriv_three_weierstrassP_zero_left {x g₃ : ℝ} (hg₃ : g₃ ≠ 0)
    (hx : x ∉ Real.weierstrassPoleSet 0 g₃) :
    iteratedDeriv 3 (fun y ↦ Real.weierstrassP y 0 g₃) x =
      12 * Real.weierstrassP x 0 g₃ * deriv (fun y ↦ Real.weierstrassP y 0 g₃) x :=
  iteratedDeriv_three_weierstrassP (equianharmonic_discriminant_ne_zero hg₃) hx

end Real

/-! ### Concrete equianharmonic witness from the Eisenstein lattice `ℤ ρ + ℤ` -/

namespace UpperHalfPlane

/-- The quadratic invariant `g₂` of the Eisenstein lattice `ℤ ρ + ℤ` vanishes. -/
theorem g₂_periodPair_ρ : UpperHalfPlane.ρ.periodPair.g₂ = 0 :=
  PeriodPair.weierstrassCurve_j_eq_zero_iff.mp
    ((UpperHalfPlane.weierstrassCurve_j_periodPair UpperHalfPlane.ρ).trans
      TauCeti.ModularForm.j_ρ)

/-- Complex conjugation maps `ρ = (-1 + i √3) / 2` to `-1 - ρ`. -/
theorem conj_ρ : starRingEnd ℂ (UpperHalfPlane.ρ : ℂ) = -1 - (UpperHalfPlane.ρ : ℂ) := by
  apply Complex.ext
  · simp
    norm_num
  · simp

/-- The Eisenstein lattice `ℤ ρ + ℤ` is invariant under complex conjugation. -/
theorem lattice_star_periodPair_ρ :
    (star UpperHalfPlane.ρ.periodPair).lattice = UpperHalfPlane.ρ.periodPair.lattice := by
  simp only [PeriodPair.lattice, PeriodPair.star_ω₁, PeriodPair.star_ω₂,
    UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, conj_ρ, map_one]
  refine Submodule.span_eq_span ?_ ?_ <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_span_pair, zsmul_eq_mul]
  · exact ⟨⟨-1, -1, by push_cast; ring⟩, ⟨0, 1, by simp⟩⟩
  · exact ⟨⟨-1, -1, by push_cast; ring⟩, ⟨0, 1, by simp⟩⟩

/-- The cubic invariant `g₃` of `ℤ ρ + ℤ` is real (`Im g₃ = 0`). -/
theorem im_g₃_periodPair_ρ : UpperHalfPlane.ρ.periodPair.g₃.im = 0 :=
  (UpperHalfPlane.ρ.periodPair.lattice_star_eq_iff.mp lattice_star_periodPair_ρ).2

/-- The cubic invariant `g₃` of `ℤ ρ + ℤ` is nonzero. -/
theorem g₃_periodPair_ρ_ne_zero : UpperHalfPlane.ρ.periodPair.g₃ ≠ 0 := by
  intro hg₃
  apply UpperHalfPlane.ρ.periodPair.weierstrassCurve_Δ_ne_zero
  rw [UpperHalfPlane.ρ.periodPair.weierstrassCurve_Δ, g₂_periodPair_ρ, hg₃]
  ring

/-- For any `τ` in the upper half-plane, the intersection of `ℤ τ + ℤ` with `ℝ` is `ℤ`. -/
theorem ofReal_mem_lattice_periodPair_iff (τ : ℍ) (x : ℝ) :
    (x : ℂ) ∈ τ.periodPair.lattice ↔ x ∈ Set.range Int.cast := by
  constructor
  · intro hx
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hx
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
    have him := congrArg Complex.im hmn
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.ofReal_im] at him
    have hm0 : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    have hm : m = 0 := Int.cast_eq_zero.mp hm0
    subst hm
    simp only [Int.cast_zero, zero_mul, zero_add] at hmn
    exact ⟨n, Complex.ofReal_injective (by simpa using hmn)⟩
  · rintro ⟨n, rfl⟩
    simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 n

end UpperHalfPlane

namespace Real

/-- The canonical real cubic invariant `g₃ = Re g₃(ℤ ρ + ℤ)` of the unit-real-period
equianharmonic Eisenstein lattice `ℤ ρ + ℤ`. -/
def equianharmonicG3 : ℝ := UpperHalfPlane.ρ.periodPair.g₃.re

/-- Definitional unfolding of `Real.equianharmonicG3`. -/
lemma equianharmonicG3_def : Real.equianharmonicG3 = UpperHalfPlane.ρ.periodPair.g₃.re := by
  rfl

/-- Casting `Real.equianharmonicG3` to `ℂ` recovers `UpperHalfPlane.ρ.periodPair.g₃`. -/
@[simp]
theorem ofReal_equianharmonicG3 :
    (Real.equianharmonicG3 : ℂ) = UpperHalfPlane.ρ.periodPair.g₃ := by
  exact Complex.ext rfl UpperHalfPlane.im_g₃_periodPair_ρ.symm

/-- `Real.equianharmonicG3` is nonzero. -/
theorem equianharmonicG3_ne_zero : Real.equianharmonicG3 ≠ 0 := by
  intro h
  apply UpperHalfPlane.g₃_periodPair_ρ_ne_zero
  rw [← ofReal_equianharmonicG3, h, Complex.ofReal_zero]

/-- The real pole set of the canonical equianharmonic Weierstrass function
`Real.weierstrassP · 0 Real.equianharmonicG3` is exactly `ℤ`. -/
theorem weierstrassPoleSet_equianharmonic :
    Real.weierstrassPoleSet 0 Real.equianharmonicG3 = Set.range Int.cast := by
  have hg₂ : UpperHalfPlane.ρ.periodPair.g₂ = ((0 : ℝ) : ℂ) := by
    rw [UpperHalfPlane.g₂_periodPair_ρ, Complex.ofReal_zero]
  ext x
  rw [mem_weierstrassPoleSet_iff_of_invariants hg₂ ofReal_equianharmonicG3.symm,
    UpperHalfPlane.ofReal_mem_lattice_periodPair_iff]

/-- The midpoint `1 / 2` avoids the real pole set `ℤ` of the canonical equianharmonic Weierstrass
function. -/
theorem one_half_notMem_weierstrassPoleSet_equianharmonic :
    (1 / 2 : ℝ) ∉ Real.weierstrassPoleSet 0 Real.equianharmonicG3 := by
  rw [weierstrassPoleSet_equianharmonic]
  rintro ⟨n, hn⟩
  have h2 : (2 * n : ℤ) = 1 := by
    exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
  omega

/-- The canonical equianharmonic real Weierstrass function is `1`-periodic on `ℝ`. -/
theorem weierstrassP_equianharmonic_add_one (x : ℝ) :
    Real.weierstrassP (x + 1) 0 Real.equianharmonicG3 =
      Real.weierstrassP x 0 Real.equianharmonicG3 := by
  refine weierstrassP_add_of_mem_weierstrassPoleSet ?_
  rw [weierstrassPoleSet_equianharmonic]
  exact ⟨1, Int.cast_one⟩

/-- At the real half-period `1 / 2`, the derivative of the canonical equianharmonic Weierstrass
function vanishes. -/
theorem deriv_weierstrassP_equianharmonic_one_half :
    deriv (fun y ↦ Real.weierstrassP y 0 Real.equianharmonicG3) (1 / 2) = 0 := by
  have hg₂ : UpperHalfPlane.ρ.periodPair.g₂ = ((0 : ℝ) : ℂ) := by
    rw [UpperHalfPlane.g₂_periodPair_ρ, Complex.ofReal_zero]
  apply Complex.ofReal_injective
  rw [ofReal_deriv_weierstrassP_eq_of_invariants hg₂ ofReal_equianharmonicG3.symm
    one_half_notMem_weierstrassPoleSet_equianharmonic, Complex.ofReal_zero,
    UpperHalfPlane.ρ.periodPair.derivWeierstrassP_eq_zero_iff]
  rw [show (2 : ℂ) * (((1 / 2 : ℝ) : ℂ)) = (1 : ℂ) by push_cast; ring]
  simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair UpperHalfPlane.ρ 0 1

/-- At the real half-period `1 / 2`, `4 * ℘(1 / 2; 0, g₃)³ = g₃` for
`g₃ = Real.equianharmonicG3`. -/
theorem four_mul_weierstrassP_equianharmonic_one_half_cube :
    4 * Real.weierstrassP (1 / 2) 0 Real.equianharmonicG3 ^ 3 = Real.equianharmonicG3 := by
  have hsq := deriv_weierstrassP_sq_zero_left equianharmonicG3_ne_zero
    one_half_notMem_weierstrassPoleSet_equianharmonic
  rw [deriv_weierstrassP_equianharmonic_one_half] at hsq
  linarith

/-- At the real half-period `1 / 2`, `Real.weierstrassP (1 / 2) 0 Real.equianharmonicG3` is
nonzero; in particular, `Real.weierstrassP · 0 Real.equianharmonicG3` is non-constant on
`(0, 1)`. -/
theorem weierstrassP_equianharmonic_one_half_ne_zero :
    Real.weierstrassP (1 / 2) 0 Real.equianharmonicG3 ≠ 0 := by
  intro h0
  apply equianharmonicG3_ne_zero
  rw [← four_mul_weierstrassP_equianharmonic_one_half_cube, h0]
  ring

end Real
