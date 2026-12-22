module

public import PaperLib.Analysis.EllipticGamma.OddTheta
public import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# The Weierstrass Sigma Function

This module develops the Weierstrass $\sigma$-function $\sigma_L(z)$ of an arbitrary complex period
pair $L = (\omega_1, \omega_2)$ spanning the lattice $\Lambda_L = \mathbb{Z}\omega_1 +
\mathbb{Z}\omega_2 \subset \mathbb{C}$, bridging the additive odd theta function
`EllipticGamma.oddTheta`, the odd Jacobi theta function `UpperHalfPlane.jacobiOddTheta`,
Weierstrass's $\zeta$-function `PeriodPair.weierstrassZeta`, and Weierstrass's elliptic function
`℘[L]`.

1. **Odd theta proportionality and Riemann addition on $\mathbb{H}$**: proves that for every
   $\tau \in \mathbb{H}$, `EllipticGamma.oddTheta 1 τ` is a nonzero constant multiple of
   `τ.jacobiOddTheta`, and transfers Riemann's three-term addition identity from
   `EllipticGamma.oddTheta` to `τ.jacobiOddTheta`.
2. **Orientation normalization and Weierstrass $\sigma$**: defines the orientation-normalized
   period pair `PeriodPair.orientPos` (via `PeriodPair.swap`) and the entire function
   `PeriodPair.weierstrassSigma` unconditionally for all `L : PeriodPair` (regardless of the sign
   of `L.orientedArea`), with explicit formula in terms of `τ.jacobiOddTheta`,
   $\eta(\omega_2)$, and $\vartheta'(\tau, 0)$ when `0 < L.orientedArea`.
3. **Analyticity, zeros, and logarithmic derivative**: proves entireness, oddness,
   $\sigma_L(0) = 0$, simple zero $\sigma_L'(0) = 1$, exact zero locus
   $\sigma_L(z) = 0 \iff z \in \Lambda_L$, and the logarithmic derivative identity
   $\sigma_L'(z) / \sigma_L(z) = \zeta_L(z)$ away from $\Lambda_L$.
4. **Lattice invariance, homogeneity, and quasi-periodicity**: proves that $\sigma_L$ depends only
   on the lattice $\Lambda_L$, satisfies $\sigma_{c L}(c z) = c\,\sigma_L(z)$, and satisfies the
   classical quasi-periodicity laws under shifts by $\omega_1$, $\omega_2$, and general lattice
   elements $m\omega_1 + n\omega_2$ with sign $(-1)^{m + n + mn}$.
5. **Riemann addition and identities for $\wp$ and $\wp'$**: derives Riemann's three-term addition
   identity for $\sigma_L$, the difference formula
   $\wp_L(u) - \wp_L(v) = -\sigma_L(u + v)\,\sigma_L(u - v) / (\sigma_L(u)^2 \sigma_L(v)^2)$,
   and $\wp'_L(v) = -\sigma_L(2v) / \sigma_L(v)^4$, together with non-vacuity and quarter-turn
   symmetry witnesses on the negatively oriented lemniscatic period pair `PeriodPair.lemniscatic`.

## Main declarations

* `UpperHalfPlane.exists_oddTheta_eq_mul_jacobiOddTheta`,
  `UpperHalfPlane.jacobiOddTheta_riemann_addition`: proportionality between
  `EllipticGamma.oddTheta 1 τ` and `τ.jacobiOddTheta`, and Riemann's three-term addition identity
  for `τ.jacobiOddTheta`.
* `PeriodPair.swap`, `PeriodPair.swap_ω₁`, `PeriodPair.swap_ω₂`, `PeriodPair.swap_swap`,
  `PeriodPair.lattice_swap`, `PeriodPair.orientedArea_swap`,
  `PeriodPair.orientPos`, `PeriodPair.orientPos_def`, `PeriodPair.orientPos_of_pos`,
  `PeriodPair.orientPos_of_neg`, `PeriodPair.orientedArea_orientPos_pos`,
  `PeriodPair.lattice_orientPos`, `PeriodPair.orientPos_orientPos`, `PeriodPair.orientPos_smul`:
  canonical positive-orientation normalization of period pairs.
* `PeriodPair.weierstrassSigma`, `PeriodPair.weierstrassSigma_def`,
  `PeriodPair.weierstrassSigma_eq_of_orientedArea_pos`, `PeriodPair.weierstrassSigma_eq_orientPos`:
  the Weierstrass $\sigma$-function for arbitrary period pairs.
* `PeriodPair.differentiable_weierstrassSigma`, `PeriodPair.continuous_weierstrassSigma`,
  `PeriodPair.analyticAt_weierstrassSigma`: entireness, continuity, and analyticity of $\sigma_L$.
* `PeriodPair.weierstrassSigma_neg`, `PeriodPair.weierstrassSigma_zero`,
  `PeriodPair.hasDerivAt_weierstrassSigma_zero`, `PeriodPair.deriv_weierstrassSigma_zero`,
  `PeriodPair.weierstrassSigma_eq_zero_iff`, `PeriodPair.weierstrassSigma_coe`,
  `PeriodPair.hasDerivAt_weierstrassSigma_div`,
  `PeriodPair.hasDerivAt_weierstrassSigma_of_notMem_lattice`: oddness, simple zero at $0$, exact
  lattice zero locus, and logarithmic derivative $\sigma_L' / \sigma_L = \zeta_L$.
* `PeriodPair.weierstrassSigma_eq_of_lattice_eq`, `PeriodPair.weierstrassSigma_smul`: lattice
  invariance and homogeneity under `ℂˣ` scaling.
* `PeriodPair.weierstrassSigma_add_int_mul_add_int_mul`, `PeriodPair.weierstrassSigma_add_period₁`,
  `PeriodPair.weierstrassSigma_add_period₂`, `PeriodPair.weierstrassSigma_add_coe`: exact lattice
  quasi-periodicity laws.
* `PeriodPair.weierstrassSigma_riemann_addition`, `PeriodPair.weierstrassP_sub_eq_weierstrassSigma`,
  `PeriodPair.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul`: Riemann's three-term identity and
  the $\wp$ difference and $\wp'$ quotient identities.
* `PeriodPair.orientedArea_lemniscatic`, `PeriodPair.weierstrassSigma_lemniscatic_zero`,
  `PeriodPair.weierstrassSigma_lemniscatic_half_ne_zero`,
  `PeriodPair.deriv_weierstrassSigma_lemniscatic_zero`,
  `PeriodPair.weierstrassSigma_lemniscatic_I_mul`: non-vacuity and quarter-turn symmetry
  witnesses on `PeriodPair.lemniscatic`.

## References

* Andrei K. Svinin, *Somos-4 equation and related equations*, arXiv:2307.05866 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### Odd Theta Proportionality and Riemann Addition on `ℍ` -/

/-- For every $\tau \in \mathbb{H}$, the additive odd theta function `EllipticGamma.oddTheta 1 τ`
is a nonzero constant multiple of `τ.jacobiOddTheta`. -/
theorem exists_oddTheta_eq_mul_jacobiOddTheta (τ : ℍ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, EllipticGamma.oddTheta 1 τ z = c * τ.jacobiOddTheta z := by
  classical
  set L := τ.periodPair
  set A : ℂ → ℂ := EllipticGamma.oddTheta 1 τ
  set B : ℂ → ℂ := τ.jacobiOddTheta
  have hA_diff : Differentiable ℂ A := EllipticGamma.differentiable_oddTheta one_ne_zero τ.im_pos
  have hB_diff : Differentiable ℂ B := differentiable_jacobiOddTheta τ
  have hb : deriv B 0 ≠ 0 := deriv_jacobiOddTheta_zero_ne_zero τ
  set b : ℂ := deriv B 0
  set c : ℂ := deriv A 0 / b
  have hc : c ≠ 0 :=
    div_ne_zero (EllipticGamma.deriv_oddTheta_zero_ne_zero one_ne_zero τ.im_pos) hb
  let H : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then c else A z / B z
  have hA_one (z : ℂ) : A (z + 1) = -A z :=
    EllipticGamma.oddTheta_add_period one_ne_zero τ.im_pos z
  have hA_tau (z : ℂ) :
      A (z + τ) = -cexp (-π * Complex.I * τ - 2 * π * Complex.I * z) * A z := by
    calc A (z + τ)
        = -cexp (-π * Complex.I * τ) * cexp (-2 * π * Complex.I * z) * A z := by
          simpa only [one_mul, div_one] using
            EllipticGamma.oddTheta_add_quasiPeriod one_ne_zero τ.im_pos z
      _ = -(cexp (-π * Complex.I * τ) * cexp (-2 * π * Complex.I * z)) * A z := by ring
      _ = -cexp (-π * Complex.I * τ - 2 * π * Complex.I * z) * A z := by
          rw [← Complex.exp_add]
          congr 3
          ring
  have hB_one (z : ℂ) : B (z + 1) = -B z := jacobiOddTheta_add_one τ z
  have hB_tau (z : ℂ) :
      B (z + τ) = -cexp (-π * Complex.I * τ - 2 * π * Complex.I * z) * B z :=
    jacobiOddTheta_add_tau τ z
  have hper_one : Function.Periodic H 1 := fun z ↦ by
    have h1 : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    simp only [H, L.lattice.add_mem_iff_left h1, hA_one, hB_one, neg_div_neg_eq]
  have hper_tau : Function.Periodic H τ := fun z ↦ by
    have hτ : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    have hne : -cexp (-π * Complex.I * (τ : ℂ) - 2 * π * Complex.I * z) ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero _)
    simp only [H, L.lattice.add_mem_iff_left hτ, hA_tau, hB_tau, mul_div_mul_left _ _ hne]
  have hper : ∀ w ∈ L.lattice, Function.Periodic H w := fun w hw ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simpa only [L, periodPair_ω₁, periodPair_ω₂] using hper_tau.int_mul_add_int_mul hper_one m n
  have hH_zero : DifferentiableAt ℂ H 0 := by
    refine TauCeti.differentiableAt_of_eventuallyEq_div (c := c) (b := b)
      (hA_diff.analyticAt 0) (hB_diff.analyticAt 0)
      (EllipticGamma.oddTheta_zero 1 τ) (jacobiOddTheta_zero τ) ?_ (hB_diff 0).hasDerivAt hb
      ?_ ?_
    · dsimp only [c]
      rw [div_mul_cancel₀ _ hb]
      exact (hA_diff 0).hasDerivAt
    · simp [H, L.lattice.zero_mem]
    · filter_upwards [L.eventually_notMem_lattice 0] with x hx
      simp [H, hx]
  have hH_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ H x := fun x hx ↦ by
    have hBx : B x ≠ 0 := mt (jacobiOddTheta_eq_zero_iff τ x).mp hx
    refine ((hA_diff x).div (hB_diff x) hBx).congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
    simp [H, show y ∉ L.lattice from hy]
  have hH_diff : Differentiable ℂ H := L.differentiable_of_periodic hper hH_zero hH_off
  have hH_const : ∀ z : ℂ, H z = c := fun z ↦ by
    have h := hH_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
        fun y w hw ↦ hper w hw y).isBounded z 0
    simpa [H, L.lattice.zero_mem] using h
  have hoff : ∀ z ∉ L.lattice, A z = c * B z := fun z hz ↦ by
    have h := hH_const z
    simp only [H, hz, ↓reduceIte] at h
    have hBz : B z ≠ 0 := mt (jacobiOddTheta_eq_zero_iff τ z).mp hz
    exact (div_eq_iff hBz).mp h
  refine ⟨c, hc, fun z ↦ ?_⟩
  exact congrFun (hA_diff.continuous.ext_on (L.countable_lattice.dense_compl ℂ)
    (continuous_const.mul hB_diff.continuous) hoff) z

/-- **Riemann's three-term addition identity** for the odd Jacobi theta function
$\vartheta(\tau, z)$ on $\mathbb{H}$. -/
theorem jacobiOddTheta_riemann_addition (τ : ℍ) (u v w z : ℂ) :
    τ.jacobiOddTheta (u + v) * τ.jacobiOddTheta (u - v) *
        τ.jacobiOddTheta (w + z) * τ.jacobiOddTheta (w - z) =
      τ.jacobiOddTheta (u + w) * τ.jacobiOddTheta (u - w) *
          τ.jacobiOddTheta (v + z) * τ.jacobiOddTheta (v - z) -
        τ.jacobiOddTheta (u + z) * τ.jacobiOddTheta (u - z) *
          τ.jacobiOddTheta (v + w) * τ.jacobiOddTheta (v - w) := by
  obtain ⟨c, hc, hprop⟩ := exists_oddTheta_eq_mul_jacobiOddTheta τ
  have h := EllipticGamma.oddTheta_riemann_addition one_ne_zero τ.im_pos u v w z
  simp only [hprop] at h
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  apply mul_left_cancel₀ hc4
  linear_combination h

end UpperHalfPlane

namespace PeriodPair

/-! ### Orientation Normalization -/

/-- Swapping the two periods `(ω₁, ω₂)` of a period pair to `(ω₂, ω₁)`. -/
def swap (L : PeriodPair) : PeriodPair where
  ω₁ := L.ω₂
  ω₂ := L.ω₁
  indep := by
    convert L.indep.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _) using 1
    ext i
    fin_cases i <;> rfl

/-- The first period of `L.swap` is `L.ω₂`. -/
@[simp, grind =]
theorem swap_ω₁ (L : PeriodPair) : L.swap.ω₁ = L.ω₂ :=
  (rfl)

/-- The second period of `L.swap` is `L.ω₁`. -/
@[simp, grind =]
theorem swap_ω₂ (L : PeriodPair) : L.swap.ω₂ = L.ω₁ :=
  (rfl)

/-- Swapping a period pair twice returns the original period pair. -/
@[simp, grind =]
theorem swap_swap (L : PeriodPair) : L.swap.swap = L := by
  ext <;> simp

/-- Swapping the basis preserves the spanned lattice. -/
@[simp, grind =]
theorem lattice_swap (L : PeriodPair) : L.swap.lattice = L.lattice := by
  ext x
  simp only [mem_lattice, swap_ω₁, swap_ω₂]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination h⟩,
    fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination h⟩⟩

/-- Swapping the two periods negates the oriented fundamental-domain area. -/
@[simp, grind =]
theorem orientedArea_swap (L : PeriodPair) : L.swap.orientedArea = -L.orientedArea := by
  rw [orientedArea_def, orientedArea_def, swap_ω₁, swap_ω₂]
  have hconj : star (star L.ω₂ * L.ω₁) = star L.ω₁ * L.ω₂ := by simp [mul_comm]
  rw [← hconj, Complex.star_def, Complex.conj_im]

/-- Canonical positively oriented period pair attached to `L`: equals `L` when
`0 < L.orientedArea`, and `L.swap` otherwise. -/
def orientPos (L : PeriodPair) : PeriodPair :=
  if 0 < L.orientedArea then L else L.swap

/-- Defining formula for `PeriodPair.orientPos`. -/
theorem orientPos_def (L : PeriodPair) :
    L.orientPos = if 0 < L.orientedArea then L else L.swap :=
  (rfl)

/-- When `0 < L.orientedArea`, `L.orientPos` equals `L`. -/
theorem orientPos_of_pos (L : PeriodPair) (hL : 0 < L.orientedArea) : L.orientPos = L := by
  simp [orientPos_def, hL]

/-- When `L.orientedArea < 0`, `L.orientPos` equals `L.swap`. -/
theorem orientPos_of_neg (L : PeriodPair) (hL : L.orientedArea < 0) :
    L.orientPos = L.swap := by
  simp [orientPos_def, not_lt.mpr hL.le]

/-- The normalized period pair `L.orientPos` always has strictly positive oriented area. -/
theorem orientedArea_orientPos_pos (L : PeriodPair) : 0 < L.orientPos.orientedArea := by
  rw [orientPos_def]
  split_ifs with hL
  · exact hL
  · have hneg : L.orientedArea < 0 := lt_of_le_of_ne (not_lt.mp hL) L.orientedArea_ne_zero
    rw [orientedArea_swap]
    linarith

/-- Orientation normalization preserves the period lattice: `L.orientPos.lattice = L.lattice`. -/
@[simp, grind =]
theorem lattice_orientPos (L : PeriodPair) : L.orientPos.lattice = L.lattice := by
  rw [orientPos_def]
  split_ifs <;> simp

/-- Orientation normalization is idempotent: `L.orientPos.orientPos = L.orientPos`. -/
@[simp, grind =]
theorem orientPos_orientPos (L : PeriodPair) : L.orientPos.orientPos = L.orientPos :=
  L.orientPos.orientPos_of_pos L.orientedArea_orientPos_pos

private lemma orientedArea_smul (L : PeriodPair) (c : ℂˣ) :
    (c • L).orientedArea = Complex.normSq (c : ℂ) * L.orientedArea := by
  rw [orientedArea_def, orientedArea_def, smul_ω₁, smul_ω₂]
  have hmul : star ((c : ℂ) * L.ω₂) * ((c : ℂ) * L.ω₁) =
      (Complex.normSq (c : ℂ) : ℂ) * (star L.ω₂ * L.ω₁) := by
    have hnsq : star (c : ℂ) * (c : ℂ) = (Complex.normSq (c : ℂ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    calc star ((c : ℂ) * L.ω₂) * ((c : ℂ) * L.ω₁)
        = (star (c : ℂ) * (c : ℂ)) * (star L.ω₂ * L.ω₁) := by
            rw [star_mul]
            ring
      _ = (Complex.normSq (c : ℂ) : ℂ) * (star L.ω₂ * L.ω₁) := by rw [hnsq]
  rw [hmul]
  simp

/-- Orientation normalization commutes with lattice rescaling by `c : ℂˣ`. -/
theorem orientPos_smul (L : PeriodPair) (c : ℂˣ) : (c • L).orientPos = c • L.orientPos := by
  have hpos : 0 < (c • L).orientedArea ↔ 0 < L.orientedArea := by
    rw [orientedArea_smul, mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr c.ne_zero)]
  by_cases hL : 0 < L.orientedArea
  · rw [L.orientPos_of_pos hL, (c • L).orientPos_of_pos (hpos.mpr hL)]
  · have hc : ¬ 0 < (c • L).orientedArea := mt hpos.mp hL
    simp only [orientPos_def, hL, hc, ↓reduceIte]
    ext <;> simp

/-! ### Definition, Regularity, Parity, Zeros, and Logarithmic Derivative of `σ` -/

/-- The **Weierstrass $\sigma$-function** of an arbitrary period pair `L = (ω₁, ω₂)`:
after normalizing `L` to positive orientation `L' = L.orientPos` with $\tau = \omega_1' / \omega_2'
\in \mathbb{H}$,
$\sigma_L(z) = \omega_2' \exp\!\left(\frac{\eta(\omega_2')}{2\omega_2'} z^2\right)
\frac{\vartheta(\tau, z / \omega_2')}{\vartheta'(\tau, 0)}$. -/
def weierstrassSigma (L : PeriodPair) (z : ℂ) : ℂ :=
  let L' := L.orientPos
  let τ : ℍ := ⟨L'.ω₁ / L'.ω₂, (L'.orientedArea_pos_iff).mp L.orientedArea_orientPos_pos⟩
  L'.ω₂ * cexp ((L'.quasiPeriod ⟨L'.ω₂, L'.ω₂_mem_lattice⟩ / (2 * L'.ω₂)) * z ^ 2) *
    τ.jacobiOddTheta (z / L'.ω₂) / deriv τ.jacobiOddTheta 0

/-- Defining formula for `PeriodPair.weierstrassSigma`. -/
theorem weierstrassSigma_def (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma z =
      let L' := L.orientPos
      let τ : ℍ := ⟨L'.ω₁ / L'.ω₂, (L'.orientedArea_pos_iff).mp L.orientedArea_orientPos_pos⟩
      L'.ω₂ * cexp ((L'.quasiPeriod ⟨L'.ω₂, L'.ω₂_mem_lattice⟩ / (2 * L'.ω₂)) * z ^ 2) *
        τ.jacobiOddTheta (z / L'.ω₂) / deriv τ.jacobiOddTheta 0 :=
  (rfl)

private lemma sigma_formula_congr {L₁ L₂ : PeriodPair} (h : L₁ = L₂)
    (h₁ : 0 < L₁.orientedArea) (h₂ : 0 < L₂.orientedArea) (z : ℂ) :
    (let τ : ℍ := ⟨L₁.ω₁ / L₁.ω₂, (L₁.orientedArea_pos_iff).mp h₁⟩
     L₁.ω₂ * cexp ((L₁.quasiPeriod ⟨L₁.ω₂, L₁.ω₂_mem_lattice⟩ / (2 * L₁.ω₂)) * z ^ 2) *
       τ.jacobiOddTheta (z / L₁.ω₂) / deriv τ.jacobiOddTheta 0) =
    (let τ : ℍ := ⟨L₂.ω₁ / L₂.ω₂, (L₂.orientedArea_pos_iff).mp h₂⟩
     L₂.ω₂ * cexp ((L₂.quasiPeriod ⟨L₂.ω₂, L₂.ω₂_mem_lattice⟩ / (2 * L₂.ω₂)) * z ^ 2) *
       τ.jacobiOddTheta (z / L₂.ω₂) / deriv τ.jacobiOddTheta 0) := by
  subst h
  rfl

/-- Explicit formula for `L.weierstrassSigma z` when `L` is positively oriented
(`0 < L.orientedArea`). -/
theorem weierstrassSigma_eq_of_orientedArea_pos (L : PeriodPair) (hL : 0 < L.orientedArea)
    (z : ℂ) :
    L.weierstrassSigma z =
      let τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
      L.ω₂ * cexp ((L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)) * z ^ 2) *
        τ.jacobiOddTheta (z / L.ω₂) / deriv τ.jacobiOddTheta 0 := by
  rw [weierstrassSigma_def]
  exact sigma_formula_congr (L.orientPos_of_pos hL) L.orientedArea_orientPos_pos hL z

/-- `L.weierstrassSigma` agrees identically with that of its positively oriented normalization
`L.orientPos`. -/
theorem weierstrassSigma_eq_orientPos (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma z = L.orientPos.weierstrassSigma z := by
  rw [weierstrassSigma_def, weierstrassSigma_def]
  exact sigma_formula_congr L.orientPos_orientPos.symm
    L.orientedArea_orientPos_pos L.orientPos.orientedArea_orientPos_pos z

private lemma hasDerivAt_weierstrassSigma_of_orientedArea_pos (L : PeriodPair)
    (hL : 0 < L.orientedArea) (z : ℂ) :
    let τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
    let α : ℂ := L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)
    HasDerivAt L.weierstrassSigma
      (L.ω₂ * cexp (α * z ^ 2) *
        (2 * α * z * τ.jacobiOddTheta (z / L.ω₂) +
          deriv τ.jacobiOddTheta (z / L.ω₂) / L.ω₂) / deriv τ.jacobiOddTheta 0) z := by
  intro τ α
  have hlin : HasDerivAt (fun w : ℂ ↦ α * w ^ 2) (2 * α * z) z := by
    convert ((hasDerivAt_id z).pow 2).const_mul α using 1
    · ext w; simp
    · simp; ring
  have hexp : HasDerivAt (fun w : ℂ ↦ cexp (α * w ^ 2)) (cexp (α * z ^ 2) * (2 * α * z)) z :=
    hlin.cexp
  have htheta : HasDerivAt (fun w : ℂ ↦ τ.jacobiOddTheta (w / L.ω₂))
      (deriv τ.jacobiOddTheta (z / L.ω₂) * (1 / L.ω₂)) z := by
    simpa only [Function.comp_def, id_eq] using
      (UpperHalfPlane.differentiable_jacobiOddTheta τ (z / L.ω₂)).hasDerivAt.comp z
        ((hasDerivAt_id z).div_const L.ω₂)
  have hprod := (((hexp.const_mul L.ω₂).mul htheta).div_const (deriv τ.jacobiOddTheta 0))
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    L.weierstrassSigma_eq_of_orientedArea_pos hL w)).congr_deriv ?_
  dsimp only [α, τ]
  ring

/-- The Weierstrass $\sigma$-function of any period pair is entire on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_weierstrassSigma (L : PeriodPair) :
    Differentiable ℂ L.weierstrassSigma := by
  intro z
  have hfun : L.weierstrassSigma = L.orientPos.weierstrassSigma :=
    funext L.weierstrassSigma_eq_orientPos
  rw [hfun]
  exact (L.orientPos.hasDerivAt_weierstrassSigma_of_orientedArea_pos
    L.orientedArea_orientPos_pos z).differentiableAt

/-- The Weierstrass $\sigma$-function of any period pair is continuous on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_weierstrassSigma (L : PeriodPair) : Continuous L.weierstrassSigma :=
  L.differentiable_weierstrassSigma.continuous

/-- The Weierstrass $\sigma$-function of any period pair is complex analytic at every point of
$\mathbb{C}$. -/
@[fun_prop]
theorem analyticAt_weierstrassSigma (L : PeriodPair) (z : ℂ) :
    AnalyticAt ℂ L.weierstrassSigma z :=
  L.differentiable_weierstrassSigma.analyticAt z

/-- The Weierstrass $\sigma$-function is odd: $\sigma_L(-z) = -\sigma_L(z)$. -/
@[simp, grind =]
theorem weierstrassSigma_neg (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma (-z) = -L.weierstrassSigma z := by
  rw [weierstrassSigma_eq_orientPos, weierstrassSigma_eq_orientPos L z]
  have hL := L.orientedArea_orientPos_pos
  rw [L.orientPos.weierstrassSigma_eq_of_orientedArea_pos hL (-z),
    L.orientPos.weierstrassSigma_eq_of_orientedArea_pos hL z]
  simp only [neg_sq, neg_div, UpperHalfPlane.jacobiOddTheta_neg]
  ring

/-- The Weierstrass $\sigma$-function vanishes at the origin: $\sigma_L(0) = 0$. -/
@[simp, grind =]
theorem weierstrassSigma_zero (L : PeriodPair) : L.weierstrassSigma 0 = 0 :=
  CharZero.eq_neg_self_iff.mp (by simpa using L.weierstrassSigma_neg 0)

/-- The Weierstrass $\sigma$-function has derivative $1$ at the origin: $\sigma_L'(0) = 1$. -/
theorem hasDerivAt_weierstrassSigma_zero (L : PeriodPair) :
    HasDerivAt L.weierstrassSigma 1 0 := by
  have hfun : L.weierstrassSigma = L.orientPos.weierstrassSigma :=
    funext L.weierstrassSigma_eq_orientPos
  rw [hfun]
  have hL := L.orientedArea_orientPos_pos
  have hd := L.orientPos.hasDerivAt_weierstrassSigma_of_orientedArea_pos hL 0
  set τ : ℍ := ⟨L.orientPos.ω₁ / L.orientPos.ω₂, (L.orientPos.orientedArea_pos_iff).mp hL⟩
  have hω₂ : L.orientPos.ω₂ ≠ 0 := L.orientPos.ω₂_ne_zero
  have hd0 : deriv τ.jacobiOddTheta 0 ≠ 0 := UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero τ
  convert hd using 1
  simp only [zero_div, UpperHalfPlane.jacobiOddTheta_zero, mul_zero, zero_add,
    sq, Complex.exp_zero, mul_one]
  field_simp [hω₂, hd0]

/-- The derivative of $\sigma_L$ at $0$ is $1$. -/
@[simp, grind =]
theorem deriv_weierstrassSigma_zero (L : PeriodPair) : deriv L.weierstrassSigma 0 = 1 :=
  L.hasDerivAt_weierstrassSigma_zero.deriv

private lemma periodPair_eq_of_orientedArea_pos (L : PeriodPair) (hL : 0 < L.orientedArea) :
    let τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
    Units.mk0 L.ω₂ L.ω₂_ne_zero • τ.periodPair = L := by
  intro τ
  ext
  · simp [τ, mul_div_cancel₀ _ L.ω₂_ne_zero]
  · simp

/-- Exact zero locus of the Weierstrass $\sigma$-function:
$\sigma_L(z) = 0 \iff z \in \Lambda_L$. -/
@[simp, grind =]
theorem weierstrassSigma_eq_zero_iff (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma z = 0 ↔ z ∈ L.lattice := by
  rw [weierstrassSigma_eq_orientPos, ← L.lattice_orientPos]
  set L' := L.orientPos
  have hL := L.orientedArea_orientPos_pos
  rw [L'.weierstrassSigma_eq_of_orientedArea_pos hL z]
  dsimp only
  set τ : ℍ := ⟨L'.ω₁ / L'.ω₂, (L'.orientedArea_pos_iff).mp hL⟩
  have hd0 : deriv τ.jacobiOddTheta 0 ≠ 0 := UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero τ
  simp only [div_eq_zero_iff, hd0, or_false, mul_eq_zero, L'.ω₂_ne_zero, Complex.exp_ne_zero,
    false_or, UpperHalfPlane.jacobiOddTheta_eq_zero_iff]
  let u : ℂˣ := Units.mk0 L'.ω₂ L'.ω₂_ne_zero
  have hu : u • τ.periodPair = L' := L'.periodPair_eq_of_orientedArea_pos hL
  have hmem := τ.periodPair.mul_mem_lattice_smul_iff u (x := z / L'.ω₂)
  rw [hu] at hmem
  have hmul : (u : ℂ) * (z / L'.ω₂) = z := mul_div_cancel₀ z L'.ω₂_ne_zero
  rw [hmul] at hmem
  exact hmem.symm

/-- At every lattice point $l \in \Lambda_L$, $\sigma_L(l) = 0$. -/
theorem weierstrassSigma_coe (L : PeriodPair) (l : L.lattice) :
    L.weierstrassSigma l = 0 :=
  (L.weierstrassSigma_eq_zero_iff l).mpr l.property

private lemma hasDerivAt_weierstrassSigma_div_of_pos (L : PeriodPair) (hL : 0 < L.orientedArea)
    {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.weierstrassSigma z / L.weierstrassSigma z = L.weierstrassZeta z := by
  set τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
  let u : ℂˣ := Units.mk0 L.ω₂ L.ω₂_ne_zero
  have hu : u • τ.periodPair = L := L.periodPair_eq_of_orientedArea_pos hL
  have hzτ : z / L.ω₂ ∉ τ.periodPair.lattice := by
    intro hmem
    have hmul := (τ.periodPair.mul_mem_lattice_smul_iff u).mpr hmem
    rw [hu] at hmul
    have heq : (u : ℂ) * (z / L.ω₂) = z := mul_div_cancel₀ z L.ω₂_ne_zero
    exact hz (heq ▸ hmul)
  have hθ : τ.jacobiOddTheta (z / L.ω₂) ≠ 0 :=
    mt (UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ _).mp hzτ
  have hd0 : deriv τ.jacobiOddTheta 0 ≠ 0 := UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero τ
  have hω₂ : L.ω₂ ≠ 0 := L.ω₂_ne_zero
  have hexp : cexp ((L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)) * z ^ 2) ≠ 0 :=
    Complex.exp_ne_zero _
  have hderiv := (L.hasDerivAt_weierstrassSigma_of_orientedArea_pos hL z).deriv
  rw [hderiv, L.weierstrassSigma_eq_of_orientedArea_pos hL z]
  dsimp only
  have hquot :
      (L.ω₂ * cexp ((L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)) * z ^ 2) *
          (2 * (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)) * z *
            τ.jacobiOddTheta (z / L.ω₂) + deriv τ.jacobiOddTheta (z / L.ω₂) / L.ω₂) /
          deriv τ.jacobiOddTheta 0) /
        (L.ω₂ * cexp ((L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)) * z ^ 2) *
          τ.jacobiOddTheta (z / L.ω₂) / deriv τ.jacobiOddTheta 0) =
      (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / L.ω₂) * z +
        (deriv τ.jacobiOddTheta (z / L.ω₂) / τ.jacobiOddTheta (z / L.ω₂)) / L.ω₂ := by
    field_simp [hω₂, hexp, hd0, hθ]
  rw [hquot, τ.deriv_jacobiOddTheta_div_eq_weierstrassZeta_sub hzτ]
  have hζ : L.weierstrassZeta z = L.ω₂⁻¹ * τ.periodPair.weierstrassZeta (z / L.ω₂) := by
    calc L.weierstrassZeta z
        = (u • τ.periodPair).weierstrassZeta ((u : ℂ) * (z / L.ω₂)) := by
            rw [hu]; congr 1; exact (mul_div_cancel₀ z hω₂).symm
      _ = L.ω₂⁻¹ * τ.periodPair.weierstrassZeta (z / L.ω₂) := by
            rw [weierstrassZeta_smul, div_eq_inv_mul]; rfl
  have hη₂ : L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ =
      L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
    calc L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩
        = L.weierstrassZeta L.ω₂ := (L.weierstrassZeta_coe _).symm
      _ = (u • τ.periodPair).weierstrassZeta ((u : ℂ) * (1 : ℂ)) := by
            rw [hu]; simp [u]
      _ = L.ω₂⁻¹ * τ.periodPair.weierstrassZeta 1 := by
            rw [weierstrassZeta_smul, div_eq_inv_mul]; rfl
      _ = L.ω₂⁻¹ * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ := by
            rw [τ.periodPair.weierstrassZeta_coe ⟨1, τ.one_mem_lattice_periodPair⟩]
  rw [hη₂, hζ]
  field_simp [hω₂]
  ring

/-- **Logarithmic derivative of $\sigma_L$**: away from the lattice $\Lambda_L$,
$\sigma_L'(z) / \sigma_L(z) = \zeta_L(z)$. -/
theorem hasDerivAt_weierstrassSigma_div (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.weierstrassSigma z / L.weierstrassSigma z = L.weierstrassZeta z := by
  have hfun : L.weierstrassSigma = L.orientPos.weierstrassSigma :=
    funext L.weierstrassSigma_eq_orientPos
  have hζ : L.weierstrassZeta = L.orientPos.weierstrassZeta :=
    weierstrassZeta_eq_of_lattice_eq L.lattice_orientPos.symm
  have hz' : z ∉ L.orientPos.lattice := by rwa [L.lattice_orientPos]
  rw [hfun, hζ]
  exact L.orientPos.hasDerivAt_weierstrassSigma_div_of_pos L.orientedArea_orientPos_pos hz'

/-- **First-order differential equation of $\sigma_L$**: away from the lattice $\Lambda_L$,
$\sigma_L$ has derivative $\zeta_L(z)\,\sigma_L(z)$ at $z$. -/
theorem hasDerivAt_weierstrassSigma_of_notMem_lattice (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassSigma (L.weierstrassZeta z * L.weierstrassSigma z) z := by
  have hσ : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hd : deriv L.weierstrassSigma z = L.weierstrassZeta z * L.weierstrassSigma z := by
    rw [← L.hasDerivAt_weierstrassSigma_div hz, div_mul_cancel₀ _ hσ]
  exact hd ▸ (L.differentiable_weierstrassSigma z).hasDerivAt

/-! ### Lattice Invariance, Homogeneity, and Quasi-Periodicity -/

/-- The Weierstrass $\sigma$-function depends only on the lattice $\Lambda_L$, not on the chosen
basis. -/
theorem weierstrassSigma_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.weierstrassSigma = L'.weierstrassSigma := by
  let U : Set ℂ := (L.lattice : Set ℂ)ᶜ
  have hU_open : IsOpen U := L.isClosed_lattice.isOpen_compl
  have hU_conn : IsConnected U :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp) L.countable_lattice
  have hζ : L.weierstrassZeta = L'.weierstrassZeta := weierstrassZeta_eq_of_lattice_eq h
  let q : ℂ → ℂ := fun z ↦ L.weierstrassSigma z / L'.weierstrassSigma z
  have hq_deriv : ∀ z ∈ U, HasDerivAt q 0 z := fun z hz ↦ by
    have hzL : z ∉ L.lattice := hz
    have hzL' : z ∉ L'.lattice := by rwa [← h]
    have hσ' : L'.weierstrassSigma z ≠ 0 := mt (L'.weierstrassSigma_eq_zero_iff z).mp hzL'
    have h1 := L.hasDerivAt_weierstrassSigma_of_notMem_lattice hzL
    have h2 := L'.hasDerivAt_weierstrassSigma_of_notMem_lattice hzL'
    convert h1.div h2 hσ' using 1
    rw [hζ]
    field_simp [hσ']
    ring
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  set c : ℂ := q z₀
  have hq_const : ∀ z ∈ U, q z = c := fun z hz ↦
    hU_open.is_const_of_deriv_eq_zero hU_conn.isPreconnected
      (fun w hw ↦ (hq_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hq_deriv w hw).deriv) hz hz₀
  have hoff : ∀ z ∈ U, L.weierstrassSigma z = c * L'.weierstrassSigma z := fun z hz ↦ by
    have hzL' : z ∉ L'.lattice := by rwa [← h]
    have hσ' : L'.weierstrassSigma z ≠ 0 := mt (L'.weierstrassSigma_eq_zero_iff z).mp hzL'
    have hval := hq_const z hz
    dsimp only [q] at hval
    exact (div_eq_iff hσ').mp hval
  have hall : ∀ z : ℂ, L.weierstrassSigma z = c * L'.weierstrassSigma z := fun z ↦
    congrFun (L.continuous_weierstrassSigma.ext_on (L.countable_lattice.dense_compl ℂ)
      (continuous_const.mul L'.continuous_weierstrassSigma) hoff) z
  have hc1 : c = 1 := by
    have h1 : HasDerivAt (fun w ↦ c * L'.weierstrassSigma w) (c * 1) 0 :=
      L'.hasDerivAt_weierstrassSigma_zero.const_mul c
    have h2 : HasDerivAt (fun w ↦ c * L'.weierstrassSigma w) 1 0 :=
      L.hasDerivAt_weierstrassSigma_zero.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (hall w).symm)
    simpa only [mul_one] using h1.unique h2
  ext z
  rw [hall z, hc1, one_mul]

private lemma weierstrassSigma_smul_of_pos (L : PeriodPair) (hL : 0 < L.orientedArea)
    (c : ℂˣ) (z : ℂ) :
    (c • L).weierstrassSigma ((c : ℂ) * z) = (c : ℂ) * L.weierstrassSigma z := by
  have hcL : 0 < (c • L).orientedArea := by
    rw [orientedArea_smul]
    exact mul_pos (Complex.normSq_pos.mpr c.ne_zero) hL
  rw [(c • L).weierstrassSigma_eq_of_orientedArea_pos hcL ((c : ℂ) * z),
    L.weierstrassSigma_eq_of_orientedArea_pos hL z]
  dsimp only
  set τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
  set τ' : ℍ := ⟨(c • L).ω₁ / (c • L).ω₂, ((c • L).orientedArea_pos_iff).mp hcL⟩
  have hτ : τ' = τ := by
    ext
    simp only [τ', τ, smul_ω₁, smul_ω₂, mul_div_mul_left _ _ c.ne_zero]
  have hη : (c • L).quasiPeriod ⟨(c • L).ω₂, (c • L).ω₂_mem_lattice⟩ =
      (c : ℂ)⁻¹ * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ := by
    have hq := L.quasiPeriod_smul c ⟨L.ω₂, L.ω₂_mem_lattice⟩
    have hl : L.latticeSMulEquiv c ⟨L.ω₂, L.ω₂_mem_lattice⟩ =
        ⟨(c • L).ω₂, (c • L).ω₂_mem_lattice⟩ := by
      ext
      simp
    rwa [hl, div_eq_inv_mul] at hq
  rw [hτ, hη, smul_ω₂]
  have harg : (c : ℂ) * z / ((c : ℂ) * L.ω₂) = z / L.ω₂ :=
    mul_div_mul_left z L.ω₂ c.ne_zero
  have hexp : ((c : ℂ)⁻¹ * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * ((c : ℂ) * L.ω₂))) *
      ((c : ℂ) * z) ^ 2 = (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)) * z ^ 2 := by
    field_simp [c.ne_zero, L.ω₂_ne_zero]
  rw [harg, hexp]
  ring

/-- Homogeneity of the Weierstrass $\sigma$-function under lattice rescaling by
$c \in \mathbb{C}^\times$: $\sigma_{c L}(c z) = c\,\sigma_L(z)$. -/
@[simp, grind =]
theorem weierstrassSigma_smul (L : PeriodPair) (c : ℂˣ) (z : ℂ) :
    (c • L).weierstrassSigma ((c : ℂ) * z) = (c : ℂ) * L.weierstrassSigma z := by
  rw [weierstrassSigma_eq_orientPos, orientPos_smul,
    weierstrassSigma_eq_orientPos L z]
  exact L.orientPos.weierstrassSigma_smul_of_pos L.orientedArea_orientPos_pos c z

private lemma weierstrassSigma_add_int_mul_of_pos (L : PeriodPair) (hL : 0 < L.orientedArea)
    (z : ℂ) (m n : ℤ) :
    L.weierstrassSigma (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
      (-1 : ℂ) ^ (m + n + m * n) *
        cexp (((m : ℂ) * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ +
          (n : ℂ) * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩) *
            (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2)) *
        L.weierstrassSigma z := by
  rw [L.weierstrassSigma_eq_of_orientedArea_pos hL, L.weierstrassSigma_eq_of_orientedArea_pos hL z]
  dsimp only
  set τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
  set η₁ : ℂ := L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩
  set η₂ : ℂ := L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩
  have hleg : η₂ * L.ω₁ - η₁ * L.ω₂ = 2 * π * I := L.legendre_relation hL
  have hdiv : (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / L.ω₂ =
      z / L.ω₂ + (m : ℂ) * (τ : ℂ) + (n : ℂ) := by
    dsimp [τ]
    field_simp [L.ω₂_ne_zero]
  rw [hdiv, τ.jacobiOddTheta_add_int_mul_tau_add_int (z / L.ω₂) m n]
  have hsign : (-1 : ℂ) ^ (m + n + m * n) =
      (-1 : ℂ) ^ (m + n) * cexp ((m : ℂ) * (n : ℂ) * π * I) := by
    have hmn : cexp ((m : ℂ) * (n : ℂ) * π * I) = (-1 : ℂ) ^ (m * n) := by
      have h := Complex.exp_intCast_mul (m * n) (π * I)
      rw [Complex.exp_pi_mul_I] at h
      rw [← h]
      congr 1
      push_cast
      ring
    rw [hmn, zpow_add₀ (by norm_num)]
  have hexp :
      cexp ((η₂ / (2 * L.ω₂)) * (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) ^ 2) *
        cexp (-π * I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (m : ℂ) * (z / L.ω₂)) =
      cexp ((m : ℂ) * (n : ℂ) * π * I) *
        cexp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2)) *
        cexp ((η₂ / (2 * L.ω₂)) * z ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [τ]
    have hω₂ : L.ω₂ ≠ 0 := L.ω₂_ne_zero
    field_simp [hω₂]
    linear_combination (2 * (m : ℂ) * z + (m : ℂ) ^ 2 * L.ω₁ + (m : ℂ) * (n : ℂ) * L.ω₂) * hleg
  rw [hsign]
  calc L.ω₂ * cexp (η₂ / (2 * L.ω₂) * (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) ^ 2) *
        ((-1 : ℂ) ^ (m + n) *
          cexp (-π * I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (m : ℂ) * (z / L.ω₂)) *
          τ.jacobiOddTheta (z / L.ω₂)) / deriv τ.jacobiOddTheta 0
      = (-1 : ℂ) ^ (m + n) *
          (cexp (η₂ / (2 * L.ω₂) * (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) ^ 2) *
            cexp (-π * I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (m : ℂ) * (z / L.ω₂))) *
          (L.ω₂ * τ.jacobiOddTheta (z / L.ω₂) / deriv τ.jacobiOddTheta 0) := by ring
    _ = (-1 : ℂ) ^ (m + n) *
          (cexp ((m : ℂ) * (n : ℂ) * π * I) *
            cexp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2)) *
            cexp (η₂ / (2 * L.ω₂) * z ^ 2)) *
          (L.ω₂ * τ.jacobiOddTheta (z / L.ω₂) / deriv τ.jacobiOddTheta 0) := by rw [hexp]
    _ = (-1 : ℂ) ^ (m + n) * cexp ((m : ℂ) * (n : ℂ) * π * I) *
          cexp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2)) *
          (L.ω₂ * cexp (η₂ / (2 * L.ω₂) * z ^ 2) *
            τ.jacobiOddTheta (z / L.ω₂) / deriv τ.jacobiOddTheta 0) := by ring

/-- Full lattice quasi-periodicity of $\sigma_L$ in period coordinates: for all
$m, n \in \mathbb{Z}$ and $z \in \mathbb{C}$,
$\sigma_L(z + m\omega_1 + n\omega_2) = (-1)^{m + n + mn}
\exp\!\bigl((m\eta(\omega_1) + n\eta(\omega_2))(z + (m\omega_1 + n\omega_2)/2)\bigr)
\sigma_L(z)$. -/
theorem weierstrassSigma_add_int_mul_add_int_mul (L : PeriodPair) (z : ℂ) (m n : ℤ) :
    L.weierstrassSigma (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
      (-1 : ℂ) ^ (m + n + m * n) *
        cexp (((m : ℂ) * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ +
          (n : ℂ) * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩) *
            (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2)) *
        L.weierstrassSigma z := by
  by_cases hL : 0 < L.orientedArea
  · exact L.weierstrassSigma_add_int_mul_of_pos hL z m n
  · have hneg : L.orientedArea < 0 := lt_of_le_of_ne (not_lt.mp hL) L.orientedArea_ne_zero
    have hpos : 0 < L.swap.orientedArea := by rw [orientedArea_swap]; linarith
    have hσ : L.weierstrassSigma = L.swap.weierstrassSigma :=
      weierstrassSigma_eq_of_lattice_eq L.lattice_swap.symm
    have hζ : L.weierstrassZeta = L.swap.weierstrassZeta :=
      weierstrassZeta_eq_of_lattice_eq L.lattice_swap.symm
    have hη₁ : L.swap.quasiPeriod ⟨L.swap.ω₁, L.swap.ω₁_mem_lattice⟩ =
        L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ := by
      rw [← L.swap.weierstrassZeta_coe, ← L.weierstrassZeta_coe]
      dsimp only
      rw [swap_ω₁, ← hζ]
    have hη₂ : L.swap.quasiPeriod ⟨L.swap.ω₂, L.swap.ω₂_mem_lattice⟩ =
        L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ := by
      rw [← L.swap.weierstrassZeta_coe, ← L.weierstrassZeta_coe]
      dsimp only
      rw [swap_ω₂, ← hζ]
    have hmain := L.swap.weierstrassSigma_add_int_mul_of_pos hpos z n m
    rw [hη₁, hη₂, ← hσ, swap_ω₁, swap_ω₂] at hmain
    have harg : z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = z + (n : ℂ) * L.ω₂ + (m : ℂ) * L.ω₁ := by
      ring
    have hexp_arg :
        ((n : ℂ) * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ +
            (m : ℂ) * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩) *
          (z + ((n : ℂ) * L.ω₂ + (m : ℂ) * L.ω₁) / 2) =
        ((m : ℂ) * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ +
            (n : ℂ) * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩) *
          (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2) := by ring
    have hpow : n + m + n * m = m + n + m * n := by ring
    rw [harg, hmain, hexp_arg, hpow]

/-- Quasi-periodicity of $\sigma_L$ under translation by the first period $\omega_1$:
$\sigma_L(z + \omega_1) = -\exp(\eta(\omega_1)(z + \omega_1 / 2))\,\sigma_L(z)$. -/
theorem weierstrassSigma_add_period₁ (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma (z + L.ω₁) =
      -cexp (L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ * (z + L.ω₁ / 2)) * L.weierstrassSigma z := by
  have h := L.weierstrassSigma_add_int_mul_add_int_mul z 1 0
  simpa using h

/-- Quasi-periodicity of $\sigma_L$ under translation by the second period $\omega_2$:
$\sigma_L(z + \omega_2) = -\exp(\eta(\omega_2)(z + \omega_2 / 2))\,\sigma_L(z)$. -/
theorem weierstrassSigma_add_period₂ (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma (z + L.ω₂) =
      -cexp (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ * (z + L.ω₂ / 2)) * L.weierstrassSigma z := by
  have h := L.weierstrassSigma_add_int_mul_add_int_mul z 0 1
  simpa using h

/-- General lattice quasi-periodicity of $\sigma_L$: for every $l \in \Lambda_L$, there exists a
sign $\varepsilon \in \{1, -1\}$ such that
$\sigma_L(z + l) = \varepsilon\,\exp(\eta(l)(z + l / 2))\,\sigma_L(z)$ for all $z \in \mathbb{C}$.
-/
theorem weierstrassSigma_add_coe (L : PeriodPair) (l : L.lattice) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : ℂ, L.weierstrassSigma (z + l) =
        ε * cexp (L.quasiPeriod l * (z + (l : ℂ) / 2)) * L.weierstrassSigma z := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp l.property
  have hη : L.quasiPeriod l =
      (m : ℂ) * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ +
        (n : ℂ) * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ :=
    L.quasiPeriod_eq_intCast_mul_add l hmn
  refine ⟨(-1 : ℂ) ^ (m + n + m * n), ?_, fun z ↦ ?_⟩
  · rcases Int.even_or_odd (m + n + m * n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [hk, show k + k = 2 * k by ring, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow]
    · right
      rw [hk, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, zpow_one, one_mul]
  · have h := L.weierstrassSigma_add_int_mul_add_int_mul z m n
    rw [← hη, show z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = z + (l : ℂ) by linear_combination hmn,
      show (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = (l : ℂ) from hmn] at h
    exact h

/-! ### Riemann Addition, Weierstrass `℘` Difference, and `℘'` Identities -/

private lemma weierstrassSigma_riemann_addition_of_pos (L : PeriodPair) (hL : 0 < L.orientedArea)
    (u v w z : ℂ) :
    L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) *
        L.weierstrassSigma (w + z) * L.weierstrassSigma (w - z) -
      L.weierstrassSigma (u + w) * L.weierstrassSigma (u - w) *
          L.weierstrassSigma (v + z) * L.weierstrassSigma (v - z) +
      L.weierstrassSigma (u + z) * L.weierstrassSigma (u - z) *
          L.weierstrassSigma (v + w) * L.weierstrassSigma (v - w) = 0 := by
  simp only [L.weierstrassSigma_eq_of_orientedArea_pos hL]
  set τ : ℍ := ⟨L.ω₁ / L.ω₂, (L.orientedArea_pos_iff).mp hL⟩
  set α : ℂ := L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / (2 * L.ω₂)
  set C : ℂ := L.ω₂ / deriv τ.jacobiOddTheta 0
  have hform (x : ℂ) :
      L.ω₂ * cexp (α * x ^ 2) * τ.jacobiOddTheta (x / L.ω₂) / deriv τ.jacobiOddTheta 0 =
        C * cexp (α * x ^ 2) * τ.jacobiOddTheta (x / L.ω₂) := by
    dsimp [C]; ring
  simp_rw [hform]
  have hfour (a b c d : ℂ) :
      (C * cexp (α * (a + b) ^ 2) * τ.jacobiOddTheta ((a + b) / L.ω₂)) *
        (C * cexp (α * (a - b) ^ 2) * τ.jacobiOddTheta ((a - b) / L.ω₂)) *
        (C * cexp (α * (c + d) ^ 2) * τ.jacobiOddTheta ((c + d) / L.ω₂)) *
        (C * cexp (α * (c - d) ^ 2) * τ.jacobiOddTheta ((c - d) / L.ω₂)) =
      C ^ 4 * cexp (2 * α * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) *
        (τ.jacobiOddTheta (a / L.ω₂ + b / L.ω₂) * τ.jacobiOddTheta (a / L.ω₂ - b / L.ω₂) *
          τ.jacobiOddTheta (c / L.ω₂ + d / L.ω₂) * τ.jacobiOddTheta (c / L.ω₂ - d / L.ω₂)) := by
    have hexp : cexp (α * (a + b) ^ 2) * cexp (α * (a - b) ^ 2) *
        cexp (α * (c + d) ^ 2) * cexp (α * (c - d) ^ 2) =
        cexp (2 * α * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [add_div, sub_div, add_div, sub_div]
    calc (C * cexp (α * (a + b) ^ 2) * τ.jacobiOddTheta (a / L.ω₂ + b / L.ω₂)) *
          (C * cexp (α * (a - b) ^ 2) * τ.jacobiOddTheta (a / L.ω₂ - b / L.ω₂)) *
          (C * cexp (α * (c + d) ^ 2) * τ.jacobiOddTheta (c / L.ω₂ + d / L.ω₂)) *
          (C * cexp (α * (c - d) ^ 2) * τ.jacobiOddTheta (c / L.ω₂ - d / L.ω₂))
        = C ^ 4 * (cexp (α * (a + b) ^ 2) * cexp (α * (a - b) ^ 2) *
            cexp (α * (c + d) ^ 2) * cexp (α * (c - d) ^ 2)) *
            (τ.jacobiOddTheta (a / L.ω₂ + b / L.ω₂) * τ.jacobiOddTheta (a / L.ω₂ - b / L.ω₂) *
              τ.jacobiOddTheta (c / L.ω₂ + d / L.ω₂) *
              τ.jacobiOddTheta (c / L.ω₂ - d / L.ω₂)) := by ring
      _ = _ := by rw [hexp]
  rw [hfour u v w z, hfour u w v z, hfour u z v w]
  have hsum_comm1 : u ^ 2 + w ^ 2 + v ^ 2 + z ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2 := by ring
  have hsum_comm2 : u ^ 2 + z ^ 2 + v ^ 2 + w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2 := by ring
  rw [hsum_comm1, hsum_comm2]
  have hriem := τ.jacobiOddTheta_riemann_addition (u / L.ω₂) (v / L.ω₂) (w / L.ω₂) (z / L.ω₂)
  linear_combination (C ^ 4 * cexp (2 * α * (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2))) * hriem

/-- **Riemann's three-term addition identity** for the Weierstrass $\sigma$-function:
for any period pair $L$ and all $u, v, w, z \in \mathbb{C}$,
$\sigma_L(u + v)\sigma_L(u - v)\sigma_L(w + z)\sigma_L(w - z) -
\sigma_L(u + w)\sigma_L(u - w)\sigma_L(v + z)\sigma_L(v - z) +
\sigma_L(u + z)\sigma_L(u - z)\sigma_L(v + w)\sigma_L(v - w) = 0$. -/
theorem weierstrassSigma_riemann_addition (L : PeriodPair) (u v w z : ℂ) :
    L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) *
        L.weierstrassSigma (w + z) * L.weierstrassSigma (w - z) -
      L.weierstrassSigma (u + w) * L.weierstrassSigma (u - w) *
          L.weierstrassSigma (v + z) * L.weierstrassSigma (v - z) +
      L.weierstrassSigma (u + z) * L.weierstrassSigma (u - z) *
          L.weierstrassSigma (v + w) * L.weierstrassSigma (v - w) = 0 := by
  simp only [weierstrassSigma_eq_orientPos L]
  exact L.orientPos.weierstrassSigma_riemann_addition_of_pos L.orientedArea_orientPos_pos u v w z

private lemma deriv_zero_of_even {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (heven : ∀ z : ℂ, f (-z) = f z) : deriv f 0 = 0 := by
  have hd1 : HasDerivAt (fun z ↦ f (-z)) (-deriv f 0) 0 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hf.hasDerivAt.comp_of_eq (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
  have hd2 : HasDerivAt (fun z ↦ f (-z)) (deriv f 0) 0 :=
    hf.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall heven)
  exact CharZero.eq_neg_self_iff.mp (hd2.unique hd1)

private lemma weierstrassP_sub_sigma_add_quot_near_zero (L : PeriodPair) {v : ℂ}
    (hv : v ∉ L.lattice) :
    ∃ G₀ : ℂ → ℂ, DifferentiableAt ℂ G₀ 0 ∧ ∀ x ∉ L.lattice,
      ℘[L] x - ℘[L] v + L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v) /
          (L.weierstrassSigma x ^ 2 * L.weierstrassSigma v ^ 2) = G₀ x := by
  have hσv : L.weierstrassSigma v ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff v).mp hv
  let g : ℂ → ℂ := dslope L.weierstrassSigma 0
  have hg_an : ∀ x : ℂ, AnalyticAt ℂ g x := fun x ↦ (L.analyticAt_weierstrassSigma x).dslope 0
  have hg0 : g 0 = 1 := by dsimp only [g]; rw [dslope_same, L.deriv_weierstrassSigma_zero]
  have hfac_σ : ∀ x : ℂ, L.weierstrassSigma x = x * g x := fun x ↦ by
    simpa [g, L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 x).symm
  have hg_even : ∀ x : ℂ, g (-x) = g x := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      simp only [g, dslope_of_ne _ hnx, dslope_of_ne _ hx, slope_def_field,
        L.weierstrassSigma_zero, sub_zero, L.weierstrassSigma_neg, neg_div_neg_eq]
  have hdg0 : deriv g 0 = 0 := deriv_zero_of_even (hg_an 0).differentiableAt hg_even
  let h : ℂ → ℂ := fun x ↦
    L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v) / L.weierstrassSigma v ^ 2
  have hh_an : ∀ x : ℂ, AnalyticAt ℂ h x := fun x ↦ by
    have h1 : AnalyticAt ℂ (fun t ↦ L.weierstrassSigma (t + v)) x :=
      (L.analyticAt_weierstrassSigma (x + v)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    have h2 : AnalyticAt ℂ (fun t ↦ L.weierstrassSigma (t - v)) x :=
      (L.analyticAt_weierstrassSigma (x - v)).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
    exact (h1.mul h2).div_const
  have hh0 : h 0 = -1 := by
    simp only [h, zero_add, zero_sub, L.weierstrassSigma_neg]
    field_simp [hσv]
  have hh_even : ∀ x : ℂ, h (-x) = h x := fun x ↦ by
    simp only [h, show -x + v = -(x - v) by ring, show -x - v = -(x + v) by ring,
      L.weierstrassSigma_neg]
    ring
  have hdh0 : deriv h 0 = 0 := deriv_zero_of_even (hh_an 0).differentiableAt hh_even
  let N : ℂ → ℂ := fun x ↦ g x ^ 2 + h x
  have hN_an : ∀ x : ℂ, AnalyticAt ℂ N x := fun x ↦ ((hg_an x).pow 2).add (hh_an x)
  have hN0 : N 0 = 0 := by simp [N, hg0, hh0]
  have hdN0 : deriv N 0 = 0 := by
    have hd : HasDerivAt N (2 * g 0 * deriv g 0 + deriv h 0) 0 := by
      convert (((hg_an 0).differentiableAt.hasDerivAt.pow 2).add
        (hh_an 0).differentiableAt.hasDerivAt) using 1
      ring
    rw [hg0, hdg0, hdh0, mul_one, mul_zero, add_zero] at hd
    exact hd.deriv
  let Q₁ : ℂ → ℂ := dslope N 0
  let Q₂ : ℂ → ℂ := dslope Q₁ 0
  have hQ₂_an : AnalyticAt ℂ Q₂ 0 := ((hN_an 0).dslope 0).dslope 0
  have hQ₁0 : Q₁ 0 = 0 := by dsimp only [Q₁]; rw [dslope_same, hdN0]
  have hN_fac : ∀ x : ℂ, N x = x ^ 2 * Q₂ x := fun x ↦ by
    have h1 : N x = x * Q₁ x := by simpa [Q₁, hN0] using (sub_smul_dslope N 0 x).symm
    have h2 : Q₁ x = x * Q₂ x := by simpa [Q₂, hQ₁0] using (sub_smul_dslope Q₁ 0 x).symm
    rw [h1, h2]
    ring
  let G₀ : ℂ → ℂ := fun x ↦ ℘[L - (0 : ℂ)] x - ℘[L] v + Q₂ x / g x ^ 2
  refine ⟨G₀, ?_, fun x hx ↦ ?_⟩
  · have hg0_sq : g 0 ^ 2 ≠ 0 := by simp [hg0]
    exact (((L.analyticAt_weierstrassPExcept (0 : ℂ)).differentiableAt.sub
      (differentiableAt_const (℘[L] v))).add
      (hQ₂_an.differentiableAt.div ((hg_an 0).differentiableAt.pow 2) hg0_sq))
  · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ L.lattice.zero_mem)
    have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff x).mp hx
    have hgx : g x ≠ 0 := fun hg0' ↦ hσx (by rw [hfac_σ, hg0', mul_zero])
    have h℘ : ℘[L] x = ℘[L - (0 : ℂ)] x + 1 / x ^ 2 := by
      have h' := L.weierstrassPExcept_add (0 : L.lattice) x
      simp only [Submodule.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero] at h'
      exact h'.symm
    have hF_term :
        L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v) /
          (L.weierstrassSigma x ^ 2 * L.weierstrassSigma v ^ 2) =
        h x / (x ^ 2 * g x ^ 2) := by
      rw [hfac_σ x]
      dsimp only [h]
      field_simp [hx0, hgx, hσv]
    have hN_term : 1 / x ^ 2 + h x / (x ^ 2 * g x ^ 2) = Q₂ x / g x ^ 2 := by
      have hNx := hN_fac x
      dsimp only [N] at hNx
      calc 1 / x ^ 2 + h x / (x ^ 2 * g x ^ 2)
          = (g x ^ 2 + h x) / (x ^ 2 * g x ^ 2) := by field_simp [hx0, hgx]
        _ = (x ^ 2 * Q₂ x) / (x ^ 2 * g x ^ 2) := by rw [hNx]
        _ = Q₂ x / g x ^ 2 := mul_div_mul_left (Q₂ x) (g x ^ 2) (pow_ne_zero 2 hx0)
    dsimp only [G₀]
    rw [h℘, hF_term]
    linear_combination hN_term

private lemma weierstrassP_sub_sigma_shift (L : PeriodPair) {v ω η x : ℂ}
    (hω : ω ∈ L.lattice) (hx : x ∉ L.lattice) (hv : v ∉ L.lattice)
    (hσ : ∀ y : ℂ, L.weierstrassSigma (y + ω) = -cexp (η * (y + ω / 2)) * L.weierstrassSigma y) :
    ℘[L] (x + ω) - ℘[L] v + L.weierstrassSigma (x + ω + v) * L.weierstrassSigma (x + ω - v) /
        (L.weierstrassSigma (x + ω) ^ 2 * L.weierstrassSigma v ^ 2) =
      ℘[L] x - ℘[L] v + L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v) /
        (L.weierstrassSigma x ^ 2 * L.weierstrassSigma v ^ 2) := by
  have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff x).mp hx
  have hσv : L.weierstrassSigma v ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff v).mp hv
  have h℘ : ℘[L] (x + ω) = ℘[L] x := L.weierstrassP_add_coe x ⟨ω, hω⟩
  have hs1 : L.weierstrassSigma (x + ω + v) =
      -cexp (η * (x + v + ω / 2)) * L.weierstrassSigma (x + v) := by
    rw [show x + ω + v = (x + v) + ω by ring]
    exact hσ (x + v)
  have hs2 : L.weierstrassSigma (x + ω - v) =
      -cexp (η * (x - v + ω / 2)) * L.weierstrassSigma (x - v) := by
    rw [show x + ω - v = (x - v) + ω by ring]
    exact hσ (x - v)
  have hs3 : L.weierstrassSigma (x + ω) = -cexp (η * (x + ω / 2)) * L.weierstrassSigma x := hσ x
  have hexp : cexp (η * (x + v + ω / 2)) * cexp (η * (x - v + ω / 2)) =
      cexp (η * (x + ω / 2)) ^ 2 := by
    rw [← Complex.exp_add, sq, ← Complex.exp_add]
    congr 1
    ring
  have he : cexp (η * (x + ω / 2)) ≠ 0 := Complex.exp_ne_zero _
  rw [h℘, hs1, hs2, hs3]
  have hmul :
      (-cexp (η * (x + v + ω / 2)) * L.weierstrassSigma (x + v)) *
        (-cexp (η * (x - v + ω / 2)) * L.weierstrassSigma (x - v)) =
      cexp (η * (x + ω / 2)) ^ 2 *
        (L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v)) := by
    calc _ = (cexp (η * (x + v + ω / 2)) * cexp (η * (x - v + ω / 2))) *
            (L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v)) := by ring
      _ = _ := by rw [hexp]
  rw [hmul, mul_pow, neg_sq]
  congr 1
  field_simp [he, hσx, hσv]

/-- **Difference formula for Weierstrass $\wp$ in terms of $\sigma$**: for $u, v \notin \Lambda_L$,
$\wp_L(u) - \wp_L(v) = -\frac{\sigma_L(u + v)\,\sigma_L(u - v)}{\sigma_L(u)^2\,\sigma_L(v)^2}$.
-/
theorem weierstrassP_sub_eq_weierstrassSigma (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    ℘[L] u - ℘[L] v =
      -(L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v)) /
        (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2) := by
  classical
  have hσv : L.weierstrassSigma v ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff v).mp hv
  obtain ⟨G₀, hG₀_diff, hF_eq_G₀⟩ := L.weierstrassP_sub_sigma_add_quot_near_zero hv
  let F : ℂ → ℂ := fun x ↦
    ℘[L] x - ℘[L] v +
      L.weierstrassSigma (x + v) * L.weierstrassSigma (x - v) /
        (L.weierstrassSigma x ^ 2 * L.weierstrassSigma v ^ 2)
  let G : ℂ → ℂ := fun x ↦ if x ∈ L.lattice then G₀ 0 else F x
  have hG_zero : DifferentiableAt ℂ G 0 := by
    refine hG₀_diff.congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [G, L.lattice.zero_mem]
    · have hnot : x ∉ L.lattice := fun hmem ↦ hx ⟨hmem, hx0⟩
      simp only [G, hnot, ↓reduceIte]
      exact hF_eq_G₀ x hnot
  have hG_off : ∀ x ∉ L.lattice, DifferentiableAt ℂ G x := fun x hx ↦ by
    have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff x).mp hx
    have hF_diff : DifferentiableAt ℂ F x := by
      have h℘ : DifferentiableAt ℂ (fun t ↦ ℘[L] t) x :=
        (L.analyticOnNhd_weierstrassP x hx).differentiableAt
      have hnum : DifferentiableAt ℂ
          (fun t ↦ L.weierstrassSigma (t + v) * L.weierstrassSigma (t - v)) x :=
        ((L.differentiable_weierstrassSigma.comp (differentiable_id.add_const v) x).mul
          (L.differentiable_weierstrassSigma.comp (differentiable_id.sub_const v) x))
      have hden : DifferentiableAt ℂ
          (fun t ↦ L.weierstrassSigma t ^ 2 * L.weierstrassSigma v ^ 2) x :=
        ((L.differentiable_weierstrassSigma x).pow 2).mul_const _
      exact (h℘.sub (differentiableAt_const _)).add
        (hnum.div hden (mul_ne_zero (pow_ne_zero 2 hσx) (pow_ne_zero 2 hσv)))
    refine hF_diff.congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
    simp [G, show y ∉ L.lattice from hy]
  have hG_per₁ : Function.Periodic G L.ω₁ := fun x ↦ by
    by_cases hx : x ∈ L.lattice
    · simp [G, hx, L.lattice.add_mem hx L.ω₁_mem_lattice]
    · have hx1 : x + L.ω₁ ∉ L.lattice :=
        fun hmem ↦ hx ((L.lattice.add_mem_iff_left L.ω₁_mem_lattice).mp hmem)
      simp only [G, hx, hx1, ↓reduceIte, F]
      exact L.weierstrassP_sub_sigma_shift L.ω₁_mem_lattice hx hv L.weierstrassSigma_add_period₁
  have hG_per₂ : Function.Periodic G L.ω₂ := fun x ↦ by
    by_cases hx : x ∈ L.lattice
    · simp [G, hx, L.lattice.add_mem hx L.ω₂_mem_lattice]
    · have hx2 : x + L.ω₂ ∉ L.lattice :=
        fun hmem ↦ hx ((L.lattice.add_mem_iff_left L.ω₂_mem_lattice).mp hmem)
      simp only [G, hx, hx2, ↓reduceIte, F]
      exact L.weierstrassP_sub_sigma_shift L.ω₂_mem_lattice hx hv L.weierstrassSigma_add_period₂
  have hG_per : ∀ w ∈ L.lattice, Function.Periodic G w := fun w hw ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    exact hG_per₁.int_mul_add_int_mul hG_per₂ m n
  have hG_diff : Differentiable ℂ G := L.differentiable_of_periodic hG_per hG_zero hG_off
  have hG_const : G u = G v :=
    hG_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice G hG_diff.continuous
        fun y w hw ↦ hG_per w hw y).isBounded u v
  have hGv : G v = 0 := by simp [G, hv, F]
  have hGu : G u = 0 := hG_const.trans hGv
  simp only [G, hu, ↓reduceIte, F] at hGu
  linear_combination hGu

/-- **Derivative formula for Weierstrass $\wp'$ in terms of $\sigma$**: for $v \notin \Lambda_L$,
$\wp'_L(v) = -\frac{\sigma_L(2v)}{\sigma_L(v)^4}$. -/
theorem derivWeierstrassP_eq_neg_weierstrassSigma_two_mul (L : PeriodPair) {v : ℂ}
    (hv : v ∉ L.lattice) :
    ℘'[L] v = -(L.weierstrassSigma (2 * v)) / L.weierstrassSigma v ^ 4 := by
  have hσv : L.weierstrassSigma v ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff v).mp hv
  have hlim_lhs : Tendsto (fun u ↦ (℘[L] u - ℘[L] v) / (u - v)) (𝓝[≠] v) (𝓝 (℘'[L] v)) := by
    refine (L.hasDerivAt_weierstrassP hv).tendsto_slope.congr fun u ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hlim_sig : Tendsto (fun u ↦ L.weierstrassSigma (u - v) / (u - v)) (𝓝[≠] v) (𝓝 1) := by
    have hcomp : HasDerivAt (fun u : ℂ ↦ L.weierstrassSigma (u - v)) 1 v := by
      simpa only [Function.comp_def, mul_one] using
        L.hasDerivAt_weierstrassSigma_zero.comp_of_eq v ((hasDerivAt_id' v).sub_const v)
          (sub_self v).symm
    refine hcomp.tendsto_slope.congr fun u ↦ ?_
    rw [slope_def_field, sub_self, L.weierstrassSigma_zero, sub_zero, div_eq_inv_mul]
  have hlim_pref : Tendsto
      (fun u ↦ -(L.weierstrassSigma (u + v) /
        (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2)))
      (𝓝[≠] v)
      (𝓝 (-(L.weierstrassSigma (2 * v) /
        (L.weierstrassSigma v ^ 2 * L.weierstrassSigma v ^ 2)))) := by
    have hden : L.weierstrassSigma v ^ 2 * L.weierstrassSigma v ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hσv) (pow_ne_zero 2 hσv)
    have hcont : ContinuousAt
        (fun u ↦ -(L.weierstrassSigma (u + v) /
          (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2)))
        v := by
      have h1 : Continuous (fun u ↦ L.weierstrassSigma (u + v)) :=
        L.continuous_weierstrassSigma.comp (continuous_id.add continuous_const)
      have h2 : Continuous (fun u ↦ L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2) :=
        (L.continuous_weierstrassSigma.pow 2).mul continuous_const
      exact (h1.continuousAt.div h2.continuousAt hden).neg
    simpa only [show v + v = 2 * v by ring] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun u ↦ (℘[L] u - ℘[L] v) / (u - v)) (𝓝[≠] v)
      (𝓝 (-(L.weierstrassSigma (2 * v) /
        (L.weierstrassSigma v ^ 2 * L.weierstrassSigma v ^ 2)) * 1)) := by
    refine (hlim_pref.mul hlim_sig).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hv)] with u hu
    rw [L.weierstrassP_sub_eq_weierstrassSigma hu hv]
    ring
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [mul_one] at heq
  rw [heq]
  ring

/-! ### Non-Vacuity Witnesses on `PeriodPair.lemniscatic` -/

/-- The lemniscatic period pair `(1, i)` has negative oriented area `-1`, so it directly exercises
the orientation-normalization branch of `PeriodPair.weierstrassSigma`. -/
theorem orientedArea_lemniscatic : PeriodPair.lemniscatic.orientedArea = -1 := by
  simp [orientedArea_def]

/-- Non-vacuity witness: the lemniscatic Weierstrass $\sigma$-function vanishes at $0$. -/
theorem weierstrassSigma_lemniscatic_zero :
    PeriodPair.lemniscatic.weierstrassSigma 0 = 0 :=
  PeriodPair.lemniscatic.weierstrassSigma_zero

/-- Non-vacuity witness: at the half-period $1 / 2$, the lemniscatic Weierstrass $\sigma$-function
is nonzero. -/
theorem weierstrassSigma_lemniscatic_half_ne_zero :
    PeriodPair.lemniscatic.weierstrassSigma (1 / 2) ≠ 0 := by
  rw [ne_eq, PeriodPair.lemniscatic.weierstrassSigma_eq_zero_iff]
  exact PeriodPair.lemniscatic.halfPeriod₁_notMem_lattice

/-- Non-vacuity witness: the derivative of the lemniscatic Weierstrass $\sigma$-function at $0$ is
$1$. -/
theorem deriv_weierstrassSigma_lemniscatic_zero :
    deriv PeriodPair.lemniscatic.weierstrassSigma 0 = 1 :=
  PeriodPair.lemniscatic.deriv_weierstrassSigma_zero

/-- Quarter-turn symmetry witness on the lemniscatic lattice: $\sigma_{\mathbb{Z}[i]}(i z) =
i\,\sigma_{\mathbb{Z}[i]}(z)$ for all $z \in \mathbb{C}$. -/
theorem weierstrassSigma_lemniscatic_I_mul (z : ℂ) :
    PeriodPair.lemniscatic.weierstrassSigma (Complex.I * z) =
      Complex.I * PeriodPair.lemniscatic.weierstrassSigma z := by
  let u : ℂˣ := Units.mk0 Complex.I I_ne_zero
  have hlat : (u • PeriodPair.lemniscatic).lattice = PeriodPair.lemniscatic.lattice := by
    rw [lattice_smul_eq_of_lattice_eq _ lemniscatic_lattice_eq_periodPair_I,
      UpperHalfPlane.lattice_I_smul_periodPair_I, ← lemniscatic_lattice_eq_periodPair_I]
  have h := PeriodPair.lemniscatic.weierstrassSigma_smul u z
  rw [weierstrassSigma_eq_of_lattice_eq hlat] at h
  simpa [u] using h

end PeriodPair

end
