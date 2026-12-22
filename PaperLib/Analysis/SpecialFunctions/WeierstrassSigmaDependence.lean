module

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta

import PaperLib.NumberTheory.ModularForms.WeierstrassQuasiPeriod.TauDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Invariants

/-!
# Invariant Parameterization and Joint Holomorphy of Weierstrass Functions

This module defines canonical invariant-parameterized Weierstrass functions
`Complex.weierstrassSigmaInv`, `Complex.weierstrassZetaInv`, `Complex.weierstrassPInv`, and
`Complex.derivWeierstrassPInv` on `(g₂, g₃, z) : ℂ × ℂ × ℂ` via `PeriodPair.ofInvariants` on
the nonsingular locus $g_2^3 - 27 g_3^2 \neq 0$, and proves (under standard Lean axioms) their
joint complex differentiability, analyticity, and `C^n` smoothness in `(g₂, g₃, z)`, the
$z$-derivative identity $\partial_z \sigma = \zeta \sigma$, and the weighted Euler homogeneity
PDE $4 g_2 \partial_{g_2}\sigma + 6 g_3 \partial_{g_3}\sigma - z \partial_z\sigma + \sigma = 0$.
The proof combines joint holomorphy of $(\tau, w) \mapsto \sigma_{\Lambda_\tau}(w)$ on
$\mathbb{H} \times \mathbb{C}$ with the inverse function theorem applied to
$(c, \tau) \mapsto (c^{-4} g_2(\Lambda_\tau), c^{-6} g_3(\Lambda_\tau))$, whose Jacobian
determinant reduces by Ramanujan's identities to a nonzero multiple of
$E_4^3 - E_6^2 = 1728\,\Delta$.

## Main declarations

* `PeriodPair.g₂_cube_sub_27_mul_g₃_sq_ne_zero`, `PeriodPair.ofInvariants`,
  `PeriodPair.ofInvariants_g₂`, `PeriodPair.ofInvariants_g₃`,
  `PeriodPair.ofInvariants_lattice_eq`: canonical period pair attached to invariants $(g_2, g_3)$.
* `Complex.weierstrassSigmaInv`, `Complex.weierstrassSigmaInv_def`, `Complex.weierstrassZetaInv`,
  `Complex.weierstrassZetaInv_def`, `Complex.weierstrassPInv`, `Complex.weierstrassPInv_def`,
  `Complex.derivWeierstrassPInv`, `Complex.derivWeierstrassPInv_def`: invariant-parameterized
  Weierstrass functions.
* `Complex.weierstrassSigmaInv_eq_of_eq`, `Complex.weierstrassSigmaInv_eq_periodPair`,
  `Complex.weierstrassZetaInv_eq_of_eq`, `Complex.weierstrassZetaInv_eq_periodPair`,
  `Complex.weierstrassPInv_eq_of_eq`, `Complex.weierstrassPInv_eq_periodPair`,
  `Complex.derivWeierstrassPInv_eq_of_eq`, `Complex.derivWeierstrassPInv_eq_periodPair`,
  `Complex.weierstrassSigmaInv_neg`, `Complex.weierstrassSigmaInv_zero`,
  `Complex.weierstrassSigmaInv_eq_zero_iff`, `Complex.weierstrassSigmaInv_smul`: basis
  independence, parity, zero locus, and homogeneity laws.
* `Complex.isOpen_weierstrassDiscriminant_ne_zero`, `Complex.isOpen_weierstrassSigmaInv_ne_zero`,
  `Complex.differentiableOn_weierstrassSigmaInv`, `Complex.contDiffAt_weierstrassSigmaInv`,
  `Complex.analyticAt_weierstrassSigmaInv`, `Complex.differentiableAt_weierstrassSigmaInv`,
  `Complex.differentiable_weierstrassSigmaInv_z`, `Complex.hasDerivAt_weierstrassSigmaInv_z`,
  `Complex.hasDerivAt_weierstrassSigmaInv_z_of_notMem_lattice`,
  `Complex.hasDerivAt_weierstrassSigmaInv_z_zero`: joint regularity and $z$-derivatives of
  $\sigma$.
* `Complex.contDiffAt_weierstrassZetaInv`, `Complex.analyticAt_weierstrassZetaInv`,
  `Complex.differentiableAt_weierstrassZetaInv`, `Complex.contDiffAt_weierstrassPInv`,
  `Complex.analyticAt_weierstrassPInv`, `Complex.differentiableAt_weierstrassPInv`,
  `Complex.contDiffAt_derivWeierstrassPInv`, `Complex.analyticAt_derivWeierstrassPInv`,
  `Complex.differentiableAt_derivWeierstrassPInv`: joint regularity of $\zeta$, $\wp$, $\wp'$.
* `Complex.weierstrassSigmaInv_homogeneity_pde`,
  `Complex.differentiableAt_weierstrassSigmaInv_lemniscatic`,
  `Complex.differentiableAt_weierstrassPInv_lemniscatic`: Euler PDE and lemniscatic witnesses.

## References

* Andrew N. W. Hone, *Casting light on shadow Somos sequences*, arXiv:2111.10905 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped Real UpperHalfPlane

/-! ### Canonical Period Pair from Invariants -/

namespace PeriodPair

/-- Every period pair has nonvanishing invariant discriminant $g_2^3 - 27 g_3^2 \neq 0$. -/
theorem g₂_cube_sub_27_mul_g₃_sq_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  rw [← L.weierstrassCurve_Δ]
  exact L.weierstrassCurve_Δ_ne_zero

/-- Canonical period pair with prescribed Weierstrass invariants $(g_2, g_3)$ on the nonsingular
locus $g_2^3 - 27 g_3^2 \neq 0$. -/
def ofInvariants (g₂ g₃ : ℂ) (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) : PeriodPair :=
  Classical.choose (PeriodPair.exists_g₂_g₃_eq hΔ)

/-- The invariant $g_2$ of `PeriodPair.ofInvariants g₂ g₃ hΔ` is `g₂`. -/
@[simp, grind =]
theorem ofInvariants_g₂ (g₂ g₃ : ℂ) (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    (ofInvariants g₂ g₃ hΔ).g₂ = g₂ :=
  (Classical.choose_spec (PeriodPair.exists_g₂_g₃_eq hΔ)).1

/-- The invariant $g_3$ of `PeriodPair.ofInvariants g₂ g₃ hΔ` is `g₃`. -/
@[simp, grind =]
theorem ofInvariants_g₃ (g₂ g₃ : ℂ) (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    (ofInvariants g₂ g₃ hΔ).g₃ = g₃ :=
  (Classical.choose_spec (PeriodPair.exists_g₂_g₃_eq hΔ)).2

/-- Any period pair with $L.g_2 = g_2$ and $L.g_3 = g_3$ spans the same lattice as
`PeriodPair.ofInvariants g₂ g₃ hΔ`. -/
theorem ofInvariants_lattice_eq {L : PeriodPair} {g₂ g₃ : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (h₂ : L.g₂ = g₂) (h₃ : L.g₃ = g₃) :
    (ofInvariants g₂ g₃ hΔ).lattice = L.lattice :=
  PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq.mpr
    ⟨(ofInvariants_g₂ g₂ g₃ hΔ).trans h₂.symm, (ofInvariants_g₃ g₂ g₃ hΔ).trans h₃.symm⟩

end PeriodPair

/-! ### Invariant-Parameterized Weierstrass Functions -/

namespace Complex

/-- The Weierstrass $\sigma$-function parameterized by the Weierstrass invariants $(g_2, g_3)$
and extended by $0$ off the nonsingular locus $g_2^3 - 27 g_3^2 \neq 0$. -/
def weierstrassSigmaInv (g₂ g₃ z : ℂ) : ℂ :=
  if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
    (PeriodPair.ofInvariants g₂ g₃ hΔ).weierstrassSigma z
  else 0

/-- Defining formula for `Complex.weierstrassSigmaInv`. -/
theorem weierstrassSigmaInv_def (g₂ g₃ z : ℂ) :
    weierstrassSigmaInv g₂ g₃ z = if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
      (PeriodPair.ofInvariants g₂ g₃ hΔ).weierstrassSigma z else 0 := (rfl)

/-- The Weierstrass $\zeta$-function parameterized by the Weierstrass invariants $(g_2, g_3)$
and extended by $0$ off the nonsingular locus $g_2^3 - 27 g_3^2 \neq 0$. -/
def weierstrassZetaInv (g₂ g₃ z : ℂ) : ℂ :=
  if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
    (PeriodPair.ofInvariants g₂ g₃ hΔ).weierstrassZeta z
  else 0

/-- Defining formula for `Complex.weierstrassZetaInv`. -/
theorem weierstrassZetaInv_def (g₂ g₃ z : ℂ) :
    weierstrassZetaInv g₂ g₃ z = if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
      (PeriodPair.ofInvariants g₂ g₃ hΔ).weierstrassZeta z else 0 := (rfl)

/-- The Weierstrass $\wp$-function parameterized by the Weierstrass invariants $(g_2, g_3)$
and extended by $0$ off the nonsingular locus $g_2^3 - 27 g_3^2 \neq 0$. -/
def weierstrassPInv (g₂ g₃ z : ℂ) : ℂ :=
  if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
    ℘[PeriodPair.ofInvariants g₂ g₃ hΔ] z
  else 0

/-- Defining formula for `Complex.weierstrassPInv`. -/
theorem weierstrassPInv_def (g₂ g₃ z : ℂ) :
    weierstrassPInv g₂ g₃ z = if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
      ℘[PeriodPair.ofInvariants g₂ g₃ hΔ] z else 0 := (rfl)

/-- The derivative $\wp'$ of the Weierstrass $\wp$-function parameterized by the invariants
$(g_2, g_3)$ and extended by $0$ off the nonsingular locus $g_2^3 - 27 g_3^2 \neq 0$. -/
def derivWeierstrassPInv (g₂ g₃ z : ℂ) : ℂ :=
  if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
    ℘'[PeriodPair.ofInvariants g₂ g₃ hΔ] z
  else 0

/-- Defining formula for `Complex.derivWeierstrassPInv`. -/
theorem derivWeierstrassPInv_def (g₂ g₃ z : ℂ) :
    derivWeierstrassPInv g₂ g₃ z = if hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 then
      ℘'[PeriodPair.ofInvariants g₂ g₃ hΔ] z else 0 := (rfl)

/-- If a period pair `L` has invariants `L.g₂ = g₂` and `L.g₃ = g₃`, then
`weierstrassSigmaInv g₂ g₃ z = L.weierstrassSigma z`. -/
theorem weierstrassSigmaInv_eq_of_eq {L : PeriodPair} {g₂ g₃ : ℂ} (h₂ : L.g₂ = g₂)
    (h₃ : L.g₃ = g₃) (z : ℂ) :
    weierstrassSigmaInv g₂ g₃ z = L.weierstrassSigma z := by
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := h₂ ▸ h₃ ▸ L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  rw [weierstrassSigmaInv_def, dite_eq_left hΔ]
  exact congrFun (PeriodPair.weierstrassSigma_eq_of_lattice_eq
    (PeriodPair.ofInvariants_lattice_eq hΔ h₂ h₃)) z

/-- For any period pair `L`, `weierstrassSigmaInv L.g₂ L.g₃ z = L.weierstrassSigma z`. -/
@[simp, grind =]
theorem weierstrassSigmaInv_eq_periodPair (L : PeriodPair) (z : ℂ) :
    weierstrassSigmaInv L.g₂ L.g₃ z = L.weierstrassSigma z :=
  weierstrassSigmaInv_eq_of_eq rfl rfl z

/-- If a period pair `L` has invariants `L.g₂ = g₂` and `L.g₃ = g₃`, then
`weierstrassZetaInv g₂ g₃ z = L.weierstrassZeta z`. -/
theorem weierstrassZetaInv_eq_of_eq {L : PeriodPair} {g₂ g₃ : ℂ} (h₂ : L.g₂ = g₂)
    (h₃ : L.g₃ = g₃) (z : ℂ) :
    weierstrassZetaInv g₂ g₃ z = L.weierstrassZeta z := by
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := h₂ ▸ h₃ ▸ L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  rw [weierstrassZetaInv_def, dite_eq_left hΔ]
  exact congrFun (PeriodPair.weierstrassZeta_eq_of_lattice_eq
    (PeriodPair.ofInvariants_lattice_eq hΔ h₂ h₃)) z

/-- For any period pair `L`, `weierstrassZetaInv L.g₂ L.g₃ z = L.weierstrassZeta z`. -/
@[simp, grind =]
theorem weierstrassZetaInv_eq_periodPair (L : PeriodPair) (z : ℂ) :
    weierstrassZetaInv L.g₂ L.g₃ z = L.weierstrassZeta z :=
  weierstrassZetaInv_eq_of_eq rfl rfl z

/-- If a period pair `L` has invariants `L.g₂ = g₂` and `L.g₃ = g₃`, then
`weierstrassPInv g₂ g₃ z = ℘[L] z`. -/
theorem weierstrassPInv_eq_of_eq {L : PeriodPair} {g₂ g₃ : ℂ} (h₂ : L.g₂ = g₂)
    (h₃ : L.g₃ = g₃) (z : ℂ) :
    weierstrassPInv g₂ g₃ z = ℘[L] z := by
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := h₂ ▸ h₃ ▸ L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  rw [weierstrassPInv_def, dite_eq_left hΔ]
  exact congrFun (PeriodPair.weierstrassP_eq_of_lattice_eq
    (PeriodPair.ofInvariants_lattice_eq hΔ h₂ h₃)) z

/-- For any period pair `L`, `weierstrassPInv L.g₂ L.g₃ z = ℘[L] z`. -/
@[simp, grind =]
theorem weierstrassPInv_eq_periodPair (L : PeriodPair) (z : ℂ) :
    weierstrassPInv L.g₂ L.g₃ z = ℘[L] z :=
  weierstrassPInv_eq_of_eq rfl rfl z

/-- If a period pair `L` has invariants `L.g₂ = g₂` and `L.g₃ = g₃`, then
`derivWeierstrassPInv g₂ g₃ z = ℘'[L] z`. -/
theorem derivWeierstrassPInv_eq_of_eq {L : PeriodPair} {g₂ g₃ : ℂ} (h₂ : L.g₂ = g₂)
    (h₃ : L.g₃ = g₃) (z : ℂ) :
    derivWeierstrassPInv g₂ g₃ z = ℘'[L] z := by
  have hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := h₂ ▸ h₃ ▸ L.g₂_cube_sub_27_mul_g₃_sq_ne_zero
  rw [derivWeierstrassPInv_def, dite_eq_left hΔ]
  exact congrFun (PeriodPair.derivWeierstrassP_eq_of_lattice_eq
    (PeriodPair.ofInvariants_lattice_eq hΔ h₂ h₃)) z

/-- For any period pair `L`, `derivWeierstrassPInv L.g₂ L.g₃ z = ℘'[L] z`. -/
@[simp, grind =]
theorem derivWeierstrassPInv_eq_periodPair (L : PeriodPair) (z : ℂ) :
    derivWeierstrassPInv L.g₂ L.g₃ z = ℘'[L] z :=
  derivWeierstrassPInv_eq_of_eq rfl rfl z

/-- Oddness of `Complex.weierstrassSigmaInv` in `z`. -/
@[simp, grind =]
theorem weierstrassSigmaInv_neg (g₂ g₃ z : ℂ) :
    weierstrassSigmaInv g₂ g₃ (-z) = -weierstrassSigmaInv g₂ g₃ z := by
  rw [weierstrassSigmaInv_def, weierstrassSigmaInv_def]
  split_ifs with hΔ <;> simp [PeriodPair.weierstrassSigma_neg]

/-- Vanishing of `Complex.weierstrassSigmaInv` at `z = 0`. -/
@[simp, grind =]
theorem weierstrassSigmaInv_zero (g₂ g₃ : ℂ) : weierstrassSigmaInv g₂ g₃ 0 = 0 := by
  rw [weierstrassSigmaInv_def]
  split_ifs with hΔ <;> simp [PeriodPair.weierstrassSigma_zero]

/-- Exact zero locus of `Complex.weierstrassSigmaInv` on the nonsingular discriminant locus. -/
theorem weierstrassSigmaInv_eq_zero_iff {g₂ g₃ : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (z : ℂ) :
    weierstrassSigmaInv g₂ g₃ z = 0 ↔ z ∈ (PeriodPair.ofInvariants g₂ g₃ hΔ).lattice := by
  rw [weierstrassSigmaInv_def, dite_eq_left hΔ]
  exact (PeriodPair.ofInvariants g₂ g₃ hΔ).weierstrassSigma_eq_zero_iff z

/-- Weighted scaling homogeneity of `Complex.weierstrassSigmaInv` under `c : ℂˣ`:
$\sigma(c^{-4} g_2, c^{-6} g_3, c z) = c\,\sigma(g_2, g_3, z)$. -/
theorem weierstrassSigmaInv_smul (c : ℂˣ) (g₂ g₃ z : ℂ) :
    weierstrassSigmaInv ((c : ℂ)⁻¹ ^ 4 * g₂) ((c : ℂ)⁻¹ ^ 6 * g₃) ((c : ℂ) * z) =
      (c : ℂ) * weierstrassSigmaInv g₂ g₃ z := by
  have hΔ_iff : ((c : ℂ)⁻¹ ^ 4 * g₂) ^ 3 - 27 * ((c : ℂ)⁻¹ ^ 6 * g₃) ^ 2 ≠ 0 ↔
      g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 := by
    have hfac : ((c : ℂ)⁻¹ ^ 4 * g₂) ^ 3 - 27 * ((c : ℂ)⁻¹ ^ 6 * g₃) ^ 2 =
        (c : ℂ)⁻¹ ^ 12 * (g₂ ^ 3 - 27 * g₃ ^ 2) := by ring
    rw [hfac, ne_eq, mul_eq_zero, or_iff_right (pow_ne_zero 12 (inv_ne_zero c.ne_zero))]
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · set L := PeriodPair.ofInvariants g₂ g₃ hΔ
    have h2 : (c • L).g₂ = (c : ℂ)⁻¹ ^ 4 * g₂ := by
      rw [PeriodPair.g₂_smul, PeriodPair.ofInvariants_g₂]; ring
    have h3 : (c • L).g₃ = (c : ℂ)⁻¹ ^ 6 * g₃ := by
      rw [PeriodPair.g₃_smul, PeriodPair.ofInvariants_g₃]; ring
    rw [weierstrassSigmaInv_eq_of_eq h2 h3 ((c : ℂ) * z), L.weierstrassSigma_smul c z,
      weierstrassSigmaInv_def, dite_eq_left hΔ]
  · have hΔ' : ¬(((c : ℂ)⁻¹ ^ 4 * g₂) ^ 3 - 27 * ((c : ℂ)⁻¹ ^ 6 * g₃) ^ 2 ≠ 0) :=
      mt hΔ_iff.mp hΔ
    simp only [weierstrassSigmaInv_def, hΔ, hΔ', ↓reduceDIte, mul_zero]

/-! ### Joint Holomorphy of Theta, Period-Pair Sigma, and the Invariant Map -/

private lemma jacobiOddTheta_prod_differentiableOn :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (UpperHalfPlane.ofComplex p.1).jacobiOddTheta p.2)
      {p : ℂ × ℂ | 0 < p.1.im} := by
  intro p hp
  have hopen : IsOpen {q : ℂ × ℂ | 0 < q.1.im} :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.preimage continuous_fst
  have h1 : DifferentiableAt ℂ
      (fun r : ℂ × ℂ ↦ cexp (π * I * r.1 / 4 + π * I * (r.2 + 1 / 2))) p := by fun_prop
  let Larg : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ + (1 / 2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have harg : HasFDerivAt (fun r : ℂ × ℂ ↦ (r.2 + (1 + r.1) / 2, r.1)) Larg p := by
    rw [show (fun r : ℂ × ℂ ↦ (r.2 + (1 + r.1) / 2, r.1)) = fun r ↦ Larg r + (1 / 2, 0) by
      funext r; ext <;> simp [Larg]; ring]
    exact Larg.hasFDerivAt.add_const ((1 / 2 : ℂ), (0 : ℂ))
  have hθ : DifferentiableAt ℂ (fun r : ℂ × ℂ ↦ jacobiTheta₂ (r.2 + (1 + r.1) / 2) r.1) p := by
    simpa only [Function.comp_def] using
      ((hasFDerivAt_jacobiTheta₂ (p.2 + (1 + p.1) / 2) hp).comp p harg).differentiableAt
  refine ((h1.fun_mul hθ).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hq, UpperHalfPlane.jacobiOddTheta_def]

private lemma deriv_jacobiOddTheta_zero_differentiableOn :
    DifferentiableOn ℂ (fun τ : ℂ ↦ deriv (UpperHalfPlane.ofComplex τ).jacobiOddTheta 0)
      {τ : ℂ | 0 < τ.im} := by
  let Θ : ℂ × ℂ → ℂ := fun p ↦ (UpperHalfPlane.ofComplex p.1).jacobiOddTheta p.2
  have hopen : IsOpen {p : ℂ × ℂ | 0 < p.1.im} :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.preimage continuous_fst
  have hΘ_cd : ContDiffOn ℂ (⊤ : WithTop ℕ∞) Θ {p : ℂ × ℂ | 0 < p.1.im} :=
    jacobiOddTheta_prod_differentiableOn.contDiffOn_of_finiteDimensional hopen
  intro τ₀ hτ₀
  have hfderiv : DifferentiableAt ℂ (fderiv ℂ Θ) (τ₀, 0) :=
    ((hΘ_cd.contDiffAt (hopen.mem_nhds hτ₀)).fderiv_right (m := (1 : WithTop ℕ∞))
      le_top).differentiableAt one_ne_zero
  have hcomp : DifferentiableAt ℂ (fun t : ℂ ↦ fderiv ℂ Θ (t, 0) (0, 1)) τ₀ :=
    (hfderiv.comp τ₀ (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))).clm_apply
      (differentiableAt_const ((0 : ℂ), (1 : ℂ)))
  refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hτ₀] with t ht
  have hΘ_at : DifferentiableAt ℂ Θ (t, 0) :=
    jacobiOddTheta_prod_differentiableOn.differentiableAt (hopen.mem_nhds (show 0 < t.im from ht))
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using
    (hΘ_at.hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_right t (0 : ℂ))).hasDerivAt.deriv

private lemma weierstrassSigma_periodPair_eq_of_im_pos {τ w : ℂ} (_hτ : 0 < τ.im) :
    (UpperHalfPlane.ofComplex τ).periodPair.weierstrassSigma w =
      cexp ((UpperHalfPlane.ofComplex τ).eta1 / 2 * w ^ 2) *
        (UpperHalfPlane.ofComplex τ).jacobiOddTheta w /
        deriv (UpperHalfPlane.ofComplex τ).jacobiOddTheta 0 := by
  let τℍ : ℍ := UpperHalfPlane.ofComplex τ
  change τℍ.periodPair.weierstrassSigma w = _
  have hpos : 0 < τℍ.periodPair.orientedArea :=
    (PeriodPair.orientedArea_periodPair τℍ).symm ▸ τℍ.im_pos
  rw [τℍ.periodPair.weierstrassSigma_eq_of_orientedArea_pos hpos w]
  dsimp only
  have hτ_eq : (⟨τℍ.periodPair.ω₁ / τℍ.periodPair.ω₂,
      τℍ.periodPair.orientedArea_pos_iff.mp hpos⟩ : ℍ) = τℍ := by ext; simp
  have hη : τℍ.periodPair.quasiPeriod ⟨τℍ.periodPair.ω₂, τℍ.periodPair.ω₂_mem_lattice⟩ =
      τℍ.eta1 := by
    rw [UpperHalfPlane.eta1_def]; congr 1; ext; exact UpperHalfPlane.periodPair_ω₂ τℍ
  rw [hτ_eq, hη, UpperHalfPlane.periodPair_ω₂]
  simp only [one_mul, mul_one, div_one, τℍ]

private lemma weierstrassSigma_periodPair_prod_differentiableOn :
    DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ (UpperHalfPlane.ofComplex p.1).periodPair.weierstrassSigma p.2)
      {p : ℂ × ℂ | 0 < p.1.im} := by
  have hopen : IsOpen {p : ℂ × ℂ | 0 < p.1.im} :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.preimage continuous_fst
  have hη_diff : DifferentiableOn ℂ (fun τ : ℂ ↦ (UpperHalfPlane.ofComplex τ).eta1)
      {τ : ℂ | 0 < τ.im} := fun τ hτ ↦ by
    have hτ' : DifferentiableAt ℂ (fun t : ℂ ↦ (UpperHalfPlane.ofComplex t).eta1) τ := by
      simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hτ] using
        (UpperHalfPlane.hasDerivAt_eta1 ⟨τ, hτ⟩).differentiableAt
    exact hτ'.differentiableWithinAt
  intro p hp
  have hη_p : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (UpperHalfPlane.ofComplex q.1).eta1) p :=
    (hη_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp)).comp p
      differentiableAt_fst
  have hexp_p : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ cexp ((UpperHalfPlane.ofComplex q.1).eta1 / 2 * q.2 ^ 2)) p := by
    simp_rw [div_eq_mul_inv]
    exact ((hη_p.fun_mul (differentiableAt_const (2 : ℂ)⁻¹)).fun_mul
      (differentiableAt_snd.fun_pow 2)).cexp
  have hθ_p : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ (UpperHalfPlane.ofComplex q.1).jacobiOddTheta q.2) p :=
    jacobiOddTheta_prod_differentiableOn.differentiableAt (hopen.mem_nhds hp)
  have hd_p : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ deriv (UpperHalfPlane.ofComplex q.1).jacobiOddTheta 0) p :=
    (deriv_jacobiOddTheta_zero_differentiableOn.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp)).comp p differentiableAt_fst
  have hd_ne : deriv (UpperHalfPlane.ofComplex p.1).jacobiOddTheta 0 ≠ 0 :=
    UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero (UpperHalfPlane.ofComplex p.1)
  have hquot : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ cexp ((UpperHalfPlane.ofComplex q.1).eta1 / 2 * q.2 ^ 2) *
        (UpperHalfPlane.ofComplex q.1).jacobiOddTheta q.2 /
        deriv (UpperHalfPlane.ofComplex q.1).jacobiOddTheta 0) p := by
    simp_rw [div_eq_mul_inv]
    exact (hexp_p.fun_mul hθ_p).fun_mul (hd_p.fun_inv hd_ne)
  refine (hquot.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact weierstrassSigma_periodPair_eq_of_im_pos hq

private def invMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1⁻¹ ^ 4 * (UpperHalfPlane.ofComplex p.2).periodPair.g₂,
   p.1⁻¹ ^ 6 * (UpperHalfPlane.ofComplex p.2).periodPair.g₃)

private def linEquiv2x2 (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun q := ((d * q.1 - b * q.2) / (a * d - b * c), (-c * q.1 + a * q.2) / (a * d - b * c))
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by
    ext <;> dsimp
    · rw [show d * (a * p.1 + b * p.2) - b * (c * p.1 + d * p.2) =
          p.1 * (a * d - b * c) by ring, mul_div_cancel_right₀ _ hdet]
    · rw [show -c * (a * p.1 + b * p.2) + a * (c * p.1 + d * p.2) =
          p.2 * (a * d - b * c) by ring, mul_div_cancel_right₀ _ hdet]
  right_inv q := by
    ext <;> dsimp
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        show a * (d * q.1 - b * q.2) + b * (-c * q.1 + a * q.2) =
          q.1 * (a * d - b * c) by ring, mul_div_cancel_right₀ _ hdet]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        show c * (d * q.1 - b * q.2) + d * (-c * q.1 + a * q.2) =
          q.2 * (a * d - b * c) by ring, mul_div_cancel_right₀ _ hdet]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma ramanujan_det_ne_zero (τ : ℍ) :
    -4 * τ.periodPair.g₂ * τ.dotG3 + 6 * τ.periodPair.g₃ * τ.dotG2 ≠ 0 := by
  have hg2 := UpperHalfPlane.g₂_periodPair τ
  have hg3 := UpperHalfPlane.g₃_periodPair τ
  have hd2 := τ.dotG2_eq_ramanujan
  have hd3 := τ.dotG3_eq_ramanujan
  have hdisc : (ModularForm.E₄ τ) ^ 3 - (ModularForm.E₆ τ) ^ 2 =
      1728 * ModularForm.discriminant τ := by
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring
  have hval : -4 * τ.periodPair.g₂ * τ.dotG3 + 6 * τ.periodPair.g₃ * τ.dotG2 =
      2 * π * I * (64 * (π : ℂ) ^ 10 / 81) * (1728 * ModularForm.discriminant τ) := by
    rw [hg2, hg3, hd2, hd3, ← hdisc]; ring
  rw [hval]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero)
    (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 10 hpi)) (by norm_num)))
    (mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero τ))

private lemma hasDerivAt_inv_pow {k : ℕ} {c : ℂ} (hc : c ≠ 0) :
    HasDerivAt (fun x : ℂ ↦ x⁻¹ ^ k) (-(k : ℂ) * c⁻¹ ^ (k + 1)) c := by
  have h1 : HasDerivAt (fun x : ℂ ↦ (x ^ k)⁻¹) (-(k * c ^ (k - 1)) / (c ^ k) ^ 2) c := by
    convert (hasDerivAt_pow k c).inv (pow_ne_zero k hc) using 1
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ inv_pow x k)).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
    have hpow : (c ^ (m + 1)) ^ 2 = c ^ (m + 2) * c ^ m := by ring
    rw [Nat.add_sub_cancel, hpow, ← neg_mul, mul_div_mul_right _ _ (pow_ne_zero m hc),
      div_eq_mul_inv, inv_pow, Nat.cast_add, Nat.cast_one]

private lemma hasFDerivAt_invMap {c : ℂ} (hc : c ≠ 0) (τ : ℍ) :
    ∃ J : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasFDerivAt invMap (J : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (c, (τ : ℂ)) := by
  have hc4 := (hasDerivAt_inv_pow (k := 4) hc).comp_hasFDerivAt (c, (τ : ℂ))
    (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hc6 := (hasDerivAt_inv_pow (k := 6) hc).comp_hasFDerivAt (c, (τ : ℂ))
    (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hg2_f := (UpperHalfPlane.hasDerivAt_g2 τ).comp_hasFDerivAt (c, (τ : ℂ))
    (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hg3_f := (UpperHalfPlane.hasDerivAt_g3 τ).comp_hasFDerivAt (c, (τ : ℂ))
    (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  set a : ℂ := -(4 : ℂ) * c⁻¹ ^ 5 * τ.periodPair.g₂
  set b : ℂ := c⁻¹ ^ 4 * τ.dotG2
  set c' : ℂ := -(6 : ℂ) * c⁻¹ ^ 7 * τ.periodPair.g₃
  set d : ℂ := c⁻¹ ^ 6 * τ.dotG3
  have hdet : a * d - b * c' ≠ 0 := by
    have heq : a * d - b * c' =
        c⁻¹ ^ 11 * (-4 * τ.periodPair.g₂ * τ.dotG3 + 6 * τ.periodPair.g₃ * τ.dotG2) := by
      dsimp [a, b, c', d]; ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 11 (inv_ne_zero hc)) (ramanujan_det_ne_zero τ)
  refine ⟨linEquiv2x2 a b c' d hdet, ?_⟩
  refine ((hc4.fun_mul hg2_f).prodMk (hc6.fun_mul hg3_f)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  ext <;> simp [linEquiv2x2, a, b, c', d] <;> ring

private lemma invMap_differentiableOn :
    DifferentiableOn ℂ invMap {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < p.2.im} := by
  rintro ⟨c, t⟩ ⟨hc, ht⟩
  obtain ⟨J, hJ⟩ := hasFDerivAt_invMap hc ⟨t, ht⟩
  exact hJ.differentiableAt.differentiableWithinAt

private lemma exists_local_branch_weierstrassSigmaInv {g₂₀ g₃₀ : ℂ}
    (hΔ : g₂₀ ^ 3 - 27 * g₃₀ ^ 2 ≠ 0) :
    ∃ ψ : ℂ × ℂ → ℂ × ℂ, ContDiffAt ℂ (⊤ : WithTop ℕ∞) ψ (g₂₀, g₃₀) ∧
      ∀ᶠ q in 𝓝 (g₂₀, g₃₀), (ψ q).1 ≠ 0 ∧ 0 < (ψ q).2.im ∧
        ∀ z : ℂ, weierstrassSigmaInv q.1 q.2 z =
          (ψ q).1 * (UpperHalfPlane.ofComplex (ψ q).2).periodPair.weierstrassSigma
            (z / (ψ q).1) := by
  let L₀ := PeriodPair.ofInvariants g₂₀ g₃₀ hΔ
  obtain ⟨c₀, τ₀, hlat₀⟩ := L₀.exists_lattice_eq_smul_periodPair
  have hW_open : IsOpen {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < p.2.im} :=
    isOpen_compl_singleton.prod UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hp₀_mem : ((c₀ : ℂ), (τ₀ : ℂ)) ∈ {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < p.2.im} :=
    ⟨c₀.ne_zero, τ₀.im_pos⟩
  have hΦ_eq : invMap ((c₀ : ℂ), (τ₀ : ℂ)) = (g₂₀, g₃₀) := by
    obtain ⟨hg2, hg3⟩ := PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hlat₀
    simp only [invMap, UpperHalfPlane.ofComplex_apply]
    ext
    · rw [← PeriodPair.ofInvariants_g₂ g₂₀ g₃₀ hΔ]; change _ = L₀.g₂
      rw [hg2, PeriodPair.g₂_smul]; ring
    · rw [← PeriodPair.ofInvariants_g₃ g₂₀ g₃₀ hΔ]; change _ = L₀.g₃
      rw [hg3, PeriodPair.g₃_smul]; ring
  have hΦ_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) invMap ((c₀ : ℂ), (τ₀ : ℂ)) :=
    (invMap_differentiableOn.contDiffOn_of_finiteDimensional hW_open).contDiffAt
      (hW_open.mem_nhds hp₀_mem)
  obtain ⟨J, hJ⟩ := hasFDerivAt_invMap c₀.ne_zero τ₀
  have hψ_cd := hΦ_cd.to_localInverse hJ (by simp)
  let ψ := hΦ_cd.localInverse hJ (by simp)
  rw [hΦ_eq] at hψ_cd
  have h_right : ∀ᶠ q in 𝓝 (g₂₀, g₃₀), invMap (ψ q) = q := by
    simpa [hΦ_eq, ψ, ContDiffAt.localInverse] using
      (hΦ_cd.hasStrictFDerivAt hJ (by simp)).eventually_right_inverse
  have h_memW : ∀ᶠ q in 𝓝 (g₂₀, g₃₀), ψ q ∈ {p : ℂ × ℂ | p.1 ≠ 0 ∧ 0 < p.2.im} := by
    have htend : Tendsto ψ (𝓝 (g₂₀, g₃₀)) (𝓝 ((c₀ : ℂ), (τ₀ : ℂ))) := by
      simpa [hΦ_eq, ψ, ContDiffAt.localInverse] using
        (hΦ_cd.hasStrictFDerivAt hJ (by simp)).localInverse_tendsto
    exact htend.eventually (hW_open.mem_nhds hp₀_mem)
  refine ⟨ψ, hψ_cd, ?_⟩
  filter_upwards [h_right, h_memW] with q hq_inv ⟨hc_ne, hτ_im⟩
  refine ⟨hc_ne, hτ_im, fun z ↦ ?_⟩
  let u : ℂˣ := Units.mk0 (ψ q).1 hc_ne
  let τ : ℍ := UpperHalfPlane.ofComplex (ψ q).2
  have h2 : (u • τ.periodPair).g₂ = q.1 := by
    rw [PeriodPair.g₂_smul]
    simpa [invMap, u, τ, div_eq_mul_inv, inv_pow, mul_comm] using congrArg Prod.fst hq_inv
  have h3 : (u • τ.periodPair).g₃ = q.2 := by
    rw [PeriodPair.g₃_smul]
    simpa [invMap, u, τ, div_eq_mul_inv, inv_pow, mul_comm] using congrArg Prod.snd hq_inv
  rw [weierstrassSigmaInv_eq_of_eq h2 h3 z]
  conv_lhs => rw [← mul_div_cancel₀ z hc_ne]
  exact τ.periodPair.weierstrassSigma_smul u (z / (u : ℂ))

/-! ### Joint Smoothness, Analyticity, and Derivatives in `(g₂, g₃, z)` -/

/-- The nonsingular Weierstrass discriminant locus $\{(g_2, g_3, z) \in \mathbb{C}^3 \mid
g_2^3 - 27 g_3^2 \neq 0\}$ is open in $\mathbb{C}^3$. -/
theorem isOpen_weierstrassDiscriminant_ne_zero :
    IsOpen {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0} :=
  isOpen_compl_singleton.preimage (by fun_prop)

/-- `Complex.weierstrassSigmaInv` is jointly complex differentiable on the nonsingular locus
$\{(g_2, g_3, z) \in \mathbb{C}^3 \mid g_2^3 - 27 g_3^2 \neq 0\}$. -/
theorem differentiableOn_weierstrassSigmaInv :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0} := by
  rintro ⟨g₂₀, g₃₀, z₀⟩ hΔ₀
  obtain ⟨ψ, hψ_cd, hψ_ev⟩ := exists_local_branch_weierstrassSigmaInv hΔ₀
  let F_base : ℂ × ℂ → ℂ := fun p ↦ (UpperHalfPlane.ofComplex p.1).periodPair.weierstrassSigma p.2
  have hopen_im : IsOpen {p : ℂ × ℂ | 0 < p.1.im} :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.preimage continuous_fst
  let G : ℂ × ℂ × ℂ → ℂ := fun p ↦
    (ψ (p.1, p.2.1)).1 * F_base ((ψ (p.1, p.2.1)).2, p.2.2 / (ψ (p.1, p.2.1)).1)
  have hψ_comp : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ ψ (p.1, p.2.1)) (g₂₀, g₃₀, z₀) :=
    (hψ_cd.differentiableAt (by simp)).comp (g₂₀, g₃₀, z₀) (by fun_prop)
  have hc_diff : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ (ψ (p.1, p.2.1)).1) (g₂₀, g₃₀, z₀) :=
    hψ_comp.fst
  have hdiv_diff : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ ↦ p.2.2 / (ψ (p.1, p.2.1)).1) (g₂₀, g₃₀, z₀) := by
    simp_rw [div_eq_mul_inv]
    exact differentiableAt_snd.snd.fun_mul (hc_diff.fun_inv hψ_ev.self_of_nhds.1)
  have hF_diff : DifferentiableAt ℂ F_base
      ((ψ (g₂₀, g₃₀)).2, z₀ / (ψ (g₂₀, g₃₀)).1) :=
    weierstrassSigma_periodPair_prod_differentiableOn.differentiableAt
      (hopen_im.mem_nhds hψ_ev.self_of_nhds.2.1)
  have hF_comp : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ ↦ F_base ((ψ (p.1, p.2.1)).2, p.2.2 / (ψ (p.1, p.2.1)).1))
      (g₂₀, g₃₀, z₀) := by
    simpa only [Function.comp_def] using hF_diff.comp (g₂₀, g₃₀, z₀)
      (hψ_comp.snd.prodMk hdiv_diff)
  have hG_diff : DifferentiableAt ℂ G (g₂₀, g₃₀, z₀) := hc_diff.fun_mul hF_comp
  have hev_eq : (fun p : ℂ × ℂ × ℂ ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2) =ᶠ[𝓝 (g₂₀, g₃₀, z₀)]
      G := by
    have hcont : ContinuousAt (fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.1)) (g₂₀, g₃₀, z₀) := by fun_prop
    filter_upwards [hcont.tendsto.eventually hψ_ev] with p hp
    exact hp.2.2 p.2.2
  exact (hG_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- `Complex.weierstrassSigmaInv` is `C^n` for every `n : WithTop ℕ∞` (including `C^ω`) at every
point $(g_2, g_3, z)$ with $g_2^3 - 27 g_3^2 \neq 0$. -/
theorem contDiffAt_weierstrassSigmaInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun p : ℂ × ℂ × ℂ ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (differentiableOn_weierstrassSigmaInv.contDiffOn_of_finiteDimensional
    isOpen_weierstrassDiscriminant_ne_zero).contDiffAt
    (isOpen_weierstrassDiscriminant_ne_zero.mem_nhds hΔ)

/-- `Complex.weierstrassSigmaInv` is jointly complex analytic at every point $(g_2, g_3, z)$ with
$g_2^3 - 27 g_3^2 \neq 0$. -/
theorem analyticAt_weierstrassSigmaInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (contDiffAt_weierstrassSigmaInv (n := (⊤ : WithTop ℕ∞)) hΔ).analyticAt

/-- `Complex.weierstrassSigmaInv` is jointly complex differentiable at every point $(g_2, g_3, z)$
with $g_2^3 - 27 g_3^2 \neq 0$. -/
theorem differentiableAt_weierstrassSigmaInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  differentiableOn_weierstrassSigmaInv.differentiableAt
    (isOpen_weierstrassDiscriminant_ne_zero.mem_nhds hΔ)

/-- For fixed $(g_2, g_3) \in \mathbb{C}^2$, the map $z \mapsto \sigma(g_2, g_3, z)$ is entire on
$\mathbb{C}$. -/
theorem differentiable_weierstrassSigmaInv_z (g₂ g₃ : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ weierstrassSigmaInv g₂ g₃ z) := by
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · convert (PeriodPair.ofInvariants g₂ g₃ hΔ).differentiable_weierstrassSigma using 1
    ext z; rw [weierstrassSigmaInv_def, dite_eq_left hΔ]
  · convert differentiable_const (0 : ℂ) using 1
    ext z; rw [weierstrassSigmaInv_def, dite_eq_right hΔ]

/-- Partial $z$-derivative of `Complex.weierstrassSigmaInv` away from the lattice:
$\partial_z \sigma(g_2, g_3, z) = \zeta(g_2, g_3, z)\,\sigma(g_2, g_3, z)$. -/
theorem hasDerivAt_weierstrassSigmaInv_z_of_notMem_lattice {g₂ g₃ z : ℂ}
    (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hz : z ∉ (PeriodPair.ofInvariants g₂ g₃ hΔ).lattice) :
    HasDerivAt (fun w : ℂ ↦ weierstrassSigmaInv g₂ g₃ w)
      (weierstrassZetaInv g₂ g₃ z * weierstrassSigmaInv g₂ g₃ z) z := by
  set L := PeriodPair.ofInvariants g₂ g₃ hΔ
  have hσ_eq : ∀ w : ℂ, weierstrassSigmaInv g₂ g₃ w = L.weierstrassSigma w := fun w ↦ by
    rw [weierstrassSigmaInv_def, dite_eq_left hΔ]
  have hζ_z : weierstrassZetaInv g₂ g₃ z = L.weierstrassZeta z := by
    rw [weierstrassZetaInv_def, dite_eq_left hΔ]
  simp_rw [hσ_eq, hζ_z]
  exact L.hasDerivAt_weierstrassSigma_of_notMem_lattice hz

/-- Partial $z$-derivative of `Complex.weierstrassSigmaInv` wherever $\sigma(g_2, g_3, z) \neq 0$:
$\partial_z \sigma(g_2, g_3, z) = \zeta(g_2, g_3, z)\,\sigma(g_2, g_3, z)$. -/
theorem hasDerivAt_weierstrassSigmaInv_z {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ weierstrassSigmaInv g₂ g₃ w)
      (weierstrassZetaInv g₂ g₃ z * weierstrassSigmaInv g₂ g₃ z) z :=
  hasDerivAt_weierstrassSigmaInv_z_of_notMem_lattice hΔ
    (mt (weierstrassSigmaInv_eq_zero_iff hΔ z).mpr hσ)

/-- At $z = 0$ on the nonsingular locus, `Complex.weierstrassSigmaInv` has $z$-derivative $1$. -/
theorem hasDerivAt_weierstrassSigmaInv_z_zero {g₂ g₃ : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ weierstrassSigmaInv g₂ g₃ w) 1 0 := by
  convert (PeriodPair.ofInvariants g₂ g₃ hΔ).hasDerivAt_weierstrassSigma_zero using 1
  ext w; rw [weierstrassSigmaInv_def, dite_eq_left hΔ]

/-- The locus $\{(g_2, g_3, z) \in \mathbb{C}^3 \mid g_2^3 - 27 g_3^2 \neq 0 \land
\sigma(g_2, g_3, z) \neq 0\}$ is open in $\mathbb{C}^3$. -/
theorem isOpen_weierstrassSigmaInv_ne_zero :
    IsOpen {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0 ∧
      weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨g₂, g₃, z⟩ ⟨hΔ, hσ⟩
  have h1 : {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0} ∈ 𝓝 (g₂, g₃, z) :=
    isOpen_weierstrassDiscriminant_ne_zero.mem_nhds hΔ
  have h2 : {p : ℂ × ℂ × ℂ | weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0} ∈ 𝓝 (g₂, g₃, z) :=
    (differentiableAt_weierstrassSigmaInv hΔ).continuousAt.eventually_ne hσ
  exact Filter.inter_mem h1 h2

private lemma differentiableAt_partial_z_of_differentiableOn {f : ℂ × ℂ × ℂ → ℂ}
    {Ω : Set (ℂ × ℂ × ℂ)} (hΩ : IsOpen Ω) (hf_cd : ContDiffOn ℂ (⊤ : WithTop ℕ∞) f Ω) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ fderiv ℂ f p (0, 0, 1)) Ω := by
  intro p hp
  have hd : DifferentiableAt ℂ (fderiv ℂ f) p :=
    ((hf_cd.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (m := (1 : WithTop ℕ∞))
      le_top).differentiableAt one_ne_zero
  exact (hd.clm_apply
    (differentiableAt_const ((0 : ℂ), (0 : ℂ), (1 : ℂ)))).differentiableWithinAt

private lemma hasDerivAt_slice_z {f : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ}
    (hf : DifferentiableAt ℂ f p) :
    HasDerivAt (fun w : ℂ ↦ f (p.1, p.2.1, w)) (fderiv ℂ f p (0, 0, 1)) p.2.2 := by
  have hcurve : HasDerivAt (fun w : ℂ ↦ (p.1, p.2.1, w)) (0, 0, 1) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  simpa only [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt p.2.2 hcurve

private lemma differentiableOn_partial_z_eq {f g : ℂ × ℂ × ℂ → ℂ}
    {Ω : Set (ℂ × ℂ × ℂ)} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (hfg : ∀ q ∈ Ω, HasDerivAt (fun w : ℂ ↦ f (q.1, q.2.1, w)) (g q) q.2.2) :
    DifferentiableOn ℂ g Ω := by
  have hd := differentiableAt_partial_z_of_differentiableOn hΩ
    (hf.contDiffOn_of_finiteDimensional hΩ)
  intro p hp
  refine ((hd.differentiableAt (hΩ.mem_nhds hp)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hΩ.mem_nhds hp] with q hq
  exact ((hasDerivAt_slice_z (hf.differentiableAt (hΩ.mem_nhds hq))).unique (hfg q hq)).symm

private lemma differentiableOn_weierstrassZetaInv :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassZetaInv p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0 ∧
        weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0} := by
  let Ω := {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0 ∧
    weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0}
  let σ : ℂ × ℂ × ℂ → ℂ := fun p ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2
  have hσ_diff : DifferentiableOn ℂ σ Ω :=
    differentiableOn_weierstrassSigmaInv.mono fun _ hp ↦ hp.1
  have hd_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ fderiv ℂ σ p (0, 0, 1)) Ω :=
    differentiableAt_partial_z_of_differentiableOn isOpen_weierstrassSigmaInv_ne_zero
      (hσ_diff.contDiffOn_of_finiteDimensional isOpen_weierstrassSigmaInv_ne_zero)
  intro p hp
  have hquot : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ fderiv ℂ σ q (0, 0, 1) / σ q) p := by
    simp_rw [div_eq_mul_inv]
    exact (hd_diff.differentiableAt (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds hp)).fun_mul
      ((hσ_diff.differentiableAt
        (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds hp)).fun_inv hp.2)
  refine (hquot.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_weierstrassSigmaInv_ne_zero.mem_nhds hp] with q ⟨hqΔ, hqσ⟩
  have heq := (hasDerivAt_slice_z (hσ_diff.differentiableAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hqΔ, hqσ⟩))).unique
    (hasDerivAt_weierstrassSigmaInv_z hqΔ hqσ)
  change fderiv ℂ σ q (0, 0, 1) = weierstrassZetaInv q.1 q.2.1 q.2.2 * σ q at heq
  rw [heq, mul_div_cancel_right₀ _ hqσ]

/-- `Complex.weierstrassZetaInv` is `C^n` for every `n : WithTop ℕ∞` (including `C^ω`) wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem contDiffAt_weierstrassZetaInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun p : ℂ × ℂ × ℂ ↦ weierstrassZetaInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (differentiableOn_weierstrassZetaInv.contDiffOn_of_finiteDimensional
    isOpen_weierstrassSigmaInv_ne_zero).contDiffAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hΔ, hσ⟩)

/-- `Complex.weierstrassZetaInv` is jointly complex analytic wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem analyticAt_weierstrassZetaInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassZetaInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (contDiffAt_weierstrassZetaInv (n := (⊤ : WithTop ℕ∞)) hΔ hσ).analyticAt

/-- `Complex.weierstrassZetaInv` is jointly complex differentiable wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem differentiableAt_weierstrassZetaInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassZetaInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  differentiableOn_weierstrassZetaInv.differentiableAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hΔ, hσ⟩)

private lemma differentiableOn_weierstrassPInv :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassPInv p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0 ∧
        weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0} := by
  refine differentiableOn_partial_z_eq isOpen_weierstrassSigmaInv_ne_zero
    differentiableOn_weierstrassZetaInv.fun_neg fun q ⟨hqΔ, hqσ⟩ ↦ ?_
  have hq_not : q.2.2 ∉ (PeriodPair.ofInvariants q.1 q.2.1 hqΔ).lattice :=
    mt (weierstrassSigmaInv_eq_zero_iff hqΔ q.2.2).mpr hqσ
  rw [show (fun w : ℂ ↦ -weierstrassZetaInv q.1 q.2.1 w) =
      fun w ↦ -(PeriodPair.ofInvariants q.1 q.2.1 hqΔ).weierstrassZeta w from
      funext fun w ↦ by rw [weierstrassZetaInv_def, dite_eq_left hqΔ],
    show weierstrassPInv q.1 q.2.1 q.2.2 = ℘[PeriodPair.ofInvariants q.1 q.2.1 hqΔ] q.2.2 from
      by rw [weierstrassPInv_def, dite_eq_left hqΔ]]
  exact (((PeriodPair.ofInvariants q.1 q.2.1 hqΔ).hasDerivAt_weierstrassZeta
    hq_not).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (neg_neg _)

/-- `Complex.weierstrassPInv` is `C^n` for every `n : WithTop ℕ∞` (including `C^ω`) wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem contDiffAt_weierstrassPInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun p : ℂ × ℂ × ℂ ↦ weierstrassPInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (differentiableOn_weierstrassPInv.contDiffOn_of_finiteDimensional
    isOpen_weierstrassSigmaInv_ne_zero).contDiffAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hΔ, hσ⟩)

/-- `Complex.weierstrassPInv` is jointly complex analytic wherever $g_2^3 - 27 g_3^2 \neq 0$ and
$\sigma(g_2, g_3, z) \neq 0$. -/
theorem analyticAt_weierstrassPInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassPInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (contDiffAt_weierstrassPInv (n := (⊤ : WithTop ℕ∞)) hΔ hσ).analyticAt

/-- `Complex.weierstrassPInv` is jointly complex differentiable wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem differentiableAt_weierstrassPInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassPInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  differentiableOn_weierstrassPInv.differentiableAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hΔ, hσ⟩)

private lemma differentiableOn_derivWeierstrassPInv :
    DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ derivWeierstrassPInv p.1 p.2.1 p.2.2)
      {p : ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0 ∧
        weierstrassSigmaInv p.1 p.2.1 p.2.2 ≠ 0} := by
  refine differentiableOn_partial_z_eq isOpen_weierstrassSigmaInv_ne_zero
    differentiableOn_weierstrassPInv fun q ⟨hqΔ, hqσ⟩ ↦ ?_
  have hq_not : q.2.2 ∉ (PeriodPair.ofInvariants q.1 q.2.1 hqΔ).lattice :=
    mt (weierstrassSigmaInv_eq_zero_iff hqΔ q.2.2).mpr hqσ
  convert (PeriodPair.ofInvariants q.1 q.2.1 hqΔ).hasDerivAt_weierstrassP hq_not using 1
  · ext w; rw [weierstrassPInv_def, dite_eq_left hqΔ]
  · rw [derivWeierstrassPInv_def, dite_eq_left hqΔ]

/-- `Complex.derivWeierstrassPInv` is `C^n` for every `n : WithTop ℕ∞` (including `C^ω`) wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem contDiffAt_derivWeierstrassPInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun p : ℂ × ℂ × ℂ ↦ derivWeierstrassPInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (differentiableOn_derivWeierstrassPInv.contDiffOn_of_finiteDimensional
    isOpen_weierstrassSigmaInv_ne_zero).contDiffAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hΔ, hσ⟩)

/-- `Complex.derivWeierstrassPInv` is jointly complex analytic wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem analyticAt_derivWeierstrassPInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ derivWeierstrassPInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  (contDiffAt_derivWeierstrassPInv (n := (⊤ : WithTop ℕ∞)) hΔ hσ).analyticAt

/-- `Complex.derivWeierstrassPInv` is jointly complex differentiable wherever
$g_2^3 - 27 g_3^2 \neq 0$ and $\sigma(g_2, g_3, z) \neq 0$. -/
theorem differentiableAt_derivWeierstrassPInv {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0)
    (hσ : weierstrassSigmaInv g₂ g₃ z ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ derivWeierstrassPInv p.1 p.2.1 p.2.2) (g₂, g₃, z) :=
  differentiableOn_derivWeierstrassPInv.differentiableAt
    (isOpen_weierstrassSigmaInv_ne_zero.mem_nhds ⟨hΔ, hσ⟩)

/-! ### Weighted Euler Homogeneity PDE and Non-Vacuity Witnesses -/

/-- **Weighted Euler homogeneity PDE for Weierstrass $\sigma$**: on the nonsingular locus
$g_2^3 - 27 g_3^2 \neq 0$,
$4 g_2 \frac{\partial \sigma}{\partial g_2} + 6 g_3 \frac{\partial \sigma}{\partial g_3}
  - z \frac{\partial \sigma}{\partial z} + \sigma = 0$. -/
theorem weierstrassSigmaInv_homogeneity_pde {g₂ g₃ z : ℂ} (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    4 * g₂ * deriv (fun x : ℂ ↦ weierstrassSigmaInv x g₃ z) g₂ +
      6 * g₃ * deriv (fun y : ℂ ↦ weierstrassSigmaInv g₂ y z) g₃ -
      z * deriv (fun w : ℂ ↦ weierstrassSigmaInv g₂ g₃ w) z +
      weierstrassSigmaInv g₂ g₃ z = 0 := by
  let F : ℂ × ℂ × ℂ → ℂ := fun p ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2
  have hF : DifferentiableAt ℂ F (g₂, g₃, z) := differentiableAt_weierstrassSigmaInv hΔ
  let L : ℂ × ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ F (g₂, g₃, z)
  have h1 : deriv (fun x : ℂ ↦ weierstrassSigmaInv x g₃ z) g₂ = L (1, 0, 0) := by
    simpa only [Function.comp_def, id_eq] using (hF.hasFDerivAt.comp_hasDerivAt g₂
      ((hasDerivAt_id g₂).prodMk
        ((hasDerivAt_const g₂ g₃).prodMk (hasDerivAt_const g₂ z)))).deriv
  have h2 : deriv (fun y : ℂ ↦ weierstrassSigmaInv g₂ y z) g₃ = L (0, 1, 0) := by
    simpa only [Function.comp_def, id_eq] using (hF.hasFDerivAt.comp_hasDerivAt g₃
      ((hasDerivAt_const g₃ g₂).prodMk
        ((hasDerivAt_id g₃).prodMk (hasDerivAt_const g₃ z)))).deriv
  have h3 : deriv (fun w : ℂ ↦ weierstrassSigmaInv g₂ g₃ w) z = L (0, 0, 1) := by
    simpa only [Function.comp_def, id_eq] using (hF.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z g₂).prodMk
        ((hasDerivAt_const z g₃).prodMk (hasDerivAt_id z)))).deriv
  let γ : ℂ → ℂ × ℂ × ℂ := fun c ↦ (c⁻¹ ^ 4 * g₂, c⁻¹ ^ 6 * g₃, c * z)
  have hγ1 : HasDerivAt (fun c : ℂ ↦ c⁻¹ ^ 4 * g₂) (-4 * g₂) 1 := by
    simpa using (hasDerivAt_inv_pow (k := 4) one_ne_zero).mul_const g₂
  have hγ2 : HasDerivAt (fun c : ℂ ↦ c⁻¹ ^ 6 * g₃) (-6 * g₃) 1 := by
    simpa using (hasDerivAt_inv_pow (k := 6) one_ne_zero).mul_const g₃
  have hγ3 : HasDerivAt (fun c : ℂ ↦ c * z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).mul_const z
  have hγ : HasDerivAt γ (-4 * g₂, -6 * g₃, z) 1 := hγ1.prodMk (hγ2.prodMk hγ3)
  have hγ_at_1 : γ 1 = (g₂, g₃, z) := by simp [γ]
  have hF_at_1 : HasFDerivAt F L (γ 1) := by rw [hγ_at_1]; exact hF.hasFDerivAt
  have hcomp_lhs : HasDerivAt (fun c : ℂ ↦ F (γ c)) (L (-4 * g₂, -6 * g₃, z)) 1 := by
    simpa only [Function.comp_def] using hF_at_1.comp_hasDerivAt 1 hγ
  have hmul : HasDerivAt (fun c : ℂ ↦ c * weierstrassSigmaInv g₂ g₃ z)
      (weierstrassSigmaInv g₂ g₃ z) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).mul_const (weierstrassSigmaInv g₂ g₃ z)
  have hcomp_rhs : HasDerivAt (fun c : ℂ ↦ F (γ c)) (weierstrassSigmaInv g₂ g₃ z) 1 := by
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with c hc
    exact weierstrassSigmaInv_smul (Units.mk0 c hc) g₂ g₃ z
  have hlin : L (-4 * g₂, -6 * g₃, z) =
      (-4 * g₂) * L (1, 0, 0) + (-6 * g₃) * L (0, 1, 0) + z * L (0, 0, 1) := by
    have hvec : (-4 * g₂, -6 * g₃, z) =
        (-4 * g₂) • (1, 0, 0) + (-6 * g₃) • (0, 1, 0) + z • (0, 0, 1) := by ext <;> simp
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  have heq := hcomp_lhs.unique hcomp_rhs
  rw [hlin, ← h1, ← h2, ← h3] at heq
  linear_combination -heq

/-- Non-vacuity witness: `Complex.weierstrassSigmaInv` is jointly complex differentiable at the
lemniscatic point `(L.g₂, L.g₃, 1 / 2)` where `L = PeriodPair.lemniscatic`. -/
theorem differentiableAt_weierstrassSigmaInv_lemniscatic :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassSigmaInv p.1 p.2.1 p.2.2)
      (PeriodPair.lemniscatic.g₂, PeriodPair.lemniscatic.g₃, 1 / 2) :=
  differentiableAt_weierstrassSigmaInv PeriodPair.lemniscatic.g₂_cube_sub_27_mul_g₃_sq_ne_zero

/-- Non-vacuity witness: `Complex.weierstrassPInv` is jointly complex differentiable at the
lemniscatic point `(L.g₂, L.g₃, 1 / 2)`, where `σ` is nonzero. -/
theorem differentiableAt_weierstrassPInv_lemniscatic :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ weierstrassPInv p.1 p.2.1 p.2.2)
      (PeriodPair.lemniscatic.g₂, PeriodPair.lemniscatic.g₃, 1 / 2) := by
  refine differentiableAt_weierstrassPInv
    PeriodPair.lemniscatic.g₂_cube_sub_27_mul_g₃_sq_ne_zero ?_
  rw [weierstrassSigmaInv_eq_periodPair]
  exact PeriodPair.weierstrassSigma_lemniscatic_half_ne_zero

end Complex

end
