module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import PaperLib.Analysis.PDE.TorusElliptic.Operator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Torus Sobolev Embeddings and Compactness of Elliptic Resolvents

This module develops the functional-analytic torus bridge and compact Sobolev embedding theory for
homogeneous elliptic differential operators `HomogEllipticOp N m` on the `N`-torus
`𝕋^N = (ℝ / 2πℤ)^N`:

1. **Canonical carriers and Fourier bridge (`L2Torus`, `Torus`, `CTorus`, `TorusSobolev`)**:
   identifies `TorusSobolev N 0` isometrically with `L2Torus N = L²((-π, π)^N)` via the
   sign-twisted unitary `torusL2Equiv N`, descends continuous `2π`-periodic functions to
   `CTorus N = C(𝕋^N, ℂ)` via `toCTorus`, and develops supercritical (`s > N / 2`) continuous
   Fourier synthesis `evalTorus`.
2. **Elliptic operator domains vs Sobolev spaces**: shows that for `τ ≥ 0`, `g ∈ L2Torus N` lies
   in `InOperatorDomain A τ g` iff `g ∈ InSobolevSpace N (τ * m) g` iff `g` admits a
   representative in `TorusSobolev N (τ * m)`.
3. **Compactness and smoothness of `D^α (Â + I)^{-τ}`**: for
   `(multiOrder α : ℝ) / m + N / (2m) < τ`, constructs
   `ellipticDerivResolventCLM A α hτ : L2Torus N →L[ℂ] CTorus N`, proves it is compact via
   finite-mode truncations over `PeriodicBox.modeBox N K`, proves `C^k` smoothness and termwise
   differentiation of `evalTorus` and `(Â + I)^{-τ} g` for `(k : ℝ) + N / 2 < s`, and supplies
   concrete positive and borderline sharpness witnesses for `-Δ`.

## Main definitions

* `PaperLib.TorusElliptic.L2Torus`, `PaperLib.TorusElliptic.Torus`,
  `PaperLib.TorusElliptic.CTorus`, `PaperLib.TorusElliptic.TorusSobolev`,
  `PaperLib.TorusElliptic.torusQuot`, `PaperLib.TorusElliptic.toCTorus`: torus carriers, quotient
  projection, and continuous periodic descent.
* `PaperLib.TorusElliptic.torusFourierCoeff`, `PaperLib.TorusElliptic.torusL2Equiv`,
  `PaperLib.TorusElliptic.evalTorus`: torus Fourier coefficients, unitary `H^0 ≃ₗᵢ L²` bridge, and
  supercritical Fourier synthesis.
* `PaperLib.TorusElliptic.InOperatorDomain`, `PaperLib.TorusElliptic.InSobolevSpace`,
  `PaperLib.TorusElliptic.ellipticDerivResolventCLM`: elliptic operator domain, Sobolev membership,
  and continuous resolvent-derivative operator `L2Torus N →L[ℂ] CTorus N`.

## Main results

* `PaperLib.TorusElliptic.inOperatorDomain_iff_inSobolevSpace`,
  `PaperLib.TorusElliptic.inSobolevSpace_iff_exists_torusSobolev`: equivalence of elliptic
  operator domains and periodic Sobolev spaces.
* `PaperLib.TorusElliptic.summable_multiPow_sq_mul_symbol_add_one_rpow`,
  `PaperLib.TorusElliptic.norm_ellipticDerivResolventCLM_le`,
  `PaperLib.TorusElliptic.exists_norm_ellipticDerivResolventCLM_le`,
  `PaperLib.TorusElliptic.isCompactOperator_ellipticDerivResolventCLM`: Rellich compactness of
  `D^α (Â + I)^{-τ} : L²(𝕋^N) → C(𝕋^N)` and explicit quantitative norm bound.
* `PaperLib.TorusElliptic.contDiff_evalTorus_of_lt`,
  `PaperLib.TorusElliptic.multiPartialOp_evalTorus`,
  `PaperLib.TorusElliptic.multiPartialOp_resolvent_eq`: `C^k` regularity and termwise
  differentiation, plus sharpness witnesses `isCompactOperator_negLaplacian_resolvent_dim1`,
  `not_summable_negLaplacianOp_borderline_dim1`, and
  `not_summable_negLaplacianOp_borderline_dim2`.

## References

* L. Hörmander, *Linear Partial Differential Operators*, Springer, 1963.
* M. Ruzhansky and V. Turunen, *Pseudo-Differential Operators and Symmetries*, Birkhäuser, 2009.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010.
* P. Auscher and J. M. Martell, "Weighted norm inequalities, off-diagonal estimates and elliptic
  operators. Part I", *Adv. Math.* 212 (2006), 225–276.
* O. T. Muhiddinova, *Inverse problem for a subdiffusion equation with the Caputo derivative*,
  arXiv:2204.00355 (2022) (CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Real

namespace PaperLib.TorusElliptic

/-! ### 1. Canonical Carriers, Quotient Map, and Fourier Bridge -/

section CarriersAndQuotient

/-- The complex `L²` space on the fundamental torus box `torusBox N = (-π, π)^N`. -/
abbrev L2Torus (N : ℕ) := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (torusBox N))

/-- The topological `N`-torus `(ℝ / 2πℤ)^N` with period `2π` in each coordinate. -/
abbrev Torus (N : ℕ) := Fin N → AddCircle (2 * Real.pi)

/-- The Banach space of continuous complex-valued functions on `Torus N`. -/
abbrev CTorus (N : ℕ) := BoundedContinuousFunction (Torus N) ℂ

/-- The periodic Sobolev space `Hˢ` on the `2π`-periodic `N`-torus. -/
abbrev TorusSobolev (N : ℕ) (s : ℝ) :=
  PeriodicBox.PeriodicBoxSobolev (fun _ : Fin N ↦ 2 * Real.pi) s

/-- The canonical quotient projection `ℝ^N → Torus N` reducing each coordinate modulo `2π`. -/
def torusQuot {N : ℕ} (x : Fin N → ℝ) : Torus N := fun j ↦ (x j : AddCircle (2 * Real.pi))

theorem torusQuot_def {N : ℕ} (x : Fin N → ℝ) :
    torusQuot x = fun j ↦ (x j : AddCircle (2 * Real.pi)) := by rfl

/-- The quotient projection `torusQuot` is continuous. -/
theorem continuous_torusQuot {N : ℕ} : Continuous (torusQuot (N := N)) :=
  continuous_pi fun j ↦ (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_apply j)

/-- The quotient projection `torusQuot` is surjective. -/
theorem surjective_torusQuot {N : ℕ} : Function.Surjective (torusQuot (N := N)) := fun z ↦
  ⟨fun j ↦ Quotient.out (z j), funext fun j ↦ Quotient.out_eq (z j)⟩

/-- `torusQuot` is `2π`-periodic in each coordinate. -/
theorem torusQuot_periodic {N : ℕ} : IsTwoPiPeriodic (torusQuot (N := N)) := by
  rw [isTwoPiPeriodic_iff]
  intro x k; ext j
  change (((x j + 2 * Real.pi * (k j : ℝ) : ℝ) : AddCircle (2 * Real.pi))) =
    (x j : AddCircle (2 * Real.pi))
  rw [AddCircle.coe_add, mul_comm (2 * Real.pi) (k j : ℝ), ← zsmul_eq_mul,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Two points in `ℝ^N` map to the same point of `Torus N` iff they differ by `2πk`. -/
theorem torusQuot_eq_torusQuot_iff {N : ℕ} {x y : Fin N → ℝ} :
    torusQuot x = torusQuot y ↔ ∃ k : Fin N → ℤ, y = fun j ↦ x j + 2 * Real.pi * (k j : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · choose k hk using fun j ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h j).symm)
    exact ⟨k, funext fun j ↦ by have hkj := hk j; rw [zsmul_eq_mul] at hkj; linarith⟩
  · subst hk; exact ((isTwoPiPeriodic_iff _).1 torusQuot_periodic x k).symm

/-- `torusQuot` is a topological quotient map onto `Torus N`. -/
theorem isQuotientMap_torusQuot {N : ℕ} : IsQuotientMap (torusQuot (N := N)) := by
  have h : IsOpenQuotientMap (Pi.map fun _ : Fin N ↦
      (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) :=
    IsOpenQuotientMap.piMap fun _ ↦
      QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples (2 * Real.pi))
  exact h.isQuotientMap

/-- Descend a continuous `2π`-periodic function `u : (Fin N → ℝ) → ℂ` to `CTorus N`. -/
def toCTorus {N : ℕ} (u : (Fin N → ℝ) → ℂ) (hu : Continuous u) (hper : IsTwoPiPeriodic u) :
    CTorus N :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hfac : Function.FactorsThrough u (torusQuot (N := N)) := fun x y h ↦ by
    obtain ⟨k, rfl⟩ := torusQuot_eq_torusQuot_iff.1 h
    exact ((isTwoPiPeriodic_iff u).1 hper x k).symm
  BoundedContinuousFunction.mkOfCompact
    (isQuotientMap_torusQuot.lift (f := ⟨torusQuot, continuous_torusQuot⟩) ⟨u, hu⟩ hfac)

@[simp, grind =] theorem toCTorus_apply {N : ℕ} (u : (Fin N → ℝ) → ℂ) (hu : Continuous u)
    (hper : IsTwoPiPeriodic u) (x : Fin N → ℝ) :
    toCTorus u hu hper (torusQuot x) = u x := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hfac : Function.FactorsThrough u (torusQuot (N := N)) := fun a b h ↦ by
    obtain ⟨k, rfl⟩ := torusQuot_eq_torusQuot_iff.1 h
    exact ((isTwoPiPeriodic_iff u).1 hper a k).symm
  change BoundedContinuousFunction.mkOfCompact
    (isQuotientMap_torusQuot.lift (f := ⟨torusQuot, continuous_torusQuot⟩) ⟨u, hu⟩ hfac)
    (torusQuot x) = u x
  rw [BoundedContinuousFunction.mkOfCompact_apply]
  exact DFunLike.congr_fun
    (isQuotientMap_torusQuot.lift_comp (f := ⟨torusQuot, continuous_torusQuot⟩) ⟨u, hu⟩ hfac) x

/-- Pointwise norm of `u` at `x` is bounded by `‖toCTorus u hu hper‖`. -/
theorem norm_apply_le_norm_toCTorus {N : ℕ} (u : (Fin N → ℝ) → ℂ) (hu : Continuous u)
    (hper : IsTwoPiPeriodic u) (x : Fin N → ℝ) : ‖u x‖ ≤ ‖toCTorus u hu hper‖ := by
  rw [← toCTorus_apply u hu hper x]; exact BoundedContinuousFunction.norm_coe_le_norm _ _

/-- Uniform norm bound for `toCTorus`: if `∀ x, ‖u x‖ ≤ C`, then `‖toCTorus u hu hper‖ ≤ C`. -/
theorem norm_toCTorus_le {N : ℕ} {u : (Fin N → ℝ) → ℂ} (hu : Continuous u)
    (hper : IsTwoPiPeriodic u) {C : ℝ} (hC : ∀ x : Fin N → ℝ, ‖u x‖ ≤ C) :
    ‖toCTorus u hu hper‖ ≤ C :=
  BoundedContinuousFunction.norm_le_of_nonempty.2 fun z ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusQuot z; rw [toCTorus_apply]; exact hC x

/-- Exact supremum norm formula: `‖toCTorus u hu hper‖ = ⨆ x, ‖u x‖`. -/
theorem norm_toCTorus_eq {N : ℕ} (u : (Fin N → ℝ) → ℂ) (hu : Continuous u)
    (hper : IsTwoPiPeriodic u) : ‖toCTorus u hu hper‖ = ⨆ x : Fin N → ℝ, ‖u x‖ := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm, ← surjective_torusQuot.iSup_comp]
  exact iSup_congr fun x ↦ by rw [toCTorus_apply]

end CarriersAndQuotient

section FourierBridge

private theorem boxVol_two_pi (N : ℕ) :
    PeriodicBox.boxVol (fun _ : Fin N ↦ 2 * Real.pi) = (2 * Real.pi) ^ N := by
  rw [PeriodicBox.boxVol_eq_prod fun _ ↦ Real.two_pi_pos]; simp

private theorem freqSq_two_pi {N : ℕ} (n : Fin N → ℤ) :
    PeriodicBox.freqSq (fun _ : Fin N ↦ 2 * Real.pi) n = ∑ j : Fin N, (n j : ℝ) ^ 2 := by
  rw [PeriodicBox.freqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PeriodicBox.freq_of_pos Real.two_pi_pos]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'; field_simp [hpi]

private theorem normWeight_two_pi_sq {N : ℕ} (s : ℝ) (n : Fin N → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin N ↦ 2 * Real.pi) s n ^ 2 =
      (2 * Real.pi) ^ N * (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ s := by
  rw [PeriodicBox.normWeight_sq, boxVol_two_pi, freqSq_two_pi]

private theorem zpow_neg_one_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]; norm_num

private theorem boxChar_neg_pi_pi {N : ℕ} (n : Fin N → ℤ) (x : Fin N → ℝ) :
    PeriodicBox.boxChar (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi) n x =
      (-1 : ℂ) ^ (∑ j : Fin N, n j) * torusChar n x := by
  rw [PeriodicBox.boxChar_def, torusChar_def]
  have hfreq (j : Fin N) :
      PeriodicBox.freq (fun _ : Fin N ↦ Real.pi - -Real.pi) n j = (n j : ℝ) := by
    rw [PeriodicBox.freq_of_pos (by linarith [Real.pi_pos])]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    rw [sub_neg_eq_add, ← two_mul]; field_simp [hpi]
  have hsum : (∑ j : Fin N, PeriodicBox.freq (fun _ : Fin N ↦ Real.pi - -Real.pi) n j *
      (x j - -Real.pi)) =
      ((∑ j : Fin N, n j : ℤ) : ℝ) * Real.pi + ∑ j : Fin N, (n j : ℝ) * x j := by
    simp_rw [hfreq, sub_neg_eq_add, mul_add, Finset.sum_add_distrib, Int.cast_sum, Finset.sum_mul]
    ring
  rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hexp : Complex.exp (Complex.I * (((∑ j : Fin N, n j : ℤ) : ℝ) * Real.pi : ℝ)) =
      (-1 : ℂ) ^ (∑ j : Fin N, n j) := by
    rw [show Complex.I * (((∑ j : Fin N, n j : ℤ) : ℝ) * Real.pi : ℝ) =
      ((∑ j : Fin N, n j : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [hexp]

/-- The `n`-th Fourier coefficient of `f : (Fin N → ℝ) → ℂ` on `torusBox N`. -/
def torusFourierCoeff {N : ℕ} (f : (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) : ℂ :=
  (((2 * Real.pi) ^ N : ℝ) : ℂ)⁻¹ *
    ∫ x in torusBox N, f x * Complex.exp (-Complex.I * ∑ j, (n j : ℝ) * x j)

theorem torusFourierCoeff_def {N : ℕ} (f : (Fin N → ℝ) → ℂ) (n : Fin N → ℤ) :
    torusFourierCoeff f n =
      (((2 * Real.pi) ^ N : ℝ) : ℂ)⁻¹ *
        ∫ x in torusBox N, f x * Complex.exp (-Complex.I * ∑ j, (n j : ℝ) * x j) := by rfl

/-- Almost-everywhere equal functions on `torusBox N` have the same torus Fourier coefficients. -/
theorem torusFourierCoeff_congr_ae {N : ℕ} {f g : (Fin N → ℝ) → ℂ}
    (h : f =ᵐ[volume.restrict (torusBox N)] g) (n : Fin N → ℤ) :
    torusFourierCoeff f n = torusFourierCoeff g n := by
  rw [torusFourierCoeff_def, torusFourierCoeff_def]
  congr 1; exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem torusFourierCoeff_eq_sign_boxFourierCoeff {N : ℕ} (f : (Fin N → ℝ) → ℂ)
    (n : Fin N → ℤ) :
    torusFourierCoeff f n =
      (-1 : ℂ) ^ (∑ j : Fin N, n j) *
        PeriodicBox.boxFourierCoeff (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi) f n := by
  have hvol : PeriodicBox.boxVol (fun _ : Fin N ↦ Real.pi - -Real.pi) = (2 * Real.pi) ^ N := by
    rw [PeriodicBox.boxVol_eq_prod fun _ ↦ by linarith [Real.pi_pos]]
    simp [sub_neg_eq_add, two_mul]
  rw [torusFourierCoeff_def, PeriodicBox.boxFourierCoeff_def, hvol, ← torusBox_def]
  have hint :
      (∫ x in torusBox N, f x * starRingEnd ℂ
        (PeriodicBox.boxChar (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi) n x)) =
      (-1 : ℂ) ^ (∑ j : Fin N, n j) *
        ∫ x in torusBox N, f x * Complex.exp (-Complex.I * ∑ j, (n j : ℝ) * x j) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_torusBox N) fun x _ ↦ ?_
    rw [boxChar_neg_pi_pi, map_mul, map_zpow₀, map_neg, map_one, starRingEnd_torusChar,
      torusChar_neg_eq]
    ring
  rw [hint]
  calc (((2 * Real.pi) ^ N : ℝ) : ℂ)⁻¹ *
        ∫ x in torusBox N, f x * Complex.exp (-Complex.I * ∑ j, (n j : ℝ) * x j)
      = ((-1 : ℂ) ^ (∑ j : Fin N, n j) * (-1 : ℂ) ^ (∑ j : Fin N, n j)) *
          ((((2 * Real.pi) ^ N : ℝ) : ℂ)⁻¹ *
            ∫ x in torusBox N, f x * Complex.exp (-Complex.I * ∑ j, (n j : ℝ) * x j)) := by
          rw [zpow_neg_one_mul_self, one_mul]
    _ = (-1 : ℂ) ^ (∑ j : Fin N, n j) *
          ((((2 * Real.pi) ^ N : ℝ) : ℂ)⁻¹ *
            ((-1 : ℂ) ^ (∑ j : Fin N, n j) *
              ∫ x in torusBox N, f x * Complex.exp (-Complex.I * ∑ j, (n j : ℝ) * x j))) := by
          ring

private theorem two_pi_eq_pi_sub_neg_pi (N : ℕ) :
    (fun _ : Fin N ↦ 2 * Real.pi) = (fun _ : Fin N ↦ Real.pi - -Real.pi) :=
  funext fun _ ↦ by ring

private theorem boxDomain_neg_pi_pi (N : ℕ) :
    PeriodicBox.boxDomain (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi) = torusBox N :=
  (torusBox_def N).symm

private def sobolevCastLength {N : ℕ} {L₁ L₂ : Fin N → ℝ} (hL : L₁ = L₂) (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev L₁ s ≃ₗᵢ[ℂ] PeriodicBox.PeriodicBoxSobolev L₂ s where
  toFun u := ⟨u.coeff, hL ▸ u.memℓp⟩
  invFun u := ⟨u.coeff, hL.symm ▸ u.memℓp⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' _ := by subst hL; rfl

private theorem sobolevCastLength_coeff {N : ℕ} {L₁ L₂ : Fin N → ℝ} (hL : L₁ = L₂) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev L₁ s) (n : Fin N → ℤ) :
    (sobolevCastLength hL s u).coeff n = u.coeff n := rfl

private theorem sobolevCastLength_symm_coeff {N : ℕ} {L₁ L₂ : Fin N → ℝ} (hL : L₁ = L₂) (s : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev L₂ s) (n : Fin N → ℤ) :
    ((sobolevCastLength hL s).symm u).coeff n = u.coeff n := rfl

private def torusSignTwist (N : ℕ) (s : ℝ) : TorusSobolev N s ≃ₗᵢ[ℂ] TorusSobolev N s where
  toFun u := ⟨fun n ↦ (-1 : ℂ) ^ (∑ j : Fin N, n j) * u.coeff n, u.memℓp.mono' fun _ ↦ by
    simp only [norm_smul, Real.norm_eq_abs, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, le_rfl]⟩
  invFun u := ⟨fun n ↦ (-1 : ℂ) ^ (∑ j : Fin N, n j) * u.coeff n, u.memℓp.mono' fun _ ↦ by
    simp only [norm_smul, Real.norm_eq_abs, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, le_rfl]⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp [mul_left_comm]
  left_inv _ := by ext n; dsimp only; rw [← mul_assoc, zpow_neg_one_mul_self, one_mul]
  right_inv _ := by ext n; dsimp only; rw [← mul_assoc, zpow_neg_one_mul_self, one_mul]
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PeriodicBox.norm_sq_eq_tsum, PeriodicBox.norm_sq_eq_tsum]
    congr 1; refine tsum_congr fun n ↦ ?_; congr 2
    change ‖(-1 : ℂ) ^ (∑ j : Fin N, n j) * u.coeff n‖ = ‖u.coeff n‖
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private theorem torusSignTwist_coeff {N : ℕ} {s : ℝ} (u : TorusSobolev N s) (n : Fin N → ℤ) :
    (torusSignTwist N s u).coeff n = (-1 : ℂ) ^ (∑ j : Fin N, n j) * u.coeff n := rfl

private theorem torusSignTwist_symm_coeff {N : ℕ} {s : ℝ} (u : TorusSobolev N s) (n : Fin N → ℤ) :
    ((torusSignTwist N s).symm u).coeff n = (-1 : ℂ) ^ (∑ j : Fin N, n j) * u.coeff n := rfl

private theorem toLp_coeFn_self {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ)
    (hf : MemLp (f : α → ℂ) 2 μ) : hf.toLp (f : α → ℂ) = f := Lp.ext hf.coeFn_toLp

private def lpCastMeasure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ where
  toFun f := (by simpa [← h] using Lp.memLp f : MemLp (f : α → ℂ) 2 μ₂).toLp (f : α → ℂ)
  invFun g := (by simpa [h] using Lp.memLp g : MemLp (g : α → ℂ) 2 μ₁).toLp (g : α → ℂ)
  map_add' _ _ := by subst h; simp only [toLp_coeFn_self]
  map_smul' _ _ := by subst h; simp only [toLp_coeFn_self, RingHom.id_apply]
  left_inv _ := by subst h; simp only [toLp_coeFn_self]
  right_inv _ := by subst h; simp only [toLp_coeFn_self]
  norm_map' _ := by subst h; simp only [toLp_coeFn_self]; rfl

private theorem coeFn_lpCastMeasure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) : (lpCastMeasure h f : α → ℂ) =ᵐ[μ₂] f :=
  (by simpa [← h] using Lp.memLp f : MemLp (f : α → ℂ) 2 μ₂).coeFn_toLp

private theorem coeFn_lpCastMeasure_symm {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) (g : Lp ℂ 2 μ₂) : ((lpCastMeasure h).symm g : α → ℂ) =ᵐ[μ₁] g :=
  (by simpa [h] using Lp.memLp g : MemLp (g : α → ℂ) 2 μ₁).coeFn_toLp

private theorem ae_eq_of_measure_eq {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (h : μ₁ = μ₂) {f g : α → ℂ} (hf : f =ᵐ[μ₁] g) : f =ᵐ[μ₂] g := by subst h; exact hf

/-- Isometric linear equivalence `TorusSobolev N 0 ≃ₗᵢ[ℂ] L2Torus N` sending `u` to the `L²`
function on `(-π, π)^N` with `torusFourierCoeff (torusL2Equiv N u) n = u.coeff n`. -/
def torusL2Equiv (N : ℕ) : TorusSobolev N 0 ≃ₗᵢ[ℂ] L2Torus N :=
  ((torusSignTwist N 0).trans (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) 0)).trans
    ((PeriodicBox.toL2 (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
      (fun _ ↦ by linarith [Real.pi_pos])).trans
      (lpCastMeasure (congrArg volume.restrict (boxDomain_neg_pi_pi N))))

private theorem torusL2Equiv_apply {N : ℕ} (u : TorusSobolev N 0) :
    torusL2Equiv N u =
      lpCastMeasure (congrArg volume.restrict (boxDomain_neg_pi_pi N))
        (PeriodicBox.toL2 (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
          (fun _ ↦ by linarith [Real.pi_pos])
          (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) 0 (torusSignTwist N 0 u))) :=
  rfl

/-- `torusL2Equiv N` preserves the `L²` norm. -/
theorem norm_torusL2Equiv (N : ℕ) (u : TorusSobolev N 0) : ‖torusL2Equiv N u‖ = ‖u‖ :=
  (torusL2Equiv N).norm_map u

/-- `torusL2Equiv N` preserves the Hilbert inner product. -/
theorem inner_torusL2Equiv (N : ℕ) (u v : TorusSobolev N 0) :
    ⟪torusL2Equiv N u, torusL2Equiv N v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (torusL2Equiv N).inner_map_map u v

/-- The Fourier coefficients of `(torusL2Equiv N).symm g` are `torusFourierCoeff g`. -/
theorem torusL2Equiv_symm_coeff (N : ℕ) (g : L2Torus N) (n : Fin N → ℤ) :
    ((torusL2Equiv N).symm g).coeff n = torusFourierCoeff g n := by
  have hsymm : (torusL2Equiv N).symm g =
      (torusSignTwist N 0).symm ((sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) 0).symm
        ((PeriodicBox.toL2 (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
          (fun _ ↦ by linarith [Real.pi_pos])).symm
          ((lpCastMeasure (congrArg volume.restrict (boxDomain_neg_pi_pi N))).symm g))) :=
    rfl
  rw [hsymm, torusSignTwist_symm_coeff,
    sobolevCastLength_symm_coeff, PeriodicBox.toL2_symm_coeff,
    torusFourierCoeff_eq_sign_boxFourierCoeff]
  congr 1; rw [PeriodicBox.boxFourierCoeff_def, PeriodicBox.boxFourierCoeff_def]
  congr 1; refine integral_congr_ae ?_
  exact (coeFn_lpCastMeasure_symm (congrArg volume.restrict (boxDomain_neg_pi_pi N)) g).mono
    fun x hx ↦ by dsimp only; rw [hx]

/-- The torus Fourier coefficients of `torusL2Equiv N u` recover `u.coeff`. -/
@[simp] theorem torusFourierCoeff_torusL2Equiv (N : ℕ) (u : TorusSobolev N 0) (n : Fin N → ℤ) :
    torusFourierCoeff (torusL2Equiv N u) n = u.coeff n := by
  rw [← torusL2Equiv_symm_coeff N (torusL2Equiv N u) n, LinearIsometryEquiv.symm_apply_apply]

/-- `torusL2Equiv N` sends `single _ 0 n c` to `x ↦ c * torusChar n x` a.e. on `torusBox N`. -/
theorem torusL2Equiv_single (N : ℕ) (n : Fin N → ℤ) (c : ℂ) :
    (torusL2Equiv N (PeriodicBox.single (fun _ : Fin N ↦ 2 * Real.pi) 0 n c) :
      (Fin N → ℝ) → ℂ) =ᵐ[volume.restrict (torusBox N)] fun x ↦ c * torusChar n x := by
  have hsingle : sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) 0
      (torusSignTwist N 0 (PeriodicBox.single (fun _ : Fin N ↦ 2 * Real.pi) 0 n c)) =
      PeriodicBox.single (fun _ : Fin N ↦ Real.pi - -Real.pi) 0 n
        ((-1 : ℂ) ^ (∑ j : Fin N, n j) * c) := by
    ext m
    rw [sobolevCastLength_coeff, torusSignTwist_coeff, PeriodicBox.single_coeff,
      PeriodicBox.single_coeff]
    split_ifs with hm <;> simp [hm]
  rw [torusL2Equiv_apply, hsingle]
  have h1 := coeFn_lpCastMeasure (congrArg volume.restrict (boxDomain_neg_pi_pi N))
    (PeriodicBox.toL2 (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
      (fun _ ↦ by linarith [Real.pi_pos])
      (PeriodicBox.single (fun _ : Fin N ↦ Real.pi - -Real.pi) 0 n
        ((-1 : ℂ) ^ (∑ j : Fin N, n j) * c)))
  have h2 := ae_eq_of_measure_eq (congrArg volume.restrict (boxDomain_neg_pi_pi N))
    (PeriodicBox.toL2_single (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
      (fun _ ↦ by linarith [Real.pi_pos]) n ((-1 : ℂ) ^ (∑ j : Fin N, n j) * c))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, boxChar_neg_pi_pi, mul_assoc, mul_left_comm c, ← mul_assoc, zpow_neg_one_mul_self,
    one_mul]

/-- Parseval identity on `L2Torus N`. -/
theorem hasSum_norm_sq_torusFourierCoeff {N : ℕ} (g : L2Torus N) :
    HasSum (fun n : Fin N → ℤ ↦ (2 * Real.pi) ^ N * ‖torusFourierCoeff g n‖ ^ 2) (‖g‖ ^ 2) := by
  have h := PeriodicBox.hasSum_norm_sq ((torusL2Equiv N).symm g)
  rw [← norm_torusL2Equiv, LinearIsometryEquiv.apply_symm_apply] at h
  convert h using 2 with n
  rw [boxVol_two_pi, Real.rpow_zero, mul_one, torusL2Equiv_symm_coeff]

/-- Square-summability of Fourier coefficients of any `g : L2Torus N`. -/
theorem summable_norm_sq_torusFourierCoeff {N : ℕ} (g : L2Torus N) :
    Summable fun n : Fin N → ℤ ↦ ‖torusFourierCoeff g n‖ ^ 2 := by
  have hpos : (2 * Real.pi) ^ N ≠ 0 := (pow_pos Real.two_pi_pos N).ne'
  refine ((hasSum_norm_sq_torusFourierCoeff g).summable.mul_left
    (((2 * Real.pi) ^ N)⁻¹)).congr fun n ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- `tsum` of squared Fourier coefficients of `g : L2Torus N`. -/
theorem tsum_norm_sq_torusFourierCoeff {N : ℕ} (g : L2Torus N) :
    ∑' n : Fin N → ℤ, ‖torusFourierCoeff g n‖ ^ 2 = ((2 * Real.pi) ^ N)⁻¹ * ‖g‖ ^ 2 := by
  have hpos : (2 * Real.pi) ^ N ≠ 0 := (pow_pos Real.two_pi_pos N).ne'
  rw [← (hasSum_norm_sq_torusFourierCoeff g).tsum_eq, ← tsum_mul_left]
  symm; exact tsum_congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

theorem torusFourierCoeff_add {N : ℕ} (g₁ g₂ : L2Torus N) (n : Fin N → ℤ) :
    torusFourierCoeff (g₁ + g₂) n = torusFourierCoeff g₁ n + torusFourierCoeff g₂ n := by
  rw [← torusL2Equiv_symm_coeff N (g₁ + g₂) n, map_add, PeriodicBox.add_coeff,
    torusL2Equiv_symm_coeff, torusL2Equiv_symm_coeff]

theorem torusFourierCoeff_smul {N : ℕ} (c : ℂ) (g : L2Torus N) (n : Fin N → ℤ) :
    torusFourierCoeff (c • g) n = c * torusFourierCoeff g n := by
  rw [← torusL2Equiv_symm_coeff N (c • g) n, map_smul, PeriodicBox.smul_coeff,
    torusL2Equiv_symm_coeff]

/-- Pointwise Fourier synthesis `evalTorus u x = ∑' n, u.coeff n * torusChar n x`. -/
def evalTorus {N : ℕ} {s : ℝ} (u : TorusSobolev N s) (x : Fin N → ℝ) : ℂ :=
  ∑' n : Fin N → ℤ, u.coeff n * torusChar n x

theorem evalTorus_def {N : ℕ} {s : ℝ} (u : TorusSobolev N s) (x : Fin N → ℝ) :
    evalTorus u x = ∑' n : Fin N → ℤ, u.coeff n * torusChar n x := by rfl

private theorem evalTorus_eq_boxEval {N : ℕ} {s : ℝ} (u : TorusSobolev N s) (x : Fin N → ℝ) :
    evalTorus u x =
      PeriodicBox.eval (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
        (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) s (torusSignTwist N s u)) x := by
  rw [evalTorus_def, PeriodicBox.eval_def]
  refine tsum_congr fun n ↦ ?_
  rw [sobolevCastLength_coeff, torusSignTwist_coeff, boxChar_neg_pi_pi, mul_assoc,
    mul_left_comm (u.coeff n), ← mul_assoc, zpow_neg_one_mul_self, one_mul]

/-- For `s > N / 2`, the Fourier coefficients of `u : TorusSobolev N s` are summable in norm. -/
theorem summable_norm_coeff_torus {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) : Summable fun n : Fin N → ℤ ↦ ‖u.coeff n‖ :=
  PeriodicBox.summable_norm_coeff hs u

/-- For `s > N / 2`, `∑' n, ‖u.coeff n‖ ≤ embeddingConst _ s * ‖u‖`. -/
theorem tsum_norm_coeff_torus_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) :
    ∑' n : Fin N → ℤ, ‖u.coeff n‖ ≤
      PeriodicBox.embeddingConst (fun _ : Fin N ↦ 2 * Real.pi) s * ‖u‖ :=
  PeriodicBox.tsum_norm_coeff_le hs u

/-- For `s > N / 2`, the Fourier synthesis `evalTorus u` is continuous on `ℝ^N`. -/
theorem continuous_evalTorus {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) : Continuous (evalTorus u) :=
  continuous_tsum (fun n ↦ continuous_const.mul (continuous_torusChar n))
    (summable_norm_coeff_torus hs u) fun n x ↦ by rw [norm_mul, norm_torusChar, mul_one]

/-- `evalTorus u` is `2π`-periodic in every coordinate for all `s : ℝ`. -/
theorem isTwoPiPeriodic_evalTorus {N : ℕ} {s : ℝ} (u : TorusSobolev N s) :
    IsTwoPiPeriodic (evalTorus u) := by
  rw [isTwoPiPeriodic_iff]; intro x k; refine tsum_congr fun n ↦ ?_
  rw [(isTwoPiPeriodic_iff _).1 (isTwoPiPeriodic_torusChar n) x k]

/-- Pointwise uniform bound on `evalTorus u` for `s > N / 2`. -/
theorem norm_evalTorus_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) (x : Fin N → ℝ) :
    ‖evalTorus u x‖ ≤ PeriodicBox.embeddingConst (fun _ : Fin N ↦ 2 * Real.pi) s * ‖u‖ := by
  have hsn : Summable fun n : Fin N → ℤ ↦ ‖u.coeff n * torusChar n x‖ := by
    simpa only [norm_mul, norm_torusChar, mul_one] using summable_norm_coeff_torus hs u
  exact (norm_tsum_le_tsum_norm hsn).trans <| by
    simpa only [norm_mul, norm_torusChar, mul_one] using tsum_norm_coeff_torus_le hs u

/-- For `s > N / 2`, the torus Fourier coefficients of `evalTorus u` recover `u.coeff`. -/
@[simp] theorem torusFourierCoeff_evalTorus {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) (n : Fin N → ℤ) :
    torusFourierCoeff (evalTorus u) n = u.coeff n := by
  have hev : evalTorus u =
      PeriodicBox.eval (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
        (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) s (torusSignTwist N s u)) :=
    funext (evalTorus_eq_boxEval u)
  rw [hev, torusFourierCoeff_eq_sign_boxFourierCoeff,
    PeriodicBox.boxFourierCoeff_eval _ _ (fun _ ↦ by linarith [Real.pi_pos]) hs _ n,
    sobolevCastLength_coeff, torusSignTwist_coeff, ← mul_assoc, zpow_neg_one_mul_self, one_mul]

/-- For `s > N / 2`, `torusL2Equiv N (inclusion _ u)` agrees a.e. on `torusBox N` with
`evalTorus u`. -/
theorem torusL2Equiv_inclusion_ae_eq_evalTorus {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) :
    (torusL2Equiv N (PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs) u) :
      (Fin N → ℝ) → ℂ) =ᵐ[volume.restrict (torusBox N)] evalTorus u := by
  have hinc :
      sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) 0
        (torusSignTwist N 0 (PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs) u)) =
      PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs)
        (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) s (torusSignTwist N s u)) := by
    ext n; simp only [sobolevCastLength_coeff, torusSignTwist_coeff, PeriodicBox.inclusion_coeff]
  rw [torusL2Equiv_apply, hinc]
  have h1 := coeFn_lpCastMeasure (congrArg volume.restrict (boxDomain_neg_pi_pi N))
    (PeriodicBox.toL2 (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)
      (fun _ ↦ by linarith [Real.pi_pos])
      (PeriodicBox.inclusion (PeriodicBox.nonneg_of_div_two_lt hs)
        (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) s (torusSignTwist N s u))))
  have h2 := ae_eq_of_measure_eq (congrArg volume.restrict (boxDomain_neg_pi_pi N))
    (PeriodicBox.toL2_inclusion_ae_eq_eval (fun _ : Fin N ↦ -Real.pi)
      (fun _ : Fin N ↦ Real.pi) (fun _ ↦ by linarith [Real.pi_pos]) hs
      (sobolevCastLength (two_pi_eq_pi_sub_neg_pi N) s (torusSignTwist N s u)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, evalTorus_eq_boxEval]

end FourierBridge

/-! ### 2. Operator Domains vs Torus Sobolev Spaces -/

section DomainVsSobolev

/-- Predicate stating `g ∈ D(Â^τ)` (`∑' n, A(n)^{2τ} ‖ĝ(n)‖² < ∞`). -/
def InOperatorDomain {N m : ℕ} (A : HomogEllipticOp N m) (τ : ℝ) (g : L2Torus N) : Prop :=
  Summable fun n : Fin N → ℤ ↦
    (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ) * ‖torusFourierCoeff g n‖ ^ 2

theorem inOperatorDomain_def {N m : ℕ} (A : HomogEllipticOp N m) (τ : ℝ) (g : L2Torus N) :
    InOperatorDomain A τ g =
      Summable fun n : Fin N → ℤ ↦
        (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ) * ‖torusFourierCoeff g n‖ ^ 2 := by rfl

@[grind =] theorem inOperatorDomain_iff {N m : ℕ} (A : HomogEllipticOp N m) (τ : ℝ)
    (g : L2Torus N) :
    InOperatorDomain A τ g ↔
      Summable fun n : Fin N → ℤ ↦
        (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ) * ‖torusFourierCoeff g n‖ ^ 2 := by
  rw [inOperatorDomain_def]

/-- Predicate stating `g ∈ Hᵃ(𝕋^N)` (`∑' n, (1 + |n|²)^a ‖ĝ(n)‖² < ∞`). -/
def InSobolevSpace (N : ℕ) (a : ℝ) (g : L2Torus N) : Prop :=
  Summable fun n : Fin N → ℤ ↦
    (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ a * ‖torusFourierCoeff g n‖ ^ 2

theorem inSobolevSpace_def (N : ℕ) (a : ℝ) (g : L2Torus N) :
    InSobolevSpace N a g =
      Summable fun n : Fin N → ℤ ↦
        (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ a * ‖torusFourierCoeff g n‖ ^ 2 := by rfl

@[grind =] theorem inSobolevSpace_iff (N : ℕ) (a : ℝ) (g : L2Torus N) :
    InSobolevSpace N a g ↔
      Summable fun n : Fin N → ℤ ↦
        (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ a * ‖torusFourierCoeff g n‖ ^ 2 := by
  rw [inSobolevSpace_def]

/-- Equivalence between operator domains and Sobolev spaces: for `τ ≥ 0`,
`InOperatorDomain A τ g ↔ InSobolevSpace N (τ * m) g`. -/
theorem inOperatorDomain_iff_inSobolevSpace {N m : ℕ} (A : HomogEllipticOp N m) {τ : ℝ}
    (hτ : 0 ≤ τ) (g : L2Torus N) :
    InOperatorDomain A τ g ↔ InSobolevSpace N (τ * (m : ℝ)) g := by
  rw [inOperatorDomain_iff, inSobolevSpace_iff]
  obtain ⟨c₁, hc₁, C₁, _, hbounds⟩ := A.exists_sobolev_equiv_bounds hτ
  have hg := summable_norm_sq_torusFourierCoeff g
  have hadd :
      (Summable fun n : Fin N → ℤ ↦
        (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ) * ‖torusFourierCoeff g n‖ ^ 2) ↔
      Summable fun n : Fin N → ℤ ↦
        (1 + (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ)) * ‖torusFourierCoeff g n‖ ^ 2 := by
    refine ⟨fun h ↦ (hg.add h).congr fun n ↦ by ring, fun h ↦
      h.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.rpow_nonneg (A.symbol_nonneg _) _) (sq_nonneg _))
        fun n ↦ mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)⟩
  rw [hadd]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (h.mul_left c₁⁻¹).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) fun n ↦ ?_
    rw [le_inv_mul_iff₀ hc₁, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbounds n).1 (sq_nonneg _)
  · refine (h.mul_left C₁).of_nonneg_of_le (fun _ ↦ mul_nonneg
      (add_nonneg zero_le_one (Real.rpow_nonneg (A.symbol_nonneg _) _)) (sq_nonneg _))
      fun n ↦ ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hbounds n).2 (sq_nonneg _)

/-- Characterization of `InSobolevSpace N a g` via existence of a `TorusSobolev N a` witness. -/
theorem inSobolevSpace_iff_exists_torusSobolev (N : ℕ) (a : ℝ) (g : L2Torus N) :
    InSobolevSpace N a g ↔
      ∃ u : TorusSobolev N a, ∀ n : Fin N → ℤ, u.coeff n = torusFourierCoeff g n := by
  rw [inSobolevSpace_iff]
  have hVpos : 0 < (2 * Real.pi) ^ N := pow_pos Real.two_pi_pos N
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmem : Memℓp (fun n : Fin N → ℤ ↦
        PeriodicBox.normWeight (fun _ : Fin N ↦ 2 * Real.pi) a n • torusFourierCoeff g n) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine (h.mul_left ((2 * Real.pi) ^ N)).congr fun n ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg
        (PeriodicBox.normWeight_nonneg _ a n), mul_pow, normWeight_two_pi_sq, mul_assoc]
    exact ⟨⟨torusFourierCoeff g, hmem⟩, fun _ ↦ rfl⟩
  · refine ((PeriodicBox.hasSum_norm_sq u).summable.mul_left (((2 * Real.pi) ^ N)⁻¹)).congr
      fun n ↦ ?_
    rw [boxVol_two_pi, freqSq_two_pi, hu n, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hVpos.ne', one_mul]

end DomainVsSobolev

/-! ### 3. Compactness and Smoothness of `D^α (Â + I)^{-τ}` -/

section CompactEmbedding

private theorem exists_symbol_add_one_lower_bound {N m : ℕ} (A : HomogEllipticOp N m) :
    ∃ c₁ > 0, ∀ n : Fin N → ℤ,
      c₁ * (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((m : ℝ) / 2) ≤
        A.symbol (fun j ↦ (n j : ℝ)) + 1 := by
  obtain ⟨c₁, hc₁, _, _, hbounds⟩ := A.exists_sobolev_equiv_bounds (τ := 1 / 2) (by norm_num)
  refine ⟨c₁, hc₁, fun n ↦ ?_⟩
  have hn := (hbounds n).1
  rw [show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hn
  rwa [add_comm (A.symbol _)]

private theorem rpow_neg_sq {x τ : ℝ} (hx : 0 ≤ x) : (x ^ (-τ)) ^ (2 : ℕ) = x ^ (-2 * τ) := by
  rw [← Real.rpow_natCast (x ^ (-τ)) 2, ← Real.rpow_mul hx]; congr 1; push_cast; ring

/-- Helper summability for `|n^α|² (A(n) + 1)^{-2τ}` when `|α| / m + N / (2m) < τ`. -/
theorem summable_multiPow_sq_mul_symbol_add_one_rpow {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) :
    Summable fun n : Fin N → ℤ ↦
      |multiPow (fun j ↦ (n j : ℝ)) α| ^ 2 *
        (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * τ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 A.order_pos
  have hs_lt : (N : ℝ) / 2 < τ * m - multiOrder α := by
    have hmul := mul_lt_mul_of_pos_right hτ hm_pos
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsimp : ((multiOrder α : ℝ) / m + (N : ℝ) / (2 * m)) * m =
        (multiOrder α : ℝ) + (N : ℝ) / 2 := by field_simp [hm_ne]
    linarith
  have hsob := PeriodicBox.summable_inv_one_add_freqSq_rpow (fun _ : Fin N ↦ 2 * Real.pi) hs_lt
  simp_rw [freqSq_two_pi] at hsob
  obtain ⟨c₁, hc₁, hlow⟩ := exists_symbol_add_one_lower_bound A
  refine (hsob.mul_left (c₁ ^ (-2 * τ))).of_nonneg_of_le (fun n ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [A.symbol_nonneg (fun j ↦ (n j : ℝ))])
      _)) fun n ↦ ?_
  let ξ : Fin N → ℝ := fun j ↦ (n j : ℝ)
  let r : ℝ := ∑ j : Fin N, ξ j ^ 2
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1r_pos : 0 < 1 + r := by linarith
  have hpow_le : |multiPow ξ α| ^ 2 ≤ (1 + r) ^ (multiOrder α : ℝ) := by
    have h2 : |multiPow ξ α| ^ 2 ≤ ((Real.sqrt r) ^ (multiOrder α)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_multiPow_le ξ α) 2
    have h3 : ((Real.sqrt r) ^ (multiOrder α)) ^ 2 = r ^ (multiOrder α) := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr_nn]
    rw [h3] at h2; rw [Real.rpow_natCast]
    exact h2.trans (pow_le_pow_left₀ hr_nn (le_add_of_nonneg_left zero_le_one) _)
  have hsym_le : (A.symbol ξ + 1) ^ (-2 * τ) ≤
      c₁ ^ (-2 * τ) * (1 + r) ^ (-τ * (m : ℝ)) := by
    have hsym_pos : 0 < c₁ * (1 + r) ^ ((m : ℝ) / 2) := by positivity
    refine (Real.rpow_le_rpow_of_nonpos hsym_pos (hlow n) ?_).trans_eq ?_
    · have hnn : (0 : ℝ) ≤ (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) := by positivity
      linarith
    · rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg h1r_pos.le _), ← Real.rpow_mul h1r_pos.le]
      congr 2; ring
  calc |multiPow ξ α| ^ 2 * (A.symbol ξ + 1) ^ (-2 * τ)
      ≤ (1 + r) ^ (multiOrder α : ℝ) * (c₁ ^ (-2 * τ) * (1 + r) ^ (-τ * (m : ℝ))) :=
        mul_le_mul hpow_le hsym_le (Real.rpow_nonneg (by linarith [A.symbol_nonneg ξ]) _)
          (Real.rpow_nonneg h1r_pos.le _)
    _ = c₁ ^ (-2 * τ) * (1 + r) ^ (-(τ * (m : ℝ) - multiOrder α)) := by
        rw [mul_left_comm, ← Real.rpow_add h1r_pos]; congr 2; ring

private def resolventCoeff {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ) (τ : ℝ)
    (n : Fin N → ℤ) : ℂ :=
  (multiPow (fun j ↦ (n j : ℝ)) α : ℂ) *
    (((A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-τ) : ℝ) : ℂ)

private theorem norm_resolventCoeff {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ)
    (τ : ℝ) (n : Fin N → ℤ) :
    ‖resolventCoeff A α τ n‖ =
      |multiPow (fun j ↦ (n j : ℝ)) α| * (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-τ) := by
  rw [resolventCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg
      (by linarith [A.symbol_nonneg (fun j ↦ (n j : ℝ))]) _)]

private theorem norm_resolventCoeff_sq {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ)
    (τ : ℝ) (n : Fin N → ℤ) :
    ‖resolventCoeff A α τ n‖ ^ (2 : ℝ) =
      |multiPow (fun j ↦ (n j : ℝ)) α| ^ 2 * (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * τ) := by
  rw [norm_resolventCoeff, Real.rpow_two, mul_pow,
    rpow_neg_sq (by linarith [A.symbol_nonneg (fun j ↦ (n j : ℝ))])]

private theorem cauchy_schwarz_resolvent {N : ℕ} (w : (Fin N → ℤ) → ℝ)
    (hw_nn : ∀ n, 0 ≤ w n) (hw : Summable fun n ↦ w n ^ (2 : ℝ)) (g : L2Torus N) :
    Summable (fun n ↦ w n * ‖torusFourierCoeff g n‖) ∧
      ∑' n, w n * ‖torusFourierCoeff g n‖ ≤
        Real.sqrt (∑' n, w n ^ (2 : ℝ)) * Real.sqrt (((2 * Real.pi) ^ N)⁻¹) * ‖g‖ := by
  have hg_sq : Summable fun n : Fin N → ℤ ↦ ‖torusFourierCoeff g n‖ ^ (2 : ℝ) := by
    simpa only [Real.rpow_two] using summable_norm_sq_torusFourierCoeff g
  obtain ⟨h1, h2⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hw_nn (fun _ ↦ norm_nonneg _) hw hg_sq
  refine ⟨h1, h2.trans_eq ?_⟩
  have hg_tsum :
      (∑' n : Fin N → ℤ, ‖torusFourierCoeff g n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        Real.sqrt (((2 * Real.pi) ^ N)⁻¹) * ‖g‖ := by
    simp_rw [Real.rpow_two]
    rw [tsum_norm_sq_torusFourierCoeff g, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (inv_nonneg.2 (pow_nonneg Real.two_pi_pos.le N)), Real.sqrt_sq (norm_nonneg g)]
  rw [← Real.sqrt_eq_rpow, hg_tsum, mul_assoc]

private def resolventConst {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ) (τ : ℝ) : ℝ :=
  Real.sqrt (∑' n : Fin N → ℤ, |multiPow (fun j ↦ (n j : ℝ)) α| ^ 2 *
    (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * τ)) *
    Real.sqrt (((2 * Real.pi) ^ N)⁻¹)

private theorem resolventConst_pos {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ)
    {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) :
    0 < resolventConst A α τ := by
  refine mul_pos (Real.sqrt_pos.2 ?_) (Real.sqrt_pos.2 (inv_pos.2 (pow_pos Real.two_pi_pos N)))
  have h1 : (0 : ℝ) < |multiPow (fun _ : Fin N ↦ ((1 : ℤ) : ℝ)) α| ^ 2 *
      (A.symbol (fun _ ↦ ((1 : ℤ) : ℝ)) + 1) ^ (-2 * τ) := by
    simp only [Int.cast_one]
    have hm1 : multiPow (fun _ : Fin N ↦ (1 : ℝ)) α = 1 := by
      rw [multiPow_def]; exact Finset.prod_eq_one fun _ _ ↦ one_pow _
    rw [hm1, abs_one, one_pow, one_mul]
    exact Real.rpow_pos_of_pos (by linarith [A.symbol_nonneg (fun _ : Fin N ↦ (1 : ℝ))]) _
  exact (summable_multiPow_sq_mul_symbol_add_one_rpow A α hτ).tsum_pos
    (fun n ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (by linarith [A.symbol_nonneg (fun j ↦ (n j : ℝ))]) _))
    (fun _ ↦ 1) h1

private theorem summable_resolvent_series {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ)
    {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) (g : L2Torus N) :
    Summable fun n : Fin N → ℤ ↦ ‖resolventCoeff A α τ n * torusFourierCoeff g n‖ := by
  have hcs := cauchy_schwarz_resolvent (fun n ↦ ‖resolventCoeff A α τ n‖)
    (fun _ ↦ norm_nonneg _) ((summable_multiPow_sq_mul_symbol_add_one_rpow A α hτ).congr
      fun n ↦ (norm_resolventCoeff_sq A α τ n).symm) g
  exact hcs.1.congr fun n ↦ by rw [norm_mul]

private theorem continuous_resolvent_series {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ)
    {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) (g : L2Torus N) :
    Continuous fun x : Fin N → ℝ ↦
      ∑' n : Fin N → ℤ, resolventCoeff A α τ n * torusFourierCoeff g n * torusChar n x :=
  continuous_tsum (fun n ↦ continuous_const.mul (continuous_torusChar n))
    (summable_resolvent_series A α hτ g) fun n x ↦ by rw [norm_mul, norm_torusChar, mul_one]

private theorem isTwoPiPeriodic_resolvent_series {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) (τ : ℝ) (g : L2Torus N) :
    IsTwoPiPeriodic fun x : Fin N → ℝ ↦
      ∑' n : Fin N → ℤ, resolventCoeff A α τ n * torusFourierCoeff g n * torusChar n x := by
  rw [isTwoPiPeriodic_iff]; intro x k; refine tsum_congr fun n ↦ ?_
  rw [(isTwoPiPeriodic_iff _).1 (isTwoPiPeriodic_torusChar n) x k]

/-- The continuous linear map `D^α (Â + I)^{-τ} : L2Torus N →L[ℂ] CTorus N` for
`(multiOrder α : ℝ) / m + N / (2m) < τ`. -/
def ellipticDerivResolventCLM {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ)
    {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) :
    L2Torus N →L[ℂ] CTorus N :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ toCTorus _ (continuous_resolvent_series A α hτ g)
        (isTwoPiPeriodic_resolvent_series A α τ g)
      map_add' := fun g₁ g₂ ↦ by
        ext z; obtain ⟨x, rfl⟩ := surjective_torusQuot z
        simp only [add_apply, toCTorus_apply]
        have hs1 : Summable fun n ↦
            resolventCoeff A α τ n * torusFourierCoeff g₁ n * torusChar n x :=
          (summable_resolvent_series A α hτ g₁).of_norm_bounded fun n ↦ by
            rw [norm_mul, norm_mul, norm_torusChar, mul_one, ← norm_mul]
        have hs2 : Summable fun n ↦
            resolventCoeff A α τ n * torusFourierCoeff g₂ n * torusChar n x :=
          (summable_resolvent_series A α hτ g₂).of_norm_bounded fun n ↦ by
            rw [norm_mul, norm_mul, norm_torusChar, mul_one, ← norm_mul]
        rw [← hs1.tsum_add hs2]; exact tsum_congr fun n ↦ by rw [torusFourierCoeff_add]; ring
      map_smul' := fun c g ↦ by
        ext z; obtain ⟨x, rfl⟩ := surjective_torusQuot z
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, toCTorus_apply, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [torusFourierCoeff_smul]; ring }
    (resolventConst A α τ)
    fun g ↦ by
      refine norm_toCTorus_le (continuous_resolvent_series A α hτ g)
        (isTwoPiPeriodic_resolvent_series A α τ g) fun x ↦ ?_
      have hsn :
          Summable fun n ↦ ‖resolventCoeff A α τ n * torusFourierCoeff g n * torusChar n x‖ := by
        simpa only [norm_mul, norm_torusChar, mul_one] using summable_resolvent_series A α hτ g
      have hcs := cauchy_schwarz_resolvent (fun n ↦ ‖resolventCoeff A α τ n‖)
        (fun _ ↦ norm_nonneg _) ((summable_multiPow_sq_mul_symbol_add_one_rpow A α hτ).congr
          fun n ↦ (norm_resolventCoeff_sq A α τ n).symm) g
      refine (norm_tsum_le_tsum_norm hsn).trans ?_
      refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) (hcs.2.trans_eq ?_)
      · rw [norm_mul, norm_mul, norm_torusChar, mul_one]
      have hcon : (∑' n : Fin N → ℤ, ‖resolventCoeff A α τ n‖ ^ (2 : ℝ)) =
          ∑' n : Fin N → ℤ, |multiPow (fun j ↦ (n j : ℝ)) α| ^ 2 *
            (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * τ) :=
        tsum_congr fun n ↦ norm_resolventCoeff_sq A α τ n
      rw [hcon]; rfl

@[simp, grind =] theorem ellipticDerivResolventCLM_apply_torusQuot {N m : ℕ}
    (A : HomogEllipticOp N m) (α : Fin N → ℕ) {τ : ℝ}
    (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) (g : L2Torus N) (x : Fin N → ℝ) :
    ellipticDerivResolventCLM A α hτ g (torusQuot x) =
      ∑' n : Fin N → ℤ,
        ((multiPow (fun j ↦ (n j : ℝ)) α : ℂ) *
          (((A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-τ) : ℝ) : ℂ)) *
          torusFourierCoeff g n * torusChar n x := by
  change toCTorus _ (continuous_resolvent_series A α hτ g)
    (isTwoPiPeriodic_resolvent_series A α τ g) (torusQuot x) = _
  rw [toCTorus_apply]; rfl

/-- Explicit quantitative operator norm bound for `ellipticDerivResolventCLM A α hτ`:
`‖D^α (Â + I)^{-τ} g‖ ≤ ((2π)^{-N} ∑' n, |n^α|² (A(n) + 1)^{-2τ})^{1/2} ‖g‖`. -/
theorem norm_ellipticDerivResolventCLM_le {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ)
    (g : L2Torus N) :
    ‖ellipticDerivResolventCLM A α hτ g‖ ≤
      Real.sqrt (((2 * Real.pi) ^ N)⁻¹ *
        ∑' n : Fin N → ℤ, |multiPow (fun j ↦ (n j : ℝ)) α| ^ 2 *
          (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * τ)) * ‖g‖ := by
  have h1 := (ellipticDerivResolventCLM A α hτ).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (resolventConst_pos A α hτ).le _) (norm_nonneg g))
  refine h1.trans_eq ?_
  dsimp only [resolventConst]
  congr 1
  rw [← Real.sqrt_mul (tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (by linarith [A.symbol_nonneg (fun j ↦ (n j : ℝ))]) _)), mul_comm]

/-- Positive operator norm bound existential wrapper for `ellipticDerivResolventCLM A α hτ`. -/
theorem exists_norm_ellipticDerivResolventCLM_le {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) :
    ∃ C > 0, ∀ g : L2Torus N, ‖ellipticDerivResolventCLM A α hτ g‖ ≤ C * ‖g‖ :=
  ⟨resolventConst A α τ, resolventConst_pos A α hτ, fun g ↦
    (ellipticDerivResolventCLM A α hτ).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (resolventConst_pos A α hτ).le _) (norm_nonneg g))⟩

private def torusFourierCoeffCLM (N : ℕ) (n : Fin N → ℤ) : L2Torus N →L[ℂ] ℂ :=
  (PeriodicBox.coeffCLM (fun _ : Fin N ↦ 2 * Real.pi) 0 n).comp
    ((torusL2Equiv N).symm.toContinuousLinearEquiv : L2Torus N →L[ℂ] TorusSobolev N 0)

private def resolventTruncCLM {N m : ℕ} (A : HomogEllipticOp N m) (α : Fin N → ℕ) (τ : ℝ)
    (K : ℕ) : L2Torus N →L[ℂ] CTorus N :=
  ∑ n ∈ PeriodicBox.modeBox N K,
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (toCTorus
      (fun x ↦ resolventCoeff A α τ n * torusChar n x)
      (continuous_const.mul (continuous_torusChar n))
      ((isTwoPiPeriodic_torusChar n).smul (resolventCoeff A α τ n)))).comp
      (torusFourierCoeffCLM N n)

private theorem resolventTruncCLM_apply_torusQuot {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) (τ : ℝ) (K : ℕ) (g : L2Torus N) (x : Fin N → ℝ) :
    resolventTruncCLM A α τ K g (torusQuot x) =
      ∑ n ∈ PeriodicBox.modeBox N K,
        resolventCoeff A α τ n * torusFourierCoeff g n * torusChar n x := by
  rw [resolventTruncCLM, sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hc : torusFourierCoeffCLM N n g = torusFourierCoeff g n := by
    change PeriodicBox.coeffCLM (fun _ : Fin N ↦ 2 * Real.pi) 0 n ((torusL2Equiv N).symm g) = _
    rw [PeriodicBox.coeffCLM_apply, torusL2Equiv_symm_coeff]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, hc, smul_apply, smul_eq_mul, toCTorus_apply]
  ring

private theorem isCompactOperator_resolventTruncCLM {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) (τ : ℝ) (K : ℕ) : IsCompactOperator (resolventTruncCLM A α τ K) := by
  rw [resolventTruncCLM]
  refine Finset.sum_induction _ (fun T : L2Torus N →L[ℂ] CTorus N ↦ IsCompactOperator T)
    (fun _ _ h1 h2 ↦ h1.add h2) (by simpa using isCompactOperator_zero) fun n _ ↦ ?_
  rw [ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom (torusFourierCoeffCLM N n)).clm_comp _

private theorem tendsto_modeBox_atTop (N : ℕ) :
    Tendsto (PeriodicBox.modeBox N) atTop (atTop : Filter (Finset (Fin N → ℤ))) := by
  rw [tendsto_atTop_atTop]; intro s
  refine ⟨s.sup fun k ↦ 2 * Finset.univ.sup fun j : Fin N ↦ (k j).natAbs, fun K hK k hk ↦ ?_⟩
  refine PeriodicBox.modeBox_mono ((Finset.le_sup (f := fun m : Fin N → ℤ ↦
    2 * Finset.univ.sup fun j : Fin N ↦ (m j).natAbs) hk).trans hK) ?_
  rw [PeriodicBox.mem_modeBox]; intro j
  have hle := Finset.le_sup (f := fun i : Fin N ↦ (k i).natAbs) (Finset.mem_univ j)
  rw [Nat.mul_div_cancel_left _ two_pos, ← Int.natCast_natAbs]; exact_mod_cast hle

/-- **Compact embedding theorem**: for `(multiOrder α : ℝ) / m + N / (2m) < τ`, the operator
`ellipticDerivResolventCLM A α hτ : L2Torus N →L[ℂ] CTorus N` is compact. -/
theorem isCompactOperator_ellipticDerivResolventCLM {N m : ℕ} (A : HomogEllipticOp N m)
    (α : Fin N → ℕ) {τ : ℝ} (hτ : (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ) :
    IsCompactOperator (ellipticDerivResolventCLM A α hτ) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := resolventTruncCLM A α τ) ?_
    (Eventually.of_forall (isCompactOperator_resolventTruncCLM A α τ))
  let f : (Fin N → ℤ) → ℝ := fun n ↦
    |multiPow (fun j ↦ (n j : ℝ)) α| ^ 2 * (A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * τ)
  have hf_sum : Summable f := summable_multiPow_sq_mul_symbol_add_one_rpow A α hτ
  have hf_lim : Tendsto (fun K ↦ ∑ n ∈ PeriodicBox.modeBox N K, f n) atTop (𝓝 (∑' n, f n)) :=
    hf_sum.hasSum.comp (tendsto_modeBox_atTop N)
  have htail_lim :
      Tendsto (fun K ↦ Real.sqrt (∑' n, f n - ∑ n ∈ PeriodicBox.modeBox N K, f n) *
        Real.sqrt (((2 * Real.pi) ^ N)⁻¹)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun K ↦ ∑' n, f n - ∑ n ∈ PeriodicBox.modeBox N K, f n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' n, f n)).sub hf_lim
    simpa [Real.sqrt_zero] using (hsub.sqrt.mul_const (Real.sqrt (((2 * Real.pi) ^ N)⁻¹)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) htail_lim
  rw [norm_sub_rev]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  refine BoundedContinuousFunction.norm_le_of_nonempty.2 fun z ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_torusQuot z
  rw [sub_apply, sub_apply, ellipticDerivResolventCLM_apply_torusQuot,
    resolventTruncCLM_apply_torusQuot]
  let term : (Fin N → ℤ) → ℂ := fun n ↦
    resolventCoeff A α τ n * torusFourierCoeff g n * torusChar n x
  have hterm_sum : Summable term :=
    (summable_resolvent_series A α hτ g).of_norm_bounded fun n ↦ by
      rw [norm_mul, norm_mul, norm_torusChar, mul_one]
  have hdiff_eq :
      (∑' n : Fin N → ℤ,
        ((multiPow (fun j ↦ (n j : ℝ)) α : ℂ) *
          (((A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-τ) : ℝ) : ℂ)) *
          torusFourierCoeff g n * torusChar n x) -
        ∑ n ∈ PeriodicBox.modeBox N K,
          resolventCoeff A α τ n * torusFourierCoeff g n * torusChar n x =
        ∑' n : Fin N → ℤ, if n ∈ PeriodicBox.modeBox N K then 0 else term n := by
    have hsplit := hterm_sum.sum_add_tsum_compl (s := PeriodicBox.modeBox N K)
    have htsum_if :
        (∑' n : ↑(PeriodicBox.modeBox N K : Set (Fin N → ℤ))ᶜ, term n) =
          ∑' n : Fin N → ℤ, if n ∈ PeriodicBox.modeBox N K then 0 else term n := by
      simpa only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, ite_not] using
        tsum_subtype (PeriodicBox.modeBox N K : Set (Fin N → ℤ))ᶜ term
    rw [show (∑' n, ((multiPow (fun j ↦ (n j : ℝ)) α : ℂ) *
        (((A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-τ) : ℝ) : ℂ)) *
        torusFourierCoeff g n * torusChar n x) = ∑' n, term n from rfl,
      ← hsplit, add_sub_cancel_left, htsum_if]
  rw [hdiff_eq]
  let tailW : (Fin N → ℤ) → ℝ := fun n ↦
    if n ∈ PeriodicBox.modeBox N K then 0 else ‖resolventCoeff A α τ n‖
  have htailW_sq : Summable fun n ↦ tailW n ^ (2 : ℝ) := by
    refine hf_sum.of_nonneg_of_le (fun n ↦ by dsimp only [tailW]; split_ifs <;> positivity)
      fun n ↦ ?_
    dsimp only [tailW]; split_ifs
    · simp only [ne_eq, Real.rpow_two, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (by linarith [A.symbol_nonneg (fun j ↦ (n j : ℝ))]) _)
    · rw [norm_resolventCoeff_sq]
  have hCS := cauchy_schwarz_resolvent tailW
    (fun n ↦ by dsimp only [tailW]; split_ifs <;> positivity) htailW_sq g
  have hnorm_sum : Summable fun n ↦
      ‖if n ∈ PeriodicBox.modeBox N K then (0 : ℂ) else term n‖ :=
    hCS.1.of_norm_bounded fun n ↦ by dsimp only [tailW]; split_ifs <;> simp [term, norm_torusChar]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  have hpt_norm : ∀ n, ‖if n ∈ PeriodicBox.modeBox N K then (0 : ℂ) else term n‖ =
      tailW n * ‖torusFourierCoeff g n‖ := fun n ↦ by
    dsimp only [tailW]; split_ifs <;> simp [term, norm_torusChar]
  rw [tsum_congr hpt_norm]
  refine hCS.2.trans ?_
  have htsum_tail : ∑' n, tailW n ^ (2 : ℝ) = ∑' n, f n - ∑ n ∈ PeriodicBox.modeBox N K, f n := by
    have hsub := (hf_sum.sum_add_tsum_compl (s := PeriodicBox.modeBox N K)).symm
    have hset : (∑' n : ↑(PeriodicBox.modeBox N K : Set (Fin N → ℤ))ᶜ, f n) =
        ∑' n, tailW n ^ (2 : ℝ) := by
      refine (tsum_subtype (PeriodicBox.modeBox N K : Set (Fin N → ℤ))ᶜ f).trans
        (tsum_congr fun n ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, ite_not, tailW]
      split_ifs
      · simp
      · rw [norm_resolventCoeff_sq]
    linarith
  rw [htsum_tail]

/-! ### 4. Smoothness and Termwise Differentiation Bridge -/

private def freqPhaseCLM {N : ℕ} (n : Fin N → ℤ) : (Fin N → ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ Complex.I * ((∑ j : Fin N, (n j : ℝ) * x j : ℝ) : ℂ)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        have hs : ∑ j : Fin N, (n j : ℝ) * (r * x j) = r * ∑ j : Fin N, (n j : ℝ) * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; push_cast; ring }
    (∑ j : Fin N, |(n j : ℝ)|)
    fun x ↦ by
      change ‖Complex.I * ((∑ j : Fin N, (n j : ℝ) * x j : ℝ) : ℂ)‖ ≤
        (∑ j : Fin N, |(n j : ℝ)|) * ‖x‖
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)

private def multPhaseCLM {N : ℕ} (n : Fin N → ℤ) : ℂ →L[ℝ] ((Fin N → ℝ) →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦
        { toLinearMap :=
            { toFun := fun y ↦ z * freqPhaseCLM n y
              map_add' := fun y₁ y₂ ↦ by rw [map_add, mul_add]
              map_smul' := fun r y ↦ by
                simp only [RingHom.id_apply, map_smul, Complex.real_smul]; ring }
          cont := continuous_const.mul (freqPhaseCLM n).continuous }
      map_add' := fun z₁ z₂ ↦ by ext y; simp [add_mul]
      map_smul' := fun r z ↦ by ext y; simp [Complex.real_smul, mul_assoc] }
    ‖freqPhaseCLM n‖
    fun z ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun y ↦ by
        change ‖z * freqPhaseCLM n y‖ ≤ ‖freqPhaseCLM n‖ * ‖z‖ * ‖y‖
        rw [norm_mul, mul_comm ‖freqPhaseCLM n‖ ‖z‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((freqPhaseCLM n).le_opNorm y) (norm_nonneg _)

private theorem fderiv_const_mul_torusChar {N : ℕ} (c : ℂ) (n : Fin N → ℤ) :
    fderiv ℝ (fun y : Fin N → ℝ ↦ c * torusChar n y) =
      fun y ↦ multPhaseCLM n (c * torusChar n y) := by
  funext x
  have hmul : HasFDerivAt (fun y : Fin N → ℝ ↦ c * torusChar n y)
      (c • (Complex.exp (freqPhaseCLM n x) • freqPhaseCLM n)) x := by
    convert ((freqPhaseCLM n).hasFDerivAt.cexp).const_smul c using 1
    funext y; simp [torusChar_def, freqPhaseCLM]
  rw [hmul.fderiv]
  ext y
  change c * (Complex.exp (freqPhaseCLM n x) * freqPhaseCLM n y) =
    (c * torusChar n x) * freqPhaseCLM n y
  have htc : Complex.exp (freqPhaseCLM n x) = torusChar n x := by simp [torusChar_def, freqPhaseCLM]
  rw [htc, mul_assoc]

private theorem norm_iteratedFDeriv_const_mul_torusChar_le {N : ℕ} (c : ℂ) (n : Fin N → ℤ) :
    ∀ (r : ℕ) (x : Fin N → ℝ),
      ‖iteratedFDeriv ℝ r (fun y ↦ c * torusChar n y) x‖ ≤ ‖c‖ * (∑ j : Fin N, |(n j : ℝ)|) ^ r
  | 0, x => by simp [norm_iteratedFDeriv_zero]
  | r + 1, x => by
      rw [← norm_iteratedFDeriv_fderiv, fderiv_const_mul_torusChar]
      have hcd : ContDiff ℝ r (fun y : Fin N → ℝ ↦ c * torusChar n y) :=
        contDiff_const.mul (contDiff_torusChar r n)
      have h1 := (multPhaseCLM n).norm_iteratedFDeriv_comp_left
        (hcd.contDiffAt (x := x)) le_rfl
      have h2 : ‖multPhaseCLM n‖ ≤ ∑ j : Fin N, |(n j : ℝ)| :=
        (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans
          (LinearMap.mkContinuous_norm_le _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)
      have h3 : ‖multPhaseCLM n‖ * ‖iteratedFDeriv ℝ r (fun y ↦ c * torusChar n y) x‖ ≤
          (∑ j : Fin N, |(n j : ℝ)|) * (‖c‖ * (∑ j : Fin N, |(n j : ℝ)|) ^ r) :=
        mul_le_mul h2 (norm_iteratedFDeriv_const_mul_torusChar_le c n r x) (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact h1.trans (h3.trans_eq (by rw [pow_succ']; ring))

private theorem summable_freq_rpow_mul_norm_coeff {N : ℕ} {s : ℝ} {r : ℕ}
    (hs : (r : ℝ) + (N : ℝ) / 2 < s) (u : TorusSobolev N s) :
    Summable fun n : Fin N → ℤ ↦
      (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2) * ‖u.coeff n‖ := by
  have hs' : (N : ℝ) / 2 < s - (r : ℝ) := by linarith
  have hmem : Memℓp (fun n : Fin N → ℤ ↦
      PeriodicBox.normWeight (fun _ : Fin N ↦ 2 * Real.pi) (s - r) n •
        ((((1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * u.coeff n)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (PeriodicBox.hasSum_norm_sq u).summable.congr fun n ↦ ?_
    have h1r_nn : 0 ≤ (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2) := by positivity
    have h1r_pos : 0 < 1 + ∑ j : Fin N, (n j : ℝ) ^ 2 := by positivity
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg
      (PeriodicBox.normWeight_nonneg _ (s - r) n), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1r_nn]
    rw [mul_pow, mul_pow, normWeight_two_pi_sq, boxVol_two_pi, freqSq_two_pi,
      ← Real.rpow_natCast ((1 + ∑ j, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2)) 2,
      ← Real.rpow_mul h1r_pos.le,
      show ((r : ℝ) / 2) * (2 : ℕ) = (r : ℝ) by push_cast; ring]
    have hexp : (1 + ∑ j, (n j : ℝ) ^ 2) ^ (s - r) * (1 + ∑ j, (n j : ℝ) ^ 2) ^ (r : ℝ) =
        (1 + ∑ j, (n j : ℝ) ^ 2) ^ s := by rw [← Real.rpow_add h1r_pos]; congr 1; ring
    calc (2 * Real.pi) ^ N * (1 + ∑ j, (n j : ℝ) ^ 2) ^ s * ‖u.coeff n‖ ^ 2
        = (2 * Real.pi) ^ N * ((1 + ∑ j, (n j : ℝ) ^ 2) ^ (s - r) *
            (1 + ∑ j, (n j : ℝ) ^ 2) ^ (r : ℝ)) * ‖u.coeff n‖ ^ 2 := by rw [hexp]
      _ = (2 * Real.pi) ^ N * (1 + ∑ j, (n j : ℝ) ^ 2) ^ (s - r) *
            ((1 + ∑ j, (n j : ℝ) ^ 2) ^ (r : ℝ) * ‖u.coeff n‖ ^ 2) := by ring
  let v : TorusSobolev N (s - r) :=
    ⟨fun n ↦ (((1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * u.coeff n, hmem⟩
  refine (summable_norm_coeff_torus hs' v).congr fun n ↦ ?_
  have h1r_nn : 0 ≤ (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2) := by positivity
  simp [v, Complex.norm_real, Real.norm_of_nonneg h1r_nn]

/-- For `(k : ℝ) + N / 2 < s`, `evalTorus u` is `C^k` smooth on `ℝ^N`. -/
theorem contDiff_evalTorus_of_lt {N k : ℕ} {s : ℝ} (hs : (k : ℝ) + (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) : ContDiff ℝ k (evalTorus u) := by
  let v : ℕ → (Fin N → ℤ) → ℝ := fun r n ↦
    (N : ℝ) ^ r * ((1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2) * ‖u.coeff n‖)
  have hv_sum : ∀ r : ℕ, (r : ℕ∞) ≤ (k : ℕ∞) → Summable (v r) := fun r hr ↦ by
    have hrk : r ≤ k := Nat.cast_le.1 hr
    exact (summable_freq_rpow_mul_norm_coeff (lt_of_le_of_lt (by gcongr) hs) u).mul_left
      ((N : ℝ) ^ r)
  have hbound : ∀ (r : ℕ) (n : Fin N → ℤ) (x : Fin N → ℝ),
      (r : ℕ∞) ≤ (k : ℕ∞) →
        ‖iteratedFDeriv ℝ r (fun y ↦ u.coeff n * torusChar n y) x‖ ≤ v r n := fun r n x _ ↦ by
    refine (norm_iteratedFDeriv_const_mul_torusChar_le (u.coeff n) n r x).trans ?_
    have hsum_le : ∑ j : Fin N, |(n j : ℝ)| ≤
        (N : ℝ) * (1 + ∑ j : Fin N, (n j : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
      have hterm (j : Fin N) : |(n j : ℝ)| ≤ (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (n i : ℝ)) (Finset.mem_univ j)))
      calc ∑ j : Fin N, |(n j : ℝ)|
          ≤ ∑ _j : Fin N, (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (N : ℝ) * (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le r
    rw [mul_pow, ← Real.rpow_natCast ((1 + ∑ i, (n i : ℝ) ^ 2) ^ (1 / 2 : ℝ)) r,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hpow
    calc ‖u.coeff n‖ * (∑ j : Fin N, |(n j : ℝ)|) ^ r
        ≤ ‖u.coeff n‖ * ((N : ℝ) ^ r * (1 + ∑ j, (n j : ℝ) ^ 2) ^ ((r : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = v r n := by dsimp only [v]; ring
  exact contDiff_tsum (fun n ↦ contDiff_const.mul (contDiff_torusChar k n)) hv_sum hbound

private theorem hasDerivAt_torusChar_update {N : ℕ} (j : Fin N) (n : Fin N → ℤ) (a : ℂ)
    (x : Fin N → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * torusChar n (Function.update x j t))
      (Complex.I * ((n j : ℂ) * a) * torusChar n (Function.update x j s)) s := by
  have hsum : ∀ t : ℝ, ∑ i, (n i : ℝ) * Function.update x j t i =
      (n j : ℝ) * t + ∑ i ∈ Finset.univ.erase j, (n i : ℝ) * x i := fun t ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hlin : HasDerivAt (fun t : ℝ ↦ (n j : ℝ) * t +
      ∑ i ∈ Finset.univ.erase j, (n i : ℝ) * x i) (n j : ℝ) s := by
    simpa using (((hasDerivAt_id s).const_mul (n j : ℝ)).add_const
      (∑ i ∈ Finset.univ.erase j, (n i : ℝ) * x i))
  have hphase : HasDerivAt
      (fun t : ℝ ↦ Complex.I * ((∑ i, (n i : ℝ) * Function.update x j t i : ℝ) : ℂ))
      (Complex.I * (n j : ℂ)) s := by
    simp_rw [hsum]
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hlin).const_mul Complex.I
  convert (HasDerivAt.cexp hphase).const_mul a using 1
  · funext t; simp [torusChar_def]
  · simp only [torusChar_def]; ring

private theorem fourierPartialOp_tsum {N : ℕ} (j : Fin N) (a : (Fin N → ℤ) → ℂ)
    (ha₀ : Summable fun n ↦ ‖a n‖) (ha₁ : Summable fun n ↦ |(n j : ℝ)| * ‖a n‖)
    (x : Fin N → ℝ) :
    fourierPartialOp j (fun y ↦ ∑' n, a n * torusChar n y) x =
      ∑' n, ((n j : ℂ) * a n) * torusChar n x := by
  have h0 : Summable fun n ↦ a n * torusChar n (Function.update x j 0) :=
    ha₀.of_norm_bounded fun n ↦ by rw [norm_mul, norm_torusChar, mul_one]
  have hd := hasDerivAt_tsum ha₁ (fun n t ↦ hasDerivAt_torusChar_update j n (a n) x t)
    (fun n t ↦ by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_torusChar, mul_one,
        le_rfl])
    h0 (x j)
  rw [fourierPartialOp_def, coordDeriv_def, hd.deriv, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Function.update_eq_self]
  calc (-Complex.I) * (Complex.I * ((n j : ℂ) * a n) * torusChar n x)
      = (-(Complex.I * Complex.I)) * ((n j : ℂ) * a n) * torusChar n x := by ring
    _ = ((n j : ℂ) * a n) * torusChar n x := by simp

private theorem iter_fourierPartialOp_tsum {N : ℕ} (j : Fin N) (M : ℕ) (a : (Fin N → ℤ) → ℂ)
    (ha : ∀ r ≤ M, Summable fun n ↦ |(n j : ℝ)| ^ r * ‖a n‖) :
    ∀ r ≤ M, (fourierPartialOp j)^[r] (fun y ↦ ∑' n, a n * torusChar n y) =
      fun x ↦ ∑' n, ((n j : ℂ) ^ r * a n) * torusChar n x
  | 0, _ => by simp
  | r + 1, hrM => by
      rw [Function.iterate_succ_apply', iter_fourierPartialOp_tsum j M a ha r (by omega)]
      funext x
      have ha₀ : Summable fun n ↦ ‖(n j : ℂ) ^ r * a n‖ :=
        (ha r (by omega)).congr fun n ↦ by rw [norm_mul, norm_pow, Complex.norm_intCast]
      have ha₁ : Summable fun n ↦ |(n j : ℝ)| * ‖(n j : ℂ) ^ r * a n‖ :=
        (ha (r + 1) hrM).congr fun n ↦ by
          rw [norm_mul, norm_pow, Complex.norm_intCast, pow_succ', mul_assoc]
      rw [fourierPartialOp_tsum j _ ha₀ ha₁ x]
      exact tsum_congr fun n ↦ by rw [pow_succ']; ring

private theorem abs_coord_pow_le_one_add_sq {N : ℕ} (j : Fin N) (r : ℕ) (n : Fin N → ℤ) :
    |(n j : ℝ)| ^ r ≤ (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ ((r : ℝ) / 2) := by
  have hbase : |(n j : ℝ)| ≤ (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (n i : ℝ)) (Finset.mem_univ j)))
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hbase r
  rwa [← Real.rpow_natCast ((1 + ∑ i, (n i : ℝ) ^ 2) ^ (1 / 2 : ℝ)) r,
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hpow

private theorem foldl_fourierPartialOp_tsum {N k : ℕ} {s : ℝ} (hs : (k : ℝ) + (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) (r₀ : ℕ) (b : (Fin N → ℤ) → ℂ),
      r₀ + (l.map α).sum ≤ k →
      (∀ n : Fin N → ℤ,
        ‖b n‖ ≤ (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ ((r₀ : ℝ) / 2) * ‖u.coeff n‖) →
      l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) (fun y ↦ ∑' n, b n * torusChar n y) =
        fun x ↦ ∑' n, ((l.map fun i ↦ (n i : ℂ) ^ α i).prod * b n) * torusChar n x
  | [], _, b, _, _ => by simp
  | j :: tl, r₀, b, hsum, hb => by
      simp only [List.map_cons, List.sum_cons] at hsum
      have ha : ∀ r ≤ α j, Summable fun n ↦ |(n j : ℝ)| ^ r * ‖b n‖ := fun r hr ↦ by
        have hle : r₀ + r ≤ k := by omega
        have hrs : ((r₀ + r : ℕ) : ℝ) + (N : ℝ) / 2 < s :=
          lt_of_le_of_lt (by linarith [Nat.cast_le (α := ℝ).2 hle]) hs
        refine (summable_freq_rpow_mul_norm_coeff hrs u).of_nonneg_of_le (fun _ ↦ by positivity)
          fun n ↦ ?_
        have hpos : 0 < 1 + ∑ i : Fin N, (n i : ℝ) ^ 2 := by positivity
        calc |(n j : ℝ)| ^ r * ‖b n‖
            ≤ (1 + ∑ i, (n i : ℝ) ^ 2) ^ ((r : ℝ) / 2) *
                ((1 + ∑ i, (n i : ℝ) ^ 2) ^ ((r₀ : ℝ) / 2) * ‖u.coeff n‖) :=
              mul_le_mul (abs_coord_pow_le_one_add_sq j r n) (hb n) (norm_nonneg _) (by positivity)
          _ = (1 + ∑ i, (n i : ℝ) ^ 2) ^ (((r₀ + r : ℕ) : ℝ) / 2) * ‖u.coeff n‖ := by
              rw [← mul_assoc, ← Real.rpow_add hpos]; push_cast; congr 2; ring
      rw [List.foldl_cons, iter_fourierPartialOp_tsum j (α j) b ha (α j) le_rfl]
      let b' : (Fin N → ℤ) → ℂ := fun n ↦ (n j : ℂ) ^ α j * b n
      have hb' : ∀ n : Fin N → ℤ,
          ‖b' n‖ ≤ (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ (((r₀ + α j : ℕ) : ℝ) / 2) * ‖u.coeff n‖ :=
        fun n ↦ by
          have hpos : 0 < 1 + ∑ i : Fin N, (n i : ℝ) ^ 2 := by positivity
          calc ‖b' n‖ = |(n j : ℝ)| ^ α j * ‖b n‖ := by
                  simp only [b', norm_mul, norm_pow, Complex.norm_intCast]
            _ ≤ (1 + ∑ i, (n i : ℝ) ^ 2) ^ ((α j : ℝ) / 2) *
                  ((1 + ∑ i, (n i : ℝ) ^ 2) ^ ((r₀ : ℝ) / 2) * ‖u.coeff n‖) :=
                mul_le_mul (abs_coord_pow_le_one_add_sq j (α j) n) (hb n) (norm_nonneg _)
                  (by positivity)
            _ = (1 + ∑ i, (n i : ℝ) ^ 2) ^ (((r₀ + α j : ℕ) : ℝ) / 2) * ‖u.coeff n‖ := by
                rw [← mul_assoc, ← Real.rpow_add hpos]; push_cast; congr 2; ring
      refine (foldl_fourierPartialOp_tsum hs u α tl (r₀ + α j) b' (by omega) hb').trans ?_
      funext x; refine tsum_congr fun n ↦ ?_
      simp only [List.map_cons, List.prod_cons, b']; ring

/-- For `(multiOrder α : ℝ) + N / 2 < s`, `multiPartialOp α (evalTorus u)` differentiates termwise:
`D^α (evalTorus u) x = ∑' n, n^α * u.coeff n * torusChar n x`. -/
theorem multiPartialOp_evalTorus {N : ℕ} {s : ℝ} {α : Fin N → ℕ}
    (hs : (multiOrder α : ℝ) + (N : ℝ) / 2 < s) (u : TorusSobolev N s) (x : Fin N → ℝ) :
    multiPartialOp α (evalTorus u) x =
      ∑' n : Fin N → ℤ, (multiPow (fun j ↦ (n j : ℝ)) α : ℂ) * u.coeff n * torusChar n x := by
  have hb : ∀ n : Fin N → ℤ,
      ‖u.coeff n‖ ≤ (1 + ∑ i : Fin N, (n i : ℝ) ^ 2) ^ (((0 : ℕ) : ℝ) / 2) * ‖u.coeff n‖ :=
    fun n ↦ by simp
  have hfold := foldl_fourierPartialOp_tsum hs u α (List.finRange N) 0 u.coeff
    (by simp [multiOrder_def, Fin.sum_univ_def]) hb
  have hev : evalTorus u = fun y ↦ ∑' n, u.coeff n * torusChar n y := funext (evalTorus_def u)
  rw [multiPartialOp_def, hev]
  refine (congrFun hfold x).trans (tsum_congr fun n ↦ ?_)
  rw [multiPow_def, Complex.ofReal_prod, Fin.prod_univ_def]; simp

/-- Termwise differentiation of `evalTorus u` for `multiOrder α ≤ k` when `(k : ℝ) + N / 2 < s`. -/
theorem multiPartialOp_evalTorus_of_le {N k : ℕ} {s : ℝ} (hs : (k : ℝ) + (N : ℝ) / 2 < s)
    (u : TorusSobolev N s) {α : Fin N → ℕ} (hα : multiOrder α ≤ k) (x : Fin N → ℝ) :
    multiPartialOp α (evalTorus u) x =
      ∑' n : Fin N → ℤ, (multiPow (fun j ↦ (n j : ℝ)) α : ℂ) * u.coeff n * torusChar n x :=
  multiPartialOp_evalTorus (lt_of_le_of_lt (by gcongr) hs) u x

private def resolventSobolev {N m : ℕ} (A : HomogEllipticOp N m) {τ : ℝ} (hτ : 0 ≤ τ)
    (g : L2Torus N) : TorusSobolev N (τ * (m : ℝ)) where
  coeff n := (((A.symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-τ) : ℝ) : ℂ) * torusFourierCoeff g n
  memℓp := by
    obtain ⟨c₁, hc₁, hlow⟩ := exists_symbol_add_one_lower_bound A
    rw [memℓp_gen_iff (by norm_num)]
    refine ((summable_norm_sq_torusFourierCoeff g).mul_left
      ((2 * Real.pi) ^ N * c₁ ^ (-2 * τ))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    let ξ : Fin N → ℝ := fun j ↦ (n j : ℝ)
    let r : ℝ := ∑ j : Fin N, ξ j ^ 2
    have h1r_pos : 0 < 1 + r := by positivity
    have hsym_pos : 0 < c₁ * (1 + r) ^ ((m : ℝ) / 2) := by positivity
    have hsym_le : (A.symbol ξ + 1) ^ (-2 * τ) ≤ c₁ ^ (-2 * τ) * (1 + r) ^ (-τ * (m : ℝ)) := by
      refine (Real.rpow_le_rpow_of_nonpos hsym_pos (hlow n) (by linarith)).trans_eq ?_
      rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg h1r_pos.le _), ← Real.rpow_mul h1r_pos.le]
      congr 2; ring
    have hpow_r : (1 + r) ^ (τ * (m : ℝ)) * (1 + r) ^ (-τ * (m : ℝ)) = 1 := by
      rw [← Real.rpow_add h1r_pos, show τ * (m : ℝ) + -τ * (m : ℝ) = 0 by ring, Real.rpow_zero]
    have hwt_nn : 0 ≤ (A.symbol ξ + 1) ^ (-τ) :=
      Real.rpow_nonneg (by linarith [A.symbol_nonneg ξ]) _
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ n), Real.norm_of_nonneg hwt_nn,
      mul_pow, mul_pow, normWeight_two_pi_sq, rpow_neg_sq (by linarith [A.symbol_nonneg ξ])]
    calc (2 * Real.pi) ^ N * (1 + r) ^ (τ * (m : ℝ)) *
          ((A.symbol ξ + 1) ^ (-2 * τ) * ‖torusFourierCoeff g n‖ ^ 2)
        ≤ (2 * Real.pi) ^ N * (1 + r) ^ (τ * (m : ℝ)) *
            ((c₁ ^ (-2 * τ) * (1 + r) ^ (-τ * (m : ℝ))) * ‖torusFourierCoeff g n‖ ^ 2) := by gcongr
      _ = (2 * Real.pi) ^ N * c₁ ^ (-2 * τ) *
            ((1 + r) ^ (τ * (m : ℝ)) * (1 + r) ^ (-τ * (m : ℝ))) * ‖torusFourierCoeff g n‖ ^ 2 := by
          ring
      _ = ((2 * Real.pi) ^ N * c₁ ^ (-2 * τ)) * ‖torusFourierCoeff g n‖ ^ 2 := by
          rw [hpow_r, mul_one]

/-- Helper monotonicity bound for `(multiOrder α : ℝ) / m + N / (2m) < τ` from
`(k : ℝ) / m + N / (2m) < τ` and `multiOrder α ≤ k`. -/
theorem resolvent_order_lt_of_le {N m k : ℕ} (A : HomogEllipticOp N m) {α : Fin N → ℕ}
    (hα : multiOrder α ≤ k) {τ : ℝ} (hτ : (k : ℝ) / m + (N : ℝ) / (2 * m) < τ) :
    (multiOrder α : ℝ) / m + (N : ℝ) / (2 * m) < τ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 A.order_pos
  have hdiv : (multiOrder α : ℝ) / m ≤ (k : ℝ) / m :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hα) hm.le
  linarith

/-- Smoothness and differentiation bridge: for `(k : ℝ) / m + N / (2m) < τ` and `multiOrder α ≤ k`,
the lifted resolvent `u₀ x = ellipticDerivResolventCLM A 0 _ g (torusQuot x)` is `C^k` smooth on
`ℝ^N` and satisfies `multiPartialOp α u₀ x = ellipticDerivResolventCLM A α _ g (torusQuot x)`. -/
theorem multiPartialOp_resolvent_eq {N m k : ℕ} (A : HomogEllipticOp N m) {α : Fin N → ℕ}
    (hα : multiOrder α ≤ k) {τ : ℝ} (hτ : (k : ℝ) / m + (N : ℝ) / (2 * m) < τ)
    (g : L2Torus N) :
    ContDiff ℝ k (fun x : Fin N → ℝ ↦
        ellipticDerivResolventCLM A 0
          (resolvent_order_lt_of_le A (by simp [multiOrder_def] : multiOrder (0 : Fin N → ℕ) ≤ k)
            hτ)
          g (torusQuot x)) ∧
      ∀ x : Fin N → ℝ,
        multiPartialOp α (fun y : Fin N → ℝ ↦
          ellipticDerivResolventCLM A 0
            (resolvent_order_lt_of_le A
              (by simp [multiOrder_def] : multiOrder (0 : Fin N → ℕ) ≤ k) hτ)
            g (torusQuot y)) x =
          ellipticDerivResolventCLM A α (resolvent_order_lt_of_le A hα hτ) g (torusQuot x) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 A.order_pos
  have hτ₀ := resolvent_order_lt_of_le A
    (by simp [multiOrder_def] : multiOrder (0 : Fin N → ℕ) ≤ k) hτ
  have hτ_nn : 0 ≤ τ := by
    have hnn : (0 : ℝ) ≤ (multiOrder (0 : Fin N → ℕ) : ℝ) / m + (N : ℝ) / (2 * m) := by positivity
    linarith
  have hs : (k : ℝ) + (N : ℝ) / 2 < τ * (m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hτ hm
    have hm_ne : (m : ℝ) ≠ 0 := hm.ne'
    have hsimp : ((k : ℝ) / m + (N : ℝ) / (2 * m)) * m = (k : ℝ) + (N : ℝ) / 2 := by
      field_simp [hm_ne]
    linarith
  let u : TorusSobolev N (τ * (m : ℝ)) := resolventSobolev A hτ_nn g
  have hu_eq : (fun x : Fin N → ℝ ↦ ellipticDerivResolventCLM A 0 hτ₀ g (torusQuot x)) =
      evalTorus u := by
    funext x; rw [ellipticDerivResolventCLM_apply_torusQuot, evalTorus_def]
    exact tsum_congr fun n ↦ by
      simp only [u, resolventSobolev, multiPow_zero, Complex.ofReal_one, one_mul]
  rw [hu_eq]
  refine ⟨contDiff_evalTorus_of_lt hs u, fun x ↦ ?_⟩
  rw [multiPartialOp_evalTorus_of_le hs u hα x, ellipticDerivResolventCLM_apply_torusQuot]
  exact tsum_congr fun n ↦ by simp only [u, resolventSobolev, mul_assoc]

end CompactEmbedding

/-! ### 5. Concrete Positive and Borderline Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive witness (`N = 1`, `A = -Δ`, `τ = 1`, `α = 0`): `(-Δ + I)^{-1}` on `L2Torus 1` is a
compact operator into `CTorus 1`. -/
theorem isCompactOperator_negLaplacian_resolvent_dim1 :
    IsCompactOperator
      (ellipticDerivResolventCLM (negLaplacianOp 1) 0 (τ := 1)
        (by simp [multiOrder_def]; norm_num)) :=
  isCompactOperator_ellipticDerivResolventCLM (negLaplacianOp 1) 0 _

/-- Positive witness (`N = 1`, `A = -Δ`, `τ = 1`, `α = Pi.single 0 1`):
`D_0 (-Δ + I)^{-1} : L2Torus 1 →L[ℂ] CTorus 1` is a compact operator. -/
theorem isCompactOperator_negLaplacian_deriv_resolvent_dim1 :
    IsCompactOperator
      (ellipticDerivResolventCLM (negLaplacianOp 1) (Pi.single 0 1) (τ := 1)
        (by simp; norm_num)) :=
  isCompactOperator_ellipticDerivResolventCLM (negLaplacianOp 1) (Pi.single 0 1) _

/-- Nontrivial concrete evaluation and `C^1` differentiation witness for `negLaplacianOp 1` at
`τ = 1` acting on the first Fourier mode `n = (fun _ : Fin 1 ↦ 1)`. -/
theorem negLaplacian_resolvent_dim1_single_mode :
    let n : Fin 1 → ℤ := fun _ ↦ 1
    let g₀ : L2Torus 1 :=
      torusL2Equiv 1 (PeriodicBox.single (fun _ : Fin 1 ↦ 2 * Real.pi) 0 n 1)
    let hτ₀ : (multiOrder (0 : Fin 1 → ℕ) : ℝ) / ((2 : ℕ) : ℝ) +
        ((1 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) < (1 : ℝ) := by simp [multiOrder_def]; norm_num
    let hτ₁ : (multiOrder (Pi.single 0 1 : Fin 1 → ℕ) : ℝ) / ((2 : ℕ) : ℝ) +
        ((1 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) < (1 : ℝ) := by simp; norm_num
    ContDiff ℝ 1 (fun x : Fin 1 → ℝ ↦
        ellipticDerivResolventCLM (negLaplacianOp 1) 0 hτ₀ g₀ (torusQuot x)) ∧
      (∀ x : Fin 1 → ℝ,
        multiPartialOp (Pi.single 0 1) (fun y : Fin 1 → ℝ ↦
          ellipticDerivResolventCLM (negLaplacianOp 1) 0 hτ₀ g₀ (torusQuot y)) x =
          ellipticDerivResolventCLM (negLaplacianOp 1) (Pi.single 0 1) hτ₁ g₀ (torusQuot x)) ∧
      ellipticDerivResolventCLM (negLaplacianOp 1) (Pi.single 0 1) hτ₁ g₀ (torusQuot 0) =
        (2 : ℂ)⁻¹ := by
  intro n g₀ hτ₀ hτ₁
  have hbridge := multiPartialOp_resolvent_eq (negLaplacianOp 1) (k := 1)
    (α := Pi.single 0 1) (τ := 1) (by simp) (by norm_num) g₀
  refine ⟨hbridge.1, hbridge.2, ?_⟩
  rw [ellipticDerivResolventCLM_apply_torusQuot]
  have hfc : ∀ k : Fin 1 → ℤ, torusFourierCoeff g₀ k = if k = n then 1 else 0 := fun k ↦ by
    dsimp only [g₀]; rw [torusFourierCoeff_torusL2Equiv, PeriodicBox.single_coeff]
  simp_rw [hfc]
  rw [tsum_eq_single n (fun k hk ↦ by simp [hk])]
  simp only [↓reduceIte, mul_one, multiPow_single, negLaplacianOp_symbol,
    Fin.sum_univ_one, Fin.isValue]
  rw [torusChar_def]
  simp [n]
  norm_num

/-- Sharpness witness in dimension `N = 1`: at `τ = 1 / 4 = N / (2 * m)` (`α = 0`, `m = 2`),
the resolvent weight `(A(n) + 1)^{-2τ}` fails to be summable. -/
theorem not_summable_negLaplacianOp_borderline_dim1 :
    ¬ Summable fun n : Fin 1 → ℤ ↦
      ((negLaplacianOp 1).symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * (1 / 4 : ℝ)) := by
  intro hsum
  have hinj : Function.Injective (fun k : ℕ ↦ fun _ : Fin 1 ↦ (k : ℤ)) := fun k₁ k₂ h ↦ by
    have h0 := congrFun h 0; dsimp only at h0; exact Int.ofNat.inj h0
  have hnat : Summable fun k : ℕ ↦ ((k : ℝ) ^ 2 + 1) ^ (-(1 / 2 : ℝ)) :=
    (hsum.comp_injective hinj).congr fun k ↦ by simp [negLaplacianOp_symbol]; ring_nf
  have hharm : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
    refine hnat.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq_pos : 0 < (k : ℝ) ^ 2 + 1 := by positivity
    have hle : (k : ℝ) ^ 2 + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hr := Real.rpow_le_rpow_of_nonpos hsq_pos hle (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    refine le_trans ?_ hr
    rw [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul hk_pos.le]
    norm_num; rw [Real.rpow_neg_one]
  exact Real.not_summable_natCast_inv ((_root_.summable_nat_add_iff 1).1 (by simpa using hharm))

/-- Sharpness witness in dimension `N = 2`: at `τ = 1 / 2 = N / (2 * m)` (`α = 0`, `m = 2`),
the resolvent weight `(A(n) + 1)^{-2τ}` fails to be summable. -/
theorem not_summable_negLaplacianOp_borderline_dim2 :
    ¬ Summable fun n : Fin 2 → ℤ ↦
      ((negLaplacianOp 2).symbol (fun j ↦ (n j : ℝ)) + 1) ^ (-2 * (1 / 2 : ℝ)) := by
  intro hsum
  let f : (Fin 2 → ℤ) → ℝ := fun n ↦ ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + 1)⁻¹
  have hf_sum : Summable f := hsum.congr fun n ↦ by
    simp only [f, negLaplacianOp_symbol, Fin.sum_univ_two, Fin.isValue]
    rw [show (-2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  let S (r : ℕ) : Finset (Fin 2 → ℤ) :=
    (Finset.Ico (2 ^ r : ℤ) (2 ^ (r + 1) : ℤ) ×ˢ
      Finset.Ico (2 ^ r : ℤ) (2 ^ (r + 1) : ℤ)).map
      ⟨fun p j ↦ if j = 0 then p.1 else p.2, fun p q h ↦ Prod.ext
        (by simpa using congrFun h 0) (by simpa using congrFun h 1)⟩
  have hshell (r : ℕ) : (1 / 9 : ℝ) ≤ ∑ n ∈ S r, f n := by
    rw [Finset.sum_map]
    have hterm : ∀ k ∈ Finset.Ico (2 ^ r : ℤ) (2 ^ (r + 1) : ℤ) ×ˢ
        Finset.Ico (2 ^ r : ℤ) (2 ^ (r + 1) : ℤ),
        ((9 : ℝ) * (4 : ℝ) ^ r)⁻¹ ≤ f (fun j ↦ if j = 0 then k.1 else k.2) := fun k hk ↦ by
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hk
      have hk1 : (k.1 : ℝ) ^ 2 ≤ ((2 ^ (r + 1) : ℤ) : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) ≤ (k.1 : ℝ) := by
          exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 ^ r).trans hk.1.1
        have h2 : (k.1 : ℝ) ≤ ((2 ^ (r + 1) : ℤ) : ℝ) := by exact_mod_cast hk.1.2.le
        nlinarith
      have hk2 : (k.2 : ℝ) ^ 2 ≤ ((2 ^ (r + 1) : ℤ) : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) ≤ (k.2 : ℝ) := by
          exact_mod_cast (by positivity : (0 : ℤ) ≤ 2 ^ r).trans hk.2.1
        have h2 : (k.2 : ℝ) ≤ ((2 ^ (r + 1) : ℤ) : ℝ) := by exact_mod_cast hk.2.2.le
        nlinarith
      have hden : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 + 1 ≤ (9 : ℝ) * (4 : ℝ) ^ r := by
        have h2r : ((2 ^ (r + 1) : ℤ) : ℝ) ^ 2 = (4 : ℝ) * (4 : ℝ) ^ r := by
          rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul, mul_comm (r + 1) 2, pow_mul,
            show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
        have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        linarith
      dsimp only [f]; simp only [Fin.isValue]; exact inv_anti₀ (by positivity) hden
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_product, Int.card_Ico]
    have hcard : (2 ^ (r + 1) - (2 ^ r : ℤ)).toNat = 2 ^ r := by
      have h2 : (2 ^ (r + 1) - (2 ^ r : ℤ)) = (2 ^ r : ℕ) := by push_cast; rw [pow_succ]; ring
      rw [h2, Int.toNat_natCast]
    rw [hcard, nsmul_eq_mul]; push_cast
    rw [show ((2 : ℝ) ^ r * (2 : ℝ) ^ r) = (4 : ℝ) ^ r by rw [← mul_pow]; norm_num]
    have h4pos : (4 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h4pos]; norm_num
  have hfin (M : ℕ) : (M : ℝ) * (1 / 9 : ℝ) ≤ ∑' n, f n := by
    have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint S := fun r₁ _ r₂ _ hne ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro n hn1 hn2; rw [Finset.mem_map] at hn1 hn2
      rcases hn1 with ⟨p₁, hp₁, rfl⟩; rcases hn2 with ⟨p₂, hp₂, hp_eq⟩
      have h0 : p₂.1 = p₁.1 := by
        have h := congrFun hp_eq 0
        change (if (0 : Fin 2) = 0 then p₂.1 else p₂.2) =
          (if (0 : Fin 2) = 0 then p₁.1 else p₁.2) at h
        simpa using h
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp₁ hp₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h2p : (2 ^ (r₁ + 1) : ℤ) ≤ 2 ^ r₂ := pow_le_pow_right₀ (by norm_num) hlt; omega
      · have h2p : (2 ^ (r₂ + 1) : ℤ) ≤ 2 ^ r₁ := pow_le_pow_right₀ (by norm_num) hlt; omega
    have hle_sum : (M : ℝ) * (1 / 9 : ℝ) ≤ ∑ n ∈ (Finset.range M).biUnion S, f n := by
      rw [Finset.sum_biUnion hdisj]
      calc (M : ℝ) * (1 / 9 : ℝ) = ∑ _r ∈ Finset.range M, (1 / 9 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.range M, ∑ n ∈ S r, f n := Finset.sum_le_sum fun r _ ↦ hshell r
    exact hle_sum.trans (hf_sum.sum_le_tsum _ fun _ _ ↦ by dsimp only [f]; positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (9 * ∑' n, f n)
  linarith [hfin M]

/-- Concrete witness of `InOperatorDomain (negLaplacianOp 1) 1` and `InSobolevSpace 1 2` on the
nontrivial first-mode function `g₀`. -/
theorem inOperatorDomain_negLaplacian_dim1_single_mode :
    let n : Fin 1 → ℤ := fun _ ↦ 1
    let g₀ : L2Torus 1 := torusL2Equiv 1 (PeriodicBox.single (fun _ : Fin 1 ↦ 2 * Real.pi) 0 n 1)
    InOperatorDomain (negLaplacianOp 1) 1 g₀ ∧ InSobolevSpace 1 2 g₀ := by
  intro n g₀; have hsob : InSobolevSpace 1 2 g₀ := by
    rw [inSobolevSpace_iff_exists_torusSobolev]
    refine ⟨PeriodicBox.single (fun _ : Fin 1 ↦ 2 * Real.pi) 2 n 1, fun k ↦ ?_⟩
    rw [torusFourierCoeff_torusL2Equiv, PeriodicBox.single_coeff, PeriodicBox.single_coeff]
  exact ⟨(inOperatorDomain_iff_inSobolevSpace (negLaplacianOp 1) zero_le_one g₀).2
    (by simpa using hsob), hsob⟩
end ConcreteWitnesses
end PaperLib.TorusElliptic
end

