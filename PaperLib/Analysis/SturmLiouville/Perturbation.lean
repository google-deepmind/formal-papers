/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SturmLiouville.Basic
public import PaperLib.Analysis.SturmLiouville.Prufer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sturm Oscillation, Spectral Simplicity, and Fréchet Differentiability of Eigenvalues

This module bridges the variational spectral theory (`PaperLib.Analysis.SturmLiouville.Basic`)
and integral Prüfer oscillation theory (`PaperLib.Analysis.SturmLiouville.Prufer`) for regular
Sturm–Liouville operators `L[q] u = -u'' + q u` on `(a, b) ⊂ ℝ` (`a < b`) with `q ∈ L²(a, b)`
and separated boundary conditions `u(a) cos α + u'(a) sin α = 0`,
`u(b) cos β + u'(b) sin β = 0`:

1. **`W^{2,2}(a, b)` eigenfunction lifts, simplicity, and Sturm oscillation**:
   * `eigvecWkp hab α β q n`: canonical `W^{2,2}(a, b)` lift of the `n`-th variational eigenfunction
     `eigvec hab α β q n`.
   * `eigvec_eq_smul_of_slBilinForm_eq`: simplicity of every Sturm–Liouville eigenspace.
   * `strictMono_eigval`: strict monotonicity `λ_0(q) < λ_1(q) < ⋯` for every `q ∈ L²(a, b)`.
   * `sturm_oscillation`: the continuous representative of `eigvec hab α β q n` has precisely `n`
     roots in `(a, b)`.
2. **Continuous Fréchet differentiability of eigenvalues on `L²(a, b)`**:
   * `eigvalDeriv hab α β q n : StrongDual ℝ (IntervalL2 a b)`: continuous linear functional
     `h ↦ ∫_a^b φ̃_n(q)(x)² h(x) dx`.
   * `hasStrictFDerivAt_eigval`, `hasFDerivAt_eigval`, `continuous_eigvalDeriv`, `contDiff_eigval`:
     `q ↦ eigval hab α β q n` is continuously Fréchet differentiable (`ContDiff ℝ 1`) on `L²(a, b)`
     with Fréchet derivative `eigvalDeriv hab α β q n`.

## Main declarations

* `SturmLiouville.eigvecWkp`, `SturmLiouville.lowerOrder_eigvecWkp`,
  `SturmLiouville.value_eigvecWkp`, `SturmLiouville.ae_pde_eigvecWkp`,
  `SturmLiouville.left_bc_eigvecWkp`, `SturmLiouville.right_bc_eigvecWkp`,
  `SturmLiouville.isSlOdeSolOn_eigvecWkp`.
* `SturmLiouville.eigvec_eq_smul_of_slBilinForm_eq`, `SturmLiouville.strictMono_eigval`,
  `SturmLiouville.sturm_oscillation`.
* `SturmLiouville.eigvalDeriv`, `SturmLiouville.eigvalDeriv_apply`,
  `SturmLiouville.hasStrictFDerivAt_eigval`, `SturmLiouville.hasFDerivAt_eigval`,
  `SturmLiouville.continuous_eigvalDeriv`, `SturmLiouville.contDiff_eigval`.

## References

* Y. Sh. Ilyasov, N. F. Valeev, *On an inverse spectral problem and a generalized Sturm's nodal
  theorem for nonlinear boundary value problems*, arXiv:1809.00229 (2018) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace SturmLiouville

/-! ### 1. `W^{2,2}(a, b)` Eigenfunction Lifts, Simplicity, and Sturm Oscillation -/

section OscillationSection

variable {a b : ℝ}

private theorem eigvecWkpSpec (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    ∃ w : TauCeti.Wkp MeasureTheory.volume (IntervalDomain a b) 2 2,
      TauCeti.Wkp.lowerOrder 1 w = (eigvec hab α β q n : IntervalH1 a b) ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
        -(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x =
          (eigval hab α β q n • energyValL hab α β (eigvec hab α β q n)) x) ∧
      energyRepL hab α β (eigvec hab α β q n) ⟨a, left_mem_Icc.2 hab.le⟩ * Real.cos α +
        TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨a, left_mem_Icc.2 hab.le⟩ *
          Real.sin α = 0 ∧
      energyRepL hab α β (eigvec hab α β q n) ⟨b, right_mem_Icc.2 hab.le⟩ * Real.cos β +
        TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨b, right_mem_Icc.2 hab.le⟩ *
          Real.sin β = 0 :=
  exists_wkp_two_of_slBilinForm_eq hab α β q
    (eigval hab α β q n • energyValL hab α β (eigvec hab α β q n))
    (eigvec hab α β q n)
    (fun v ↦ by rw [real_inner_smul_left]; exact slBilinForm_eigvec hab α β q n v)

/-- Canonical `W^{2,2}(a, b)` lift of the `n`-th Sturm–Liouville eigenfunction
`eigvec hab α β q n`. -/
def eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    TauCeti.Wkp MeasureTheory.volume (IntervalDomain a b) 2 2 :=
  (eigvecWkpSpec hab α β q n).choose

@[simp, grind =]
theorem lowerOrder_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    TauCeti.Wkp.lowerOrder 1 (eigvecWkp hab α β q n) = (eigvec hab α β q n : IntervalH1 a b) :=
  (eigvecWkpSpec hab α β q n).choose_spec.1

@[simp, grind =]
theorem value_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    TauCeti.Wkp.value 2 (eigvecWkp hab α β q n) = energyValL hab α β (eigvec hab α β q n) := by
  rw [← TauCeti.Wkp.value_lowerOrder_one, lowerOrder_eigvecWkp, energyValL_apply]

/-- Almost-everywhere differential equation `-(w'') + q w = λ_n(q) w` on `(a, b)` for
`eigvecWkp hab α β q n`. -/
theorem ae_pde_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
      -(TauCeti.Wkp.iteratedGradient 1 (eigvecWkp hab α β q n) x 1) +
        q x * TauCeti.Wkp.value 2 (eigvecWkp hab α β q n) x =
      eigval hab α β q n * TauCeti.Wkp.value 2 (eigvecWkp hab α β q n) x := by
  have hpde := (eigvecWkpSpec hab α β q n).choose_spec.2.1
  filter_upwards [hpde, MeasureTheory.Lp.coeFn_smul (eigval hab α β q n)
    (energyValL hab α β (eigvec hab α β q n))] with x hx hsmul
  change -(TauCeti.Wkp.iteratedGradient 1 (eigvecWkp hab α β q n) x 1) +
      q x * TauCeti.Wkp.value 2 (eigvecWkp hab α β q n) x =
    (eigval hab α β q n • energyValL hab α β (eigvec hab α β q n)) x at hx
  rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, value_eigvecWkp]

/-- Left separated boundary condition `w(a) cos α + w'(a) sin α = 0` for
`eigvecWkp hab α β q n`. -/
theorem left_bc_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    energyRepL hab α β (eigvec hab α β q n) ⟨a, left_mem_Icc.2 hab.le⟩ * Real.cos α +
      TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q n)
        ⟨a, left_mem_Icc.2 hab.le⟩ * Real.sin α = 0 :=
  (eigvecWkpSpec hab α β q n).choose_spec.2.2.1

/-- Right separated boundary condition `w(b) cos β + w'(b) sin β = 0` for
`eigvecWkp hab α β q n`. -/
theorem right_bc_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    energyRepL hab α β (eigvec hab α β q n) ⟨b, right_mem_Icc.2 hab.le⟩ * Real.cos β +
      TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q n)
        ⟨b, right_mem_Icc.2 hab.le⟩ * Real.sin β = 0 :=
  (eigvecWkpSpec hab α β q n).choose_spec.2.2.2

/-- Unit `L²(a, b)` normalization of `energyValL hab α β (eigvec hab α β q n)`. -/
theorem norm_energyValL_eigvec (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    ‖energyValL hab α β (eigvec hab α β q n)‖ = 1 := by
  rw [← eigenBasis_apply]
  exact (eigenBasis hab α β q).orthonormal.1 n

private lemma integrableOn_intervalL2 (q : IntervalL2 a b) :
    MeasureTheory.IntegrableOn q (Set.Ioo a b) MeasureTheory.volume := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  exact (MeasureTheory.Lp.memLp q).integrable one_le_two

private lemma isSlOdeSolOn_mono {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {a b c d : ℝ}
    (h : IsSlOdeSolOn q lam u u' a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsSlOdeSolOn q lam u u' c d := by
  have hsub := Icc_subset_Icc hac hdb
  refine ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2.1.mono_set (Ioo_subset_Ioo hac hdb),
    fun t ht ↦ (h.2.2.2.1 t (hsub ht)).mono hsub, fun t ht ↦ ?_⟩
  have hc : c ∈ Icc a b := hsub ⟨le_rfl, ht.1.trans ht.2⟩
  have ht_ab : t ∈ Icc a b := hsub ht
  have hint : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun s ↦ (q s - lam) * u s) volume x y := by
    intro x y hax hxy hyb
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hxy]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
    have hql : MeasureTheory.IntegrableOn (fun s ↦ q s - lam) (Set.Ioo x y) :=
      (h.2.2.1.mono_set (Ioo_subset_Ioo hax hyb)).sub
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine (hql.norm.mul_const (max M 0)).mono'
      (hql.aestronglyMeasurable.mul
        ((h.1.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hax hyb))).aestronglyMeasurable
          measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((hM s (Ioo_subset_Icc_self (Ioo_subset_Ioo hax hyb hs))).trans (le_max_left M 0))
      (abs_nonneg _)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint a c le_rfl hac hc.2) (hint c t hc.1 ht.1 ht_ab.2)
  rw [← h.2.2.2.2 c hc, ← h.2.2.2.2 t ht_ab] at hadj
  linarith

/-- Carathéodory Sturm–Liouville ODE solution property on `[a, b]` for
`eigvecWkp hab α β q n`. -/
theorem isSlOdeSolOn_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    IsSlOdeSolOn q (eigval hab α β q n)
      (fun t ↦ energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le t))
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q n)
        (projIcc a b hab.le t)) a b := by
  have h := isSlOdeSolOn_of_wkp_two hab (integrableOn_intervalL2 q)
    (eigvecWkp hab α β q n) (ae_pde_eigvecWkp hab α β q n)
  simpa only [lowerOrder_eigvecWkp, energyRepL_apply] using h

private lemma sq_add_sq_ne_zero_eigvecWkp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    ∀ t ∈ Set.Icc a b,
      (energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le t)) ^ 2 +
      (TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q n)
        (projIcc a b hab.le t)) ^ 2 ≠ 0 := by
  let u : ℝ → ℝ := fun t ↦ energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le t)
  let u' : ℝ → ℝ := fun t ↦
    TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q n) (projIcc a b hab.le t)
  have hsol : IsSlOdeSolOn q (eigval hab α β q n) u u' a b := isSlOdeSolOn_eigvecWkp hab α β q n
  by_contra! hnot
  obtain ⟨t₀, ht₀, hzero⟩ := hnot
  have hu0 : u t₀ = 0 := by nlinarith [sq_nonneg (u t₀), sq_nonneg (u' t₀)]
  have hu'0 : u' t₀ = 0 := by nlinarith [sq_nonneg (u t₀), sq_nonneg (u' t₀)]
  have hR := eqOn_zero_of_isSlOdeSolOn_left ht₀.2 (isSlOdeSolOn_mono hsol ht₀.1 le_rfl) hu0 hu'0
  have hL := eqOn_zero_of_isSlOdeSolOn_right hab.le hsol
    (hR.1 (right_mem_Icc.mpr ht₀.2)) (hR.2 (right_mem_Icc.mpr ht₀.2))
  have hval0 : energyValL hab α β (eigvec hab α β q n) = 0 := by
    rw [energyValL_apply]
    apply MeasureTheory.Lp.ext
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
        (eigvec hab α β q n : IntervalH1 a b),
      ae_restrict_mem measurableSet_Ioo,
      MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo a b))] with
      x hx hxI hz
    rw [hx, hz, Pi.zero_apply]
    exact hL.1 (Ioo_subset_Icc_self hxI)
  have hnorm := norm_energyValL_eigvec hab α β q n
  rw [hval0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma energySpace_eq_of_energyValL_eq (hab : a < b) (α β : ℝ)
    {u v : EnergySpace hab α β} (h : energyValL hab α β u = energyValL hab α β v) : u = v := by
  simp only [energyValL_apply] at h
  exact Subtype.ext (TauCeti.W1p.ext_value h)

/-- **Simplicity of Sturm–Liouville eigenvalues**: any `v ∈ EnergySpace hab α β` satisfying the weak
eigenvalue equation at `eigval hab α β q n` is a scalar multiple of `eigvec hab α β q n`. -/
theorem eigvec_eq_smul_of_slBilinForm_eq (hab : a < b) (α β : ℝ) (q : IntervalL2 a b)
    (n : ℕ) (v : EnergySpace hab α β)
    (hv : ∀ w : EnergySpace hab α β,
      slBilinForm hab α β q v w =
        eigval hab α β q n * ⟪energyValL hab α β v, energyValL hab α β w⟫_ℝ) :
    ∃ c : ℝ, v = c • eigvec hab α β q n := by
  obtain ⟨wv, hwv_lo, hwv_pde, hwv_lbc, -⟩ := exists_wkp_two_of_slBilinForm_eq hab α β q
    (eigval hab α β q n • energyValL hab α β v) v
    (fun w ↦ by rw [real_inner_smul_left]; exact hv w)
  have hsol_v : IsSlOdeSolOn q (eigval hab α β q n)
      (fun t ↦ energyRepL hab α β v (projIcc a b hab.le t))
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab wv (projIcc a b hab.le t)) a b := by
    have h := isSlOdeSolOn_of_wkp_two hab (integrableOn_intervalL2 q) wv (by
      filter_upwards [hwv_pde, MeasureTheory.Lp.coeFn_smul (eigval hab α β q n)
        (energyValL hab α β v)] with x hx hsmul
      change -(TauCeti.Wkp.iteratedGradient 1 wv x 1) + q x * TauCeti.Wkp.value 2 wv x =
        (eigval hab α β q n • energyValL hab α β v) x at hx
      rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, ← TauCeti.Wkp.value_lowerOrder_one, hwv_lo,
        energyValL_apply])
    simpa only [hwv_lo, energyRepL_apply] using h
  have hbc_v :
      (fun t ↦ energyRepL hab α β v (projIcc a b hab.le t)) a * Real.cos α +
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab wv (projIcc a b hab.le t)) a *
        Real.sin α = 0 := by
    simpa only [projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using hwv_lbc
  have hbc_n :
      (fun t ↦ energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le t)) a * Real.cos α +
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q n)
        (projIcc a b hab.le t)) a * Real.sin α = 0 := by
    simpa only [projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using left_bc_eigvecWkp hab α β q n
  obtain ⟨c, hc, -⟩ := eq_smul_of_isSlOdeSolOn_leftBC hab hsol_v
    (isSlOdeSolOn_eigvecWkp hab α β q n) hbc_v hbc_n
    (sq_add_sq_ne_zero_eigvecWkp hab α β q n a (left_mem_Icc.mpr hab.le))
  refine ⟨c, energySpace_eq_of_energyValL_eq hab α β ?_⟩
  rw [map_smul, energyValL_apply, energyValL_apply]
  apply MeasureTheory.Lp.ext
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (v : IntervalH1 a b),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (eigvec hab α β q n : IntervalH1 a b),
    MeasureTheory.Lp.coeFn_smul c (TauCeti.W1p.value (eigvec hab α β q n : IntervalH1 a b)),
    ae_restrict_mem measurableSet_Ioo] with x hxv hxn hsmul hxI
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hxv, hxn]
  exact hc (Ioo_subset_Icc_self hxI)

/-- **Strict monotonicity of Sturm–Liouville eigenvalues**: `λ_0(q) < λ_1(q) < ⋯` for every
`q ∈ L²(a, b)`. -/
theorem strictMono_eigval (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    StrictMono (eigval hab α β q) := by
  intro m n hmn
  refine lt_of_le_of_ne (monotone_eigval hab α β q hmn.le) fun heq ↦ ?_
  obtain ⟨c, hc⟩ := eigvec_eq_smul_of_slBilinForm_eq hab α β q n (eigvec hab α β q m)
    (fun w ↦ by rw [← heq]; exact slBilinForm_eigvec hab α β q m w)
  have hbasis : eigenBasis hab α β q m = c • eigenBasis hab α β q n := by
    rw [eigenBasis_apply, eigenBasis_apply, hc, map_smul]
  have h1 : ⟪eigenBasis hab α β q m, eigenBasis hab α β q m⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (eigenBasis hab α β q).orthonormal.1 m, one_pow]
  have h0 : ⟪eigenBasis hab α β q n, eigenBasis hab α β q m⟫_ℝ = 0 :=
    (eigenBasis hab α β q).orthonormal.2 hmn.ne.symm
  nth_rewrite 1 [hbasis] at h1
  rw [inner_smul_left, h0, mul_zero] at h1
  exact one_ne_zero h1.symm

/-- **Sturm's oscillation theorem**: for every `q ∈ L²(a, b)` and `n ≥ 0`, the continuous
representative of the `n`-th eigenfunction `eigvec hab α β q n` has precisely `n` roots in
`(a, b)`. -/
theorem sturm_oscillation (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    HasExactRoots
      (fun x ↦ energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le x)) a b n := by
  refine sturm_oscillation_ode hab
    (u := fun m t ↦ energyRepL hab α β (eigvec hab α β q m) (projIcc a b hab.le t))
    (u' := fun m t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab (eigvecWkp hab α β q m)
      (projIcc a b hab.le t))
    (fun m ↦ isSlOdeSolOn_eigvecWkp hab α β q m)
    (fun m ↦ sq_add_sq_ne_zero_eigvecWkp hab α β q m)
    (fun m ↦ ⟨by simpa only [projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using
        left_bc_eigvecWkp hab α β q m,
      by simpa only [projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)] using
        right_bc_eigvecWkp hab α β q m⟩)
    (strictMono_eigval hab α β q)
    (fun μ w w' hsol hw_a hw_b hortho ↦ ?_) n
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.1
  have hw_mem : MemLp w 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    MemLp.of_bound (hsol.1.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo)
      (max M 0) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0))
  set wLp : IntervalL2 a b := hw_mem.toLp w
  have hw_inner : ∀ m : ℕ, ⟪eigenBasis hab α β q m, wLp⟫_ℝ = 0 := fun m ↦ by
    rw [MeasureTheory.L2.inner_def, eigenBasis_apply, energyValL_apply]
    have hint : (∫ x in Set.Ioo a b, ⟪TauCeti.W1p.value (eigvec hab α β q m : IntervalH1 a b) x,
        wLp x⟫_ℝ) = ∫ x in a..b,
        energyRepL hab α β (eigvec hab α β q m) (projIcc a b hab.le x) * w x := by
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
        (eigvec hab α β q m : IntervalH1 a b), hw_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, energyRepL_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hint, hortho m]
  have hwLp0 : wLp = 0 := by
    apply (eigenBasis hab α β q).repr.injective
    ext m
    rw [(eigenBasis hab α β q).repr_apply_apply wLp m, map_zero]
    exact hw_inner m
  have hwae : w =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] 0 := by
    filter_upwards [hw_mem.coeFn_toLp,
      MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo a b))] with x h1 h2
    change (hw_mem.toLp w : ℝ → ℝ) x = w x at h1
    rw [← h1, show hw_mem.toLp w = wLp from rfl, hwLp0, h2]
  have hwIoo : Set.EqOn w 0 (Set.Ioo a b) := Measure.eqOn_open_of_ae_eq hwae isOpen_Ioo
    (hsol.1.mono Ioo_subset_Icc_self) (continuousOn_const : ContinuousOn (0 : ℝ → ℝ) _)
  exact hwIoo.of_subset_closure hsol.1 (continuousOn_const : ContinuousOn (0 : ℝ → ℝ) _)
    Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])

end OscillationSection

/-! ### 2. Continuous Fréchet Differentiability of Eigenvalues on `L²(a, b)` -/

section FrechetSection

variable {a b : ℝ}

private lemma mulRep_memLp (hab : a < b) (h : IntervalL2 a b) (u : IntervalH1 a b) :
    MemLp (fun x ↦ h x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) 2
      (MeasureTheory.volume.restrict (Set.Ioo a b)) := by
  have hcont : Continuous
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) :=
    (TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  refine (MeasureTheory.Lp.memLp h).of_le_mul (c := ‖TauCeti.W1p.intervalRepresentativeL hab u‖)
    ((MeasureTheory.Lp.aestronglyMeasurable h).mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((TauCeti.W1p.intervalRepresentativeL hab u).norm_coe_le_norm _) (abs_nonneg _)

private def mulRepBilin (hab : a < b) :
    IntervalL2 a b →L[ℝ] IntervalH1 a b →L[ℝ] IntervalL2 a b :=
  let repBound : ℝ := ((b - a)⁻¹ + 1) *
    (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
  let B₀ : IntervalL2 a b →ₗ[ℝ] IntervalH1 a b →ₗ[ℝ] IntervalL2 a b :=
    LinearMap.mk₂ ℝ
      (fun h u ↦ (mulRep_memLp hab h u).toLp _)
      (fun h₁ h₂ u ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [(mulRep_memLp hab (h₁ + h₂) u).coeFn_toLp,
          (mulRep_memLp hab h₁ u).coeFn_toLp, (mulRep_memLp hab h₂ u).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add h₁ h₂,
          MeasureTheory.Lp.coeFn_add ((mulRep_memLp hab h₁ u).toLp _)
            ((mulRep_memLp hab h₂ u).toLp _)] with x h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, add_mul])
      (fun c h u ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [(mulRep_memLp hab (c • h) u).coeFn_toLp,
          (mulRep_memLp hab h u).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c h,
          MeasureTheory.Lp.coeFn_smul c ((mulRep_memLp hab h u).toLp _)] with x hch hh hs1 hs2
        rw [hch, hs2, Pi.smul_apply, smul_eq_mul, hh, hs1, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun h u₁ u₂ ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [(mulRep_memLp hab h (u₁ + u₂)).coeFn_toLp,
          (mulRep_memLp hab h u₁).coeFn_toLp, (mulRep_memLp hab h u₂).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add ((mulRep_memLp hab h u₁).toLp _)
            ((mulRep_memLp hab h u₂).toLp _)] with x h12 h1 h2 ha
        rw [h12, ha, Pi.add_apply, h1, h2, map_add, add_apply, mul_add])
      (fun c h u ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [(mulRep_memLp hab h (c • u)).coeFn_toLp,
          (mulRep_memLp hab h u).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c ((mulRep_memLp hab h u).toLp _)] with x hcu hu hs
        rw [hcu, hs, Pi.smul_apply, smul_eq_mul, hu, map_smul, smul_apply,
          smul_eq_mul]
        ring)
  B₀.mkContinuous₂ repBound fun h u ↦ by
    refine (MeasureTheory.Lp.norm_le_add_of_ae_norm_le (F := ℝ) (G := ℝ) (H := ℝ) (q := (2 : ℝ≥0∞))
      (f := (mulRep_memLp hab h u).toLp _) (g := h) (h := h) (a := repBound * ‖u‖) (b := 0)
      (mul_nonneg (by positivity) (norm_nonneg u)) le_rfl ?_).trans_eq (by ring)
    filter_upwards [(mulRep_memLp hab h u).coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, abs_mul, zero_mul, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((TauCeti.W1p.intervalRepresentativeL hab u).norm_coe_le_norm _).trans
        (TauCeti.W1p.norm_intervalRepresentativeL_le hab u)) (abs_nonneg _)

private lemma inner_mulRepBilin_energyValL (hab : a < b) (α β : ℝ)
    (h : IntervalL2 a b) (u v : EnergySpace hab α β) :
    ⟪mulRepBilin hab h (u : IntervalH1 a b), energyValL hab α β v⟫_ℝ =
      ∫ x in Set.Ioo a b,
        h x * energyRepL hab α β u (projIcc a b hab.le x) *
          energyRepL hab α β v (projIcc a b hab.le x) := by
  rw [MeasureTheory.L2.inner_def, energyValL_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(mulRep_memLp hab h (u : IntervalH1 a b)).coeFn_toLp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (v : IntervalH1 a b)] with x hx1 hx2
  change ⟪(mulRep_memLp hab h (u : IntervalH1 a b)).toLp _ x,
    TauCeti.W1p.value (v : IntervalH1 a b) x⟫_ℝ = _
  rw [hx1, hx2, RCLike.inner_apply, RCLike.conj_to_real, energyRepL_apply, energyRepL_apply]
  ring

private lemma eigvecSq_memLp (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    MemLp (fun x ↦ (energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le x)) ^ 2) 2
      (MeasureTheory.volume.restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hcont : Continuous
      (fun x ↦ (energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le x)) ^ 2) :=
    ((energyRepL hab α β (eigvec hab α β q n)).continuous.comp continuous_projIcc).pow 2
  exact MemLp.of_bound hcont.aestronglyMeasurable
    (‖energyRepL hab α β (eigvec hab α β q n)‖ ^ 2)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using
        (energyRepL hab α β (eigvec hab α β q n)).norm_coe_le_norm (projIcc a b hab.le x)))

/-- The Fréchet derivative functional `Dλ_n(q) : L²(a, b) →L[ℝ] ℝ` given by
`h ↦ ∫_a^b φ̃_n(q)(x)² h(x) dx`. -/
def eigvalDeriv (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    StrongDual ℝ (IntervalL2 a b) :=
  InnerProductSpace.toDual ℝ (IntervalL2 a b) ((eigvecSq_memLp hab α β q n).toLp _)

@[simp, grind =]
theorem eigvalDeriv_apply (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ)
    (h : IntervalL2 a b) :
    eigvalDeriv hab α β q n h =
      ∫ x in Set.Ioo a b,
        (energyRepL hab α β (eigvec hab α β q n) (projIcc a b hab.le x)) ^ 2 * h x := by
  rw [eigvalDeriv, InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(eigvecSq_memLp hab α β q n).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

private def clampBall (q₀ q : IntervalL2 a b) : IntervalL2 a b :=
  if ‖q - q₀‖ ≤ 1 then q else q₀

private lemma norm_clampBall_le (q₀ q : IntervalL2 a b) : ‖clampBall q₀ q‖ ≤ ‖q₀‖ + 1 := by
  dsimp only [clampBall]; split_ifs with h
  · calc ‖q‖ = ‖(q - q₀) + q₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖q₀‖ := add_le_add h le_rfl
      _ = ‖q₀‖ + 1 := add_comm _ _
  · linarith

private lemma integrable_potential_prod_rep (hab : a < b) (q : IntervalL2 a b)
    (u v : IntervalH1 a b) :
    MeasureTheory.Integrable (fun x ↦
      q x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
        TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x))
      (MeasureTheory.volume.restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hcont_u : Continuous
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) :=
    (TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hcont_v : Continuous
      (fun x ↦ TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)) :=
    (TauCeti.W1p.intervalRepresentativeL hab v).continuous.comp continuous_projIcc
  have hmem_v : MemLp (fun x ↦ TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)) 2
      (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    MemLp.of_bound hcont_v.aestronglyMeasurable ‖TauCeti.W1p.intervalRepresentativeL hab v‖
      (Eventually.of_forall fun x ↦
        (TauCeti.W1p.intervalRepresentativeL hab v).norm_coe_le_norm (projIcc a b hab.le x))
  have hmem_qu : MemLp (fun x ↦
      q x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)) 2
      (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    (MeasureTheory.Lp.memLp q).of_le_mul (c := ‖TauCeti.W1p.intervalRepresentativeL hab u‖)
      ((MeasureTheory.Lp.aestronglyMeasurable q).mul hcont_u.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((TauCeti.W1p.intervalRepresentativeL hab u).norm_coe_le_norm _) (abs_nonneg _))
  exact hmem_qu.integrable_mul hmem_v

private lemma slBilinForm_sub (hab : a < b) (α β : ℝ) (q₁ q₂ : IntervalL2 a b)
    (u v : EnergySpace hab α β) :
    slBilinForm hab α β q₁ u v - slBilinForm hab α β q₂ u v =
      ⟪mulRepBilin hab (q₁ - q₂) (u : IntervalH1 a b), energyValL hab α β v⟫_ℝ := by
  simp only [slBilinForm_apply, inner_mulRepBilin_energyValL, energyRepL_apply]
  have h1 := integrable_potential_prod_rep hab q₁ u.val v.val
  have h2 := integrable_potential_prod_rep hab q₂ u.val v.val
  have hring :
      (⟪TauCeti.W1p.gradient (u : IntervalH1 a b), TauCeti.W1p.gradient (v : IntervalH1 a b)⟫_ℝ +
        boundaryPairing hab α β u v +
        ∫ x in Set.Ioo a b, q₁ x *
          TauCeti.W1p.intervalRepresentativeL hab u.val (projIcc a b hab.le x) *
          TauCeti.W1p.intervalRepresentativeL hab v.val (projIcc a b hab.le x)) -
      (⟪TauCeti.W1p.gradient (u : IntervalH1 a b), TauCeti.W1p.gradient (v : IntervalH1 a b)⟫_ℝ +
        boundaryPairing hab α β u v +
        ∫ x in Set.Ioo a b, q₂ x *
          TauCeti.W1p.intervalRepresentativeL hab u.val (projIcc a b hab.le x) *
          TauCeti.W1p.intervalRepresentativeL hab v.val (projIcc a b hab.le x)) =
      (∫ x in Set.Ioo a b, q₁ x *
        TauCeti.W1p.intervalRepresentativeL hab u.val (projIcc a b hab.le x) *
        TauCeti.W1p.intervalRepresentativeL hab v.val (projIcc a b hab.le x)) -
      (∫ x in Set.Ioo a b, q₂ x *
        TauCeti.W1p.intervalRepresentativeL hab u.val (projIcc a b hab.le x) *
        TauCeti.W1p.intervalRepresentativeL hab v.val (projIcc a b hab.le x)) := by ring
  rw [hring, ← MeasureTheory.integral_sub h1 h2]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_sub q₁ q₂] with x hx
  rw [hx, Pi.sub_apply]; ring

private lemma norm_energyValL_le (hab : a < b) (α β : ℝ) (u : EnergySpace hab α β) :
    ‖energyValL hab α β u‖ ≤ ‖u‖ := by
  rw [energyValL_apply]
  exact TauCeti.W1p.norm_value_le (u : IntervalH1 a b)

private def slSolMap (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b) (hq : ‖q‖ ≤ R) :
    IntervalL2 a b →L[ℝ] EnergySpace hab α β :=
  (isCoercive_slBilinForm_add_coerciveShift hab α β q hq).formSolutionMap (energyValL hab α β)

private def slSolOp (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b) (hq : ‖q‖ ≤ R) :
    IntervalL2 a b →L[ℝ] IntervalL2 a b :=
  (isCoercive_slBilinForm_add_coerciveShift hab α β q hq).formSolutionOperator (energyValL hab α β)

private lemma slSolOp_apply (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b) (hq : ‖q‖ ≤ R)
    (f : IntervalL2 a b) :
    slSolOp hab α β R q hq f = energyValL hab α β (slSolMap hab α β R q hq f) :=
  (isCoercive_slBilinForm_add_coerciveShift hab α β q hq).formSolutionOperator_apply
    (energyValL hab α β) f

private lemma apply_slSolMap (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b) (hq : ‖q‖ ≤ R)
    (f : IntervalL2 a b) (v : EnergySpace hab α β) :
    slBilinForm hab α β q (slSolMap hab α β R q hq f) v +
      coerciveShift a b α β R *
        ⟪energyValL hab α β (slSolMap hab α β R q hq f), energyValL hab α β v⟫_ℝ =
      ⟪f, energyValL hab α β v⟫_ℝ := by
  have heq := (isCoercive_slBilinForm_add_coerciveShift hab α β q hq).apply_formSolutionMap
    (energyValL hab α β) f v
  simpa only [slSolMap, add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply,
    ← energyValL_apply] using heq

private lemma eq_slSolMap (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b) (hq : ‖q‖ ≤ R)
    {f : IntervalL2 a b} {u : EnergySpace hab α β}
    (hu : ∀ v : EnergySpace hab α β,
      slBilinForm hab α β q u v +
        coerciveShift a b α β R * ⟪energyValL hab α β u, energyValL hab α β v⟫_ℝ =
      ⟪f, energyValL hab α β v⟫_ℝ) :
    u = slSolMap hab α β R q hq f := by
  refine (isCoercive_slBilinForm_add_coerciveShift hab α β q hq).eq_formSolutionMap
    (energyValL hab α β) fun v ↦ ?_
  simpa only [add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply, ← energyValL_apply] using hu v

private lemma norm_slSolMap_le_two (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b)
    (hq : ‖q‖ ≤ R) (f : IntervalL2 a b) :
    ‖slSolMap hab α β R q hq f‖ ≤ 2 * ‖f‖ := by
  set u := slSolMap hab α β R q hq f
  have hcoerc := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q hq u
  have heq := apply_slSolMap hab α β R q hq f u
  rw [← real_inner_self_eq_norm_sq (energyValL hab α β u)] at hcoerc
  have hle : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ := by
    calc (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪f, energyValL hab α β u⟫_ℝ := by linarith
      _ ≤ ‖f‖ * ‖energyValL hab α β u‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_energyValL_le hab α β u) (norm_nonneg f)
  rcases eq_or_ne ‖u‖ 0 with hu0 | hune
  · rw [hu0]; positivity
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) hune.symm
    nlinarith [sq ‖u‖]

private lemma slSolMap_sub (hab : a < b) (α β R : ℝ) (q₁ q₂ : IntervalL2 a b)
    (hq₁ : ‖q₁‖ ≤ R) (hq₂ : ‖q₂‖ ≤ R) (f : IntervalL2 a b) :
    slSolMap hab α β R q₁ hq₁ f - slSolMap hab α β R q₂ hq₂ f =
      -slSolMap hab α β R q₁ hq₁
        (mulRepBilin hab (q₁ - q₂) (slSolMap hab α β R q₂ hq₂ f : IntervalH1 a b)) := by
  set u₁ := slSolMap hab α β R q₁ hq₁ f
  set u₂ := slSolMap hab α β R q₂ hq₂ f
  have heq : -(u₁ - u₂) =
      slSolMap hab α β R q₁ hq₁ (mulRepBilin hab (q₁ - q₂) (u₂ : IntervalH1 a b)) := by
    refine eq_slSolMap hab α β R q₁ hq₁ fun v ↦ ?_
    have h1 := apply_slSolMap hab α β R q₁ hq₁ f v
    have h2 := apply_slSolMap hab α β R q₂ hq₂ f v
    have hdiff := slBilinForm_sub hab α β q₁ q₂ u₂ v
    rw [map_neg, map_sub, neg_apply, sub_apply, map_neg, map_sub, inner_neg_left, inner_sub_left]
    linarith
  rw [← heq, neg_neg]

private lemma hasStrictFDerivAt_solutionOperator (hab : a < b) (α β : ℝ)
    (q₀ : IntervalL2 a b) :
    let R : ℝ := ‖q₀‖ + 1
    let U : IntervalL2 a b → IntervalL2 a b →L[ℝ] EnergySpace hab α β :=
      fun q ↦ slSolMap hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q)
    let S : IntervalL2 a b → IntervalL2 a b →L[ℝ] IntervalL2 a b :=
      fun q ↦ slSolOp hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q)
    let DS : IntervalL2 a b →L[ℝ] (IntervalL2 a b →L[ℝ] IntervalL2 a b) :=
      -((ContinuousLinearMap.compL ℝ (IntervalL2 a b) (IntervalL2 a b) (IntervalL2 a b)
          (S q₀)).comp
        ((mulRepBilin hab).flip.comp
          ((energySubmodule hab α β).subtypeL.comp (U q₀)))).flip
    HasStrictFDerivAt S DS q₀ := by
  intro R U S DS
  set K_rep : ℝ := ‖mulRepBilin hab‖
  have hK_nn : 0 ≤ K_rep := norm_nonneg _
  have hS_apply : ∀ q f, S q f = energyValL hab α β (U q f) :=
    fun q f ↦ slSolOp_apply hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q) f
  have hU_bound : ∀ q f, ‖U q f‖ ≤ 2 * ‖f‖ :=
    fun q f ↦ norm_slSolMap_le_two hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q) f
  have hS_bound : ∀ q f, ‖S q f‖ ≤ 2 * ‖f‖ := fun q f ↦ by
    rw [hS_apply]
    exact (norm_energyValL_le hab α β (U q f)).trans (hU_bound q f)
  have hmul_bound : ∀ (h : IntervalL2 a b) (v : EnergySpace hab α β),
      ‖mulRepBilin hab h (v : IntervalH1 a b)‖ ≤ K_rep * ‖h‖ * ‖v‖ := fun h v ↦ by
    have h1 := (mulRepBilin hab).le_opNorm₂ h (v : IntervalH1 a b)
    simpa [K_rep] using h1
  have hU_lip : ∀ q₁ q₂ f, ‖U q₁ f - U q₂ f‖ ≤
      4 * K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := fun q₁ q₂ f ↦ by
    rw [slSolMap_sub hab α β R (clampBall q₀ q₁) (clampBall q₀ q₂)
      (norm_clampBall_le q₀ q₁) (norm_clampBall_le q₀ q₂) f, norm_neg]
    calc ‖U q₁ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂) (U q₂ f : IntervalH1 a b))‖
        ≤ 2 * ‖mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂) (U q₂ f : IntervalH1 a b)‖ :=
          hU_bound q₁ _
      _ ≤ 2 * (K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖U q₂ f‖) := by
          gcongr; exact hmul_bound _ _
      _ ≤ 2 * (K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * (2 * ‖f‖)) := by
          gcongr; exact hU_bound q₂ f
      _ = 4 * K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := by ring
  have hS_lip : ∀ q₁ q₂ f, ‖S q₁ f - S q₂ f‖ ≤
      4 * K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := fun q₁ q₂ f ↦ by
    rw [hS_apply, hS_apply, ← map_sub]
    exact (norm_energyValL_le hab α β _).trans (hU_lip q₁ q₂ f)
  have hDS_apply : ∀ h f, DS h f = -S q₀ (mulRepBilin hab h (U q₀ f : IntervalH1 a b)) :=
    fun _ _ ↦ rfl
  have hquad : ∀ q₁ q₂ : IntervalL2 a b,
      ‖S q₁ - S q₂ - DS (clampBall q₀ q₁ - clampBall q₀ q₂)‖ ≤
        16 * K_rep ^ 2 *
          (‖clampBall q₀ q₁ - clampBall q₀ q₂‖ + ‖clampBall q₀ q₂ - q₀‖) *
          ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ := by
    intro q₁ q₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hsplit : (S q₁ - S q₂ - DS (clampBall q₀ q₁ - clampBall q₀ q₂)) f =
        -(S q₁ - S q₀)
          (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂) (U q₂ f : IntervalH1 a b)) -
        S q₀ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
          ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b)) := by
      set d := mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
      have hU_eq : U q₁ f - U q₂ f = -U q₁ (d (U q₂ f : IntervalH1 a b)) :=
        slSolMap_sub hab α β R (clampBall q₀ q₁) (clampBall q₀ q₂)
          (norm_clampBall_le q₀ q₁) (norm_clampBall_le q₀ q₂) f
      have hS_eq : S q₁ f - S q₂ f = -S q₁ (d (U q₂ f : IntervalH1 a b)) := by
        rw [hS_apply, hS_apply, ← map_sub, hU_eq, map_neg, ← hS_apply]
      have hlin : d (U q₂ f : IntervalH1 a b) - d (U q₀ f : IntervalH1 a b) =
          d ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b) := by
        rw [← map_sub]; rfl
      rw [sub_apply, sub_apply, sub_apply, hS_eq, hDS_apply]
      change -S q₁ (d (U q₂ f : IntervalH1 a b)) -
          -S q₀ (d (U q₀ f : IntervalH1 a b)) =
        -(S q₁ (d (U q₂ f : IntervalH1 a b)) - S q₀ (d (U q₂ f : IntervalH1 a b))) -
          S q₀ (d ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b))
      rw [← hlin, map_sub]
      abel
    have hterm1 :
        ‖-(S q₁ - S q₀)
          (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂) (U q₂ f : IntervalH1 a b))‖ ≤
        8 * K_rep ^ 2 * ‖clampBall q₀ q₁ - q₀‖ * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := by
      rw [norm_neg]
      calc ‖(S q₁ - S q₀)
              (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂) (U q₂ f : IntervalH1 a b))‖
          = ‖S q₁ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
                (U q₂ f : IntervalH1 a b)) -
              S q₀ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
                (U q₂ f : IntervalH1 a b))‖ := rfl
        _ ≤ 4 * K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₀‖ *
              ‖mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
                (U q₂ f : IntervalH1 a b)‖ := hS_lip q₁ q₀ _
        _ ≤ 4 * K_rep * ‖clampBall q₀ q₁ - q₀‖ *
              (K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖U q₂ f‖) := by
            rw [show clampBall q₀ q₀ = q₀ by simp [clampBall]]
            gcongr; exact hmul_bound _ (U q₂ f)
        _ ≤ 4 * K_rep * ‖clampBall q₀ q₁ - q₀‖ *
              (K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * (2 * ‖f‖)) := by
            gcongr; exact hU_bound q₂ f
        _ = 8 * K_rep ^ 2 * ‖clampBall q₀ q₁ - q₀‖ * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ *
              ‖f‖ := by ring
    have hterm2 :
        ‖S q₀ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
          ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b))‖ ≤
        8 * K_rep ^ 2 * ‖clampBall q₀ q₂ - q₀‖ * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := by
      calc ‖S q₀ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
              ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b))‖
          ≤ 2 * ‖mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
              ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b)‖ := hS_bound q₀ _
        _ ≤ 2 * (K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖U q₂ f - U q₀ f‖) := by
            gcongr; exact hmul_bound _ (U q₂ f - U q₀ f)
        _ ≤ 2 * (K_rep * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ *
              (4 * K_rep * ‖clampBall q₀ q₂ - q₀‖ * ‖f‖)) := by
            gcongr
            simpa only [show clampBall q₀ q₀ = q₀ by simp [clampBall]] using hU_lip q₂ q₀ f
        _ = 8 * K_rep ^ 2 * ‖clampBall q₀ q₂ - q₀‖ * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ *
              ‖f‖ := by ring
    have htri : ‖clampBall q₀ q₁ - q₀‖ ≤
        ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ + ‖clampBall q₀ q₂ - q₀‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (clampBall q₀ q₁ - clampBall q₀ q₂) (clampBall q₀ q₂ - q₀)
    have hdq2_le : ‖clampBall q₀ q₂ - q₀‖ ≤
        ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ + ‖clampBall q₀ q₂ - q₀‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    calc ‖(S q₁ - S q₂ - DS (clampBall q₀ q₁ - clampBall q₀ q₂)) f‖
        ≤ ‖-(S q₁ - S q₀)
              (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂) (U q₂ f : IntervalH1 a b))‖ +
          ‖S q₀ (mulRepBilin hab (clampBall q₀ q₁ - clampBall q₀ q₂)
            ((U q₂ f - U q₀ f : EnergySpace hab α β) : IntervalH1 a b))‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ 8 * K_rep ^ 2 * ‖clampBall q₀ q₁ - q₀‖ * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ +
          8 * K_rep ^ 2 * ‖clampBall q₀ q₂ - q₀‖ * ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ :=
          add_le_add hterm1 hterm2
      _ ≤ 8 * K_rep ^ 2 * (‖clampBall q₀ q₁ - clampBall q₀ q₂‖ + ‖clampBall q₀ q₂ - q₀‖) *
            ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ +
          8 * K_rep ^ 2 * (‖clampBall q₀ q₁ - clampBall q₀ q₂‖ + ‖clampBall q₀ q₂ - q₀‖) *
            ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := by gcongr
      _ = 16 * K_rep ^ 2 * (‖clampBall q₀ q₁ - clampBall q₀ q₂‖ + ‖clampBall q₀ q₂ - q₀‖) *
            ‖clampBall q₀ q₁ - clampBall q₀ q₂‖ * ‖f‖ := by ring
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (48 * K_rep ^ 2 + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have h1_le : ‖p.1 - q₀‖ ≤ 1 := by linarith [hp.1]
  have h2_le : ‖p.2 - q₀‖ ≤ 1 := by linarith [hp.2]
  have hc1 : clampBall q₀ p.1 = p.1 := by simp [clampBall, h1_le]
  have hc2 : clampBall q₀ p.2 = p.2 := by simp [clampBall, h2_le]
  have hhq := hquad p.1 p.2
  rw [hc1, hc2] at hhq
  have hdiff_le : ‖p.1 - p.2‖ ≤ 2 * δ := by
    calc ‖p.1 - p.2‖ = ‖(p.1 - q₀) - (p.2 - q₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖p.1 - q₀‖ + ‖p.2 - q₀‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add hp.1.le hp.2.le
      _ = 2 * δ := by ring
  have hsum_le : ‖p.1 - p.2‖ + ‖p.2 - q₀‖ ≤ 3 * δ := by linarith [hp.2]
  have hmul_eps : 16 * K_rep ^ 2 * (3 * δ) ≤ ε := by
    have hδ2 : δ ≤ ε / (48 * K_rep ^ 2 + 1) := min_le_right _ _
    have h48 : 16 * K_rep ^ 2 * (3 * δ) = (48 * K_rep ^ 2) * δ := by ring
    rw [h48]
    calc (48 * K_rep ^ 2) * δ ≤ (48 * K_rep ^ 2) * (ε / (48 * K_rep ^ 2 + 1)) := by gcongr
      _ = ((48 * K_rep ^ 2) / (48 * K_rep ^ 2 + 1)) * ε := by ring
      _ ≤ 1 * ε := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε := one_mul ε
  calc ‖S p.1 - S p.2 - DS (p.1 - p.2)‖
      ≤ 16 * K_rep ^ 2 * (‖p.1 - p.2‖ + ‖p.2 - q₀‖) * ‖p.1 - p.2‖ := hhq
    _ ≤ 16 * K_rep ^ 2 * (3 * δ) * ‖p.1 - p.2‖ := by gcongr
    _ ≤ ε * ‖p.1 - p.2‖ := by gcongr

private lemma eigval_add_coerciveShift_pos (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b)
    (hq : ‖q‖ ≤ R) (m : ℕ) :
    0 < eigval hab α β q m + coerciveShift a b α β R := by
  set u := eigvec hab α β q m
  have hcoerc := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q hq u
  have heig := slBilinForm_eigvec hab α β q m u
  have hnorm1 : ‖energyValL hab α β u‖ = 1 := norm_energyValL_eigvec hab α β q m
  rw [real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one] at heig
  have hu_ge : 1 ≤ ‖u‖ := hnorm1 ▸ norm_energyValL_le hab α β u
  rw [heig, hnorm1, one_pow, mul_one] at hcoerc
  nlinarith [sq_nonneg (‖u‖ - 1)]

private lemma slSolMap_eigenBasis (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b)
    (hq : ‖q‖ ≤ R) (m : ℕ) :
    slSolMap hab α β R q hq (eigenBasis hab α β q m) =
      (eigval hab α β q m + coerciveShift a b α β R)⁻¹ • eigvec hab α β q m := by
  refine (eq_slSolMap hab α β R q hq (u := (eigval hab α β q m + coerciveShift a b α β R)⁻¹ •
      eigvec hab α β q m) (f := eigenBasis hab α β q m) fun v ↦ ?_).symm
  set c₀ : ℝ := coerciveShift a b α β R
  have hne : eigval hab α β q m + c₀ ≠ 0 := (eigval_add_coerciveShift_pos hab α β R q hq m).ne'
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul,
    real_inner_smul_left, slBilinForm_eigvec hab α β q m v, eigenBasis_apply]
  field_simp [hne]

private lemma slSolOp_eigenBasis (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b)
    (hq : ‖q‖ ≤ R) (m : ℕ) :
    slSolOp hab α β R q hq (eigenBasis hab α β q m) =
      (eigval hab α β q m + coerciveShift a b α β R)⁻¹ • eigenBasis hab α β q m := by
  rw [slSolOp_apply, slSolMap_eigenBasis hab α β R q hq m, map_smul, eigenBasis_apply]

private lemma slSolOp_symm (hab : a < b) (α β R : ℝ) (q : IntervalL2 a b)
    (hq : ‖q‖ ≤ R) (x y : IntervalL2 a b) :
    ⟪slSolOp hab α β R q hq x, y⟫_ℝ = ⟪x, slSolOp hab α β R q hq y⟫_ℝ := by
  set ux := slSolMap hab α β R q hq x
  set uy := slSolMap hab α β R q hq y
  have hx : slBilinForm hab α β q ux uy +
      coerciveShift a b α β R * ⟪energyValL hab α β ux, energyValL hab α β uy⟫_ℝ =
      ⟪x, energyValL hab α β uy⟫_ℝ := apply_slSolMap hab α β R q hq x uy
  have hy : slBilinForm hab α β q uy ux +
      coerciveShift a b α β R * ⟪energyValL hab α β uy, energyValL hab α β ux⟫_ℝ =
      ⟪y, energyValL hab α β ux⟫_ℝ := apply_slSolMap hab α β R q hq y ux
  calc ⟪slSolOp hab α β R q hq x, y⟫_ℝ
      = ⟪y, energyValL hab α β ux⟫_ℝ := by rw [slSolOp_apply, real_inner_comm]
    _ = slBilinForm hab α β q uy ux +
          coerciveShift a b α β R * ⟪energyValL hab α β uy, energyValL hab α β ux⟫_ℝ := hy.symm
    _ = slBilinForm hab α β q ux uy +
          coerciveShift a b α β R * ⟪energyValL hab α β ux, energyValL hab α β uy⟫_ℝ := by
          rw [slBilinForm_symm hab α β q uy ux, real_inner_comm (energyValL hab α β uy)]
    _ = ⟪x, energyValL hab α β uy⟫_ℝ := hx
    _ = ⟪x, slSolOp hab α β R q hq y⟫_ℝ := by rw [slSolOp_apply]

private lemma continuous_of_hasStrictFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {f' : E → E →L[ℝ] F} (hf : ∀ x, HasStrictFDerivAt f (f' x) x) :
    Continuous f' := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set ε₁ : ℝ := ε / 4
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, hstrict⟩ :=
    Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp (hf x₀).isLittleO hε₁)
  refine ⟨δ₁ / 2, by positivity, fun x hx ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖f' x - f' x₀‖ ≤ 2 * ε₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨δ₂, hδ₂, hfderiv⟩ :=
      Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp (hf x).hasFDerivAt.isLittleO hε₁)
    set t : ℝ := min (δ₁ / (4 * ‖v‖)) (δ₂ / (2 * ‖v‖))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    set y : E := x + t • v
    have hyx : dist y x = t * ‖v‖ := by
      simp [y, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hy_ball2 : y ∈ Metric.ball x δ₂ := by
      rw [Metric.mem_ball, hyx]
      have ht2 : t ≤ δ₂ / (2 * ‖v‖) := min_le_right _ _
      calc t * ‖v‖ ≤ (δ₂ / (2 * ‖v‖)) * ‖v‖ := by gcongr
        _ = δ₂ / 2 := by field_simp [hv_pos.ne']
        _ < δ₂ := half_lt_self hδ₂
    have hyx_ball1 : (y, x) ∈ Metric.ball (x₀, x₀) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hx.trans (half_lt_self hδ₁)⟩
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ = t * ‖v‖ + dist x x₀ := by rw [hyx]
        _ ≤ (δ₁ / (4 * ‖v‖)) * ‖v‖ + dist x x₀ := by gcongr; exact min_le_left _ _
        _ = δ₁ / 4 + dist x x₀ := by field_simp [hv_pos.ne']
        _ < δ₁ / 4 + δ₁ / 2 := by linarith [Metric.mem_ball.mp hx]
        _ < δ₁ := by linarith
    have h1 := hstrict hyx_ball1
    have h2 := hfderiv hy_ball2
    have hy_sub : y - x = t • v := add_sub_cancel_left x (t • v)
    rw [hy_sub] at h1 h2
    have hsub_eq : (f' x - f' x₀) (t • v) =
        (f y - f x - f' x₀ (t • v)) - (f y - f x - f' x (t • v)) := by
      simp only [sub_apply]
      abel
    have hnorm_smul : ‖(f' x - f' x₀) (t • v)‖ ≤ (2 * ε₁) * (t * ‖v‖) := by
      calc ‖(f' x - f' x₀) (t • v)‖
          = ‖(f y - f x - f' x₀ (t • v)) - (f y - f x - f' x (t • v))‖ := by rw [hsub_eq]
        _ ≤ ‖f y - f x - f' x₀ (t • v)‖ + ‖f y - f x - f' x (t • v)‖ := norm_sub_le _ _
        _ ≤ ε₁ * ‖t • v‖ + ε₁ * ‖t • v‖ := add_le_add h1 h2
        _ = (2 * ε₁) * (t * ‖v‖) := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hnorm_smul
    have hmul_comm : t * (2 * ε₁ * ‖v‖) = (2 * ε₁) * (t * ‖v‖) := by ring
    exact le_of_mul_le_mul_left (hmul_comm ▸ hnorm_smul) ht_pos
  dsimp only [ε₁] at hle
  linarith

/-- **Strict Fréchet differentiability of eigenvalues on `L²(a, b)`**: for every `n ≥ 0`,
`q ↦ eigval hab α β q n` is strictly Fréchet differentiable at every `q₀ ∈ L²(a, b)` with
derivative `eigvalDeriv hab α β q₀ n`. -/
theorem hasStrictFDerivAt_eigval (hab : a < b) (α β : ℝ) (q₀ : IntervalL2 a b) (n : ℕ) :
    HasStrictFDerivAt (fun q : IntervalL2 a b ↦ eigval hab α β q n)
      (eigvalDeriv hab α β q₀ n) q₀ := by
  set R : ℝ := ‖q₀‖ + 1
  set c₀ : ℝ := coerciveShift a b α β R
  set U : IntervalL2 a b → IntervalL2 a b →L[ℝ] EnergySpace hab α β :=
    fun q ↦ slSolMap hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q)
  set S : IntervalL2 a b → IntervalL2 a b →L[ℝ] IntervalL2 a b :=
    fun q ↦ slSolOp hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q)
  set DS : IntervalL2 a b →L[ℝ] (IntervalL2 a b →L[ℝ] IntervalL2 a b) :=
    -((ContinuousLinearMap.compL ℝ (IntervalL2 a b) (IntervalL2 a b) (IntervalL2 a b)
        (S q₀)).comp
      ((mulRepBilin hab).flip.comp
        ((energySubmodule hab α β).subtypeL.comp (U q₀)))).flip
  have hS_deriv : HasStrictFDerivAt S DS q₀ := hasStrictFDerivAt_solutionOperator hab α β q₀
  have hDS_apply : ∀ h f, DS h f = -S q₀ (mulRepBilin hab h (U q₀ f : IntervalH1 a b)) :=
    fun _ _ ↦ rfl
  set u₀ : IntervalL2 a b := eigenBasis hab α β q₀ n
  set μ₀ : ℝ := (eigval hab α β q₀ n + c₀)⁻¹
  have hlam₀_pos : 0 < eigval hab α β q₀ n + c₀ :=
    eigval_add_coerciveShift_pos hab α β R q₀ (by linarith : ‖q₀‖ ≤ R) n
  have hμ₀_pos : 0 < μ₀ := inv_pos.mpr hlam₀_pos
  have hu₀_norm : ‖u₀‖ = 1 := (eigenBasis hab α β q₀).orthonormal.1 n
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
  have hq₀_clamp : clampBall q₀ q₀ = q₀ := by simp [clampBall]
  have hS_eigen : ∀ q : IntervalL2 a b, ∀ m : ℕ,
      S q (eigenBasis hab α β (clampBall q₀ q) m) =
        (eigval hab α β (clampBall q₀ q) m + c₀)⁻¹ • eigenBasis hab α β (clampBall q₀ q) m :=
    fun q m ↦ slSolOp_eigenBasis hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q) m
  have hS_symm : ∀ q : IntervalL2 a b, ∀ x y : IntervalL2 a b, ⟪S q x, y⟫_ℝ = ⟪x, S q y⟫_ℝ :=
    fun q x y ↦ slSolOp_symm hab α β R (clampBall q₀ q) (norm_clampBall_le q₀ q) x y
  have hS₀_u₀ : S q₀ u₀ = μ₀ • u₀ := by
    simpa only [u₀, μ₀, hq₀_clamp] using hS_eigen q₀ n
  let E₁ := IntervalL2 a b
  let E₂ := IntervalL2 a b × ℝ
  let F : E₁ × E₂ → E₂ := fun p ↦ (S p.1 p.2.1 - p.2.2 • p.2.1, ⟪p.2.1, u₀⟫_ℝ - 1)
  let qProj : E₁ × E₂ →L[ℝ] E₁ := ContinuousLinearMap.fst ℝ E₁ E₂
  let uProj : E₁ × E₂ →L[ℝ] IntervalL2 a b :=
    (ContinuousLinearMap.fst ℝ (IntervalL2 a b) ℝ).comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  let μProj : E₁ × E₂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (IntervalL2 a b) ℝ).comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  let DF : E₁ × E₂ →L[ℝ] E₂ :=
    ((DS.flip u₀).comp qProj + (S q₀).comp uProj - (μ₀ • uProj + μProj.smulRight u₀)).prod
      ((innerSL ℝ u₀).comp uProj)
  have hDF_apply : ∀ (h : IntervalL2 a b) (δu : IntervalL2 a b) (δμ : ℝ),
      DF (h, (δu, δμ)) = (DS h u₀ + S q₀ δu - μ₀ • δu - δμ • u₀, ⟪δu, u₀⟫_ℝ) := by
    intro h δu δμ
    apply Prod.ext
    · change ((DS.flip u₀).comp qProj + (S q₀).comp uProj -
          (μ₀ • uProj + μProj.smulRight u₀)) (h, (δu, δμ)) =
        DS h u₀ + S q₀ δu - μ₀ • δu - δμ • u₀
      simp only [qProj, uProj, μProj, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply]
      abel
    · change ⟪u₀, δu⟫_ℝ = ⟪δu, u₀⟫_ℝ
      exact real_inner_comm _ _
  have h_F : HasStrictFDerivAt F DF (q₀, (u₀, μ₀)) := by
    let B_ev := ContinuousLinearMap.id ℝ (IntervalL2 a b →L[ℝ] IntervalL2 a b)
    have h_Su_raw := B_ev.hasStrictFDerivAt_of_bilinear
      (hS_deriv.comp (q₀, (u₀, μ₀)) hasStrictFDerivAt_fst) uProj.hasStrictFDerivAt
    have h_Su_eq : (B_ev.precompR (E₁ × E₂) (S q₀) uProj +
        B_ev.precompL (E₁ × E₂) (DS.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) u₀) =
        (DS.flip u₀).comp qProj + (S q₀).comp uProj := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp only [B_ev, qProj, uProj, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.coe_id', id_eq]
      abel
    have h_Su : HasStrictFDerivAt (fun p : E₁ × E₂ ↦ S p.1 p.2.1)
        ((DS.flip u₀).comp qProj + (S q₀).comp uProj) (q₀, (u₀, μ₀)) :=
      h_Su_eq ▸ h_Su_raw
    have h_smul_raw : HasStrictFDerivAt (fun p : E₁ × E₂ ↦ p.2.2 • p.2.1)
        (μProj (q₀, (u₀, μ₀)) • uProj + μProj.smulRight (uProj (q₀, (u₀, μ₀))))
        (q₀, (u₀, μ₀)) :=
      μProj.hasStrictFDerivAt.smul uProj.hasStrictFDerivAt
    have h_smul_eq : (μProj (q₀, (u₀, μ₀)) • uProj +
        μProj.smulRight (uProj (q₀, (u₀, μ₀)))) =
        (μ₀ • uProj + μProj.smulRight u₀) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp only [uProj, μProj, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply]
    have h_smul : HasStrictFDerivAt (fun p : E₁ × E₂ ↦ p.2.2 • p.2.1)
        (μ₀ • uProj + μProj.smulRight u₀) (q₀, (u₀, μ₀)) :=
      h_smul_eq ▸ h_smul_raw
    have h_inn : HasStrictFDerivAt (fun p : E₁ × E₂ ↦ ⟪p.2.1, u₀⟫_ℝ - 1)
        ((innerSL ℝ u₀).comp uProj) (q₀, (u₀, μ₀)) := by
      have hfun : (fun p : E₁ × E₂ ↦ ⟪p.2.1, u₀⟫_ℝ - 1) =
          fun p : E₁ × E₂ ↦ ((innerSL ℝ u₀).comp uProj) p - 1 := by
        ext p
        change ⟪p.2.1, u₀⟫_ℝ - 1 = ⟪u₀, p.2.1⟫_ℝ - 1
        rw [real_inner_comm]
      rw [hfun]
      exact ((innerSL ℝ u₀).comp uProj).hasStrictFDerivAt.sub_const 1
    exact (h_Su.sub h_smul).prodMk h_inn
  set L : E₂ →L[ℝ] E₂ := DF ∘L ContinuousLinearMap.inr ℝ E₁ E₂
  have hL_apply : ∀ (δu : IntervalL2 a b) (δμ : ℝ),
      L (δu, δμ) = (S q₀ δu - μ₀ • δu - δμ • u₀, ⟪δu, u₀⟫_ℝ) := by
    intro δu δμ
    change DF (0, (δu, δμ)) = _
    rw [hDF_apply, map_zero, zero_apply, zero_add]
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨δu, δμ⟩ h0
    rw [hL_apply, Prod.ext_iff] at h0
    rcases h0 with ⟨h1, h2⟩
    change S q₀ δu - μ₀ • δu - δμ • u₀ = 0 at h1
    change ⟪δu, u₀⟫_ℝ = 0 at h2
    have hinner_u₀ : ⟪S q₀ δu - μ₀ • δu - δμ • u₀, u₀⟫_ℝ = 0 := by rw [h1, inner_zero_left]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hS_symm q₀ δu u₀, hS₀_u₀, real_inner_smul_right, h2, hu₀_inner] at hinner_u₀
    have hδμ : δμ = 0 := by linarith
    rw [hδμ, zero_smul, sub_zero] at h1
    have hδu_ortho : ∀ m : ℕ, ⟪δu, eigenBasis hab α β q₀ m⟫_ℝ = 0 := by
      intro m
      rcases eq_or_ne m n with rfl | hmn
      · exact h2
      · have hm_pos : 0 < eigval hab α β q₀ m + c₀ :=
          eigval_add_coerciveShift_pos hab α β R q₀ (by linarith : ‖q₀‖ ≤ R) m
        have him : ⟪S q₀ δu - μ₀ • δu, eigenBasis hab α β q₀ m⟫_ℝ = 0 := by
          rw [h1, inner_zero_left]
        have hSm : S q₀ (eigenBasis hab α β q₀ m) =
            (eigval hab α β q₀ m + c₀)⁻¹ • eigenBasis hab α β q₀ m := by
          simpa only [hq₀_clamp] using hS_eigen q₀ m
        rw [inner_sub_left, real_inner_smul_left, hS_symm q₀ δu _, hSm,
          real_inner_smul_right] at him
        have hne_eig : (eigval hab α β q₀ m + c₀)⁻¹ - μ₀ ≠ 0 := by
          intro heq
          have hinv : (eigval hab α β q₀ m + c₀)⁻¹ = (eigval hab α β q₀ n + c₀)⁻¹ := by linarith
          have heig_eq : eigval hab α β q₀ m = eigval hab α β q₀ n := by
            linarith [inv_injective hinv]
          exact hmn ((strictMono_eigval hab α β q₀).injective heig_eq)
        exact mul_eq_zero.mp (by linarith :
          ((eigval hab α β q₀ m + c₀)⁻¹ - μ₀) * ⟪δu, eigenBasis hab α β q₀ m⟫_ℝ = 0) |>.resolve_left
          hne_eig
    have hδu : δu = 0 := by
      apply (eigenBasis hab α β q₀).repr.injective
      ext m
      rw [(eigenBasis hab α β q₀).repr_apply_apply δu m, map_zero, real_inner_comm]
      exact hδu_ortho m
    exact Prod.ext hδu hδμ
  have hL_surj : Function.Surjective L := by
    let M : Submodule ℝ (IntervalL2 a b) := (Submodule.span ℝ {u₀})ᗮ
    have hM_closed : IsClosed (M : Set (IntervalL2 a b)) := Submodule.isClosed_orthogonal _
    have : CompleteSpace M := hM_closed.completeSpace_coe
    have hS₀_maps : ∀ x ∈ M, S q₀ x ∈ M := by
      intro x hx z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      have hxu : ⟪x, u₀⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hx u₀ (Submodule.mem_span_singleton_self u₀)
      have h1 : ⟪S q₀ x, u₀⟫_ℝ = 0 := by
        rw [hS_symm q₀ x u₀, hS₀_u₀, real_inner_smul_right, hxu, mul_zero]
      rw [real_inner_smul_left, real_inner_comm, h1, mul_zero]
    let T : M →L[ℝ] M := M.orthogonalProjectionOnto.comp ((S q₀).comp M.subtypeL)
    have hT_val : ∀ x : M, (T x : IntervalL2 a b) = S q₀ x := fun x ↦ by
      have hproj : M.orthogonalProjectionOnto (S q₀ x) = ⟨S q₀ x, hS₀_maps x.val x.property⟩ :=
        M.orthogonalProjectionOnto_mem_subspace_eq_self ⟨S q₀ x, hS₀_maps x.val x.property⟩
      exact congrArg Subtype.val hproj
    have hS₀_eq : S q₀ = (energyValL hab α β).comp (U q₀) :=
      ContinuousLinearMap.ext fun x ↦
        slSolOp_apply hab α β R (clampBall q₀ q₀) (norm_clampBall_le q₀ q₀) x
    have hS₀_comp : IsCompactOperator (S q₀) := by
      rw [hS₀_eq]
      exact (isCompactOperator_energyValL hab α β).comp_clm (U q₀)
    have hT_comp : IsCompactOperator T :=
      (hS₀_comp.comp_clm M.subtypeL).clm_comp M.orthogonalProjectionOnto
    have hT_not_eig : ¬ Module.End.HasEigenvalue (T : Module.End ℝ M) μ₀ := by
      intro heig
      obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
      have hTx : T x = μ₀ • x := hx.apply_eq_smul
      have hSx : S q₀ (x : IntervalL2 a b) = μ₀ • (x : IntervalL2 a b) := by
        rw [← hT_val x, hTx, Submodule.coe_smul]
      have hx_ortho : ⟪(x : IntervalL2 a b), u₀⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact x.property u₀ (Submodule.mem_span_singleton_self u₀)
      have hLx : L ((x : IntervalL2 a b), 0) = (0, 0) := by
        rw [hL_apply, hSx, sub_self, zero_smul, sub_zero, hx_ortho]
      have hx0 : ((x : IntervalL2 a b), (0 : ℝ)) = (0, 0) :=
        hL_inj (hLx.trans (map_zero L).symm)
      exact hx.2 (Subtype.ext (congrArg Prod.fst hx0))
    have hT_res := (hT_comp.hasEigenvalue_or_mem_resolventSet hμ₀_pos.ne').resolve_left hT_not_eig
    rw [spectrum.mem_resolventSet_iff, ← IsUnit.neg_iff,
      ContinuousLinearMap.isUnit_iff_bijective] at hT_res
    rintro ⟨y, r⟩
    set δμ : ℝ := -⟪y, u₀⟫_ℝ
    set y' : IntervalL2 a b := y + δμ • u₀
    have hy'M : y' ∈ M := by
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      have huy : ⟪u₀, y⟫_ℝ = ⟪y, u₀⟫_ℝ := real_inner_comm _ _
      rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, hu₀_inner, huy]
      dsimp only [δμ]; ring
    obtain ⟨w, hw⟩ := hT_res.2 ⟨y', hy'M⟩
    have hw_eq : S q₀ (w : IntervalL2 a b) - μ₀ • (w : IntervalL2 a b) = y + δμ • u₀ := by
      have hw' : ((-(μ₀ • ContinuousLinearMap.id ℝ M - T) w : M) : IntervalL2 a b) =
          ((⟨y', hy'M⟩ : M) : IntervalL2 a b) := congrArg Subtype.val hw
      change -(μ₀ • (w : IntervalL2 a b) - (T w : IntervalL2 a b)) = y + δμ • u₀ at hw'
      rw [hT_val w] at hw'
      exact (neg_sub _ _).symm.trans hw'
    have hw_ortho : ⟪(w : IntervalL2 a b), u₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact w.property u₀ (Submodule.mem_span_singleton_self u₀)
    refine ⟨(r • u₀ + (w : IntervalL2 a b), δμ), ?_⟩
    rw [hL_apply, Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · calc S q₀ (r • u₀ + (w : IntervalL2 a b)) - μ₀ • (r • u₀ + (w : IntervalL2 a b)) - δμ • u₀
          = r • (S q₀ u₀ - μ₀ • u₀) +
              (S q₀ (w : IntervalL2 a b) - μ₀ • (w : IntervalL2 a b)) - δμ • u₀ := by
            rw [map_add, map_smul]; module
        _ = y := by
            rw [hS₀_u₀, sub_self, smul_zero, zero_add, hw_eq, add_sub_cancel_right]
    · rw [inner_add_left, real_inner_smul_left, hu₀_inner, hw_ortho, mul_one, add_zero]
  let eL : E₂ ≃L[ℝ] E₂ :=
    LinearEquiv.toContinuousLinearEquivOfContinuous
      (LinearEquiv.ofBijective (L : E₂ →ₗ[ℝ] E₂) ⟨hL_inj, hL_surj⟩) L.continuous
  have hL_inv : L.IsInvertible := ⟨eL, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let ψ : IntervalL2 a b → E₂ := h_F.implicitFunctionOfProdDomain hL_inv
  have hψ_deriv : HasStrictFDerivAt ψ
      (-(L.inverse ∘L (DF ∘L ContinuousLinearMap.inl ℝ E₁ E₂))) q₀ :=
    h_F.hasStrictFDerivAt_implicitFunctionOfProdDomain hL_inv
  have hψ_tendsto : Tendsto ψ (𝓝 q₀) (𝓝 (u₀, μ₀)) :=
    h_F.tendsto_implicitFunctionOfProdDomain hL_inv
  have hF_zero : F (q₀, (u₀, μ₀)) = (0, 0) := by
    simp [F, hS₀_u₀, hu₀_norm]
  have hψ_eq : ∀ᶠ q in 𝓝 q₀, F (q, ψ q) = (0, 0) := by
    simpa only [hF_zero] using h_F.eventually_apply_implicitFunctionOfProdDomain hL_inv
  have hψ_snd_eq : ∀ᶠ q in 𝓝 q₀, (ψ q).2 = (eigval hab α β q n + c₀)⁻¹ := by
    have hright_gap : (eigval hab α β q₀ (n + 1) + c₀)⁻¹ < μ₀ :=
      inv_strictAnti₀ hlam₀_pos (by linarith [strictMono_eigval hab α β q₀ (Nat.lt_succ_self n)])
    set gapR : ℝ := μ₀ - (eigval hab α β q₀ (n + 1) + c₀)⁻¹
    set ε_gap : ℝ := min (gapR / 3)
      (Nat.casesOn n (1 : ℝ) fun k ↦ ((eigval hab α β q₀ k + c₀)⁻¹ - μ₀) / 3)
    have hε_pos : 0 < ε_gap := by
      rcases n with _ | k
      · refine lt_min (by positivity) one_pos
      · have hlt_k := strictMono_eigval hab α β q₀ (Nat.lt_succ_self k)
        have hpos_k := eigval_add_coerciveShift_pos hab α β R q₀ (by linarith : ‖q₀‖ ≤ R) k
        have hk_gt : μ₀ < (eigval hab α β q₀ k + c₀)⁻¹ :=
          inv_strictAnti₀ hpos_k (by linarith)
        exact lt_min (by positivity) (by positivity)
    have hev_ball : ∀ᶠ q in 𝓝 q₀, q ∈ Metric.ball q₀ 1 := Metric.ball_mem_nhds q₀ one_pos
    have hev_μ : ∀ᶠ q in 𝓝 q₀, |(ψ q).2 - μ₀| < ε_gap := by
      have hcont := (continuous_snd.tendsto (u₀, μ₀)).comp hψ_tendsto
      exact hcont.eventually (Metric.ball_mem_nhds μ₀ hε_pos)
    have hev_eig_next : ∀ᶠ q in 𝓝 q₀,
        (eigval hab α β q (n + 1) + c₀)⁻¹ < μ₀ - 2 * ε_gap := by
      have hcont_eig := (continuous_eigval hab α β (n + 1)).tendsto q₀
      have hpos_next := eigval_add_coerciveShift_pos hab α β R q₀ (by linarith : ‖q₀‖ ≤ R) (n + 1)
      have hcont_inv : Tendsto (fun q ↦ (eigval hab α β q (n + 1) + c₀)⁻¹) (𝓝 q₀)
          (𝓝 ((eigval hab α β q₀ (n + 1) + c₀)⁻¹)) :=
        (continuousAt_inv₀ hpos_next.ne').tendsto.comp (hcont_eig.add tendsto_const_nhds)
      have hle_gap : ε_gap ≤ gapR / 3 := min_le_left _ _
      exact hcont_inv.eventually (Iio_mem_nhds (by dsimp only [gapR] at hle_gap ⊢; linarith))
    have hev_prev : ∀ᶠ q in 𝓝 q₀,
        ∀ m : ℕ, m < n → μ₀ + 2 * ε_gap < (eigval hab α β q m + c₀)⁻¹ := by
      rcases n with _ | k
      · exact Eventually.of_forall fun _ _ hm ↦ (Nat.not_lt_zero _ hm).elim
      · have hpos_k := eigval_add_coerciveShift_pos hab α β R q₀ (by linarith : ‖q₀‖ ≤ R) k
        have hcont_inv_k : Tendsto (fun q ↦ (eigval hab α β q k + c₀)⁻¹) (𝓝 q₀)
            (𝓝 ((eigval hab α β q₀ k + c₀)⁻¹)) :=
          (continuousAt_inv₀ hpos_k.ne').tendsto.comp
            ((continuous_eigval hab α β k).tendsto q₀ |>.add tendsto_const_nhds)
        have hle_gapL : ε_gap ≤ ((eigval hab α β q₀ k + c₀)⁻¹ - μ₀) / 3 := min_le_right _ _
        have hev_k : ∀ᶠ q in 𝓝 q₀,
            μ₀ + 2 * ε_gap < (eigval hab α β q k + c₀)⁻¹ :=
          hcont_inv_k.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hev_ball, hev_k] with q hq_ball hqk m hm
        have hqR : ‖q‖ ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hq_ball
          calc ‖q‖ = ‖(q - q₀) + q₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖q₀‖ := add_le_add hq_ball.le le_rfl
            _ = R := add_comm _ _
        have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm
        have hm_pos := eigval_add_coerciveShift_pos hab α β R q hqR m
        have hinv_le : (eigval hab α β q k + c₀)⁻¹ ≤ (eigval hab α β q m + c₀)⁻¹ :=
          inv_anti₀ hm_pos (add_le_add (monotone_eigval hab α β q hm_le) le_rfl)
        linarith
    filter_upwards [hev_ball, hψ_eq, hev_μ, hev_eig_next, hev_prev] with
      q hq_ball hFq hμ_q hnext hprev
    have hq_le : ‖q - q₀‖ ≤ 1 := dist_eq_norm q q₀ ▸ (Metric.mem_ball.mp hq_ball).le
    have hq_clamp : clampBall q₀ q = q := by simp [clampBall, hq_le]
    have hqR : ‖q‖ ≤ R := by
      calc ‖q‖ = ‖(q - q₀) + q₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖q₀‖ := add_le_add hq_le le_rfl
        _ = R := add_comm _ _
    change F (q, ψ q) = (0, 0) at hFq
    rw [Prod.ext_iff] at hFq
    have hSu : S q (ψ q).1 = (ψ q).2 • (ψ q).1 := sub_eq_zero.mp hFq.1
    have hu_inner1 : ⟪(ψ q).1, u₀⟫_ℝ = 1 := sub_eq_zero.mp hFq.2
    have hu_ne : (ψ q).1 ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_left] at hu_inner1; exact zero_ne_one hu_inner1
    have hortho_other : ∀ m : ℕ, m ≠ n → ⟪(ψ q).1, eigenBasis hab α β q m⟫_ℝ = 0 := by
      intro m hmn
      have hm_pos := eigval_add_coerciveShift_pos hab α β R q hqR m
      have hne_val : (ψ q).2 ≠ (eigval hab α β q m + c₀)⁻¹ := by
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have hm_lt := hprev m hlt
          linarith [(abs_lt.mp hμ_q).2]
        · have hnm_le : n + 1 ≤ m := hgt
          have hm_le : (eigval hab α β q m + c₀)⁻¹ ≤ (eigval hab α β q (n + 1) + c₀)⁻¹ :=
            inv_anti₀ (eigval_add_coerciveShift_pos hab α β R q hqR (n + 1))
              (add_le_add (monotone_eigval hab α β q hnm_le) le_rfl)
          linarith [(abs_lt.mp hμ_q).1]
      have him : ((ψ q).2 - (eigval hab α β q m + c₀)⁻¹) *
          ⟪(ψ q).1, eigenBasis hab α β q m⟫_ℝ = 0 := by
        have hSqm := hS_eigen q m
        rw [hq_clamp] at hSqm
        have h1 : ⟪S q (ψ q).1, eigenBasis hab α β q m⟫_ℝ =
            ⟪(ψ q).1, S q (eigenBasis hab α β q m)⟫_ℝ := hS_symm q (ψ q).1 _
        rw [hSu, real_inner_smul_left, hSqm, real_inner_smul_right] at h1
        linarith
      exact (mul_eq_zero.mp him).resolve_left (sub_ne_zero.mpr hne_val)
    have hn_ne : ⟪(ψ q).1, eigenBasis hab α β q n⟫_ℝ ≠ 0 := by
      intro hn0
      apply hu_ne
      apply (eigenBasis hab α β q).repr.injective
      ext m
      rw [(eigenBasis hab α β q).repr_apply_apply (ψ q).1 m, map_zero, real_inner_comm]
      rcases eq_or_ne m n with rfl | hmn
      · exact hn0
      · exact hortho_other m hmn
    have hn_eq : ((ψ q).2 - (eigval hab α β q n + c₀)⁻¹) *
        ⟪(ψ q).1, eigenBasis hab α β q n⟫_ℝ = 0 := by
      have hSqn := hS_eigen q n
      rw [hq_clamp] at hSqn
      have h1 : ⟪S q (ψ q).1, eigenBasis hab α β q n⟫_ℝ =
          ⟪(ψ q).1, S q (eigenBasis hab α β q n)⟫_ℝ := hS_symm q (ψ q).1 _
      rw [hSu, real_inner_smul_left, hSqn, real_inner_smul_right] at h1
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hn_eq).resolve_right hn_ne)
  set Dψ := -(L.inverse ∘L (DF ∘L ContinuousLinearMap.inl ℝ E₁ E₂))
  have hDF_Dψ : ∀ h : IntervalL2 a b, DF (h, Dψ h) = (0, 0) := by
    intro h
    have hcomp : DF (h, Dψ h) =
        (DF ∘L ContinuousLinearMap.inl ℝ E₁ E₂) h + L (Dψ h) := by
      have hsum : (h, Dψ h) =
          ContinuousLinearMap.inl ℝ E₁ E₂ h + ContinuousLinearMap.inr ℝ E₁ E₂ (Dψ h) :=
        Prod.ext (by simp) (by simp)
      rw [hsum, map_add]; rfl
    have hinv : L (Dψ h) = -(DF ∘L ContinuousLinearMap.inl ℝ E₁ E₂) h := by
      dsimp only [Dψ]
      rw [neg_apply, map_neg, ContinuousLinearMap.comp_apply]
      exact congrArg Neg.neg (hL_inv.inverse_apply_eq.mp rfl).symm
    rw [hcomp, hinv, add_neg_cancel]
    rfl
  have hDμ_formula : ∀ h : IntervalL2 a b,
      (Dψ h).2 = -μ₀ ^ 2 * eigvalDeriv hab α β q₀ n h := by
    intro h
    have h0 := congrArg Prod.fst (hDF_Dψ h)
    rw [hDF_apply h (Dψ h).1 (Dψ h).2] at h0
    change DS h u₀ + S q₀ (Dψ h).1 - μ₀ • (Dψ h).1 - (Dψ h).2 • u₀ = 0 at h0
    have hinner : ⟪DS h u₀ + S q₀ (Dψ h).1 - μ₀ • (Dψ h).1 - (Dψ h).2 • u₀, u₀⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hS_symm q₀ (Dψ h).1 u₀, hS₀_u₀, real_inner_smul_right,
      hu₀_inner] at hinner
    have hq₀R : ‖q₀‖ ≤ R := by linarith
    have hU₀_u₀ : U q₀ u₀ = μ₀ • eigvec hab α β q₀ n := by
      dsimp only [U, μ₀, u₀]
      simp only [hq₀_clamp]
      exact slSolMap_eigenBasis hab α β R q₀ hq₀R n
    have hint_eq : (∫ x in Set.Ioo a b,
        h x * energyRepL hab α β (eigvec hab α β q₀ n) (projIcc a b hab.le x) *
          energyRepL hab α β (eigvec hab α β q₀ n) (projIcc a b hab.le x)) =
        eigvalDeriv hab α β q₀ n h := by
      rw [eigvalDeriv_apply]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hDS_inner : ⟪DS h u₀, u₀⟫_ℝ = -μ₀ ^ 2 * eigvalDeriv hab α β q₀ n h := by
      rw [hDS_apply h u₀, inner_neg_left, hS_symm q₀ _ u₀, hS₀_u₀, hU₀_u₀,
        Submodule.coe_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
      dsimp only [u₀]
      rw [eigenBasis_apply, inner_mulRepBilin_energyValL, hint_eq]
      ring
    linarith
  have hψ₀ : ψ q₀ = (u₀, μ₀) :=
    tendsto_nhds_unique hψ_deriv.continuousAt.tendsto hψ_tendsto
  have hμ_eq : (ψ q₀).2 = μ₀ := congrArg Prod.snd hψ₀
  have hμ_strict : HasStrictFDerivAt (fun q : IntervalL2 a b ↦ (ψ q).2)
      ((ContinuousLinearMap.snd ℝ (IntervalL2 a b) ℝ).comp Dψ) q₀ :=
    hasStrictFDerivAt_snd.comp q₀ hψ_deriv
  have hinv_strict : HasStrictFDerivAt (fun x : ℝ ↦ x⁻¹ - c₀)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(μ₀ ^ 2)⁻¹)) (ψ q₀).2 := by
    rw [hμ_eq]
    exact (hasStrictFDerivAt_inv hμ₀_pos.ne').sub_const c₀
  have hcomp_strict : HasStrictFDerivAt (fun q : IntervalL2 a b ↦ (ψ q).2⁻¹ - c₀)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(μ₀ ^ 2)⁻¹)).comp
        ((ContinuousLinearMap.snd ℝ (IntervalL2 a b) ℝ).comp Dψ)) q₀ :=
    hinv_strict.comp q₀ hμ_strict
  have hderiv_eq :
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(μ₀ ^ 2)⁻¹)).comp
        ((ContinuousLinearMap.snd ℝ (IntervalL2 a b) ℝ).comp Dψ) =
      eigvalDeriv hab α β q₀ n := by
    ext h
    change (Dψ h).2 • (-(μ₀ ^ 2)⁻¹) = eigvalDeriv hab α β q₀ n h
    rw [smul_eq_mul, hDμ_formula h]
    field_simp [hμ₀_pos.ne']
  rw [hderiv_eq] at hcomp_strict
  refine hcomp_strict.congr_of_eventuallyEq ?_
  filter_upwards [hψ_snd_eq] with q hq_eq
  rw [hq_eq, inv_inv, add_sub_cancel_right]

/-- **Fréchet differentiability of eigenvalues on `L²(a, b)`**: for every `n ≥ 0` and
`q ∈ L²(a, b)`, `eigval hab α β · n` has Fréchet derivative `eigvalDeriv hab α β q n`. -/
theorem hasFDerivAt_eigval (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    HasFDerivAt (fun p : IntervalL2 a b ↦ eigval hab α β p n)
      (eigvalDeriv hab α β q n) q :=
  (hasStrictFDerivAt_eigval hab α β q n).hasFDerivAt

/-- Differentiability of `q ↦ eigval hab α β q n` on `L²(a, b)`. -/
theorem differentiable_eigval (hab : a < b) (α β : ℝ) (n : ℕ) :
    Differentiable ℝ (fun q : IntervalL2 a b ↦ eigval hab α β q n) :=
  fun q ↦ (hasFDerivAt_eigval hab α β q n).differentiableAt

/-- Explicit Fréchet derivative formula for `eigval hab α β · n`. -/
@[simp]
theorem fderiv_eigval (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    fderiv ℝ (fun p : IntervalL2 a b ↦ eigval hab α β p n) q = eigvalDeriv hab α β q n :=
  (hasFDerivAt_eigval hab α β q n).fderiv

/-- **Continuity of the eigenvalue Fréchet derivative**: `q ↦ eigvalDeriv hab α β q n` is
continuous from `L²(a, b)` into `StrongDual ℝ (IntervalL2 a b)`. -/
theorem continuous_eigvalDeriv (hab : a < b) (α β : ℝ) (n : ℕ) :
    Continuous (fun q : IntervalL2 a b ↦ eigvalDeriv hab α β q n) :=
  continuous_of_hasStrictFDerivAt fun q ↦ hasStrictFDerivAt_eigval hab α β q n

/-- **Continuous Fréchet differentiability (`C¹`) of eigenvalues on `L²(a, b)`**: for every
`n ≥ 0`, `q ↦ eigval hab α β q n` belongs to `ContDiff ℝ 1`. -/
theorem contDiff_eigval (hab : a < b) (α β : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (fun q : IntervalL2 a b ↦ eigval hab α β q n) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_eigval hab α β n, ?_⟩
  have hfun : fderiv ℝ (fun q : IntervalL2 a b ↦ eigval hab α β q n) =
      fun q ↦ eigvalDeriv hab α β q n := funext fun q ↦ fderiv_eigval hab α β q n
  rw [hfun]
  exact continuous_eigvalDeriv hab α β n

end FrechetSection

end SturmLiouville

end
