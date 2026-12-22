module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Complex Powers of the Riemann Zeta Function in the Zero-Free Region

This module establishes a logarithmic norm bound on the canonical Euler logarithm
`Complex.logRiemannZeta` on `1 < s.re`, analytically continues `log ((s - 1) * riemannZeta s)` to
the open simply connected de la Vallée Poussin zero-free domain
`zetaZeroFreeDomain zetaZeroFreeConst`, defines the complex powers `zetaOnePow` and `zetaPow`, and
proves uniform Borel–Carathéodory polynomial growth bounds in the zero-free region (Tenenbaum,
*Introduction to Analytic and Probabilistic Number Theory*, GSM 163, Ch. II.5; Titchmarsh,
*The Theory of the Riemann Zeta-Function*, Ch. III).

## Main declarations

- `AnalyticNumberTheory.norm_logRiemannZeta_le`: logarithmic norm bound on `Complex.logRiemannZeta`
  on the half-plane `1 < s.re`.
- `AnalyticNumberTheory.zetaZeroFreeConst`, `zetaZeroFreeDomain`, `isOpen_zetaZeroFreeDomain`,
  `isSimplyConnected_zetaZeroFreeDomain`, `riemannZeta₁_ne_zero_of_mem_zetaZeroFreeDomain`:
  open simply connected zero-free domain for `riemannZeta₁`.
- `AnalyticNumberTheory.logRiemannZeta₁`, `analyticOnNhd_logRiemannZeta₁`, `exp_logRiemannZeta₁`,
  `logRiemannZeta₁_eq_add_log`, `logRiemannZeta₁_one`: canonical holomorphic logarithm of
  `riemannZeta₁` normalized at `s = 1`.
- `AnalyticNumberTheory.zetaOnePow`, `zetaPow`, `analyticOnNhd_zetaOnePow`,
  `analyticOnNhd_zetaPow`, `zetaPow_eq_exp_mul_logRiemannZeta`, `zetaPow_eq_riemannZetaPow`,
  `zetaPow_one`, `zetaPow_neg_one`: complex powers of `riemannZeta₁` and `riemannZeta`.
- `AnalyticNumberTheory.exists_norm_zetaPow_le_of_pos`,
  `AnalyticNumberTheory.exists_norm_zetaOnePow_le_on_closedBall`: uniform Borel–Carathéodory
  growth bounds on the zero-free strip and near `s = 1`.

## References

* Nicolas Robles, *Heath-Brown identities for fractional powers of $ζ$*, arXiv:2608.07198 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Metric Real Set Topology

namespace AnalyticNumberTheory

/-! ### Part 1: Logarithmic Norm Bound on the Euler Logarithm of the Riemann Zeta Function -/

private lemma logRiemannZeta_coeff_eq_eulerLogCoeff :
    (fun n : ℕ ↦ ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ)) =
      (1 : DirichletCharacter ℂ 1).eulerLogCoeff := by
  funext n
  rw [DirichletCharacter.eulerLogCoeff_apply, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul, Complex.ofReal_div]

private lemma vonMangoldt_div_log_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.log_nonneg (by exact_mod_cast hn.le))

private lemma logRiemannZeta_ofReal_term {σ : ℝ} (n : ℕ) :
    LSeries.term
        (fun k : ℕ ↦ ((ArithmeticFunction.vonMangoldt k / Real.log (k : ℝ) : ℝ) : ℂ))
        (σ : ℂ) n =
      ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div]

private lemma logRiemannZeta_ofReal_im {σ : ℝ} (hσ : 1 < σ) :
    (Complex.logRiemannZeta (σ : ℂ)).im = 0 := by
  have hsum := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff
    (s := (σ : ℂ)) (by simpa using hσ)
  rw [Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff, LSeries, Complex.im_tsum hsum,
    ← logRiemannZeta_coeff_eq_eulerLogCoeff]
  simp only [logRiemannZeta_ofReal_term, Complex.ofReal_im, tsum_zero]

private lemma logRiemannZeta_ofReal_re {σ : ℝ} (hσ : 1 < σ) :
    (Complex.logRiemannZeta (σ : ℂ)).re = Real.log (riemannZeta (σ : ℂ)).re := by
  have h1 := congrArg Complex.re (Complex.exp_logRiemannZeta (s := (σ : ℂ)) (by simpa using hσ))
  rw [Complex.exp_re, logRiemannZeta_ofReal_im hσ, Real.cos_zero, mul_one] at h1
  rw [← h1, Real.log_exp]

private lemma riemannZeta_ofReal_re_le {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 2 := by
  rw [riemannZeta_eq_inv_sub_add (by exact_mod_cast hσ.ne' : (σ : ℂ) ≠ 1), Complex.add_re]
  have hinv_re : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  have hζ0 : ‖riemannZeta₀ (σ : ℂ)‖ ≤ 2 := by
    have h := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le
      (s := (σ : ℂ)) (by simpa using zero_lt_one.trans hσ)
    have hdiv : ‖(σ : ℂ)‖ / (σ : ℂ).re = 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hσ).le,
        Complex.ofReal_re, div_self (zero_lt_one.trans hσ).ne']
    linarith
  linarith [le_abs_self (riemannZeta₀ (σ : ℂ)).re, Complex.abs_re_le_norm (riemannZeta₀ (σ : ℂ))]

/-- Logarithmic upper bound on `‖Complex.logRiemannZeta s‖` for `1 < s.re`:
`‖Complex.logRiemannZeta s‖ ≤ Real.log (1 / (s.re - 1) + 2) + 2`. -/
theorem norm_logRiemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖Complex.logRiemannZeta s‖ ≤ Real.log (1 / (s.re - 1) + 2) + 2 := by
  have hsum_σ := (1 : DirichletCharacter ℂ 1).LSeriesSummable_eulerLogCoeff
    (s := (s.re : ℂ)) (by simpa using hs)
  have hhas_re :
      HasSum (fun n : ℕ ↦
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) / (n : ℝ) ^ s.re)
        (Complex.logRiemannZeta (s.re : ℂ)).re := by
    have h1 := Complex.hasSum_re hsum_σ.hasSum
    rw [← LSeries, ← Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [← logRiemannZeta_coeff_eq_eulerLogCoeff, logRiemannZeta_ofReal_term, Complex.ofReal_re]
  have hnorm_le : ‖Complex.logRiemannZeta s‖ ≤ (Complex.logRiemannZeta (s.re : ℂ)).re := by
    rw [Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff, ← logRiemannZeta_coeff_eq_eulerLogCoeff,
      LSeries]
    refine tsum_of_norm_bounded hhas_re fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.norm_real,
        Real.norm_of_nonneg (vonMangoldt_div_log_nonneg n)]
  have hζ_pos : 0 < (riemannZeta (s.re : ℂ)).re := by
    have h1 := congrArg Complex.re
      (Complex.exp_logRiemannZeta (s := (s.re : ℂ)) (by simpa using hs))
    rw [Complex.exp_re, logRiemannZeta_ofReal_im hs, Real.cos_zero, mul_one] at h1
    rw [← h1]; exact Real.exp_pos _
  calc ‖Complex.logRiemannZeta s‖ ≤ (Complex.logRiemannZeta (s.re : ℂ)).re := hnorm_le
    _ = Real.log (riemannZeta (s.re : ℂ)).re := logRiemannZeta_ofReal_re hs
    _ ≤ Real.log (1 / (s.re - 1) + 2) := Real.log_le_log hζ_pos (riemannZeta_ofReal_re_le hs)
    _ ≤ Real.log (1 / (s.re - 1) + 2) + 2 := by linarith

/-! ### Part 2: Open Zero-Free Domain and Holomorphic Logarithm of `riemannZeta₁` -/

/-- A positive zero-free constant `c ≤ 1 / 4` such that `riemannZeta` has no zeros in the
de la Vallée Poussin region `1 - c / (log (|s.im| + 3) + 2) ≤ s.re`. -/
noncomputable def zetaZeroFreeConst : ℝ :=
  min (Classical.choose MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region)
    (1 / 4)

/-- `zetaZeroFreeConst` is strictly positive. -/
theorem zetaZeroFreeConst_pos : 0 < zetaZeroFreeConst :=
  lt_min (Classical.choose_spec
    MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region).1 (by norm_num)

/-- `zetaZeroFreeConst` is at most `1 / 4`. -/
theorem zetaZeroFreeConst_le : zetaZeroFreeConst ≤ 1 / 4 := min_le_right _ _

/-- The open de la Vallée Poussin zero-free domain
`{s : ℂ | 1 - c / (Real.log (|s.im| + 3) + 2) < s.re}`. -/
def zetaZeroFreeDomain (c : ℝ) : Set ℂ :=
  {s : ℂ | 1 - c / (Real.log (|s.im| + 3) + 2) < s.re}

/-- Membership characterization for `zetaZeroFreeDomain`. -/
@[simp]
theorem mem_zetaZeroFreeDomain {c : ℝ} {s : ℂ} :
    s ∈ zetaZeroFreeDomain c ↔ 1 - c / (Real.log (|s.im| + 3) + 2) < s.re := by rfl

private lemma log_abs_add_three_add_two_ge_two (y : ℝ) : 2 ≤ Real.log (|y| + 3) + 2 := by
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ |y| + 3 by linarith [abs_nonneg y])]

private lemma continuous_zetaZeroFreeBoundary (c : ℝ) :
    Continuous fun y : ℝ ↦ 1 - c / (Real.log (|y| + 3) + 2) := by
  have h1 : Continuous fun y : ℝ ↦ Real.log (|y| + 3) + 2 :=
    (Real.continuousOn_log.comp_continuous (continuous_abs.add continuous_const) fun y ↦ by
      change |y| + 3 ≠ 0; linarith [abs_nonneg y]).add continuous_const
  exact continuous_const.sub (continuous_const.div h1 fun y ↦
    ne_of_gt (by linarith [log_abs_add_three_add_two_ge_two y]))

/-- `zetaZeroFreeDomain c` is open in `ℂ` for every `c : ℝ`. -/
theorem isOpen_zetaZeroFreeDomain (c : ℝ) : IsOpen (zetaZeroFreeDomain c) :=
  isOpen_lt ((continuous_zetaZeroFreeBoundary c).comp Complex.continuous_im) Complex.continuous_re

/-- Every point with `1 ≤ s.re` lies in `zetaZeroFreeDomain c` when `0 < c`. -/
theorem mem_zetaZeroFreeDomain_of_one_le_re {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 ≤ s.re) :
    s ∈ zetaZeroFreeDomain c := by
  rw [mem_zetaZeroFreeDomain]
  linarith [div_pos hc (show 0 < Real.log (|s.im| + 3) + 2 by
    linarith [log_abs_add_three_add_two_ge_two s.im])]

/-- `zetaZeroFreeDomain c` is homeomorphic to the open right half-plane, hence contractible and
simply connected. -/
theorem isSimplyConnected_zetaZeroFreeDomain (c : ℝ) :
    IsSimplyConnected (zetaZeroFreeDomain c) := by
  let b : ℝ → ℝ := fun y ↦ 1 - c / (Real.log (|y| + 3) + 2)
  have hb : Continuous b := continuous_zetaZeroFreeBoundary c
  let e : zetaZeroFreeDomain c ≃ₜ ({z : ℂ | 0 < z.re} : Set ℂ) :=
    { toFun := fun p ↦ ⟨((p.val.re - b p.val.im : ℝ) : ℂ) + (p.val.im : ℂ) * Complex.I, by
        change 0 < (((p.val.re - b p.val.im : ℝ) : ℂ) + (p.val.im : ℂ) * Complex.I).re
        simpa using sub_pos.mpr p.property⟩
      invFun := fun q ↦ ⟨((q.val.re + b q.val.im : ℝ) : ℂ) + (q.val.im : ℂ) * Complex.I, by
        change b (((q.val.re + b q.val.im : ℝ) : ℂ) + (q.val.im : ℂ) * Complex.I).im <
          (((q.val.re + b q.val.im : ℝ) : ℂ) + (q.val.im : ℂ) * Complex.I).re
        have hq : 0 < q.val.re := q.property; simpa using hq⟩
      left_inv := fun p ↦ Subtype.ext (Complex.ext (by simp) (by simp))
      right_inv := fun q ↦ Subtype.ext (Complex.ext (by simp) (by simp))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hre := Complex.continuous_re.comp
          (continuous_subtypeVal (p := (· ∈ zetaZeroFreeDomain c)))
        have him := Complex.continuous_im.comp
          (continuous_subtypeVal (p := (· ∈ zetaZeroFreeDomain c)))
        exact (Complex.continuous_ofReal.comp (hre.sub (hb.comp him))).add
          ((Complex.continuous_ofReal.comp him).mul continuous_const)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hre := Complex.continuous_re.comp
          (continuous_subtypeVal (p := (· ∈ ({z : ℂ | 0 < z.re} : Set ℂ))))
        have him := Complex.continuous_im.comp
          (continuous_subtypeVal (p := (· ∈ ({z : ℂ | 0 < z.re} : Set ℂ))))
        exact (Complex.continuous_ofReal.comp (hre.add (hb.comp him))).add
          ((Complex.continuous_ofReal.comp him).mul continuous_const) }
  have : ContractibleSpace ({z : ℂ | 0 < z.re} : Set ℂ) :=
    (convex_halfSpace_re_gt 0).contractibleSpace ⟨(1 : ℂ), by simp⟩
  have : ContractibleSpace (zetaZeroFreeDomain c) := e.contractibleSpace
  exact SimplyConnectedSpace.ofContractible (zetaZeroFreeDomain c)

/-- `riemannZeta₁` is nonvanishing throughout `zetaZeroFreeDomain zetaZeroFreeConst`. -/
theorem riemannZeta₁_ne_zero_of_mem_zetaZeroFreeDomain {s : ℂ}
    (hs : s ∈ zetaZeroFreeDomain zetaZeroFreeConst) : riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [riemannZeta₁_one]
  · have hspec := Classical.choose_spec
      MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
    have hle : zetaZeroFreeConst ≤ Classical.choose
        MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region := min_le_left _ _
    have hden_pos : 0 < Real.log (|s.im| + 3) + 2 := by
      linarith [log_abs_add_three_add_two_ge_two s.im]
    have hre : 1 - Classical.choose
        MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region /
          (Real.log (|s.im| + 3) + 2) ≤ s.re := by
      have hdiv := div_le_div_of_nonneg_right hle hden_pos.le
      rw [mem_zetaZeroFreeDomain] at hs; linarith
    intro h0
    exact hspec.2 s hre (by rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero])

private lemma exists_logRiemannZeta₁ :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (zetaZeroFreeDomain zetaZeroFreeConst) ∧
      Set.EqOn (Complex.exp ∘ f) riemannZeta₁ (zetaZeroFreeDomain zetaZeroFreeConst) ∧ f 1 = 0 := by
  have h0 : (0 : ℂ) ∉ riemannZeta₁ '' zetaZeroFreeDomain zetaZeroFreeConst := by
    rintro ⟨s, hs, hs0⟩; exact riemannZeta₁_ne_zero_of_mem_zetaZeroFreeDomain hs hs0
  obtain ⟨F, hFd, hFexp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (isSimplyConnected_zetaZeroFreeDomain zetaZeroFreeConst)
    (isOpen_zetaZeroFreeDomain zetaZeroFreeConst) differentiable_riemannZeta₁.differentiableOn h0
  have h1 : (1 : ℂ) ∈ zetaZeroFreeDomain zetaZeroFreeConst :=
    mem_zetaZeroFreeDomain_of_one_le_re zetaZeroFreeConst_pos (by simp)
  have hF1 : Complex.exp (F 1) = 1 := by
    simpa [Function.comp_apply, riemannZeta₁_one] using hFexp h1
  refine ⟨fun s ↦ F s - F 1, hFd.sub_const _, fun s hs ↦ ?_, sub_self _⟩
  simp only [Function.comp_apply, Complex.exp_sub, hF1, div_one]; exact hFexp hs

/-- The canonical holomorphic branch of `log ((s - 1) * ζ(s))` on
`zetaZeroFreeDomain zetaZeroFreeConst`, normalized by `logRiemannZeta₁ 1 = 0`. -/
noncomputable def logRiemannZeta₁ (s : ℂ) : ℂ := Classical.choose exists_logRiemannZeta₁ s

private lemma differentiableOn_logRiemannZeta₁ :
    DifferentiableOn ℂ logRiemannZeta₁ (zetaZeroFreeDomain zetaZeroFreeConst) :=
  (Classical.choose_spec exists_logRiemannZeta₁).1

/-- `logRiemannZeta₁` is analytic at every point of `zetaZeroFreeDomain zetaZeroFreeConst`. -/
theorem analyticOnNhd_logRiemannZeta₁ :
    AnalyticOnNhd ℂ logRiemannZeta₁ (zetaZeroFreeDomain zetaZeroFreeConst) :=
  differentiableOn_logRiemannZeta₁.analyticOnNhd (isOpen_zetaZeroFreeDomain zetaZeroFreeConst)

/-- On `zetaZeroFreeDomain zetaZeroFreeConst`, `exp (logRiemannZeta₁ s) = riemannZeta₁ s`. -/
theorem exp_logRiemannZeta₁ {s : ℂ} (hs : s ∈ zetaZeroFreeDomain zetaZeroFreeConst) :
    Complex.exp (logRiemannZeta₁ s) = riemannZeta₁ s :=
  (Classical.choose_spec exists_logRiemannZeta₁).2.1 hs

/-- Normalization of `logRiemannZeta₁` at `s = 1`: `logRiemannZeta₁ 1 = 0`. -/
@[simp]
theorem logRiemannZeta₁_one : logRiemannZeta₁ 1 = 0 :=
  (Classical.choose_spec exists_logRiemannZeta₁).2.2

/-- On the half-plane `1 < s.re`,
`logRiemannZeta₁ s = Complex.logRiemannZeta s + Complex.log (s - 1)`. -/
theorem logRiemannZeta₁_eq_add_log {s : ℂ} (hs : 1 < s.re) :
    logRiemannZeta₁ s = Complex.logRiemannZeta s + Complex.log (s - 1) := by
  let H : Set ℂ := {z : ℂ | 1 < z.re}
  let g : ℂ → ℂ := fun z ↦ Complex.logRiemannZeta z + Complex.log (z - 1)
  have hHsub : H ⊆ zetaZeroFreeDomain zetaZeroFreeConst := fun z hz ↦
    mem_zetaZeroFreeDomain_of_one_le_re zetaZeroFreeConst_pos (le_of_lt hz)
  have hgd : DifferentiableOn ℂ g H := by
    refine Complex.differentiableOn_logRiemannZeta.add fun z hz ↦ ?_
    have hslit : z - 1 ∈ Complex.slitPlane :=
      Or.inl (by simp only [sub_re, one_re]; linarith [show (1 : ℝ) < z.re from hz])
    exact ((Complex.differentiableAt_log hslit).comp z
      (differentiableAt_id.sub (differentiableAt_const _))).differentiableWithinAt
  have hgexp : Set.EqOn (Complex.exp ∘ g) riemannZeta₁ H := by
    intro z hz
    have hz_gt : 1 < z.re := hz
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz_gt; linarith
    have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [Function.comp_apply, g, Complex.exp_add, Complex.exp_logRiemannZeta hz_gt,
      Complex.exp_log hz1_ne, riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hz1_ne]
  have h2H : (2 : ℂ) ∈ H := by change (1 : ℝ) < (2 : ℂ).re; norm_num
  set C : ℂ := logRiemannZeta₁ 2 - g 2
  have hCexp : Complex.exp C = 1 := by
    rw [Complex.exp_sub, exp_logRiemannZeta₁ (hHsub h2H),
      show Complex.exp (g 2) = riemannZeta₁ 2 from hgexp h2H,
      div_self (riemannZeta₁_ne_zero_of_mem_zetaZeroFreeDomain (hHsub h2H))]
  have hEqC : Set.EqOn logRiemannZeta₁ (fun z ↦ g z + C) H := by
    refine ContinuousOn.eqOn_of_eqOn_exp_comp
      (differentiableOn_logRiemannZeta₁.mono hHsub).continuousOn
      (hgd.add_const C).continuousOn (convex_halfSpace_re_gt 1).isPreconnected
      (fun z hz ↦ ?_) h2H (by simp [C])
    simp only [Function.comp_apply, Complex.exp_add, hCexp, mul_one,
      exp_logRiemannZeta₁ (hHsub hz)]
    exact (hgexp hz).symm
  have hCzero : C = 0 := by
    have hcont1 : ContinuousAt logRiemannZeta₁ 1 :=
      differentiableOn_logRiemannZeta₁.continuousOn.continuousAt
        ((isOpen_zetaZeroFreeDomain zetaZeroFreeConst).mem_nhds
          (mem_zetaZeroFreeDomain_of_one_le_re zetaZeroFreeConst_pos (by simp)))
    have hofReal : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
    have htend1 : Tendsto (fun σ : ℝ ↦ logRiemannZeta₁ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def, logRiemannZeta₁_one] using hcont1.tendsto.comp hofReal
    have hre1 : Tendsto (fun σ : ℝ ↦ (riemannZeta₁ (σ : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have h1 := differentiable_riemannZeta₁.continuous.continuousAt.tendsto.comp hofReal
      simpa [Function.comp_def, riemannZeta₁_one] using
        Complex.continuous_re.continuousAt.tendsto.comp h1
    have hlog1 : Tendsto (fun σ : ℝ ↦ ((Real.log (riemannZeta₁ (σ : ℂ)).re : ℝ) : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hlog_real : Tendsto (fun σ : ℝ ↦ Real.log (riemannZeta₁ (σ : ℂ)).re)
          (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hre1
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_real
    have hg_eq : (fun σ : ℝ ↦ g (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun σ : ℝ ↦ ((Real.log (riemannZeta₁ (σ : ℂ)).re : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : (1 : ℝ) < σ)
      have hlog_sub : Complex.log ((σ : ℂ) - 1) = ((Real.log (σ - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
      have heuler :
          Complex.logRiemannZeta (σ : ℂ) = ((Real.log (riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext (by simp [logRiemannZeta_ofReal_re hσ]) (by simp [logRiemannZeta_ofReal_im hσ])
      simp only [g, heuler, hlog_sub, ← Complex.ofReal_add]
      congr 1; linarith [log_riemannZeta_eq_neg_log_sub_add_ofReal hσ]
    have htend_diff : Tendsto (fun σ : ℝ ↦ logRiemannZeta₁ (σ : ℂ) - g (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by simpa using htend1.sub (hlog1.congr' hg_eq.symm)
    have hdiff_const : (fun σ : ℝ ↦ logRiemannZeta₁ (σ : ℂ) - g (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        fun _ ↦ C := by
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : (1 : ℝ) < σ)
      rw [hEqC (by simpa [H] using hσ)]; ring
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hdiff_const.symm) htend_diff
  simpa [g, hCzero] using hEqC hs

/-! ### Part 3: Complex Powers `zetaOnePow` and `zetaPow` -/

/-- The holomorphic complex power `((s - 1) * ζ(s)) ^ w = exp (w * logRiemannZeta₁ s)`. -/
noncomputable def zetaOnePow (w s : ℂ) : ℂ := Complex.exp (w * logRiemannZeta₁ s)

/-- The complex power `ζ(s) ^ w = (s - 1) ^ (-w) * ((s - 1) * ζ(s)) ^ w`, analytic on the
slit zero-free domain `zetaZeroFreeDomain zetaZeroFreeConst ∩ {s | s - 1 ∈ Complex.slitPlane}`. -/
noncomputable def zetaPow (w s : ℂ) : ℂ := (s - 1) ^ (-w) * zetaOnePow w s

/-- Definitional expansion of `zetaOnePow`. -/
theorem zetaOnePow_def (w s : ℂ) :
    zetaOnePow w s = Complex.exp (w * logRiemannZeta₁ s) := by rw [zetaOnePow]

/-- Definitional expansion of `zetaPow`. -/
theorem zetaPow_def (w s : ℂ) :
    zetaPow w s = (s - 1) ^ (-w) * zetaOnePow w s := by rw [zetaPow]

/-- At `s = 1`, `zetaOnePow w 1 = 1` for every exponent `w : ℂ`. -/
@[simp]
theorem zetaOnePow_one (w : ℂ) : zetaOnePow w 1 = 1 := by simp [zetaOnePow]

/-- At exponent `w = 0`, `zetaOnePow 0 s = 1`. -/
@[simp]
theorem zetaOnePow_zero (s : ℂ) : zetaOnePow 0 s = 1 := by simp [zetaOnePow]

/-- At exponent `w = 0`, `zetaPow 0 s = 1`. -/
@[simp]
theorem zetaPow_zero (s : ℂ) : zetaPow 0 s = 1 := by simp [zetaPow]

/-- `zetaOnePow w` is analytic throughout `zetaZeroFreeDomain zetaZeroFreeConst`. -/
theorem analyticOnNhd_zetaOnePow (w : ℂ) :
    AnalyticOnNhd ℂ (zetaOnePow w) (zetaZeroFreeDomain zetaZeroFreeConst) :=
  ((differentiableOn_logRiemannZeta₁.const_mul w).cexp).analyticOnNhd
    (isOpen_zetaZeroFreeDomain zetaZeroFreeConst)

/-- Away from `s = 1`, `zetaPow w s = exp (w * (logRiemannZeta₁ s - Complex.log (s - 1)))`. -/
theorem zetaPow_eq_exp_mul_sub_log (w : ℂ) {s : ℂ} (hs : s ≠ 1) :
    zetaPow w s = Complex.exp (w * (logRiemannZeta₁ s - Complex.log (s - 1))) := by
  rw [zetaPow_def, zetaOnePow_def, Complex.cpow_def_of_ne_zero (sub_ne_zero.mpr hs),
    ← Complex.exp_add]
  congr 1; ring

/-- `zetaPow w` is analytic on the slit zero-free domain
`zetaZeroFreeDomain zetaZeroFreeConst ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_zetaPow (w : ℂ) :
    AnalyticOnNhd ℂ (zetaPow w)
      (zetaZeroFreeDomain zetaZeroFreeConst ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) := by
  let V : Set ℂ :=
    zetaZeroFreeDomain zetaZeroFreeConst ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}
  have hVo : IsOpen V :=
    (isOpen_zetaZeroFreeDomain zetaZeroFreeConst).inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))
  have hd : DifferentiableOn ℂ (zetaPow w) V := by
    intro s hs
    have hs_ne : s ≠ 1 := fun h ↦ by
      have h0 := hs.2
      rw [Set.mem_ofPred_eq, h, sub_self] at h0
      exact Complex.zero_notMem_slitPlane h0
    have hlog : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.log (z - 1)) s :=
      (Complex.differentiableAt_log hs.2).comp s
        (differentiableAt_id.sub (differentiableAt_const _))
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦
        Complex.exp (w * (logRiemannZeta₁ z - Complex.log (z - 1)))) s :=
      (((differentiableOn_logRiemannZeta₁.differentiableAt
        ((isOpen_zetaZeroFreeDomain zetaZeroFreeConst).mem_nhds hs.1)).sub hlog).const_mul w).cexp
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hs_ne] with z hz
    exact zetaPow_eq_exp_mul_sub_log w hz
  exact hd.analyticOnNhd hVo

/-- On the half-plane `1 < s.re`, `zetaPow w s = exp (w * Complex.logRiemannZeta s)`. -/
theorem zetaPow_eq_exp_mul_logRiemannZeta (w : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zetaPow w s = Complex.exp (w * Complex.logRiemannZeta s) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [zetaPow_eq_exp_mul_sub_log w hs1, logRiemannZeta₁_eq_add_log hs, add_sub_cancel_right]

/-- On the half-plane `1 < s.re`, `zetaPow w s` coincides with the canonical Euler-product power
`Complex.riemannZetaPow w s`. -/
theorem zetaPow_eq_riemannZetaPow (w : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zetaPow w s = Complex.riemannZetaPow w s := by
  rw [zetaPow_eq_exp_mul_logRiemannZeta w hs, Complex.riemannZetaPow_def]

/-- Base-case check: for `1 < s.re`, `zetaPow 1 s = riemannZeta s`. -/
theorem zetaPow_one {s : ℂ} (hs : 1 < s.re) : zetaPow 1 s = riemannZeta s := by
  rw [zetaPow_eq_exp_mul_logRiemannZeta 1 hs, one_mul, Complex.exp_logRiemannZeta hs]

/-- Base-case check: for `1 < s.re`, `zetaPow (-1) s = (riemannZeta s)⁻¹`. -/
theorem zetaPow_neg_one {s : ℂ} (hs : 1 < s.re) : zetaPow (-1) s = (riemannZeta s)⁻¹ := by
  rw [zetaPow_eq_exp_mul_logRiemannZeta (-1) hs, neg_one_mul, Complex.exp_neg,
    Complex.exp_logRiemannZeta hs]

/-! ### Part 4: Uniform Borel–Carathéodory Growth Bounds in the Zero-Free Region -/

private lemma log_five_lt_two : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have hsq : (2.718 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma zetaZeroFreeConst_div_four_lt {y : ℝ} (hy : |y| ≤ 2) :
    zetaZeroFreeConst / 4 < zetaZeroFreeConst / (Real.log (|y| + 3) + 2) := by
  have hlog5 : Real.log (|y| + 3) + 2 < 4 := by
    have h1 : Real.log (|y| + 3) ≤ Real.log 5 :=
      Real.log_le_log (by linarith [abs_nonneg y]) (by linarith)
    linarith [log_five_lt_two]
  exact div_lt_div_of_pos_left zetaZeroFreeConst_pos
    (by linarith [log_abs_add_three_add_two_ge_two y]) hlog5

private lemma log_le_mul_add_const {δ t L : ℝ} (hδ : 0 < δ) (ht : 2 ≤ t)
    (hL : L = Real.log (t + 3) + 2) :
    Real.log L ≤ (δ / 24) * Real.log (t + 4) + (δ / 12 - Real.log (δ / 24)) := by
  have hL_pos : 0 < L := by
    rw [hL]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ t + 3 by linarith)]
  have ha : 0 < δ / 24 := by positivity
  have h1 : Real.log ((δ / 24) * L) ≤ (δ / 24) * L - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos ha hL_pos)
  rw [Real.log_mul ha.ne' hL_pos.ne'] at h1
  have hLt : L ≤ Real.log (t + 4) + 2 := by rw [hL]; gcongr; linarith
  have h2 : (δ / 24) * L ≤ (δ / 24) * (Real.log (t + 4) + 2) :=
    mul_le_mul_of_nonneg_left hLt ha.le
  linarith

private lemma norm_exp_mul_le_rpow {w z : ℂ} {δ t A : ℝ} (hw : ‖w‖ ≤ 1) (ht : 0 < t + 4)
    (hz : ‖z‖ ≤ (δ / 4) * Real.log (t + 4) + A) :
    ‖Complex.exp (w * z)‖ ≤ Real.exp A * (t + 4) ^ (δ / 4) := by
  rw [Complex.norm_exp]
  calc
    Real.exp (w * z).re ≤ Real.exp ‖z‖ := by
      refine Real.exp_le_exp.mpr ?_
      calc
        (w * z).re ≤ ‖w * z‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖z‖ := norm_mul _ _
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = ‖z‖ := one_mul _
    _ ≤ Real.exp ((δ / 4) * Real.log (t + 4) + A) := Real.exp_le_exp.mpr hz
    _ = Real.exp A * (t + 4) ^ (δ / 4) := by
      rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos ht, mul_comm (δ / 4)]

private lemma norm_zetaOnePow_le_of_norm_log_le {w s : ℂ} {B : ℝ}
    (hw : ‖w‖ ≤ 1) (hlog : ‖logRiemannZeta₁ s‖ ≤ B) :
    ‖zetaOnePow w s‖ ≤ Real.exp B := by
  rw [zetaOnePow_def, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc
    (w * logRiemannZeta₁ s).re ≤ ‖w * logRiemannZeta₁ s‖ := Complex.re_le_norm _
    _ = ‖w‖ * ‖logRiemannZeta₁ s‖ := norm_mul _ _
    _ ≤ 1 * B := mul_le_mul hw hlog (norm_nonneg _) zero_le_one
    _ = B := one_mul B

private lemma norm_logRiemannZeta_le_of_re_ge {K c₀ L r : ℝ} {s : ℂ}
    (hK : 0 < K) (hc₀ : 0 < c₀) (hL2 : 2 ≤ L) (hr : r = c₀ / (8 * L))
    (hre : 1 + r / K ≤ s.re) :
    ‖Complex.logRiemannZeta s‖ ≤ Real.log (8 * K / c₀ + 1) + Real.log L + 2 := by
  have hL_pos : 0 < L := by linarith
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hs1 : 1 < s.re := by linarith [div_pos hr_pos hK]
  have hinv_le : 1 / (s.re - 1) + 2 ≤ (8 * K / c₀ + 1) * L := by
    have h1 : 1 / (s.re - 1) ≤ K / r := by
      rw [div_le_div_iff₀ (by linarith) hr_pos]
      have hmul := mul_le_mul_of_nonneg_left (show r / K ≤ s.re - 1 by linarith) hK.le
      rw [mul_div_cancel₀ _ hK.ne'] at hmul
      linarith
    have hKr : K / r = 8 * K / c₀ * L := by rw [hr]; field_simp [hc₀.ne', hL_pos.ne']
    nlinarith
  have h2 : Real.log (1 / (s.re - 1) + 2) ≤ Real.log (8 * K / c₀ + 1) + Real.log L := by
    calc Real.log (1 / (s.re - 1) + 2) ≤ Real.log ((8 * K / c₀ + 1) * L) :=
          Real.log_le_log (by positivity) hinv_le
      _ = Real.log (8 * K / c₀ + 1) + Real.log L :=
          Real.log_mul (by positivity) hL_pos.ne'
  linarith [norm_logRiemannZeta_le hs1]

private lemma zetaPow_ball_setup {K t L r : ℝ} {s : ℂ}
    (hK32 : 32 ≤ K) (ht_eq : t = |s.im|) (ht : 2 ≤ t)
    (hL : L = Real.log (t + 3) + 2) (hr : r = zetaZeroFreeConst / (8 * L)) :
    let s₀ : ℂ := ((1 + r / K : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
    let f : ℂ → ℂ := fun z ↦ logRiemannZeta₁ (s₀ + z) - Complex.log (s₀ + z - 1)
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (2 * r)) ∧
      Set.MapsTo f (Metric.ball (0 : ℂ) (2 * r)) {u : ℂ | u.re ≤ 1 + Real.log (t + 4)} := by
  intro s₀ f
  have hc₀_pos : 0 < zetaZeroFreeConst := zetaZeroFreeConst_pos
  have hc₀_le : zetaZeroFreeConst ≤ 1 / 4 := zetaZeroFreeConst_le
  have hL_ge2 : 2 ≤ L := by rw [hL]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ t + 3 by linarith)]
  have hL_pos : 0 < L := by linarith
  have hK_pos : 0 < K := by linarith
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hr_le : r ≤ 1 / 64 := by rw [hr, div_le_iff₀ (by positivity)]; nlinarith
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) (2 * r),
      s₀ + z ∈ zetaZeroFreeDomain zetaZeroFreeConst ∧ s₀ + z - 1 ∈ Complex.slitPlane ∧
      (1 : ℝ) / 2 < (s₀ + z).re ∧ (s₀ + z).re ≤ 2 ∧
      1 ≤ |(s₀ + z).im| ∧ |(s₀ + z).im| ≤ t + 1 := by
    intro z hz
    have hz_norm : ‖z‖ < 2 * r := by simpa [Metric.mem_ball] using hz
    have hz_re := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz_norm)
    have hz_im_abs : |z.im| < 2 * r := (Complex.abs_im_le_norm z).trans_lt hz_norm
    have hu_re : (s₀ + z).re = 1 + r / K + z.re := by simp [s₀]
    have hu_im : (s₀ + z).im = s.im + z.im := by simp [s₀]
    have hrK_pos : 0 < r / K := div_pos hr_pos hK_pos
    have hrK_le : r / K ≤ r := div_le_self hr_pos.le (by linarith)
    have hu_im_ge : 1 ≤ |(s₀ + z).im| := by rw [hu_im]; linarith [abs_sub_abs_le_abs_add s.im z.im]
    have hu_im_le : |(s₀ + z).im| ≤ t + 1 := by rw [hu_im]; linarith [abs_add_le s.im z.im]
    have hlog_le : Real.log (|(s₀ + z).im| + 3) + 2 ≤ 2 * L := by
      have h2 := Real.log_le_log (by linarith [abs_nonneg (s₀ + z).im])
        (show |(s₀ + z).im| + 3 ≤ 2 * (t + 3) by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h2
      linarith [log_two_le_one]
    have hu_dom : s₀ + z ∈ zetaZeroFreeDomain zetaZeroFreeConst := by
      rw [mem_zetaZeroFreeDomain]
      have h4r : 4 * r = zetaZeroFreeConst / (2 * L) := by rw [hr]; field_simp [hL_pos.ne']; ring
      have hdiv : 4 * r ≤ zetaZeroFreeConst / (Real.log (|(s₀ + z).im| + 3) + 2) := by
        rw [h4r]
        exact div_le_div_of_nonneg_left hc₀_pos.le
          (by linarith [log_abs_add_three_add_two_ge_two (s₀ + z).im]) hlog_le
      linarith
    have hu_slit : s₀ + z - 1 ∈ Complex.slitPlane := Or.inr fun h0 ↦ by
      simp only [sub_im, one_im, sub_zero] at h0; rw [h0, abs_zero] at hu_im_ge; linarith
    exact ⟨hu_dom, hu_slit, by linarith, by linarith, hu_im_ge, hu_im_le⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hu_dom, hu_slit, _⟩ := hball z hz
    have hlog1 := differentiableOn_logRiemannZeta₁.differentiableAt
      ((isOpen_zetaZeroFreeDomain zetaZeroFreeConst).mem_nhds hu_dom)
    have hlog2 := (Complex.differentiableAt_log hu_slit).comp (s₀ + z)
      (differentiableAt_id.sub (differentiableAt_const 1))
    exact ((hlog1.sub hlog2).comp z
      ((differentiableAt_const s₀).add differentiableAt_id)).differentiableWithinAt
  · obtain ⟨hu_dom, hu_slit, hu_re_gt, hu_re_le, hu_im_ge, hu_im_le⟩ := hball z hz
    set u : ℂ := s₀ + z
    have hu1 : u ≠ 1 := fun h ↦ by
      rw [h, sub_self] at hu_slit; exact Complex.zero_notMem_slitPlane hu_slit
    have hu1_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hexp : Complex.exp (f z) = riemannZeta u := by
      change Complex.exp (logRiemannZeta₁ u - Complex.log (u - 1)) = riemannZeta u
      rw [Complex.exp_sub, exp_logRiemannZeta₁ hu_dom, Complex.exp_log hu1_ne,
        riemannZeta_eq_inv_sub_mul hu1]
      field_simp [hu1_ne]
    have hre_exp : Real.exp (f z).re = ‖riemannZeta u‖ := by rw [← Complex.norm_exp, hexp]
    have hnorm_u1 : 1 ≤ ‖u - 1‖ :=
      hu_im_ge.trans (by simpa using Complex.abs_im_le_norm (u - 1))
    have hnorm_u : ‖u‖ ≤ t + 3 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos (by linarith : 0 < u.re)] at h1; linarith
    have hnorm_ζ : ‖riemannZeta u‖ ≤ 2 * (t + 4) := by
      rw [riemannZeta_eq_inv_sub_add hu1]
      have hinv : ‖(u - 1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hnorm_u1
      have hζ0 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le (s := u) (by linarith)
      have hdiv : ‖u‖ / u.re ≤ 2 * (t + 3) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
      linarith [norm_add_le (u - 1)⁻¹ (riemannZeta₀ u)]
    change (f z).re ≤ 1 + Real.log (t + 4)
    have hlog_exp : (f z).re ≤ Real.log (2 * (t + 4)) := by
      rw [← Real.log_exp (f z).re, hre_exp]
      exact Real.log_le_log (by rw [← hre_exp]; exact Real.exp_pos _) hnorm_ζ
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog_exp
    linarith [log_two_le_one]

private lemma norm_zetaPow_le_borelCaratheodory {δ K t L r : ℝ} {w s : ℂ}
    (hδ : 0 < δ) (hK32 : 32 ≤ K) (hKδ : 32 / δ ≤ K) (hw : ‖w‖ ≤ 1)
    (ht_eq : t = |s.im|) (ht : 2 ≤ t)
    (hL : L = Real.log (t + 3) + 2) (hr : r = zetaZeroFreeConst / (8 * L))
    (hre_lo : 1 - r / K ≤ s.re) (hre_hi : s.re ≤ 1 + r / K) :
    ‖zetaPow w s‖ ≤
      Real.exp (δ / 8 + 3 * Real.log (8 * K / zetaZeroFreeConst + 1) + 6 +
        3 * (δ / 12 - Real.log (δ / 24))) * (t + 4) ^ (δ / 4) := by
  have hc₀_pos : 0 < zetaZeroFreeConst := zetaZeroFreeConst_pos
  have hL_ge2 : 2 ≤ L := by rw [hL]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ t + 3 by linarith)]
  have hK_pos : 0 < K := by linarith
  have hr_pos : 0 < r := by rw [hr]; positivity
  let s₀ : ℂ := ((1 + r / K : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ logRiemannZeta₁ (s₀ + z) - Complex.log (s₀ + z - 1)
  obtain ⟨hf_diff, hf_maps⟩ := zetaPow_ball_setup hK32 ht_eq ht hL hr
  let M : ℝ := 1 + Real.log (t + 4)
  have hM_pos : 0 < M := by
    dsimp only [M]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ t + 4 by linarith)]
  let z₀ : ℂ := s - s₀
  have hz₀_norm : ‖z₀‖ ≤ 2 * r / K := by
    have hz₀_eq : z₀ = ((s.re - (1 + r / K) : ℝ) : ℂ) :=
      Complex.ext (by simp [z₀, s₀]) (by simp [z₀, s₀])
    rw [hz₀_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith [show 2 * r / K = r / K + r / K by ring]
  have hz₀_le_r : ‖z₀‖ ≤ r := hz₀_norm.trans (by rw [div_le_iff₀ hK_pos]; nlinarith)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory hM_pos hf_diff hf_maps (by positivity) hz₀_ball
  have hf_z₀ : f z₀ = logRiemannZeta₁ s - Complex.log (s - 1) := by
    dsimp only [f, z₀]; congr 2 <;> ring
  have hs₀_re : s₀.re = 1 + r / K := by simp [s₀]
  have hs₀_gt : 1 < s₀.re := by rw [hs₀_re]; linarith [div_pos hr_pos hK_pos]
  have hf_zero : f 0 = Complex.logRiemannZeta s₀ := by
    simp only [f, add_zero, logRiemannZeta₁_eq_add_log hs₀_gt, add_sub_cancel_right]
  have hdenom_ge : r ≤ 2 * r - ‖z₀‖ := by linarith
  have hterm1 : 2 * M * ‖z₀‖ / (2 * r - ‖z₀‖) ≤ (δ / 8) * M := by
    have h1 : 2 * M * ‖z₀‖ / (2 * r - ‖z₀‖) ≤ 2 * M * (2 * r / K) / r :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hz₀_norm (by positivity)) hr_pos hdenom_ge
    have h2 : 2 * M * (2 * r / K) / r = (4 / K) * M := by field_simp [hr_pos.ne', hK_pos.ne']; ring
    have h4K : 4 / K ≤ δ / 8 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hKδ hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hmul; linarith
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h4K hM_pos.le)
  have hterm2 : ‖f 0‖ * (2 * r + ‖z₀‖) / (2 * r - ‖z₀‖) ≤ 3 * ‖f 0‖ := by
    have h1 : ‖f 0‖ * (2 * r + ‖z₀‖) / (2 * r - ‖z₀‖) ≤ ‖f 0‖ * (3 * r) / r :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) hr_pos hdenom_ge
    rwa [show ‖f 0‖ * (3 * r) / r = 3 * ‖f 0‖ by field_simp [hr_pos.ne']] at h1
  have hf0_bound : ‖f 0‖ ≤ Real.log (8 * K / zetaZeroFreeConst + 1) + Real.log L + 2 := by
    rw [hf_zero]; exact norm_logRiemannZeta_le_of_re_ge hK_pos hc₀_pos hL_ge2 hr hs₀_re.ge
  have hgs_bound : ‖logRiemannZeta₁ s - Complex.log (s - 1)‖ ≤
      (δ / 4) * Real.log (t + 4) +
        (δ / 8 + 3 * Real.log (8 * K / zetaZeroFreeConst + 1) + 6 +
          3 * (δ / 12 - Real.log (δ / 24))) := by
    rw [← hf_z₀]; dsimp only [M] at hterm1; linarith [log_le_mul_add_const hδ ht hL]
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at ht_eq; linarith
  rw [zetaPow_eq_exp_mul_sub_log w hs1]
  exact norm_exp_mul_le_rpow hw (by linarith) hgs_bound

/-- **Uniform Borel–Carathéodory growth bounds for complex zeta powers.**
For every `δ > 0`, there exist constants `0 < c ≤ zetaZeroFreeConst / 2` and `0 < C` such that
uniformly for `‖w‖ ≤ 1` and `1 - c / (log (|s.im| + 3) + 2) ≤ s.re ≤ 2`:
- for `2 ≤ |s.im|`, `‖zetaPow w s‖ ≤ C * (|s.im| + 4) ^ (δ / 4)`;
- for `|s.im| ≤ 2`, `‖zetaOnePow w s‖ ≤ C`. -/
theorem exists_norm_zetaPow_le_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ zetaZeroFreeConst / 2 ∧ 0 < C ∧
      (∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ (s : ℂ),
        1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
        ‖zetaPow w s‖ ≤ C * (|s.im| + 4) ^ (δ / 4)) ∧
      (∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ (s : ℂ),
        1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
        ‖zetaOnePow w s‖ ≤ C) := by
  have hc₀_pos : 0 < zetaZeroFreeConst := zetaZeroFreeConst_pos
  let K : ℝ := max 32 (32 / δ)
  have hK32 : 32 ≤ K := le_max_left _ _
  have hKδ : 32 / δ ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  let c : ℝ := zetaZeroFreeConst / (8 * K)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le : c ≤ zetaZeroFreeConst / 2 :=
    div_le_div_of_nonneg_left hc₀_pos.le (by norm_num) (by linarith)
  let Rbox : Set ℂ := Set.Icc (1 - c / 2) 2 ×ℂ Set.Icc (-2) 2
  have hRbox_sub : Rbox ⊆ zetaZeroFreeDomain zetaZeroFreeConst := fun s hs ↦ by
    rw [mem_zetaZeroFreeDomain]
    linarith [zetaZeroFreeConst_div_four_lt (abs_le.mpr hs.2), hs.1.1]
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (differentiableOn_logRiemannZeta₁.continuousOn.mono hRbox_sub)
  let A : ℝ := δ / 8 + 3 * Real.log (8 * K / zetaZeroFreeConst + 1) + 6 +
    3 * (δ / 12 - Real.log (δ / 24))
  let C : ℝ := max (Real.exp (max B₁ 0)) (Real.exp A)
  refine ⟨c, C, hc_pos, hc_le, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), ?_, ?_⟩
  · intro w hw s hre_lo _ him
    let t : ℝ := |s.im|
    let L : ℝ := Real.log (t + 3) + 2
    let r : ℝ := zetaZeroFreeConst / (8 * L)
    have hL_ge2 : 2 ≤ L := log_abs_add_three_add_two_ge_two s.im
    have hL_pos : 0 < L := by linarith
    have hcL : c / L = r / K := by dsimp only [c, r]; field_simp [hK_pos.ne', hL_pos.ne']
    have hpow_nonneg : 0 ≤ (t + 4) ^ (δ / 4) := Real.rpow_nonneg (by linarith) _
    by_cases hsplit : 1 + r / K < s.re
    · have hs1 : 1 < s.re := by linarith [div_pos (show 0 < r by dsimp only [r]; positivity) hK_pos]
      have hlog_base : 0 ≤ Real.log (8 * K / zetaZeroFreeConst + 1) :=
        Real.log_nonneg (le_add_of_nonneg_left (by positivity))
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have hlog_t4 : 0 ≤ Real.log (t + 4) := Real.log_nonneg (by linarith)
      have hnorm : ‖Complex.logRiemannZeta s‖ ≤ (δ / 4) * Real.log (t + 4) + A := by
        have h1 := norm_logRiemannZeta_le_of_re_ge hK_pos hc₀_pos hL_ge2 rfl hsplit.le
        have h2 := log_le_mul_add_const hδ him (rfl : L = Real.log (t + 3) + 2)
        have h3 : (δ / 8) * Real.log (t + 4) ≤ (δ / 4) * Real.log (t + 4) := by nlinarith
        dsimp only [A]; linarith
      rw [zetaPow_eq_exp_mul_logRiemannZeta w hs1]
      exact (norm_exp_mul_le_rpow hw (by linarith) hnorm).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nonneg)
    · push Not at hsplit
      exact (norm_zetaPow_le_borelCaratheodory hδ hK32 hKδ hw rfl him rfl rfl
        (hcL ▸ hre_lo) hsplit).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nonneg)
  · intro w hw s hre_lo hre_hi him
    have hs_box : s ∈ Rbox := by
      refine ⟨⟨?_, hre_hi⟩, abs_le.mp him⟩
      have hdiv : c / (Real.log (|s.im| + 3) + 2) ≤ c / 2 :=
        div_le_div_of_nonneg_left hc_pos.le (by norm_num) (log_abs_add_three_add_two_ge_two s.im)
      linarith
    exact (norm_zetaOnePow_le_of_norm_log_le hw
      ((hB₁ s hs_box).trans (le_max_left _ _))).trans (le_max_left _ _)

/-- **Uniform bound for `zetaOnePow w` on a closed disk around `s = 1`.**
There exist `0 < r₀ ≤ zetaZeroFreeConst / 4` and `M₀ > 0` such that
`closedBall 1 r₀ ⊆ zetaZeroFreeDomain zetaZeroFreeConst` and `‖zetaOnePow w s‖ ≤ M₀`
uniformly for `‖w‖ ≤ 1` and `s ∈ closedBall 1 r₀`. -/
theorem exists_norm_zetaOnePow_le_on_closedBall :
    ∃ r₀ M₀ : ℝ, 0 < r₀ ∧ r₀ ≤ zetaZeroFreeConst / 4 ∧ 0 < M₀ ∧
      (Metric.closedBall (1 : ℂ) r₀ ⊆ zetaZeroFreeDomain zetaZeroFreeConst) ∧
      ∀ (w : ℂ), ‖w‖ ≤ 1 → ∀ s ∈ Metric.closedBall (1 : ℂ) r₀, ‖zetaOnePow w s‖ ≤ M₀ := by
  have hc₀_pos : 0 < zetaZeroFreeConst := zetaZeroFreeConst_pos
  have hc₀_le : zetaZeroFreeConst ≤ 1 / 4 := zetaZeroFreeConst_le
  let r₀ : ℝ := zetaZeroFreeConst / 4
  have hsub : Metric.closedBall (1 : ℂ) r₀ ⊆ zetaZeroFreeDomain zetaZeroFreeConst := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    rw [mem_zetaZeroFreeDomain]
    have him : |s.im| ≤ 2 := by
      have h2 := (Complex.abs_im_le_norm (s - 1)).trans hs
      simp only [sub_im, one_im, sub_zero] at h2; dsimp only [r₀] at h2; linarith
    have hre : 1 - r₀ ≤ s.re := by
      have h3 := abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hs)
      simp only [sub_re, one_re] at h3; linarith
    dsimp only [r₀] at hre
    linarith [zetaZeroFreeConst_div_four_lt him]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) r₀).exists_bound_of_continuousOn
    (differentiableOn_logRiemannZeta₁.continuousOn.mono hsub)
  refine ⟨r₀, Real.exp (max B 0), by dsimp only [r₀]; positivity, le_rfl, Real.exp_pos _, hsub,
    fun w hw s hs ↦ norm_zetaOnePow_le_of_norm_log_le hw ((hB s hs).trans (le_max_left _ _))⟩

end AnalyticNumberTheory
