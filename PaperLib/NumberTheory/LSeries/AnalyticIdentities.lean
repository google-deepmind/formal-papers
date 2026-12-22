module

public import PaperLib.NumberTheory.ArithmeticFunction.BellSeriesIdentities
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup

import PaperLib.NumberTheory.LSeries.Dilate
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

/-!
# Analytic Dirichlet Series Identities, Ramanujan's Four-Zeta Formula, and Ideal Series Inversion

This module (`PaperLib.NumberTheory.LSeries.AnalyticIdentities`) bridges the formal convolution
and Bell-series identities of `PaperLib.NumberTheory.ArithmeticFunction.BellSeriesIdentities` with
analytic `LSeries` and number-field ideal Dirichlet series (`TauCeti.idealTerm` and
`NumberField.dedekindZeta`):

1. **Index-power shifts and square-dilated Dirichlet series**: proves that twisting an arithmetic
   function by `_root_.ArithmeticFunction.pow k` translates `LSeriesSummable` and `LSeries` from
   `s` to `s - k` and shifts `LSeries.abscissaOfAbsConv` by `+ k`, while
   `ArithmeticFunction.dilateSq` dilates `s` to `2 * s`. Specializes to `dilateSq ζ`
   ($\zeta(2s)$) and `dilateSq μ` ($\zeta(2s)^{-1}$) with sharp convergence half-plane
   $\mathrm{Re}(s) > 1/2$, together with $L(\mu, s) = \zeta(s)^{-1}$ on $\mathrm{Re}(s) > 1$ and
   classical rational-zeta identities (`PaperLib.ArithmeticFunction.LSeries_pmul_moebius_self`,
   plus `LSeries_pow`, `LSeries_sigma`, `LSeries_totient`, `LSeries_liouville`, and
   `LSeries_dedekindPsi` from `PaperLib.NumberTheory.LSeries.Classical`).
2. **Ramanujan's 1916 four-zeta identity and unitary divisor Dirichlet series**: proves that
   $L(\sigma_a \cdot \sigma_b, s)$ converges absolutely if and only if $\mathrm{Re}(s) > 1 + a + b$
   ($\sigma_a = 1 + a + b$), where
   $L(\sigma_a \cdot \sigma_b, s)
     = \frac{\zeta(s)\,\zeta(s - a)\,\zeta(s - b)\,\zeta(s - a - b)}{\zeta(2s - a - b)},$
   specializes at $a = b = 0$ to $L(\sigma_0^2, s) = \zeta(s)^4 / \zeta(2s)$, and proves that the
   unitary divisor-count series $L(\tau^*, s) = \sum_{n=1}^\infty 2^{\omega(n)} n^{-s}$ converges
   absolutely if and only if $\mathrm{Re}(s) > 1$ with value $\zeta(s)^2 / \zeta(2s)$.
3. **Analytic inversion of number-field ideal Dirichlet series**: proves that whenever both
   `TauCeti.idealTerm K f s` and `TauCeti.idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s`
   are summable, the regrouped series `LSeries (normCoeff K f) s` and
   `LSeries (normCoeff K (PaperLib.IdealArithmeticFunction.inv f hf)) s` converge absolutely with
   product `1`, yielding nonvanishing and the reciprocal formula for
   `∑' I, idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s I`. Deduces absolute
   convergence of the ideal Möbius series on $\mathrm{Re}(s) > 1$, nonvanishing
   `NumberField.dedekindZeta K s ≠ 0`, and
   $\sum_{\mathfrak{a}} \mu_K(\mathfrak{a}) N(\mathfrak{a})^{-s} = \zeta_K(s)^{-1}$.

## Main declarations

- `PaperLib.ArithmeticFunction.LSeriesSummable_pmul_pow_iff`,
  `PaperLib.ArithmeticFunction.LSeries_pmul_pow`,
  `PaperLib.ArithmeticFunction.abscissaOfAbsConv_pmul_pow`: index-power twist `f.pmul (pow k)`
  translates Dirichlet series to `s - k`.
- `PaperLib.ArithmeticFunction.LSeriesSummable_dilateSq_iff`,
  `PaperLib.ArithmeticFunction.LSeries_dilateSq`,
  `PaperLib.ArithmeticFunction.LSeriesSummable_dilateSq_zeta_iff`,
  `PaperLib.ArithmeticFunction.LSeries_dilateSq_zeta`,
  `PaperLib.ArithmeticFunction.LSeriesSummable_dilateSq_moebius_iff`,
  `PaperLib.ArithmeticFunction.LSeries_dilateSq_moebius`: square-dilated Dirichlet series at
  `2 * s` and sharp $\mathrm{Re}(s) > 1/2$ evaluations for `dilateSq ζ` and `dilateSq μ`.
- `PaperLib.ArithmeticFunction.LSeries_moebius`,
  `PaperLib.ArithmeticFunction.LSeries_moebius_eulerProduct_hasProd`,
  `PaperLib.ArithmeticFunction.LSeriesSummable_pmul_moebius_self_iff`,
  `PaperLib.ArithmeticFunction.LSeries_pmul_moebius_self`: reciprocal zeta series for $\mu$ and
  $\mu \cdot \mu$ formulation of $\zeta(s) / \zeta(2s)$.
- `PaperLib.ArithmeticFunction.LSeriesSummable_pmul_sigma_iff`,
  `PaperLib.ArithmeticFunction.abscissaOfAbsConv_pmul_sigma`,
  `PaperLib.ArithmeticFunction.LSeries_pmul_sigma`,
  `PaperLib.ArithmeticFunction.LSeries_pmul_sigma_zero_self`,
  `PaperLib.ArithmeticFunction.LSeriesSummable_unitaryDivisorCount_iff`,
  `PaperLib.ArithmeticFunction.abscissaOfAbsConv_unitaryDivisorCount`,
  `PaperLib.ArithmeticFunction.LSeries_unitaryDivisorCount`: Ramanujan's four-zeta formula and
  unitary divisor Dirichlet series.
- `PaperLib.tsum_idealTerm_mul_tsum_idealTerm_inv`, `PaperLib.tsum_idealTerm_inv`,
  `PaperLib.summable_idealTerm_moebius`, `PaperLib.LSeries_normCoeff_moebius`,
  `PaperLib.tsum_idealTerm_moebius`: analytic inversion of number-field ideal Dirichlet series and
  the reciprocal Dedekind zeta formula for the ideal Möbius series.

## References

* Shai Haran, *Meditations on the Farey Fractal*, arXiv:2105.14537 (2021) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction
open scoped zeta Moebius sigma LSeries.notation Topology

/-! ### Index-power shifts and square-dilated Dirichlet series -/

section PowerShiftAndDilateSq

/-- Twisting an arithmetic function `f : ArithmeticFunction ℂ` pointwise by `pow k` shifts each
Dirichlet term from `s` to `s - k`. -/
theorem term_pmul_pow (f : ArithmeticFunction ℂ) (k : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term ↗(f.pmul (pow k : ArithmeticFunction ℂ)) s n = LSeries.term ↗f (s - k) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [sub_eq_add_neg, ← TauCeti.LSeries.term_mul_natCast_cpow_neg ↗f (-(k : ℂ)) s n]
    simp [hn, Complex.cpow_natCast]

/-- `L(f.pmul (pow k), s)` converges absolutely if and only if `L(f, s - k)` converges
absolutely. -/
theorem LSeriesSummable_pmul_pow_iff (f : ArithmeticFunction ℂ) (k : ℕ) {s : ℂ} :
    LSeriesSummable ↗(f.pmul (pow k : ArithmeticFunction ℂ)) s ↔ LSeriesSummable ↗f (s - k) := by
  rw [LSeriesSummable, funext (term_pmul_pow f k s), ← LSeriesSummable]

/-- `LSeriesHasSum` equivalence for the index-power shift `f.pmul (pow k)`. -/
theorem LSeriesHasSum_pmul_pow_iff (f : ArithmeticFunction ℂ) (k : ℕ) {s a : ℂ} :
    LSeriesHasSum ↗(f.pmul (pow k : ArithmeticFunction ℂ)) s a ↔ LSeriesHasSum ↗f (s - k) a := by
  rw [LSeriesHasSum, funext (term_pmul_pow f k s), ← LSeriesHasSum]

/-- Index-power shift identity: $L(f \cdot \mathrm{pow}_k, s) = L(f, s - k)$ for all $s \in
\mathbb{C}$ (termwise equality, hence valid both inside and outside the half-plane of
convergence). -/
theorem LSeries_pmul_pow (f : ArithmeticFunction ℂ) (k : ℕ) (s : ℂ) :
    LSeries ↗(f.pmul (pow k : ArithmeticFunction ℂ)) s = LSeries ↗f (s - k) :=
  tsum_congr (term_pmul_pow f k s)

/-- Twisting `f` by `pow k` shifts the abscissa of absolute convergence by `+ k` in `EReal`. -/
theorem abscissaOfAbsConv_pmul_pow (f : ArithmeticFunction ℂ) (k : ℕ) :
    LSeries.abscissaOfAbsConv ↗(f.pmul (pow k : ArithmeticFunction ℂ)) =
      LSeries.abscissaOfAbsConv ↗f + (k : EReal) := by
  have hcongr : LSeries.abscissaOfAbsConv ↗(f.pmul (pow k : ArithmeticFunction ℂ)) =
      LSeries.abscissaOfAbsConv (fun n ↦ f n * (n : ℂ) ^ (-(-(k : ℂ)))) := by
    refine LSeries.abscissaOfAbsConv_congr fun {n} hn ↦ ?_
    simp [hn, Complex.cpow_natCast]
  rw [hcongr, TauCeti.LSeries.abscissaOfAbsConv_mul_natCast_cpow_neg, Complex.neg_re,
    Complex.natCast_re, EReal.coe_neg, sub_eq_add_neg, neg_neg, EReal.coe_coe_eq_natCast]

/-- At any square index `m ^ 2`, the Dirichlet term of `f.dilateSq` at `s` equals the `m`-th
Dirichlet term of `f` at `2 * s`. -/
theorem term_dilateSq_sq (f : ArithmeticFunction ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term ↗(f.dilateSq) s (m ^ 2) = LSeries.term ↗f (2 * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm, dilateSq_apply_sq, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Nat.cast_ofNat]

private lemma term_dilateSq_eq_zero_of_notMem_range (f : ArithmeticFunction ℂ) (s : ℂ) {n : ℕ}
    (hn : n ∉ Set.range (fun m : ℕ ↦ m ^ 2)) : LSeries.term ↗(f.dilateSq) s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.trans (sq m).symm ▸ rfl⟩
    rw [LSeries.term_of_ne_zero hn0, dilateSq_apply_of_not_isSquare f hnsq, zero_div]

/-- `L(f.dilateSq, s)` converges absolutely if and only if `L(f, 2 * s)` converges absolutely. -/
@[simp]
theorem LSeriesSummable_dilateSq_iff (f : ArithmeticFunction ℂ) {s : ℂ} :
    LSeriesSummable ↗(f.dilateSq) s ↔ LSeriesSummable ↗f (2 * s) := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [LSeriesSummable,
    ← hinj.summable_iff (fun _ hn ↦ term_dilateSq_eq_zero_of_notMem_range f s hn),
    Function.comp_def]
  simp_rw [term_dilateSq_sq]
  rfl

/-- `LSeriesHasSum` equivalence for the square-dilated function `f.dilateSq`. -/
@[simp]
theorem LSeriesHasSum_dilateSq_iff (f : ArithmeticFunction ℂ) {s a : ℂ} :
    LSeriesHasSum ↗(f.dilateSq) s a ↔ LSeriesHasSum ↗f (2 * s) a := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [LSeriesHasSum,
    ← hinj.hasSum_iff (fun _ hn ↦ term_dilateSq_eq_zero_of_notMem_range f s hn),
    Function.comp_def]
  simp_rw [term_dilateSq_sq]
  rfl

/-- Square-dilated Dirichlet series identity: $L(f_\square, s) = L(f, 2s)$ for all
$s \in \mathbb{C}$. -/
@[simp]
theorem LSeries_dilateSq (f : ArithmeticFunction ℂ) (s : ℂ) :
    LSeries ↗(f.dilateSq) s = LSeries ↗f (2 * s) := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  have hsupp : Function.support (LSeries.term ↗(f.dilateSq) s) ⊆
      Set.range (fun m : ℕ ↦ m ^ 2) :=
    fun _ hn ↦ by_contra fun hnr ↦ hn (term_dilateSq_eq_zero_of_notMem_range f s hnr)
  rw [LSeries, ← hinj.tsum_eq hsupp]
  simp_rw [term_dilateSq_sq]
  rfl

/-- For $\mathrm{Re}(s) > 1$, $L(\mu, s) = \zeta(s)^{-1}$. -/
theorem LSeries_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗μ s = (riemannZeta s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs

/-- Euler product (`HasProd`) for the Möbius function $\mu$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_moebius_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 - (p : ℂ) ^ (-s)) (LSeries ↗μ s) := by
  rw [LSeries_moebius hs]
  have hprod := riemannZeta_eulerProduct_hasProd hs
  rw [HasProd] at hprod ⊢
  exact (hprod.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)).congr fun _ ↦ by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ inv_inv _

/-- Euler product (`∏'`) for the Möbius function $\mu$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_moebius_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) = LSeries ↗μ s :=
  (LSeries_moebius_eulerProduct_hasProd hs).tprod_eq

/-- `L(dilateSq ζ, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1 / 2$. -/
theorem LSeriesSummable_dilateSq_zeta_iff {s : ℂ} :
    LSeriesSummable ↗(dilateSq ζ) s ↔ 1 / 2 < s.re := by
  have hcoe : (↗(dilateSq ζ) : ℕ → ℂ) = ↗((ζ : ArithmeticFunction ℂ).dilateSq) := by
    ext n; by_cases h : IsSquare n <;> simp [dilateSq_apply, h]
  rw [hcoe, LSeriesSummable_dilateSq_iff,
    show (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ by ext n; simp, LSeriesSummable_zeta_iff]
  have hre : (2 * s).re = 2 * s.re := by simp
  rw [hre]; constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of `dilateSq ζ` is $1 / 2$. -/
theorem abscissaOfAbsConv_dilateSq_zeta :
    LSeries.abscissaOfAbsConv ↗(dilateSq ζ) = 1 / 2 := by
  rw [LSeries.abscissaOfAbsConv,
    show {x : ℝ | LSeriesSummable ↗(dilateSq ζ) x} = Set.Ioi (1 / 2 : ℝ) by
      ext x; simp [LSeriesSummable_dilateSq_zeta_iff],
    EReal.image_coe_Ioi, csInf_Ioo (EReal.coe_lt_top _), EReal.coe_div]
  rfl

/-- For $\mathrm{Re}(s) > 1 / 2$, $L(\zeta_\square, s) = \zeta(2s)$. -/
theorem LSeries_dilateSq_zeta {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeries ↗(dilateSq ζ) s = riemannZeta (2 * s) := by
  have hcoe : (↗(dilateSq ζ) : ℕ → ℂ) = ↗((ζ : ArithmeticFunction ℂ).dilateSq) := by
    ext n; by_cases h : IsSquare n <;> simp [dilateSq_apply, h]
  rw [hcoe, LSeries_dilateSq, show (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ by ext n; simp,
    LSeries_zeta_eq_riemannZeta (by simp; linarith)]

/-- `L(dilateSq μ, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1 / 2$. -/
theorem LSeriesSummable_dilateSq_moebius_iff {s : ℂ} :
    LSeriesSummable ↗(dilateSq μ) s ↔ 1 / 2 < s.re := by
  have hcoe : (↗(dilateSq μ) : ℕ → ℂ) = ↗((μ : ArithmeticFunction ℂ).dilateSq) := by
    ext n; by_cases h : IsSquare n <;> simp [dilateSq_apply, h]
  rw [hcoe, LSeriesSummable_dilateSq_iff,
    show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp, LSeriesSummable_moebius_iff]
  have hre : (2 * s).re = 2 * s.re := by simp
  rw [hre]; constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of `dilateSq μ` is $1 / 2$. -/
theorem abscissaOfAbsConv_dilateSq_moebius :
    LSeries.abscissaOfAbsConv ↗(dilateSq μ) = 1 / 2 := by
  rw [LSeries.abscissaOfAbsConv,
    show {x : ℝ | LSeriesSummable ↗(dilateSq μ) x} = Set.Ioi (1 / 2 : ℝ) by
      ext x; simp [LSeriesSummable_dilateSq_moebius_iff],
    EReal.image_coe_Ioi, csInf_Ioo (EReal.coe_lt_top _), EReal.coe_div]
  rfl

/-- For $\mathrm{Re}(s) > 1 / 2$, $L(\mu_\square, s) = \zeta(2s)^{-1}$. -/
theorem LSeries_dilateSq_moebius {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeries ↗(dilateSq μ) s = (riemannZeta (2 * s))⁻¹ := by
  have hcoe : (↗(dilateSq μ) : ℕ → ℂ) = ↗((μ : ArithmeticFunction ℂ).dilateSq) := by
    ext n; by_cases h : IsSquare n <;> simp [dilateSq_apply, h]
  rw [hcoe, LSeries_dilateSq, show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp,
    LSeries_moebius (by simp; linarith)]

private lemma coe_pmul_moebius_self_eq :
    (↗(pmul μ μ) : ℕ → ℂ) = fun n ↦ (μ n : ℂ) ^ 2 := by
  ext n; simp [sq]

/-- `L(pmul μ μ, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_pmul_moebius_self_iff {s : ℂ} :
    LSeriesSummable ↗(pmul μ μ) s ↔ 1 < s.re := by
  rw [coe_pmul_moebius_self_eq, LSeriesSummable_moebius_sq_iff]

/-- The abscissa of absolute convergence of `pmul μ μ` is $1$. -/
theorem abscissaOfAbsConv_pmul_moebius_self :
    LSeries.abscissaOfAbsConv ↗(pmul μ μ) = 1 := by
  rw [coe_pmul_moebius_self_eq, abscissaOfAbsConv_moebius_sq]

/-- For $\mathrm{Re}(s) > 1$, $L(\mu \cdot \mu, s) = \zeta(s) / \zeta(2s)$. -/
theorem LSeries_pmul_moebius_self {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(pmul μ μ) s = riemannZeta s / riemannZeta (2 * s) := by
  rw [coe_pmul_moebius_self_eq, LSeries_moebius_sq hs]

end PowerShiftAndDilateSq

/-! ### Ramanujan's four-zeta identity and the unitary divisor Dirichlet series -/

section RamanujanAndUnitary

private lemma LSeriesSummable_dilateSq_moebius_pmul_pow (c : ℕ) {s : ℂ}
    (hs : 1 + (c : ℝ) < 2 * s.re) :
    LSeriesSummable ↗(((μ : ArithmeticFunction ℂ).pmul (pow c : ArithmeticFunction ℂ)).dilateSq)
      s := by
  have hs' : 1 < (2 * s - (c : ℂ)).re := by simp; linarith
  rw [LSeriesSummable_dilateSq_iff, LSeriesSummable_pmul_pow_iff,
    show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp,
    LSeriesSummable_moebius_iff]
  exact hs'

private lemma LSeries_dilateSq_moebius_pmul_pow (c : ℕ) {s : ℂ}
    (hs : 1 + (c : ℝ) < 2 * s.re) :
    LSeries ↗(((μ : ArithmeticFunction ℂ).pmul (pow c : ArithmeticFunction ℂ)).dilateSq) s =
      (riemannZeta (2 * s - c))⁻¹ := by
  have hs' : 1 < (2 * s - (c : ℂ)).re := by simp; linarith
  rw [LSeries_dilateSq, LSeries_pmul_pow,
    show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp, LSeries_moebius hs']

private lemma coe_pmul_sigma_complex_eq (a b : ℕ) :
    (↗(pmul (σ a) (σ b)) : ℕ → ℂ) =
      ↗((ζ : ArithmeticFunction ℂ) * (pow a : ArithmeticFunction ℂ) *
        (pow b : ArithmeticFunction ℂ) * (pow (a + b) : ArithmeticFunction ℂ) *
        ((μ : ArithmeticFunction ℂ).pmul (pow (a + b) : ArithmeticFunction ℂ)).dilateSq) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f : ArithmeticFunction ℂ))
    (coe_pmul_sigma_eq a b)
  simp only [intCoe_mul, coe_coe, dilateSq_intCoe] at h
  have hpm : (((μ : ArithmeticFunction ℤ).pmul (pow (a + b) : ArithmeticFunction ℤ) :
      ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      (μ : ArithmeticFunction ℂ).pmul (pow (a + b) : ArithmeticFunction ℂ) := by
    ext n; simp
  rw [hpm] at h
  ext n; simpa using congrArg (· n) h

/-- Absolute convergence of Ramanujan's divisor-product series $L(\sigma_a \cdot \sigma_b, s)$ on
$\mathrm{Re}(s) > 1 + a + b$. -/
theorem LSeriesSummable_pmul_sigma {a b : ℕ} {s : ℂ}
    (hs : 1 + (a : ℝ) + (b : ℝ) < s.re) :
    LSeriesSummable ↗(pmul (σ a) (σ b)) s := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : 1 < s.re := by linarith
  have ha : (a : ℝ) + 1 < s.re := by linarith
  have hb : (b : ℝ) + 1 < s.re := by linarith
  have hab : ((a + b : ℕ) : ℝ) + 1 < s.re := by push_cast; linarith
  have h2 : 1 + ((a + b : ℕ) : ℝ) < 2 * s.re := by push_cast; linarith
  rw [coe_pmul_sigma_complex_eq]
  have s1 : LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) s := by
    rw [show (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ by ext n; simp]
    exact LSeriesSummable_zeta_iff.mpr h1
  have s2 : LSeriesSummable ↗(pow a : ArithmeticFunction ℂ) s := by
    rw [show (↗(pow a : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(pow a) by ext n; simp]
    exact LSeriesSummable_pow_iff.mpr ha
  have s3 : LSeriesSummable ↗(pow b : ArithmeticFunction ℂ) s := by
    rw [show (↗(pow b : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(pow b) by ext n; simp]
    exact LSeriesSummable_pow_iff.mpr hb
  have s4 : LSeriesSummable ↗(pow (a + b) : ArithmeticFunction ℂ) s := by
    rw [show (↗(pow (a + b) : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(pow (a + b)) by ext n; simp]
    exact LSeriesSummable_pow_iff.mpr hab
  have s5 := LSeriesSummable_dilateSq_moebius_pmul_pow (a + b) h2
  exact LSeriesSummable_mul
    (LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_mul s1 s2) s3) s4) s5

/-- Sharp absolute-convergence half-plane for Ramanujan's divisor-product series:
$L(\sigma_a \cdot \sigma_b, s)$ converges absolutely if and only if $\mathrm{Re}(s) > 1 + a + b$. -/
theorem LSeriesSummable_pmul_sigma_iff {a b : ℕ} {s : ℂ} :
    LSeriesSummable ↗(pmul (σ a) (σ b)) s ↔ 1 + (a : ℝ) + (b : ℝ) < s.re := by
  refine ⟨fun h ↦ ?_, LSeriesSummable_pmul_sigma⟩
  have hpow : LSeriesSummable ↗(pow (a + b)) s :=
    Summable.of_norm (h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · refine LSeries.norm_term_le s ?_
        have hle_a : n ^ a ≤ σ a n := by
          rw [sigma_apply]
          exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ a) (fun _ _ ↦ Nat.zero_le _)
            (Nat.mem_divisors_self n hn)
        have hle_b : n ^ b ≤ σ b n := by
          rw [sigma_apply]
          exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ b) (fun _ _ ↦ Nat.zero_le _)
            (Nat.mem_divisors_self n hn)
        have hle : pow (a + b) n ≤ pmul (σ a) (σ b) n := by
          rw [pow_apply, ite_eq_right (by simp [hn]), pow_add, pmul_apply]
          exact Nat.mul_le_mul hle_a hle_b
        simpa only [Complex.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr hle)
  have hgt := LSeriesSummable_pow_iff.mp hpow
  push_cast at hgt
  linarith

/-- The abscissa of absolute convergence of $\sigma_a \cdot \sigma_b$ is $1 + a + b$. -/
theorem abscissaOfAbsConv_pmul_sigma (a b : ℕ) :
    LSeries.abscissaOfAbsConv ↗(pmul (σ a) (σ b)) = 1 + a + b := by
  rw [LSeries.abscissaOfAbsConv,
    show {x : ℝ | LSeriesSummable ↗(pmul (σ a) (σ b)) x} = Set.Ioi (1 + (a : ℝ) + (b : ℝ)) by
      ext x; simp only [Set.mem_ofPred_eq, LSeriesSummable_pmul_sigma_iff, Complex.ofReal_re,
        Set.mem_Ioi],
    EReal.image_coe_Ioi, csInf_Ioo (EReal.coe_lt_top _)]
  push_cast
  rfl

/-- **Ramanujan's Four-Zeta Formula (1916)**: for all $a, b \in \mathbb{N}$ and $s \in \mathbb{C}$
with $\mathrm{Re}(s) > 1 + a + b$,
$L(\sigma_a \cdot \sigma_b, s)
  = \frac{\zeta(s)\,\zeta(s - a)\,\zeta(s - b)\,\zeta(s - a - b)}{\zeta(2s - a - b)}.$ -/
theorem LSeries_pmul_sigma {a b : ℕ} {s : ℂ} (hs : 1 + (a : ℝ) + (b : ℝ) < s.re) :
    LSeries ↗(pmul (σ a) (σ b)) s =
      riemannZeta s * riemannZeta (s - a) * riemannZeta (s - b) *
        riemannZeta (s - a - b) / riemannZeta (2 * s - a - b) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : 1 < s.re := by linarith
  have ha : (a : ℝ) + 1 < s.re := by linarith
  have hb : (b : ℝ) + 1 < s.re := by linarith
  have hab : ((a + b : ℕ) : ℝ) + 1 < s.re := by push_cast; linarith
  have h2 : 1 + ((a + b : ℕ) : ℝ) < 2 * s.re := by push_cast; linarith
  have hζ_coe : (↗(ζ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗ζ := by ext n; simp
  have hpa_coe : (↗(pow a : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(pow a) := by ext n; simp
  have hpb_coe : (↗(pow b : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(pow b) := by ext n; simp
  have hpab_coe : (↗(pow (a + b) : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(pow (a + b)) := by ext n; simp
  have s1 : LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) s := by
    rw [hζ_coe]; exact LSeriesSummable_zeta_iff.mpr h1
  have s2 : LSeriesSummable ↗(pow a : ArithmeticFunction ℂ) s := by
    rw [hpa_coe]; exact LSeriesSummable_pow_iff.mpr ha
  have s3 : LSeriesSummable ↗(pow b : ArithmeticFunction ℂ) s := by
    rw [hpb_coe]; exact LSeriesSummable_pow_iff.mpr hb
  have s4 : LSeriesSummable ↗(pow (a + b) : ArithmeticFunction ℂ) s := by
    rw [hpab_coe]; exact LSeriesSummable_pow_iff.mpr hab
  have s5 := LSeriesSummable_dilateSq_moebius_pmul_pow (a + b) h2
  have s12 := LSeriesSummable_mul s1 s2
  have s123 := LSeriesSummable_mul s12 s3
  have s1234 := LSeriesSummable_mul s123 s4
  rw [coe_pmul_sigma_complex_eq, LSeries_mul' s1234 s5, LSeries_mul' s123 s4, LSeries_mul' s12 s3,
    LSeries_mul' s1 s2, hζ_coe, hpa_coe, hpb_coe, hpab_coe,
    LSeries_zeta_eq_riemannZeta h1, LSeries_pow ha, LSeries_pow hb, LSeries_pow hab,
    LSeries_dilateSq_moebius_pmul_pow (a + b) h2, Nat.cast_add, sub_sub, sub_sub, div_eq_mul_inv]

/-- Sharp convergence half-plane for Ramanujan's divisor-square series $L(\sigma_0^2, s)$:
converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_pmul_sigma_zero_self_iff {s : ℂ} :
    LSeriesSummable ↗(pmul (σ 0) (σ 0)) s ↔ 1 < s.re := by
  simpa using LSeriesSummable_pmul_sigma_iff (a := 0) (b := 0) (s := s)

/-- Ramanujan's divisor-square Dirichlet series identity: for $\mathrm{Re}(s) > 1$,
$L(\sigma_0 \cdot \sigma_0, s) = \zeta(s)^4 / \zeta(2s)$. -/
theorem LSeries_pmul_sigma_zero_self {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(pmul (σ 0) (σ 0)) s = riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  have h := LSeries_pmul_sigma (a := 0) (b := 0) (s := s) (by simpa using hs)
  simpa [pow_succ] using h

/-- Concrete evaluation at $s = 2$: $\sum_{n=1}^\infty d(n)^2 / n^2 = \zeta(2)^4 / \zeta(4)
= 5\pi^4 / 72$. -/
theorem LSeries_pmul_sigma_zero_self_two :
    LSeries ↗(pmul (σ 0) (σ 0)) 2 = 5 * (Real.pi : ℂ) ^ 4 / 72 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_pmul_sigma_zero_self (by norm_num), show (2 : ℂ) * 2 = 4 by norm_num,
    riemannZeta_two, riemannZeta_four]
  field_simp
  ring

/-- `L(unitaryDivisorCount, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_unitaryDivisorCount_iff {s : ℂ} :
    LSeriesSummable ↗unitaryDivisorCount s ↔ 1 < s.re := by
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · have hz : LSeriesSummable ↗ζ s :=
      Summable.of_norm (h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · refine LSeries.norm_term_le s ?_
          have hle : ζ n ≤ unitaryDivisorCount n := by
            rw [zeta_apply_ne hn, unitaryDivisorCount_of_ne_zero hn]
            exact Nat.one_le_two_pow
          simpa only [Complex.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr hle)
    exact LSeriesSummable_zeta_iff.mp hz
  · have hcast : (↗unitaryDivisorCount : ℕ → ℂ) =
        ↗((σ 0 : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ).dilateSq) := by
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f : ArithmeticFunction ℂ))
        coe_unitaryDivisorCount_eq_sigma_zero_mul_dilateSq_moebius
      simp only [intCoe_mul, coe_coe, dilateSq_intCoe] at h
      ext n; simpa using congrArg (· n) h
    have hsig : LSeriesSummable ↗(σ 0 : ArithmeticFunction ℂ) s := by
      rw [show (↗(σ 0 : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(σ 0) by ext n; simp]
      exact LSeriesSummable_sigma_iff.mpr (by simpa using hs)
    have hsq : LSeriesSummable ↗((μ : ArithmeticFunction ℂ).dilateSq) s := by
      rw [LSeriesSummable_dilateSq_iff,
        show (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ by ext n; simp,
        LSeriesSummable_moebius_iff]
      simp; linarith
    rw [hcast]
    exact LSeriesSummable_mul hsig hsq

/-- The abscissa of absolute convergence of `unitaryDivisorCount` ($\tau^*$) is $1$. -/
theorem abscissaOfAbsConv_unitaryDivisorCount :
    LSeries.abscissaOfAbsConv ↗unitaryDivisorCount = 1 := by
  rw [LSeries.abscissaOfAbsConv,
    show {x : ℝ | LSeriesSummable ↗unitaryDivisorCount x} = Set.Ioi (1 : ℝ) by
      ext x; simp only [Set.mem_ofPred_eq, LSeriesSummable_unitaryDivisorCount_iff,
        Complex.ofReal_re, Set.mem_Ioi],
    EReal.image_coe_Ioi]
  simpa using csInf_Ioo (EReal.coe_lt_top (1 : ℝ))

/-- For $\mathrm{Re}(s) > 1$, $L(\tau^*, s) = \zeta(s)^2 / \zeta(2s)$. -/
theorem LSeries_unitaryDivisorCount {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗unitaryDivisorCount s = riemannZeta s ^ 2 / riemannZeta (2 * s) := by
  have hs0 : ((0 : ℕ) : ℝ) + 1 < s.re := by simpa using hs
  have hcast : (↗unitaryDivisorCount : ℕ → ℂ) =
      ↗((σ 0 : ArithmeticFunction ℂ) * (μ : ArithmeticFunction ℂ).dilateSq) := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f : ArithmeticFunction ℂ))
      coe_unitaryDivisorCount_eq_sigma_zero_mul_dilateSq_moebius
    simp only [intCoe_mul, coe_coe, dilateSq_intCoe] at h
    ext n; simpa using congrArg (· n) h
  have hsig_coe : (↗(σ 0 : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗(σ 0) := by ext n; simp
  have hμ_coe : (↗(μ : ArithmeticFunction ℂ) : ℕ → ℂ) = ↗μ := by ext n; simp
  have h2s : 1 < (2 * s).re := by simp; linarith
  have hsig_sum : LSeriesSummable ↗(σ 0 : ArithmeticFunction ℂ) s := by
    rw [hsig_coe]; exact LSeriesSummable_sigma_iff.mpr hs0
  have hsq_sum : LSeriesSummable ↗((μ : ArithmeticFunction ℂ).dilateSq) s := by
    rw [LSeriesSummable_dilateSq_iff, hμ_coe, LSeriesSummable_moebius_iff]
    exact h2s
  rw [hcast, LSeries_mul' hsig_sum hsq_sum, hsig_coe, LSeries_dilateSq,
    hμ_coe, LSeries_moebius h2s, div_eq_mul_inv]
  have h := LSeries_sigma (k := 0) hs0
  simpa [sq] using congrArg (· * (riemannZeta (2 * s))⁻¹) h

/-- Explicit $2^{\omega(n)}$ formulation: $\sum_{n=1}^\infty 2^{\omega(n)} n^{-s}$ converges
absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_two_pow_card_primeFactors_iff {s : ℂ} :
    LSeriesSummable (fun n : ℕ ↦ ((2 ^ n.primeFactors.card : ℕ) : ℂ)) s ↔ 1 < s.re := by
  rw [← LSeriesSummable_unitaryDivisorCount_iff]
  exact LSeriesSummable_congr s fun {n} hn ↦ by rw [unitaryDivisorCount_of_ne_zero hn]

/-- Explicit $2^{\omega(n)}$ Dirichlet series identity: for $\mathrm{Re}(s) > 1$,
$\sum_{n=1}^\infty 2^{\omega(n)} n^{-s} = \zeta(s)^2 / \zeta(2s)$. -/
theorem LSeries_two_pow_card_primeFactors {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ ((2 ^ n.primeFactors.card : ℕ) : ℂ)) s =
      riemannZeta s ^ 2 / riemannZeta (2 * s) := by
  rw [← LSeries_unitaryDivisorCount hs]
  exact LSeries_congr (fun {n} hn ↦ by rw [unitaryDivisorCount_of_ne_zero hn]) s

/-- Euler product (`HasProd`) for the unitary divisor-count function $\tau^*$ on
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_unitaryDivisorCount_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)))
      (LSeries ↗unitaryDivisorCount s) := by
  rw [LSeries_unitaryDivisorCount hs, sq, mul_div_right_comm, ← LSeries_sqfree hs]
  exact ((LSeries_sqfree_eulerProduct_hasProd hs).mul
    (riemannZeta_eulerProduct_hasProd hs)).congr_fun fun _ ↦ by rw [div_eq_mul_inv]

/-- Euler product (`∏'`) for the unitary divisor-count function $\tau^*$ on
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_unitaryDivisorCount_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) =
      LSeries ↗unitaryDivisorCount s :=
  (LSeries_unitaryDivisorCount_eulerProduct_hasProd hs).tprod_eq

/-- Concrete evaluation at $s = 2$: $L(\tau^*, 2) = \zeta(2)^2 / \zeta(4) = 5 / 2$. -/
theorem LSeries_unitaryDivisorCount_two :
    LSeries ↗unitaryDivisorCount 2 = 5 / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_unitaryDivisorCount (by norm_num), show (2 : ℂ) * 2 = 4 by norm_num,
    riemannZeta_two, riemannZeta_four]
  field_simp
  ring

/-- Boundary divergence witness: $L(\tau^*, 1)$ does not converge absolutely. -/
theorem not_LSeriesSummable_unitaryDivisorCount_one :
    ¬ LSeriesSummable ↗unitaryDivisorCount 1 := by
  rw [LSeriesSummable_unitaryDivisorCount_iff]
  norm_num

end RamanujanAndUnitary

end PaperLib.ArithmeticFunction

/-! ### Analytic inversion of number-field ideal Dirichlet series and the ideal Möbius series -/

namespace PaperLib

open TauCeti NumberField
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-- If the ideal Dirichlet series of `PaperLib.IdealArithmeticFunction.inv f hf` converges
absolutely at `s`, then the regrouped
`LSeries (normCoeff K (PaperLib.IdealArithmeticFunction.inv f hf))` converges absolutely at `s`. -/
theorem LSeriesSummable_normCoeff_inv {f : IdealArithmeticFunction K} (hf : f 1 ≠ 0) {s : ℂ}
    (hinv : Summable (idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s)) :
    LSeriesSummable (normCoeff K (PaperLib.IdealArithmeticFunction.inv f hf)) s :=
  LSeriesSummable_normCoeff K hinv

/-- If both `idealTerm K f s` and `idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s` are
summable, then the product of the regrouped Dirichlet series `LSeries (normCoeff K f) s` and
`LSeries (normCoeff K (PaperLib.IdealArithmeticFunction.inv f hf)) s` equals `1`. -/
theorem LSeries_normCoeff_mul_LSeries_normCoeff_inv {f : IdealArithmeticFunction K} (hf : f 1 ≠ 0)
    {s : ℂ} (h : Summable (idealTerm K f s))
    (hinv : Summable (idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s)) :
    LSeries (normCoeff K f) s *
      LSeries (normCoeff K (PaperLib.IdealArithmeticFunction.inv f hf)) s = 1 := by
  rw [← _root_.ArithmeticFunction.LSeries_mul' (LSeriesSummable_normCoeff K h)
    (LSeriesSummable_normCoeff K hinv), normCoeff_mul_inv_self K f hf,
    _root_.ArithmeticFunction.one_eq_delta, LSeries_delta, Pi.one_apply]

/-- **Analytic Inversion of Number-Field Ideal Dirichlet Series**: if both
`∑' I, idealTerm K f s I` and
`∑' I, idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s I` converge absolutely, their
product is `1`. -/
theorem tsum_idealTerm_mul_tsum_idealTerm_inv {f : IdealArithmeticFunction K} (hf : f 1 ≠ 0)
    {s : ℂ} (h : Summable (idealTerm K f s))
    (hinv : Summable (idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s)) :
    (∑' I, idealTerm K f s I) *
      (∑' I, idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s I) = 1 := by
  rw [← LSeries_normCoeff K h, ← LSeries_normCoeff K hinv,
    LSeries_normCoeff_mul_LSeries_normCoeff_inv K hf h hinv]

/-- Nonvanishing of an ideal Dirichlet series wherever both `f` and its ideal Dirichlet inverse
`PaperLib.IdealArithmeticFunction.inv f hf` converge absolutely. -/
theorem tsum_idealTerm_ne_zero_of_summable_inv {f : IdealArithmeticFunction K} (hf : f 1 ≠ 0)
    {s : ℂ} (h : Summable (idealTerm K f s))
    (hinv : Summable (idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s)) :
    ∑' I, idealTerm K f s I ≠ 0 :=
  left_ne_zero_of_mul_eq_one (tsum_idealTerm_mul_tsum_idealTerm_inv K hf h hinv)

/-- Reciprocal formula for the ideal Dirichlet series of
`PaperLib.IdealArithmeticFunction.inv f hf` wherever both `f` and
`PaperLib.IdealArithmeticFunction.inv f hf` converge absolutely. -/
theorem tsum_idealTerm_inv {f : IdealArithmeticFunction K} (hf : f 1 ≠ 0) {s : ℂ}
    (h : Summable (idealTerm K f s))
    (hinv : Summable (idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s)) :
    ∑' I, idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s I =
      (∑' I, idealTerm K f s I)⁻¹ :=
  eq_inv_of_mul_eq_one_right (tsum_idealTerm_mul_tsum_idealTerm_inv K hf h hinv)

/-- Reciprocal formula for the regrouped `LSeries` of `PaperLib.IdealArithmeticFunction.inv f hf`
wherever both `f` and `PaperLib.IdealArithmeticFunction.inv f hf` have summable ideal Dirichlet
series. -/
theorem LSeries_normCoeff_inv {f : IdealArithmeticFunction K} (hf : f 1 ≠ 0) {s : ℂ}
    (h : Summable (idealTerm K f s))
    (hinv : Summable (idealTerm K (PaperLib.IdealArithmeticFunction.inv f hf) s)) :
    LSeries (normCoeff K (PaperLib.IdealArithmeticFunction.inv f hf)) s =
      (LSeries (normCoeff K f) s)⁻¹ :=
  eq_inv_of_mul_eq_one_right (LSeries_normCoeff_mul_LSeries_normCoeff_inv K hf h hinv)

/-- Every value of the ideal Möbius function `TauCeti.IdealArithmeticFunction.moebius` has norm at
most `1`. -/
theorem norm_moebius_le_one (I : (Ideal (𝓞 K))⁰) :
    ‖(TauCeti.IdealArithmeticFunction.moebius : IdealArithmeticFunction K) I‖ ≤ 1 := by
  by_cases hsq : Squarefree (I : Ideal (𝓞 K))
  · rw [TauCeti.IdealArithmeticFunction.moebius_apply_of_squarefree hsq, norm_pow, norm_neg,
      norm_one, one_pow]
  · rw [TauCeti.IdealArithmeticFunction.moebius_of_not_squarefree hsq, norm_zero]
    exact zero_le_one

/-- For every number field $K$ and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the ideal
Möbius Dirichlet series $\sum_{\mathfrak{a}} \mu_K(\mathfrak{a}) N(\mathfrak{a})^{-s}$ converges
absolutely. -/
theorem summable_idealTerm_moebius {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm K TauCeti.IdealArithmeticFunction.moebius s) :=
  summable_idealTerm_of_bounded_of_one_lt_re (norm_moebius_le_one K) hs

/-- For every number field $K$ and $\mathrm{Re}(s) > 1$, the norm-regrouped ideal Möbius `LSeries`
converges absolutely. -/
theorem LSeriesSummable_normCoeff_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff K TauCeti.IdealArithmeticFunction.moebius) s :=
  LSeriesSummable_normCoeff K (summable_idealTerm_moebius K hs)

/-- Product identity $\zeta_K(s) \cdot L(a_{\mu_K}, s) = 1$ on $\mathrm{Re}(s) > 1$. -/
theorem dedekindZeta_mul_LSeries_normCoeff_moebius {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * LSeries (normCoeff K TauCeti.IdealArithmeticFunction.moebius) s = 1 := by
  have h1 : Summable (idealTerm K (1 : IdealArithmeticFunction K) s) :=
    summable_idealTerm_one_iff.mpr hs
  have hμ : Summable
      (idealTerm K (PaperLib.IdealArithmeticFunction.inv (1 : IdealArithmeticFunction K)
        one_ne_zero) s) := by
    rw [PaperLib.IdealArithmeticFunction.inv_one_eq_moebius]
    exact summable_idealTerm_moebius K hs
  rw [dedekindZeta_eq_LSeries_normCoeff_one K s,
    ← PaperLib.IdealArithmeticFunction.inv_one_eq_moebius (K := K)]
  exact LSeries_normCoeff_mul_LSeries_normCoeff_inv K one_ne_zero h1 hμ

/-- Product identity $\zeta_K(s) \cdot \sum_{\mathfrak{a}} \mu_K(\mathfrak{a}) N(\mathfrak{a})^{-s}
= 1$ on $\mathrm{Re}(s) > 1$, giving an independent convolution-inverse proof that
`dedekindZeta K s ≠ 0`. -/
theorem dedekindZeta_mul_tsum_idealTerm_moebius {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * ∑' I, idealTerm K TauCeti.IdealArithmeticFunction.moebius s I = 1 := by
  rw [← LSeries_normCoeff K (summable_idealTerm_moebius K hs)]
  exact dedekindZeta_mul_LSeries_normCoeff_moebius K hs

/-- For $\mathrm{Re}(s) > 1$, the norm-regrouped ideal Möbius Dirichlet series equals
`1 / dedekindZeta K s`. -/
theorem LSeries_normCoeff_moebius {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K TauCeti.IdealArithmeticFunction.moebius) s = (dedekindZeta K s)⁻¹ :=
  eq_inv_of_mul_eq_one_right (dedekindZeta_mul_LSeries_normCoeff_moebius K hs)

/-- **Ideal Möbius Reciprocal Dedekind Zeta Identity**: for every number field $K$ and every
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$,
$\sum_{\mathfrak{a} \in (\mathrm{Ideal}(\mathcal{O}_K))^0}
  \frac{\mu_K(\mathfrak{a})}{N(\mathfrak{a})^s} = \frac{1}{\zeta_K(s)}.$ -/
theorem tsum_idealTerm_moebius {s : ℂ} (hs : 1 < s.re) :
    ∑' I, idealTerm K TauCeti.IdealArithmeticFunction.moebius s I = (dedekindZeta K s)⁻¹ :=
  eq_inv_of_mul_eq_one_right (dedekindZeta_mul_tsum_idealTerm_moebius K hs)

private lemma dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, ← LSeries_one_eq_riemannZeta hs]
  exact LSeries_congr (fun {n} _ ↦ by simp) s

/-- Concrete number-field evaluation over $K = \mathbb{Q}$ at $s = 2$:
$\sum_{\mathfrak{a}} \mu_{\mathbb{Q}}(\mathfrak{a}) N(\mathfrak{a})^{-2} = 6 / \pi^2$. -/
theorem tsum_idealTerm_moebius_rat_two :
    ∑' I, idealTerm ℚ TauCeti.IdealArithmeticFunction.moebius 2 I = 6 / (Real.pi : ℂ) ^ 2 := by
  rw [tsum_idealTerm_moebius ℚ (by norm_num), dedekindZeta_rat_eq_riemannZeta (by norm_num),
    riemannZeta_two, inv_div]

/-- Boundary non-summability witness over $K = \mathbb{Q}$ at $s = 1$: the ideal Möbius Dirichlet
series does not converge absolutely at $s = 1$. -/
theorem not_summable_idealTerm_moebius_rat_one :
    ¬ Summable (idealTerm ℚ TauCeti.IdealArithmeticFunction.moebius 1) := by
  intro h
  have hnorm := LSeriesSummable_normCoeff ℚ h
  have hcongr : ∀ n ≠ 0,
      normCoeff ℚ TauCeti.IdealArithmeticFunction.moebius n =
        (_root_.ArithmeticFunction.moebius n : ℂ) := by
    intro n _
    have hmul := normCoeff_mul_inv_self ℚ (1 : IdealArithmeticFunction ℚ) one_ne_zero
    rw [PaperLib.IdealArithmeticFunction.inv_one_eq_moebius] at hmul
    have hzeta : normCoeff ℚ (1 : IdealArithmeticFunction ℚ) =
        (_root_.ArithmeticFunction.zeta : _root_.ArithmeticFunction ℂ) := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [normCoeff_one_rat_apply (Nat.pos_of_ne_zero hm), _root_.ArithmeticFunction.natCoe_apply,
          _root_.ArithmeticFunction.zeta_apply_ne hm, Nat.cast_one]
    rw [hzeta] at hmul
    have huniq : normCoeff ℚ TauCeti.IdealArithmeticFunction.moebius =
        (_root_.ArithmeticFunction.moebius : _root_.ArithmeticFunction ℂ) := by
      calc normCoeff ℚ TauCeti.IdealArithmeticFunction.moebius
          = normCoeff ℚ TauCeti.IdealArithmeticFunction.moebius *
              ((_root_.ArithmeticFunction.zeta : _root_.ArithmeticFunction ℂ) *
                (_root_.ArithmeticFunction.moebius : _root_.ArithmeticFunction ℂ)) := by
            rw [_root_.ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
        _ = (normCoeff ℚ TauCeti.IdealArithmeticFunction.moebius *
              (_root_.ArithmeticFunction.zeta : _root_.ArithmeticFunction ℂ)) *
              (_root_.ArithmeticFunction.moebius : _root_.ArithmeticFunction ℂ) :=
            (mul_assoc _ _ _).symm
        _ = (_root_.ArithmeticFunction.moebius : _root_.ArithmeticFunction ℂ) := by
            rw [mul_comm _ (_root_.ArithmeticFunction.zeta : _root_.ArithmeticFunction ℂ), hmul,
              one_mul]
    exact congrArg (· n) huniq
  have hμ1 : LSeriesSummable (fun n ↦ (_root_.ArithmeticFunction.moebius n : ℂ)) 1 :=
    (LSeriesSummable_congr 1 fun {n} hn ↦ hcongr n hn).mp hnorm
  exact _root_.ArithmeticFunction.not_LSeriesSummable_moebius_at_one hμ1

end PaperLib
