module

public import Mathlib.Analysis.Complex.Polynomial.Basic

import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hurwitz Stability, Routh--Hurwitz Criteria, and Univariate Slope Bounds

This module defines univariate Hurwitz stability `PaperLib.Polynomial.IsHurwitz` for polynomials
`p : 𝕜[X]` over an arbitrary commutative `ℂ`-algebra `𝕜` (meaning `p ≠ 0` and every root of
`p.map (algebraMap 𝕜 ℂ)` lies in the open left half-plane `{z : ℂ | z.re < 0}`), establishes
scaling, multiplicative, and Gauss--Lucas derivative closure, proves strict coefficient positivity
for real Hurwitz polynomials, proves the classical Routh--Hurwitz coefficient criteria in degrees
$1$ through $4$, and proves Gurvits's univariate real-rooted derivative-to-slope inequality and its
sharp equality characterization (`PaperLib.Polynomial.posRaySlopeInf`).

## Main definitions

- `PaperLib.Polynomial.IsHurwitz`: Hurwitz stability for `p : 𝕜[X]` over a `ℂ`-algebra `𝕜`.
- `PaperLib.Polynomial.posRaySlopeInf`: infimum $\inf_{t > 0} Q(t) / t$ along the positive real
  ray.

## Main results

- `PaperLib.Polynomial.isHurwitz_iff`, `PaperLib.Polynomial.isHurwitz_iff_forall_eval_ne_zero`,
  `PaperLib.Polynomial.isHurwitz_complex_iff`, `PaperLib.Polynomial.isHurwitz_map_complex_iff`,
  `PaperLib.Polynomial.isHurwitz_iff_roots_re_neg`: characterizations of Hurwitz stability.
- `PaperLib.Polynomial.isHurwitz_C`, `PaperLib.Polynomial.isHurwitz_C_mul`,
  `PaperLib.Polynomial.IsHurwitz.mul`, `PaperLib.Polynomial.isHurwitz_mul_iff`,
  `PaperLib.Polynomial.IsHurwitz.pow`: algebraic closure properties.
- `PaperLib.Polynomial.IsHurwitz.derivative`,
  `PaperLib.Polynomial.IsHurwitz.derivative_eq_zero_or_isHurwitz`,
  `PaperLib.Polynomial.IsHurwitz.coeff_pos`, `PaperLib.Polynomial.IsHurwitz.coeff_pos_of_map_real`:
  Gauss--Lucas derivative closure and strict coefficient positivity of real Hurwitz polynomials.
- `PaperLib.Polynomial.isHurwitz_X_add_C_iff`, `PaperLib.Polynomial.isHurwitz_linear_iff`,
  `PaperLib.Polynomial.isHurwitz_quadratic_iff`, `PaperLib.Polynomial.isHurwitz_cubic_iff`,
  `PaperLib.Polynomial.isHurwitz_quartic_iff`: classical Routh--Hurwitz stability criteria in
  degrees $1$, $2$, $3$, and $4$.
- `PaperLib.Polynomial.coeff_one_ge_pow_mul_posRaySlopeInf`,
  `PaperLib.Polynomial.coeff_one_eq_pow_mul_posRaySlopeInf_iff`,
  `PaperLib.Polynomial.coeff_one_eq_pow_mul_posRaySlopeInf_iff_of_pos`: Gurvits's univariate
  real-rooted derivative-to-slope inequality and equality characterization.

## References

- A. Hurwitz, *Ueber die Bedingungen, unter welchen eine Gleichung nur Wurzeln mit negativen
  reellen Theilen besitzt*, Math. Ann. **46** (1895), 273–284.
- M. Marden, *Geometry of Polynomials*, Math. Surveys **3**, Amer. Math. Soc., 1949.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford Univ. Press, 2002.
- L. Gurvits, *Hyperbolic polynomials approach to Van der Waerden/Schrijver-Valiant like
  conjectures*, Proc. 38th ACM Symp. Theory Comput. (STOC), 2006, 417–426.
- D. G. Wagner, *Multivariate stable polynomials: theory and applications*, Bull. Amer. Math. Soc.
  **48** (2011), 53–84.
* Alessia Andò, Simone De Reggi, Francesca Scarabel, Rossana Vermiglio, Jianhong Wu,
  *Behavior-induced oscillations in epidemic outbreaks with distributed memory: beyond the
  linear chain trick using numerical methods*, arXiv:2511.21199 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Finset Topology
open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Hurwitz Stability Definition and Multiplicative Properties -/

/-- A univariate polynomial `p : 𝕜[X]` over a `ℂ`-algebra `𝕜` is *Hurwitz stable* if it is
nonzero and every root of its complexification `p.map (algebraMap 𝕜 ℂ)` has strictly negative
real part. -/
@[expose] def IsHurwitz {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] (p : 𝕜[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap 𝕜 ℂ)).IsRoot z → z.re < 0

/-- Unfolding identity for `PaperLib.Polynomial.IsHurwitz`. -/
theorem isHurwitz_def {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] (p : 𝕜[X]) :
    IsHurwitz p = (p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap 𝕜 ℂ)).IsRoot z → z.re < 0) :=
  rfl

/-- Characterization of `PaperLib.Polynomial.IsHurwitz` via nonvanishing and strict negativity of
the real parts of all complex roots. -/
@[grind =]
lemma isHurwitz_iff {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] (p : 𝕜[X]) :
    IsHurwitz p ↔ p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap 𝕜 ℂ)).IsRoot z → z.re < 0 :=
  Iff.rfl

/-- A polynomial `p : 𝕜[X]` is Hurwitz stable if and only if its complexification
`p.map (algebraMap 𝕜 ℂ)` is nonvanishing on `{z : ℂ | 0 ≤ z.re}`. -/
theorem isHurwitz_iff_forall_eval_ne_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] {p : 𝕜[X]} :
    IsHurwitz p ↔ ∀ z : ℂ, 0 ≤ z.re → (p.map (algebraMap 𝕜 ℂ)).eval z ≠ 0 := by
  constructor
  · rintro ⟨-, hroots⟩ z hz hev
    exact not_lt_of_ge hz (hroots z (IsRoot.def.mpr hev))
  · intro h
    refine ⟨fun h0 ↦ h 0 (by simp) (by simp [h0]), fun z hz ↦ ?_⟩
    by_contra hge
    exact h z (not_lt.mp hge) hz.eq_zero

/-- Over `ℂ`, a polynomial `p : Polynomial ℂ` is Hurwitz stable if and only if `p.eval z ≠ 0`
for every `z : ℂ` with `0 ≤ z.re`. -/
theorem isHurwitz_complex_iff {p : Polynomial ℂ} :
    IsHurwitz p ↔ ∀ z : ℂ, 0 ≤ z.re → p.eval z ≠ 0 := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, _root_.Polynomial.map_id] using
    (isHurwitz_iff_forall_eval_ne_zero (𝕜 := ℂ) (p := p))

/-- A real polynomial `p : Polynomial ℝ` has Hurwitz complexification `p.map (algebraMap ℝ ℂ)` if
and only if `p` itself is Hurwitz stable. -/
theorem isHurwitz_map_complex_iff {p : Polynomial ℝ} :
    IsHurwitz (p.map (algebraMap ℝ ℂ)) ↔ IsHurwitz p := by
  rw [isHurwitz_complex_iff, isHurwitz_iff_forall_eval_ne_zero]

/-- Every Hurwitz stable polynomial is nonzero. -/
theorem IsHurwitz.ne_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] {p : 𝕜[X]}
    (hp : IsHurwitz p) : p ≠ 0 :=
  hp.1

/-- A Hurwitz stable polynomial evaluates via `aeval` to a nonzero complex number everywhere on
the closed right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
theorem IsHurwitz.aeval_ne_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 ℂ] {p : 𝕜[X]}
    (hp : IsHurwitz p) {z : ℂ} (hz : 0 ≤ z.re) : aeval z p ≠ 0 := by
  rw [aeval_def, ← eval_map]
  exact isHurwitz_iff_forall_eval_ne_zero.mp hp z hz

/-- A complex Hurwitz polynomial is nonvanishing at every complex number with nonnegative real
part. -/
theorem IsHurwitz.eval_ne_zero {p : Polynomial ℂ} (hp : IsHurwitz p) {z : ℂ}
    (hz : 0 ≤ z.re) : p.eval z ≠ 0 :=
  isHurwitz_complex_iff.mp hp z hz

/-- Every root of a complex Hurwitz polynomial has strictly negative real part. -/
theorem IsHurwitz.re_lt_zero_of_mem_roots {p : Polynomial ℂ} (hp : IsHurwitz p) {r : ℂ}
    (hr : r ∈ p.roots) : r.re < 0 := by
  by_contra hge
  exact hp.eval_ne_zero (not_lt.mp hge) (isRoot_of_mem_roots hr)

/-- A complex polynomial is Hurwitz if and only if it is nonzero and all of its complex roots have
strictly negative real part. -/
theorem isHurwitz_iff_roots_re_neg {p : Polynomial ℂ} :
    IsHurwitz p ↔ p ≠ 0 ∧ ∀ r ∈ p.roots, r.re < 0 := by
  refine ⟨fun hp ↦ ⟨hp.ne_zero, fun r hr ↦ hp.re_lt_zero_of_mem_roots hr⟩, ?_⟩
  rintro ⟨hp0, hroots⟩
  rw [isHurwitz_complex_iff]
  intro z hz heval
  exact not_lt_of_ge hz (hroots z ((mem_roots hp0).mpr heval))

/-- Nonzero constant polynomials over a field `𝕜` with `[Algebra 𝕜 ℂ]` are Hurwitz stable. -/
lemma isHurwitz_C {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 ℂ] {a : 𝕜} (ha : a ≠ 0) :
    IsHurwitz (C a) := by
  rw [isHurwitz_iff_forall_eval_ne_zero]
  intro z _
  rw [map_C, eval_C]
  exact (map_ne_zero_iff (algebraMap 𝕜 ℂ) (RingHom.injective _)).mpr ha

/-- Scaling a polynomial over a field `𝕜` with `[Algebra 𝕜 ℂ]` by a nonzero constant preserves
Hurwitz stability. -/
lemma isHurwitz_C_mul {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 ℂ] {a : 𝕜} (ha : a ≠ 0) {p : 𝕜[X]} :
    IsHurwitz (C a * p) ↔ IsHurwitz p := by
  have haC : algebraMap 𝕜 ℂ a ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝕜 ℂ) (RingHom.injective _)).mpr ha
  rw [isHurwitz_iff_forall_eval_ne_zero, isHurwitz_iff_forall_eval_ne_zero]
  refine forall₂_congr fun z _ ↦ ?_
  rw [_root_.Polynomial.map_mul, map_C, eval_mul, eval_C, mul_ne_zero_iff, and_iff_right haC]

/-- The product of two Hurwitz stable polynomials is Hurwitz stable. -/
theorem IsHurwitz.mul {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜] [Algebra 𝕜 ℂ] {p q : 𝕜[X]}
    (hp : IsHurwitz p) (hq : IsHurwitz q) : IsHurwitz (p * q) := by
  refine ⟨mul_ne_zero hp.1 hq.1, fun z hz ↦ ?_⟩
  rw [IsRoot.def, _root_.Polynomial.map_mul, eval_mul, mul_eq_zero] at hz
  rcases hz with hzp | hzq
  · exact hp.2 z (IsRoot.def.mpr hzp)
  · exact hq.2 z (IsRoot.def.mpr hzq)

/-- A product of two polynomials is Hurwitz stable if and only if both factors are Hurwitz
stable. -/
lemma isHurwitz_mul_iff {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜] [Algebra 𝕜 ℂ] {p q : 𝕜[X]} :
    IsHurwitz (p * q) ↔ IsHurwitz p ∧ IsHurwitz q := by
  constructor
  · rintro ⟨hpq, hroots⟩
    refine ⟨⟨left_ne_zero_of_mul hpq, fun z hz ↦ hroots z ?_⟩,
      ⟨right_ne_zero_of_mul hpq, fun z hz ↦ hroots z ?_⟩⟩
    · rw [IsRoot.def, _root_.Polynomial.map_mul, eval_mul, hz.eq_zero, zero_mul]
    · rw [IsRoot.def, _root_.Polynomial.map_mul, eval_mul, hz.eq_zero, mul_zero]
  · exact fun h ↦ h.1.mul h.2

/-- Any natural power `p ^ n` of a Hurwitz stable polynomial `p` is Hurwitz stable. -/
theorem IsHurwitz.pow {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜] [Algebra 𝕜 ℂ] {p : 𝕜[X]}
    (hp : IsHurwitz p) (n : ℕ) : IsHurwitz (p ^ n) := by
  refine ⟨pow_ne_zero n hp.1, fun z hz ↦ ?_⟩
  rw [IsRoot.def, _root_.Polynomial.map_pow, eval_pow] at hz
  exact hp.2 z (IsRoot.def.mpr (by by_contra h; exact pow_ne_zero n h hz))

/-! ### Gauss--Lucas Closure and Positivity of Real Hurwitz Polynomials -/

private lemma inv_re_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  have hns : 0 < Complex.normSq w := by
    rw [Complex.normSq_pos]
    intro h0
    simp [h0] at hw
  rw [Complex.inv_re]
  exact div_pos hw hns

private lemma multiset_sum_re_pos {s : Multiset ℂ} (hs : s ≠ 0) (hpos : ∀ w ∈ s, 0 < w.re) :
    0 < s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have ha : 0 < a.re := hpos a (Multiset.mem_cons_self a t)
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using ha
    · exact add_pos ha (ih ht fun w hw ↦ hpos w (Multiset.mem_cons_of_mem hw))

/-- **Gauss--Lucas closure for Hurwitz polynomials**: the derivative of a nonconstant Hurwitz
stable polynomial is Hurwitz stable. -/
theorem IsHurwitz.derivative {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Algebra 𝕜 ℂ] {p : 𝕜[X]}
    (hp : IsHurwitz p) (hdeg : 1 ≤ p.natDegree) : IsHurwitz p.derivative := by
  have hne : p.derivative ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : 𝕜[X] ↦ f.coeff (p.natDegree - 1)) h0
    rw [coeff_derivative, coeff_zero, Nat.sub_add_cancel hdeg,
      show ((p.natDegree - 1 : ℕ) + 1 : 𝕜) = (p.natDegree : 𝕜) by
        exact_mod_cast Nat.sub_add_cancel hdeg, mul_comm] at hc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (leadingCoeff_ne_zero.mpr hp.1) hc
  refine ⟨hne, fun μ hμ ↦ ?_⟩
  by_contra hge
  have hμ_re : 0 ≤ μ.re := not_lt.mp hge
  set q : Polynomial ℂ := p.map (algebraMap 𝕜 ℂ)
  have hq : IsHurwitz q := by
    rw [isHurwitz_complex_iff]
    exact isHurwitz_iff_forall_eval_ne_zero.mp hp
  have hqμ : q.eval μ ≠ 0 := hq.eval_ne_zero hμ_re
  have hqdμ : q.derivative.eval μ = 0 := by
    rw [derivative_map]
    exact hμ.eq_zero
  have hlog := eval_derivative_div_eval_eq_sum_roots (p := q) hqμ
  rw [hqdμ, zero_div] at hlog
  have hq_deg : q.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective (algebraMap 𝕜 ℂ)) p
  have hcard : q.roots.card = q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne_roots : (q.roots.map fun r ↦ (μ - r)⁻¹) ≠ 0 := by
    rw [Ne, Multiset.map_eq_zero, ← Multiset.card_eq_zero, hcard, hq_deg]
    omega
  have hpos : 0 < ((q.roots.map fun r ↦ (μ - r)⁻¹).sum).re := by
    refine multiset_sum_re_pos hne_roots ?_
    intro w hw
    rcases Multiset.mem_map.mp hw with ⟨r, hr, rfl⟩
    have hr_neg : r.re < 0 := hq.re_lt_zero_of_mem_roots hr
    exact inv_re_pos_of_re_pos (by simp [Complex.sub_re]; linarith)
  rw [← hlog, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For any Hurwitz stable polynomial `p`, either `p.derivative = 0` (when `p` is constant) or
`p.derivative` is Hurwitz stable. -/
theorem IsHurwitz.derivative_eq_zero_or_isHurwitz {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Algebra 𝕜 ℂ]
    {p : 𝕜[X]} (hp : IsHurwitz p) : p.derivative = 0 ∨ IsHurwitz p.derivative := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · exact Or.inl (derivative_of_natDegree_zero h0)
  · exact Or.inr (hp.derivative hpos)

private lemma coeff_mul_pos_upto {p q : Polynomial ℝ} {dp dq : ℕ}
    (hp_deg : p.natDegree ≤ dp) (hq_deg : q.natDegree ≤ dq)
    (hp : ∀ i ≤ dp, 0 < p.coeff i) (hq : ∀ j ≤ dq, 0 < q.coeff j) :
    ∀ k ≤ dp + dq, 0 < (p * q).coeff k := by
  intro k hk
  rw [coeff_mul]
  obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ : ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ dp ∧ j₀ ≤ dq :=
    ⟨min k dp, k - min k dp, Nat.add_sub_of_le (min_le_left k dp), min_le_right k dp, by omega⟩
  have hmem : (i₀, j₀) ∈ antidiagonal k := mem_antidiagonal.mpr hij
  refine sum_pos' (fun x _ ↦ ?_) ⟨(i₀, j₀), hmem, mul_pos (hp i₀ hi₀) (hq j₀ hj₀)⟩
  by_cases hx1 : x.1 ≤ dp
  · by_cases hx2 : x.2 ≤ dq
    · exact mul_nonneg (hp x.1 hx1).le (hq x.2 hx2).le
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (not_le.mp hx2)), mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg (not_le.mp hx1)), zero_mul]

private lemma quad_factor_monic_and_natDegree (b c : ℝ) :
    (X ^ 2 + C b * X + C c : Polynomial ℝ).natDegree = 2 ∧
      (X ^ 2 + C b * X + C c : Polynomial ℝ).Monic := by
  set f : Polynomial ℝ := X ^ 2 + C b * X + C c
  have hc2 : f.coeff 2 = 1 := by simp [f, sq]
  have hdeg : f.natDegree = 2 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (hc2.symm ▸ one_ne_zero))
    intro m hm
    rcases m with _ | _ | _ | m
    · omega
    · omega
    · omega
    · simp [f, sq, coeff_X]
  exact ⟨hdeg, by rw [Monic, leadingCoeff, hdeg, hc2]⟩

private lemma real_dvd_of_complex_nonreal_root {p : Polynomial ℝ} {ζ : ℂ}
    (hroot : (p.map (algebraMap ℝ ℂ)).IsRoot ζ) (him : ζ.im ≠ 0) :
    (X ^ 2 + C (-2 * ζ.re) * X + C (Complex.normSq ζ)) ∣ p := by
  set f : Polynomial ℝ := X ^ 2 + C (-2 * ζ.re) * X + C (Complex.normSq ζ)
  have hf_monic : f.Monic := (quad_factor_monic_and_natDegree _ _).2
  have hf_map : f.map (algebraMap ℝ ℂ) = (X - C ζ) * (X - C (starRingEnd ℂ ζ)) := by
    ext k
    rcases k with _ | _ | _ | k
    · simp only [f, sq, coeff_add, coeff_C_mul, coeff_X, coeff_C, mul_add,
        add_mul, sub_eq_add_neg, _root_.Polynomial.coeff_map]
      exact Complex.ext (by simp [Complex.normSq_apply]) (by simp; ring)
    · simp only [f, sq, coeff_add, coeff_C_mul, coeff_X, coeff_C, mul_add,
        add_mul, sub_eq_add_neg, _root_.Polynomial.coeff_map]
      exact Complex.ext (by simp; ring) (by simp)
    · simp [f, sq, mul_add, add_mul, sub_eq_add_neg]
    · simp [f, sq, mul_add, add_mul, sub_eq_add_neg, coeff_X]
  have hconj_root : (p.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ ζ) := by
    rw [IsRoot.def, eval_map, ← aeval_def]
    have hev : aeval (starRingEnd ℂ ζ) p = starRingEnd ℂ (aeval ζ p) := by
      simpa using aeval_algHom_apply Complex.conjAe.toAlgHom ζ p
    rw [hev]
    have h0 : aeval ζ p = 0 := by rwa [aeval_def, ← eval_map]
    simp [h0]
  have hne : ζ ≠ starRingEnd ℂ ζ := fun heq ↦
    him (by have := congrArg Complex.im heq; simp at this; linarith)
  have hcop : IsCoprime (X - C ζ) (X - C (starRingEnd ℂ ζ)) :=
    _root_.Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  have hdvd_C : f.map (algebraMap ℝ ℂ) ∣ p.map (algebraMap ℝ ℂ) := by
    rw [hf_map]
    exact hcop.mul_dvd (dvd_iff_isRoot.mpr hroot) (dvd_iff_isRoot.mpr hconj_root)
  rw [← modByMonic_eq_zero_iff_dvd hf_monic]
  have hmap_mod : (p %ₘ f).map (algebraMap ℝ ℂ) = 0 := by
    rw [_root_.Polynomial.map_modByMonic _ hf_monic]
    exact (modByMonic_eq_zero_iff_dvd (hf_monic.map (algebraMap ℝ ℂ))).mpr hdvd_C
  exact _root_.Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa using hmap_mod)

private lemma real_hurwitz_step {n : ℕ} (hn_pos : 0 < n)
    (ih : ∀ m < n, ∀ q : Polynomial ℝ, q.natDegree = m →
      IsHurwitz q → 0 < q.coeff m → ∀ k ≤ m, 0 < q.coeff k)
    {q : Polynomial ℝ} (hdeg : q.natDegree = n)
    (hq : IsHurwitz q) (hq_lead : 0 < q.coeff n) :
    ∀ k ≤ n, 0 < q.coeff k := by
  intro k hk
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_lead
  have hcard : (q.map (algebraMap ℝ ℂ)).roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
  obtain ⟨ζ, hζ_mem⟩ : ∃ ζ, ζ ∈ (q.map (algebraMap ℝ ℂ)).roots :=
    Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hζ_root : (q.map (algebraMap ℝ ℂ)).IsRoot ζ := isRoot_of_mem_roots hζ_mem
  have hζ_re : ζ.re < 0 := hq.2 ζ hζ_root
  by_cases him : ζ.im = 0
  · have hζ_eq : ζ = algebraMap ℝ ℂ ζ.re := Complex.ext (by simp) (by simp [him])
    have hreal_root : q.IsRoot ζ.re := by
      rw [hζ_eq, IsRoot.def, eval_map_algebraMap, aeval_algebraMap_apply] at hζ_root
      exact Complex.ofReal_eq_zero.mp hζ_root
    obtain ⟨r, hr_eq⟩ := dvd_iff_isRoot.mpr hreal_root
    set a : ℝ := -ζ.re
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hfac : q = (X + C a) * r := by simpa [a, sub_eq_add_neg] using hr_eq
    have hr0 : r ≠ 0 := fun h0 ↦ hq0 (by simp [hfac, h0])
    have hlin_deg : (X + C a : Polynomial ℝ).natDegree = 1 := natDegree_X_add_C a
    have hr_deg : r.natDegree = n - 1 := by
      have := natDegree_mul (monic_X_add_C a).ne_zero hr0
      rw [← hfac, hdeg, hlin_deg] at this; omega
    have hr_hur : IsHurwitz r := (isHurwitz_mul_iff.mp (hfac ▸ hq)).2
    have hr_lead : 0 < r.coeff (n - 1) := by
      have hlc : q.leadingCoeff = r.leadingCoeff := by
        rw [hfac, leadingCoeff_mul, (monic_X_add_C a).leadingCoeff, one_mul]
      rw [leadingCoeff, hdeg, leadingCoeff, hr_deg] at hlc
      linarith
    have hr_pos := ih (n - 1) (by omega) r hr_deg hr_hur hr_lead
    have hlin_pos : ∀ i ≤ 1, 0 < (X + C a : Polynomial ℝ).coeff i := fun i hi ↦ by
      interval_cases i <;> simp [ha_pos]
    rw [hfac]
    exact coeff_mul_pos_upto hlin_deg.le hr_deg.le hlin_pos hr_pos k (by omega)
  · obtain ⟨r, hfac⟩ := real_dvd_of_complex_nonreal_root hζ_root him
    set f : Polynomial ℝ := X ^ 2 + C (-2 * ζ.re) * X + C (Complex.normSq ζ)
    obtain ⟨hf_deg, hf_monic⟩ := quad_factor_monic_and_natDegree (-2 * ζ.re) (Complex.normSq ζ)
    have hr0 : r ≠ 0 := fun h0 ↦ hq0 (by simp [hfac, h0])
    have hn2 : 2 ≤ n := by
      have := natDegree_mul hf_monic.ne_zero hr0
      rw [← hfac, hdeg, hf_deg] at this; omega
    have hr_deg : r.natDegree = n - 2 := by
      have := natDegree_mul hf_monic.ne_zero hr0
      rw [← hfac, hdeg, hf_deg] at this; omega
    have hr_hur : IsHurwitz r := (isHurwitz_mul_iff.mp (hfac ▸ hq)).2
    have hr_lead : 0 < r.coeff (n - 2) := by
      have hlc : q.leadingCoeff = r.leadingCoeff := by
        rw [hfac, leadingCoeff_mul, hf_monic.leadingCoeff, one_mul]
      rw [leadingCoeff, hdeg, leadingCoeff, hr_deg] at hlc
      linarith
    have hr_pos := ih (n - 2) (by omega) r hr_deg hr_hur hr_lead
    have hf_pos : ∀ i ≤ 2, 0 < f.coeff i := by
      intro i hi
      have hns : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr fun h0 ↦ him (by simp [h0])
      interval_cases i
      · simp [f, sq, hns]
      · simp [f, sq]; linarith
      · simp [f, sq]
    rw [hfac]
    exact coeff_mul_pos_upto hf_deg.le hr_deg.le hf_pos hr_pos k (by omega)

/-- Every real Hurwitz stable polynomial of degree `n` with positive leading coefficient has
strictly positive coefficients in all degrees `0 ≤ k ≤ n`. -/
theorem IsHurwitz.coeff_pos {p : Polynomial ℝ} (hp : IsHurwitz p)
    (hlead : 0 < p.coeff p.natDegree) : ∀ k ≤ p.natDegree, 0 < p.coeff k := by
  suffices ∀ n : ℕ, ∀ q : Polynomial ℝ, q.natDegree = n →
      IsHurwitz q → 0 < q.coeff n → ∀ k ≤ n, 0 < q.coeff k from
    this p.natDegree p rfl hp hlead
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hdeg hq hq_lead k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact hq_lead
    · exact real_hurwitz_step hn_pos ih hdeg hq hq_lead k hk

/-- Every real polynomial of degree `n` with positive leading coefficient whose complexification
is Hurwitz stable has strictly positive coefficients in all degrees `0 ≤ k ≤ n`. -/
theorem IsHurwitz.coeff_pos_of_map_real {p : Polynomial ℝ}
    (hp : IsHurwitz (p.map (algebraMap ℝ ℂ))) (hlead : 0 < p.coeff p.natDegree) :
    ∀ k ≤ p.natDegree, 0 < p.coeff k :=
  (isHurwitz_map_complex_iff.mp hp).coeff_pos hlead

/-! ### Degree-1 and Degree-2 Routh--Hurwitz Criteria -/

private lemma monic_linear_ne_zero (b₀ : ℝ) : (X + C b₀ : ℝ[X]) ≠ 0 := by
  intro h
  have hc := congr_arg (fun p : ℝ[X] ↦ p.coeff 1) h
  simp at hc

/-- Routh--Hurwitz criterion for a monic linear polynomial $X + b_0$: Hurwitz stability holds
if and only if $b_0 > 0$. -/
lemma isHurwitz_X_add_C_iff (b₀ : ℝ) : IsHurwitz (X + C b₀) ↔ 0 < b₀ := by
  constructor
  · rintro ⟨-, hroots⟩
    have hroot : ((X + C b₀).map (algebraMap ℝ ℂ)).IsRoot (-b₀ : ℂ) := by
      simp [IsRoot.def]
    have hre := hroots (-b₀ : ℂ) hroot
    simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff] at hre
    exact hre
  · intro hb₀
    refine ⟨monic_linear_ne_zero b₀, fun z hz ↦ ?_⟩
    rw [IsRoot.def, _root_.Polynomial.map_add, map_X, map_C, eval_add, eval_X, eval_C] at hz
    have hzeq : z = -b₀ := eq_neg_of_add_eq_zero_left hz
    rw [hzeq]
    simp [hb₀]

/-- Routh--Hurwitz criterion for a degree-$1$ polynomial $a_1 X + a_0$ with $a_1 > 0$: Hurwitz
stability holds if and only if $a_0 > 0$. -/
theorem isHurwitz_linear_iff {a₁ a₀ : ℝ} (ha₁ : 0 < a₁) :
    IsHurwitz (C a₁ * X + C a₀) ↔ 0 < a₀ := by
  have hfac : C a₁ * X + C a₀ = C a₁ * (X + C (a₀ / a₁)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ ha₁.ne']
  rw [hfac, isHurwitz_C_mul ha₁.ne', isHurwitz_X_add_C_iff]
  exact div_pos_iff_of_pos_right ha₁

private lemma monic_quadratic_ne_zero (b₁ b₀ : ℝ) :
    (X ^ 2 + C b₁ * X + C b₀ : ℝ[X]) ≠ 0 := by
  intro h
  have hc := congr_arg (fun p : ℝ[X] ↦ p.coeff 2) h
  simp [coeff_X_pow] at hc

private lemma isHurwitz_monic_quadratic_iff (b₁ b₀ : ℝ) :
    IsHurwitz (X ^ 2 + C b₁ * X + C b₀) ↔ 0 < b₁ ∧ 0 < b₀ := by
  constructor
  · rintro ⟨-, hroots⟩
    by_cases hdisc : 0 ≤ b₁ ^ 2 - 4 * b₀
    · set d := Real.sqrt (b₁ ^ 2 - 4 * b₀)
      have hd_sq : d ^ 2 = b₁ ^ 2 - 4 * b₀ := Real.sq_sqrt hdisc
      set r₁ : ℝ := (-b₁ + d) / 2
      set r₂ : ℝ := (-b₁ - d) / 2
      have hroot₁ : ((X ^ 2 + C b₁ * X + C b₀).map (algebraMap ℝ ℂ)).IsRoot (r₁ : ℂ) := by
        rw [IsRoot.def]
        simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_pow, map_X,
          _root_.Polynomial.map_mul, map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C,
          Complex.coe_algebraMap]
        have h1 : r₁ ^ 2 + b₁ * r₁ + b₀ = 0 := by
          have h1' : r₁ ^ 2 + b₁ * r₁ + b₀ = (d ^ 2 - (b₁ ^ 2 - 4 * b₀)) / 4 := by
            simp only [r₁]; ring1
          rw [hd_sq, sub_self, zero_div] at h1'
          exact h1'
        exact_mod_cast h1
      have hroot₂ : ((X ^ 2 + C b₁ * X + C b₀).map (algebraMap ℝ ℂ)).IsRoot (r₂ : ℂ) := by
        rw [IsRoot.def]
        simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_pow, map_X,
          _root_.Polynomial.map_mul, map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C,
          Complex.coe_algebraMap]
        have h2 : r₂ ^ 2 + b₁ * r₂ + b₀ = 0 := by
          have h2' : r₂ ^ 2 + b₁ * r₂ + b₀ = (d ^ 2 - (b₁ ^ 2 - 4 * b₀)) / 4 := by
            simp only [r₂]; ring1
          rw [hd_sq, sub_self, zero_div] at h2'
          exact h2'
        exact_mod_cast h2
      have hr₁ : r₁ < 0 := by simpa using hroots (r₁ : ℂ) hroot₁
      have hr₂ : r₂ < 0 := by simpa using hroots (r₂ : ℂ) hroot₂
      have hb₁ : 0 < b₁ := by
        have hsum : r₁ + r₂ = -b₁ := by simp only [r₁, r₂]; ring1
        linarith
      have hb₀ : 0 < b₀ := by
        have hprod : r₁ * r₂ = b₀ := by
          have h : r₁ * r₂ = (b₁ ^ 2 - d ^ 2) / 4 := by simp only [r₁, r₂]; ring1
          rw [hd_sq] at h
          linarith
        nlinarith
      exact ⟨hb₁, hb₀⟩
    · push Not at hdisc
      have hb₀ : 0 < b₀ := by nlinarith [sq_nonneg b₁]
      set ω := Real.sqrt (4 * b₀ - b₁ ^ 2)
      have hω_sq : ω ^ 2 = 4 * b₀ - b₁ ^ 2 := Real.sq_sqrt (by linarith)
      let z : ℂ := ⟨-b₁ / 2, ω / 2⟩
      have hz_root : ((X ^ 2 + C b₁ * X + C b₀).map (algebraMap ℝ ℂ)).IsRoot z := by
        rw [IsRoot.def]
        simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_pow, map_X,
          _root_.Polynomial.map_mul, map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C,
          Complex.coe_algebraMap]
        apply Complex.ext
        · simp only [z, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          have hre : (-b₁ / 2) * (-b₁ / 2) - (ω / 2) * (ω / 2) +
              (b₁ * (-b₁ / 2) - 0 * (ω / 2)) + b₀ = (4 * b₀ - b₁ ^ 2 - ω ^ 2) / 4 := by
            ring1
          rw [hω_sq, sub_self, zero_div] at hre
          exact hre
        · simp only [z, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          ring1
      have hz_re : z.re < 0 := hroots z hz_root
      simp only [z] at hz_re
      exact ⟨by linarith, hb₀⟩
  · rintro ⟨hb₁, hb₀⟩
    refine ⟨monic_quadratic_ne_zero b₁ b₀, fun z hz ↦ ?_⟩
    rw [IsRoot.def] at hz
    simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_pow, map_X,
      _root_.Polynomial.map_mul, map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C,
      Complex.coe_algebraMap] at hz
    have hre := congr_arg Complex.re hz
    have him := congr_arg Complex.im hz
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
    have him_fac : z.im * (2 * z.re + b₁) = 0 := by linear_combination him
    rcases mul_eq_zero.mp him_fac with hzim | hlin
    · rw [hzim] at hre
      nlinarith [sq_nonneg z.re, hb₁, hb₀, hre]
    · linarith [hlin, hb₁]

/-- Routh--Hurwitz criterion for a degree-$2$ real polynomial $a_2 X^2 + a_1 X + a_0$ with
$a_2 > 0$: Hurwitz stability holds if and only if $a_1 > 0$ and $a_0 > 0$. -/
theorem isHurwitz_quadratic_iff {a₂ a₁ a₀ : ℝ} (ha₂ : 0 < a₂) :
    IsHurwitz (C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔ 0 < a₁ ∧ 0 < a₀ := by
  have hfac : C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      C a₂ * (X ^ 2 + C (a₁ / a₂) * X + C (a₀ / a₂)) := by
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₂.ne',
      ← C_mul, mul_div_cancel₀ _ ha₂.ne']
  rw [hfac, isHurwitz_C_mul ha₂.ne', isHurwitz_monic_quadratic_iff]
  exact ⟨fun ⟨h1, h0⟩ ↦
      ⟨(div_pos_iff_of_pos_right ha₂).mp h1, (div_pos_iff_of_pos_right ha₂).mp h0⟩,
    fun ⟨h1, h0⟩ ↦
      ⟨(div_pos_iff_of_pos_right ha₂).mpr h1, (div_pos_iff_of_pos_right ha₂).mpr h0⟩⟩

/-! ### Degree-3 Routh--Hurwitz Criterion -/

private lemma exists_monic_cubic_factor (b₂ b₁ b₀ : ℝ) :
    ∃ r u v : ℝ,
      X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ = (X + C r) * (X ^ 2 + C u * X + C v) := by
  set p : ℝ[X] := X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀
  have hp_eval : ∀ x : ℝ, p.eval x = x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀ := by
    intro x
    simp only [p, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  set B : ℝ := max 1 (|b₂| + |b₁| + |b₀| + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hB_bound : |b₂| + |b₁| + |b₀| + 1 ≤ B := le_max_right _ _
  have hB2 : B ≤ B ^ 2 := by nlinarith [hB1]
  have h1 : |b₁| * B ≤ |b₁| * B ^ 2 := mul_le_mul_of_nonneg_left hB2 (abs_nonneg b₁)
  have h0 : |b₀| ≤ |b₀| * B ^ 2 := by nlinarith [abs_nonneg b₀, hB2, hB1]
  have hsum : |b₂| * B ^ 2 + |b₁| * B ^ 2 + |b₀| * B ^ 2 + B ^ 2 ≤ B ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hB_bound (sq_nonneg B)
    linarith [hmul]
  have hp_negB : p.eval (-B) ≤ 0 := by
    rw [hp_eval]
    have hb2 : b₂ * (-B) ^ 2 ≤ |b₂| * B ^ 2 := by
      have hsq : (-B) ^ 2 = B ^ 2 := by ring1
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (le_abs_self b₂) (sq_nonneg B)
    have hb1 : b₁ * (-B) ≤ |b₁| * B := by
      have hneg : b₁ * (-B) = (-b₁) * B := by ring1
      rw [hneg]
      exact mul_le_mul_of_nonneg_right (neg_le_abs b₁) hB_pos.le
    have hb0 : b₀ ≤ |b₀| := le_abs_self b₀
    linarith [sq_pos_of_pos hB_pos, h1, h0, hsum, hb2, hb1, hb0]
  have hp_posB : 0 ≤ p.eval B := by
    rw [hp_eval]
    have hb2 : -(|b₂| * B ^ 2) ≤ b₂ * B ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le b₂) (sq_nonneg B)
      linarith
    have hb1 : -(|b₁| * B) ≤ b₁ * B := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le b₁) hB_pos.le
      linarith
    have hb0 : -|b₀| ≤ b₀ := neg_abs_le b₀
    linarith [sq_pos_of_pos hB_pos]
  obtain ⟨c, -, hc⟩ :=
    intermediate_value_Icc (by linarith : -B ≤ B) p.continuousOn ⟨hp_negB, hp_posB⟩
  change p.eval c = 0 at hc
  rw [hp_eval] at hc
  refine ⟨-c, b₂ + c, b₁ + b₂ * c + c ^ 2, ?_⟩
  have hid : (X + C (-c)) * (X ^ 2 + C (b₂ + c) * X + C (b₁ + b₂ * c + c ^ 2)) =
      X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ - C (c ^ 3 + b₂ * c ^ 2 + b₁ * c + b₀) := by
    simp only [C_neg, C_add, C_mul, C_pow]
    ring1
  rw [hid, hc, C_0, sub_zero]

private lemma isHurwitz_monic_cubic_iff (b₂ b₁ b₀ : ℝ) :
    IsHurwitz (X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ↔
      0 < b₂ ∧ 0 < b₁ ∧ 0 < b₀ ∧ b₀ < b₁ * b₂ := by
  obtain ⟨r, u, v, hfac⟩ := exists_monic_cubic_factor b₂ b₁ b₀
  have hcoeff : b₂ = r + u ∧ b₁ = v + r * u ∧ b₀ = r * v := by
    have hexp : (X + C r) * (X ^ 2 + C u * X + C v) =
        X ^ 3 + C (r + u) * X ^ 2 + C (v + r * u) * X + C (r * v) := by
      simp only [C_add, C_mul]; ring1
    rw [hexp] at hfac
    refine ⟨?_, ?_, ?_⟩
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 2) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 1) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 0) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
  rcases hcoeff with ⟨hb₂, hb₁, hb₀⟩
  rw [hfac, isHurwitz_mul_iff, isHurwitz_X_add_C_iff, isHurwitz_monic_quadratic_iff, hb₂, hb₁, hb₀]
  constructor
  · rintro ⟨hr, hu, hv⟩
    refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
    have hpos : 0 < u * (v + r * (r + u)) := mul_pos hu (by nlinarith)
    linarith [hpos]
  · rintro ⟨h1, h2, h3, h4⟩
    have hu_pos : 0 < u := by
      by_contra hu_le
      push Not at hu_le
      have hr_pos : 0 < r := by linarith [h1, hu_le]
      have hv_pos : 0 < v := (mul_pos_iff_of_pos_left hr_pos).mp h3
      have hpos : 0 < v + r * (r + u) := by nlinarith [hv_pos, hr_pos, h1]
      nlinarith [h4, hu_le, hr_pos, hpos]
    have hr_pos : 0 < r := by
      by_contra hr_le
      push Not at hr_le
      have hv_neg : v < 0 := by nlinarith only [h3, hr_le]
      have h_b1_neg : v + r * u < 0 := by nlinarith only [hu_pos, hv_neg, hr_le]
      linarith [h2, h_b1_neg]
    have hv_pos : 0 < v := (mul_pos_iff_of_pos_left hr_pos).mp h3
    exact ⟨hr_pos, hu_pos, hv_pos⟩

/-- Routh--Hurwitz criterion for a degree-$3$ real polynomial $a_3 X^3 + a_2 X^2 + a_1 X + a_0$
with $a_3 > 0$: Hurwitz stability holds if and only if $a_2, a_1, a_0 > 0$ and
$a_0 a_3 < a_1 a_2$. -/
theorem isHurwitz_cubic_iff {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : 0 < a₃) :
    IsHurwitz (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔
      0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ * a₃ < a₁ * a₂ := by
  have hfac : C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      C a₃ * (X ^ 3 + C (a₂ / a₃) * X ^ 2 + C (a₁ / a₃) * X + C (a₀ / a₃)) := by
    rw [mul_add, mul_add, mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₃.ne',
      ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₃.ne', ← C_mul, mul_div_cancel₀ _ ha₃.ne']
  rw [hfac, isHurwitz_C_mul ha₃.ne', isHurwitz_monic_cubic_iff]
  refine ⟨fun ⟨h2, h1, h0, hrh⟩ ↦ ?_, fun ⟨h2, h1, h0, hrh⟩ ↦ ?_⟩
  · refine ⟨(div_pos_iff_of_pos_right ha₃).mp h2, (div_pos_iff_of_pos_right ha₃).mp h1,
      (div_pos_iff_of_pos_right ha₃).mp h0, ?_⟩
    have hmul := (div_lt_div_iff₀ ha₃ (mul_pos ha₃ ha₃)).mp (by
      simpa only [div_mul_div_comm] using hrh)
    nlinarith [hmul, ha₃]
  · refine ⟨(div_pos_iff_of_pos_right ha₃).mpr h2, (div_pos_iff_of_pos_right ha₃).mpr h1,
      (div_pos_iff_of_pos_right ha₃).mpr h0, ?_⟩
    rw [div_mul_div_comm, div_lt_div_iff₀ ha₃ (mul_pos ha₃ ha₃), ← mul_assoc]
    exact mul_lt_mul_of_pos_right hrh ha₃

/-! ### Degree-4 Routh--Hurwitz Criterion -/

private lemma exists_ferrari_pos_root_of_ne_zero {p q r : ℝ} (hq : q ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧
      (s ^ 2) ^ 3 + 2 * p * (s ^ 2) ^ 2 + (p ^ 2 - 4 * r) * (s ^ 2) - q ^ 2 = 0 := by
  set g : ℝ[X] := X ^ 3 + C (2 * p) * X ^ 2 + C (p ^ 2 - 4 * r) * X - C (q ^ 2)
  have hg_eval : ∀ x : ℝ, g.eval x = x ^ 3 + 2 * p * x ^ 2 + (p ^ 2 - 4 * r) * x - q ^ 2 := by
    intro x
    simp only [g, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hg0 : g.eval 0 < 0 := by
    rw [hg_eval]
    have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
    linarith
  set B : ℝ := max 1 (|2 * p| + |p ^ 2 - 4 * r| + q ^ 2 + 1)
  have hB_ge_one : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  have hgB : 0 ≤ g.eval B := by
    rw [hg_eval]
    have hB2 : B ≤ B ^ 2 := by nlinarith [hB_ge_one]
    have h1 : -(|2 * p| * B ^ 2) ≤ 2 * p * B ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le (2 * p)) (sq_nonneg B)
      linarith [h]
    have h2 : -(|p ^ 2 - 4 * r| * B) ≤ (p ^ 2 - 4 * r) * B := by
      have h := mul_le_mul_of_nonneg_right (neg_abs_le (p ^ 2 - 4 * r)) hB_pos.le
      linarith [h]
    have h3 : |p ^ 2 - 4 * r| * B ≤ |p ^ 2 - 4 * r| * B ^ 2 :=
      mul_le_mul_of_nonneg_left hB2 (abs_nonneg _)
    have h4 : q ^ 2 ≤ q ^ 2 * B ^ 2 := by nlinarith [sq_nonneg q, hB2, hB_ge_one]
    have hB_bound : |2 * p| + |p ^ 2 - 4 * r| + q ^ 2 + 1 ≤ B := le_max_right _ _
    have hsum : |2 * p| * B ^ 2 + |p ^ 2 - 4 * r| * B ^ 2 + q ^ 2 * B ^ 2 + B ^ 2 ≤ B ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hB_bound (sq_nonneg B)
      linarith [hmul]
    linarith [sq_pos_of_pos hB_pos, h1, h2, h3, h4, hsum]
  have hivt := intermediate_value_Icc hB_pos.le g.continuousOn ⟨hg0.le, hgB⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := hivt
  change g.eval z = 0 at hz_eq
  have hz_pos : 0 < z := by
    refine lt_of_le_of_ne hz_mem.1 ?_
    rintro rfl
    linarith
  refine ⟨Real.sqrt z, (Real.sqrt_pos.mpr hz_pos).ne', ?_⟩
  rw [Real.sq_sqrt hz_pos.le, ← hg_eval]
  exact hz_eq

private lemma depressed_quartic_eq_mul_quadratics {p q r s : ℝ} (hs : s ≠ 0)
    (hroot : (s ^ 2) ^ 3 + 2 * p * (s ^ 2) ^ 2 + (p ^ 2 - 4 * r) * (s ^ 2) - q ^ 2 = 0) :
    X ^ 4 + C p * X ^ 2 + C q * X + C r =
      (X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) *
        (X ^ 2 + C (-s) * X + C ((s ^ 3 + p * s + q) / (2 * s))) := by
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
  have h4s : 4 * s ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ (C_ne_zero.mpr h4s)
  have hprod : C (4 * s ^ 2) *
      ((X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) *
        (X ^ 2 + C (-s) * X + C ((s ^ 3 + p * s + q) / (2 * s)))) =
      (C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q)) *
        (C (2 * s) * X ^ 2 + C (-2 * s ^ 2) * X + C (s ^ 3 + p * s + q)) := by
    have hc1 : C (2 * s) * C ((s ^ 3 + p * s - q) / (2 * s)) = C (s ^ 3 + p * s - q) := by
      rw [← C_mul, mul_div_cancel₀ _ h2s]
    have hc2 : C (2 * s) * C ((s ^ 3 + p * s + q) / (2 * s)) = C (s ^ 3 + p * s + q) := by
      rw [← C_mul, mul_div_cancel₀ _ h2s]
    have hc3 : C (4 * s ^ 2) = C (2 * s) * C (2 * s) := by rw [← C_mul]; congr 1; ring1
    have hc4 : C (2 * s ^ 2) = C (2 * s) * C s := by rw [← C_mul]; congr 1; ring1
    have hc5 : C (-2 * s ^ 2) = C (2 * s) * C (-s) := by rw [← C_mul]; congr 1; ring1
    have hleft : C (2 * s) * (X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) =
        C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q) := by
      rw [mul_add, mul_add, ← mul_assoc, ← hc4, hc1]
    have hright : C (2 * s) * (X ^ 2 + C (-s) * X + C ((s ^ 3 + p * s + q) / (2 * s))) =
        C (2 * s) * X ^ 2 + C (-2 * s ^ 2) * X + C (s ^ 3 + p * s + q) := by
      rw [mul_add, mul_add, ← mul_assoc, ← hc5, hc2]
    rw [hc3, ← hleft, ← hright]
    ring1
  rw [hprod]
  have hid : C (4 * s ^ 2) * (X ^ 4 + C p * X ^ 2 + C q * X + C r) -
      (C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q)) *
        (C (2 * s) * X ^ 2 + C (-2 * s ^ 2) * X + C (s ^ 3 + p * s + q)) =
      -C ((s ^ 2) ^ 3 + 2 * p * (s ^ 2) ^ 2 + (p ^ 2 - 4 * r) * (s ^ 2) - q ^ 2) := by
    simp only [C_sub, C_add, C_mul, C_pow, C_neg, C_ofNat]
    ring1
  rw [hroot, C_0, neg_zero] at hid
  exact sub_eq_zero.mp hid

private lemma exists_depressed_quartic_real_quadratics (p q r : ℝ) :
    ∃ u v w z : ℝ,
      X ^ 4 + C p * X ^ 2 + C q * X + C r =
        (X ^ 2 + C u * X + C v) * (X ^ 2 + C w * X + C z) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * r
    · set d := Real.sqrt (p ^ 2 - 4 * r)
      have hd_sq : d ^ 2 = p ^ 2 - 4 * r := Real.sq_sqrt hdisc
      refine ⟨0, (p + d) / 2, 0, (p - d) / 2, ?_⟩
      simp only [C_0, zero_mul, add_zero]
      have hid : (X ^ 2 + C ((p + d) / 2)) * (X ^ 2 + C ((p - d) / 2)) =
          X ^ 4 + C ((p + d) / 2 + (p - d) / 2) * X ^ 2 +
            C (((p + d) / 2) * ((p - d) / 2)) := by
        simp only [C_add, C_mul]; ring1
      rw [hid]
      have h1 : (p + d) / 2 + (p - d) / 2 = p := by ring1
      have h2 : ((p + d) / 2) * ((p - d) / 2) = r := by
        have h : ((p + d) / 2) * ((p - d) / 2) = (p ^ 2 - d ^ 2) / 4 := by ring1
        rw [h, hd_sq]
        ring1
      rw [h1, h2]
    · push Not at hdisc
      have hr_pos : 0 < r := by nlinarith [sq_nonneg p]
      set ω := Real.sqrt r
      have hω_sq : ω ^ 2 = r := Real.sq_sqrt hr_pos.le
      have hω_pos : 0 < ω := Real.sqrt_pos.mpr hr_pos
      have h2ω : 0 < 2 * ω - p := by
        nlinarith [hdisc, hω_sq, hω_pos]
      set s := Real.sqrt (2 * ω - p)
      have hs_sq : s ^ 2 = 2 * ω - p := Real.sq_sqrt h2ω.le
      refine ⟨s, ω, -s, ω, ?_⟩
      simp only [C_0, zero_mul, add_zero, C_neg]
      have hid : (X ^ 2 + C s * X + C ω) * (X ^ 2 + -C s * X + C ω) =
          X ^ 4 + C (2 * ω - s ^ 2) * X ^ 2 + C (ω ^ 2) := by
        simp only [C_sub, C_mul, C_pow, C_ofNat]
        ring1
      rw [hid, hs_sq, hω_sq]
      have hp : 2 * ω - (2 * ω - p) = p := by ring1
      rw [hp]
  · obtain ⟨s, hs, hroot⟩ := exists_ferrari_pos_root_of_ne_zero hq
    exact ⟨s, (s ^ 3 + p * s - q) / (2 * s), -s, (s ^ 3 + p * s + q) / (2 * s),
      depressed_quartic_eq_mul_quadratics hs hroot⟩

private lemma exists_monic_quartic_real_quadratics (b₃ b₂ b₁ b₀ : ℝ) :
    ∃ u v w z : ℝ,
      X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ =
        (X ^ 2 + C u * X + C v) * (X ^ 2 + C w * X + C z) := by
  set c := b₃ / 4
  set p := b₂ - 3 * b₃ ^ 2 / 8
  set q := b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8
  set r := b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256
  have hshift : (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp (X - C c) =
      X ^ 4 + C p * X ^ 2 + C q * X + C r := by
    have h1 : (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp (X - C c) =
        X ^ 4 + C (b₃ - 4 * c) * X ^ 3 + C (b₂ - 3 * b₃ * c + 6 * c ^ 2) * X ^ 2 +
          C (b₁ - 2 * b₂ * c + 3 * b₃ * c ^ 2 - 4 * c ^ 3) * X +
          C (b₀ - b₁ * c + b₂ * c ^ 2 - b₃ * c ^ 3 + c ^ 4) := by
      simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp,
        C_sub, C_add, C_mul, C_pow, C_ofNat]
      ring1
    rw [h1]
    have hc3 : b₃ - 4 * c = 0 := by simp only [c]; ring1
    have hc2 : b₂ - 3 * b₃ * c + 6 * c ^ 2 = p := by simp only [c, p]; ring1
    have hc1 : b₁ - 2 * b₂ * c + 3 * b₃ * c ^ 2 - 4 * c ^ 3 = q := by simp only [c, q]; ring1
    have hc0 : b₀ - b₁ * c + b₂ * c ^ 2 - b₃ * c ^ 3 + c ^ 4 = r := by simp only [c, r]; ring1
    rw [hc3, hc2, hc1, hc0, C_0, zero_mul, add_zero]
  obtain ⟨u₀, v₀, w₀, z₀, hdep⟩ := exists_depressed_quartic_real_quadratics p q r
  have hcomp := congr_arg (fun f : ℝ[X] ↦ f.comp (X + C c)) hshift
  have hcomp_lhs : ((X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp
      (X - C c)).comp (X + C c) = X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ := by
    rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  rw [hcomp_lhs, hdep, mul_comp] at hcomp
  refine ⟨u₀ + 2 * c, c ^ 2 + u₀ * c + v₀, w₀ + 2 * c, c ^ 2 + w₀ * c + z₀, ?_⟩
  rw [hcomp]
  congr 1 <;>
    (simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, C_add, C_mul, C_pow, C_ofNat];
      ring1)

private lemma isHurwitz_monic_quartic_iff (b₃ b₂ b₁ b₀ : ℝ) :
    IsHurwitz (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ↔
      0 < b₃ ∧ 0 < b₂ ∧ 0 < b₁ ∧ 0 < b₀ ∧ b₀ * b₃ < b₁ * b₂ ∧
        b₁ ^ 2 + b₃ ^ 2 * b₀ < b₃ * b₂ * b₁ := by
  obtain ⟨u, v, w, z, hfac⟩ := exists_monic_quartic_real_quadratics b₃ b₂ b₁ b₀
  have hexp : (X ^ 2 + C u * X + C v) * (X ^ 2 + C w * X + C z) =
      X ^ 4 + C (u + w) * X ^ 3 + C (v + z + u * w) * X ^ 2 +
        C (u * z + v * w) * X + C (v * z) := by
    simp only [C_add, C_mul]; ring1
  have hcoeff : b₃ = u + w ∧ b₂ = v + z + u * w ∧ b₁ = u * z + v * w ∧ b₀ = v * z := by
    rw [hexp] at hfac
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 3) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 2) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 1) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
    · have h := congr_arg (fun q : ℝ[X] ↦ q.coeff 0) hfac
      simpa only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff] using h
  rcases hcoeff with ⟨hb₃, hb₂, hb₁, hb₀⟩
  rw [hfac, isHurwitz_mul_iff, isHurwitz_monic_quadratic_iff, isHurwitz_monic_quadratic_iff,
    hb₃, hb₂, hb₁, hb₀]
  constructor
  · rintro ⟨⟨hu, hv⟩, ⟨hw, hz⟩⟩
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
    · have hpos : 0 < u * z ^ 2 + v ^ 2 * w + u ^ 2 * w * z + u * w ^ 2 * v := by positivity
      linarith [hpos]
    · have hpos : 0 < u * w * ((v - z) ^ 2 + (u + w) * (u * z + v * w)) := by
        have h1 : 0 < u * w := mul_pos hu hw
        have h2 : 0 < (v - z) ^ 2 + (u + w) * (u * z + v * w) := by positivity
        exact mul_pos h1 h2
      linarith [hpos]
  · rintro ⟨h3, _, h1, h0, _, hrh2⟩
    have huw_pos : 0 < u * w := by
      have hquad_pos : 0 < (v - z) ^ 2 + (u + w) * (u * z + v * w) := by
        nlinarith [sq_nonneg (v - z), h3, h1]
      have hprod_pos : 0 < u * w * ((v - z) ^ 2 + (u + w) * (u * z + v * w)) := by
        linarith [hrh2]
      exact (mul_pos_iff_of_pos_right hquad_pos).mp hprod_pos
    have hu_pos : 0 < u := by nlinarith [h3, huw_pos]
    have hw_pos : 0 < w := by nlinarith [h3, huw_pos]
    have hv_pos : 0 < v := by
      by_contra hv_le
      push Not at hv_le
      have hv_ne : v ≠ 0 := left_ne_zero_of_mul h0.ne'
      have hv_neg : v < 0 := lt_of_le_of_ne hv_le hv_ne
      have hz_neg : z < 0 := by nlinarith only [h0, hv_neg]
      have hb1_neg : u * z + v * w < 0 := by nlinarith only [hu_pos, hw_pos, hv_neg, hz_neg]
      linarith [h1, hb1_neg]
    have hz_pos : 0 < z := (mul_pos_iff_of_pos_left hv_pos).mp h0
    exact ⟨⟨hu_pos, hv_pos⟩, ⟨hw_pos, hz_pos⟩⟩

/-- Routh--Hurwitz criterion for a degree-$4$ real polynomial
$a_4 X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$ with $a_4 > 0$: Hurwitz stability holds if and only
if $a_3, a_2, a_1, a_0 > 0$, $a_0 a_3 < a_1 a_2$, and
$a_4 a_1^2 + a_3^2 a_0 < a_3 a_2 a_1$. -/
theorem isHurwitz_quartic_iff {a₄ a₃ a₂ a₁ a₀ : ℝ} (ha₄ : 0 < a₄) :
    IsHurwitz (C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ * a₃ < a₁ * a₂ ∧
        a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  have hfac : C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      C a₄ * (X ^ 4 + C (a₃ / a₄) * X ^ 3 + C (a₂ / a₄) * X ^ 2 +
        C (a₁ / a₄) * X + C (a₀ / a₄)) := by
    rw [mul_add, mul_add, mul_add, mul_add,
      ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₄.ne',
      ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₄.ne',
      ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha₄.ne',
      ← C_mul, mul_div_cancel₀ _ ha₄.ne']
  rw [hfac, isHurwitz_C_mul ha₄.ne', isHurwitz_monic_quartic_iff]
  have ha₄_ne : a₄ ≠ 0 := ha₄.ne'
  have ha₄_sq : 0 < a₄ ^ 2 := sq_pos_of_pos ha₄
  have ha₄_cube : 0 < a₄ ^ 3 := pow_pos ha₄ 3
  refine ⟨fun ⟨h3, h2, h1, h0, hrh1, hrh2⟩ ↦ ?_, fun ⟨h3, h2, h1, h0, hrh1, hrh2⟩ ↦ ?_⟩
  · refine ⟨(div_pos_iff_of_pos_right ha₄).mp h3, (div_pos_iff_of_pos_right ha₄).mp h2,
      (div_pos_iff_of_pos_right ha₄).mp h1, (div_pos_iff_of_pos_right ha₄).mp h0, ?_, ?_⟩
    · have hmul : ((a₀ / a₄) * (a₃ / a₄)) * a₄ ^ 2 < ((a₁ / a₄) * (a₂ / a₄)) * a₄ ^ 2 :=
        mul_lt_mul_of_pos_right hrh1 ha₄_sq
      have hl : ((a₀ / a₄) * (a₃ / a₄)) * a₄ ^ 2 = a₀ * a₃ := by field_simp
      have hr : ((a₁ / a₄) * (a₂ / a₄)) * a₄ ^ 2 = a₁ * a₂ := by field_simp
      rw [hl, hr] at hmul
      exact hmul
    · have hmul : ((a₁ / a₄) ^ 2 + (a₃ / a₄) ^ 2 * (a₀ / a₄)) * a₄ ^ 3 <
          ((a₃ / a₄) * (a₂ / a₄) * (a₁ / a₄)) * a₄ ^ 3 :=
        mul_lt_mul_of_pos_right hrh2 ha₄_cube
      have hl : ((a₁ / a₄) ^ 2 + (a₃ / a₄) ^ 2 * (a₀ / a₄)) * a₄ ^ 3 =
          a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀ := by field_simp
      have hr : ((a₃ / a₄) * (a₂ / a₄) * (a₁ / a₄)) * a₄ ^ 3 = a₃ * a₂ * a₁ := by field_simp
      rw [hl, hr] at hmul
      exact hmul
  · refine ⟨(div_pos_iff_of_pos_right ha₄).mpr h3, (div_pos_iff_of_pos_right ha₄).mpr h2,
      (div_pos_iff_of_pos_right ha₄).mpr h1, (div_pos_iff_of_pos_right ha₄).mpr h0, ?_, ?_⟩
    · refine lt_of_mul_lt_mul_right ?_ ha₄_sq.le
      have hl : ((a₀ / a₄) * (a₃ / a₄)) * a₄ ^ 2 = a₀ * a₃ := by field_simp
      have hr : ((a₁ / a₄) * (a₂ / a₄)) * a₄ ^ 2 = a₁ * a₂ := by field_simp
      rw [hl, hr]
      exact hrh1
    · refine lt_of_mul_lt_mul_right ?_ ha₄_cube.le
      have hl : ((a₁ / a₄) ^ 2 + (a₃ / a₄) ^ 2 * (a₀ / a₄)) * a₄ ^ 3 =
          a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀ := by field_simp
      have hr : ((a₃ / a₄) * (a₂ / a₄) * (a₁ / a₄)) * a₄ ^ 3 = a₃ * a₂ * a₁ := by field_simp
      rw [hl, hr]
      exact hrh2

/-! ### Univariate Real-Rooted Derivative-to-Slope Inequality -/

/-- For a real polynomial `Q`, `posRaySlopeInf Q` is `inf_{t > 0} Q(t) / t`. -/
noncomputable def posRaySlopeInf (Q : Polynomial ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ Q.eval t / t) '' Set.Ioi 0)

/-- Unfolding identity for `PaperLib.Polynomial.posRaySlopeInf`. -/
theorem posRaySlopeInf_def (Q : Polynomial ℝ) :
    posRaySlopeInf Q = sInf ((fun t : ℝ ↦ Q.eval t / t) '' Set.Ioi 0) := by
  rfl

private lemma eval_nonneg_of_coeff_nonneg_real {Q : Polynomial ℝ} (hQ : ∀ j, 0 ≤ Q.coeff j)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q.eval t := by
  rw [eval_eq_sum_range]
  exact sum_nonneg fun j _ ↦ mul_nonneg (hQ j) (pow_nonneg ht j)

/-- For a real polynomial `Q` with nonnegative coefficients, `0 ≤ posRaySlopeInf Q`. -/
theorem posRaySlopeInf_nonneg_of_coeff_nonneg {Q : Polynomial ℝ} (hQ : ∀ j, 0 ≤ Q.coeff j) :
    0 ≤ posRaySlopeInf Q := by
  rw [posRaySlopeInf_def]
  refine le_csInf ⟨Q.eval 1 / 1, 1, Set.mem_Ioi.mpr one_pos, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg_real hQ ht.le) ht.le

/-- For `Q` with nonnegative coefficients and any `0 < t`, `posRaySlopeInf Q ≤ Q.eval t / t`. -/
theorem posRaySlopeInf_le_of_coeff_nonneg {Q : Polynomial ℝ} (hQ : ∀ j, 0 ≤ Q.coeff j)
    {t : ℝ} (ht : 0 < t) : posRaySlopeInf Q ≤ Q.eval t / t := by
  rw [posRaySlopeInf_def]
  refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg_real hQ hs.le) hs.le

private lemma posRaySlopeInf_eq_coeff_one_of_coeff_zero_eq_zero {Q : Polynomial ℝ}
    (hQ : ∀ j, 0 ≤ Q.coeff j) (h0 : Q.coeff 0 = 0) :
    posRaySlopeInf Q = Q.coeff 1 := by
  have hdiv : X ∣ Q := X_dvd_iff.mpr h0
  obtain ⟨R, hQR⟩ := hdiv
  have hR_nn : ∀ j, 0 ≤ R.coeff j := fun j ↦ by simpa [hQR] using hQ (j + 1)
  have hR0 : R.eval 0 = Q.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero (p := R)]
    simp [hQR]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set ε : ℝ := posRaySlopeInf Q - Q.coeff 1
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp R.continuous.continuousAt (ε / 2)
      (half_pos hε)
    set t₀ : ℝ := δ / 2
    have ht₀ : 0 < t₀ := half_pos hδ_pos
    have hclose := hδ (show dist (t₀ : ℝ) (0 : ℝ) < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]; dsimp [t₀]; linarith)
    rw [hR0, Real.dist_eq] at hclose
    have hev : Q.eval t₀ / t₀ = R.eval t₀ := by
      rw [hQR, eval_mul, eval_X, mul_div_cancel_left₀ _ ht₀.ne']
    have hle := posRaySlopeInf_le_of_coeff_nonneg hQ ht₀
    rw [hev] at hle
    have habs := le_abs_self (R.eval t₀ - Q.coeff 1)
    linarith
  · rw [posRaySlopeInf_def]
    refine le_csInf ⟨Q.eval 1 / 1, 1, Set.mem_Ioi.mpr one_pos, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    replace ht : 0 < t := ht
    have hev : Q.eval t / t = R.eval t := by
      rw [hQR, eval_mul, eval_X, mul_div_cancel_left₀ _ ht.ne']
    dsimp only
    rw [hev, ← hR0, ← coeff_zero_eq_eval_zero (p := R), eval_eq_sum_range]
    calc R.coeff 0 = R.coeff 0 * t ^ 0 := (mul_one _).symm
      _ ≤ ∑ j ∈ range (R.natDegree + 1), R.coeff j * t ^ j :=
          single_le_sum (fun j _ ↦ mul_nonneg (hR_nn j) (pow_nonneg ht.le j))
            (mem_range.mpr (Nat.zero_lt_succ R.natDegree))

private lemma real_splits_reciprocal_of_pos_const {Q : Polynomial ℝ} {k : ℕ}
    (hdeg : Q.natDegree = k) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (hreal : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0) (h0 : 0 < Q.coeff 0) :
    ∃ r : Fin k → ℝ, (∀ i, 0 < r i) ∧
      Q = C (Q.coeff 0) * ∏ i : Fin k, (1 + C (r i) * X) := by
  set QC := Q.map (algebraMap ℝ ℂ)
  have hQC_deg : QC.natDegree = k := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
  have hQC_card : QC.roots.card = k := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQC_deg]
  set L : List ℂ := QC.roots.toList
  have hL_len : L.length = k := by simp [L, hQC_card]
  let v : Fin k → ℂ := fun i ↦ L[i.val]'(by rw [hL_len]; exact i.isLt)
  have hv_mem : ∀ i : Fin k, v i ∈ QC.roots := fun i ↦ by
    have : v i ∈ L := List.getElem_mem _
    rwa [Multiset.mem_toList] at this
  have hv_im : ∀ i : Fin k, (v i).im = 0 := fun i ↦ hreal _ (hv_mem i)
  have hv_neg : ∀ i : Fin k, (v i).re < 0 := by
    intro i
    have hrt : QC.IsRoot (v i) := isRoot_of_mem_roots (hv_mem i)
    have hveq : v i = algebraMap ℝ ℂ (v i).re := Complex.ext (by simp) (by simp [hv_im i])
    dsimp [QC] at hrt
    rw [hveq, IsRoot.def, eval_map_algebraMap, aeval_algebraMap_apply] at hrt
    have hQr : Q.eval (v i).re = 0 := Complex.ofReal_eq_zero.mp hrt
    by_contra hge
    have hnn : 0 ≤ (v i).re := not_lt.mp hge
    have hpos_ev : 0 < Q.eval (v i).re := by
      rw [eval_eq_sum_range]
      refine lt_of_lt_of_le (b := Q.coeff 0 * (v i).re ^ 0) (by simpa using h0) ?_
      exact single_le_sum (fun j _ ↦ mul_nonneg (hQ j) (pow_nonneg hnn j))
        (mem_range.mpr (Nat.zero_lt_succ Q.natDegree))
    linarith
  set r : Fin k → ℝ := fun i ↦ (-(v i).re)⁻¹
  have hr_pos : ∀ i : Fin k, 0 < r i := fun i ↦ inv_pos.mpr (neg_pos.mpr (hv_neg i))
  refine ⟨r, hr_pos, ?_⟩
  have hQC_prod : QC = C QC.leadingCoeff * (QC.roots.map fun z ↦ X - C z).prod :=
    (IsAlgClosed.splits QC).eq_prod_roots
  have hlist_prod : (QC.roots.map fun z ↦ X - C z).prod = ∏ i : Fin k, (X - C (v i)) := by
    have hmset : QC.roots = Multiset.ofList L := (Multiset.coe_toList _).symm
    rw [hmset, Multiset.map_coe, Multiset.prod_coe]
    have hfn : List.ofFn (fun j : Fin L.length ↦ L[j.val]) = L := List.ofFn_getElem (xs := L)
    conv_lhs => rw [← hfn, List.map_ofFn]
    rw [List.prod_ofFn]
    exact Equiv.prod_comp (finCongr hL_len) fun i ↦ X - C (v i)
  rw [hlist_prod] at hQC_prod
  have hQ_prod : Q = C (Q.coeff k) * ∏ i : Fin k, (X + C (-(v i).re)) := by
    apply _root_.Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    simp only [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, _root_.Polynomial.map_prod,
      _root_.Polynomial.map_add, _root_.Polynomial.map_X]
    have hlc : QC.leadingCoeff = algebraMap ℝ ℂ (Q.coeff k) := by
      rw [leadingCoeff, hQC_deg, coeff_map]
    change QC = _
    rw [hQC_prod, hlc]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hveq : v i = ((v i).re : ℂ) := Complex.ext rfl (by simp [hv_im i])
    rw [hveq]
    simp [sub_eq_add_neg, map_neg]
  have hcoeff0 : Q.coeff 0 = Q.coeff k * ∏ i : Fin k, (-(v i).re) := by
    have := congrArg (fun P ↦ P.eval 0) hQ_prod
    rw [← coeff_zero_eq_eval_zero] at this
    simpa [eval_mul, eval_prod] using this
  conv_lhs => rw [hQ_prod]
  rw [hcoeff0, C_mul, mul_assoc]
  congr 1
  rw [map_prod C, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hne : (v i).re ≠ 0 := (hv_neg i).ne
  ext m
  rcases m with _ | _ | m
  · simp [r, mul_add]
  · suffices 1 = (v i).re * (v i).re⁻¹ by simpa [r, mul_add, coeff_one] using this
    exact (mul_inv_cancel₀ hne).symm
  · simp [r, mul_add, coeff_X]

private lemma coeff_one_prod_one_add_C_mul_X {k : ℕ} (r : Fin k → ℝ) :
    (∏ i : Fin k, (1 + C (r i) * X)).coeff 1 = ∑ i : Fin k, r i := by
  induction k with
  | zero =>
    rw [univ_eq_empty, prod_empty, sum_empty]
    simp [coeff_one]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, coeff_mul]
    have hanti : antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [hanti, sum_insert (by decide), sum_singleton, ih]
    have hc0 : (∏ i : Fin m, (1 + C (r i.castSucc) * X)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      simp [eval_prod]
    have hc1_lin : (1 + C (r (Fin.last m)) * X).coeff 1 = r (Fin.last m) := by
      simp [coeff_one]
    have hc0_lin : (1 + C (r (Fin.last m)) * X).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]; simp
    rw [hc0, hc1_lin, hc0_lin]; ring

private lemma prod_one_add_mul_le_pow {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℝ}
    (hr_pos : ∀ i, 0 < r i) {s : ℝ} (hs_pos : 0 < s) :
    ∏ i : Fin k, (1 + r i * s) ≤ (1 + (∑ i : Fin k, r i) / (k : ℝ) * s) ^ k := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set w : Fin k → ℝ := fun _ ↦ (1 : ℝ) / (k : ℝ)
  set z : Fin k → ℝ := fun i ↦ 1 + r i * s
  have hw : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ (univ : Finset (Fin k)), w i = 1 := by simp [w, div_eq_mul_inv, hk_real.ne']
  have hz : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ z i := fun i _ ↦ by
    dsimp [z]; have := hr_pos i; positivity
  have hgm := Real.geom_mean_le_arith_mean_weighted univ w z hw hw1 hz
  have hprod_rpow : ∏ i ∈ (univ : Finset (Fin k)), z i ^ w i =
      (∏ i ∈ (univ : Finset (Fin k)), z i) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.finsetProd_rpow univ z hz ((1 : ℝ) / (k : ℝ))
  have hsum_eq : ∑ i ∈ (univ : Finset (Fin k)), w i * z i =
      1 + (∑ i : Fin k, r i) / (k : ℝ) * s := by
    simp only [w, z, mul_add, mul_one, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_real.ne'
    have h2 : (∑ x : Fin k, 1 / (k : ℝ) * (r x * s)) = (∑ x : Fin k, r x) / (k : ℝ) * s := by
      rw [sum_div, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hprod_rpow, hsum_eq] at hgm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (prod_nonneg hz) _) hgm (Nat.cast_nonneg k)
  rwa [← Real.rpow_mul (prod_nonneg hz), one_div_mul_cancel hk_real.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow

/-- **Gurvits's univariate real-rooted derivative-to-slope inequality**: if `Q : ℝ[X]` has degree
`k ≥ 2`, nonnegative coefficients, and only real roots over `ℂ`, then
`((k - 1) / k) ^ (k - 1) * posRaySlopeInf Q ≤ Q.coeff 1`. -/
theorem coeff_one_ge_pow_mul_posRaySlopeInf {Q : Polynomial ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hdeg : Q.natDegree = k) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (hreal : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0) :
    (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) * posRaySlopeInf Q ≤ Q.coeff 1 := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_real : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_lt_one : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ (by omega)
    rw [div_lt_one hk_real]
    exact Nat.cast_lt.mpr (by omega)
  rcases eq_or_lt_of_le (hQ 0) with h0_eq | h0_pos
  · rw [posRaySlopeInf_eq_coeff_one_of_coeff_zero_eq_zero hQ h0_eq.symm]
    exact mul_le_of_le_one_left (hQ 1) hfac_lt_one.le
  · obtain ⟨r, hr_pos, hQ_eq⟩ :=
      real_splits_reciprocal_of_pos_const hdeg hQ hreal h0_pos
    have hc1 : Q.coeff 1 = Q.coeff 0 * ∑ i : Fin k, r i := by
      conv_lhs => rw [hQ_eq]
      rw [coeff_C_mul, coeff_one_prod_one_add_C_mul_X]
    set S : ℝ := ∑ i : Fin k, r i
    have hS_pos : 0 < S := sum_pos (fun i _ ↦ hr_pos i) (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    set s : ℝ := (k : ℝ) / (((k - 1 : ℕ) : ℝ) * S)
    have hs_pos : 0 < s := by positivity
    have hamgm := prod_one_add_mul_le_pow hk hr_pos hs_pos
    have heval_s : Q.eval s = Q.coeff 0 * ∏ i : Fin k, (1 + r i * s) := by
      conv_lhs => rw [hQ_eq]; simp [eval_mul, eval_prod]
    have hbase : 1 + S / (k : ℝ) * s = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      dsimp [s]
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega)
      field_simp [hk_real.ne', hk1_real.ne', hS_pos.ne']; linarith
    have hC_le : posRaySlopeInf Q ≤ Q.coeff 1 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
      refine le_trans (posRaySlopeInf_le_of_coeff_nonneg hQ hs_pos) ?_
      rw [heval_s]
      refine le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hamgm h0_pos.le) hs_pos.le) (le_of_eq ?_)
      rw [hbase, hc1]; dsimp [s]
      have hpow_k : ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k =
          ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow_k]; field_simp [hk_real.ne', hk1_real.ne', hS_pos.ne']
    have hinv : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
        ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hk_real.ne', div_self hk1_real.ne', one_pow]
    calc (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) * posRaySlopeInf Q
        ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
            (Q.coeff 1 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hC_le (by positivity)
      _ = Q.coeff 1 * ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
            ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)) := by ring
      _ = Q.coeff 1 := by rw [hinv, mul_one]

private lemma posRaySlopeInf_C_mul_X_add_C_pow {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    posRaySlopeInf (C b * (X + C a) ^ k) =
      b * (k : ℝ) * a ^ (k - 1) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_real : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_nn : ∀ j, 0 ≤ (C b * (X + C a) ^ k).coeff j := by
    intro j
    rw [coeff_C_mul, add_pow, _root_.Polynomial.finsetSum_coeff]
    refine mul_nonneg hb.le (sum_nonneg fun m _ ↦ ?_)
    have heq : X ^ m * (C a) ^ (k - m) * (k.choose m : Polynomial ℝ) =
        C (a ^ (k - m) * (k.choose m : ℝ)) * X ^ m := by
      rw [← map_pow C, ← map_natCast C, map_mul C]; ring
    rw [heq, coeff_C_mul, coeff_X_pow]
    split_ifs <;> positivity
  apply le_antisymm
  · set t₀ : ℝ := a / ((k - 1 : ℕ) : ℝ)
    have ht₀ : 0 < t₀ := by positivity
    refine le_trans (posRaySlopeInf_le_of_coeff_nonneg hQ_nn ht₀) (le_of_eq ?_)
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]; dsimp [t₀]
    have hsum_a : a / ((k - 1 : ℕ) : ℝ) + a = a * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega)
      field_simp [hk1_real.ne']; linarith
    rw [hsum_a, mul_pow]
    have hpow_a : a ^ k = a * a ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow_k : ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k =
        ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow_a, hpow_k]; field_simp [ha.ne', hk1_real.ne']
  · rw [posRaySlopeInf_def]
    refine le_csInf ⟨_, 1, Set.mem_Ioi.mpr one_pos, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    replace ht : 0 < t := ht
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
    set w : Fin k → ℝ := fun _ ↦ (1 : ℝ) / (k : ℝ)
    set z : Fin k → ℝ := fun i ↦ if i.val = 0 then t else a / ((k - 1 : ℕ) : ℝ)
    have hw : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ w i := fun _ _ ↦ by positivity
    have hw1 : ∑ i ∈ (univ : Finset (Fin k)), w i = 1 := by simp [w, div_eq_mul_inv, hk_real.ne']
    have hz : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ z i := fun i _ ↦ by
      dsimp [z]; split_ifs <;> positivity
    have hgm := Real.geom_mean_le_arith_mean_weighted univ w z hw hw1 hz
    have hprod_z : ∏ i : Fin k, z i = t * (a / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
      rcases k with _ | _ | m
      · omega
      · omega
      · rw [Fin.prod_univ_succ]
        have hm_sub : (m + 1 + 1 - 1 : ℕ) = m + 1 := by omega
        simp [z, hm_sub, div_pow]
    have hsum_z : ∑ i ∈ (univ : Finset (Fin k)), w i * z i = (t + a) / (k : ℝ) := by
      rcases k with _ | _ | m
      · omega
      · omega
      · rw [Fin.sum_univ_succ]
        have hm_sub : (m + 1 + 1 - 1 : ℕ) = m + 1 := by omega
        simp only [w, z, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, hm_sub,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne, hne2]
    rw [Real.finsetProd_rpow univ z hz ((1 : ℝ) / (k : ℝ)), hsum_z] at hgm
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (prod_nonneg hz) _) hgm (Nat.cast_nonneg k)
    rw [← Real.rpow_mul (prod_nonneg hz), one_div_mul_cancel hk_real.ne', Real.rpow_one,
      Real.rpow_natCast, hprod_z, div_pow] at hpow
    rw [le_div_iff₀ ht]
    have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hb.le (pow_nonneg hk_real.le k))
    have hsimp : b * (k : ℝ) ^ k * ((t + a) ^ k / (k : ℝ) ^ k) = b * (t + a) ^ k := by
      field_simp [hk_real.ne']
    rw [div_pow (t + a), hsimp] at hmul
    refine le_trans (le_of_eq ?_) hmul
    have hpow_k : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow_k, div_pow]; field_simp [hk_real.ne', hk1_real.ne']

/-- Full unconditional equality characterization for Gurvits's univariate real-rooted inequality:
equality holds if and only if either `Q.coeff 0 = 0 ∧ Q.coeff 1 = 0` (so `posRaySlopeInf Q = 0`)
or `Q(t) = b (t + a) ^ k` for some `a > 0` and `b > 0`. -/
theorem coeff_one_eq_pow_mul_posRaySlopeInf_iff {Q : Polynomial ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hdeg : Q.natDegree = k) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (hreal : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0) :
    Q.coeff 1 = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) * posRaySlopeInf Q ↔
      (Q.coeff 0 = 0 ∧ Q.coeff 1 = 0) ∨
        ∃ a > 0, ∃ b > 0, Q = C b * (X + C a) ^ k := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_real : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_lt_one : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ (by omega)
    rw [div_lt_one hk_real]; exact Nat.cast_lt.mpr (by omega)
  constructor
  · intro heq
    rcases eq_or_lt_of_le (hQ 0) with h0_eq | h0_pos
    · left
      rw [posRaySlopeInf_eq_coeff_one_of_coeff_zero_eq_zero hQ h0_eq.symm] at heq
      exact ⟨h0_eq.symm, by nlinarith [hQ 1]⟩
    · right
      obtain ⟨r, hr_pos, hQ_eq⟩ :=
        real_splits_reciprocal_of_pos_const hdeg hQ hreal h0_pos
      have hc1 : Q.coeff 1 = Q.coeff 0 * ∑ i : Fin k, r i := by
        conv_lhs => rw [hQ_eq]; rw [coeff_C_mul, coeff_one_prod_one_add_C_mul_X]
      set S : ℝ := ∑ i : Fin k, r i
      have hS_pos : 0 < S := sum_pos (fun i _ ↦ hr_pos i) (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      set s : ℝ := (k : ℝ) / (((k - 1 : ℕ) : ℝ) * S)
      have hs_pos : 0 < s := by positivity
      set w : Fin k → ℝ := fun _ ↦ (1 : ℝ) / (k : ℝ)
      set z : Fin k → ℝ := fun i ↦ 1 + r i * s
      have hw_pos : ∀ i ∈ (univ : Finset (Fin k)), 0 < w i := fun _ _ ↦ by positivity
      have hw1 : ∑ i ∈ (univ : Finset (Fin k)), w i = 1 := by simp [w, div_eq_mul_inv, hk_real.ne']
      have hz : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ z i := fun i _ ↦ by
        dsimp [z]; have := hr_pos i; positivity
      have hsum_eq : ∑ i ∈ (univ : Finset (Fin k)), w i * z i = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        simp only [w, z, mul_add, mul_one, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have h1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_real.ne'
        have h2 : (∑ x : Fin k, 1 / (k : ℝ) * (r x * s)) = S / (k : ℝ) * s := by
          dsimp [S]; rw [sum_div, sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
        rw [h1, h2]; dsimp [s]
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega)
        field_simp [hk_real.ne', hk1_real.ne', hS_pos.ne']; linarith
      have heval_s : Q.eval s = Q.coeff 0 * ∏ i : Fin k, z i := by
        conv_lhs => rw [hQ_eq]; simp [z, eval_mul, eval_prod]
      have htarget : Q.coeff 0 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k / s =
          Q.coeff 1 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
        rw [hc1]; dsimp [s]
        have hpow_k : ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k =
            ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow_k]; field_simp [hk_real.ne', hk1_real.ne', hS_pos.ne']
      have hC_eq : posRaySlopeInf Q = Q.coeff 1 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
        have hpos_f : (0 : ℝ) < (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) := by positivity
        have hinv : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
            ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) = 1 := by
          rw [← mul_pow, div_mul_div_cancel₀ hk_real.ne', div_self hk1_real.ne', one_pow]
        apply mul_left_cancel₀ hpos_f.ne'
        calc (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) * posRaySlopeInf Q
            = Q.coeff 1 := heq.symm
          _ = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
                (Q.coeff 1 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)) := by
              calc Q.coeff 1 = Q.coeff 1 * 1 := (mul_one _).symm
                _ = Q.coeff 1 * ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
                      ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)) := by rw [hinv]
                _ = _ := by ring
      have hprod_le : ∏ i : Fin k, z i ≤ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k := by
        have h1 := prod_one_add_mul_le_pow hk hr_pos hs_pos
        have hbase : 1 + S / (k : ℝ) * s = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          dsimp [s]
          have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega)
          field_simp [hk_real.ne', hk1_real.ne', hS_pos.ne']; linarith
        simpa [z, S, hbase] using h1
      have hprod_eq : ∏ i : Fin k, z i = ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k := by
        apply le_antisymm hprod_le
        have h1 : Q.coeff 0 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k / s ≤
            Q.coeff 0 * (∏ i : Fin k, z i) / s := by
          rw [htarget, ← hC_eq, ← heval_s]
          exact posRaySlopeInf_le_of_coeff_nonneg hQ hs_pos
        exact le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right hs_pos).mp h1) h0_pos
      have hgm_eq : ∏ i ∈ (univ : Finset (Fin k)), z i ^ w i =
          ∑ i ∈ (univ : Finset (Fin k)), w i * z i := by
        rw [Real.finsetProd_rpow univ z hz ((1 : ℝ) / (k : ℝ)), hprod_eq, hsum_eq]
        have hnn : 0 ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_one_div_cancel hk_real.ne', Real.rpow_one]
      have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ w z hw_pos hw1 hz).mp
        hgm_eq
      set r₀ : ℝ := r ⟨0, by omega⟩
      have hr₀_pos : 0 < r₀ := hr_pos ⟨0, by omega⟩
      have hr_const : ∀ i : Fin k, r i = r₀ := fun i ↦ by
        have hzi : 1 + r i * s = 1 + r₀ * s :=
          (hall i (mem_univ i)).trans (hall ⟨0, by omega⟩ (mem_univ _)).symm
        exact mul_right_cancel₀ hs_pos.ne' (by linarith)
      refine ⟨r₀⁻¹, inv_pos.mpr hr₀_pos, Q.coeff 0 * r₀ ^ k, by positivity, ?_⟩
      conv_lhs => rw [hQ_eq]
      have hconst_prod : (∏ i : Fin k, (1 + C (r i) * X)) = (1 + C r₀ * X) ^ k := by
        simp [hr_const]
      rw [hconst_prod, map_mul C, mul_assoc, map_pow C, ← mul_pow]
      congr 2
      ext m
      rcases m with _ | _ | m
      · simp [mul_add, hr₀_pos.ne']
      · simp [mul_add, coeff_one, add_comm]
      · simp [mul_add, coeff_one]
  · rintro (⟨h0, h1⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [posRaySlopeInf_eq_coeff_one_of_coeff_zero_eq_zero hQ h0, h1, mul_zero]
    · have hc1 : (C b * (X + C a) ^ k).coeff 1 = b * (k : ℝ) * a ^ (k - 1) := by
        rw [coeff_C_mul, add_pow]
        have hmem1 : 1 ∈ range (k + 1) := mem_range.mpr (by omega)
        rw [_root_.Polynomial.finsetSum_coeff, sum_eq_single 1]
        · have heq : X ^ 1 * (C a) ^ (k - 1) * (k.choose 1 : Polynomial ℝ) =
              C (a ^ (k - 1) * (k : ℝ)) * X := by
            rw [Nat.choose_one_right, ← map_pow C, ← map_natCast C, map_mul C]; ring
          rw [heq, coeff_C_mul, coeff_X_one, mul_one]; ring
        · intro m _ hm1
          have heq : X ^ m * (C a) ^ (k - m) * (k.choose m : Polynomial ℝ) =
              C (a ^ (k - m) * (k.choose m : ℝ)) * X ^ m := by
            rw [← map_pow C, ← map_natCast C, map_mul C]; ring
          rw [heq, coeff_C_mul, coeff_X_pow]
          simp [hm1.symm]
        · intro h; exact absurd hmem1 h
      rw [hc1, posRaySlopeInf_C_mul_X_add_C_pow hk ha hb]
      have hinv : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
          ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ hk_real.ne', div_self hk1_real.ne', one_pow]
      calc b * (k : ℝ) * a ^ (k - 1)
          = b * (k : ℝ) * a ^ (k - 1) * 1 := (mul_one _).symm
        _ = b * (k : ℝ) * a ^ (k - 1) * ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) *
              ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)) := by rw [hinv]
        _ = _ := by ring

/-- Under `0 < posRaySlopeInf Q`, equality holds in Gurvits's univariate real-rooted inequality if
and only if `Q(t) = b (t + a) ^ k` for some `a > 0` and `b > 0`. -/
theorem coeff_one_eq_pow_mul_posRaySlopeInf_iff_of_pos {Q : Polynomial ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hdeg : Q.natDegree = k) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (hreal : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0)
    (hC_pos : 0 < posRaySlopeInf Q) :
    Q.coeff 1 = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - 1) * posRaySlopeInf Q ↔
      ∃ a > 0, ∃ b > 0, Q = C b * (X + C a) ^ k := by
  rw [coeff_one_eq_pow_mul_posRaySlopeInf_iff hk hdeg hQ hreal]
  refine ⟨fun h ↦ h.resolve_left ?_, Or.inr⟩
  rintro ⟨h0, h1⟩
  have hC := posRaySlopeInf_eq_coeff_one_of_coeff_zero_eq_zero hQ h0
  linarith

end PaperLib.Polynomial
