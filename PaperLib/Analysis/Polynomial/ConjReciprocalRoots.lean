module

public import PaperLib.Algebra.Polynomial.JoukowskyLift
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.Analysis.Polynomial.BernsteinLax

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Unit-Circle Root Criteria for Conjugate-Reciprocal and Self-Reciprocal Polynomials

This module develops unit-circle root criteria for conjugate-reciprocal polynomials in `ℂ[X]` and
real self-reciprocal polynomials in `ℝ[X]`:

1. **Root-inversion symmetry**: nonzero roots of a degree-`n` conjugate-reciprocal polynomial
   `p ∈ TauCeti.conjReciprocalPolynomials n` come in conjugate-inverse pairs `z ↦ (conj z)⁻¹`,
   forcing `p.coeff 0 ≠ 0` and equating all roots lying on the closed unit disk `‖z‖ ≤ 1` with all
   roots lying on the unit circle `‖z‖ = 1`.
2. **Joukowsky trace criterion and real self-reciprocal quartics**: a nonzero complex number lies on
   the unit circle if and only if its Joukowsky trace `z + z⁻¹` is real and lies in `[-2, 2]`,
   yielding an exact equivalence for `Polynomial.reciprocalLift` and explicit algebraic inequalities
   for quadratic trace polynomials and `Polynomial.selfReciprocalQuartic`.
3. **Cayley transform and negative quartic discriminant instability**: the degree-`n` homogenized
   Cayley transform `Polynomial.cayleyTransform` pulls back the unit circle to the real line, so
   any nonreal root of `cayleyTransform n p` produces a root of `p` strictly outside the closed unit
   disk; combined with `Polynomial.quarticDisc`, a negative discriminant of a real Cayley-mapped
   quartic certifies a root with `1 < ‖z‖`.
4. **Monic conjugate-reciprocal cubics**: for `Polynomial.conjReciprocalCubic f g` with `‖f‖ = 1`,
   all roots lying on the unit circle implies `‖g‖ ≤ 3`, while `‖g‖ ≤ 1` is sufficient; along the
   hypocycloid (deltoid) boundary `g = exp (2 * I * θ) - 2 * f * exp (-I * θ)` the cubic factors
   with a double root on the unit circle, and for `f = 1` and real `g` all roots lie on the unit
   circle if and only if `-1 ≤ g ≤ 3`.

## Main declarations

- `Polynomial.coeff_zero_ne_zero_of_mem_conjReciprocal`,
  `Polynomial.not_isRoot_zero_of_mem_conjReciprocal`,
  `Polynomial.isRoot_inv_conj_of_mem_conjReciprocal`,
  `Polynomial.exists_root_norm_gt_one_of_isRoot_norm_ne_one`,
  `Polynomial.all_roots_norm_le_one_iff_norm_eq_one`,
  `Polynomial.exists_root_norm_gt_one_iff_not_all_norm_eq_one`.
- `Complex.norm_eq_one_iff_add_inv_im_eq_zero_and_abs_re_le_two`,
  `Polynomial.all_roots_norm_eq_one_reciprocalLift_iff`,
  `Polynomial.all_roots_real_Icc_two_quadratic_iff`,
  `Polynomial.selfReciprocalQuartic`, `Polynomial.selfReciprocalQuartic_eq_reciprocalLift`,
  `Polynomial.all_roots_norm_eq_one_selfReciprocalQuartic_iff`.
- `Polynomial.cayleyTransform`, `Polynomial.eval_cayleyTransform_eq_mul_eval`,
  `Polynomial.eval_cayleyTransform_neg_I`, `Complex.norm_cayley_eq_one_iff`,
  `Polynomial.exists_root_norm_gt_one_of_cayleyTransform_nonreal_root`,
  `Polynomial.exists_nonreal_root_of_quarticDisc_neg`,
  `Polynomial.exists_root_norm_gt_one_of_cayley_quarticDisc_neg`.
- `Polynomial.conjReciprocalCubic`, `Polynomial.mem_conjReciprocalPolynomials_conjReciprocalCubic`,
  `Polynomial.norm_le_three_of_all_roots_norm_eq_one_conjReciprocalCubic`,
  `Polynomial.all_roots_norm_eq_one_conjReciprocalCubic_of_norm_le_one`,
  `Polynomial.conjReciprocalCubic_deltoid_factor`,
  `Polynomial.all_roots_norm_eq_one_conjReciprocalCubic_deltoid`,
  `Polynomial.conjReciprocalCubic_one_ofReal_eq`,
  `Polynomial.all_roots_norm_eq_one_conjReciprocalCubic_one_ofReal_iff`.
- Positive and negative witnesses on `ℝ[X]` and `ℂ[X]`:
  `Polynomial.all_roots_norm_eq_one_selfReciprocalQuartic_witness`,
  `Polynomial.not_all_roots_norm_eq_one_selfReciprocalQuartic_witness`,
  `Polynomial.all_roots_norm_eq_one_conjReciprocalCubic_witness`,
  `Polynomial.not_all_roots_norm_eq_one_conjReciprocalCubic_witness`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Complex

/-- A nonzero complex number `z` lies on the unit circle `‖z‖ = 1` if and only if its Joukowsky
trace `z + z⁻¹` is real (`im = 0`) and satisfies `|(z + z⁻¹).re| ≤ 2`. -/
theorem norm_eq_one_iff_add_inv_im_eq_zero_and_abs_re_le_two {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ = 1 ↔ (z + z⁻¹).im = 0 ∧ |(z + z⁻¹).re| ≤ 2 := by
  have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hinv_re : z⁻¹.re = z.re / Complex.normSq z := by rw [Complex.inv_re]
  have hinv_im : z⁻¹.im = -z.im / Complex.normSq z := by rw [Complex.inv_im]
  have hre : (z + z⁻¹).re = z.re * (1 + (Complex.normSq z)⁻¹) := by
    rw [Complex.add_re, hinv_re, div_eq_mul_inv]; ring
  have him : (z + z⁻¹).im = z.im * (1 - (Complex.normSq z)⁻¹) := by
    rw [Complex.add_im, hinv_im, div_eq_mul_inv]; ring
  constructor
  · intro h1
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    refine ⟨by rw [him, hnsq, inv_one, sub_self, mul_zero], ?_⟩
    rw [hre, hnsq, inv_one]
    have habs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h1.le
    rw [show z.re * (1 + 1) = 2 * z.re by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · rintro ⟨him0, hre2⟩
    rw [him, mul_eq_zero] at him0
    rcases him0 with hzim | hinv1
    · have hnsq_re : Complex.normSq z = z.re ^ 2 := by
        rw [Complex.normSq_apply, hzim]; ring
      have hzre0 : z.re ≠ 0 := by
        intro h0; apply hz; exact Complex.ext h0 hzim
      have hsum : z.re * (1 + (z.re ^ 2)⁻¹) = z.re + z.re⁻¹ := by
        field_simp [hzre0]
      rw [hre, hnsq_re, hsum] at hre2
      have habs_add : |z.re + z.re⁻¹| = |z.re| + |z.re|⁻¹ := by
        rcases lt_or_gt_of_ne hzre0 with hlt | hgt
        · rw [abs_of_neg (by nlinarith [inv_lt_zero.mpr hlt]), abs_of_neg hlt, inv_neg]; ring
        · rw [abs_of_pos (by positivity), abs_of_pos hgt]
      rw [habs_add] at hre2
      have hpos : 0 < |z.re| := abs_pos.mpr hzre0
      have hsq_le : (|z.re| - 1) ^ 2 ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hre2 hpos.le
        have hcancel : |z.re| * (|z.re| + |z.re|⁻¹) = |z.re| ^ 2 + 1 := by
          rw [mul_add, mul_inv_cancel₀ hpos.ne', sq]
        linarith
      have habs1 : |z.re| = 1 := by nlinarith [sq_nonneg (|z.re| - 1)]
      rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq, hnsq_re,
        ← sq_abs, habs1, one_pow]
    · have hnsq : Complex.normSq z = 1 := by
        have h1 : (Complex.normSq z)⁻¹ = 1 := by linarith
        simpa using congrArg Inv.inv h1
      rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq, hnsq]

/-- For `s ≠ -Complex.I`, the Cayley image `(1 + I * s) / (1 - I * s)` lies on the unit circle if
and only if `s` is real (`s.im = 0`). -/
theorem norm_cayley_eq_one_iff {s : ℂ} (hs : s ≠ -Complex.I) :
    ‖(1 + Complex.I * s) / (1 - Complex.I * s)‖ = 1 ↔ s.im = 0 := by
  have hden : 1 - Complex.I * s ≠ 0 := by
    intro h0
    apply hs
    have h1 : Complex.I * s = 1 := by linear_combination -h0
    have h2 := congrArg (-Complex.I * ·) h1
    simpa [← mul_assoc] using h2
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hnum : Complex.normSq (1 + Complex.I * s) = (1 - s.im) ^ 2 + s.re ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have hden_sq : Complex.normSq (1 - Complex.I * s) = (1 + s.im) ^ 2 + s.re ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [hnum, hden_sq]
  constructor <;> intro h <;> linarith

end Complex

namespace Polynomial

/-! ### Root-Inversion Symmetry of Conjugate-Reciprocal Polynomials -/

section ConjReciprocalInversion

/-- Every nonzero conjugate-reciprocal polynomial `p ∈ TauCeti.conjReciprocalPolynomials n` of exact
degree `n` has nonzero constant term `p.coeff 0 ≠ 0`. -/
theorem coeff_zero_ne_zero_of_mem_conjReciprocal {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) (hp0 : p ≠ 0) (hdeg : p.natDegree = n) :
    p.coeff 0 ≠ 0 := by
  have hsym := (TauCeti.mem_conjReciprocalPolynomials_iff.mp hp).2 0 n (by simp)
  rw [hsym, ne_eq, map_eq_zero, ← hdeg, ← leadingCoeff]
  exact leadingCoeff_ne_zero.mpr hp0

/-- Every nonzero conjugate-reciprocal polynomial `p ∈ TauCeti.conjReciprocalPolynomials n` of exact
degree `n` does not vanish at `0`. -/
theorem not_isRoot_zero_of_mem_conjReciprocal {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) (hp0 : p ≠ 0) (hdeg : p.natDegree = n) :
    ¬ p.IsRoot 0 := by
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero]
  exact coeff_zero_ne_zero_of_mem_conjReciprocal hp hp0 hdeg

/-- Root-inversion symmetry: if `p ∈ TauCeti.conjReciprocalPolynomials n` has a nonzero root `z`,
then `(starRingEnd ℂ z)⁻¹` is also a root of `p`. -/
theorem isRoot_inv_conj_of_mem_conjReciprocal {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) {z : ℂ} (hz : z ≠ 0) (hroot : p.IsRoot z) :
    p.IsRoot (starRingEnd ℂ z)⁻¹ := by
  obtain ⟨hdeg, hfix⟩ := mem_conjReciprocalPolynomials_iff_conjReverse_eq_self.mp hp
  rw [IsRoot.def, ← eval_conjReverse_eq_zero_iff hdeg hz, hfix]
  exact hroot

/-- If a nonzero degree-`n` conjugate-reciprocal polynomial `p` has a root `z` off the unit circle
(`‖z‖ ≠ 1`), then `p` has a root strictly outside the closed unit disk (`1 < ‖w‖`). -/
theorem exists_root_norm_gt_one_of_isRoot_norm_ne_one {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) (hp0 : p ≠ 0) (hdeg : p.natDegree = n)
    {z : ℂ} (hroot : p.IsRoot z) (hne : ‖z‖ ≠ 1) :
    ∃ w : ℂ, p.IsRoot w ∧ 1 < ‖w‖ := by
  have hz0 : z ≠ 0 := fun h0 ↦ not_isRoot_zero_of_mem_conjReciprocal hp hp0 hdeg (h0 ▸ hroot)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(starRingEnd ℂ z)⁻¹, isRoot_inv_conj_of_mem_conjReciprocal hp hz0 hroot, ?_⟩
    rw [norm_inv, Complex.norm_conj]
    exact one_lt_inv₀ (norm_pos_iff.mpr hz0) |>.mpr hlt
  · exact ⟨z, hroot, hgt⟩

/-- For a nonzero degree-`n` conjugate-reciprocal polynomial `p`, all roots lie in the closed unit
disk `‖z‖ ≤ 1` if and only if all roots lie on the unit circle `‖z‖ = 1`. -/
theorem all_roots_norm_le_one_iff_norm_eq_one {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) (hp0 : p ≠ 0) (hdeg : p.natDegree = n) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) ↔ (∀ z : ℂ, p.IsRoot z → ‖z‖ = 1) := by
  refine ⟨fun hle z hz ↦ ?_, fun heq z hz ↦ (heq z hz).le⟩
  by_contra hne
  obtain ⟨w, hw_root, hw_gt⟩ := exists_root_norm_gt_one_of_isRoot_norm_ne_one hp hp0 hdeg hz hne
  exact hw_gt.not_ge (hle w hw_root)

/-- For a nonzero degree-`n` conjugate-reciprocal polynomial `p`, there exists a root with `1 < ‖z‖`
if and only if not all roots lie on the unit circle. -/
theorem exists_root_norm_gt_one_iff_not_all_norm_eq_one {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) (hp0 : p ≠ 0) (hdeg : p.natDegree = n) :
    (∃ z : ℂ, p.IsRoot z ∧ 1 < ‖z‖) ↔ ¬ (∀ z : ℂ, p.IsRoot z → ‖z‖ = 1) := by
  constructor
  · rintro ⟨z, hz, hgt⟩ hall
    exact hgt.ne' (hall z hz)
  · intro hnot
    push Not at hnot
    obtain ⟨z, hz, hne⟩ := hnot
    exact exists_root_norm_gt_one_of_isRoot_norm_ne_one hp hp0 hdeg hz hne

end ConjReciprocalInversion

/-! ### Real Self-Reciprocal Polynomials and the Joukowsky Trace Criterion -/

section RealSelfReciprocalJoukowsky

/-- Joukowsky unit-circle criterion for `Polynomial.reciprocalLift`: for a nonzero real polynomial
`q : ℝ[X]` of degree `m`, all complex roots of `reciprocalLift m q` lie on the unit circle if and
only if all complex roots of `q` are real and lie in `[-2, 2]`. -/
theorem all_roots_norm_eq_one_reciprocalLift_iff {m : ℕ} {q : ℝ[X]} (hq0 : q ≠ 0)
    (hq : q.natDegree = m) :
    (∀ z : ℂ, ((reciprocalLift m q).map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) ↔
      (∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot w → w.im = 0 ∧ |w.re| ≤ 2) := by
  have hqc_deg : (q.map (algebraMap ℝ ℂ)).natDegree = m := by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hq]
  have hlift_map : (reciprocalLift m q).map (algebraMap ℝ ℂ) =
      reciprocalLift m (q.map (algebraMap ℝ ℂ)) :=
    reciprocalLift_map (algebraMap ℝ ℂ) m q
  have hcoeff0 : ((reciprocalLift m q).map (algebraMap ℝ ℂ)).coeff 0 ≠ 0 := by
    rw [coeff_map, coeff_zero_reciprocalLift_eq_leadingCoeff hq, map_ne_zero_iff _
      (algebraMap ℝ ℂ).injective]
    exact leadingCoeff_ne_zero.mpr hq0
  constructor
  · intro hall w hw
    obtain ⟨z, hz0, hsum, _⟩ := exists_joukowsky_preimage w
    have hz_root : ((reciprocalLift m q).map (algebraMap ℝ ℂ)).IsRoot z := by
      rw [hlift_map, isRoot_reciprocalLift_iff hqc_deg.le hz0, hsum]
      exact hw
    have hnorm := hall z hz_root
    rw [← hsum]
    exact (Complex.norm_eq_one_iff_add_inv_im_eq_zero_and_abs_re_le_two hz0).mp hnorm
  · intro hall z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [IsRoot.def, ← coeff_zero_eq_eval_zero] at hz
      exact hcoeff0 hz
    rw [hlift_map, isRoot_reciprocalLift_iff hqc_deg.le hz0] at hz
    exact (Complex.norm_eq_one_iff_add_inv_im_eq_zero_and_abs_re_le_two hz0).mpr (hall _ hz)

private lemma quadratic_map_eval_eq (a b c : ℝ) (w : ℂ) :
    ((C a * X ^ 2 + C b * X + C c).map (algebraMap ℝ ℂ)).eval w =
      (a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) := by
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- Exact real-coefficient characterization for a real quadratic `a X^2 + b X + c` (`a ≠ 0`) to have
all its complex roots real and contained in `[-2, 2]`. -/
theorem all_roots_real_Icc_two_quadratic_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∀ w : ℂ, ((C a * X ^ 2 + C b * X + C c).map (algebraMap ℝ ℂ)).IsRoot w →
        w.im = 0 ∧ |w.re| ≤ 2) ↔
      0 ≤ b ^ 2 - 4 * a * c ∧ 0 ≤ a * (4 * a + 2 * b + c) ∧
        0 ≤ a * (4 * a - 2 * b + c) ∧ |b| ≤ 4 * |a| := by
  set D : ℝ := b ^ 2 - 4 * a * c
  have h2a : (2 * a : ℝ) ≠ 0 := mul_ne_zero two_ne_zero ha
  have h2a_c : (2 * (a : ℂ)) ≠ 0 := by exact_mod_cast h2a
  have hcomplete : ∀ w : ℂ,
      (a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) = 0 ↔
        (2 * (a : ℂ) * w + (b : ℂ)) ^ 2 = (D : ℂ) := fun w ↦ by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have h4a_c : (4 * (a : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) ha_c
    have hid : (2 * (a : ℂ) * w + (b : ℂ)) ^ 2 - (D : ℂ) =
        4 * (a : ℂ) * ((a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ)) := by
      simp only [D, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    rw [← sub_eq_zero (a := (2 * (a : ℂ) * w + (b : ℂ)) ^ 2), hid, mul_eq_zero,
      or_iff_right h4a_c]
  constructor
  · intro hall
    have hD_nonneg : 0 ≤ D := by
      by_contra hlt
      push Not at hlt
      let s : ℝ := Real.sqrt (-D)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : s ^ 2 = -D := Real.sq_sqrt (by linarith)
      let w : ℂ := ((-b / (2 * a) : ℝ) : ℂ) + ((s / (2 * a) : ℝ) : ℂ) * Complex.I
      have hw_root : ((C a * X ^ 2 + C b * X + C c).map (algebraMap ℝ ℂ)).IsRoot w := by
        rw [IsRoot.def, quadratic_map_eval_eq, hcomplete]
        have hlin : 2 * (a : ℂ) * w + (b : ℂ) = (s : ℂ) * Complex.I := by
          dsimp only [w]
          have h1 : 2 * (a : ℂ) * (((-b / (2 * a) : ℝ) : ℂ)) = -(b : ℂ) := by
            norm_cast; field_simp [ha]
          have h2 : 2 * (a : ℂ) * (((s / (2 * a) : ℝ) : ℂ)) = (s : ℂ) := by
            norm_cast; field_simp [ha]
          calc 2 * (a : ℂ) * (((-b / (2 * a) : ℝ) : ℂ) + ((s / (2 * a) : ℝ) : ℂ) * Complex.I) +
                (b : ℂ)
              = (2 * (a : ℂ) * ((-b / (2 * a) : ℝ) : ℂ) + (b : ℂ)) +
                  (2 * (a : ℂ) * ((s / (2 * a) : ℝ) : ℂ)) * Complex.I := by ring
            _ = (s : ℂ) * Complex.I := by rw [h1, h2]; ring
        rw [hlin, mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow, hs_sq]
        simp
      have hw_im : w.im = 0 := (hall w hw_root).1
      have hw_im_val : w.im = s / (2 * a) := by
        dsimp only [w]
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      rw [hw_im_val, div_eq_zero_iff] at hw_im
      exact hw_im.elim hs_pos.ne' h2a
    set s : ℝ := Real.sqrt D
    have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_nonneg
    have hroot_pm : ∀ ε : ℝ, ε ^ 2 = 1 → |(-b + ε * s) / (2 * a)| ≤ 2 := fun ε hε ↦ by
      let r : ℝ := (-b + ε * s) / (2 * a)
      have hr : ((C a * X ^ 2 + C b * X + C c).map (algebraMap ℝ ℂ)).IsRoot (r : ℂ) := by
        rw [IsRoot.def, quadratic_map_eval_eq, hcomplete]
        have hlin : 2 * (a : ℂ) * (r : ℂ) + (b : ℂ) = ((ε * s : ℝ) : ℂ) := by
          norm_cast; dsimp only [r]; field_simp [ha]; ring
        rw [hlin, ← Complex.ofReal_pow, mul_pow, hε, one_mul, hs_sq]
      have hre := (hall (r : ℂ) hr).2
      simpa [Complex.ofReal_re] using hre
    have hr1 := hroot_pm 1 (by norm_num)
    have hr2 := hroot_pm (-1) (by norm_num)
    have hmul1 : |-b + s| ≤ 4 * |a| := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        div_le_iff₀ (by positivity)] at hr1
      simpa using (show |-b + 1 * s| ≤ 2 * (2 * |a|) from hr1).trans_eq (by ring)
    have hmul2 : |-b - s| ≤ 4 * |a| := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        div_le_iff₀ (by positivity)] at hr2
      simpa [sub_eq_add_neg] using
        (show |-b + -1 * s| ≤ 2 * (2 * |a|) from hr2).trans_eq (by ring)
    have hbd_b : |b| ≤ 4 * |a| := by
      have h1 := abs_le.mp hmul1
      have h2 := abs_le.mp hmul2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hpos_plus : 0 ≤ a * (4 * a + 2 * b + c) := by
      have h1 := abs_le.mp hmul1
      have h2 := abs_le.mp hmul2
      have habs_s : s ≤ 4 * |a| - (-b) := by linarith [h1.2]
      have h4a_plus : 0 ≤ 4 * |a| + b := by linarith [abs_le.mp hbd_b]
      have hsq : D ≤ (4 * |a| + b) ^ 2 := by
        rw [← hs_sq]
        have hs0 : 0 ≤ s := Real.sqrt_nonneg D
        nlinarith
      have hsq_pos : 0 ≤ (4 * a + b) ^ 2 - D := by
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · rw [abs_of_neg hlt] at h1 h2 hbd_b
          have : s ≤ -(4 * a + b) := by linarith [h1.2, h2.1]
          have : 0 ≤ -(4 * a + b) := by linarith [abs_le.mp hbd_b]
          rw [← hs_sq]; nlinarith [Real.sqrt_nonneg D]
        · rw [abs_of_pos hgt] at hsq
          linarith
      have hid : 4 * (a * (4 * a + 2 * b + c)) = (4 * a + b) ^ 2 - D := by simp only [D]; ring
      linarith
    have hpos_minus : 0 ≤ a * (4 * a - 2 * b + c) := by
      have h1 := abs_le.mp hmul1
      have h2 := abs_le.mp hmul2
      have hsq_pos : 0 ≤ (4 * a - b) ^ 2 - D := by
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · rw [abs_of_neg hlt] at h1 h2 hbd_b
          have : s ≤ -(4 * a - b) := by linarith [h1.1, h2.2]
          have : 0 ≤ -(4 * a - b) := by linarith [abs_le.mp hbd_b]
          rw [← hs_sq]; nlinarith [Real.sqrt_nonneg D]
        · rw [abs_of_pos hgt] at h1 h2 hbd_b
          have : s ≤ 4 * a - b := by linarith [h1.1, h2.2]
          have : 0 ≤ 4 * a - b := by linarith [abs_le.mp hbd_b]
          rw [← hs_sq]; nlinarith [Real.sqrt_nonneg D]
      have hid : 4 * (a * (4 * a - 2 * b + c)) = (4 * a - b) ^ 2 - D := by simp only [D]; ring
      linarith
    exact ⟨hD_nonneg, hpos_plus, hpos_minus, hbd_b⟩
  · rintro ⟨hD, hplus, hminus, hbd_b⟩ w hw
    rw [IsRoot.def, quadratic_map_eval_eq, hcomplete] at hw
    set u : ℂ := 2 * (a : ℂ) * w + (b : ℂ)
    have hu_sq : u ^ 2 = (D : ℂ) := hw
    have hu_im : u.im = 0 := by
      have him := congrArg Complex.im hu_sq
      have hre := congrArg Complex.re hu_sq
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
        Complex.ofReal_re] at him hre
      by_contra hne
      have hprod : 2 * u.re * u.im = 0 := by linarith
      have hu_re0 : u.re = 0 := by
        rcases mul_eq_zero.mp hprod with h2re | him0
        · exact (mul_eq_zero.mp h2re).resolve_left two_ne_zero
        · exact absurd him0 hne
      rw [hu_re0] at hre
      nlinarith [sq_pos_of_ne_zero hne]
    have hw_im : w.im = 0 := by
      have him : (2 * (a : ℂ) * w + (b : ℂ)).im = 0 := hu_im
      have him' : (2 * a) * w.im = 0 := by
        simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using him
      exact (mul_eq_zero.mp him').resolve_left h2a
    have hre_sq : (2 * a * w.re + b) ^ 2 = D := by
      have hre := congrArg Complex.re hu_sq
      have hu_re : u.re = 2 * a * w.re + b := by
        simp [u, Complex.add_re, Complex.mul_re]
      simp only [sq, Complex.mul_re, hu_im, mul_zero, sub_zero, hu_re, Complex.ofReal_re] at hre
      simpa [sq] using hre
    have hplus_sq : D ≤ (4 * a + b) ^ 2 := by
      have hid : (4 * a + b) ^ 2 - D = 4 * (a * (4 * a + 2 * b + c)) := by simp only [D]; ring
      linarith
    have hminus_sq : D ≤ (4 * a - b) ^ 2 := by
      have hid : (4 * a - b) ^ 2 - D = 4 * (a * (4 * a - 2 * b + c)) := by simp only [D]; ring
      linarith
    refine ⟨hw_im, ?_⟩
    rw [abs_le]
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [abs_of_neg hlt] at hbd_b
      have h1 : 0 ≤ -(4 * a + b) := by linarith [abs_le.mp hbd_b]
      have h2 : 0 ≤ -(4 * a - b) := by linarith [abs_le.mp hbd_b]
      have hub1 : |2 * a * w.re + b| ≤ -(4 * a + b) := by
        rw [← sq_le_sq₀ (abs_nonneg _) h1, sq_abs, hre_sq]; linarith
      have hub2 : |2 * a * w.re + b| ≤ -(4 * a - b) := by
        rw [← sq_le_sq₀ (abs_nonneg _) h2, sq_abs, hre_sq]; linarith
      have hb1 := abs_le.mp hub1
      have hb2 := abs_le.mp hub2
      constructor <;> nlinarith
    · rw [abs_of_pos hgt] at hbd_b
      have h1 : 0 ≤ 4 * a + b := by linarith [abs_le.mp hbd_b]
      have h2 : 0 ≤ 4 * a - b := by linarith [abs_le.mp hbd_b]
      have hub1 : |2 * a * w.re + b| ≤ 4 * a + b := by
        rw [← sq_le_sq₀ (abs_nonneg _) h1, sq_abs, hre_sq]; linarith
      have hub2 : |2 * a * w.re + b| ≤ 4 * a - b := by
        rw [← sq_le_sq₀ (abs_nonneg _) h2, sq_abs, hre_sq]; linarith
      have hb1 := abs_le.mp hub1
      have hb2 := abs_le.mp hub2
      constructor <;> nlinarith

/-- The real self-reciprocal (palindromic) quartic polynomial
`a X^4 + b X^3 + c X^2 + b X + a ∈ ℝ[X]`. -/
def selfReciprocalQuartic (a b c : ℝ) : ℝ[X] :=
  C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C b * X + C a

/-- Definitional unfolding of `Polynomial.selfReciprocalQuartic`. -/
theorem selfReciprocalQuartic_def (a b c : ℝ) :
    selfReciprocalQuartic a b c = C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C b * X + C a :=
  rfl

/-- Pointwise evaluation of `Polynomial.selfReciprocalQuartic`. -/
@[simp, grind =] theorem eval_selfReciprocalQuartic (a b c x : ℝ) :
    (selfReciprocalQuartic a b c).eval x = a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + b * x + a := by
  simp [selfReciprocalQuartic_def]

/-- Degree-`4` coefficient of `Polynomial.selfReciprocalQuartic`. -/
@[simp, grind =] theorem coeff_selfReciprocalQuartic_four (a b c : ℝ) :
    (selfReciprocalQuartic a b c).coeff 4 = a := by
  simp [selfReciprocalQuartic_def]

/-- Degree-`3` coefficient of `Polynomial.selfReciprocalQuartic`. -/
@[simp, grind =] theorem coeff_selfReciprocalQuartic_three (a b c : ℝ) :
    (selfReciprocalQuartic a b c).coeff 3 = b := by
  simp [selfReciprocalQuartic_def]

/-- Degree-`2` coefficient of `Polynomial.selfReciprocalQuartic`. -/
@[simp, grind =] theorem coeff_selfReciprocalQuartic_two (a b c : ℝ) :
    (selfReciprocalQuartic a b c).coeff 2 = c := by
  simp [selfReciprocalQuartic_def]

/-- Degree-`1` coefficient of `Polynomial.selfReciprocalQuartic`. -/
@[simp, grind =] theorem coeff_selfReciprocalQuartic_one (a b c : ℝ) :
    (selfReciprocalQuartic a b c).coeff 1 = b := by
  simp [selfReciprocalQuartic_def]

/-- Constant coefficient of `Polynomial.selfReciprocalQuartic`. -/
@[simp, grind =] theorem coeff_selfReciprocalQuartic_zero (a b c : ℝ) :
    (selfReciprocalQuartic a b c).coeff 0 = a := by
  simp [selfReciprocalQuartic_def]

/-- For `a ≠ 0`, `selfReciprocalQuartic a b c` has exact degree `4`. -/
theorem natDegree_selfReciprocalQuartic {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    (selfReciprocalQuartic a b c).natDegree = 4 := by
  rw [selfReciprocalQuartic_def]
  compute_degree!

/-- `selfReciprocalQuartic a b c` is the order-`2` Joukowsky reciprocal lift of the trace
quadratic `a X^2 + b X + (c - 2 a)`. -/
theorem selfReciprocalQuartic_eq_reciprocalLift (a b c : ℝ) :
    selfReciprocalQuartic a b c = reciprocalLift 2 (C a * X ^ 2 + C b * X + C (c - 2 * a)) := by
  rw [selfReciprocalQuartic_def, reciprocalLift_two]
  have hc2 : (C a * X ^ 2 + C b * X + C (c - 2 * a) : ℝ[X]).coeff 2 = a := by simp
  have hc1 : (C a * X ^ 2 + C b * X + C (c - 2 * a) : ℝ[X]).coeff 1 = b := by simp
  have hc0 : (C a * X ^ 2 + C b * X + C (c - 2 * a) : ℝ[X]).coeff 0 = c - 2 * a := by simp
  rw [hc2, hc1, hc0, sub_add_cancel]

/-- Exact algebraic characterization for all complex roots of the real self-reciprocal quartic
`a X^4 + b X^3 + c X^2 + b X + a` (`a ≠ 0`) to lie on the unit circle. -/
theorem all_roots_norm_eq_one_selfReciprocalQuartic_iff {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    (∀ z : ℂ, ((selfReciprocalQuartic a b c).map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1) ↔
      0 ≤ b ^ 2 - 4 * a * (c - 2 * a) ∧ 0 ≤ a * (2 * a + 2 * b + c) ∧
        0 ≤ a * (2 * a - 2 * b + c) ∧ |b| ≤ 4 * |a| := by
  set q : ℝ[X] := C a * X ^ 2 + C b * X + C (c - 2 * a)
  have hq_deg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg
  rw [selfReciprocalQuartic_eq_reciprocalLift,
    all_roots_norm_eq_one_reciprocalLift_iff hq0 hq_deg,
    all_roots_real_Icc_two_quadratic_iff ha]
  have h1 : 4 * a + 2 * b + (c - 2 * a) = 2 * a + 2 * b + c := by ring
  have h2 : 4 * a - 2 * b + (c - 2 * a) = 2 * a - 2 * b + c := by ring
  rw [h1, h2]

/-- Positive witness: all complex roots of `selfReciprocalQuartic 1 0 0 = X^4 + 1` lie on the unit
circle. -/
theorem all_roots_norm_eq_one_selfReciprocalQuartic_witness :
    ∀ z : ℂ, ((selfReciprocalQuartic 1 0 0).map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1 :=
  (all_roots_norm_eq_one_selfReciprocalQuartic_iff one_ne_zero 0 0).mpr (by norm_num)

/-- Negative witness: `selfReciprocalQuartic 1 0 3 = X^4 + 3 X^2 + 1` does not have all its complex
roots on the unit circle. -/
theorem not_all_roots_norm_eq_one_selfReciprocalQuartic_witness :
    ¬ ∀ z : ℂ, ((selfReciprocalQuartic 1 0 3).map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ = 1 := by
  rw [all_roots_norm_eq_one_selfReciprocalQuartic_iff one_ne_zero 0 3]
  norm_num

end RealSelfReciprocalJoukowsky

/-! ### Homogenized Cayley Transform and Negative Quartic Discriminant Instability -/

section CayleyTransform

/-- The degree-`n` homogenized Cayley transform of `p : ℂ[X]`, pulling back the unit circle to the
real line via `z = (1 + I * s) / (1 - I * s)`. -/
def cayleyTransform (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (p.coeff k) * (1 + C Complex.I * X) ^ k * (1 - C Complex.I * X) ^ (n - k)

/-- Definitional unfolding of `Polynomial.cayleyTransform`. -/
theorem cayleyTransform_def (n : ℕ) (p : ℂ[X]) :
    cayleyTransform n p =
      ∑ k ∈ Finset.range (n + 1),
        C (p.coeff k) * (1 + C Complex.I * X) ^ k * (1 - C Complex.I * X) ^ (n - k) :=
  rfl

/-- Pointwise evaluation formula for `Polynomial.cayleyTransform`. -/
@[simp, grind =] theorem eval_cayleyTransform (n : ℕ) (p : ℂ[X]) (s : ℂ) :
    (cayleyTransform n p).eval s =
      ∑ k ∈ Finset.range (n + 1),
        p.coeff k * (1 + Complex.I * s) ^ k * (1 - Complex.I * s) ^ (n - k) := by
  rw [cayleyTransform_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Away from the pole `s = -I`, the homogenized Cayley transform satisfies
`(cayleyTransform n p).eval s = (1 - I * s) ^ n * p.eval ((1 + I * s) / (1 - I * s))`
whenever `p.natDegree ≤ n`. -/
theorem eval_cayleyTransform_eq_mul_eval {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree ≤ n) {s : ℂ}
    (hs : s ≠ -Complex.I) :
    (cayleyTransform n p).eval s =
      (1 - Complex.I * s) ^ n * p.eval ((1 + Complex.I * s) / (1 - Complex.I * s)) := by
  have hden : 1 - Complex.I * s ≠ 0 := by
    intro h0
    apply hs
    have h1 : Complex.I * s = 1 := by linear_combination -h0
    have h2 := congrArg (-Complex.I * ·) h1
    simpa [← mul_assoc] using h2
  rw [eval_cayleyTransform, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (1 - Complex.I * s) ^ n =
      (1 - Complex.I * s) ^ k * (1 - Complex.I * s) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_pow, hpow]
  field_simp [pow_ne_zero k hden]

/-- At the pole `s = -I`, `(cayleyTransform n p).eval (-I) = p.coeff n * 2 ^ n`. -/
theorem eval_cayleyTransform_neg_I (n : ℕ) (p : ℂ[X]) :
    (cayleyTransform n p).eval (-Complex.I) = p.coeff n * (2 : ℂ) ^ n := by
  rw [eval_cayleyTransform]
  have h1 : 1 + Complex.I * (-Complex.I) = 2 := by
    rw [mul_neg, Complex.I_mul_I]; norm_num
  have h2 : 1 - Complex.I * (-Complex.I) = 0 := by
    rw [mul_neg, Complex.I_mul_I]; norm_num
  rw [h1, h2, Finset.sum_eq_single n]
  · simp
  · intro k hk hkne
    have hkn : k < n := by rw [Finset.mem_range] at hk; omega
    rw [zero_pow (Nat.sub_ne_zero_of_lt hkn), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- If a nonzero degree-`n` conjugate-reciprocal polynomial `p` has a nonreal root `s` of its
Cayley transform `cayleyTransform n p`, then `p` has a root strictly outside the closed unit disk
(`1 < ‖z‖`). -/
theorem exists_root_norm_gt_one_of_cayleyTransform_nonreal_root {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials n) (hp0 : p ≠ 0) (hdeg : p.natDegree = n)
    {s : ℂ} (hroot : (cayleyTransform n p).IsRoot s) (him : s.im ≠ 0) :
    ∃ z : ℂ, p.IsRoot z ∧ 1 < ‖z‖ := by
  have hs_ne : s ≠ -Complex.I := by
    rintro rfl
    rw [IsRoot.def, eval_cayleyTransform_neg_I, mul_eq_zero] at hroot
    have hlead : p.coeff n ≠ 0 := by
      rw [← hdeg, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hp0
    exact hroot.elim hlead (pow_ne_zero n (by norm_num))
  have hden : 1 - Complex.I * s ≠ 0 := by
    intro h0
    apply hs_ne
    have h1 : Complex.I * s = 1 := by linear_combination -h0
    have h2 := congrArg (-Complex.I * ·) h1
    simpa [← mul_assoc] using h2
  set z : ℂ := (1 + Complex.I * s) / (1 - Complex.I * s)
  have hz_root : p.IsRoot z := by
    rw [IsRoot.def, eval_cayleyTransform_eq_mul_eval hdeg.le hs_ne, mul_eq_zero] at hroot
    exact hroot.resolve_left (pow_ne_zero n hden)
  have hz_ne : ‖z‖ ≠ 1 := mt (Complex.norm_cayley_eq_one_iff hs_ne).mp him
  exact exists_root_norm_gt_one_of_isRoot_norm_ne_one hp hp0 hdeg hz_root hz_ne

/-- A real quartic polynomial `quarticPoly A B C D E` (`A ≠ 0`) with strictly negative quartic
discriminant `quarticDisc A B C D E < 0` admits a nonreal complex root. -/
theorem exists_nonreal_root_of_quarticDisc_neg {A B C D E : ℝ} (hA : A ≠ 0)
    (hdisc : quarticDisc A B C D E < 0) :
    ∃ s : ℂ, ((quarticPoly A B C D E).map (algebraMap ℝ ℂ)).IsRoot s ∧ s.im ≠ 0 := by
  set P : ℂ[X] := (quarticPoly A B C D E).map (algebraMap ℝ ℂ)
  have hP_deg : P.natDegree = 4 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      natDegree_quarticPoly_of_ne_zero hA]
  obtain ⟨r₁, r₂, r₃, r₄, hroots, hP_eq⟩ :=
    exists_eq_C_mul_prod_four_roots_of_splits hP_deg (IsAlgClosed.splits P)
  have hP_c4 : P.coeff 4 = (A : ℂ) := by simp [P]
  have hP_disc : P.quarticPolyDisc = ((quarticDisc A B C D E : ℝ) : ℂ) := by
    rw [quarticPolyDisc_map, quarticPolyDisc_quarticPoly]; rfl
  by_contra hall_real
  push Not at hall_real
  have hP0 : P ≠ 0 := by intro h0; simp [h0] at hP_deg
  have hroot_mem : ∀ r ∈ ({r₁, r₂, r₃, r₄} : Multiset ℂ), r.im = 0 := fun r hr ↦
    hall_real r ((mem_roots hP0).mp (hroots.symm ▸ hr))
  have hr₁ : r₁ = (r₁.re : ℂ) := Complex.ext rfl (by simp [hroot_mem r₁ (by simp)])
  have hr₂ : r₂ = (r₂.re : ℂ) := Complex.ext rfl (by simp [hroot_mem r₂ (by simp)])
  have hr₃ : r₃ = (r₃.re : ℂ) := Complex.ext rfl (by simp [hroot_mem r₃ (by simp)])
  have hr₄ : r₄ = (r₄.re : ℂ) := Complex.ext rfl (by simp [hroot_mem r₄ (by simp)])
  have hvand := congrArg quarticPolyDisc hP_eq
  rw [hP_disc, hP_c4, quarticPolyDisc_C_mul_prod_X_sub_C] at hvand
  rw [hr₁, hr₂, hr₃, hr₄] at hvand
  have hreal_eq : quarticDisc A B C D E =
      A ^ 6 * ((r₁.re - r₂.re) * (r₁.re - r₃.re) * (r₁.re - r₄.re) *
        (r₂.re - r₃.re) * (r₂.re - r₄.re) * (r₃.re - r₄.re)) ^ 2 := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub] using hvand
  have hnonneg : 0 ≤ quarticDisc A B C D E := by
    rw [hreal_eq]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- If a nonzero degree-`4` conjugate-reciprocal polynomial `p` has its Cayley transform
proportional (by a nonzero scalar `c`) to a real quartic with strictly negative discriminant, then
`p` admits a root strictly outside the closed unit disk (`1 < ‖z‖`). -/
theorem exists_root_norm_gt_one_of_cayley_quarticDisc_neg {p : ℂ[X]}
    (hp : p ∈ TauCeti.conjReciprocalPolynomials 4) (hp0 : p ≠ 0) (hdeg : p.natDegree = 4)
    {c : ℂ} (hc : c ≠ 0) {A B C D E : ℝ} (hA : A ≠ 0)
    (heq : ∀ s : ℂ, c * (cayleyTransform 4 p).eval s =
      ((quarticPoly A B C D E).map (algebraMap ℝ ℂ)).eval s)
    (hdisc : quarticDisc A B C D E < 0) :
    ∃ z : ℂ, p.IsRoot z ∧ 1 < ‖z‖ := by
  obtain ⟨s, hs_root, hs_im⟩ := exists_nonreal_root_of_quarticDisc_neg hA hdisc
  have hcs : (cayleyTransform 4 p).IsRoot s := by
    have h0 : c * (cayleyTransform 4 p).eval s = 0 := by
      rw [heq s]; exact hs_root
    exact (mul_eq_zero.mp h0).resolve_left hc
  exact exists_root_norm_gt_one_of_cayleyTransform_nonreal_root hp hp0 hdeg hcs hs_im

end CayleyTransform

/-! ### Unit-Circle Root Theory for Monic Conjugate-Reciprocal Cubics -/

section ConjReciprocalCubic

/-- The monic conjugate-reciprocal cubic polynomial
`X^3 + f * conj g * X^2 + g * X + f ∈ ℂ[X]`. -/
def conjReciprocalCubic (f g : ℂ) : ℂ[X] :=
  X ^ 3 + C (f * starRingEnd ℂ g) * X ^ 2 + C g * X + C f

/-- Definitional unfolding of `Polynomial.conjReciprocalCubic`. -/
theorem conjReciprocalCubic_def (f g : ℂ) :
    conjReciprocalCubic f g = X ^ 3 + C (f * starRingEnd ℂ g) * X ^ 2 + C g * X + C f :=
  rfl

/-- Pointwise evaluation of `Polynomial.conjReciprocalCubic`. -/
@[simp, grind =] theorem eval_conjReciprocalCubic (f g z : ℂ) :
    (conjReciprocalCubic f g).eval z = z ^ 3 + f * starRingEnd ℂ g * z ^ 2 + g * z + f := by
  simp [conjReciprocalCubic_def]

/-- Constant coefficient of `Polynomial.conjReciprocalCubic`. -/
@[simp, grind =] theorem coeff_conjReciprocalCubic_zero (f g : ℂ) :
    (conjReciprocalCubic f g).coeff 0 = f := by
  simp [conjReciprocalCubic_def]

/-- Linear coefficient of `Polynomial.conjReciprocalCubic`. -/
@[simp, grind =] theorem coeff_conjReciprocalCubic_one (f g : ℂ) :
    (conjReciprocalCubic f g).coeff 1 = g := by
  simp only [conjReciprocalCubic_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Quadratic coefficient of `Polynomial.conjReciprocalCubic`. -/
@[simp, grind =] theorem coeff_conjReciprocalCubic_two (f g : ℂ) :
    (conjReciprocalCubic f g).coeff 2 = f * starRingEnd ℂ g := by
  simp only [conjReciprocalCubic_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Cubic (leading) coefficient of `Polynomial.conjReciprocalCubic`. -/
@[simp, grind =] theorem coeff_conjReciprocalCubic_three (f g : ℂ) :
    (conjReciprocalCubic f g).coeff 3 = 1 := by
  simp only [conjReciprocalCubic_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- `conjReciprocalCubic f g` has exact degree `3`. -/
@[simp, grind =] theorem natDegree_conjReciprocalCubic (f g : ℂ) :
    (conjReciprocalCubic f g).natDegree = 3 := by
  rw [conjReciprocalCubic_def]
  compute_degree!

/-- `conjReciprocalCubic f g` is monic. -/
theorem monic_conjReciprocalCubic (f g : ℂ) : (conjReciprocalCubic f g).Monic := by
  rw [Monic, leadingCoeff, natDegree_conjReciprocalCubic, coeff_conjReciprocalCubic_three]

/-- `conjReciprocalCubic f g` is nonzero. -/
theorem conjReciprocalCubic_ne_zero (f g : ℂ) : conjReciprocalCubic f g ≠ 0 :=
  (monic_conjReciprocalCubic f g).ne_zero

private lemma conj_mul_self_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    starRingEnd ℂ u * u = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

/-- For `f = 1`, `conjReciprocalCubic 1 g` belongs to `TauCeti.conjReciprocalPolynomials 3`. -/
theorem mem_conjReciprocalPolynomials_conjReciprocalCubic (g : ℂ) :
    conjReciprocalCubic 1 g ∈ TauCeti.conjReciprocalPolynomials 3 := by
  rw [TauCeti.mem_conjReciprocalPolynomials_iff]
  refine ⟨fun n hn ↦ coeff_eq_zero_of_natDegree_lt (by rw [natDegree_conjReciprocalCubic]; omega),
    fun i j hij ↦ ?_⟩
  have hi : i ≤ 3 := by omega
  interval_cases i
  · have hj : j = 3 := by omega
    subst hj; simp
  · have hj : j = 2 := by omega
    subst hj; simp
  · have hj : j = 1 := by omega
    subst hj; simp
  · have hj : j = 0 := by omega
    subst hj; simp

/-- For any `f, g : ℂ` with `‖f‖ = 1` and square root `u : ℂ` of `f` (`u ^ 2 = f`), the rescaled
cubic `C (starRingEnd ℂ u) * conjReciprocalCubic f g` belongs to
`TauCeti.conjReciprocalPolynomials 3`. -/
theorem mem_conjReciprocalPolynomials_C_mul_conjReciprocalCubic {f u : ℂ} (hf : ‖f‖ = 1)
    (hu : u ^ 2 = f) (g : ℂ) :
    C (starRingEnd ℂ u) * conjReciprocalCubic f g ∈ TauCeti.conjReciprocalPolynomials 3 := by
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, hu, hf]
    nlinarith [norm_nonneg u]
  have huu : starRingEnd ℂ u * u = 1 := conj_mul_self_of_norm_eq_one hu_norm
  have hcu_f : starRingEnd ℂ u * f = u := by
    rw [← hu, sq, ← mul_assoc, huu, one_mul]
  rw [TauCeti.mem_conjReciprocalPolynomials_iff]
  refine ⟨fun n hn ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [natDegree_conjReciprocalCubic]; omega),
      mul_zero]
  · have hi : i ≤ 3 := by omega
    interval_cases i
    · have hj : j = 3 := by omega
      subst hj
      simp [coeff_C_mul, hcu_f]
    · have hj : j = 2 := by omega
      subst hj
      have hu_cf : u * starRingEnd ℂ f = starRingEnd ℂ u := by
        simpa [map_mul, Complex.conj_conj] using congrArg (starRingEnd ℂ) hcu_f
      simp only [coeff_C_mul, coeff_conjReciprocalCubic_one, coeff_conjReciprocalCubic_two,
        map_mul, Complex.conj_conj, ← mul_assoc, hu_cf]
    · have hj : j = 1 := by omega
      subst hj
      simp only [coeff_C_mul, coeff_conjReciprocalCubic_two, coeff_conjReciprocalCubic_one,
        map_mul, Complex.conj_conj]
      rw [← mul_assoc, hcu_f]
    · have hj : j = 0 := by omega
      subst hj
      simp [coeff_C_mul, hcu_f]

/-- Every monic conjugate-reciprocal cubic `conjReciprocalCubic f g` whose roots all lie on the unit
circle satisfies `‖g‖ ≤ 3`. -/
theorem norm_le_three_of_all_roots_norm_eq_one_conjReciprocalCubic {f g : ℂ}
    (hall : ∀ z : ℂ, (conjReciprocalCubic f g).IsRoot z → ‖z‖ = 1) :
    ‖g‖ ≤ 3 := by
  set p := conjReciprocalCubic f g
  have hp0 : p ≠ 0 := conjReciprocalCubic_ne_zero f g
  have hsp : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = 3 := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_conjReciprocalCubic]
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hprod := hsp.eq_prod_roots
  rw [(monic_conjReciprocalCubic f g).leadingCoeff, C_1, one_mul, hroots] at hprod
  have hfac : p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, mul_assoc] using hprod
  have hc1 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) hfac
  have hg_eq : g = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by
    have h_expand : ((X - C r₁) * (X - C r₂) * (X - C r₃)).coeff 1 =
        r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by
      have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) =
          X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X -
            C (r₁ * r₂ * r₃) := by
        simp only [C_add, C_mul]; ring
      rw [hexp]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    simpa [p, h_expand] using hc1
  have hr_norm : ∀ r ∈ ({r₁, r₂, r₃} : Multiset ℂ), ‖r‖ = 1 := fun r hr ↦
    hall r ((mem_roots hp0).mp (hroots.symm ▸ hr))
  have h1 : ‖r₁‖ = 1 := hr_norm r₁ (by simp)
  have h2 : ‖r₂‖ = 1 := hr_norm r₂ (by simp)
  have h3 : ‖r₃‖ = 1 := hr_norm r₃ (by simp)
  rw [hg_eq]
  calc ‖r₁ * r₂ + r₁ * r₃ + r₂ * r₃‖
      ≤ ‖r₁ * r₂ + r₁ * r₃‖ + ‖r₂ * r₃‖ := norm_add_le _ _
    _ ≤ (‖r₁ * r₂‖ + ‖r₁ * r₃‖) + ‖r₂ * r₃‖ := add_le_add_left (norm_add_le _ _) _
    _ = 3 := by simp [h1, h2, h3]; norm_num

private lemma all_roots_norm_eq_one_conjReciprocalCubic_one_of_norm_le_one {G : ℂ}
    (hG : ‖G‖ ≤ 1) :
    ∀ w : ℂ, (conjReciprocalCubic 1 G).IsRoot w → ‖w‖ = 1 := by
  rcases eq_or_lt_of_le hG with hG_eq | hG_lt
  · intro w hw
    rw [IsRoot.def, eval_conjReciprocalCubic, one_mul] at hw
    have hfac : w ^ 3 + starRingEnd ℂ G * w ^ 2 + G * w + 1 =
        (w + starRingEnd ℂ G) * (w ^ 2 + G) := by
      have hGG : starRingEnd ℂ G * G = 1 := conj_mul_self_of_norm_eq_one hG_eq
      linear_combination -hGG
    rw [hfac, mul_eq_zero] at hw
    rcases hw with h1 | h2
    · have hw_eq : w = -starRingEnd ℂ G := eq_neg_of_add_eq_zero_left h1
      rw [hw_eq, norm_neg, Complex.norm_conj, hG_eq]
    · have hw2 : w ^ 2 = -G := eq_neg_of_add_eq_zero_left h2
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [← norm_pow, hw2, norm_neg, hG_eq]
      nlinarith [norm_nonneg w]
  · set F : ℝ → ℝ := fun φ ↦
      Real.cos (3 * φ / 2) + (G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)).re
    have hF_cont : Continuous F := by fun_prop
    have hF_eval : ∀ φ : ℝ,
        (conjReciprocalCubic 1 G).eval (Complex.exp ((φ : ℂ) * Complex.I)) =
          2 * Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) * (F φ : ℂ) := fun φ ↦ by
      rw [eval_conjReciprocalCubic, one_mul]
      have hexp3 : Complex.exp ((φ : ℂ) * Complex.I) ^ 3 =
          Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp ((φ : ℂ) * Complex.I) ^ 2 =
          Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hexp1 : Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp0 : (1 : ℂ) = Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((3 * φ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; simp
      have hcos : Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((3 * φ / 2 : ℝ) : ℂ) * Complex.I) =
          2 * (Real.cos (3 * φ / 2) : ℂ) := by
        rw [Complex.exp_mul_I, show -((3 * φ / 2 : ℝ) : ℂ) * Complex.I =
          ((- (3 * φ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg]; ring
      have hre_pair : starRingEnd ℂ G * Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) +
          G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I) =
          2 * ((G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)).re : ℂ) := by
        have hconj_exp : starRingEnd ℂ (Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
          congr 1; ring
        have hconj_prod : starRingEnd ℂ (G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)) =
            starRingEnd ℂ G * Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [map_mul, hconj_exp]
        rw [← hconj_prod, add_comm, Complex.add_conj]
        push_cast; rfl
      calc Complex.exp ((φ : ℂ) * Complex.I) ^ 3 +
            starRingEnd ℂ G * Complex.exp ((φ : ℂ) * Complex.I) ^ 2 +
            G * Complex.exp ((φ : ℂ) * Complex.I) + 1
          = Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) *
              ((Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) +
                  Complex.exp (-((3 * φ / 2 : ℝ) : ℂ) * Complex.I)) +
                (starRingEnd ℂ G * Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) +
                  G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I))) := by
            conv_lhs => rw [hexp3, hexp2, hexp1, hexp0]
            ring
        _ = 2 * Complex.exp (((3 * φ / 2 : ℝ) : ℂ) * Complex.I) * (F φ : ℂ) := by
            rw [hcos, hre_pair]; simp only [F, Complex.ofReal_add]; ring
    have hre_bound : ∀ φ : ℝ, |(G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)).re| < 1 :=
      fun φ ↦ by
        calc |(G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)).re|
            ≤ ‖G * Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
          _ = ‖G‖ := by
              rw [norm_mul, show -((φ / 2 : ℝ) : ℂ) * Complex.I =
                ((-(φ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
          _ < 1 := hG_lt
    have hF0 : 0 < F 0 := by
      have hb := abs_lt.mp (hre_bound 0)
      dsimp only [F]
      rw [show (3 * (0 : ℝ) / 2) = 0 by norm_num, Real.cos_zero]
      linarith
    have hF1 : F (2 * π / 3) < 0 := by
      have hb := abs_lt.mp (hre_bound (2 * π / 3))
      dsimp only [F]
      rw [show 3 * (2 * π / 3) / 2 = π by ring, Real.cos_pi]
      linarith
    have hF2 : 0 < F (4 * π / 3) := by
      have hb := abs_lt.mp (hre_bound (4 * π / 3))
      dsimp only [F]
      rw [show 3 * (4 * π / 3) / 2 = 2 * π by ring, Real.cos_two_pi]
      linarith
    have hF3 : F (2 * π) < 0 := by
      have hb := abs_lt.mp (hre_bound (2 * π))
      dsimp only [F]
      rw [show 3 * (2 * π) / 2 = 3 * π by ring, show (3 * π : ℝ) = π + 2 * π by ring,
        Real.cos_add_two_pi, Real.cos_pi]
      linarith
    have hpi := Real.pi_pos
    obtain ⟨φ₁, hφ₁_mem, hφ₁_zero⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 2 * π / 3)
      (by linarith) hF_cont.continuousOn ⟨hF1.le, hF0.le⟩
    obtain ⟨φ₂, hφ₂_mem, hφ₂_zero⟩ := intermediate_value_Icc (a := 2 * π / 3) (b := 4 * π / 3)
      (by linarith) hF_cont.continuousOn ⟨hF1.le, hF2.le⟩
    obtain ⟨φ₃, hφ₃_mem, hφ₃_zero⟩ := intermediate_value_Icc' (a := 4 * π / 3) (b := 2 * π)
      (by linarith) hF_cont.continuousOn ⟨hF3.le, hF2.le⟩
    have hφ₁_oo : φ₁ ∈ Set.Ioo (0 : ℝ) (2 * π / 3) :=
      ⟨lt_of_le_of_ne hφ₁_mem.1 (by rintro rfl; linarith),
       lt_of_le_of_ne hφ₁_mem.2 (by rintro rfl; linarith)⟩
    have hφ₂_oo : φ₂ ∈ Set.Ioo (2 * π / 3) (4 * π / 3) :=
      ⟨lt_of_le_of_ne hφ₂_mem.1 (by rintro rfl; linarith),
       lt_of_le_of_ne hφ₂_mem.2 (by rintro rfl; linarith)⟩
    have hφ₃_oo : φ₃ ∈ Set.Ioo (4 * π / 3) (2 * π) :=
      ⟨lt_of_le_of_ne hφ₃_mem.1 (by rintro rfl; linarith),
       lt_of_le_of_ne hφ₃_mem.2 (by rintro rfl; linarith)⟩
    let z₁ : ℂ := Complex.exp ((φ₁ : ℂ) * Complex.I)
    let z₂ : ℂ := Complex.exp ((φ₂ : ℂ) * Complex.I)
    let z₃ : ℂ := Complex.exp ((φ₃ : ℂ) * Complex.I)
    have hroot_of_zero : ∀ φ : ℝ, F φ = 0 →
        (conjReciprocalCubic 1 G).IsRoot (Complex.exp ((φ : ℂ) * Complex.I)) := fun φ h0 ↦ by
      rw [IsRoot.def, hF_eval, h0, Complex.ofReal_zero, mul_zero]
    have hz₁ : (conjReciprocalCubic 1 G).IsRoot z₁ := hroot_of_zero φ₁ hφ₁_zero
    have hz₂ : (conjReciprocalCubic 1 G).IsRoot z₂ := hroot_of_zero φ₂ hφ₂_zero
    have hz₃ : (conjReciprocalCubic 1 G).IsRoot z₃ := hroot_of_zero φ₃ hφ₃_zero
    have hexp_ne : ∀ a b : ℝ, 0 < a → a < b → b < 2 * π →
        Complex.exp ((a : ℂ) * Complex.I) ≠ Complex.exp ((b : ℂ) * Complex.I) :=
      fun a b ha hab hb heq ↦ by
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
        have him : a = b + (k : ℝ) * (2 * π) := by
          simpa [Complex.ext_iff, mul_assoc] using congrArg Complex.im hk
        have hk0 : k = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith
          · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
            nlinarith
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at him
        linarith
    have h12 : z₁ ≠ z₂ := hexp_ne φ₁ φ₂ hφ₁_oo.1 (hφ₁_oo.2.trans hφ₂_oo.1) (by linarith [hφ₂_oo.2])
    have h13 : z₁ ≠ z₃ := hexp_ne φ₁ φ₃ hφ₁_oo.1 (by linarith [hφ₁_oo.2, hφ₃_oo.1]) hφ₃_oo.2
    have h23 : z₂ ≠ z₃ := hexp_ne φ₂ φ₃ (by linarith [hφ₂_oo.1]) (hφ₂_oo.2.trans hφ₃_oo.1) hφ₃_oo.2
    have hp0 : conjReciprocalCubic 1 G ≠ 0 := conjReciprocalCubic_ne_zero 1 G
    let S : Finset ℂ := {z₁, z₂, z₃}
    have hS_card : S.card = 3 := by
      simp [S, h12, h13, h23]
    have hS_sub : S ⊆ (conjReciprocalCubic 1 G).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hp0]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hz₁
      · exact hz₂
      · exact hz₃
    have hcard_le : (conjReciprocalCubic 1 G).roots.toFinset.card ≤ 3 := by
      calc (conjReciprocalCubic 1 G).roots.toFinset.card
          ≤ (conjReciprocalCubic 1 G).roots.card := Multiset.toFinset_card_le _
        _ ≤ (conjReciprocalCubic 1 G).natDegree := card_roots' _
        _ = 3 := natDegree_conjReciprocalCubic 1 G
    have hS_eq : S = (conjReciprocalCubic 1 G).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    intro w hw
    have hw_mem : w ∈ S := hS_eq ▸ Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hw)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl <;>
      exact Complex.norm_exp_ofReal_mul_I _

/-- Sufficient condition for unit-circle roots of a monic conjugate-reciprocal cubic: if `‖f‖ = 1`
and `‖g‖ ≤ 1`, then every root of `conjReciprocalCubic f g` lies on the unit circle. -/
theorem all_roots_norm_eq_one_conjReciprocalCubic_of_norm_le_one {f g : ℂ} (hf : ‖f‖ = 1)
    (hg : ‖g‖ ≤ 1) :
    ∀ z : ℂ, (conjReciprocalCubic f g).IsRoot z → ‖z‖ = 1 := by
  let α : ℝ := Complex.arg f / 3
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hu3 : u ^ 3 = f := by
    dsimp only [u, α]
    rw [← Complex.exp_natCast_mul]
    have harg : ((3 : ℕ) : ℂ) * (((Complex.arg f / 3 : ℝ) : ℂ) * Complex.I) =
        (Complex.arg f : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    simpa [hf] using Complex.norm_mul_exp_arg_mul_I f
  let G : ℂ := g * starRingEnd ℂ (u ^ 2)
  have hG_norm : ‖G‖ ≤ 1 := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_conj, norm_pow, hu_norm, one_pow, mul_one]
    exact hg
  intro z hz
  rw [IsRoot.def, eval_conjReciprocalCubic] at hz
  let w : ℂ := z * starRingEnd ℂ u
  have hw_root : (conjReciprocalCubic 1 G).IsRoot w := by
    rw [IsRoot.def, eval_conjReciprocalCubic, one_mul]
    have huu : starRingEnd ℂ u * u = 1 := conj_mul_self_of_norm_eq_one hu_norm
    have hconj_u3 : starRingEnd ℂ u ^ 3 * f = 1 := by
      rw [← hu3, ← mul_pow, huu, one_pow]
    have hconj_u2 : u ^ 2 * starRingEnd ℂ u ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, huu, one_pow]
    have hconj_G : starRingEnd ℂ G = starRingEnd ℂ g * u ^ 2 := by
      dsimp only [G]; rw [map_mul, Complex.conj_conj]
    have hrel : w ^ 3 + starRingEnd ℂ G * w ^ 2 + G * w + 1 =
        starRingEnd ℂ u ^ 3 * (z ^ 3 + f * starRingEnd ℂ g * z ^ 2 + g * z + f) := by
      dsimp only [w]
      rw [hconj_G]
      dsimp only [G]
      rw [map_pow]
      have hterm2 : starRingEnd ℂ g * u ^ 2 * (z * starRingEnd ℂ u) ^ 2 =
          starRingEnd ℂ g * z ^ 2 := by
        calc starRingEnd ℂ g * u ^ 2 * (z * starRingEnd ℂ u) ^ 2
            = starRingEnd ℂ g * z ^ 2 * (u ^ 2 * starRingEnd ℂ u ^ 2) := by ring
          _ = starRingEnd ℂ g * z ^ 2 := by rw [hconj_u2, mul_one]
      rw [hterm2]
      calc (z * starRingEnd ℂ u) ^ 3 + starRingEnd ℂ g * z ^ 2 +
            g * starRingEnd ℂ u ^ 2 * (z * starRingEnd ℂ u) + 1
          = starRingEnd ℂ u ^ 3 * z ^ 3 +
              (starRingEnd ℂ u ^ 3 * f) * starRingEnd ℂ g * z ^ 2 +
              starRingEnd ℂ u ^ 3 * g * z + starRingEnd ℂ u ^ 3 * f := by
            rw [hconj_u3]; ring
        _ = starRingEnd ℂ u ^ 3 * (z ^ 3 + f * starRingEnd ℂ g * z ^ 2 + g * z + f) := by ring
    rw [hrel, hz, mul_zero]
  have hw1 : ‖w‖ = 1 :=
    all_roots_norm_eq_one_conjReciprocalCubic_one_of_norm_le_one hG_norm w hw_root
  simpa [w, norm_mul, Complex.norm_conj, hu_norm] using hw1

/-- Deltoid (hypocycloid) factorization: for `‖f‖ = 1` and `θ : ℝ`, setting
`g = exp(2 I θ) - 2 f exp(-I θ)` yields the exact factorization
`conjReciprocalCubic f g = (X - exp(I θ))^2 * (X + f exp(-2 I θ))`. -/
theorem conjReciprocalCubic_deltoid_factor {f : ℂ} (hf : ‖f‖ = 1) (θ : ℝ) :
    conjReciprocalCubic f
        (Complex.exp (2 * Complex.I * (θ : ℂ)) - 2 * f * Complex.exp (-Complex.I * (θ : ℂ))) =
      (X - C (Complex.exp (Complex.I * (θ : ℂ)))) ^ 2 *
        (X + C (f * Complex.exp (-2 * Complex.I * (θ : ℂ)))) := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_conj : starRingEnd ℂ e = Complex.exp (-Complex.I * (θ : ℂ)) := by
    dsimp only [e]; rw [← Complex.exp_conj]; simp
  have he_mul : e * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    dsimp only [e]; rw [← Complex.exp_add]; simp
  have he2 : e ^ 2 = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    dsimp only [e]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hem2 : Complex.exp (-Complex.I * (θ : ℂ)) ^ 2 = Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hf_conj : f * starRingEnd ℂ f = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf, one_pow, Complex.ofReal_one]
  set g : ℂ := e ^ 2 - 2 * f * Complex.exp (-Complex.I * (θ : ℂ))
  have hfg_conj : f * starRingEnd ℂ g = f * Complex.exp (-2 * Complex.I * (θ : ℂ)) - 2 * e := by
    dsimp only [g]
    rw [map_sub, map_pow, he_conj, hem2, map_mul, map_mul, map_ofNat, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    calc f * (Complex.exp (-2 * Complex.I * (θ : ℂ)) -
            2 * starRingEnd ℂ f * Complex.exp (Complex.I * (θ : ℂ)))
        = f * Complex.exp (-2 * Complex.I * (θ : ℂ)) -
            2 * (f * starRingEnd ℂ f) * e := by dsimp only [e]; ring
      _ = f * Complex.exp (-2 * Complex.I * (θ : ℂ)) - 2 * e := by rw [hf_conj, mul_one]
  rw [show Complex.exp (2 * Complex.I * (θ : ℂ)) - 2 * f * Complex.exp (-Complex.I * (θ : ℂ)) = g
      from by dsimp only [g]; rw [he2],
    conjReciprocalCubic_def, hfg_conj]
  have hcoeff1 : e ^ 2 - 2 * e * (f * Complex.exp (-2 * Complex.I * (θ : ℂ))) = g := by
    dsimp only [g]
    rw [← hem2]
    calc e ^ 2 - 2 * e * (f * Complex.exp (-Complex.I * (θ : ℂ)) ^ 2)
        = e ^ 2 - 2 * f * (e * Complex.exp (-Complex.I * (θ : ℂ))) *
            Complex.exp (-Complex.I * (θ : ℂ)) := by ring
      _ = e ^ 2 - 2 * f * Complex.exp (-Complex.I * (θ : ℂ)) := by rw [he_mul, mul_one]
  have hcoeff0 : e ^ 2 * (f * Complex.exp (-2 * Complex.I * (θ : ℂ))) = f := by
    rw [← hem2]
    calc e ^ 2 * (f * Complex.exp (-Complex.I * (θ : ℂ)) ^ 2)
        = f * (e * Complex.exp (-Complex.I * (θ : ℂ))) ^ 2 := by ring
      _ = f := by rw [he_mul, one_pow, mul_one]
  calc X ^ 3 + C (f * Complex.exp (-2 * Complex.I * (θ : ℂ)) - 2 * e) * X ^ 2 + C g * X + C f
      = X ^ 3 + C (f * Complex.exp (-2 * Complex.I * (θ : ℂ)) - 2 * e) * X ^ 2 +
          C (e ^ 2 - 2 * e * (f * Complex.exp (-2 * Complex.I * (θ : ℂ)))) * X +
          C (e ^ 2 * (f * Complex.exp (-2 * Complex.I * (θ : ℂ)))) := by
        rw [hcoeff1, hcoeff0]
    _ = (X - C e) ^ 2 * (X + C (f * Complex.exp (-2 * Complex.I * (θ : ℂ)))) := by
        simp only [C_sub, C_mul, C_pow, C_ofNat]; ring

/-- Corollary of `Polynomial.conjReciprocalCubic_deltoid_factor`: every deltoid-boundary cubic has
all its roots on the unit circle. -/
theorem all_roots_norm_eq_one_conjReciprocalCubic_deltoid {f : ℂ} (hf : ‖f‖ = 1) (θ : ℝ) :
    ∀ z : ℂ,
      (conjReciprocalCubic f
        (Complex.exp (2 * Complex.I * (θ : ℂ)) -
          2 * f * Complex.exp (-Complex.I * (θ : ℂ)))).IsRoot z → ‖z‖ = 1 := by
  intro z hz
  rw [conjReciprocalCubic_deltoid_factor hf θ, IsRoot.def, eval_mul, eval_pow, eval_sub, eval_add,
    eval_X, eval_C, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hz
  rcases hz with rfl | h2
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  · have hz_eq : z = -(f * Complex.exp (-2 * Complex.I * (θ : ℂ))) := eq_neg_of_add_eq_zero_left h2
    rw [hz_eq, norm_neg, norm_mul, hf, one_mul,
      show -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- Explicit factorization of `conjReciprocalCubic 1 (g : ℂ)` for real `g`:
`X^3 + g X^2 + g X + 1 = (X + 1) * (X^2 + (g - 1) X + 1)`. -/
theorem conjReciprocalCubic_one_ofReal_eq (g : ℝ) :
    conjReciprocalCubic 1 (g : ℂ) =
      (X + 1) * (X ^ 2 + C ((g - 1 : ℝ) : ℂ) * X + 1) := by
  rw [conjReciprocalCubic_def]
  simp only [one_mul, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one, C_sub, C_1]
  ring

/-- For real `g`, all complex roots of `conjReciprocalCubic 1 (g : ℂ) = X^3 + g X^2 + g X + 1` lie
on the unit circle if and only if `-1 ≤ g ∧ g ≤ 3`. -/
theorem all_roots_norm_eq_one_conjReciprocalCubic_one_ofReal_iff (g : ℝ) :
    (∀ z : ℂ, (conjReciprocalCubic 1 (g : ℂ)).IsRoot z → ‖z‖ = 1) ↔ -1 ≤ g ∧ g ≤ 3 := by
  have hfac : ∀ z : ℂ,
      (conjReciprocalCubic 1 (g : ℂ)).IsRoot z ↔
        z = -1 ∨ (X ^ 2 + C ((g - 1 : ℝ) : ℂ) * X + 1 : ℂ[X]).IsRoot z := fun z ↦ by
    rw [conjReciprocalCubic_one_ofReal_eq, IsRoot.def, eval_mul, mul_eq_zero, eval_add, eval_X,
      eval_one, add_eq_zero_iff_eq_neg, IsRoot.def]
  have hquad_lift : (X ^ 2 + C ((g - 1 : ℝ) : ℂ) * X + 1 : ℂ[X]) =
      (reciprocalLift 1 (X + C (g - 1 : ℝ))).map (algebraMap ℝ ℂ) := by
    rw [reciprocalLift_one]
    have hc1 : (X + C (g - 1 : ℝ) : ℝ[X]).coeff 1 = 1 := by
      simp only [coeff_add, coeff_X, coeff_C]; norm_num
    have hc0 : (X + C (g - 1 : ℝ) : ℝ[X]).coeff 0 = g - 1 := by
      simp only [coeff_add, coeff_X, coeff_C]; norm_num
    rw [hc1, hc0]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hlin_deg : (X + C (g - 1 : ℝ) : ℝ[X]).natDegree = 1 := natDegree_X_add_C (g - 1)
  have hlin0 : (X + C (g - 1 : ℝ) : ℝ[X]) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hlin_deg; exact zero_ne_one hlin_deg
  have hquad_iff :
      (∀ z : ℂ, (X ^ 2 + C ((g - 1 : ℝ) : ℂ) * X + 1 : ℂ[X]).IsRoot z → ‖z‖ = 1) ↔
        -1 ≤ g ∧ g ≤ 3 := by
    rw [hquad_lift, all_roots_norm_eq_one_reciprocalLift_iff hlin0 hlin_deg]
    have hmap_lin : (X + C (g - 1 : ℝ) : ℝ[X]).map (algebraMap ℝ ℂ) = X + C ((g - 1 : ℝ) : ℂ) := by
      simp [Polynomial.map_add]
    rw [hmap_lin]
    constructor
    · intro hall
      have hroot : (X + C ((g - 1 : ℝ) : ℂ) : ℂ[X]).IsRoot (-(g - 1 : ℝ) : ℂ) := by
        rw [IsRoot.def]; simp
      have habs := (hall _ hroot).2
      have hre : (-(g - 1 : ℝ) : ℂ).re = -(g - 1) := by simp
      rw [hre, abs_neg, abs_le] at habs
      constructor <;> linarith
    · rintro ⟨hge, hle⟩ w hw
      rw [IsRoot.def, eval_add, eval_X, eval_C] at hw
      have hw_eq : w = ((-(g - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_neg]; exact eq_neg_of_add_eq_zero_left hw
      rw [hw_eq]
      refine ⟨by simp, ?_⟩
      simp only [Complex.ofReal_re, abs_neg, abs_le]
      constructor <;> linarith
  rw [← hquad_iff]
  constructor
  · intro hall z hz
    exact hall z ((hfac z).mpr (Or.inr hz))
  · intro hq z hz
    rcases (hfac z).mp hz with rfl | hz'
    · simp
    · exact hq z hz'

/-- Positive witness: all complex roots of `conjReciprocalCubic 1 1 = X^3 + X^2 + X + 1` lie on the
unit circle. -/
theorem all_roots_norm_eq_one_conjReciprocalCubic_witness :
    ∀ z : ℂ, (conjReciprocalCubic 1 1).IsRoot z → ‖z‖ = 1 :=
  all_roots_norm_eq_one_conjReciprocalCubic_of_norm_le_one norm_one (by norm_num)

/-- Negative witness: `conjReciprocalCubic 1 4 = X^3 + 4 X^2 + 4 X + 1` does not have all its
complex roots on the unit circle. -/
theorem not_all_roots_norm_eq_one_conjReciprocalCubic_witness :
    ¬ ∀ z : ℂ, (conjReciprocalCubic 1 (4 : ℂ)).IsRoot z → ‖z‖ = 1 := by
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [h4, all_roots_norm_eq_one_conjReciprocalCubic_one_ofReal_iff]
  norm_num

end ConjReciprocalCubic

end Polynomial
