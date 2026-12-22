module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic and Analytic Foundations of Half-Plane Stability

Core algebraic and analytic theory of upper-half-plane stability for univariate (`Polynomial ℂ`)
and multivariate (`MvPolynomial ι ℂ`) complex polynomials, independent of Hurwitz's theorem.
A nonzero polynomial is *(upper) half-plane stable* if it has no zero with all coordinates in the
open upper half-plane `{z : ℂ | 0 < z.im}`.

## Main declarations

* **Univariate (`Polynomial`)**: `Polynomial.IsHalfPlaneStable`, `isHalfPlaneStable_iff_forall`,
  `isHalfPlaneStable_iff_roots_im_nonpos`, `isHalfPlaneStable_mul_iff`, `isHalfPlaneStable_pow_iff`,
  `isHalfPlaneStable_prod`, `isHalfPlaneStable_prod_iff`, `isHalfPlaneStable_list_prod`.
* **Logarithmic derivative & Gauss--Lucas**: `Polynomial.eval_derivative_div_eval_eq_sum_roots`,
  `IsHalfPlaneStable.im_eval_derivative_div_eval_nonpos`,
  `IsHalfPlaneStable.im_eval_derivative_div_eval_neg`, `IsHalfPlaneStable.derivative`,
  `IsHalfPlaneStable.add_C_mul_derivative`.
* **Degree-1 & real-rootedness**: `isHalfPlaneStable_linear_iff`,
  `isHalfPlaneStable_linear_iff_div`, `IsHalfPlaneStable.roots_im_eq_zero_of_real`,
  `isHalfPlaneStable_map_real_iff`.
* **Univariate inversion & affine maps**: `Polynomial.negInvRev`, `eval_negInvRev`,
  `IsHalfPlaneStable.negInvRev`, `IsHalfPlaneStable.comp_affine`,
  `isHalfPlaneStable_comp_affine_iff`.
* **Multivariate (`MvPolynomial`)**: `MvPolynomial.IsHalfPlaneStable`,
  `isHalfPlaneStable_unique_iff`, `isHalfPlaneStable_pUnit_iff`, `isHalfPlaneStable_finOne_iff`.
* **Elementary preservers**: `IsHalfPlaneStable.rename`, `isHalfPlaneStable_rename_equiv_iff`,
  `IsHalfPlaneStable.aeval_polynomial`, `IsHalfPlaneStable.aeval_const_X`,
  `MvPolynomial.coordAffine`, `isHalfPlaneStable_coordAffine_iff`, `MvPolynomial.coordSpecialize`,
  `MvPolynomial.coordInvert`, `eval_coordInvert`, `IsHalfPlaneStable.coordInvert`.
* **Slicing & Lieb--Sokal lift**: `MvPolynomial.lineSlice`,
  `isHalfPlaneStable_iff_forall_lineSlice`, `MvPolynomial.coordSlice`, `derivative_coordSlice`,
  `IsHalfPlaneStable.im_eval_pderiv_div_eval_nonpos`, `IsHalfPlaneStable.add_C_mul_pderiv`,
  `IsHalfPlaneStable.add_X_none_mul_pderiv`.
* **Nontrivial witnesses**: `Polynomial.isHalfPlaneStable_X_add_one`,
  `Polynomial.not_isHalfPlaneStable_X_sub_I`, `MvPolynomial.isHalfPlaneStable_X_add_X_finTwo`,
  `MvPolynomial.not_isHalfPlaneStable_X_sub_X_finTwo`.
-/

public section

private lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 := by rintro rfl; simp at hw

private lemma im_inv_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) : (w⁻¹).im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hw) (Complex.normSq_pos.mpr (ne_zero_of_im_pos hw))

private lemma im_neg_inv_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-w⁻¹).im := by
  rw [Complex.neg_im]; exact neg_pos.mpr (im_inv_neg_of_im_pos hw)

private lemma im_neg_inv_nonneg_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (-w⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hw (Complex.normSq_nonneg w)

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma multiset_sum_nonpos {s : Multiset ℝ} (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma multiset_sum_neg {s : Multiset ℝ} (hne : s ≠ 0) (h : ∀ x ∈ s, x < 0) : s.sum < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s _ =>
    rw [Multiset.sum_cons]
    exact add_neg_of_neg_of_nonpos (h a (Multiset.mem_cons_self a s))
      (multiset_sum_nonpos fun x hx ↦ (h x (Multiset.mem_cons_of_mem hx)).le)

private lemma pow_sub_mul_neg_inv_pow {z : ℂ} (hz : z ≠ 0) {k d : ℕ} (hkd : k ≤ d) :
    z ^ d * (-z⁻¹) ^ k = (-1 : ℂ) ^ k * z ^ (d - k) := by
  rw [show (-z⁻¹ : ℂ) = (-1 : ℂ) * z⁻¹ by ring, mul_pow, inv_pow,
    show z ^ d = z ^ (d - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hkd]]
  field_simp [pow_ne_zero k hz]

namespace Polynomial

variable {p q : Polynomial ℂ}

/-! ### Univariate Half-Plane Stability -/

/-- A univariate complex polynomial `p` is (upper) half-plane stable if it is nonzero and has no
root in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def IsHalfPlaneStable (p : Polynomial ℂ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

theorem isHalfPlaneStable_def (p : Polynomial ℂ) :
    p.IsHalfPlaneStable = (p ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) := by rfl

@[grind =]
theorem isHalfPlaneStable_iff :
    p.IsHalfPlaneStable ↔ p ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0 := by rfl

/-- Nonvanishing on `{z : ℂ | 0 < z.im}` already forces `p ≠ 0` (evaluate at `Complex.I`). -/
theorem isHalfPlaneStable_iff_forall :
    p.IsHalfPlaneStable ↔ ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0 :=
  ⟨fun h ↦ (isHalfPlaneStable_iff.mp h).2,
    fun h ↦ isHalfPlaneStable_iff.mpr ⟨fun h0 ↦ h Complex.I (by simp) (by simp [h0]), h⟩⟩

theorem IsHalfPlaneStable.ne_zero (hp : p.IsHalfPlaneStable) : p ≠ 0 :=
  (isHalfPlaneStable_iff.mp hp).1

theorem IsHalfPlaneStable.eval_ne_zero (hp : p.IsHalfPlaneStable) {z : ℂ} (hz : 0 < z.im) :
    p.eval z ≠ 0 := (isHalfPlaneStable_iff.mp hp).2 z hz

@[simp] theorem not_isHalfPlaneStable_zero : ¬ (0 : Polynomial ℂ).IsHalfPlaneStable :=
  fun h ↦ h.ne_zero rfl

@[simp, grind =] theorem isHalfPlaneStable_C_iff {c : ℂ} : (C c).IsHalfPlaneStable ↔ c ≠ 0 := by
  rw [isHalfPlaneStable_iff_forall]
  exact ⟨fun h hc ↦ h Complex.I (by simp) (by simp [hc]), fun hc _ _ ↦ by simpa using hc⟩

@[simp] theorem isHalfPlaneStable_one : (1 : Polynomial ℂ).IsHalfPlaneStable := by
  simpa using isHalfPlaneStable_C_iff.mpr one_ne_zero

@[simp] theorem isHalfPlaneStable_X : (X : Polynomial ℂ).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun _ hz ↦ by simpa using ne_zero_of_im_pos hz

@[simp, grind =] theorem isHalfPlaneStable_X_sub_C_iff {w : ℂ} :
    (X - C w).IsHalfPlaneStable ↔ w.im ≤ 0 := by
  rw [isHalfPlaneStable_iff_forall]
  refine ⟨fun h ↦ ?_, fun hw z hz heq ↦ ?_⟩
  · by_contra hlt; push Not at hlt; exact h w hlt (by simp)
  · have hzw : z = w := sub_eq_zero.mp (by simpa using heq)
    rw [hzw] at hz; exact not_lt_of_ge hw hz

@[simp, grind =] theorem isHalfPlaneStable_mul_iff :
    (p * q).IsHalfPlaneStable ↔ p.IsHalfPlaneStable ∧ q.IsHalfPlaneStable := by
  simp_rw [isHalfPlaneStable_iff_forall, eval_mul, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun ⟨hp, hq⟩ z hz ↦ ⟨hp z hz, hq z hz⟩⟩

theorem IsHalfPlaneStable.of_dvd (hp : p.IsHalfPlaneStable) (hdvd : q ∣ p) :
    q.IsHalfPlaneStable := by obtain ⟨r, rfl⟩ := hdvd; exact (isHalfPlaneStable_mul_iff.mp hp).1

theorem IsHalfPlaneStable.pow (hp : p.IsHalfPlaneStable) (n : ℕ) : (p ^ n).IsHalfPlaneStable := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ]; exact isHalfPlaneStable_mul_iff.mpr ⟨ih, hp⟩

/-- For a positive exponent `n`, `p ^ n` is half-plane stable if and only if `p` is. -/
theorem isHalfPlaneStable_pow_iff {n : ℕ} (hn : n ≠ 0) :
    (p ^ n).IsHalfPlaneStable ↔ p.IsHalfPlaneStable := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨fun h ↦ h.of_dvd (dvd_pow_self p (Nat.succ_ne_zero k)), fun hp ↦ hp.pow (k + 1)⟩

/-- A finite product of half-plane stable univariate polynomials is half-plane stable. -/
theorem isHalfPlaneStable_prod {ι : Type*} {s : Finset ι} {f : ι → Polynomial ℂ}
    (h : ∀ i ∈ s, (f i).IsHalfPlaneStable) : (∏ i ∈ s, f i).IsHalfPlaneStable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact isHalfPlaneStable_mul_iff.mpr
      ⟨h a (Finset.mem_insert_self a t), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

/-- A finite product `∏ i ∈ s, f i` is half-plane stable iff every factor `f i` (`i ∈ s`) is. -/
theorem isHalfPlaneStable_prod_iff {ι : Type*} {s : Finset ι} {f : ι → Polynomial ℂ} :
    (∏ i ∈ s, f i).IsHalfPlaneStable ↔ ∀ i ∈ s, (f i).IsHalfPlaneStable := by
  classical
  refine ⟨fun hprod i hi ↦ ?_, isHalfPlaneStable_prod⟩
  rw [← Finset.mul_prod_erase s f hi, isHalfPlaneStable_mul_iff] at hprod
  exact hprod.1

/-- A list product of half-plane stable univariate polynomials is half-plane stable. -/
theorem isHalfPlaneStable_list_prod {l : List (Polynomial ℂ)}
    (h : ∀ p ∈ l, p.IsHalfPlaneStable) : l.prod.IsHalfPlaneStable := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact isHalfPlaneStable_mul_iff.mpr
      ⟨h p List.mem_cons_self, ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)⟩

theorem IsHalfPlaneStable.im_le_zero_of_mem_roots (hp : p.IsHalfPlaneStable) {r : ℂ}
    (hr : r ∈ p.roots) : r.im ≤ 0 := by
  by_contra hlt; push Not at hlt; exact hp.eval_ne_zero hlt (isRoot_of_mem_roots hr)

/-- A nonzero univariate complex polynomial is half-plane stable iff every root has `r.im ≤ 0`. -/
theorem isHalfPlaneStable_iff_roots_im_nonpos (hp : p ≠ 0) :
    p.IsHalfPlaneStable ↔ ∀ r ∈ p.roots, r.im ≤ 0 :=
  ⟨fun h _ hr ↦ h.im_le_zero_of_mem_roots hr, fun h ↦ isHalfPlaneStable_iff.mpr
    ⟨hp, fun z hz heval ↦ not_lt_of_ge (h z ((mem_roots hp).mpr heval)) hz⟩⟩

/-! ### Logarithmic Derivative and Gauss--Lucas Preservation -/

/-- Partial-fraction expansion of the logarithmic derivative at any non-root `z`. -/
theorem eval_derivative_div_eval_eq_sum_roots {z : ℂ} (hz : p.eval z ≠ 0) :
    p.derivative.eval z / p.eval z = (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
  simpa only [one_div] using (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz

/-- Logarithmic derivative partial-fraction identity for a half-plane stable polynomial. -/
theorem IsHalfPlaneStable.eval_derivative_div_eval_eq_sum_roots (hp : p.IsHalfPlaneStable)
    {z : ℂ} (hz : 0 < z.im) :
    p.derivative.eval z / p.eval z = (p.roots.map fun r ↦ (z - r)⁻¹).sum :=
  Polynomial.eval_derivative_div_eval_eq_sum_roots (hp.eval_ne_zero hz)

/-- The logarithmic derivative of a half-plane stable polynomial has nonpositive imaginary part on
the open upper half-plane. -/
theorem IsHalfPlaneStable.im_eval_derivative_div_eval_nonpos (hp : p.IsHalfPlaneStable)
    {z : ℂ} (hz : 0 < z.im) : (p.derivative.eval z / p.eval z).im ≤ 0 := by
  rw [hp.eval_derivative_div_eval_eq_sum_roots hz, im_multiset_sum, Multiset.map_map]
  refine multiset_sum_nonpos fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  have hzr : 0 < (z - r).im := by rw [Complex.sub_im]; linarith [hp.im_le_zero_of_mem_roots hr]
  exact (im_inv_neg_of_im_pos hzr).le

/-- The logarithmic derivative of a nonconstant half-plane stable polynomial has strictly negative
imaginary part on the open upper half-plane. -/
theorem IsHalfPlaneStable.im_eval_derivative_div_eval_neg (hp : p.IsHalfPlaneStable)
    (hdeg : 0 < p.natDegree) {z : ℂ} (hz : 0 < z.im) :
    (p.derivative.eval z / p.eval z).im < 0 := by
  rw [hp.eval_derivative_div_eval_eq_sum_roots hz, im_multiset_sum, Multiset.map_map]
  have hcard : Multiset.card p.roots = p.natDegree :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hne : (p.roots.map (Complex.im ∘ fun r ↦ (z - r)⁻¹)) ≠ 0 := fun h ↦ by
    have : Multiset.card p.roots = 0 := by simpa using congrArg Multiset.card h
    omega
  refine multiset_sum_neg hne fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  have hzr : 0 < (z - r).im := by rw [Complex.sub_im]; linarith [hp.im_le_zero_of_mem_roots hr]
  exact im_inv_neg_of_im_pos hzr

/-- Gauss--Lucas preservation: the derivative of a half-plane stable polynomial is half-plane
stable whenever it is nonzero. -/
theorem IsHalfPlaneStable.derivative (hp : p.IsHalfPlaneStable) (hp' : p.derivative ≠ 0) :
    p.derivative.IsHalfPlaneStable := by
  have hdeg : 0 < p.natDegree := by
    by_contra h0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), derivative_C] at hp'
    exact hp' rfl
  refine isHalfPlaneStable_iff.mpr ⟨hp', fun z hz hdz ↦ ?_⟩
  have hneg := hp.im_eval_derivative_div_eval_neg hdeg hz
  rw [hdz, zero_div, Complex.zero_im] at hneg; exact lt_irrefl 0 hneg

/-- For any half-plane stable `p` and `t : ℂ` with `0 ≤ t.im`, the differential perturbation
`p + C t * p.derivative` is half-plane stable. -/
theorem IsHalfPlaneStable.add_C_mul_derivative (hp : p.IsHalfPlaneStable) {t : ℂ}
    (ht : 0 ≤ t.im) : (p + C t * p.derivative).IsHalfPlaneStable := by
  refine isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
  rw [eval_add, eval_mul, eval_C] at hzero
  have hpz := hp.eval_ne_zero hz
  by_cases hdeg : p.natDegree = 0
  · have hdz : p.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C]
    rw [hdz, eval_zero, mul_zero, add_zero] at hzero; exact hpz hzero
  · by_cases ht0 : t = 0
    · rw [ht0, zero_mul, add_zero] at hzero; exact hpz hzero
    · have hratio : p.derivative.eval z / p.eval z = -t⁻¹ := by
        have h1 : t * p.derivative.eval z = -p.eval z := eq_neg_of_add_eq_zero_right hzero
        field_simp [ht0, hpz]; linear_combination h1
      have hlt := hp.im_eval_derivative_div_eval_neg (Nat.pos_of_ne_zero hdeg) hz
      rw [hratio] at hlt; exact not_lt_of_ge (im_neg_inv_nonneg_of_im_nonneg ht) hlt

/-! ### Degree-1 Criterion and Real-Rootedness -/

/-- A degree-$1$ polynomial `C a + C b * X` (`b ≠ 0`) is half-plane stable iff `(-a / b).im ≤ 0`. -/
theorem isHalfPlaneStable_linear_iff {a b : ℂ} (hb : b ≠ 0) :
    (C a + C b * X).IsHalfPlaneStable ↔ (-a / b).im ≤ 0 := by
  have hfac : C a + C b * X = C b * (X - C (-a / b)) := by
    rw [mul_sub, ← C_mul, show b * (-a / b) = -a by field_simp [hb], map_neg]; ring
  rw [hfac, isHalfPlaneStable_mul_iff, isHalfPlaneStable_C_iff, isHalfPlaneStable_X_sub_C_iff]
  exact and_iff_right hb

/-- Equivalent degree-$1$ criterion in terms of `0 ≤ (a / b).im`. -/
theorem isHalfPlaneStable_linear_iff_div {a b : ℂ} (hb : b ≠ 0) :
    (C a + C b * X).IsHalfPlaneStable ↔ 0 ≤ (a / b).im := by
  rw [isHalfPlaneStable_linear_iff hb, neg_div, Complex.neg_im, neg_nonpos]

/-- Every complex root of a half-plane stable real-coefficient polynomial is real (`r.im = 0`). -/
theorem IsHalfPlaneStable.roots_im_eq_zero_of_real {r : Polynomial ℝ}
    (hr : (r.map (algebraMap ℝ ℂ)).IsHalfPlaneStable) :
    ∀ z ∈ (r.map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
  intro z hz
  have haeval : aeval z r = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact isRoot_of_mem_roots hz
  have hconj : (r.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
    rw [← eval₂_eq_eval_map, ← aeval_def, Polynomial.aeval_conj, haeval, map_zero]
  have hge : 0 ≤ z.im := by
    simpa [Complex.conj_im] using hr.im_le_zero_of_mem_roots ((mem_roots hr.ne_zero).mpr hconj)
  exact le_antisymm (hr.im_le_zero_of_mem_roots hz) hge

/-- A nonzero real-coefficient polynomial is half-plane stable over `ℂ` iff all its complex roots
are real. -/
theorem isHalfPlaneStable_map_real_iff {r : Polynomial ℝ} (hr : r ≠ 0) :
    (r.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ↔
      ∀ z ∈ (r.map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
  have hmap : r.map (algebraMap ℝ ℂ) ≠ 0 := fun h ↦
    hr (map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (by simpa using h))
  exact ⟨fun h ↦ h.roots_im_eq_zero_of_real,
    fun h ↦ (isHalfPlaneStable_iff_roots_im_nonpos hmap).mpr fun z hz ↦ (h z hz).le⟩

/-! ### Univariate Signed Inversion and Affine Substitutions -/

/-- Degree-`d` signed reciprocal inversion `z ↦ z ^ d * p(-z⁻¹)` of `p : Polynomial ℂ`. -/
noncomputable def negInvRev (d : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k * (-1 : ℂ) ^ k) * X ^ (d - k)

theorem negInvRev_def (d : ℕ) (p : Polynomial ℂ) :
    negInvRev d p =
      ∑ k ∈ Finset.range (d + 1), C (p.coeff k * (-1 : ℂ) ^ k) * X ^ (d - k) := by rfl

/-- Coefficient formula for `Polynomial.negInvRev`. -/
theorem coeff_negInvRev (d : ℕ) (p : Polynomial ℂ) (j : ℕ) :
    (negInvRev d p).coeff j = if j ≤ d then p.coeff (d - j) * (-1 : ℂ) ^ (d - j) else 0 := by
  rw [negInvRev_def, finsetSum_coeff]
  rw [Finset.sum_congr rfl fun k _ ↦ coeff_C_mul_X_pow _ _ _]
  simp_rw [eq_comm (a := j)]
  split_ifs with hjd
  · rw [Finset.sum_eq_single (d - j)]
    · simp [Nat.sub_sub_self hjd]
    · intro k hk hne
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); exact ite_eq_right (by omega)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact Finset.sum_eq_zero fun k hk ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); exact ite_eq_right (by omega)

theorem natDegree_negInvRev_le (d : ℕ) (p : Polynomial ℂ) : (negInvRev d p).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ by
    rw [coeff_negInvRev, ite_eq_right (not_le_of_gt hj)]

@[simp, grind =] theorem negInvRev_zero (d : ℕ) : negInvRev d 0 = 0 := by
  ext j; simp [coeff_negInvRev]

@[simp, grind =] theorem negInvRev_C (d : ℕ) (c : ℂ) : negInvRev d (C c) = C c * X ^ d := by
  ext j; rw [coeff_negInvRev, coeff_C_mul_X_pow]
  by_cases hjd : j ≤ d
  · by_cases hje : j = d
    · subst hje; simp
    · simp [hjd, hje, coeff_C, show d - j ≠ 0 by omega]
  · simp [hjd, show j ≠ d by omega]

theorem negInvRev_eq_zero_iff {d : ℕ} (hd : p.natDegree ≤ d) : negInvRev d p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact negInvRev_zero d⟩
  ext k
  by_cases hkd : k ≤ d
  · have hk0 := congrArg (fun r ↦ r.coeff (d - k)) h
    rw [coeff_negInvRev, ite_eq_left (Nat.sub_le d k), Nat.sub_sub_self hkd, coeff_zero] at hk0
    exact (mul_eq_zero.mp hk0).resolve_right (pow_ne_zero k (by norm_num))
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (lt_of_not_ge hkd))

/-- Evaluation identity: for `p.natDegree ≤ d` and `z ≠ 0`,
`(negInvRev d p).eval z = z ^ d * p.eval (-z⁻¹)`. -/
theorem eval_negInvRev {d : ℕ} (hd : p.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (negInvRev d p).eval z = z ^ d * p.eval (-z⁻¹) := by
  rw [negInvRev_def, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  linear_combination -p.coeff k * pow_sub_mul_neg_inv_pow hz hkd

/-- Signed reciprocal inversion preserves univariate half-plane stability. -/
theorem IsHalfPlaneStable.negInvRev {d : ℕ} (hp : p.IsHalfPlaneStable) (hd : p.natDegree ≤ d) :
    (Polynomial.negInvRev d p).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
    have hzne := ne_zero_of_im_pos hz
    rw [eval_negInvRev hd hzne]
    exact mul_ne_zero (pow_ne_zero d hzne) (hp.eval_ne_zero (im_neg_inv_pos_of_im_pos hz))

/-- Positive real scaling and closed upper-half-plane translation preserve univariate half-plane
stability. -/
theorem IsHalfPlaneStable.comp_affine (hp : p.IsHalfPlaneStable) {a : ℝ} (ha : 0 < a) {b : ℂ}
    (hb : 0 ≤ b.im) : (p.comp (C (a : ℂ) * X + C b)).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
    rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
    refine hp.eval_ne_zero ?_
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos ha hz) hb

/-- Positive real scaling and real translation act as an exact equivalence on univariate
half-plane stability. -/
theorem isHalfPlaneStable_comp_affine_iff {a : ℝ} (ha : 0 < a) {b : ℂ} (hb : b.im = 0) :
    (p.comp (C (a : ℂ) * X + C b)).IsHalfPlaneStable ↔ p.IsHalfPlaneStable := by
  refine ⟨fun h ↦ ?_, fun hp ↦ hp.comp_affine ha hb.ge⟩
  have hb' : 0 ≤ (-(a⁻¹ : ℝ) * b).im := by
    have : (-(a⁻¹ : ℝ) * b).im = 0 := by
      rw [Complex.mul_im, Complex.neg_im, Complex.ofReal_im, Complex.neg_re, Complex.ofReal_re, hb]
      ring
    exact this.ge
  have hcomp := h.comp_affine (inv_pos.mpr ha) hb'
  have hlin : (C (a : ℂ) * X + C b).comp (C ((a⁻¹ : ℝ) : ℂ) * X + C (-(a⁻¹ : ℝ) * b)) = X := by
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]; push_cast
    rw [mul_inv_cancel₀ ha0, show (a : ℂ) * (-(a : ℂ)⁻¹ * b) = -b by field_simp [ha0],
      C_1, one_mul, map_neg, add_assoc, neg_add_cancel, add_zero]
  rwa [comp_assoc, hlin, comp_X] at hcomp

/-! ### Univariate Nontrivial Witnesses -/

/-- Witness of a nontrivial univariate half-plane stable polynomial: `X + 1`. -/
theorem isHalfPlaneStable_X_add_one : (X + 1 : Polynomial ℂ).IsHalfPlaneStable := by
  rw [show (X + 1 : Polynomial ℂ) = X - C (-1) by rw [map_neg, map_one, sub_neg_eq_add],
    isHalfPlaneStable_X_sub_C_iff]
  simp

/-- Witness of a nonzero univariate polynomial that is not half-plane stable: `X - I`. -/
theorem not_isHalfPlaneStable_X_sub_I : ¬ (X - C Complex.I : Polynomial ℂ).IsHalfPlaneStable := by
  rw [isHalfPlaneStable_X_sub_C_iff]; simp

end Polynomial

namespace MvPolynomial

variable {ι κ : Type*} {f g : MvPolynomial ι ℂ}

private lemma update_sub_update (n : ι →₀ ℕ) (i : ι) {d : ℕ} (hnd : n i ≤ d) :
    (n.update i (d - n i)).update i (d - (n.update i (d - n i)) i) = n := by
  classical
  ext j; by_cases hji : j = i
  · subst hji; simp [Nat.sub_sub_self hnd]
  · simp [hji]

private lemma eq_update_sub_of_update_eq {m n : ι →₀ ℕ} {i : ι} {d : ℕ} (hmi : m i ≤ d)
    (heq : m.update i (d - m i) = n) : m = n.update i (d - n i) := by
  classical
  ext j; by_cases hji : j = i
  · subst hji
    have hi := DFunLike.congr_fun heq j
    simp only [Finsupp.update_apply, ↓reduceIte] at hi
    rw [Finsupp.update_apply, ite_eq_left rfl]; omega
  · have hj := DFunLike.congr_fun heq j
    simp only [Finsupp.update_apply, ite_eq_right hji] at hj
    rw [Finsupp.update_apply, ite_eq_right hji]; exact hj

/-! ### Multivariate Half-Plane Stability -/

/-- A multivariate complex polynomial `f : MvPolynomial ι ℂ` is (upper) half-plane stable if it
is nonzero and does not vanish whenever every coordinate lies in `{z : ℂ | 0 < z.im}`. -/
def IsHalfPlaneStable (f : MvPolynomial ι ℂ) : Prop :=
  f ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z f ≠ 0

theorem isHalfPlaneStable_def (f : MvPolynomial ι ℂ) :
    f.IsHalfPlaneStable =
      (f ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z f ≠ 0) := by rfl

@[grind =]
theorem isHalfPlaneStable_iff :
    f.IsHalfPlaneStable ↔
      f ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z f ≠ 0 := by rfl

/-- Nonvanishing on `{z | ∀ i, 0 < (z i).im}` already forces `f ≠ 0` (evaluate at `Complex.I`). -/
theorem isHalfPlaneStable_iff_forall :
    f.IsHalfPlaneStable ↔ ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z f ≠ 0 :=
  ⟨fun h ↦ (isHalfPlaneStable_iff.mp h).2, fun h ↦ isHalfPlaneStable_iff.mpr
    ⟨fun h0 ↦ h (fun _ ↦ Complex.I) (fun _ ↦ by simp) (by simp [h0]), h⟩⟩

theorem IsHalfPlaneStable.ne_zero (hf : f.IsHalfPlaneStable) : f ≠ 0 :=
  (isHalfPlaneStable_iff.mp hf).1

theorem IsHalfPlaneStable.eval_ne_zero (hf : f.IsHalfPlaneStable) {z : ι → ℂ}
    (hz : ∀ i, 0 < (z i).im) : MvPolynomial.eval z f ≠ 0 := (isHalfPlaneStable_iff.mp hf).2 z hz

@[simp] theorem not_isHalfPlaneStable_zero : ¬ (0 : MvPolynomial ι ℂ).IsHalfPlaneStable :=
  fun h ↦ h.ne_zero rfl

@[simp, grind =] theorem isHalfPlaneStable_C_iff {c : ℂ} :
    (C c : MvPolynomial ι ℂ).IsHalfPlaneStable ↔ c ≠ 0 := by
  rw [isHalfPlaneStable_iff_forall]
  exact ⟨fun h hc ↦ h (fun _ ↦ Complex.I) (fun _ ↦ by simp) (by simp [hc]),
    fun hc _ _ ↦ by simpa using hc⟩

@[simp] theorem isHalfPlaneStable_one : (1 : MvPolynomial ι ℂ).IsHalfPlaneStable := by
  simpa using (isHalfPlaneStable_C_iff (ι := ι) (c := 1)).mpr one_ne_zero

@[simp] theorem isHalfPlaneStable_X (i : ι) : (X i : MvPolynomial ι ℂ).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun _ hz ↦ by simpa using ne_zero_of_im_pos (hz i)

@[simp, grind =] theorem isHalfPlaneStable_monomial_iff {s : ι →₀ ℕ} {c : ℂ} :
    (monomial s c : MvPolynomial ι ℂ).IsHalfPlaneStable ↔ c ≠ 0 := by
  refine ⟨fun h hc ↦ h.ne_zero (by simp [hc]),
    fun hc ↦ isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_⟩
  rw [eval_monomial]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero (s i) (ne_zero_of_im_pos (hz i)))

@[simp, grind =] theorem isHalfPlaneStable_mul_iff :
    (f * g).IsHalfPlaneStable ↔ f.IsHalfPlaneStable ∧ g.IsHalfPlaneStable := by
  simp_rw [isHalfPlaneStable_iff_forall, map_mul, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun ⟨hf, hg⟩ z hz ↦ ⟨hf z hz, hg z hz⟩⟩

theorem IsHalfPlaneStable.of_dvd (hf : f.IsHalfPlaneStable) (hdvd : g ∣ f) :
    g.IsHalfPlaneStable := by obtain ⟨r, rfl⟩ := hdvd; exact (isHalfPlaneStable_mul_iff.mp hf).1

theorem IsHalfPlaneStable.pow (hf : f.IsHalfPlaneStable) (n : ℕ) : (f ^ n).IsHalfPlaneStable := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ]; exact isHalfPlaneStable_mul_iff.mpr ⟨ih, hf⟩

/-- For a positive exponent `n`, `f ^ n` is half-plane stable if and only if `f` is. -/
theorem isHalfPlaneStable_pow_iff {n : ℕ} (hn : n ≠ 0) :
    (f ^ n).IsHalfPlaneStable ↔ f.IsHalfPlaneStable := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨fun h ↦ h.of_dvd (dvd_pow_self f (Nat.succ_ne_zero k)), fun hf ↦ hf.pow (k + 1)⟩

/-! ### Univariate Bridges -/

/-- For any `[Unique ι]`, `MvPolynomial.uniqueAlgEquiv ℂ ι` identifies multivariate and univariate
half-plane stability. -/
theorem isHalfPlaneStable_unique_iff [Unique ι] (f : MvPolynomial ι ℂ) :
    (uniqueAlgEquiv ℂ ι f).IsHalfPlaneStable ↔ f.IsHalfPlaneStable := by
  rw [Polynomial.isHalfPlaneStable_iff_forall, isHalfPlaneStable_iff_forall]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hev : eval z f = (uniqueAlgEquiv ℂ ι f).eval (z default) :=
      (eval₂_uniqueAlgEquiv (R := ℂ) (S := ℂ) (φ := RingHom.id ℂ) (a := z) (f := f)).symm
    rw [hev]; exact h (z default) (hz default)
  · have hev : (uniqueAlgEquiv ℂ ι f).eval z = eval (fun _ ↦ z) f :=
      eval₂_const_uniqueAlgEquiv (R := ℂ) (S := ℂ) (φ := RingHom.id ℂ) (a := z) (f := f)
    rw [hev]; exact h (fun _ ↦ z) fun _ ↦ hz

theorem isHalfPlaneStable_unique_symm_iff [Unique ι] (p : Polynomial ℂ) :
    ((uniqueAlgEquiv ℂ ι).symm p).IsHalfPlaneStable ↔ p.IsHalfPlaneStable := by
  rw [← isHalfPlaneStable_unique_iff, AlgEquiv.apply_symm_apply]

/-- Specialization of the univariate bridge to `PUnit`. -/
theorem isHalfPlaneStable_pUnit_iff (f : MvPolynomial PUnit ℂ) :
    (uniqueAlgEquiv ℂ PUnit f).IsHalfPlaneStable ↔ f.IsHalfPlaneStable :=
  isHalfPlaneStable_unique_iff f

/-- Specialization of the univariate bridge to `Fin 1`. -/
theorem isHalfPlaneStable_finOne_iff (f : MvPolynomial (Fin 1) ℂ) :
    (uniqueAlgEquiv ℂ (Fin 1) f).IsHalfPlaneStable ↔ f.IsHalfPlaneStable :=
  isHalfPlaneStable_unique_iff f

/-! ### Elementary Algebraic Stability Preservers -/

/-- Variable renaming (including permutation and diagonalization) preserves half-plane stability
unconditionally: evaluating at `fun _ ↦ Complex.I` guarantees `rename g f ≠ 0`. -/
theorem IsHalfPlaneStable.rename (hf : f.IsHalfPlaneStable) (φ : ι → κ) :
    (MvPolynomial.rename φ f).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
    rw [eval_rename]; exact hf.eval_ne_zero fun i ↦ hz (φ i)

/-- Bijective variable renaming is an exact equivalence on half-plane stability. -/
theorem isHalfPlaneStable_rename_equiv_iff (e : ι ≃ κ) (f : MvPolynomial ι ℂ) :
    (MvPolynomial.rename e f).IsHalfPlaneStable ↔ f.IsHalfPlaneStable := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.rename e⟩
  have hback := h.rename e.symm
  rwa [rename_rename, e.symm_comp_self, rename_id] at hback

/-- Univariate specialization along any tuple `φ : ι → Polynomial ℂ` mapping the open upper
half-plane into `{z : ι → ℂ | ∀ i, 0 < (z i).im}` preserves half-plane stability. -/
theorem IsHalfPlaneStable.aeval_polynomial (hf : f.IsHalfPlaneStable) {φ : ι → Polynomial ℂ}
    (hφ : ∀ z : ℂ, 0 < z.im → ∀ i, 0 < ((φ i).eval z).im) :
    (MvPolynomial.aeval φ f).IsHalfPlaneStable :=
  Polynomial.isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
    have hev : (MvPolynomial.aeval φ f).eval z = eval (fun i ↦ (φ i).eval z) f := by
      rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply φ (Polynomial.aeval z) f]
      simp [Polynomial.coe_aeval_eq_eval, aeval_eq_eval]
    rw [hev]
    exact hf.eval_ne_zero (hφ z hz)

/-- Diagonal univariate specialization (`X i ↦ Polynomial.X` for all `i : ι`) preserves
half-plane stability. -/
theorem IsHalfPlaneStable.aeval_const_X (hf : f.IsHalfPlaneStable) :
    (MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℂ)) f).IsHalfPlaneStable :=
  hf.aeval_polynomial fun _ hz _ ↦ by simpa using hz

/-- Coordinatewise affine substitution `X i ↦ a i * X i + b i` as a `ℂ`-algebra endomorphism. -/
noncomputable def coordAffine (a : ι → ℝ) (b : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (fun i ↦ C (a i : ℂ) * X i + C (b i))

theorem coordAffine_def (a : ι → ℝ) (b : ι → ℂ) (f : MvPolynomial ι ℂ) :
    coordAffine a b f = aeval (fun i ↦ C (a i : ℂ) * X i + C (b i)) f := by rfl

@[simp, grind =] theorem coordAffine_X (a : ι → ℝ) (b : ι → ℂ) (i : ι) :
    coordAffine a b (X i) = C (a i : ℂ) * X i + C (b i) := by simp [coordAffine_def]

@[simp, grind =] theorem eval_coordAffine (a : ι → ℝ) (b : ι → ℂ) (f : MvPolynomial ι ℂ)
    (z : ι → ℂ) : eval z (coordAffine a b f) = eval (fun i ↦ (a i : ℂ) * z i + b i) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2] | mul_X _ _ h => simp [h]

theorem coordAffine_id (f : MvPolynomial ι ℂ) : coordAffine (fun _ ↦ 1) (fun _ ↦ 0) f = f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2] | mul_X _ _ h => simp [h]

theorem coordAffine_comp (a₁ a₂ : ι → ℝ) (b₁ b₂ : ι → ℂ) (f : MvPolynomial ι ℂ) :
    coordAffine a₁ b₁ (coordAffine a₂ b₂ f) =
      coordAffine (fun i ↦ a₂ i * a₁ i) (fun i ↦ (a₂ i : ℂ) * b₁ i + b₂ i) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ h1 h2 => simp [h1, h2]
  | mul_X _ _ h => simp [h, mul_add, add_assoc, mul_left_comm, mul_comm]

/-- Positive real scaling and closed upper-half-plane shifts preserve half-plane stability. -/
theorem IsHalfPlaneStable.coordAffine (hf : f.IsHalfPlaneStable) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : ι → ℂ} (hb : ∀ i, 0 ≤ (b i).im) : (MvPolynomial.coordAffine a b f).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
    rw [eval_coordAffine]
    refine hf.eval_ne_zero fun i ↦ ?_
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos (ha i) (hz i)) (hb i)

/-- Positive real scaling and real translation act as an exact equivalence on half-plane
stability. -/
theorem isHalfPlaneStable_coordAffine_iff {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : ι → ℂ}
    (hb : ∀ i, (b i).im = 0) : (coordAffine a b f).IsHalfPlaneStable ↔ f.IsHalfPlaneStable := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.coordAffine ha fun i ↦ (hb i).ge⟩
  have hb' : ∀ i, 0 ≤ (-(a i : ℂ)⁻¹ * b i).im := fun i ↦ by
    have : (-(a i : ℂ)⁻¹ * b i).im = 0 := by
      rw [Complex.mul_im, Complex.neg_im, ← Complex.ofReal_inv, Complex.ofReal_im,
        Complex.neg_re, Complex.ofReal_re, hb i]
      ring
    exact this.ge
  have hcomp := h.coordAffine (fun i ↦ inv_pos.mpr (ha i)) hb'
  rw [coordAffine_comp] at hcomp
  have h1 : (fun i ↦ a i * (a i)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (ha i).ne'
  have h2 : (fun i ↦ (a i : ℂ) * (-(a i : ℂ)⁻¹ * b i) + b i) = fun _ ↦ (0 : ℂ) :=
    funext fun i ↦ by
      have hai : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i).ne'
      field_simp [hai]; ring
  rwa [h1, h2, coordAffine_id] at hcomp

section DecidableCoord

variable [DecidableEq ι]

/-- Coordinate specialization fixing variable `i` to `w : ℂ`, as a `ℂ`-algebra endomorphism. -/
noncomputable def coordSpecialize (i : ι) (w : ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (Function.update (fun j ↦ X j) i (C w))

theorem coordSpecialize_def (i : ι) (w : ℂ) (f : MvPolynomial ι ℂ) :
    coordSpecialize i w f = aeval (Function.update (fun j ↦ X j) i (C w)) f := by rfl

@[simp, grind =] theorem coordSpecialize_X_self (i : ι) (w : ℂ) :
    coordSpecialize i w (X i) = C w := by simp [coordSpecialize_def]

theorem coordSpecialize_X_of_ne {i j : ι} (h : j ≠ i) (w : ℂ) :
    coordSpecialize i w (X j) = X j := by simp [coordSpecialize_def, h]

@[simp, grind =] theorem eval_coordSpecialize (i : ι) (w : ℂ) (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (coordSpecialize i w f) = eval (Function.update z i w) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2]
  | mul_X _ j h =>
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [h, coordSpecialize_X_of_ne hji, hji]

/-- Strict upper-half-plane specialization preserves multivariate half-plane stability
unconditionally (`coordSpecialize i w f ≠ 0` holds automatically). -/
theorem IsHalfPlaneStable.coordSpecialize (hf : f.IsHalfPlaneStable) (i : ι) {w : ℂ}
    (hw : 0 < w.im) : (MvPolynomial.coordSpecialize i w f).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
    rw [eval_coordSpecialize]
    refine hf.eval_ne_zero fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using hw
    · simpa [hji] using hz j

end DecidableCoord

/-! ### Coordinate Inversion -/

/-- Degree-`d` signed reciprocal inversion in coordinate `i`:
`z ↦ (z i) ^ d * f(Function.update z i (-(z i)⁻¹))`. -/
noncomputable def coordInvert (i : ι) (d : ℕ) (f : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ m ∈ f.support, monomial (m.update i (d - m i)) (f.coeff m * (-1 : ℂ) ^ (m i))

theorem coordInvert_def (i : ι) (d : ℕ) (f : MvPolynomial ι ℂ) :
    coordInvert i d f =
      ∑ m ∈ f.support, monomial (m.update i (d - m i)) (f.coeff m * (-1 : ℂ) ^ (m i)) := by rfl

@[simp, grind =] theorem coordInvert_zero (i : ι) (d : ℕ) : coordInvert i d 0 = 0 := by
  simp [coordInvert_def]

@[simp, grind =] theorem coordInvert_C (i : ι) (d : ℕ) (c : ℂ) :
    coordInvert i d (C c) = C c * X i ^ d := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [coordInvert_def, show (C c : MvPolynomial ι ℂ).support = {0} by
      rw [C_apply, support_monomial, ite_eq_right hc], Finset.sum_singleton]
    simp [Finsupp.zero_update, monomial_eq, Finsupp.prod_single_index]

theorem degreeOf_coordInvert_le (i : ι) (d : ℕ) (f : MvPolynomial ι ℂ) :
    (coordInvert i d f).degreeOf i ≤ d := by
  classical
  rw [coordInvert_def]
  refine le_trans (degreeOf_sum_le i f.support _) (Finset.sup_le fun m _ ↦ ?_)
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun n hn ↦ ?_
  have hnm := Finset.mem_singleton.mp (support_monomial_subset hn)
  subst hnm; simp only [Finsupp.update_apply, ↓reduceIte]; exact Nat.sub_le d (m i)

/-- Coefficient formula for `coordInvert i d f` when `f.degreeOf i ≤ d`. -/
theorem coeff_coordInvert {i : ι} {d : ℕ} (hd : f.degreeOf i ≤ d) (n : ι →₀ ℕ) :
    (coordInvert i d f).coeff n =
      if n i ≤ d then f.coeff (n.update i (d - n i)) * (-1 : ℂ) ^ (d - n i) else 0 := by
  classical
  rw [coordInvert_def, coeff_sum, Finset.sum_congr rfl fun _ _ ↦ coeff_monomial _ _ _]
  split_ifs with hnd
  · set m₀ := n.update i (d - n i)
    have hm₀_i : m₀ i = d - n i := by simp [m₀]
    by_cases hmem : m₀ ∈ f.support
    · rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left (update_sub_update n i hnd).symm, hm₀_i]
      · exact fun m hm hne ↦ ite_eq_right fun heq ↦
          hne (eq_update_sub_of_update_eq (le_trans (monomial_le_degreeOf i hm) hd) heq.symm)
      · exact fun hnot ↦ absurd hmem hnot
    · rw [notMem_support_iff.mp hmem, zero_mul]
      refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun heq ↦ hmem ?_
      have hmeq : m = m₀ :=
        eq_update_sub_of_update_eq (le_trans (monomial_le_degreeOf i hm) hd) heq.symm
      rwa [← hmeq]
  · refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun heq ↦ hnd ?_
    have hi := DFunLike.congr_fun heq i
    simp only [Finsupp.update_apply, ↓reduceIte] at hi
    exact hi ▸ Nat.sub_le d (m i)

theorem coordInvert_eq_zero_iff {i : ι} {d : ℕ} (hd : f.degreeOf i ≤ d) :
    coordInvert i d f = 0 ↔ f = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact coordInvert_zero i d⟩
  ext m
  by_cases hmd : m i ≤ d
  · set n := m.update i (d - m i)
    have h0 := congrArg (fun g ↦ g.coeff n) h
    rw [coeff_coordInvert hd, ite_eq_left (by simp [n] : n i ≤ d),
      update_sub_update m i hmd] at h0
    have h0' : f.coeff m * (-1 : ℂ) ^ (d - n i) = 0 := by simpa using h0
    exact (mul_eq_zero.mp h0').resolve_right (pow_ne_zero _ (by norm_num))
  · by_contra hm0
    exact hmd (le_trans (monomial_le_degreeOf i (mem_support_iff.mpr hm0)) hd)

/-- Evaluation identity: for `f.degreeOf i ≤ d` and `z i ≠ 0`,
`eval z (coordInvert i d f) = (z i) ^ d * eval (Function.update z i (-(z i)⁻¹)) f`. -/
theorem eval_coordInvert [DecidableEq ι] {i : ι} {d : ℕ} (hd : f.degreeOf i ≤ d) {z : ι → ℂ}
    (hz : z i ≠ 0) :
    eval z (coordInvert i d f) = (z i) ^ d * eval (Function.update z i (-(z i)⁻¹)) f := by
  rw [coordInvert_def, map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmi : m i ≤ d := le_trans (monomial_le_degreeOf i hm) hd
  rw [eval_monomial]
  set s : Finset ι := insert i m.support
  have hprod1 : (m.update i (d - m i)).prod (fun j e ↦ z j ^ e) =
      ∏ j ∈ s, z j ^ (m.update i (d - m i) j) :=
    Finsupp.prod_of_support_subset _ (Finsupp.support_update_subset m i) _ fun _ _ ↦ pow_zero _
  have hprod2 : ∏ j ∈ m.support, Function.update z i (-(z i)⁻¹) j ^ m j =
      ∏ j ∈ s, Function.update z i (-(z i)⁻¹) j ^ m j :=
    Finset.prod_subset (Finset.subset_insert i m.support) fun j _ hjm ↦ by
      rw [Finsupp.notMem_support_iff.mp hjm, pow_zero]
  rw [hprod1, hprod2]
  have his : i ∈ s := Finset.mem_insert_self i m.support
  have herase : ∏ j ∈ s.erase i, z j ^ (m.update i (d - m i) j) =
      ∏ j ∈ s.erase i, Function.update z i (-(z i)⁻¹) j ^ m j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [← Finset.mul_prod_erase s _ his, ← Finset.mul_prod_erase s _ his, herase]
  simp only [Finsupp.update_apply, ↓reduceIte, Function.update_self]
  linear_combination
    -f.coeff m * (∏ j ∈ s.erase i, Function.update z i (-(z i)⁻¹) j ^ m j) *
      pow_sub_mul_neg_inv_pow hz hmi

/-- Signed reciprocal inversion in a single coordinate preserves half-plane stability. -/
theorem IsHalfPlaneStable.coordInvert {i : ι} {d : ℕ} (hf : f.IsHalfPlaneStable)
    (hd : f.degreeOf i ≤ d) : (MvPolynomial.coordInvert i d f).IsHalfPlaneStable := by
  classical
  refine isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
  have hzne := ne_zero_of_im_pos (hz i)
  rw [eval_coordInvert hd hzne]
  refine mul_ne_zero (pow_ne_zero d hzne) (hf.eval_ne_zero fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simpa using im_neg_inv_pos_of_im_pos (hz j)
  · simpa [hji] using hz j

/-! ### Complex Line Slicing and Univariate Reduction -/

/-- Complex line slice `t ↦ f(x + y * t)` as a `ℂ`-algebra homomorphism
`MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ`. -/
noncomputable def lineSlice (x : ι → ℂ) (y : ι → ℝ) : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i : ℂ) * Polynomial.X)

theorem lineSlice_def (x : ι → ℂ) (y : ι → ℝ) (f : MvPolynomial ι ℂ) :
    lineSlice x y f =
      aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i : ℂ) * Polynomial.X) f := by rfl

@[simp, grind =] theorem lineSlice_X (x : ι → ℂ) (y : ι → ℝ) (i : ι) :
    lineSlice x y (X i) = Polynomial.C (x i) + Polynomial.C (y i : ℂ) * Polynomial.X := by
  simp [lineSlice_def]

@[simp, grind =] theorem eval_lineSlice (x : ι → ℂ) (y : ι → ℝ) (f : MvPolynomial ι ℂ) (t : ℂ) :
    (lineSlice x y f).eval t = eval (fun i ↦ x i + (y i : ℂ) * t) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2] | mul_X _ _ h => simp [h]

/-- Every positive-direction complex line slice with basepoint in the closed upper half-plane
preserves half-plane stability. -/
theorem IsHalfPlaneStable.lineSlice (hf : f.IsHalfPlaneStable) {x : ι → ℂ}
    (hx : ∀ i, 0 ≤ (x i).im) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    (MvPolynomial.lineSlice x y f).IsHalfPlaneStable :=
  Polynomial.isHalfPlaneStable_iff_forall.mpr fun t ht ↦ by
    rw [eval_lineSlice]
    refine hf.eval_ne_zero fun i ↦ ?_
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact add_pos_of_nonneg_of_pos (hx i) (mul_pos (hy i) ht)

/-- Univariate slice reduction: a nonzero multivariate polynomial is half-plane stable iff every
real-basepoint, strictly positive-direction univariate line slice is half-plane stable. -/
theorem isHalfPlaneStable_iff_forall_lineSlice (hf : f ≠ 0) :
    f.IsHalfPlaneStable ↔
      ∀ (x y : ι → ℝ), (∀ i, 0 < y i) →
        (lineSlice (fun i ↦ (x i : ℂ)) y f).IsHalfPlaneStable := by
  refine ⟨fun h x y hy ↦ h.lineSlice (fun _ ↦ by simp) hy,
    fun hslice ↦ isHalfPlaneStable_iff.mpr ⟨hf, fun z hz ↦ ?_⟩⟩
  have hev := (hslice (fun i ↦ (z i).re) (fun i ↦ (z i).im) hz).eval_ne_zero (z := Complex.I)
    (by simp)
  rw [eval_lineSlice] at hev
  rwa [show (fun i ↦ ((z i).re : ℂ) + ((z i).im : ℂ) * Complex.I) = z from
    funext fun i ↦ Complex.re_add_im (z i)] at hev

/-! ### Single-Variable Slicing, Multivariate Log-Derivative, and Pre-Lieb--Sokal Lift -/

section CoordSlice

variable [DecidableEq ι]

/-- Single-coordinate slice `t ↦ f(Function.update z i t)` as a `ℂ`-algebra homomorphism. -/
noncomputable def coordSlice (i : ι) (z : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval (Function.update (fun j ↦ Polynomial.C (z j)) i Polynomial.X)

theorem coordSlice_def (i : ι) (z : ι → ℂ) (f : MvPolynomial ι ℂ) :
    coordSlice i z f =
      aeval (Function.update (fun j ↦ Polynomial.C (z j)) i Polynomial.X) f := by rfl

@[simp, grind =] theorem coordSlice_X_self (i : ι) (z : ι → ℂ) :
    coordSlice i z (X i) = Polynomial.X := by simp [coordSlice_def]

theorem coordSlice_X_of_ne {i j : ι} (h : j ≠ i) (z : ι → ℂ) :
    coordSlice i z (X j) = Polynomial.C (z j) := by simp [coordSlice_def, h]

@[simp, grind =] theorem eval_coordSlice (i : ι) (z : ι → ℂ) (f : MvPolynomial ι ℂ) (t : ℂ) :
    (coordSlice i z f).eval t = eval (Function.update z i t) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2]
  | mul_X _ j h =>
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [h, coordSlice_X_of_ne hji, hji]

/-- Differentiating the single-coordinate slice commutes with `MvPolynomial.pderiv`. -/
theorem derivative_coordSlice (i : ι) (z : ι → ℂ) (f : MvPolynomial ι ℂ) :
    (coordSlice i z f).derivative = coordSlice i z (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ h1 h2 => simp [h1, h2]
  | mul_X _ j h =>
    by_cases hji : j = i
    · subst hji; simp [h, mul_comm]
    · simp [h, coordSlice_X_of_ne hji, pderiv_X_of_ne hji, mul_comm]

theorem eval_derivative_coordSlice (i : ι) (z : ι → ℂ) (f : MvPolynomial ι ℂ) (t : ℂ) :
    (coordSlice i z f).derivative.eval t = eval (Function.update z i t) (pderiv i f) := by
  rw [derivative_coordSlice, eval_coordSlice]

theorem eval_derivative_coordSlice_self (i : ι) (z : ι → ℂ) (f : MvPolynomial ι ℂ) :
    (coordSlice i z f).derivative.eval (z i) = eval z (pderiv i f) := by
  rw [eval_derivative_coordSlice, Function.update_eq_self]

/-- Fixing all coordinates other than `i` in the open upper half-plane yields a univariate
half-plane stable polynomial. -/
theorem IsHalfPlaneStable.coordSlice (hf : f.IsHalfPlaneStable) (i : ι) {z : ι → ℂ}
    (hz : ∀ j, j ≠ i → 0 < (z j).im) : (MvPolynomial.coordSlice i z f).IsHalfPlaneStable :=
  Polynomial.isHalfPlaneStable_iff_forall.mpr fun t ht ↦ by
    rw [eval_coordSlice]
    refine hf.eval_ne_zero fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using ht
    · simpa [hji] using hz j hji

end CoordSlice

/-- Multivariate logarithmic derivative inequality: for any half-plane stable `f`, coordinate `i`,
and point `z` with `∀ j, 0 < (z j).im`, `Im(eval z (pderiv i f) / eval z f) ≤ 0`. -/
theorem IsHalfPlaneStable.im_eval_pderiv_div_eval_nonpos (hf : f.IsHalfPlaneStable) (i : ι)
    {z : ι → ℂ} (hz : ∀ j, 0 < (z j).im) : (eval z (pderiv i f) / eval z f).im ≤ 0 := by
  classical
  have hbound := (hf.coordSlice i fun j _ ↦ hz j).im_eval_derivative_div_eval_nonpos (hz i)
  have hev : (MvPolynomial.coordSlice i z f).eval (z i) = eval z f := by
    rw [eval_coordSlice, Function.update_eq_self]
  rwa [eval_derivative_coordSlice_self, hev] at hbound

/-- For any half-plane stable `f : MvPolynomial ι ℂ`, coordinate `i`, and `t : ℂ` with `0 ≤ t.im`,
the differential perturbation `f + C t * pderiv i f` is half-plane stable. -/
theorem IsHalfPlaneStable.add_C_mul_pderiv (hf : f.IsHalfPlaneStable) (i : ι) {t : ℂ}
    (ht : 0 ≤ t.im) : (f + C t * pderiv i f).IsHalfPlaneStable := by
  classical
  refine isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
  have hpert := ((hf.coordSlice i fun j _ ↦ hz j).add_C_mul_derivative ht).eval_ne_zero (hz i)
  have hev : (MvPolynomial.coordSlice i z f +
      Polynomial.C t * (MvPolynomial.coordSlice i z f).derivative).eval (z i) =
      eval z (f + C t * pderiv i f) := by
    simp [eval_coordSlice, eval_derivative_coordSlice_self]
  rwa [hev] at hpert

/-- Pre-Lieb--Sokal lift: if `f : MvPolynomial ι ℂ` is half-plane stable, then
`rename some f + X none * rename some (pderiv i f)` is half-plane stable on `Option ι`. -/
theorem IsHalfPlaneStable.add_X_none_mul_pderiv (hf : f.IsHalfPlaneStable) (i : ι) :
    (MvPolynomial.rename some f +
      X none * MvPolynomial.rename some (pderiv i f) :
        MvPolynomial (Option ι) ℂ).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun w hw hzero ↦ by
    rw [map_add, map_mul, eval_X, eval_rename, eval_rename] at hzero
    set z : ι → ℂ := w ∘ some
    set t : ℂ := w none
    have hz : ∀ j, 0 < (z j).im := fun j ↦ hw (some j)
    have hfz : eval z f ≠ 0 := hf.eval_ne_zero hz
    have ht0 : t ≠ 0 := ne_zero_of_im_pos (hw none)
    have hratio : eval z (pderiv i f) / eval z f = -t⁻¹ := by
      have h1 : t * eval z (pderiv i f) = -eval z f := eq_neg_of_add_eq_zero_right hzero
      field_simp [ht0, hfz]; linear_combination h1
    have hle := hf.im_eval_pderiv_div_eval_nonpos i hz
    rw [hratio] at hle
    exact not_lt_of_ge hle (im_neg_inv_pos_of_im_pos (hw none))

/-! ### Multivariate Nontrivial Witnesses -/

/-- Witness of a nontrivial multivariate half-plane stable polynomial: `X 0 + X 1`. -/
theorem isHalfPlaneStable_X_add_X_finTwo :
    (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable :=
  isHalfPlaneStable_iff_forall.mpr fun _ hz ↦ by
    simp only [map_add, eval_X]
    exact ne_zero_of_im_pos (by rw [Complex.add_im]; exact add_pos (hz 0) (hz 1))

/-- Witness of a nonzero multivariate polynomial that is not half-plane stable: `X 0 - X 1`. -/
theorem not_isHalfPlaneStable_X_sub_X_finTwo :
    ¬ (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable := fun h ↦
  h.eval_ne_zero (z := fun _ ↦ Complex.I) (fun _ ↦ by simp) (by simp)

end MvPolynomial
