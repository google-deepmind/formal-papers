module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Gribinski–Marcus Rectangular Additive Convolution of Polynomials

Develops nonnegative real-rooted polynomials `Polynomial.IsNonnegRealRooted`, the rectangular
additive convolution `Polynomial.rectAddConv` and its polarization `Polynomial.rectPolarization`,
Walsh's coincidence theorem on the open upper half-plane, real-stability preservation under
diagonal derivative-and-zero-evaluation (`MvPolynomial.IsRealStable.diagAddDerivEvalZero`) and
evaluating a coordinate at `1` (`MvPolynomial.IsRealStable.evalLastOne`), and proves the
Gribinski–Marcus theorem for nonnegative real-rootedness under rectangular additive convolution.

## Main declarations

- `Polynomial.IsNonnegRealRooted`, `Polynomial.isNonnegRealRooted_def`,
  `Polynomial.isNonnegRealRooted_iff`, `Polynomial.isNonnegRealRooted_C_of_pos`,
  `Polynomial.isNonnegRealRooted_X_sub_C_of_nonneg`, `Polynomial.isNonnegRealRooted_mul`,
  `Polynomial.isNonnegRealRooted_comp_neg_X_iff`, `Polynomial.coeff_neg_comp_nonneg`.
- `Polynomial.rectAddGamma`, `Polynomial.rectAddGamma_def`, `Polynomial.rectAddGamma_of_add_le`,
  `Polynomial.rectAddGamma_zero_left`, `Polynomial.rectAddGamma_zero_right`,
  `Polynomial.rectAddGamma_comm`, `Polynomial.rectAddGamma_nonneg`.
- `Polynomial.rectAddConv`, `Polynomial.rectAddConv_def`, `Polynomial.coeff_rectAddConv`,
  `Polynomial.coeff_rectAddConv_sub`, `Polynomial.natDegree_rectAddConv_le`,
  `Polynomial.rectAddConv_comm`.
- `Polynomial.rectPolarization`, `Polynomial.rectPolarization_def`.
- `Polynomial.walsh_coincidence_upperHalfPlane`,
  `MvPolynomial.isRealStable_of_symmetric_multiaffine_diag`,
  `MvPolynomial.isRealStable_rectPolarization`.
- `MvPolynomial.IsRealStable.rename_equiv`, `MvPolynomial.IsRealStable.rename_inl`,
  `MvPolynomial.IsRealStable.rename_inr`, `MvPolynomial.evalLastOne`,
  `MvPolynomial.evalLastOne_def`, `MvPolynomial.aeval_evalLastOne`,
  `MvPolynomial.IsRealStable.evalLastOne`, `MvPolynomial.IsRealStable.diagAddDerivEvalZero`,
  `MvPolynomial.elimPairLast`, `MvPolynomial.elimBlock`,
  `MvPolynomial.elimBlock_rectPolarization`.
- `Polynomial.isNonnegRealRooted_rectAddConv`, `Polynomial.IsNonnegRealRooted.rectAddConv`.

## References

* Jianxi Mao, Lijie Wang, *The Narayana transformation*, arXiv:2607.01572 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### Nonnegative real-rooted polynomials -/

section NonnegRealRooted

/-- A real polynomial `f` is nonnegative real-rooted if it splits over `ℝ`, has a strictly
positive leading coefficient, and all of its roots are nonnegative. -/
def IsNonnegRealRooted (f : ℝ[X]) : Prop :=
  f.IsPosLeadRealRooted ∧ ∀ r ∈ f.roots, 0 ≤ r

lemma isNonnegRealRooted_def (f : ℝ[X]) :
    f.IsNonnegRealRooted = (f.IsPosLeadRealRooted ∧ ∀ r ∈ f.roots, 0 ≤ r) := by rfl

lemma isNonnegRealRooted_iff (f : ℝ[X]) :
    f.IsNonnegRealRooted ↔ f.IsPosLeadRealRooted ∧ ∀ r ∈ f.roots, 0 ≤ r := Iff.rfl

/-- Every nonnegative real-rooted polynomial is positive-leading real-rooted. -/
lemma IsNonnegRealRooted.isPosLeadRealRooted {f : ℝ[X]} (hf : f.IsNonnegRealRooted) :
    f.IsPosLeadRealRooted := hf.1

/-- Every nonnegative real-rooted polynomial splits over `ℝ`. -/
lemma IsNonnegRealRooted.splits {f : ℝ[X]} (hf : f.IsNonnegRealRooted) : f.Splits := hf.1.splits

/-- Every nonnegative real-rooted polynomial has strictly positive leading coefficient. -/
lemma IsNonnegRealRooted.leadingCoeff_pos {f : ℝ[X]} (hf : f.IsNonnegRealRooted) :
    0 < f.leadingCoeff := hf.1.leadingCoeff_pos

/-- Every nonnegative real-rooted polynomial is nonzero. -/
lemma IsNonnegRealRooted.ne_zero {f : ℝ[X]} (hf : f.IsNonnegRealRooted) : f ≠ 0 := hf.1.ne_zero

/-- Every real root of a nonnegative real-rooted polynomial is nonnegative. -/
lemma IsNonnegRealRooted.root_nonneg {f : ℝ[X]} (hf : f.IsNonnegRealRooted) {r : ℝ}
    (hr : r ∈ f.roots) : 0 ≤ r := hf.2 r hr

/-- A strictly positive constant polynomial is nonnegative real-rooted. -/
lemma isNonnegRealRooted_C_of_pos {c : ℝ} (hc : 0 < c) : (C c).IsNonnegRealRooted :=
  ⟨isPosLeadRealRooted_C_of_pos hc, by simp⟩

/-- Every linear polynomial `X - C r` with `0 ≤ r` is nonnegative real-rooted. -/
lemma isNonnegRealRooted_X_sub_C_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (X - C r).IsNonnegRealRooted :=
  ⟨isPosLeadRealRooted_X_sub_C r, fun s hs ↦ by
    rw [roots_X_sub_C, Multiset.mem_singleton] at hs; linarith⟩

/-- Products of nonnegative real-rooted polynomials are nonnegative real-rooted. -/
lemma isNonnegRealRooted_mul {f g : ℝ[X]}
    (hf : f.IsNonnegRealRooted) (hg : g.IsNonnegRealRooted) : (f * g).IsNonnegRealRooted :=
  ⟨isPosLeadRealRooted_mul hf.1 hg.1, fun r hr ↦ by
    rw [roots_mul (mul_ne_zero hf.ne_zero hg.ne_zero), Multiset.mem_add] at hr
    exact hr.elim hf.root_nonneg hg.root_nonneg⟩

private lemma neg_one_pow_mul_self_real (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- Sign-reversal equivalence: `(-1)^deg(f) f(-X)` is nonpositive real-rooted if and only if
`f` is nonnegative real-rooted. -/
theorem isNonnegRealRooted_comp_neg_X_iff (f : ℝ[X]) :
    (C ((-1 : ℝ) ^ f.natDegree) * f.comp (-X)).IsNonposRealRooted ↔ f.IsNonnegRealRooted := by
  have hc_ne : ((-1 : ℝ) ^ f.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [isNonposRealRooted_iff, isPosLeadRealRooted_iff, isNonnegRealRooted_iff,
    isPosLeadRealRooted_iff, leadingCoeff_mul, leadingCoeff_C, comp_neg_X_leadingCoeff_eq,
    ← mul_assoc, neg_one_pow_mul_self_real, one_mul,
    splits_mul_iff_right (C_ne_zero.mpr hc_ne) (Splits.C _),
    show (f.comp (-X)).Splits ↔ f.Splits from
      ⟨fun h ↦ by simpa [comp_neg_X_comp_neg_X] using h.comp_neg_X, Splits.comp_neg_X⟩,
    roots_C_mul _ hc_ne, roots_comp_neg_X]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Left.neg_nonpos_iff]

/-- Every nonnegative real-rooted polynomial `f` satisfies `0 ≤ ((-1)^deg(f) f(-X)).coeff k`
for all `k`. -/
theorem coeff_neg_comp_nonneg {f : ℝ[X]} (hf : f.IsNonnegRealRooted) (k : ℕ) :
    0 ≤ (C ((-1 : ℝ) ^ f.natDegree) * f.comp (-X)).coeff k :=
  ((isNonnegRealRooted_comp_neg_X_iff f).mpr hf).coeff_nonneg k

private lemma coeff_comp_neg_X (f : ℝ[X]) (k : ℕ) :
    (f.comp (-X)).coeff k = (-1 : ℝ) ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow,
      show C a * ((-1 : ℝ[X]) ^ m * X ^ m) = C ((-1 : ℝ) ^ m * a) * X ^ m by
        simp [C_pow, C_neg]; ring, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h]

end NonnegRealRooted

/-! ### Rectangular additive convolution and polarization -/

section RectangularConvolution

/-- Combinatorial weight `rectAddGamma n m i j` appearing in the `(n, m)` rectangular additive
convolution. -/
noncomputable def rectAddGamma (n m i j : ℕ) : ℝ :=
  if i + j ≤ n then
    (((n - i).factorial * (n - j).factorial : ℕ) : ℝ) /
      ((n.factorial * (n - i - j).factorial : ℕ) : ℝ) *
    ((((n + m - i).factorial * (n + m - j).factorial : ℕ) : ℝ) /
      (((n + m).factorial * (n + m - i - j).factorial : ℕ) : ℝ))
  else 0

lemma rectAddGamma_def (n m i j : ℕ) :
    rectAddGamma n m i j =
      if i + j ≤ n then
        (((n - i).factorial * (n - j).factorial : ℕ) : ℝ) /
          ((n.factorial * (n - i - j).factorial : ℕ) : ℝ) *
        ((((n + m - i).factorial * (n + m - j).factorial : ℕ) : ℝ) /
          (((n + m).factorial * (n + m - i - j).factorial : ℕ) : ℝ))
      else 0 := by rfl

/-- Evaluation of `rectAddGamma n m i j` when `i + j ≤ n`. -/
lemma rectAddGamma_of_add_le {n m i j : ℕ} (h : i + j ≤ n) :
    rectAddGamma n m i j =
      (((n - i).factorial * (n - j).factorial : ℕ) : ℝ) /
        ((n.factorial * (n - i - j).factorial : ℕ) : ℝ) *
      ((((n + m - i).factorial * (n + m - j).factorial : ℕ) : ℝ) /
        (((n + m).factorial * (n + m - i - j).factorial : ℕ) : ℝ)) := by
  rw [rectAddGamma_def]; simp [h]

/-- `rectAddGamma n m 0 j = 1` whenever `j ≤ n`. -/
lemma rectAddGamma_zero_left {n m j : ℕ} (hj : j ≤ n) : rectAddGamma n m 0 j = 1 := by
  rw [rectAddGamma_of_add_le (by omega)]
  simp only [Nat.sub_zero]; rw [div_self (by positivity), div_self (by positivity), one_mul]

/-- `rectAddGamma n m i 0 = 1` whenever `i ≤ n`. -/
lemma rectAddGamma_zero_right {n m i : ℕ} (hi : i ≤ n) : rectAddGamma n m i 0 = 1 := by
  rw [rectAddGamma_of_add_le (by omega)]; simp only [Nat.sub_zero, mul_comm]
  rw [div_self (by positivity), div_self (by positivity), one_mul]

/-- Symmetry of `rectAddGamma n m i j` in `i` and `j`. -/
lemma rectAddGamma_comm (n m i j : ℕ) : rectAddGamma n m i j = rectAddGamma n m j i := by
  rw [rectAddGamma_def, rectAddGamma_def]
  refine if_congr (by rw [add_comm]) ?_ rfl; simp only [Nat.sub_right_comm, mul_comm]

/-- `rectAddGamma n m i j` is always nonnegative. -/
lemma rectAddGamma_nonneg (n m i j : ℕ) : 0 ≤ rectAddGamma n m i j := by
  rw [rectAddGamma_def]; split_ifs <;> positivity

/-- The `(n, m)` **rectangular additive convolution** `rectAddConv n m f g` of real polynomials
`f` and `g`. -/
noncomputable def rectAddConv (n m : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (∑ i ∈ Finset.range (k + 1),
      rectAddGamma n m i (k - i) * f.coeff (n - i) * g.coeff (n - (k - i))) * X ^ (n - k)

lemma rectAddConv_def (n m : ℕ) (f g : ℝ[X]) :
    rectAddConv n m f g =
      ∑ k ∈ Finset.range (n + 1),
        C (∑ i ∈ Finset.range (k + 1),
          rectAddGamma n m i (k - i) * f.coeff (n - i) * g.coeff (n - (k - i))) *
          X ^ (n - k) := by rfl

@[simp, grind =]
lemma coeff_rectAddConv (n m r : ℕ) (f g : ℝ[X]) :
    (rectAddConv n m f g).coeff r =
      if r ≤ n then
        ∑ i ∈ Finset.range (n - r + 1),
          rectAddGamma n m i (n - r - i) * f.coeff (n - i) * g.coeff (n - (n - r - i))
      else 0 := by
  rw [rectAddConv_def, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  split_ifs with hr
  · rw [Finset.sum_eq_single (n - r)]
    · simp [show n - (n - r) = r by omega]
    · intro k hk _; rw [Finset.mem_range] at hk; simp [show r ≠ n - k by omega]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [show r ≠ n - k by omega]

/-- Coefficient formula for `rectAddConv n m f g` at index `n - k` when `k ≤ n`. -/
lemma coeff_rectAddConv_sub (n m : ℕ) {k : ℕ} (hk : k ≤ n) (f g : ℝ[X]) :
    (rectAddConv n m f g).coeff (n - k) =
      ∑ i ∈ Finset.range (k + 1),
        rectAddGamma n m i (k - i) * f.coeff (n - i) * g.coeff (n - (k - i)) := by
  rw [coeff_rectAddConv]; simp [Nat.sub_le n k, show n - (n - k) = k by omega]

/-- Degree upper bound `(rectAddConv n m f g).natDegree ≤ n`. -/
lemma natDegree_rectAddConv_le (n m : ℕ) (f g : ℝ[X]) :
    (rectAddConv n m f g).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
    rw [coeff_rectAddConv]; simp [show ¬ r ≤ n by omega]

/-- Rectangular additive convolution is commutative. -/
theorem rectAddConv_comm (n m : ℕ) (f g : ℝ[X]) :
    rectAddConv n m f g = rectAddConv n m g f := by
  ext r; rw [coeff_rectAddConv, coeff_rectAddConv]
  split_ifs with hr
  · rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show n - r + 1 - 1 - i = n - r - i by omega,
      show n - r - (n - r - i) = i by omega, rectAddGamma_comm]; ring
  · rfl

private lemma coeff_n_rectAddConv (n m : ℕ) (f g : ℝ[X]) :
    (rectAddConv n m f g).coeff n = f.coeff n * g.coeff n := by
  simp [rectAddGamma_zero_left (Nat.zero_le n), mul_assoc]

/-- The rectangular polarization of a real polynomial `f` into a multiaffine polynomial over
`Fin n ⊕ Fin (n + m)`, symmetric separately in each block. -/
noncomputable def rectPolarization (n m : ℕ) (f : ℝ[X]) :
    MvPolynomial (Fin n ⊕ Fin (n + m)) ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff (n - i) / (((n.choose i * (n + m).choose i : ℕ) : ℝ))) *
      MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin n) ℝ (n - i)) *
      MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin (n + m)) ℝ (n + m - i))

lemma rectPolarization_def (n m : ℕ) (f : ℝ[X]) :
    rectPolarization n m f =
      ∑ i ∈ Finset.range (n + 1),
        MvPolynomial.C (f.coeff (n - i) / (((n.choose i * (n + m).choose i : ℕ) : ℝ))) *
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin n) ℝ (n - i)) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin (n + m)) ℝ (n + m - i)) := by rfl

private lemma aeval_esymm_const {A : Type*} [CommRing A] [Algebra ℝ A] (e k : ℕ) (z : A) :
    MvPolynomial.aeval (fun _ : Fin e ↦ z) (MvPolynomial.esymm (Fin e) ℝ k) =
      (e.choose k : A) * z ^ k := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
  have hprod : ∀ t ∈ (Finset.univ : Finset (Fin e)).powersetCard k, (∏ _ ∈ t, z) = z ^ k :=
    fun t ht ↦ by rw [Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_fin, nsmul_eq_mul]

private lemma aeval_rectPolarization_diag_ones {A : Type*} [CommRing A] [Algebra ℝ A]
    (n m : ℕ) {f : ℝ[X]} (hfdeg : f.natDegree ≤ n) (z : A) :
    MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ z) (fun _ : Fin (n + m) ↦ (1 : A)))
      (rectPolarization n m f) = Polynomial.aeval z f := by
  rw [rectPolarization_def, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ z) (fun _ : Fin (n + m) ↦ (1 : A)))
        (MvPolynomial.C (f.coeff (n - i) / (((n.choose i * (n + m).choose i : ℕ) : ℝ))) *
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin n) ℝ (n - i)) *
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin (n + m)) ℝ (n + m - i))) =
        algebraMap ℝ A (f.coeff (n - i)) * z ^ (n - i) := fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [map_mul, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
    change _ * MvPolynomial.aeval (fun _ : Fin n ↦ z) _ *
      MvPolynomial.aeval (fun _ : Fin (n + m) ↦ (1 : A)) _ = _
    rw [aeval_esymm_const, aeval_esymm_const, one_pow, mul_one,
      Nat.choose_symm (by omega : i ≤ n), Nat.choose_symm (by omega : i ≤ n + m)]
    have hne : ((n.choose i * (n + m).choose i : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.choose_pos (by omega)).ne'
        (Nat.choose_pos (by omega)).ne')
    rw [show (n.choose i : A) = algebraMap ℝ A (n.choose i : ℝ) by simp,
      show ((n + m).choose i : A) = algebraMap ℝ A ((n + m).choose i : ℝ) by simp,
      show algebraMap ℝ A (f.coeff (n - i) / ((n.choose i * (n + m).choose i : ℕ) : ℝ)) *
          (algebraMap ℝ A (n.choose i : ℝ) * z ^ (n - i)) *
          algebraMap ℝ A ((n + m).choose i : ℝ) =
        algebraMap ℝ A (f.coeff (n - i) / ((n.choose i * (n + m).choose i : ℕ) : ℝ) *
          ((n.choose i * (n + m).choose i : ℕ) : ℝ)) * z ^ (n - i) by
        simp only [map_mul, Nat.cast_mul]; ring, div_mul_cancel₀ _ hne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect]
  rw [← show ∑ k ∈ Finset.range (n + 1), algebraMap ℝ A (f.coeff k) * z ^ k = Polynomial.aeval z f
    by rw [Polynomial.aeval_eq_sum_range' (by omega : f.natDegree < n + 1)]
       exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]

end RectangularConvolution

/-! ### Walsh coincidence on the open upper half-plane -/

section WalshCoincidence

private lemma normSq_inv_sub_add_I_div_rect (u z : ℂ) (hy : 0 < u.im) (hne : u - z ≠ 0) :
    Complex.normSq ((u - z)⁻¹ + Complex.I / ((2 * u.im : ℝ) : ℂ)) - (1 / (2 * u.im)) ^ 2 =
      z.im / (u.im * Complex.normSq (u - z)) := by
  set v := u - z; have hv0 : 0 < Complex.normSq v := Complex.normSq_pos.mpr hne
  have h2y : (2 * u.im : ℝ) ≠ 0 := by linarith
  rw [Complex.normSq_apply, Complex.add_re, Complex.inv_re, Complex.div_ofReal_re, Complex.I_re,
    zero_div, add_zero, Complex.add_im, Complex.inv_im, Complex.div_ofReal_im, Complex.I_im]
  have hns : v.re * v.re + v.im * v.im = Complex.normSq v := (Complex.normSq_apply v).symm
  have hvim : v.im = u.im - z.im := Complex.sub_im u z
  field_simp [hv0.ne', hy.ne', h2y]
  linear_combination 4 * u.im ^ 2 * hns - 4 * Complex.normSq v * u.im * hvim

private lemma eval_diag_linearMap_rect (m : ℕ) (M : ℂ[X] →ₗ[ℂ] ℂ) (u : ℂ) :
    (∑ k ∈ Finset.range (m + 1), C ((m.choose k : ℂ) * M (X ^ (m - k))) * X ^ k).eval u =
      M ((X + C u) ^ m) := by
  rw [← coe_evalRingHom, map_sum, add_comm X (C u), add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
    show C u ^ k * X ^ (m - k) * (m.choose k : ℂ[X]) =
      ((m.choose k : ℂ) * u ^ k) • (X ^ (m - k) : ℂ[X]) by
      rw [smul_eq_C_mul, map_mul, map_natCast, map_pow]; ring,
    LinearMap.map_smul, smul_eq_mul]; ring

private lemma walsh_step_rel {e : ℕ} (L : ℂ[X] →ₗ[ℂ] ℂ) {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hp_deg : (∑ k ∈ Finset.range (e + 1 + 1),
      C (((e + 1).choose k : ℂ) * L (X ^ (e + 1 - k))) * X ^ k).natDegree = e + 1)
    (hp_uhp : ∀ w : ℂ, 0 < w.im → (∑ k ∈ Finset.range (e + 1 + 1),
      C (((e + 1).choose k : ℂ) * L (X ^ (e + 1 - k))) * X ^ k).eval w ≠ 0) :
    let L' : ℂ[X] →ₗ[ℂ] ℂ := L.comp (LinearMap.mulLeft ℂ (X + C w₀))
    let q : ℂ[X] := ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L' (X ^ (e - k))) * X ^ k
    q.natDegree = e ∧ ∀ u : ℂ, 0 < u.im → q.eval u ≠ 0 := by
  intro L' q
  set p : ℂ[X] :=
    ∑ k ∈ Finset.range (e + 1 + 1), C (((e + 1).choose k : ℂ) * L (X ^ (e + 1 - k))) * X ^ k
  have hp_deriv_eval : ∀ u : ℂ, p.derivative.eval u = ((e + 1 : ℕ) : ℂ) * L ((X + C u) ^ e) :=
    fun u ↦ by
      have hderiv : p.derivative = ∑ k ∈ Finset.range (e + 1),
          C (((e + 1 : ℕ) : ℂ) * (e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k := by
        rw [show p = ∑ k ∈ Finset.range (e + 2),
            C (((e + 1).choose k : ℂ) * L (X ^ (e + 1 - k))) * X ^ k from rfl,
          derivative_sum, Finset.sum_range_succ']
        simp only [pow_zero, mul_one, derivative_C, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, Nat.add_sub_add_right,
          ← mul_assoc]
        have hch : (((e + 1).choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ)) =
            ((e + 1 : ℕ) : ℂ) * (e.choose k : ℂ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq e k).symm
        congr 1; rw [← map_mul]; congr 1; linear_combination L (X ^ (e - k)) * hch
      rw [hderiv, ← coe_evalRingHom, map_sum, ← eval_diag_linearMap_rect e L u, ← coe_evalRingHom,
        map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hq_rel : C ((e + 1 : ℕ) : ℂ) * q =
      C ((e + 1 : ℕ) : ℂ) * p + (C w₀ - X) * p.derivative := Polynomial.funext fun u ↦ by
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hp_deriv_eval]
    rw [eval_diag_linearMap_rect e L', eval_diag_linearMap_rect (e + 1) L]
    have hlin : (X + C w₀) * (X + C u) ^ e = (X + C u) ^ (e + 1) + (w₀ - u) • (X + C u) ^ e := by
      rw [smul_eq_C_mul, map_sub, pow_succ']; ring
    change ((e + 1 : ℕ) : ℂ) * L ((X + C w₀) * (X + C u) ^ e) = _
    rw [hlin, map_add, LinearMap.map_smul, smul_eq_mul]; ring
  have hp0 : p ≠ 0 := fun h0 ↦ hp_uhp Complex.I (by simp) (by simp [p, h0])
  have hp_roots_le : ∀ α ∈ p.roots, α.im ≤ 0 := fun α hα ↦ by
    by_contra hpos; push Not at hpos; exact hp_uhp α hpos ((mem_roots hp0).mp hα)
  have hq_deg : q.natDegree = e := by
    refine le_antisymm ((natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
      (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; omega)))
      (le_natDegree_of_ne_zero fun hq0 ↦ ?_)
    have hce := congrArg (fun r : ℂ[X] ↦ r.coeff e) hq_rel
    simp only [coeff_C_mul, coeff_add, sub_mul, coeff_sub, coeff_derivative] at hce
    have hxd : (X * p.derivative).coeff e = p.coeff e * (e : ℂ) := by
      cases e with | zero => simp | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
    have hpe1 : p.coeff (e + 1) = p.leadingCoeff := by rw [leadingCoeff, hp_deg]
    have hvieta : p.coeff e = -p.leadingCoeff * p.roots.sum := by
      have hv := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
      rwa [nextCoeff, ite_eq_right (by omega : p.natDegree ≠ 0), hp_deg, Nat.add_sub_cancel] at hv
    have hsum_le : p.roots.sum.im ≤ 0 := by
      have haux : ∀ m : Multiset ℂ, (∀ α ∈ m, α.im ≤ 0) → m.sum.im ≤ 0 := fun m ↦ by
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t iht =>
          intro hall; rw [Multiset.sum_cons, Complex.add_im]
          exact add_nonpos (hall a (Multiset.mem_cons_self a t))
            (iht fun x hx ↦ hall x (Multiset.mem_cons_of_mem hx))
      exact haux p.roots hp_roots_le
    have hne_im : 0 < (((e + 1 : ℕ) : ℂ) * w₀ - p.roots.sum).im := by
      rw [Complex.sub_im, show (((e + 1 : ℕ) : ℂ) * w₀).im = ((e + 1 : ℕ) : ℝ) * w₀.im by simp]
      have he1_pos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
      nlinarith
    rw [hxd, hq0, mul_zero, hpe1, hvieta] at hce
    rcases mul_eq_zero.mp (show p.leadingCoeff * (((e + 1 : ℕ) : ℂ) * w₀ - p.roots.sum) = 0 by
        push_cast at hce ⊢; linear_combination -hce) with h1 | h2
    · exact leadingCoeff_ne_zero.mpr hp0 h1
    · rw [h2, Complex.zero_im] at hne_im; exact lt_irrefl 0 hne_im
  refine ⟨hq_deg, fun u hu hqu ↦ ?_⟩
  have hrel := congrArg (eval u) hq_rel
  simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hqu, mul_zero] at hrel
  have hpu : p.eval u ≠ 0 := hp_uhp u hu
  have hne_e1 : ((e + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
  have huw : u - w₀ ≠ 0 := fun h0 ↦ by
    rw [show w₀ - u = 0 by linear_combination -h0, zero_mul, add_zero] at hrel
    exact mul_ne_zero hne_e1 hpu hrel.symm
  have hdiv_eq : ((e + 1 : ℕ) : ℂ) * (u - w₀)⁻¹ = (p.roots.map fun α ↦ (u - α)⁻¹).sum := by
    have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpu
    simp_rw [one_div] at hlog; rw [← hlog]; field_simp [huw, hpu]; linear_combination -hrel
  set c : ℂ := Complex.I / ((2 * u.im : ℝ) : ℂ); set r : ℝ := 1 / (2 * u.im)
  have hr_nn : 0 ≤ r := by positivity
  have hcard : p.roots.card = e + 1 := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, hp_deg]
  have hshift_eq : ((e + 1 : ℕ) : ℂ) * ((u - w₀)⁻¹ + c) =
      (p.roots.map fun α ↦ (u - α)⁻¹ + c).sum := by
    have hzip : (p.roots.map fun α ↦ (u - α)⁻¹ + c).sum =
        (p.roots.map fun α ↦ (u - α)⁻¹).sum + (p.roots.map fun _ ↦ c).sum := Multiset.sum_map_add
    rw [hzip, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard, ← hdiv_eq]; ring
  have hnorm_gt : r < ‖(u - w₀)⁻¹ + c‖ := by
    have hns := normSq_inv_sub_add_I_div_rect u w₀ hu huw; rw [Complex.normSq_eq_norm_sq] at hns
    have hpos : 0 < w₀.im / (u.im * Complex.normSq (u - w₀)) :=
      div_pos hw₀ (mul_pos hu (Complex.normSq_pos.mpr huw))
    have hsq : r ^ 2 < ‖(u - w₀)⁻¹ + c‖ ^ 2 := by dsimp [c, r]; linarith
    nlinarith [norm_nonneg ((u - w₀)⁻¹ + c)]
  have hnorm_le : ∀ α ∈ p.roots, ‖(u - α)⁻¹ + c‖ ≤ r := fun α hα ↦ by
    have huα : u - α ≠ 0 := fun h0 ↦
      hpu (by rw [show u = α by linear_combination h0]; exact (mem_roots hp0).mp hα)
    have hns := normSq_inv_sub_add_I_div_rect u α hu huα; rw [Complex.normSq_eq_norm_sq] at hns
    have hnonpos : α.im / (u.im * Complex.normSq (u - α)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hp_roots_le α hα) (mul_nonneg hu.le (Complex.normSq_nonneg _))
    have hsq : ‖(u - α)⁻¹ + c‖ ^ 2 ≤ r ^ 2 := by dsimp [c, r]; linarith
    nlinarith [norm_nonneg ((u - α)⁻¹ + c), hr_nn]
  have hsum_le : ‖(p.roots.map fun α ↦ (u - α)⁻¹ + c).sum‖ ≤ ((e + 1 : ℕ) : ℝ) * r := by
    refine (norm_multiset_sum_le _).trans ?_
    have hle := Multiset.sum_le_card_nsmul ((p.roots.map fun α ↦ (u - α)⁻¹ + c).map norm) r
      fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases Multiset.mem_map.mp hy with ⟨α, hα, rfl⟩; exact hnorm_le α hα
    simpa [Multiset.card_map, hcard, nsmul_eq_mul] using hle
  rw [← hshift_eq, norm_mul, Complex.norm_natCast] at hsum_le
  have he1_pos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
  nlinarith

/-- **Walsh's coincidence theorem on the open upper half-plane**: if a `ℂ`-linear functional
`L : ℂ[X] →ₗ[ℂ] ℂ` has diagonal polynomial `p(u) = L((X + u)^e)` of degree `e` with no zeros
in the open upper half-plane, then `L(∏ j, (X + w_j)) ≠ 0` whenever all `w_j` lie in the open
upper half-plane. -/
theorem walsh_coincidence_upperHalfPlane (e : ℕ) (L : ℂ[X] →ₗ[ℂ] ℂ)
    (hp_deg : (∑ k ∈ Finset.range (e + 1),
      C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k).natDegree = e)
    (hp_uhp : ∀ w : ℂ, 0 < w.im →
      (∑ k ∈ Finset.range (e + 1),
        C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k).eval w ≠ 0)
    (w : Fin e → ℂ) (hw : ∀ j, 0 < (w j).im) :
    L (∏ j : Fin e, (X + C (w j))) ≠ 0 := by
  revert L hp_deg hp_uhp w hw
  induction e with
  | zero => intro L _ hp_uhp _ _; simpa using hp_uhp Complex.I (by simp)
  | succ e ih =>
    intro L hp_deg hp_uhp w hw
    obtain ⟨hq_deg, hq_uhp⟩ := walsh_step_rel L (hw (Fin.last e)) hp_deg hp_uhp
    have hrec := ih (L.comp (LinearMap.mulLeft ℂ (X + C (w (Fin.last e)))))
      hq_deg hq_uhp (fun j ↦ w j.castSucc) (fun j ↦ hw j.castSucc)
    rw [Fin.prod_univ_castSucc, mul_comm]; exact hrec

private lemma sum_esymm_ne_zero_of_diag_uhp (e : ℕ) (c : ℕ → ℂ) (hce : c e ≠ 0)
    (hdiag : ∀ u : ℂ, 0 < u.im →
      (∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * c k) * X ^ k).eval u ≠ 0)
    (w : Fin e → ℂ) (hw : ∀ j, 0 < (w j).im) :
    ∑ k ∈ Finset.range (e + 1), c k * (Finset.univ.val.map w).esymm k ≠ 0 := by
  let L : ℂ[X] →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ ∑ k ∈ Finset.range (e + 1), c k * P.coeff (e - k)
      map_add' := fun P Q ↦ by simp only [coeff_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a P ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← C_mul', coeff_C_mul]; ring }
  have hL_X : ∀ k ∈ Finset.range (e + 1), L (X ^ (e - k)) = c k := fun k hk ↦ by
    change ∑ j ∈ Finset.range (e + 1), c j * (X ^ (e - k)).coeff (e - j) = c k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne; rw [Finset.mem_range] at hk hj
      rw [coeff_X_pow]; simp [show e - j ≠ e - k by omega]
    · intro hnot; exact (hnot hk).elim
  let p : ℂ[X] := ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k
  have hp_eq : p = ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * c k) * X ^ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hL_X k hk]
  have hp_deg : p.natDegree = e := by
    rw [hp_eq]
    refine le_antisymm ((natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
      (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; omega)))
      (le_natDegree_of_ne_zero ?_)
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self,
      ite_true, Nat.choose_self, Nat.cast_one, one_mul]; exact hce
  have hwalsh := walsh_coincidence_upperHalfPlane e L hp_deg
    (fun w hw ↦ show p.eval w ≠ 0 by rw [hp_eq]; exact hdiag w hw) w hw
  have hprod_eq : ∏ j : Fin e, (X + C (w j)) =
      ((Finset.univ.val.map w).map fun r ↦ X + C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hL_prod : L (∏ j : Fin e, (X + C (w j))) =
      ∑ k ∈ Finset.range (e + 1), c k * (Finset.univ.val.map w).esymm k := by
    change ∑ k ∈ Finset.range (e + 1), c k * (∏ j : Fin e, (X + C (w j))).coeff (e - k) = _
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    have hcard : (Finset.univ.val.map w).card = e := by simp
    have hcoeff := Multiset.prod_X_add_C_coeff (Finset.univ.val.map w)
      (k := e - k) (by rw [hcard]; omega)
    rw [hcard, show e - (e - k) = k by omega] at hcoeff; rw [hprod_eq, hcoeff]
  rwa [← hL_prod]

end WalshCoincidence

end Polynomial

namespace MvPolynomial

section WalshStability

/-- **Diagonal criterion for symmetric multiaffine real stability**: if `c e ≠ 0` and the diagonal
polynomial `∑ k, c k * (e.choose k) * X^k` has no zeros in the open upper half-plane, then
`∑ k, C (c k) * esymm (Fin e) ℝ k` is real-stable. -/
theorem isRealStable_of_symmetric_multiaffine_diag {e : ℕ} (c : ℕ → ℝ) (hce : c e ≠ 0)
    (hdiag : ∀ z : ℂ, 0 < z.im →
      Polynomial.aeval z
        (∑ k ∈ Finset.range (e + 1),
          Polynomial.C (c k * (e.choose k : ℝ)) * Polynomial.X ^ k) ≠ 0) :
    (∑ k ∈ Finset.range (e + 1), C (c k) * esymm (Fin e) ℝ k).IsRealStable := by
  rw [isRealStable_iff]; right; intro w hw
  simp only [map_sum, map_mul, aeval_C, aeval_esymm_eq_multiset_esymm, Complex.coe_algebraMap]
  refine Polynomial.sum_esymm_ne_zero_of_diag_uhp e (fun k ↦ (c k : ℂ))
    (Complex.ofReal_ne_zero.mpr hce) (fun u hu ↦ ?_) w hw
  have h1 := hdiag u hu
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap, Complex.ofReal_natCast] at h1
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_mul, mul_comm (e.choose _ : ℂ)] using h1

private lemma mul_ne_zero_of_im_pos_complex {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im)
    {r : ℝ} (hr : 0 ≤ r) : u * v - (r : ℂ) ≠ 0 := by
  intro heq; have huv : u * v = (r : ℂ) := sub_eq_zero.mp heq
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [Complex.ofReal_zero, mul_eq_zero] at huv
    rcases huv with rfl | rfl <;> simp at hu hv
  · have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    have hu_eq : u = (r : ℂ) * v⁻¹ := by
      calc u = (u * v) * v⁻¹ := by field_simp [hv0]
        _ = (r : ℂ) * v⁻¹ := by rw [huv]
    have him : u.im = r * (-v.im / Complex.normSq v) := by
      rw [hu_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im]; ring
    linarith [mul_neg_of_pos_of_neg hr_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr hv)
      (Complex.normSq_pos.mpr hv0))]

/-- **Real stability of rectangular polarization**: if `f : Polynomial ℝ` has degree at most `n`,
strictly positive `X^n`-coefficient, splits over `ℝ`, and has only nonnegative roots, then
`Polynomial.rectPolarization n m f` is real-stable. -/
theorem isRealStable_rectPolarization (n m : ℕ) {f : Polynomial ℝ}
    (hfdeg : f.natDegree ≤ n) (hf0 : 0 < f.coeff n)
    (hf_splits : f.Splits) (hf_roots : ∀ r ∈ f.roots, 0 ≤ r) :
    (Polynomial.rectPolarization n m f).IsRealStable := by
  rw [isRealStable_iff]; right; intro z hz
  let x : Fin n → ℂ := fun r ↦ z (Sum.inl r)
  let y : Fin (n + m) → ℂ := fun s ↦ z (Sum.inr s)
  have hx : ∀ r, 0 < (x r).im := fun r ↦ hz (Sum.inl r)
  have hy : ∀ s, 0 < (y s).im := fun s ↦ hz (Sum.inr s)
  rw [Polynomial.rectPolarization_def, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      aeval z (C (f.coeff (n - i) / (((n.choose i * (n + m).choose i : ℕ) : ℝ))) *
          rename Sum.inl (esymm (Fin n) ℝ (n - i)) *
          rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - i))) =
        ((f.coeff (n - i) : ℂ) / ((n.choose i : ℂ) * ((n + m).choose i : ℂ))) *
          (Finset.univ.val.map y).esymm (n + m - i) *
          (Finset.univ.val.map x).esymm (n - i) := fun i _ ↦ by
    rw [map_mul, map_mul, aeval_C, aeval_rename, aeval_rename, aeval_esymm_eq_multiset_esymm,
      aeval_esymm_eq_multiset_esymm, Complex.coe_algebraMap, show (z ∘ Sum.inl) = x from rfl,
      show (z ∘ Sum.inr) = y from rfl]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect]
  let α : ℕ → ℂ := fun k ↦
    ((f.coeff k : ℂ) / ((n.choose k : ℂ) * ((n + m).choose (m + k) : ℂ))) *
      (Finset.univ.val.map y).esymm (m + k)
  have hsum_x : (∑ k ∈ Finset.range (n + 1),
      ((f.coeff (n - (n + 1 - 1 - k)) : ℂ) /
          ((n.choose (n + 1 - 1 - k) : ℂ) * ((n + m).choose (n + 1 - 1 - k) : ℂ))) *
        (Finset.univ.val.map y).esymm (n + m - (n + 1 - 1 - k)) *
        (Finset.univ.val.map x).esymm (n - (n + 1 - 1 - k))) =
      ∑ k ∈ Finset.range (n + 1), α k * (Finset.univ.val.map x).esymm k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
      show n + m - (n - k) = m + k by omega, Nat.choose_symm (by omega : k ≤ n),
      show (n + m).choose (n - k) = (n + m).choose (m + k) by
        rw [← Nat.choose_symm (by omega : m + k ≤ n + m), show n + m - (m + k) = n - k by omega]]
  rw [hsum_x]
  have hy_prod : (Finset.univ.val.map y).esymm (m + n) ≠ 0 := by
    have hpcs : (Finset.univ : Finset (Fin (n + m))).powersetCard (n + m) = {Finset.univ} := by
      have h := Finset.powersetCard_self (Finset.univ : Finset (Fin (n + m)))
      simp only [Finset.card_univ, Fintype.card_fin] at h; exact h
    rw [show m + n = n + m by omega, Finset.esymm_map_val, hpcs, Finset.sum_singleton]
    exact Finset.prod_ne_zero_iff.mpr fun s _ hs ↦ by
      have hys := hy s; change 0 < (z (Sum.inr s)).im at hys
      rw [hs, Complex.zero_im] at hys; exact lt_irrefl 0 hys
  have hαn : α n ≠ 0 := by
    dsimp [α]; rw [Nat.choose_self, show (n + m).choose (m + n) = 1 by
      rw [show m + n = n + m by omega, Nat.choose_self], Nat.cast_one, mul_one, div_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hf0.ne') hy_prod
  refine Polynomial.sum_esymm_ne_zero_of_diag_uhp n α hαn (fun u hu ↦ ?_) x hx
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  let β : ℕ → ℂ := fun j ↦
    if m ≤ j then (f.coeff (j - m) : ℂ) * u ^ (j - m) / ((n + m).choose j : ℂ) else 0
  have hdiag_x : (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℂ) * α k) * Polynomial.X ^ k).eval u =
      ∑ j ∈ Finset.range (n + m + 1), β j * (Finset.univ.val.map y).esymm j := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    conv_rhs => rw [show n + m + 1 = m + (n + 1) by omega, Finset.sum_range_add]
    have hzero : ∑ j ∈ Finset.range m, β j * (Finset.univ.val.map y).esymm j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [β, show ¬ m ≤ j by omega]
    rw [hzero, zero_add]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hnk : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, α, β, show m ≤ m + k by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]; field_simp [hnk]
  rw [hdiag_x]
  have hβ_top : β (n + m) ≠ 0 := by
    simp only [β, show m ≤ n + m by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_self,
      Nat.cast_one, div_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hf0.ne') (pow_ne_zero _ hu_ne)
  refine Polynomial.sum_esymm_ne_zero_of_diag_uhp (n + m) β hβ_top (fun v hv ↦ ?_) y hy
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hdiag_y : (∑ j ∈ Finset.range (n + m + 1),
        Polynomial.C (((n + m).choose j : ℂ) * β j) * Polynomial.X ^ j).eval v =
      v ^ m * Polynomial.aeval (u * v) f := by
    rw [← Polynomial.coe_evalRingHom, map_sum, show n + m + 1 = m + (n + 1) by omega,
      Finset.sum_range_add]
    have hzero : ∑ j ∈ Finset.range m, Polynomial.evalRingHom v
        (Polynomial.C (((n + m).choose j : ℂ) * β j) * Polynomial.X ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [β, show ¬ m ≤ j by omega]
    rw [hzero, zero_add, Polynomial.aeval_eq_sum_range' (by omega : f.natDegree < n + 1),
      Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hmk : ((n + m).choose (m + k) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, β, show m ≤ m + k by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, Algebra.smul_def, Complex.coe_algebraMap]
    field_simp [hmk]; rw [pow_add, mul_pow]; ring
  rw [hdiag_y]
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf0
  rw [hf_splits.eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod,
    Complex.coe_algebraMap]
  refine mul_ne_zero (pow_ne_zero _ hv_ne)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
      (Multiset.prod_ne_zero fun h0 ↦ ?_))
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩; rcases Multiset.mem_map.mp hq with ⟨r, hr, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap] at hq0
  exact mul_ne_zero_of_im_pos_complex hu hv (hf_roots r hr) hq0

end WalshStability

/-! ### Real-stability operations and block elimination -/

section RealStabilityOps

private lemma isRealStable_rename {σ τ : Type*} (f : σ → τ) {p : MvPolynomial σ ℝ}
    (hp : p.IsRealStable) : (rename f p).IsRealStable := by
  rw [isRealStable_iff] at hp ⊢
  rcases hp with rfl | hp
  · left; simp
  · right; intro w hw; rw [aeval_rename]; exact hp (w ∘ f) fun i ↦ hw (f i)

/-- Renaming variables along an equivalence preserves real-stability. -/
theorem IsRealStable.rename_equiv {σ τ : Type*} (e : σ ≃ τ) {p : MvPolynomial σ ℝ}
    (hp : p.IsRealStable) : (rename e p).IsRealStable := isRealStable_rename e hp

/-- Embedding variables via `Sum.inl` preserves real-stability. -/
theorem IsRealStable.rename_inl {σ τ : Type*} {p : MvPolynomial σ ℝ} (hp : p.IsRealStable) :
    (rename (Sum.inl : σ → σ ⊕ τ) p).IsRealStable := isRealStable_rename Sum.inl hp

/-- Embedding variables via `Sum.inr` preserves real-stability. -/
theorem IsRealStable.rename_inr {σ τ : Type*} {p : MvPolynomial τ ℝ} (hp : p.IsRealStable) :
    (rename (Sum.inr : τ → σ ⊕ τ) p).IsRealStable := isRealStable_rename Sum.inr hp

/-- Evaluation of `p : MvPolynomial (Fin (m + 1)) ℝ` setting `X (Fin.last m)` to `1`. -/
noncomputable def evalLastOne {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  aeval (Fin.snoc X (1 : MvPolynomial (Fin m) ℝ)) p

lemma evalLastOne_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℝ) :
    evalLastOne p = aeval (Fin.snoc X (1 : MvPolynomial (Fin m) ℝ)) p := by rfl

@[simp]
lemma aeval_evalLastOne {m : ℕ} {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (p : MvPolynomial (Fin (m + 1)) ℝ) (z : Fin m → A) :
    aeval z (evalLastOne p) = aeval (Fin.snoc z 1) p := by
  have h : (aeval z).comp (aeval (Fin.snoc X (1 : MvPolynomial (Fin m) ℝ))) =
      aeval (Fin.snoc z (1 : A)) :=
    MvPolynomial.algHom_ext fun i ↦ by cases i using Fin.lastCases <;> simp
  exact AlgHom.congr_fun h p

/-- Setting the last variable to `1` preserves real-stability. -/
theorem IsRealStable.evalLastOne {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsRealStable) : (MvPolynomial.evalLastOne p).IsRealStable := by
  let shiftOne : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
    Fin.lastCases (X (Fin.last m) + 1) fun j ↦ X j.castSucc
  let q : MvPolynomial (Fin (m + 1)) ℝ := aeval shiftOne p
  have hq_rs : q.IsRealStable := by
    rw [isRealStable_iff] at hp ⊢
    rcases hp with rfl | hp
    · left; simp [q]
    · right; intro w hw
      have hcomp : (aeval w).comp (aeval shiftOne) =
          aeval (Fin.lastCases (w (Fin.last m) + 1) fun j ↦ w j.castSucc) :=
        MvPolynomial.algHom_ext fun i ↦ by
          cases i using Fin.lastCases with | last => simp [shiftOne] | cast j => simp [shiftOne]
      change (aeval w).comp (aeval shiftOne) p ≠ 0; rw [hcomp]
      exact hp _ fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hw (Fin.last m) | cast j => simpa using hw j.castSucc
  have heq : MvPolynomial.evalLastZero q = MvPolynomial.evalLastOne p := by
    rw [evalLastZero_def, evalLastOne_def]
    have h : (aeval (Fin.snoc X (0 : MvPolynomial (Fin m) ℝ))).comp (aeval shiftOne) =
        aeval (Fin.snoc X (1 : MvPolynomial (Fin m) ℝ)) :=
      MvPolynomial.algHom_ext fun i ↦ by
        cases i using Fin.lastCases with
        | last => dsimp [shiftOne]; simp | cast j => dsimp [shiftOne]; simp
    exact AlgHom.congr_fun h p
  rw [← heq]; exact hq_rs.evalLastZero

private def sumFinSuccEquiv {σ : Type*} {k m : ℕ} (eσ : σ ⊕ Fin k ≃ Fin m) :
    σ ⊕ Fin (k + 1) ≃ Fin (m + 1) where
  toFun
    | Sum.inl s => (eσ (Sum.inl s)).castSucc
    | Sum.inr r => r.lastCases (Fin.last m) fun j ↦ (eσ (Sum.inr j)).castSucc
  invFun := Fin.lastCases (Sum.inr (Fin.last k)) fun i ↦ match eσ.symm i with
    | Sum.inl s => Sum.inl s
    | Sum.inr j => Sum.inr j.castSucc
  left_inv x := by
    rcases x with s | r
    · simp
    · cases r using Fin.lastCases with | last => simp | cast j => simp
  right_inv i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases h : eσ.symm i with
      | inl s =>
        simp only [Fin.lastCases_castSucc, h]
        exact congrArg Fin.castSucc (eσ.symm_apply_eq.mp h).symm
      | inr j =>
        simp only [Fin.lastCases_castSucc, h]
        exact congrArg Fin.castSucc (eσ.symm_apply_eq.mp h).symm

private lemma sumFinSuccEquiv_inl {σ : Type*} {k m : ℕ} (eσ : σ ⊕ Fin k ≃ Fin m) (s : σ) :
    sumFinSuccEquiv eσ (Sum.inl s) = (eσ (Sum.inl s)).castSucc := by rfl

private lemma sumFinSuccEquiv_inr_last {σ : Type*} {k m : ℕ} (eσ : σ ⊕ Fin k ≃ Fin m) :
    sumFinSuccEquiv eσ (Sum.inr (Fin.last k)) = Fin.last m := by
  change Fin.lastCases (Fin.last m) _ (Fin.last k) = Fin.last m; exact Fin.lastCases_last

private lemma sumFinSuccEquiv_inr_cast {σ : Type*} {k m : ℕ} (eσ : σ ⊕ Fin k ≃ Fin m)
    (j : Fin k) : sumFinSuccEquiv eσ (Sum.inr j.castSucc) = (eσ (Sum.inr j)).castSucc := by
  change Fin.lastCases (Fin.last m) _ j.castSucc = (eσ (Sum.inr j)).castSucc
  exact Fin.lastCases_castSucc j

private lemma isRealStable_evalInrOne {σ : Type*} [Finite σ] :
    ∀ {l : ℕ} (p : MvPolynomial (σ ⊕ Fin l) ℝ), p.IsRealStable →
      (aeval (Sum.elim X (fun _ ↦ (1 : MvPolynomial σ ℝ))) p).IsRealStable
  | 0, p, hp => by
    rw [show aeval (Sum.elim (X : σ → MvPolynomial σ ℝ) (fun _ ↦ 1)) =
        rename (Sum.elim id finZeroElim) from MvPolynomial.algHom_ext fun x ↦ by
      rcases x with s | r
      · simp
      · exact Fin.elim0 r]
    exact isRealStable_rename _ hp
  | l + 1, p, hp => by
    let step : MvPolynomial (σ ⊕ Fin (l + 1)) ℝ →ₐ[ℝ] MvPolynomial (σ ⊕ Fin l) ℝ :=
      aeval (Sum.elim (fun s ↦ X (Sum.inl s))
        (Fin.snoc (fun j ↦ X (Sum.inr j)) (1 : MvPolynomial (σ ⊕ Fin l) ℝ)))
    have hstep_rs : (step p).IsRealStable := by
      obtain ⟨m, ⟨eσ⟩⟩ := Finite.exists_equiv_fin (σ ⊕ Fin l); let e := sumFinSuccEquiv eσ
      have heq : rename eσ.symm (MvPolynomial.evalLastOne (rename e p)) = step p := by
        rw [evalLastOne_def, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
        exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun x ↦ by
          rcases x with s | r
          · simp [e, sumFinSuccEquiv_inl, step]
          · cases r using Fin.lastCases with
            | last => simp [e, sumFinSuccEquiv_inr_last, step]
            | cast j => simp [e, sumFinSuccEquiv_inr_cast, step]) p
      rw [← heq]; exact (hp.rename_equiv e).evalLastOne.rename_equiv eσ.symm
    rw [← show (aeval (Sum.elim (X : σ → MvPolynomial σ ℝ) (fun _ ↦ 1))).comp step =
        aeval (Sum.elim X (fun _ ↦ (1 : MvPolynomial σ ℝ))) from MvPolynomial.algHom_ext fun x ↦ by
      rcases x with s | r
      · simp [step]
      · cases r using Fin.lastCases with | last => simp [step] | cast j => simp [step]]
    exact isRealStable_evalInrOne (step p) hstep_rs

/-- Diagonal derivative-and-zero-evaluation
`(pderiv i.castSucc p + pderiv (Fin.last k) p)|_{last=0}` preserves real-stability. -/
theorem IsRealStable.diagAddDerivEvalZero {k : ℕ} (i : Fin k)
    {p : MvPolynomial (Fin (k + 1)) ℝ} (hp : p.IsRealStable) :
    (MvPolynomial.evalLastZero (pderiv i.castSucc p + pderiv (Fin.last k) p)).IsRealStable := by
  classical
  let shiftTwo : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℝ :=
    Fin.lastCases (X (Fin.last k))
      fun j ↦ if j = i then X i.castSucc + X (Fin.last k) else X j.castSucc
  let q : MvPolynomial (Fin (k + 1)) ℝ := aeval shiftTwo p
  have hq_rs : q.IsRealStable := by
    rw [isRealStable_iff] at hp ⊢
    rcases hp with rfl | hp
    · left; simp [q]
    · right; intro w hw
      have hcomp : (aeval w).comp (aeval shiftTwo) =
          aeval (Fin.lastCases (w (Fin.last k))
            fun j ↦ if j = i then w i.castSucc + w (Fin.last k) else w j.castSucc) :=
        MvPolynomial.algHom_ext fun r ↦ by
          cases r using Fin.lastCases with
          | last => simp [shiftTwo]
          | cast j => by_cases hj : j = i <;> simp [shiftTwo, hj]
      change (aeval w).comp (aeval shiftTwo) p ≠ 0; rw [hcomp]
      exact hp _ fun r ↦ by
        cases r using Fin.lastCases with
        | last => simpa using hw (Fin.last k)
        | cast j =>
          by_cases hj : j = i
          · simp only [Fin.lastCases_castSucc, hj, ↓reduceIte, Complex.add_im]
            exact add_pos (hw i.castSucc) (hw (Fin.last k))
          · simp [hj, hw j.castSucc]
  have hpderiv : pderiv (Fin.last k) q =
      aeval shiftTwo (pderiv i.castSucc p + pderiv (Fin.last k) p) := by
    change pderiv (Fin.last k) (aeval shiftTwo p) = _
    clear hp q hq_rs
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg =>
      rw [map_add (aeval shiftTwo), map_add (pderiv (Fin.last k)), hf, hg]
      simp only [map_add]; ring
    | mul_X f r hf =>
      simp only [map_mul, pderiv_mul, map_add, hf]
      have hX : pderiv (Fin.last k) (aeval shiftTwo (X r : MvPolynomial (Fin (k + 1)) ℝ)) =
          aeval shiftTwo (pderiv i.castSucc (X r : MvPolynomial (Fin (k + 1)) ℝ) +
            pderiv (Fin.last k) (X r : MvPolynomial (Fin (k + 1)) ℝ)) := by
        rw [aeval_X]
        cases r using Fin.lastCases with
        | last => simp [shiftTwo, Fin.castSucc_ne_last]
        | cast j =>
          by_cases hj : j = i
          · subst hj; simp [shiftTwo, Fin.castSucc_ne_last]
          · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hj (Fin.castSucc_injective k h)
            simp [shiftTwo, hj, hne, Fin.castSucc_ne_last]
      rw [hX, map_add (aeval shiftTwo)]; ring
  have heval : MvPolynomial.evalLastZero
        (aeval shiftTwo (pderiv i.castSucc p + pderiv (Fin.last k) p)) =
      MvPolynomial.evalLastZero (pderiv i.castSucc p + pderiv (Fin.last k) p) := by
    rw [evalLastZero_def, evalLastZero_def]
    have hcomp : (aeval (Fin.snoc X (0 : MvPolynomial (Fin k) ℝ))).comp (aeval shiftTwo) =
        aeval (Fin.snoc X (0 : MvPolynomial (Fin k) ℝ)) :=
      MvPolynomial.algHom_ext fun r ↦ by
        cases r using Fin.lastCases with
        | last => simp [shiftTwo] | cast j => by_cases hj : j = i <;> simp [shiftTwo, hj]
    exact AlgHom.congr_fun hcomp _
  rw [← show MvPolynomial.pderivLastEvalZero q =
      MvPolynomial.evalLastZero (pderiv i.castSucc p + pderiv (Fin.last k) p)
    by rw [pderivLastEvalZero_def, hpderiv, heval]]
  exact hq_rs.pderivLastEvalZero

private lemma pderiv_rename_eq_zero_of_ne {α β : Type*} {f : α → β} {b : β}
    (hb : ∀ a, f a ≠ b) (p : MvPolynomial α ℝ) : pderiv b (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp => simp [hp, pderiv_X_of_ne (hb a)]

/-- Single variable-pair elimination on `σ ⊕ Fin (k + 1)`: applies `pderiv (inl i) + pderiv
(inr (Fin.last k))` and evaluates `inr (Fin.last k)` to `0`. -/
noncomputable def elimPairLast {σ : Type*} {k : ℕ} (i : σ)
    (p : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) : MvPolynomial (σ ⊕ Fin k) ℝ :=
  aeval (Sum.elim (fun s ↦ X (Sum.inl s))
    (Fin.snoc (fun j ↦ X (Sum.inr j)) (0 : MvPolynomial (σ ⊕ Fin k) ℝ)))
    (pderiv (Sum.inl i) p + pderiv (Sum.inr (Fin.last k)) p)

lemma elimPairLast_def {σ : Type*} {k : ℕ} (i : σ) (p : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) :
    elimPairLast i p =
      aeval (Sum.elim (fun s ↦ X (Sum.inl s))
        (Fin.snoc (fun j ↦ X (Sum.inr j)) (0 : MvPolynomial (σ ⊕ Fin k) ℝ)))
        (pderiv (Sum.inl i) p + pderiv (Sum.inr (Fin.last k)) p) := by rfl

@[simp]
lemma elimPairLast_add {σ : Type*} {k : ℕ} (i : σ)
    (p q : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) :
    elimPairLast i (p + q) = elimPairLast i p + elimPairLast i q := by
  rw [elimPairLast_def, elimPairLast_def, elimPairLast_def,
    (pderiv (Sum.inl i)).map_add, (pderiv (Sum.inr (Fin.last k))).map_add,
    add_add_add_comm, map_add]

@[simp]
lemma elimPairLast_smul {σ : Type*} {k : ℕ} (i : σ) (a : ℝ)
    (p : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) :
    elimPairLast i (a • p) = a • elimPairLast i p := by
  rw [elimPairLast_def, elimPairLast_def, Derivation.map_smul, Derivation.map_smul, ← smul_add,
    map_smul]

/-- `elimPairLast` preserves real-stability for finite variable types `σ`. -/
theorem IsRealStable.elimPairLast {σ : Type*} [Finite σ] {k : ℕ} (i : σ)
    {p : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ} (hp : p.IsRealStable) :
    (MvPolynomial.elimPairLast i p).IsRealStable := by
  obtain ⟨m, ⟨eσ⟩⟩ := Finite.exists_equiv_fin (σ ⊕ Fin k)
  let e := sumFinSuccEquiv eσ
  have hdiag := (hp.rename_equiv e).diagAddDerivEvalZero (eσ (Sum.inl i))
  have heq : rename eσ.symm (MvPolynomial.evalLastZero
      (pderiv (eσ (Sum.inl i)).castSucc (rename e p) +
        pderiv (Fin.last m) (rename e p))) = MvPolynomial.elimPairLast i p := by
    rw [show (eσ (Sum.inl i)).castSucc = e (Sum.inl i) from rfl,
      show Fin.last m = e (Sum.inr (Fin.last k)) from (sumFinSuccEquiv_inr_last eσ).symm,
      pderiv_rename e.injective, pderiv_rename e.injective, ← map_add, evalLastZero_def,
      MvPolynomial.elimPairLast_def, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
    have hcomp : ((rename (R := ℝ) eσ.symm).comp
        (aeval (Fin.snoc X (0 : MvPolynomial (Fin m) ℝ)))).comp (rename e) =
        aeval (Sum.elim (fun s ↦ X (Sum.inl s))
          (Fin.snoc (fun j ↦ X (Sum.inr j)) (0 : MvPolynomial (σ ⊕ Fin k) ℝ))) :=
      MvPolynomial.algHom_ext fun x ↦ by
        rcases x with s | r
        · simp [e, sumFinSuccEquiv_inl]
        · cases r using Fin.lastCases with
          | last => simp [e, sumFinSuccEquiv_inr_last]
          | cast j => simp [e, sumFinSuccEquiv_inr_cast]
    exact AlgHom.congr_fun hcomp _
  rw [← heq]; exact hdiag.rename_equiv eσ.symm

/-- Iterated block pair elimination `elimBlock ι : MvPolynomial (σ ⊕ Fin k) ℝ →ₗ[ℝ]
MvPolynomial σ ℝ`, eliminating each `inr j` against `inl (ι j)`. -/
noncomputable def elimBlock {σ : Type*} :
    ∀ {k : ℕ}, (Fin k → σ) → MvPolynomial (σ ⊕ Fin k) ℝ →ₗ[ℝ] MvPolynomial σ ℝ
  | 0, _ => (aeval (Sum.elim X finZeroElim)).toLinearMap
  | k + 1, ι =>
    (elimBlock (ι ∘ Fin.castSucc)).comp
      ({ toFun := elimPairLast (ι (Fin.last k))
         map_add' := elimPairLast_add _
         map_smul' := fun a p ↦ by simp } :
        MvPolynomial (σ ⊕ Fin (k + 1)) ℝ →ₗ[ℝ] MvPolynomial (σ ⊕ Fin k) ℝ)

/-- Base case `k = 0` of `elimBlock`. -/
@[simp] lemma elimBlock_zero {σ : Type*} (ι : Fin 0 → σ) (p : MvPolynomial (σ ⊕ Fin 0) ℝ) :
    elimBlock ι p = aeval (Sum.elim X finZeroElim) p := by rfl

/-- Step case `k + 1` of `elimBlock`. -/
lemma elimBlock_succ {σ : Type*} {k : ℕ} (ι : Fin (k + 1) → σ)
    (p : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) :
    elimBlock ι p = elimBlock (ι ∘ Fin.castSucc) (elimPairLast (ι (Fin.last k)) p) := by rfl

/-- Iterated block pair elimination preserves real-stability for finite `σ`. -/
theorem IsRealStable.elimBlock {σ : Type*} [Finite σ] :
    ∀ {k : ℕ} (ι : Fin k → σ) {p : MvPolynomial (σ ⊕ Fin k) ℝ},
      p.IsRealStable → (MvPolynomial.elimBlock ι p).IsRealStable
  | 0, ι, p, hp => by
    rw [elimBlock_zero]
    rw [show aeval (Sum.elim (X : σ → MvPolynomial σ ℝ) finZeroElim) =
        rename (Sum.elim id finZeroElim) from MvPolynomial.algHom_ext fun x ↦ by
      rcases x with s | r
      · simp
      · exact Fin.elim0 r]
    exact isRealStable_rename _ hp
  | _ + 1, ι, p, hp => by
    rw [elimBlock_succ]; exact IsRealStable.elimBlock (ι ∘ Fin.castSucc) (hp.elimPairLast _)

private lemma elimBlock_pull_left {σ : Type*} :
    ∀ {k : ℕ} (ι : Fin k → σ) (Q : MvPolynomial σ ℝ),
      (∀ j, pderiv (ι j) Q = 0) →
      ∀ P : MvPolynomial (σ ⊕ Fin k) ℝ,
        elimBlock ι (rename Sum.inl Q * P) = Q * elimBlock ι P
  | 0, ι, Q, _, P => by
    rw [elimBlock_zero, elimBlock_zero, map_mul, aeval_rename]
    have hid : aeval ((Sum.elim (X : σ → MvPolynomial σ ℝ) finZeroElim) ∘ Sum.inl) =
        AlgHom.id ℝ (MvPolynomial σ ℝ) := MvPolynomial.algHom_ext fun s ↦ by simp
    rw [AlgHom.congr_fun hid Q, AlgHom.id_apply]
  | k + 1, ι, Q, hQ, P => by
    rw [elimBlock_succ, elimBlock_succ, elimPairLast_def]
    have hd1 : pderiv (Sum.inl (ι (Fin.last k))) (rename (Sum.inl : σ → σ ⊕ Fin (k + 1)) Q) =
        0 := by rw [pderiv_rename Sum.inl_injective, hQ (Fin.last k), map_zero]
    have hd2 : pderiv (Sum.inr (Fin.last k)) (rename (Sum.inl : σ → σ ⊕ Fin (k + 1)) Q) = 0 :=
      pderiv_rename_eq_zero_of_ne (fun _ ↦ by simp) Q
    rw [pderiv_mul, pderiv_mul, hd1, hd2]; simp only [zero_mul, zero_add]
    rw [← mul_add, map_mul, aeval_rename]
    have hQ_in : aeval (Sum.elim (fun s ↦ X (Sum.inl s))
          (Fin.snoc (fun j ↦ X (Sum.inr j)) (0 : MvPolynomial (σ ⊕ Fin k) ℝ)) ∘ Sum.inl) Q =
        rename Sum.inl Q := by rw [rename_eq_aeval]; rfl
    rw [hQ_in]; exact elimBlock_pull_left (ι ∘ Fin.castSucc) Q (fun j ↦ hQ j.castSucc) _

private lemma elimPairLast_mul_invariant {σ : Type*} {k : ℕ} {i : σ}
    {A F : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ}
    (hA1 : pderiv (Sum.inl i) A = 0) (hA2 : pderiv (Sum.inr (Fin.last k)) A = 0) :
    elimPairLast i (A * F) =
      aeval (Sum.elim (fun s ↦ X (Sum.inl s))
        (Fin.snoc (fun j ↦ X (Sum.inr j)) (0 : MvPolynomial (σ ⊕ Fin k) ℝ))) A *
        elimPairLast i F := by
  rw [elimPairLast_def, elimPairLast_def, pderiv_mul, pderiv_mul, hA1, hA2]
  simp only [zero_mul, zero_add]; rw [← mul_add, map_mul]

private lemma prod_fin_succ_split {M : Type*} [CommMonoid M] {k : ℕ}
    (S : Finset (Fin (k + 1))) (f : Fin (k + 1) → M) :
    ∏ r ∈ S, f r =
      (∏ j ∈ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn, f j.castSucc) *
        (if Fin.last k ∈ S then f (Fin.last k) else 1) := by
  classical
  rw [show ∏ r ∈ S, f r = ∏ r : Fin (k + 1), if r ∈ S then f r else 1 by
    rw [Finset.prod_ite_mem, Finset.univ_inter], Fin.prod_univ_castSucc]
  congr 1
  rw [← show (Finset.univ.filter fun j : Fin k ↦ j.castSucc ∈ S) =
      S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn by ext j; simp, Finset.prod_filter]

private lemma elimBlock_prod_X {σ : Type*} :
    ∀ {k : ℕ} {ι : Fin k → σ}, Function.Injective ι →
      ∀ S T : Finset (Fin k),
        elimBlock ι ((∏ r ∈ S, X (Sum.inl (ι r))) * ∏ r ∈ T, X (Sum.inr r)) =
          if S ∪ T = Finset.univ then ∏ r ∈ S ∩ T, X (ι r) else 0
  | 0, ι, _, S, T => by
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x
    have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x
    subst hS; subst hT; simp [elimBlock_zero]
  | k + 1, ι, hι, S, T => by
    classical
    let S' := S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
    let T' := T.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
    let A : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ := ∏ j ∈ S', X (Sum.inl (ι j.castSucc))
    let B : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ := ∏ j ∈ T', X (Sum.inr j.castSucc)
    let Ak : MvPolynomial (σ ⊕ Fin k) ℝ := ∏ j ∈ S', X (Sum.inl (ι j.castSucc))
    let Bk : MvPolynomial (σ ⊕ Fin k) ℝ := ∏ j ∈ T', X (Sum.inr j)
    have hAB_d1 : pderiv (Sum.inl (ι (Fin.last k))) (A * B) = 0 := by
      rw [pderiv_mul, show A = rename (fun j : Fin k ↦ Sum.inl (ι j.castSucc)) (∏ j ∈ S', X j) by
          simp [A, map_prod],
        show B = rename (fun j : Fin k ↦ Sum.inr j.castSucc) (∏ j ∈ T', X j) by
          simp [B, map_prod],
        pderiv_rename_eq_zero_of_ne (f := fun j : Fin k ↦ Sum.inl (ι j.castSucc))
          (fun j h ↦ (Fin.castSucc_ne_last j) (hι (Sum.inl.inj h))),
        pderiv_rename_eq_zero_of_ne (f := fun j : Fin k ↦ Sum.inr j.castSucc) (fun _ ↦ by simp)]
      simp
    have hAB_d2 : pderiv (Sum.inr (Fin.last k)) (A * B) = 0 := by
      rw [pderiv_mul, show A = rename (fun j : Fin k ↦ Sum.inl (ι j.castSucc)) (∏ j ∈ S', X j) by
          simp [A, map_prod],
        show B = rename (fun j : Fin k ↦ Sum.inr j.castSucc) (∏ j ∈ T', X j) by
          simp [B, map_prod],
        pderiv_rename_eq_zero_of_ne (f := fun j : Fin k ↦ Sum.inl (ι j.castSucc)) (fun _ ↦ by simp),
        pderiv_rename_eq_zero_of_ne (f := fun j : Fin k ↦ Sum.inr j.castSucc)
          (fun j h ↦ (Fin.castSucc_ne_last j) (Sum.inr.inj h))]
      simp
    have hφAB : aeval (Sum.elim (fun s ↦ X (Sum.inl s)) (Fin.snoc (fun j ↦ X (Sum.inr j))
        (0 : MvPolynomial (σ ⊕ Fin k) ℝ))) (A * B) = Ak * Bk := by simp [A, B, Ak, Bk, map_prod]
    have hpre_inter : (S ∩ T).preimage Fin.castSucc (Fin.castSucc_injective k).injOn = S' ∩ T' := by
      ext j; simp [S', T']
    have huniv_iff : S ∪ T = Finset.univ ↔
        (S' ∪ T' = Finset.univ ∧ (Fin.last k ∈ S ∨ Fin.last k ∈ T)) := by
      rw [Finset.ext_iff, Finset.ext_iff]
      exact ⟨fun h ↦ ⟨fun j ↦ by simpa [S', T'] using h j.castSucc, by simpa using h (Fin.last k)⟩,
        fun ⟨h1, h2⟩ r ↦ by
          cases r using Fin.lastCases with
          | last => simpa using h2
          | cast j => simpa [S', T'] using h1 j⟩
    have ih_k : elimBlock (ι ∘ Fin.castSucc) (Ak * Bk) =
        if S' ∪ T' = Finset.univ then ∏ r ∈ S' ∩ T', X (ι r.castSucc) else 0 :=
      elimBlock_prod_X (ι := ι ∘ Fin.castSucc) (hι.comp (Fin.castSucc_injective k)) S' T'
    rw [elimBlock_succ, prod_fin_succ_split S, prod_fin_succ_split T,
      show (A * if Fin.last k ∈ S then X (Sum.inl (ι (Fin.last k))) else 1) *
          (B * if Fin.last k ∈ T then X (Sum.inr (Fin.last k)) else 1) =
        (A * B) * ((if Fin.last k ∈ S then X (Sum.inl (ι (Fin.last k))) else 1) *
          (if Fin.last k ∈ T then X (Sum.inr (Fin.last k)) else 1)) by ring,
      elimPairLast_mul_invariant hAB_d1 hAB_d2, hφAB, prod_fin_succ_split (S ∩ T), hpre_inter]
    simp_rw [huniv_iff]
    have hne_lr : (Sum.inr (Fin.last k) : σ ⊕ Fin (k + 1)) ≠ Sum.inl (ι (Fin.last k)) := by simp
    have hne_rl : (Sum.inl (ι (Fin.last k)) : σ ⊕ Fin (k + 1)) ≠ Sum.inr (Fin.last k) := by simp
    by_cases hS : Fin.last k ∈ S <;> by_cases hT : Fin.last k ∈ T
    · have helim : elimPairLast (ι (Fin.last k))
          ((X (Sum.inl (ι (Fin.last k))) : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) *
            X (Sum.inr (Fin.last k))) = rename Sum.inl (X (ι (Fin.last k))) := by
        simp [elimPairLast_def, pderiv_X_of_ne hne_lr, pderiv_X_of_ne hne_rl, add_comm]
      simp only [hS, hT, ↓reduceIte, Finset.mem_inter, true_or, and_true]
      rw [helim, mul_comm (Ak * Bk), elimBlock_pull_left (ι ∘ Fin.castSucc) (X (ι (Fin.last k)))
          (fun j ↦ pderiv_X_of_ne (hι.ne (Fin.castSucc_ne_last j)).symm) (Ak * Bk), ih_k]
      split_ifs <;> ring
    · have helim : elimPairLast (ι (Fin.last k))
          (X (Sum.inl (ι (Fin.last k))) : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) = 1 := by
        simp [elimPairLast_def, pderiv_X_of_ne hne_rl]
      simp only [hS, hT, ↓reduceIte, Finset.mem_inter, and_false, true_or, and_true, mul_one]
      rw [helim, mul_one, ih_k]
    · have helim : elimPairLast (ι (Fin.last k))
          (X (Sum.inr (Fin.last k)) : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) = 1 := by
        simp [elimPairLast_def, pderiv_X_of_ne hne_lr]
      simp only [hS, hT, ↓reduceIte, Finset.mem_inter, or_true, and_true, one_mul, mul_one]
      rw [helim, mul_one, ih_k]
    · simp only [hS, hT, ↓reduceIte, or_self, and_false, mul_one]
      rw [show elimPairLast (ι (Fin.last k)) (1 : MvPolynomial (σ ⊕ Fin (k + 1)) ℝ) = 0 by
        simp [elimPairLast_def], mul_zero, map_zero]

private lemma card_union_univ_inter_fiber {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hab : a + b ≤ k)
    {R : Finset (Fin k)} (hR : R ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - (a + b))) :
    (((Finset.univ.powersetCard (k - a) ×ˢ Finset.univ.powersetCard (k - b)).filter
      fun p : Finset (Fin k) × Finset (Fin k) ↦ p.1 ∪ p.2 = Finset.univ).filter
        fun p ↦ p.1 ∩ p.2 = R).card = (a + b).choose a := by
  classical
  rw [Finset.mem_powersetCard] at hR
  have hbij : (((Finset.univ.powersetCard (k - a) ×ˢ Finset.univ.powersetCard (k - b)).filter
      fun p : Finset (Fin k) × Finset (Fin k) ↦ p.1 ∪ p.2 = Finset.univ).filter
        fun p ↦ p.1 ∩ p.2 = R).card = ((Finset.univ \ R).powersetCard a).card := by
    refine Finset.card_nbij' (fun p ↦ Finset.univ \ p.1) (fun A ↦ (Finset.univ \ A, R ∪ A))
      (fun p hp ↦ ?_) (fun A hA ↦ ?_) (fun p hp ↦ ?_) (fun A _ ↦ by ext x; simp)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hp
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
      · rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun hxR ↦ hx.2 (Finset.mem_inter.mp (hp.2 ▸ hxR)).1⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hp.1.1.1]; omega
    · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
      have hdisj : Disjoint R A := Finset.disjoint_left.mpr fun x hxR hxA ↦
        (Finset.mem_sdiff.mp (hA.1 hxA)).2 hxR
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨⟨⟨by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hA.2],
        by rw [Finset.card_union_of_disjoint hdisj, hR.2, hA.2]; omega⟩,
        by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto⟩,
        by ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union]; exact ⟨fun ⟨hxA, h⟩ ↦ h.resolve_right hxA,
            fun hxR ↦ ⟨fun hxA ↦ Finset.disjoint_left.mp hdisj hxR hxA, Or.inl hxR⟩⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext (by ext x; simp) (by
        ext x; have hx1 := Finset.ext_iff.mp hp.1.2 x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx1
        have hx2 := Finset.ext_iff.mp hp.2 x; simp only [Finset.mem_inter] at hx2
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto)
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hR.2, show k - (k - (a + b)) = a + b by omega]

private lemma elimBlock_esymm {σ : Type*} {k : ℕ} {ι : Fin k → σ} (hι : Function.Injective ι)
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    elimBlock ι
        (rename (Sum.inl ∘ ι) (esymm (Fin k) ℝ (k - a)) *
          rename Sum.inr (esymm (Fin k) ℝ (k - b))) =
      if a + b ≤ k then
        C (((a + b).choose a : ℕ) : ℝ) * rename ι (esymm (Fin k) ℝ (k - (a + b)))
      else 0 := by
  classical
  have hL : rename (Sum.inl ∘ ι) (esymm (Fin k) ℝ (k - a)) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - a),
        ∏ r ∈ S, (X (Sum.inl (ι r)) : MvPolynomial (σ ⊕ Fin k) ℝ) := by
    rw [esymm, map_sum]; exact Finset.sum_congr rfl fun S _ ↦ by simp [map_prod]
  have hR : rename Sum.inr (esymm (Fin k) ℝ (k - b)) =
      ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - b),
        ∏ r ∈ T, (X (Sum.inr r) : MvPolynomial (σ ⊕ Fin k) ℝ) := by
    rw [esymm, map_sum]; exact Finset.sum_congr rfl fun T _ ↦ by simp [map_prod]
  rw [hL, hR, Finset.sum_mul, map_sum]
  rw [show (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - a),
      elimBlock ι ((∏ r ∈ S, X (Sum.inl (ι r))) *
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - b), ∏ r ∈ T, X (Sum.inr r))) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - a),
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - b),
          if S ∪ T = Finset.univ then ∏ r ∈ S ∩ T, X (ι r) else 0 from
    Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun T _ ↦ elimBlock_prod_X hι S T]
  split_ifs with hab
  · let P := ((Finset.univ : Finset (Fin k)).powersetCard (k - a) ×ˢ
        (Finset.univ : Finset (Fin k)).powersetCard (k - b)).filter
        fun p ↦ p.1 ∪ p.2 = Finset.univ
    let Tgt := (Finset.univ : Finset (Fin k)).powersetCard (k - (a + b))
    have hP_sum : (∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - a),
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - b),
          if S ∪ T = Finset.univ then (∏ r ∈ S ∩ T, X (ι r) : MvPolynomial σ ℝ) else 0) =
        ∑ p ∈ P, ∏ r ∈ p.1 ∩ p.2, X (ι r) := by
      rw [← Finset.sum_product']; simp only [P, Finset.sum_filter]
    have hmaps : Set.MapsTo (fun p : Finset (Fin k) × Finset (Fin k) ↦ p.1 ∩ p.2) P Tgt := by
      intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard] at hp
      have huc := Finset.card_union_add_card_inter p.1 p.2
      rw [hp.2, Finset.card_univ, Fintype.card_fin] at huc
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      dsimp only; have h1 := hp.1.1.2; have h2 := hp.1.2.2; omega
    rw [hP_sum, ← Finset.sum_fiberwise_of_maps_to (s := P) (t := Tgt)
      (g := fun p ↦ p.1 ∩ p.2) (f := fun p ↦ ∏ r ∈ p.1 ∩ p.2, (X (ι r) : MvPolynomial σ ℝ))
      hmaps, esymm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hconst : (∑ p ∈ P with p.1 ∩ p.2 = R,
          ∏ r ∈ p.1 ∩ p.2, (X (ι r) : MvPolynomial σ ℝ)) =
        ∑ _ ∈ P.filter (fun p ↦ p.1 ∩ p.2 = R), ∏ r ∈ R, (X (ι r) : MvPolynomial σ ℝ) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, card_union_univ_inter_fiber ha hb hab hR, nsmul_eq_mul, map_prod]
    simp [map_natCast]
  · refine Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun T hT ↦ ?_
    rw [Finset.mem_powersetCard] at hS hT
    have hne : S ∪ T ≠ Finset.univ := fun hu ↦ by
      have hcard := Finset.card_union_le S T
      rw [hu, Finset.card_univ, Fintype.card_fin, hS.2, hT.2] at hcard; omega
    simp [hne]

private lemma choose_div_choose_mul_choose (N a b : ℕ) (hab : a + b ≤ N) :
    (((a + b).choose a : ℕ) : ℝ) / (((N.choose a : ℕ) : ℝ) * ((N.choose b : ℕ) : ℝ)) =
      (((N - a).factorial * (N - b).factorial : ℕ) : ℝ) /
        (((N.factorial * (N - a - b).factorial : ℕ) : ℝ) * ((N.choose (a + b) : ℕ) : ℝ)) := by
  have hcast : ∀ {y x : ℕ}, x ≤ y →
      ((y.choose x : ℕ) : ℝ) = (y.factorial : ℝ) / ((x.factorial : ℝ) * ((y - x).factorial : ℝ)) :=
    fun {y x} hxy ↦ by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hxy)
  rw [hcast (by omega : a ≤ a + b), hcast (by omega : a ≤ N), hcast (by omega : b ≤ N),
    hcast hab, show a + b - a = b by omega, show N - (a + b) = N - a - b by omega]
  push_cast
  field_simp [show (a.factorial : ℝ) ≠ 0 by positivity, show (b.factorial : ℝ) ≠ 0 by positivity,
    show ((a + b).factorial : ℝ) ≠ 0 by positivity, show (N.factorial : ℝ) ≠ 0 by positivity,
    show ((N - a).factorial : ℝ) ≠ 0 by positivity, show ((N - b).factorial : ℝ) ≠ 0 by positivity,
    show ((N - a - b).factorial : ℝ) ≠ 0 by positivity]

/-- **Block-elimination identity for rectangular convolution**: applying `elimBlock` to the `(x, u)`
and `(y, v)` pairs in the product of rectangular polarizations of `f` and `g` produces the
rectangular polarization of `Polynomial.rectAddConv n m f g`. -/
theorem elimBlock_rectPolarization (n m : ℕ) (f g : Polynomial ℝ) :
    MvPolynomial.elimBlock Sum.inr
      (MvPolynomial.elimBlock (Sum.inl ∘ Sum.inl : Fin n → (Fin n ⊕ Fin (n + m)) ⊕ Fin (n + m))
        (rename (Sum.inl ∘ Sum.inl) (Polynomial.rectPolarization n m f) *
          rename (Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inr s)))
            (Polynomial.rectPolarization n m g))) =
      Polynomial.rectPolarization n m (Polynomial.rectAddConv n m f g) := by
  let σ₁ := (Fin n ⊕ Fin (n + m)) ⊕ Fin (n + m)
  let ι₁ : Fin n → σ₁ := Sum.inl ∘ Sum.inl
  let lEmbed : Fin n ⊕ Fin (n + m) → σ₁ ⊕ Fin n := Sum.inl ∘ Sum.inl
  let rEmbed : Fin n ⊕ Fin (n + m) → σ₁ ⊕ Fin n :=
    Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inr s))
  change MvPolynomial.elimBlock Sum.inr (MvPolynomial.elimBlock ι₁
    (rename lEmbed (Polynomial.rectPolarization n m f) *
      rename rEmbed (Polynomial.rectPolarization n m g))) = _
  rw [Polynomial.rectPolarization_def, Polynomial.rectPolarization_def, map_sum, map_sum,
    Finset.sum_mul, map_sum, map_sum]
  have hterm_ij : ∀ i ∈ Finset.range (n + 1),
      MvPolynomial.elimBlock Sum.inr (MvPolynomial.elimBlock ι₁
        (rename lEmbed
            (C (f.coeff (n - i) / (((n.choose i * (n + m).choose i : ℕ) : ℝ))) *
              rename Sum.inl (esymm (Fin n) ℝ (n - i)) *
              rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - i))) *
          ∑ j ∈ Finset.range (n + 1),
            rename rEmbed (C (g.coeff (n - j) / (((n.choose j * (n + m).choose j : ℕ) : ℝ))) *
              rename Sum.inl (esymm (Fin n) ℝ (n - j)) *
              rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - j))))) =
      ∑ j ∈ Finset.range (n + 1),
        if i + j ≤ n then
          C ((Polynomial.rectAddGamma n m i j * f.coeff (n - i) * g.coeff (n - j)) /
              (((n.choose (i + j) * (n + m).choose (i + j) : ℕ) : ℝ))) *
            rename Sum.inl (esymm (Fin n) ℝ (n - (i + j))) *
            rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - (i + j)))
        else 0 := fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    let ci : ℝ := f.coeff (n - i) / (((n.choose i * (n + m).choose i : ℕ) : ℝ))
    let cj : ℝ := g.coeff (n - j) / (((n.choose j * (n + m).choose j : ℕ) : ℝ))
    let Yij : MvPolynomial σ₁ ℝ :=
      rename (Sum.inl ∘ Sum.inr) (esymm (Fin (n + m)) ℝ (n + m - i)) *
        rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - j))
    let Xij : MvPolynomial (σ₁ ⊕ Fin n) ℝ :=
      rename (Sum.inl ∘ ι₁) (esymm (Fin n) ℝ (n - i)) * rename Sum.inr (esymm (Fin n) ℝ (n - j))
    have hprod_eq :
        rename lEmbed (C ci * rename Sum.inl (esymm (Fin n) ℝ (n - i)) *
            rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - i))) *
          rename rEmbed (C cj * rename Sum.inl (esymm (Fin n) ℝ (n - j)) *
            rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - j))) =
        (ci * cj) • (rename Sum.inl Yij * Xij) := by
      simp only [map_mul, rename_C, rename_rename, show lEmbed ∘ Sum.inl = Sum.inl ∘ ι₁ from rfl,
        show lEmbed ∘ Sum.inr = Sum.inl ∘ Sum.inl ∘ Sum.inr from rfl,
        show rEmbed ∘ Sum.inl = Sum.inr from rfl,
        show rEmbed ∘ Sum.inr = Sum.inl ∘ Sum.inr from rfl, Algebra.smul_def]
      dsimp [Yij, Xij]; simp only [map_mul, rename_rename]; ring
    have hY_pderiv : ∀ r : Fin n, pderiv (ι₁ r) Yij = 0 := fun r ↦ by
      dsimp [Yij]; rw [pderiv_mul, pderiv_rename_eq_zero_of_ne (fun _ h ↦ by cases h) _,
        pderiv_rename_eq_zero_of_ne (fun _ h ↦ by cases h) _, zero_mul, mul_zero, add_zero]
    rw [hprod_eq, LinearMap.map_smul, LinearMap.map_smul, elimBlock_pull_left ι₁ Yij hY_pderiv Xij]
    change (ci * cj) • MvPolynomial.elimBlock Sum.inr (Yij * MvPolynomial.elimBlock ι₁ Xij) = _
    dsimp only [Xij]
    rw [elimBlock_esymm (ι := ι₁) (fun a b h ↦ Sum.inl.inj (Sum.inl.inj h)) (by omega) (by omega)]
    split_ifs with hij
    · have hcomm : Yij * (C (((i + j).choose i : ℕ) : ℝ) *
          rename ι₁ (esymm (Fin n) ℝ (n - (i + j)))) = (((i + j).choose i : ℕ) : ℝ) •
            (rename Sum.inl (rename Sum.inl (esymm (Fin n) ℝ (n - (i + j)))) * Yij) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, rename_rename]; ring
      rw [hcomm, LinearMap.map_smul, elimBlock_pull_left Sum.inr _ (fun s ↦
        pderiv_rename_eq_zero_of_ne (fun _ h ↦ by cases h) _) Yij,
        elimBlock_esymm Sum.inr_injective (by omega) (by omega)]
      simp only [show i + j ≤ n + m by omega, ↓reduceIte]
      have hgamma : (((i + j).choose i : ℕ) : ℝ) * ((((i + j).choose i : ℕ) : ℝ) * (ci * cj)) =
          (Polynomial.rectAddGamma n m i j * f.coeff (n - i) * g.coeff (n - j)) /
            (((n.choose (i + j) * (n + m).choose (i + j) : ℕ) : ℝ)) := by
        have h1 := choose_div_choose_mul_choose n i j hij
        have h2 := choose_div_choose_mul_choose (n + m) i j (by omega)
        dsimp [ci, cj]; rw [Polynomial.rectAddGamma_of_add_le hij]; push_cast at h1 h2 ⊢
        calc (((i + j).choose i : ℝ) * (((i + j).choose i : ℝ) *
              (f.coeff (n - i) / ((n.choose i : ℝ) * ((n + m).choose i : ℝ)) *
                (g.coeff (n - j) / ((n.choose j : ℝ) * ((n + m).choose j : ℝ))))))
            = (((i + j).choose i : ℝ) / ((n.choose i : ℝ) * (n.choose j : ℝ))) *
                (((i + j).choose i : ℝ) / (((n + m).choose i : ℝ) * ((n + m).choose j : ℝ))) *
                (f.coeff (n - i) * g.coeff (n - j)) := by ring
          _ = _ := by rw [h1, h2]; ring
      rw [← C_mul', ← C_mul', show C (ci * cj) * (C ↑((i + j).choose i) *
            (rename Sum.inl (esymm (Fin n) ℝ (n - (i + j))) * (C ↑((i + j).choose i) *
              rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - (i + j)))))) =
          C (↑((i + j).choose i) * (↑((i + j).choose i) * (ci * cj))) *
            rename Sum.inl (esymm (Fin n) ℝ (n - (i + j))) *
            rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - (i + j))) by
          simp only [map_mul]; ring, hgamma]
    · simp only [mul_zero, map_zero, smul_zero]
  rw [Finset.sum_congr rfl hterm_ij, show (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      if i + j ≤ n then
        C ((Polynomial.rectAddGamma n m i j * f.coeff (n - i) * g.coeff (n - j)) /
            (((n.choose (i + j) * (n + m).choose (i + j) : ℕ) : ℝ))) *
          rename Sum.inl (esymm (Fin n) ℝ (n - (i + j))) *
          rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - (i + j)))
      else 0) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        C ((Polynomial.rectAddGamma n m i j * f.coeff (n - i) * g.coeff (n - j)) /
            (((n.choose (i + j) * (n + m).choose (i + j) : ℕ) : ℝ))) *
          rename Sum.inl (esymm (Fin n) ℝ (n - (i + j))) *
          rename Sum.inr (esymm (Fin (n + m)) ℝ (n + m - (i + j))) from
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    ← Finset.sum_range_diag_flip, Polynomial.rectPolarization_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_rectAddConv_sub n m (by omega : k ≤ n), Finset.sum_div, map_sum,
    Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [show i + (k - i) = k by omega]

end RealStabilityOps
end MvPolynomial
namespace Polynomial
section MainTheorem
/-- **Gribinski–Marcus Rectangular Additive Convolution Theorem**: rectangular additive convolution
preserves nonnegative real-rootedness. If `f, g : ℝ[X]` have degree at most `n`, strictly positive
`X^n`-coefficients, split over `ℝ`, and have only nonnegative roots, then
`rectAddConv n m f g` is nonnegative real-rooted. -/
theorem isNonnegRealRooted_rectAddConv (n m : ℕ) {f g : ℝ[X]}
    (hfdeg : f.natDegree ≤ n) (hgdeg : g.natDegree ≤ n)
    (hf0 : 0 < f.coeff n) (hg0 : 0 < g.coeff n)
    (hf : f.Splits ∧ ∀ r ∈ f.roots, 0 ≤ r)
    (hg : g.Splits ∧ ∀ r ∈ g.roots, 0 ≤ r) :
    (rectAddConv n m f g).IsNonnegRealRooted := by
  let h := rectAddConv n m f g
  have hconv_coeff_n : 0 < h.coeff n := by
    rw [show h = rectAddConv n m f g from rfl, coeff_n_rectAddConv]; exact mul_pos hf0 hg0
  have hconv_deg : h.natDegree = n :=
    le_antisymm (natDegree_rectAddConv_le n m f g) (le_natDegree_of_ne_zero hconv_coeff_n.ne')
  have hconv_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hconv_coeff_n
  have hconv_lead : 0 < h.leadingCoeff := by rwa [leadingCoeff, hconv_deg]
  have hprod_rs : (MvPolynomial.rename (Sum.inl ∘ Sum.inl) (rectPolarization n m f) *
      MvPolynomial.rename (Sum.elim Sum.inr (fun s ↦ Sum.inl (Sum.inr s)))
        (rectPolarization n m g)).IsRealStable :=
    (MvPolynomial.isRealStable_rename _ (MvPolynomial.isRealStable_rectPolarization n m hfdeg hf0
      hf.1 hf.2)).mul
      (MvPolynomial.isRealStable_rename _ (MvPolynomial.isRealStable_rectPolarization n m hgdeg hg0
        hg.1 hg.2))
  have helim_rs : (rectPolarization n m h).IsRealStable := by
    rw [← MvPolynomial.elimBlock_rectPolarization n m f g]; exact (hprod_rs.elimBlock _).elimBlock _
  let Q : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial (Fin n) ℝ)))
      (rectPolarization n m h)
  have hQ_rs : Q.IsRealStable :=
    MvPolynomial.isRealStable_evalInrOne (rectPolarization n m h) helim_rs
  have hQ_aeval : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (z : A),
      MvPolynomial.aeval (fun _ : Fin n ↦ z) Q = Polynomial.aeval z h := fun {A} _ _ z ↦ by
    have hcomp : (MvPolynomial.aeval (fun _ : Fin n ↦ z)).comp
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial (Fin n) ℝ)))) =
        MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ z) (fun _ : Fin (n + m) ↦ (1 : A))) :=
      MvPolynomial.algHom_ext fun x ↦ by rcases x with r | s <;> simp
    rw [show MvPolynomial.aeval (fun _ : Fin n ↦ z) Q =
      ((MvPolynomial.aeval (fun _ : Fin n ↦ z)).comp (MvPolynomial.aeval (Sum.elim MvPolynomial.X
        (fun _ ↦ (1 : MvPolynomial (Fin n) ℝ))))) (rectPolarization n m h) from rfl, hcomp]
    exact aeval_rectPolarization_diag_ones n m (natDegree_rectAddConv_le n m f g) z
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hconv_ne <| Polynomial.funext fun t ↦ by
    have h1 := hQ_aeval (A := ℝ) t; rw [h0, map_zero] at h1
    simpa [Polynomial.aeval_def] using h1.symm
  have hconv_splits : h.Splits := splits_of_aeval_complex_ne_zero hconv_ne fun z hz ↦ by
    rw [← hQ_aeval (A := ℂ) z]; exact (hQ_rs.resolve_left hQ_ne) (fun _ ↦ z) (fun _ ↦ hz)
  have hf_deg_eq : f.natDegree = n := le_antisymm hfdeg (le_natDegree_of_ne_zero hf0.ne')
  have hg_deg_eq : g.natDegree = n := le_antisymm hgdeg (le_natDegree_of_ne_zero hg0.ne')
  have hf_nn : f.IsNonnegRealRooted := ⟨⟨hf.1, by rwa [leadingCoeff, hf_deg_eq]⟩, hf.2⟩
  have hg_nn : g.IsNonnegRealRooted := ⟨⟨hg.1, by rwa [leadingCoeff, hg_deg_eq]⟩, hg.2⟩
  have hpow_alt : ∀ j ≤ n, (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ j := fun j hj ↦ by
    rw [← pow_add, show n + (n - j) = 2 * (n - j) + j by omega, pow_add, pow_mul]; norm_num
  have hcoeff_alt : ∀ (p : ℝ[X]), p.IsNonnegRealRooted → p.natDegree = n →
      ∀ i ≤ n, 0 ≤ (-1 : ℝ) ^ i * p.coeff (n - i) := fun p hp hpd i hi ↦ by
    have h1 := coeff_neg_comp_nonneg hp (n - i)
    rwa [hpd, coeff_C_mul, coeff_comp_neg_X, ← mul_assoc, hpow_alt i hi] at h1
  let hrev : ℝ[X] := C ((-1 : ℝ) ^ h.natDegree) * h.comp (-X)
  have hrev_pos : hrev.IsPosLeadRealRooted := ⟨(Splits.C _).mul hconv_splits.comp_neg_X, by
    rw [show hrev = C ((-1 : ℝ) ^ h.natDegree) * h.comp (-X) from rfl, leadingCoeff_mul,
      leadingCoeff_C, comp_neg_X_leadingCoeff_eq, ← mul_assoc, neg_one_pow_mul_self_real, one_mul]
    exact hconv_lead⟩
  have hrev_coeff : ∀ r : ℕ, 0 ≤ hrev.coeff r := fun r ↦ by
    dsimp [hrev]; rw [hconv_deg, coeff_C_mul, coeff_comp_neg_X, ← mul_assoc]
    by_cases hr : r ≤ n
    · let k := n - r
      rw [show r = n - k by omega, hpow_alt k (by omega), show h = rectAddConv n m f g from rfl,
        coeff_rectAddConv_sub n m (by omega : k ≤ n), Finset.mul_sum]
      refine Finset.sum_nonneg fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      have hk_pow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : i ≤ k)]
      rw [show (-1 : ℝ) ^ k * (rectAddGamma n m i (k - i) * f.coeff (n - i) *
            g.coeff (n - (k - i))) =
          rectAddGamma n m i (k - i) * ((-1 : ℝ) ^ i * f.coeff (n - i)) *
            ((-1 : ℝ) ^ (k - i) * g.coeff (n - (k - i))) by rw [hk_pow]; ring]
      exact mul_nonneg
        (mul_nonneg (rectAddGamma_nonneg n m i (k - i)) (hcoeff_alt f hf_nn hf_deg_eq i (by omega)))
        (hcoeff_alt g hg_nn hg_deg_eq (k - i) (by omega))
    · rw [show h.coeff r = 0 from coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < r),
        mul_zero]
  exact (isNonnegRealRooted_comp_neg_X_iff h).mp
    (hrev_pos.isNonposRealRooted_of_coeff_nonneg hrev_coeff)

/-- Companion dot-notation version of the Gribinski–Marcus theorem for nonnegative real-rooted
polynomials `f` and `g` of exact degree `n`. -/
theorem IsNonnegRealRooted.rectAddConv {f g : ℝ[X]}
    (hf : f.IsNonnegRealRooted) (hg : g.IsNonnegRealRooted)
    {n m : ℕ} (hfn : f.natDegree = n) (hgn : g.natDegree = n) :
    (rectAddConv n m f g).IsNonnegRealRooted :=
  isNonnegRealRooted_rectAddConv n m hfn.le hgn.le
    (hfn ▸ hf.leadingCoeff_pos) (hgn ▸ hg.leadingCoeff_pos)
    ⟨hf.splits, hf.2⟩ ⟨hg.splits, hg.2⟩

end MainTheorem

/-! ### Concrete benchmarks and sharpness witnesses -/

section Witnesses

/-- Positive benchmark: for `(n, m) = (1, 0)`, `(X - 1) ⊞_{1,0} (X - 2) = X - 3`, which is
nonnegative real-rooted. -/
theorem isNonnegRealRooted_rectAddConv_X_sub_one_X_sub_two :
    rectAddConv 1 0 (X - C 1) (X - C 2) = X - C 3 ∧
      (rectAddConv 1 0 (X - C 1) (X - C 2)).IsNonnegRealRooted := by
  have heq : rectAddConv 1 0 (X - C 1) (X - C 2) = X - C 3 := by
    ext k; rcases k with _ | _ | k <;> simp [Finset.sum_range_succ, rectAddGamma_def, Nat.factorial,
      coeff_X, coeff_C, coeff_one]; norm_num
  exact ⟨heq, heq ▸ isNonnegRealRooted_X_sub_C_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)⟩

/-- Sharpness witness (failure without real-rootedness): `(X^2 + 1) ⊞_{2,0} (X^2 + 1) = X^2 + 2`,
which fails to split over `ℝ` and is not nonnegative real-rooted. -/
theorem not_isNonnegRealRooted_rectAddConv_X_sq_add_one :
    rectAddConv 2 0 (X ^ 2 + 1) (X ^ 2 + 1) = X ^ 2 + 2 ∧
      ¬ (rectAddConv 2 0 (X ^ 2 + 1) (X ^ 2 + 1)).IsNonnegRealRooted := by
  have heq : rectAddConv 2 0 (X ^ 2 + 1) (X ^ 2 + 1) = X ^ 2 + 2 := by
    ext k; rcases k with _ | _ | _ | k <;> simp [Finset.sum_range_succ, rectAddGamma_def,
      Nat.factorial, coeff_X_pow, coeff_one]; norm_num
  refine ⟨heq, fun h ↦ ?_⟩; rw [heq] at h
  have hne : (X ^ 2 + 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0; simp at this
  have hdeg : (X ^ 2 + 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hempty : (X ^ 2 + 2 : ℝ[X]).roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
    fun r hr ↦ by have hev := (mem_roots hne).mp hr; simp at hev; nlinarith [sq_nonneg r]
  have hcard := h.isPosLeadRealRooted.card_roots_eq_natDegree
  rw [hempty, hdeg] at hcard; simp at hcard

/-- Sharpness witness (failure when a root is negative): `(X + 2) ⊞_{1,0} (X - 1) = X + 1`,
whose unique root is `-1 < 0`, so it is not nonnegative real-rooted. -/
theorem not_isNonnegRealRooted_rectAddConv_X_add_two_X_sub_one :
    rectAddConv 1 0 (X + C 2) (X - C 1) = X + C 1 ∧
      ¬ (rectAddConv 1 0 (X + C 2) (X - C 1)).IsNonnegRealRooted := by
  have heq : rectAddConv 1 0 (X + C 2) (X - C 1) = X + C 1 := by
    ext k; rcases k with _ | _ | k <;> simp [Finset.sum_range_succ, rectAddGamma_def, Nat.factorial,
      coeff_X, coeff_C, coeff_one]; norm_num
  refine ⟨heq, fun h ↦ ?_⟩; rw [heq] at h
  have hr : (-1 : ℝ) ∈ (X + C 1 : ℝ[X]).roots := by
    rw [show (X + C 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg], roots_X_sub_C]
    exact Multiset.mem_singleton_self (-1)
  linarith [h.root_nonneg hr]

end Witnesses

end Polynomial
