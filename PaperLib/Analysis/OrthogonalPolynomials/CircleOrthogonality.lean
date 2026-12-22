module

public import PaperLib.Analysis.OrthogonalPolynomials.BernsteinSzego
public import PaperLib.Analysis.OrthogonalPolynomials.SzegoRecurrence
public import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Circle Orthogonality, Fourier–Szegő Expansion, and Forward Szegő–Levinson Theory

This module develops Hilbert-space polynomial orthogonality in $L^2(\mathbb{T}, \mathrm{d}\mu)$
and connects it to the canonical OPUC API (`Polynomial.opucPhi`, `Polynomial.opucGamma`,
`Polynomial.opucNormSq`) from `UnitCircle` and `BernsteinSzego`:

* **Circle norms, integer moments, and support characterization**: `MeasureTheory.circlePolyNormSq`,
  `MeasureTheory.circlePolyNormSq_pos_iff_infinite_support`, `MeasureTheory.circleZMoment`, and the
  conjugate-moment bridges `Complex.circleMoment_eq_circleZMoment` and
  `Complex.circleMoment_eq_conj_circleZMoment` to `Complex.circleMoment`.
* **Monic circle-orthogonal families and Gram–Schmidt realization**:
  `Polynomial.IsCircleMonicOrthogonalUpTo`, `Polynomial.IsCircleMonicOrthogonalSeq`, Fourier–Szegő
  expansion, Parseval's identity, uniqueness, Gram–Schmidt existence realized by
  `Polynomial.opucPhi`, and `Polynomial.verblunskyCoeffOfPoly` matching `Polynomial.opucGamma`.
* **Forward Szegő–Levinson theorem**: the Szegő recurrence for monic orthogonal families up to
  degree `N` and for full sequences, strict open-disk contraction `‖aₙ‖ < 1`, squared-norm product
  formulas, and the canonical bridge `Polynomial.opucPhi_eq_szegoPoly`.

## Main declarations

* `MeasureTheory.circlePolyNormSq`, `MeasureTheory.circlePolyNormSq_pos_iff_infinite_support`,
  `MeasureTheory.circleZMoment`, `Complex.circleMoment_eq_circleZMoment`,
  `Complex.circleMoment_eq_conj_circleZMoment`.
* `Polynomial.IsCircleMonicOrthogonalUpTo`, `Polynomial.IsCircleMonicOrthogonalSeq`,
  `Polynomial.eq_sum_of_isCircleMonicOrthogonalUpTo`,
  `Polynomial.circlePolyNormSq_eq_sum_of_isCircleMonicOrthogonalUpTo`,
  `Polynomial.isCircleMonicOrthogonalSeq_opucPhi`,
  `Polynomial.eq_opucPhi_of_isCircleMonicOrthogonalSeq`,
  `Polynomial.exists_isCircleMonicOrthogonalSeq_of_normSq_pos`,
  `Polynomial.existsUnique_isCircleMonicOrthogonalSeq_of_normSq_pos`.
* `Polynomial.verblunskyCoeffOfPoly`, `Polynomial.verblunskyCoeffOfPoly_opucPhi`,
  `Polynomial.succ_eq_of_isCircleMonicOrthogonalUpTo`,
  `Polynomial.norm_verblunskyCoeffOfPoly_lt_one`,
  `Polynomial.circlePolyNormSq_eq_mul_szegoRhoSq`, `Polynomial.opucPhi_eq_szegoPoly`.

## References

* Walter Van Assche, *Unique special solution for discrete Painlev\'e II*, arXiv:2308.07011
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Metric Real Set
open MeasureTheory
open scoped ComplexOrder Polynomial

/-! ### 1. Circle $L^2$ norms, integer moments, and support characterization -/

namespace MeasureTheory

section CircleInnerAndMoments

/-- Squared $L^2(\mu)$ polynomial norm $\int_{\mathbb{T}} \|P(z)\|^2\,\mathrm{d}\mu$ on `Circle`. -/
def circlePolyNormSq (μ : Measure Circle) (P : ℂ[X]) : ℝ := ∫ z : Circle, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ

theorem circlePolyNormSq_def (μ : Measure Circle) (P : ℂ[X]) :
    circlePolyNormSq μ P = ∫ z : Circle, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ := by rfl

/-- Integer Fourier–Stieltjes moment $\int_{\mathbb{T}} z^k\,\mathrm{d}\mu(z)$ on `Circle`. -/
def circleZMoment (μ : Measure Circle) (k : ℤ) : ℂ := ∫ z : Circle, (z : ℂ) ^ k ∂μ

theorem circleZMoment_def (μ : Measure Circle) (k : ℤ) :
    circleZMoment μ k = ∫ z : Circle, (z : ℂ) ^ k ∂μ := by rfl

/-- The squared norm `circlePolyNormSq μ P` is always nonnegative. -/
theorem circlePolyNormSq_nonneg (μ : Measure Circle) (P : ℂ[X]) : 0 ≤ circlePolyNormSq μ P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The squared norm of the zero polynomial vanishes. -/
@[simp, grind =] theorem circlePolyNormSq_zero (μ : Measure Circle) : circlePolyNormSq μ 0 = 0 := by
  simp [circlePolyNormSq_def]

/-- The squared norm of `1` equals `μ.real Set.univ`. -/
@[simp, grind =] theorem circlePolyNormSq_one (μ : Measure Circle) :
    circlePolyNormSq μ 1 = μ.real univ := by simp [circlePolyNormSq_def]

/-- Coercing `circlePolyNormSq μ P` to `ℂ` equals `circlePolyInner μ P P`. -/
theorem ofReal_circlePolyNormSq (μ : Measure Circle) (P : ℂ[X]) :
    (circlePolyNormSq μ P : ℂ) = circlePolyInner μ P P := by
  have h1 : (circlePolyNormSq μ P : ℂ) = ∫ z : Circle, ((‖P.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [circlePolyNormSq_def]; exact integral_ofReal.symm
  rw [h1, circlePolyInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Expressing `circlePolyNormSq μ P` as `(circlePolyInner μ P P).re`. -/
theorem circlePolyNormSq_eq_re_circlePolyInner (μ : Measure Circle) (P : ℂ[X]) :
    circlePolyNormSq μ P = (circlePolyInner μ P P).re := by
  rw [← ofReal_circlePolyNormSq μ P, Complex.ofReal_re]

/-- Multiplication by `X` preserves `circlePolyNormSq`. -/
@[simp, grind =] theorem circlePolyNormSq_X_mul (μ : Measure Circle) (P : ℂ[X]) :
    circlePolyNormSq μ (Polynomial.X * P) = circlePolyNormSq μ P := by
  rw [circlePolyNormSq_def, circlePolyNormSq_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; simp [Circle.norm_coe])

/-- Scalar multiplication by `C c` scales `circlePolyNormSq` by `‖c‖ ^ 2`. -/
@[simp, grind =] theorem circlePolyNormSq_C_mul (μ : Measure Circle) (c : ℂ) (P : ℂ[X]) :
    circlePolyNormSq μ (Polynomial.C c * P) = ‖c‖ ^ 2 * circlePolyNormSq μ P := by
  rw [circlePolyNormSq_def, circlePolyNormSq_def, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; simp [mul_pow])

/-- Degree-`n` Szegő reversal preserves `circlePolyNormSq` on `degreeLE ℂ n`. -/
theorem circlePolyNormSq_szegoReverse (μ : Measure Circle) {n : ℕ} {P : ℂ[X]}
    (hP : P ∈ Polynomial.degreeLE ℂ n) :
    circlePolyNormSq μ (PaperLib.Polynomial.szegoReverse n P) = circlePolyNormSq μ P := by
  rw [circlePolyNormSq_def, circlePolyNormSq_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [PaperLib.Polynomial.norm_eval_szegoReverse_circle hP z])

/-- Positive definiteness of `circlePolyNormSq μ` on nonzero polynomials is equivalent to infinite
topological support of `μ`. -/
theorem circlePolyNormSq_pos_iff_infinite_support {μ : Measure Circle} [IsFiniteMeasure μ] :
    (∀ P : ℂ[X], P ≠ 0 → 0 < circlePolyNormSq μ P) ↔ μ.support.Infinite := by
  constructor
  · intro hpos; by_contra hnot
    have hfin : μ.support.Finite := Set.not_infinite.mp hnot
    let P : ℂ[X] := ∏ ζ ∈ hfin.toFinset, (Polynomial.X - Polynomial.C (ζ : ℂ))
    have hP_ne : P ≠ 0 :=
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    have hnull : ∀ᵐ z : Circle ∂μ, ‖P.eval (z : ℂ)‖ ^ 2 = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) (Measure.measure_compl_support (μ := μ))
      intro hz_supp; apply hz
      have hev : P.eval (z : ℂ) = 0 := by
        dsimp [P]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz_supp) (by simp)
      simp [hev]
    have h0 : circlePolyNormSq μ P = 0 := by
      rw [circlePolyNormSq_def]; exact integral_eq_zero_of_ae hnull
    exact absurd (hpos P hP_ne) (by rw [h0]; exact lt_irrefl 0)
  · intro hsupp P hP
    rw [circlePolyNormSq_eq_re_circlePolyInner]
    exact circlePolyInner_self_pos hsupp hP

/-- The zeroth integer moment equals `(μ.real univ : ℂ)`. -/
@[simp, grind =] theorem circleZMoment_zero (μ : Measure Circle) :
    circleZMoment μ 0 = (μ.real univ : ℂ) := by simp [circleZMoment_def]

/-- For a probability measure on `Circle`, the zeroth moment is `1`. -/
theorem circleZMoment_zero_of_isProbabilityMeasure (μ : Measure Circle) [IsProbabilityMeasure μ] :
    circleZMoment μ 0 = 1 := by simp

/-- Hermitian symmetry $\mu_{-k} = \overline{\mu_k}$ of integer moments on `Circle`. -/
theorem circleZMoment_neg (μ : Measure Circle) (k : ℤ) :
    circleZMoment μ (-k) = starRingEnd ℂ (circleZMoment μ k) := by
  have h1 : starRingEnd ℂ (circleZMoment μ k) = ∫ z : Circle, starRingEnd ℂ ((z : ℂ) ^ k) ∂μ := by
    rw [circleZMoment_def, integral_conj]
  rw [h1, circleZMoment_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [← Circle.coe_zpow z (-k), ← Circle.coe_zpow z k, ← Circle.coe_inv_eq_conj,
      ← zpow_neg])

/-- Uniform bound $\|\mu_k\| \le \mu.\mathrm{real}(\mathbb{T})$ on integer moments on `Circle`. -/
theorem norm_circleZMoment_le (μ : Measure Circle) (k : ℤ) :
    ‖circleZMoment μ k‖ ≤ μ.real univ := by
  rw [circleZMoment_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have h1 : (fun z : Circle ↦ ‖(z : ℂ) ^ k‖) = fun _ ↦ (1 : ℝ) := by ext z; simp [Circle.norm_coe]
  rw [h1, integral_const, smul_eq_mul, mul_one]

/-- Every integer moment of a probability measure on `Circle` has norm at most `1`. -/
theorem norm_circleZMoment_le_one (μ : Measure Circle) [IsProbabilityMeasure μ] (k : ℤ) :
    ‖circleZMoment μ k‖ ≤ 1 := by simpa using norm_circleZMoment_le μ k

/-- The $L^2(\mu)$ inner product of $X^m$ and $X^n$ equals `circleZMoment μ (m - n)`. -/
theorem circlePolyInner_X_pow (μ : Measure Circle) (m n : ℕ) :
    circlePolyInner μ (Polynomial.X ^ m) (Polynomial.X ^ n) =
      circleZMoment μ ((m : ℤ) - (n : ℤ)) := by
  rw [circlePolyInner_def, circleZMoment_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X,
      map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow,
      zpow_sub₀ (Circle.coe_ne_zero z), zpow_natCast, zpow_natCast, div_eq_mul_inv])

end CircleInnerAndMoments

end MeasureTheory

namespace Complex

/-- Compatibility of `Complex.circleMoment` ($\int \overline{z}^n\,\mathrm{d}\mu$) with the
integer Fourier–Stieltjes moment `MeasureTheory.circleZMoment` at index `-(n : ℤ)`. -/
theorem circleMoment_eq_circleZMoment (μ : Measure Circle) (n : ℕ) :
    Complex.circleMoment μ n = MeasureTheory.circleZMoment μ (-(n : ℤ)) := by
  rw [Complex.circleMoment_def, MeasureTheory.circleZMoment_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg, zpow_natCast, inv_pow]

/-- Conjugate compatibility between `Complex.circleMoment μ n` and
`MeasureTheory.circleZMoment μ (n : ℤ)`. -/
theorem circleMoment_eq_conj_circleZMoment (μ : Measure Circle) (n : ℕ) :
    Complex.circleMoment μ n = starRingEnd ℂ (MeasureTheory.circleZMoment μ (n : ℤ)) := by
  rw [circleMoment_eq_circleZMoment, MeasureTheory.circleZMoment_neg]

end Complex

/-! ### 2. Fourier–Szegő expansion, uniqueness, `opucPhi` bridges, and forward Szegő–Levinson -/

namespace Polynomial

open PaperLib.Polynomial

section ForwardSzegoLevinson

/-- Monic circle-orthogonal polynomial family up to degree `N` with respect to `μ`. -/
def IsCircleMonicOrthogonalUpTo (μ : Measure Circle) (N : ℕ) (Φ : ℕ → ℂ[X]) : Prop :=
  (∀ n ≤ N, (Φ n).Monic) ∧ (∀ n ≤ N, (Φ n).degree = n) ∧
    (∀ m ≤ N, ∀ n ≤ N, m ≠ n → circlePolyInner μ (Φ n) (Φ m) = 0) ∧
    (∀ n ≤ N, 0 < circlePolyNormSq μ (Φ n))

theorem isCircleMonicOrthogonalUpTo_def (μ : Measure Circle) (N : ℕ) (Φ : ℕ → ℂ[X]) :
    IsCircleMonicOrthogonalUpTo μ N Φ =
      ((∀ n ≤ N, (Φ n).Monic) ∧ (∀ n ≤ N, (Φ n).degree = n) ∧
        (∀ m ≤ N, ∀ n ≤ N, m ≠ n → circlePolyInner μ (Φ n) (Φ m) = 0) ∧
        (∀ n ≤ N, 0 < circlePolyNormSq μ (Φ n))) := by rfl

@[simp, grind =] theorem isCircleMonicOrthogonalUpTo_iff {μ : Measure Circle} {N : ℕ}
    {Φ : ℕ → ℂ[X]} :
    IsCircleMonicOrthogonalUpTo μ N Φ ↔
      (∀ n ≤ N, (Φ n).Monic) ∧ (∀ n ≤ N, (Φ n).degree = n) ∧
        (∀ m ≤ N, ∀ n ≤ N, m ≠ n → circlePolyInner μ (Φ n) (Φ m) = 0) ∧
        (∀ n ≤ N, 0 < circlePolyNormSq μ (Φ n)) := by rw [isCircleMonicOrthogonalUpTo_def]

/-- Downward monotonicity of `IsCircleMonicOrthogonalUpTo` in the degree horizon. -/
theorem IsCircleMonicOrthogonalUpTo.mono {μ : Measure Circle} {M N : ℕ} {Φ : ℕ → ℂ[X]}
    (h : IsCircleMonicOrthogonalUpTo μ N Φ) (hMN : M ≤ N) : IsCircleMonicOrthogonalUpTo μ M Φ := by
  rw [isCircleMonicOrthogonalUpTo_iff] at h ⊢
  exact ⟨fun n hn ↦ h.1 n (hn.trans hMN), fun n hn ↦ h.2.1 n (hn.trans hMN),
    fun m hm n hn hne ↦ h.2.2.1 m (hm.trans hMN) n (hn.trans hMN) hne,
    fun n hn ↦ h.2.2.2 n (hn.trans hMN)⟩

/-- Full monic circle-orthogonal polynomial sequence on `Circle` with respect to `μ`. -/
def IsCircleMonicOrthogonalSeq (μ : Measure Circle) (Φ : ℕ → ℂ[X]) : Prop :=
  (∀ n, (Φ n).Monic) ∧ (∀ n, (Φ n).degree = n) ∧
    (∀ m n, m ≠ n → circlePolyInner μ (Φ n) (Φ m) = 0) ∧ (∀ n, 0 < circlePolyNormSq μ (Φ n))

theorem isCircleMonicOrthogonalSeq_def (μ : Measure Circle) (Φ : ℕ → ℂ[X]) :
    IsCircleMonicOrthogonalSeq μ Φ =
      ((∀ n, (Φ n).Monic) ∧ (∀ n, (Φ n).degree = n) ∧
        (∀ m n, m ≠ n → circlePolyInner μ (Φ n) (Φ m) = 0) ∧
        (∀ n, 0 < circlePolyNormSq μ (Φ n))) := by rfl

@[simp, grind =] theorem isCircleMonicOrthogonalSeq_iff {μ : Measure Circle} {Φ : ℕ → ℂ[X]} :
    IsCircleMonicOrthogonalSeq μ Φ ↔
      (∀ n, (Φ n).Monic) ∧ (∀ n, (Φ n).degree = n) ∧
        (∀ m n, m ≠ n → circlePolyInner μ (Φ n) (Φ m) = 0) ∧
        (∀ n, 0 < circlePolyNormSq μ (Φ n)) := by rw [isCircleMonicOrthogonalSeq_def]

/-- Equivalence between `IsCircleMonicOrthogonalSeq` and `IsCircleMonicOrthogonalUpTo`. -/
theorem isCircleMonicOrthogonalSeq_iff_forall_upTo {μ : Measure Circle} {Φ : ℕ → ℂ[X]} :
    IsCircleMonicOrthogonalSeq μ Φ ↔ ∀ N, IsCircleMonicOrthogonalUpTo μ N Φ := by
  simp only [isCircleMonicOrthogonalSeq_iff, isCircleMonicOrthogonalUpTo_iff]
  exact ⟨fun ⟨hmon, hdeg, horth, hpos⟩ N ↦
      ⟨fun n _ ↦ hmon n, fun n _ ↦ hdeg n, fun m _ n _ hne ↦ horth m n hne, fun n _ ↦ hpos n⟩,
    fun h ↦ ⟨fun n ↦ (h n).1 n le_rfl, fun n ↦ (h n).2.1 n le_rfl,
      fun m n hne ↦ (h (max m n)).2.2.1 m (le_max_left m n) n (le_max_right m n) hne,
      fun n ↦ (h n).2.2.2 n le_rfl⟩⟩

/-- Restricting a full monic circle-orthogonal sequence to any finite horizon `N`. -/
theorem IsCircleMonicOrthogonalSeq.upTo {μ : Measure Circle} {Φ : ℕ → ℂ[X]}
    (h : IsCircleMonicOrthogonalSeq μ Φ) (N : ℕ) : IsCircleMonicOrthogonalUpTo μ N Φ :=
  isCircleMonicOrthogonalSeq_iff_forall_upTo.mp h N

private lemma coeff_self_of_monic_degree {P : ℂ[X]} {n : ℕ} (hmon : P.Monic)
    (hdeg : P.degree = n) : P.coeff n = 1 := by
  simpa [natDegree_eq_of_degree_eq_some hdeg] using hmon.coeff_natDegree

private lemma coeff_eq_zero_of_mem_degreeLE {n j : ℕ} {P : ℂ[X]} (hP : P ∈ degreeLE ℂ n)
    (hj : n < j) : P.coeff j = 0 :=
  coeff_eq_zero_of_degree_lt <| lt_of_le_of_lt (mem_degreeLE.mp hP) (WithBot.coe_lt_coe.mpr hj)

private lemma mem_degreeLE_of_degree_eq {n m : ℕ} {P : ℂ[X]} (hdeg : P.degree = n) (hnm : n ≤ m) :
    P ∈ degreeLE ℂ m := by rw [mem_degreeLE, hdeg]; exact WithBot.coe_le_coe.mpr hnm

private lemma eq_sum_monomial_of_mem_degreeLE {n : ℕ} {P : ℂ[X]} (hP : P ∈ degreeLE ℂ n) :
    P = ∑ p ∈ Finset.range (n + 1), C (P.coeff p) * X ^ p := by
  ext j; rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun _ _ hne ↦ ite_eq_right hne.symm
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · rw [coeff_eq_zero_of_mem_degreeLE hP (by omega), eq_comm]
    exact Finset.sum_eq_zero fun p hp ↦ ite_eq_right (by rw [Finset.mem_range] at hp; omega)

private lemma mem_degreeLE_pred_of_degree_lt {m : ℕ} {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.degree < ((m + 1 : ℕ) : WithBot ℕ)) : Q ∈ degreeLE ℂ m := by
  rw [mem_degreeLE]; rw [degree_eq_natDegree hQ0] at hQ ⊢
  exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hQ))

private lemma sub_degree_lt_of_monic {P Q : ℂ[X]} {n : ℕ} (hmP : P.Monic) (hdP : P.degree = n)
    (hmQ : Q.Monic) (hdQ : Q.degree = n) : (P - Q).degree < (n : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [coeff_self_of_monic_degree hmP hdP, coeff_self_of_monic_degree hmQ hdQ, sub_self]
  · rw [coeff_eq_zero_of_degree_lt (hdP ▸ WithBot.coe_lt_coe.mpr hgt),
      coeff_eq_zero_of_degree_lt (hdQ ▸ WithBot.coe_lt_coe.mpr hgt), sub_zero]

private lemma circlePolyNormSq_add_C_mul_of_orth {μ : Measure Circle} [IsFiniteMeasure μ]
    {A B : ℂ[X]} (c : ℂ) (horth : circlePolyInner μ A B = 0) :
    circlePolyNormSq μ (A + C c * B) = circlePolyNormSq μ A + ‖c‖ ^ 2 * circlePolyNormSq μ B := by
  have horth2 : circlePolyInner μ B A = 0 := by rw [← circlePolyInner_conj_symm, horth, map_zero]
  apply Complex.ofReal_injective
  rw [ofReal_circlePolyNormSq, circlePolyInner_add_left, circlePolyInner_add_right,
    circlePolyInner_add_right, circlePolyInner_C_mul_right, horth, mul_zero, add_zero,
    circlePolyInner_C_mul_left, horth2, mul_zero, zero_add, circlePolyInner_C_mul_left,
    circlePolyInner_C_mul_right, ← ofReal_circlePolyNormSq, ← ofReal_circlePolyNormSq,
    ← mul_assoc, mul_comm c (starRingEnd ℂ c), mul_comm (starRingEnd ℂ c) c, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma exists_sum_monic_upTo {N n : ℕ} {Φ : ℕ → ℂ[X]} (hn : n ≤ N)
    (hmon : ∀ k ≤ N, (Φ k).Monic) (hdeg : ∀ k ≤ N, (Φ k).degree = k) {P : ℂ[X]}
    (hP : P ∈ degreeLE ℂ n) :
    ∃ c : ℕ → ℂ, P = ∑ k ∈ Finset.range (n + 1), C (c k) * Φ k := by
  induction n generalizing P with
  | zero =>
    refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    have h0 := Nat.zero_le N
    have hΦ0 : Φ 0 = 1 := by
      have hC := eq_C_of_degree_le_zero (le_of_eq (by simpa using hdeg 0 h0))
      rw [hC, coeff_self_of_monic_degree (hmon 0 h0) (hdeg 0 h0), map_one]
    rw [Finset.sum_range_one, hΦ0, mul_one]
    exact eq_C_of_degree_le_zero (by simpa using mem_degreeLE.mp hP)
  | succ m ih =>
    let Q : ℂ[X] := P - C (P.coeff (m + 1)) * Φ (m + 1)
    have hQ : Q ∈ degreeLE ℂ m := by
      rw [mem_degreeLE, degree_le_iff_coeff_zero]; intro j hj
      have hlt : m < j := WithBot.coe_lt_coe.mp hj
      rw [coeff_sub, coeff_C_mul]
      by_cases hjm : j = m + 1
      · subst hjm; rw [coeff_self_of_monic_degree (hmon _ hn) (hdeg _ hn), mul_one, sub_self]
      · have hjgt : m + 1 < j := by omega
        have hΦj :=
          coeff_eq_zero_of_degree_lt (by rw [hdeg _ hn]; exact WithBot.coe_lt_coe.mpr hjgt)
        rw [coeff_eq_zero_of_mem_degreeLE hP hjgt, hΦj, mul_zero, sub_zero]
    obtain ⟨c₀, hc₀⟩ := ih (Nat.le_of_succ_le hn) hQ
    refine ⟨fun k ↦ if k = m + 1 then P.coeff (m + 1) else c₀ k, ?_⟩
    rw [Finset.sum_range_succ _ (m + 1)]; dsimp only; rw [ite_eq_left rfl]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        C (if k = m + 1 then P.coeff (m + 1) else c₀ k) * Φ k = Q :=
      hc₀ ▸ Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega)]
    rw [hsum]; exact (sub_add_cancel P _).symm

/-- For any monic circle-orthogonal family up to `N`, the zeroth polynomial is `1`. -/
theorem zero_eq_one_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle} {N : ℕ} {Φ : ℕ → ℂ[X]}
    (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) : Φ 0 = 1 := by
  have h0 := Nat.zero_le N
  have hC := eq_C_of_degree_le_zero (le_of_eq (by simpa using hΦ.2.1 0 h0))
  rw [hC, coeff_self_of_monic_degree (hΦ.1 0 h0) (hΦ.2.1 0 h0), map_one]

/-- For any monic circle-orthogonal sequence, the zeroth polynomial is `1`. -/
theorem zero_eq_one_of_isCircleMonicOrthogonalSeq {μ : Measure Circle} {Φ : ℕ → ℂ[X]}
    (hΦ : IsCircleMonicOrthogonalSeq μ Φ) : Φ 0 = 1 :=
  zero_eq_one_of_isCircleMonicOrthogonalUpTo (hΦ.upTo 0)

/-- The zeroth squared norm of a monic circle-orthogonal family up to `N` equals
`μ.real Set.univ`. -/
theorem circlePolyNormSq_zero_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    {N : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) :
    circlePolyNormSq μ (Φ 0) = μ.real univ := by
  rw [zero_eq_one_of_isCircleMonicOrthogonalUpTo hΦ, circlePolyNormSq_one]

/-- Existence of a monic circle-orthogonal family up to `N` forces `0 < μ.real Set.univ`. -/
theorem measureReal_univ_pos_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    {N : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) :
    0 < μ.real univ :=
  circlePolyNormSq_zero_of_isCircleMonicOrthogonalUpTo hΦ ▸ hΦ.2.2.2 0 (Nat.zero_le N)

/-- Inner product of $\sum_{j=0}^n c_j \Phi_j$ against $\Phi_k$ ($k \le n \le N$). -/
theorem circlePolyInner_sum_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n k : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ)
    (hn : n ≤ N) (hk : k ≤ n) (c : ℕ → ℂ) :
    circlePolyInner μ (∑ j ∈ Finset.range (n + 1), C (c j) * Φ j) (Φ k) =
      c k * (circlePolyNormSq μ (Φ k) : ℂ) := by
  rw [circlePolyInner_sum_left, Finset.sum_eq_single k]
  · rw [circlePolyInner_C_mul_left, ofReal_circlePolyNormSq]
  · intro j hj hjk; rw [Finset.mem_range] at hj
    rw [circlePolyInner_C_mul_left,
      hΦ.2.2.1 k (hk.trans hn) j ((Nat.lt_succ_iff.mp hj).trans hn) hjk.symm, mul_zero]
  · exact fun hkmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem

/-- Uniqueness of coefficients in $\{\Phi_0, \dots, \Phi_n\}$ ($n \le N$). -/
theorem eq_coeff_of_sum_eq_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n k : ℕ} {Φ : ℕ → ℂ[X]} {P : ℂ[X]} {c : ℕ → ℂ}
    (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) (hk : k ≤ n)
    (hP : P = ∑ j ∈ Finset.range (n + 1), C (c j) * Φ j) :
    c k = circlePolyInner μ P (Φ k) / (circlePolyNormSq μ (Φ k) : ℂ) := by
  have hpos : (circlePolyNormSq μ (Φ k) : ℂ) ≠ 0 := by exact_mod_cast (hΦ.2.2.2 k (hk.trans hn)).ne'
  rw [hP, circlePolyInner_sum_of_isCircleMonicOrthogonalUpTo hΦ hn hk c,
    mul_div_cancel_right₀ _ hpos]

/-- **Fourier–Szegő orthogonal basis expansion** on `degreeLE ℂ n` (`n ≤ N`). -/
theorem eq_sum_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} {P : ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N)
    (hP : P ∈ degreeLE ℂ n) :
    P = ∑ k ∈ Finset.range (n + 1),
      C (circlePolyInner μ P (Φ k) / (circlePolyNormSq μ (Φ k) : ℂ)) * Φ k := by
  obtain ⟨c, hc⟩ := exists_sum_monic_upTo hn hΦ.1 hΦ.2.1 hP
  exact hc.trans (Finset.sum_congr rfl fun k hk ↦ by
    rw [eq_coeff_of_sum_eq_of_isCircleMonicOrthogonalUpTo hΦ hn
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hc])

/-- **Parseval's identity** for linear combinations in a monic orthogonal family up to `N`. -/
theorem circlePolyNormSq_sum_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ)
    (hn : n ≤ N) (c : ℕ → ℂ) :
    circlePolyNormSq μ (∑ k ∈ Finset.range (n + 1), C (c k) * Φ k) =
      ∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 * circlePolyNormSq μ (Φ k) := by
  apply Complex.ofReal_injective
  rw [ofReal_circlePolyNormSq, circlePolyInner_sum_right, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [circlePolyInner_C_mul_right, circlePolyInner_sum_of_isCircleMonicOrthogonalUpTo hΦ hn
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) c,
    ← mul_assoc, mul_comm (starRingEnd ℂ (c k)) (c k), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]

/-- **Parseval's identity** for any `P ∈ degreeLE ℂ n` (`n ≤ N`). -/
theorem circlePolyNormSq_eq_sum_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n : ℕ} {Φ : ℕ → ℂ[X]} {P : ℂ[X]}
    (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) (hP : P ∈ degreeLE ℂ n) :
    circlePolyNormSq μ P = ∑ k ∈ Finset.range (n + 1),
      ‖circlePolyInner μ P (Φ k) / (circlePolyNormSq μ (Φ k) : ℂ)‖ ^ 2 *
        circlePolyNormSq μ (Φ k) := by
  conv_lhs => rw [eq_sum_of_isCircleMonicOrthogonalUpTo hΦ hn hP]
  exact circlePolyNormSq_sum_of_isCircleMonicOrthogonalUpTo hΦ hn _

private lemma eq_zero_of_circlePolyNormSq_eq_zero_of_upTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n : ℕ} {Φ : ℕ → ℂ[X]} {P : ℂ[X]}
    (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) (hP : P ∈ degreeLE ℂ n)
    (h0 : circlePolyNormSq μ P = 0) : P = 0 := by
  have hall_zero : ∀ k ∈ Finset.range (n + 1),
      ‖circlePolyInner μ P (Φ k) / (circlePolyNormSq μ (Φ k) : ℂ)‖ ^ 2 *
        circlePolyNormSq μ (Φ k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (circlePolyNormSq_nonneg μ (Φ k))).mp
      (h0 ▸ (circlePolyNormSq_eq_sum_of_isCircleMonicOrthogonalUpTo hΦ hn hP).symm)
  rw [eq_sum_of_isCircleMonicOrthogonalUpTo hΦ hn hP]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkN : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn
  have hc0 : circlePolyInner μ P (Φ k) / (circlePolyNormSq μ (Φ k) : ℂ) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hall_zero k hk)).resolve_right (hΦ.2.2.2 k hkN).ne'))
  rw [hc0, C_0, zero_mul]

/-- Monomial expansion of `X ^ n` (`n ≤ N`) in a monic circle-orthogonal family up to `N`. -/
theorem X_pow_eq_sum_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) :
    (X : ℂ[X]) ^ n = ∑ k ∈ Finset.range (n + 1),
      C (circlePolyInner μ (X ^ n) (Φ k) / (circlePolyNormSq μ (Φ k) : ℂ)) * Φ k :=
  eq_sum_of_isCircleMonicOrthogonalUpTo hΦ hn (by rw [mem_degreeLE, degree_X_pow])

/-- Lower-degree orthogonality on `degreeLE ℂ m` (`m < n ≤ N`). -/
theorem circlePolyInner_eq_zero_of_mem_degreeLE_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n m : ℕ} {Φ : ℕ → ℂ[X]} {Q : ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N)
    (hmn : m < n) (hQ : Q ∈ degreeLE ℂ m) : circlePolyInner μ (Φ n) Q = 0 := by
  rw [eq_sum_of_isCircleMonicOrthogonalUpTo hΦ (hmn.le.trans hn) hQ, circlePolyInner_sum_right]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [circlePolyInner_C_mul_right,
    hΦ.2.2.1 k (hkm.trans (hmn.le.trans hn)) n hn (by omega), mul_zero]

/-- Lower-degree orthogonality for `Q.degree < n` (`n ≤ N`). -/
theorem circlePolyInner_eq_zero_of_degree_lt_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} {Q : ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N)
    (hQ : Q.degree < (n : WithBot ℕ)) : circlePolyInner μ (Φ n) Q = 0 := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · rcases n with _ | m
    · exact absurd (by simpa using hQ) (not_lt_of_ge (zero_le_degree_iff.mpr hQ0))
    · exact circlePolyInner_eq_zero_of_mem_degreeLE_of_upTo hΦ hn (Nat.lt_succ_self m)
        (mem_degreeLE_pred_of_degree_lt hQ0 hQ)

/-- Pairing `Φ n` (`n ≤ N`) against `X ^ n` yields `(circlePolyNormSq μ (Φ n) : ℂ)`. -/
theorem circlePolyInner_X_pow_self_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) :
    circlePolyInner μ (Φ n) (X ^ n) = (circlePolyNormSq μ (Φ n) : ℂ) := by
  have h0 := circlePolyInner_eq_zero_of_degree_lt_of_upTo hΦ hn
    (sub_degree_lt_of_monic (hΦ.1 n hn) (hΦ.2.1 n hn) (monic_X_pow n) (degree_X_pow n))
  rw [circlePolyInner_sub_right, sub_eq_zero, ← ofReal_circlePolyNormSq] at h0; exact h0.symm

/-- Top coefficient in the monomial expansion of `X ^ n` (`n ≤ N`) equals `1`. -/
theorem div_circlePolyInner_X_pow_self_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) :
    circlePolyInner μ (X ^ n) (Φ n) / (circlePolyNormSq μ (Φ n) : ℂ) = 1 := by
  have hpos : (circlePolyNormSq μ (Φ n) : ℂ) ≠ 0 := by exact_mod_cast (hΦ.2.2.2 n hn).ne'
  rw [← circlePolyInner_conj_symm, circlePolyInner_X_pow_self_of_upTo hΦ hn, Complex.conj_ofReal,
    div_self hpos]

/-- `k = 0` coefficient in the monomial expansion of `X ^ n` (`n ≤ N`). -/
theorem div_circlePolyInner_X_pow_zero_of_upTo {μ : Measure Circle}
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) :
    circlePolyInner μ (X ^ n) (Φ 0) / (circlePolyNormSq μ (Φ 0) : ℂ) =
      circleZMoment μ n / (μ.real univ : ℂ) := by
  rw [zero_eq_one_of_isCircleMonicOrthogonalUpTo hΦ, circlePolyNormSq_one,
    show (1 : ℂ[X]) = X ^ 0 from (pow_zero X).symm, circlePolyInner_X_pow, Nat.cast_zero, sub_zero]

/-- For a probability measure `μ`, the `k = 0` coefficient in the expansion of `X ^ n` equals
`circleZMoment μ n`. -/
theorem div_circlePolyInner_X_pow_zero_of_isProbabilityMeasure {μ : Measure Circle}
    [IsProbabilityMeasure μ] {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) :
    circlePolyInner μ (X ^ n) (Φ 0) / (circlePolyNormSq μ (Φ 0) : ℂ) = circleZMoment μ n := by
  simp [div_circlePolyInner_X_pow_zero_of_upTo hΦ]

/-- Reversed orthogonality: `szegoReverse n (Φ n)` (`n ≤ N`) is orthogonal to `X ^ k`
(`1 ≤ k ≤ n`). -/
theorem circlePolyInner_szegoReverse_X_pow_eq_zero_of_upTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n k : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ)
    (hn : n ≤ N) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    circlePolyInner μ (szegoReverse n (Φ n)) (X ^ k) = 0 := by
  rw [szegoReverse_eq_circleStar, circlePolyInner_circleStar_X_pow μ (hΦ.2.1 n hn).le hkn]
  have hlt : n - k < n := by omega
  rw [circlePolyInner_eq_zero_of_degree_lt_of_upTo hΦ hn
    (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hlt), map_zero]

/-- Pairing `szegoReverse n (Φ n)` (`n ≤ N`) against `1` yields `(circlePolyNormSq μ (Φ n) : ℂ)`. -/
theorem circlePolyInner_szegoReverse_one_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) :
    circlePolyInner μ (szegoReverse n (Φ n)) 1 = (circlePolyNormSq μ (Φ n) : ℂ) := by
  rw [show (1 : ℂ[X]) = X ^ 0 from (pow_zero X).symm, szegoReverse_eq_circleStar,
    circlePolyInner_circleStar_X_pow μ (hΦ.2.1 n hn).le (Nat.zero_le n), Nat.sub_zero,
    circlePolyInner_X_pow_self_of_upTo hΦ hn, Complex.conj_ofReal]

/-- **Uniqueness of finite-horizon monic circle-orthogonal polynomial families.** -/
theorem eq_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle} [IsFiniteMeasure μ] {N : ℕ}
    {Φ Ψ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ)
    (hΨ : IsCircleMonicOrthogonalUpTo μ N Ψ) : ∀ n ≤ N, Φ n = Ψ n := by
  intro n hn; rcases n with _ | m
  · rw [zero_eq_one_of_isCircleMonicOrthogonalUpTo hΦ,
      zero_eq_one_of_isCircleMonicOrthogonalUpTo hΨ]
  · have hdeg := sub_degree_lt_of_monic (hΦ.1 _ hn) (hΦ.2.1 _ hn) (hΨ.1 _ hn) (hΨ.2.1 _ hn)
    by_cases hsub : Φ (m + 1) - Ψ (m + 1) = 0
    · exact sub_eq_zero.mp hsub
    · have hexp := eq_sum_of_isCircleMonicOrthogonalUpTo hΦ (Nat.le_of_succ_le hn)
        (mem_degreeLE_pred_of_degree_lt hsub hdeg)
      refine sub_eq_zero.mp (hexp.trans (Finset.sum_eq_zero fun k hk ↦ ?_))
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      have hdegk : (Φ k).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
        hΦ.2.1 k (hkm.le.trans hn) ▸ WithBot.coe_lt_coe.mpr hkm
      rw [circlePolyInner_sub_left, circlePolyInner_eq_zero_of_degree_lt_of_upTo hΦ hn hdegk,
        circlePolyInner_eq_zero_of_degree_lt_of_upTo hΨ hn hdegk, sub_self, zero_div, C_0, zero_mul]

/-- **Uniqueness of monic circle-orthogonal polynomial sequences.** -/
theorem eq_of_isCircleMonicOrthogonalSeq {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ Ψ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ)
    (hΨ : IsCircleMonicOrthogonalSeq μ Ψ) : Φ = Ψ := by
  funext n; exact eq_of_isCircleMonicOrthogonalUpTo (hΦ.upTo n) (hΨ.upTo n) n le_rfl

/-- Any finite Borel measure on `Circle` admitting a full monic orthogonal polynomial sequence
has infinite topological support. -/
theorem infinite_support_of_isCircleMonicOrthogonalSeq {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) : μ.support.Infinite := by
  rw [← circlePolyNormSq_pos_iff_infinite_support]
  intro P hP; by_contra! hle
  have h0 : circlePolyNormSq μ P = 0 := le_antisymm hle (circlePolyNormSq_nonneg μ P)
  exact hP (eq_zero_of_circlePolyNormSq_eq_zero_of_upTo (hΦ.upTo P.natDegree) le_rfl
    (mem_degreeLE.mpr degree_le_natDegree) h0)

/-- For any finite Borel measure `μ` on `Circle` with infinite support, `Polynomial.opucPhi μ`
forms a monic circle-orthogonal polynomial sequence. -/
theorem isCircleMonicOrthogonalSeq_opucPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) : IsCircleMonicOrthogonalSeq μ (opucPhi μ) := by
  rw [isCircleMonicOrthogonalSeq_iff]
  refine ⟨opucPhi_monic μ, degree_opucPhi μ, fun m n hne ↦ ?_, fun n ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact opucPhi_orthog_of_degree_lt hsupp n
        ((degree_opucPhi μ m).trans_lt (WithBot.coe_lt_coe.mpr hmn))
    · rw [← circlePolyInner_conj_symm, opucPhi_orthog_of_degree_lt hsupp m
        ((degree_opucPhi μ n).trans_lt (WithBot.coe_lt_coe.mpr hnm)), map_zero]
  · rw [circlePolyNormSq_eq_re_circlePolyInner]; exact opucNormSq_pos hsupp n

/-- Any monic circle-orthogonal polynomial sequence for `μ` coincides with
`Polynomial.opucPhi μ`. -/
theorem eq_opucPhi_of_isCircleMonicOrthogonalSeq {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) : Φ = opucPhi μ :=
  eq_of_isCircleMonicOrthogonalSeq hΦ
    (isCircleMonicOrthogonalSeq_opucPhi (infinite_support_of_isCircleMonicOrthogonalSeq hΦ))

/-- **Gram–Schmidt existence** of a monic circle-orthogonal polynomial sequence under strict
positivity of `circlePolyNormSq μ` on nonzero polynomials, realized by `Polynomial.opucPhi μ`. -/
theorem exists_isCircleMonicOrthogonalSeq_of_normSq_pos (μ : Measure Circle) [IsFiniteMeasure μ]
    (hpos : ∀ P : ℂ[X], P ≠ 0 → 0 < circlePolyNormSq μ P) :
    ∃ Φ : ℕ → ℂ[X], IsCircleMonicOrthogonalSeq μ Φ :=
  ⟨opucPhi μ,
    isCircleMonicOrthogonalSeq_opucPhi (circlePolyNormSq_pos_iff_infinite_support.mp hpos)⟩

/-- **Unique Gram–Schmidt existence** under strict positivity of `circlePolyNormSq μ`. -/
theorem existsUnique_isCircleMonicOrthogonalSeq_of_normSq_pos (μ : Measure Circle)
    [IsFiniteMeasure μ] (hpos : ∀ P : ℂ[X], P ≠ 0 → 0 < circlePolyNormSq μ P) :
    ∃! Φ : ℕ → ℂ[X], IsCircleMonicOrthogonalSeq μ Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isCircleMonicOrthogonalSeq_of_normSq_pos μ hpos
  exact ⟨Φ, hΦ, fun Ψ hΨ ↦ (eq_of_isCircleMonicOrthogonalSeq hΦ hΨ).symm⟩

/-- Verblunsky coefficient sequence $a_n = -\overline{\Phi_{n+1}(0)}$ of `Φ : ℕ → ℂ[X]`. -/
def verblunskyCoeffOfPoly (Φ : ℕ → ℂ[X]) (n : ℕ) : ℂ := -starRingEnd ℂ ((Φ (n + 1)).eval 0)

theorem verblunskyCoeffOfPoly_def (Φ : ℕ → ℂ[X]) (n : ℕ) :
    verblunskyCoeffOfPoly Φ n = -starRingEnd ℂ ((Φ (n + 1)).eval 0) := by rfl

/-- Conjugate of `verblunskyCoeffOfPoly Φ n` equals `-(Φ (n + 1)).eval 0`. -/
@[simp, grind =] theorem conj_verblunskyCoeffOfPoly (Φ : ℕ → ℂ[X]) (n : ℕ) :
    starRingEnd ℂ (verblunskyCoeffOfPoly Φ n) = -(Φ (n + 1)).eval 0 := by
  rw [verblunskyCoeffOfPoly_def, map_neg, Complex.conj_conj]

/-- `verblunskyCoeffOfPoly (opucPhi μ)` coincides with `Polynomial.opucGamma μ`. -/
theorem verblunskyCoeffOfPoly_opucPhi (μ : Measure Circle) (n : ℕ) :
    verblunskyCoeffOfPoly (opucPhi μ) n = opucGamma μ n := by
  rw [verblunskyCoeffOfPoly_def, opucGamma_def, verblunskyAlpha_def]

/-- **Forward Szegő–Levinson recurrence (finite horizon):**
$\Phi_{n+1}(X) = X \Phi_n(X) - \overline{a_n} \Phi_n^*(X)$ for `n < N`. -/
theorem succ_eq_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n < N) :
    Φ (n + 1) =
      X * Φ n - C (starRingEnd ℂ (verblunskyCoeffOfPoly Φ n)) * szegoReverse n (Φ n) := by
  have hn1 : n + 1 ≤ N := Nat.succ_le_of_lt hn
  have hnN : n ≤ N := hn.le
  let S : ℂ[X] :=
    Φ (n + 1) - X * Φ n + C (starRingEnd ℂ (verblunskyCoeffOfPoly Φ n)) * szegoReverse n (Φ n)
  have hS_deg : S ∈ degreeLE ℂ n := by
    refine Submodule.add_mem _ ?_ ?_
    · have hXdeg : (X * Φ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X, hΦ.2.1 n hnN, Nat.cast_add, Nat.cast_one, add_comm]
      have hdlt := sub_degree_lt_of_monic (hΦ.1 (n + 1) hn1) (hΦ.2.1 (n + 1) hn1)
        (monic_X.mul (hΦ.1 n hnN)) hXdeg
      by_cases h0 : Φ (n + 1) - X * Φ n = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact mem_degreeLE_pred_of_degree_lt h0 hdlt
    · rw [mem_degreeLE]
      exact (degree_mul_le _ _).trans
        (by simpa using add_le_add degree_C_le (mem_degreeLE.mp (mem_degreeLE_szegoReverse n _)))
  have hS0 : S.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [S, eval_add, eval_sub, eval_mul, eval_X, zero_mul, sub_zero, eval_C,
      conj_verblunskyCoeffOfPoly, eval_szegoReverse_zero,
      coeff_self_of_monic_degree (hΦ.1 n hnN) (hΦ.2.1 n hnN), map_one, mul_one, add_neg_cancel]
  have hS_orth : ∀ k : ℕ, 1 ≤ k → k ≤ n → circlePolyInner μ S (X ^ k) = 0 := fun k hk1 hkn ↦ by
    have hterm1 : circlePolyInner μ (Φ (n + 1)) (X ^ k) = 0 :=
      circlePolyInner_eq_zero_of_degree_lt_of_upTo hΦ hn1
        (by rw [degree_X_pow]; exact Nat.cast_lt.mpr (by omega))
    have hterm2 : circlePolyInner μ (X * Φ n) (X ^ k) = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ', circlePolyInner_X_mul]
      exact circlePolyInner_eq_zero_of_degree_lt_of_upTo hΦ hnN (Q := X ^ j)
        (by rw [degree_X_pow]; exact Nat.cast_lt.mpr (by omega))
    have hterm3 := circlePolyInner_szegoReverse_X_pow_eq_zero_of_upTo hΦ hnN hk1 hkn
    dsimp only [S]
    rw [circlePolyInner_add_left, circlePolyInner_sub_left, circlePolyInner_C_mul_left,
      hterm1, hterm2, hterm3, sub_zero, mul_zero, add_zero]
  have hS_norm_zero : circlePolyNormSq μ S = 0 := by
    apply Complex.ofReal_injective
    rw [ofReal_circlePolyNormSq, Complex.ofReal_zero]
    conv_lhs => arg 3; rw [eq_sum_monomial_of_mem_degreeLE hS_deg]
    rw [circlePolyInner_sum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hS0, C_0, zero_mul, circlePolyInner_zero_right]
    · rw [circlePolyInner_C_mul_right, hS_orth k (Nat.one_le_iff_ne_zero.mpr hk0)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_zero]
  have hS_eq_zero := eq_zero_of_circlePolyNormSq_eq_zero_of_upTo hΦ hnN hS_deg hS_norm_zero
  exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left hS_eq_zero) |>.trans (by ring)

/-- Every monic circle-orthogonal family up to `N` coincides with
`szegoPoly (verblunskyCoeffOfPoly Φ)` on `0 ≤ n ≤ N`. -/
theorem eq_szegoPoly_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) :
    Φ n = szegoPoly (verblunskyCoeffOfPoly Φ) n := by
  induction n with
  | zero => rw [zero_eq_one_of_isCircleMonicOrthogonalUpTo hΦ, szegoPoly_zero]
  | succ m ih =>
    rw [succ_eq_of_isCircleMonicOrthogonalUpTo hΦ (Nat.lt_of_succ_le hn),
      ih (Nat.le_of_succ_le hn), szegoPoly_succ]

/-- Two-level norm recursion $\|\Phi_{n+1}\|_{L^2(\mu)}^2 = (1 - \|a_n\|^2)\|\Phi_n\|_{L^2(\mu)}^2$
for `n < N`. -/
theorem circlePolyNormSq_succ_of_isCircleMonicOrthogonalUpTo {μ : Measure Circle}
    [IsFiniteMeasure μ] {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ)
    (hn : n < N) :
    circlePolyNormSq μ (Φ (n + 1)) =
      (1 - ‖verblunskyCoeffOfPoly Φ n‖ ^ 2) * circlePolyNormSq μ (Φ n) := by
  have hrec : X * Φ n =
      Φ (n + 1) + C (starRingEnd ℂ (verblunskyCoeffOfPoly Φ n)) * szegoReverse n (Φ n) := by
    rw [succ_eq_of_isCircleMonicOrthogonalUpTo hΦ hn, sub_add_cancel]
  have horth : circlePolyInner μ (Φ (n + 1)) (szegoReverse n (Φ n)) = 0 :=
    circlePolyInner_eq_zero_of_mem_degreeLE_of_upTo hΦ (Nat.succ_le_of_lt hn)
      (Nat.lt_succ_self n) (mem_degreeLE_szegoReverse n (Φ n))
  have hpyth := congrArg (circlePolyNormSq μ) hrec
  rw [circlePolyNormSq_X_mul, circlePolyNormSq_add_C_mul_of_orth _ horth, RCLike.norm_conj,
    circlePolyNormSq_szegoReverse μ (mem_degreeLE_of_degree_eq (hΦ.2.1 n hn.le) le_rfl)] at hpyth
  linarith

/-- Every Verblunsky coefficient up to `N` lies strictly inside the open unit disk `‖a_n‖ < 1`. -/
theorem norm_verblunskyCoeffOfPoly_lt_one_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n < N) :
    ‖verblunskyCoeffOfPoly Φ n‖ < 1 := by
  have h0 : 0 < circlePolyNormSq μ (Φ n) := hΦ.2.2.2 n hn.le
  have h1 : 0 < circlePolyNormSq μ (Φ (n + 1)) := hΦ.2.2.2 (n + 1) (Nat.succ_le_of_lt hn)
  rw [circlePolyNormSq_succ_of_isCircleMonicOrthogonalUpTo hΦ hn] at h1
  have hsub : 0 < 1 - ‖verblunskyCoeffOfPoly Φ n‖ ^ 2 := pos_of_mul_pos_left h1 h0.le
  nlinarith [norm_nonneg (verblunskyCoeffOfPoly Φ n)]

/-- Explicit product formula $\|\Phi_n\|_{L^2(\mu)}^2 = \mu(\mathbb{T})\,\rho_n^2$ (`n ≤ N`). -/
theorem circlePolyNormSq_eq_mul_szegoRhoSq_of_upTo {μ : Measure Circle} [IsFiniteMeasure μ]
    {N n : ℕ} {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalUpTo μ N Φ) (hn : n ≤ N) :
    circlePolyNormSq μ (Φ n) = μ.real univ * szegoRhoSq (verblunskyCoeffOfPoly Φ) n := by
  induction n with
  | zero => rw [circlePolyNormSq_zero_of_isCircleMonicOrthogonalUpTo hΦ, szegoRhoSq_zero, mul_one]
  | succ m ih =>
    rw [circlePolyNormSq_succ_of_isCircleMonicOrthogonalUpTo hΦ (Nat.lt_of_succ_le hn),
      ih (Nat.le_of_succ_le hn), szegoRhoSq_succ]; ring

/-- **Forward Szegő–Levinson recurrence (full sequence).** -/
theorem succ_eq_of_isCircleMonicOrthogonalSeq {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) (n : ℕ) :
    Φ (n + 1) =
      X * Φ n - C (starRingEnd ℂ (verblunskyCoeffOfPoly Φ n)) * szegoReverse n (Φ n) :=
  succ_eq_of_isCircleMonicOrthogonalUpTo (hΦ.upTo (n + 1)) (Nat.lt_succ_self n)

/-- Any monic circle-orthogonal sequence equals `szegoPoly (verblunskyCoeffOfPoly Φ)`. -/
theorem eq_szegoPoly_of_isCircleMonicOrthogonalSeq {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) (n : ℕ) :
    Φ n = szegoPoly (verblunskyCoeffOfPoly Φ) n :=
  eq_szegoPoly_of_isCircleMonicOrthogonalUpTo (hΦ.upTo n) le_rfl

/-- Every Verblunsky coefficient of a monic circle-orthogonal sequence satisfies `‖a_n‖ < 1`. -/
theorem norm_verblunskyCoeffOfPoly_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) (n : ℕ) :
    ‖verblunskyCoeffOfPoly Φ n‖ < 1 :=
  norm_verblunskyCoeffOfPoly_lt_one_of_upTo (hΦ.upTo (n + 1)) (Nat.lt_succ_self n)

/-- Two-level norm recursion for a full monic circle-orthogonal sequence. -/
theorem circlePolyNormSq_succ_of_isCircleMonicOrthogonalSeq {μ : Measure Circle}
    [IsFiniteMeasure μ] {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) (n : ℕ) :
    circlePolyNormSq μ (Φ (n + 1)) =
      (1 - ‖verblunskyCoeffOfPoly Φ n‖ ^ 2) * circlePolyNormSq μ (Φ n) :=
  circlePolyNormSq_succ_of_isCircleMonicOrthogonalUpTo (hΦ.upTo (n + 1)) (Nat.lt_succ_self n)

/-- Explicit product formula $\|\Phi_n\|_{L^2(\mu)}^2 = \mu(\mathbb{T})\,\rho_n^2$ for a full monic
circle-orthogonal sequence. -/
theorem circlePolyNormSq_eq_mul_szegoRhoSq {μ : Measure Circle} [IsFiniteMeasure μ]
    {Φ : ℕ → ℂ[X]} (hΦ : IsCircleMonicOrthogonalSeq μ Φ) (n : ℕ) :
    circlePolyNormSq μ (Φ n) = μ.real univ * szegoRhoSq (verblunskyCoeffOfPoly Φ) n :=
  circlePolyNormSq_eq_mul_szegoRhoSq_of_upTo (hΦ.upTo n) le_rfl

/-- Canonical bridge: for any finite measure `μ` on `Circle` with infinite support,
`opucPhi μ n = szegoPoly (opucGamma μ) n`. -/
theorem opucPhi_eq_szegoPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhi μ n = szegoPoly (opucGamma μ) n := by
  have hfun : verblunskyCoeffOfPoly (opucPhi μ) = opucGamma μ :=
    _root_.funext fun k ↦ verblunskyCoeffOfPoly_opucPhi μ k
  rw [← hfun]
  exact eq_szegoPoly_of_isCircleMonicOrthogonalSeq (isCircleMonicOrthogonalSeq_opucPhi hsupp) n

end ForwardSzegoLevinson

end Polynomial
