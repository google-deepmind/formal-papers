module


public import TauCeti.Analysis.MvPolynomial.L1Norm
public import Mathlib.Analysis.Fourier.AddCircleMulti

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Coefficient Norms and Unit-Torus Fourier Analysis for Multivariate Polynomials

Coefficient $\ell^\infty$, $\ell^1$, and $\ell^2$ seminorms on multivariate polynomials
$P \in R[X_i : i \in \sigma]$, partial-degree box cardinality comparisons, and harmonic analysis
of the torus evaluation map $\mathrm{ev}_{\mathbb{T}^\sigma} \colon
\mathbb{C}[X_i : i \in \sigma] \to C(\mathbb{T}^\sigma, \mathbb{C})$ on the compact unit additive
torus $\mathbb{T}^\sigma = (\mathbb{R}/\mathbb{Z})^\sigma$ (`UnitAddTorus σ`).

## Main declarations

* `MvPolynomial.supNorm`, `MvPolynomial.l1Norm`, `MvPolynomial.l2Norm`: coefficient $\ell^\infty$,
  $\ell^1$, and $\ell^2$ norms with defining formulas, monotonicity, triangle, submultiplicativity,
  faithfulness, and partial-degree box bounds (`MvPolynomial.l1Norm_le_prod_mul_supNorm`,
  `MvPolynomial.l2Norm_le_sqrt_prod_mul_supNorm`).
* `MvPolynomial.toUnitAddTorus`: the $\mathbb{C}$-algebra homomorphism evaluating each variable
  $X_i$ on the fundamental additive torus character $\theta \mapsto e^{2\pi i \theta_i}$.
* `MvPolynomial.mFourierCoeff_toUnitAddTorus`, `MvPolynomial.coeff_eq_integral_toUnitAddTorus`,
  `MvPolynomial.toUnitAddTorus_injective`, `MvPolynomial.integral_toUnitAddTorus_mul_star`,
  `MvPolynomial.integral_norm_sq_toUnitAddTorus`, `MvPolynomial.norm_coeff_le_norm_toUnitAddTorus`,
  `MvPolynomial.l2Norm_le_norm_toUnitAddTorus`, `MvPolynomial.norm_toUnitAddTorus_le_l1Norm`:
  Fourier coefficient extraction, Hermitian Parseval identity, and Cauchy/uniform torus bounds.
-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle Real UnitAddTorus
open scoped ENNReal NNReal ComplexConjugate

namespace MvPolynomial

/-! ### Coefficient norms on multivariate polynomials -/

section CoeffSeminorm
variable {σ R : Type*} [SeminormedCommRing R]

/-- Coefficient supremum norm (naive height) $\lVert P \rVert_\infty = \sup_\alpha \lVert
c_\alpha(P) \rVert$ on `MvPolynomial σ R`. -/
def supNorm (P : MvPolynomial σ R) : ℝ := (P.support.sup fun α ↦ ‖P.coeff α‖₊ : ℝ≥0)

/-- Defining formula for `MvPolynomial.supNorm`. -/
theorem supNorm_def (P : MvPolynomial σ R) :
    P.supNorm = (P.support.sup fun α ↦ ‖P.coeff α‖₊ : ℝ≥0) := rfl

/-- The coefficient supremum norm of the zero polynomial is `0`. -/
@[simp, grind =] theorem supNorm_zero : (0 : MvPolynomial σ R).supNorm = 0 := by simp [supNorm]

/-- The coefficient supremum norm of a monomial `monomial α a` equals `‖a‖`. -/
@[simp, grind =] theorem supNorm_monomial (α : σ →₀ ℕ) (a : R) : (monomial α a).supNorm = ‖a‖ := by
  classical by_cases ha : a = 0 <;> simp [supNorm, support_monomial, ha]

/-- The coefficient supremum norm of a constant polynomial `C a` equals `‖a‖`. -/
@[simp, grind =] theorem supNorm_C (a : R) : (C a : MvPolynomial σ R).supNorm = ‖a‖ := by
  rw [← monomial_zero', supNorm_monomial]

/-- The coefficient supremum norm of an indeterminate `X i` is `1` when `[NormOneClass R]`. -/
@[simp, grind =] theorem supNorm_X [NormOneClass R] (i : σ) :
    (X i : MvPolynomial σ R).supNorm = 1 := by rw [X, supNorm_monomial, norm_one]

/-- The coefficient supremum norm of `1` is `1` when `[NormOneClass R]`. -/
@[simp, grind =] theorem supNorm_one [NormOneClass R] : (1 : MvPolynomial σ R).supNorm = 1 := by
  rw [← C_1, supNorm_C, norm_one]

/-- The coefficient supremum norm is nonnegative. -/
theorem supNorm_nonneg (P : MvPolynomial σ R) : 0 ≤ P.supNorm := NNReal.coe_nonneg _

/-- Every coefficient norm is bounded above by `P.supNorm`. -/
theorem le_supNorm (P : MvPolynomial σ R) (α : σ →₀ ℕ) : ‖P.coeff α‖ ≤ P.supNorm := by
  by_cases hα : α ∈ P.support
  · exact_mod_cast Finset.le_sup (f := fun β ↦ ‖P.coeff β‖₊) hα
  · rw [notMem_support_iff.mp hα, norm_zero]; exact P.supNorm_nonneg

/-- Upper-bound characterization of `P.supNorm` for nonnegative bounds `M`. -/
theorem supNorm_le_iff {P : MvPolynomial σ R} {M : ℝ} (hM : 0 ≤ M) :
    P.supNorm ≤ M ↔ ∀ α, ‖P.coeff α‖ ≤ M := by
  refine ⟨fun h α ↦ (P.le_supNorm α).trans h, fun h ↦ ?_⟩
  rw [supNorm, ← NNReal.coe_mk M hM, NNReal.coe_le_coe]
  exact Finset.sup_le fun α _ ↦ NNReal.coe_le_coe.mp (h α)

/-- There exists a multi-index at which `P.supNorm` is attained. -/
theorem exists_eq_supNorm (P : MvPolynomial σ R) : ∃ α : σ →₀ ℕ, P.supNorm = ‖P.coeff α‖ := by
  by_cases hP : P.support.Nonempty
  · obtain ⟨α, _, hα⟩ := P.support.exists_mem_eq_sup hP fun β ↦ ‖P.coeff β‖₊
    exact ⟨α, by simp [supNorm, hα]⟩
  · rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at hP; exact ⟨0, by simp [hP]⟩

/-- Triangle inequality for `MvPolynomial.supNorm`. -/
theorem supNorm_add_le (P Q : MvPolynomial σ R) : (P + Q).supNorm ≤ P.supNorm + Q.supNorm :=
  (supNorm_le_iff (add_nonneg P.supNorm_nonneg Q.supNorm_nonneg)).mpr fun α ↦
    (norm_add_le _ _).trans (add_le_add (P.le_supNorm α) (Q.le_supNorm α))

/-- Comparison $\lVert P \rVert_\infty \le \ell_1(P)$. -/
theorem supNorm_le_l1Norm (P : MvPolynomial σ R) : P.supNorm ≤ P.l1Norm :=
  (supNorm_le_iff P.l1Norm_nonneg).mpr P.norm_coeff_le_l1Norm

/-- Coefficient $\ell^2$ norm $\ell_2(P) = (\sum_{\alpha \in \mathrm{supp}(P)} \lVert c_\alpha(P)
\rVert^2)^{1/2}$ on `MvPolynomial σ R`. -/
def l2Norm (P : MvPolynomial σ R) : ℝ := √(∑ α ∈ P.support, ‖P.coeff α‖ ^ 2)

/-- Defining formula for `MvPolynomial.l2Norm`. -/
theorem l2Norm_def (P : MvPolynomial σ R) : P.l2Norm = √(∑ α ∈ P.support, ‖P.coeff α‖ ^ 2) := rfl

/-- The coefficient $\ell^2$ norm of the zero polynomial is `0`. -/
@[simp, grind =] theorem l2Norm_zero : (0 : MvPolynomial σ R).l2Norm = 0 := by simp [l2Norm]

/-- The coefficient $\ell^2$ norm of a monomial `monomial α a` equals `‖a‖`. -/
@[simp, grind =] theorem l2Norm_monomial (α : σ →₀ ℕ) (a : R) : (monomial α a).l2Norm = ‖a‖ := by
  classical by_cases ha : a = 0 <;> simp [l2Norm, support_monomial, ha]

/-- The coefficient $\ell^2$ norm of a constant polynomial `C a` equals `‖a‖`. -/
@[simp, grind =] theorem l2Norm_C (a : R) : (C a : MvPolynomial σ R).l2Norm = ‖a‖ := by
  rw [← monomial_zero', l2Norm_monomial]

/-- The coefficient $\ell^2$ norm of an indeterminate `X i` is `1` when `[NormOneClass R]`. -/
@[simp, grind =] theorem l2Norm_X [NormOneClass R] (i : σ) :
    (X i : MvPolynomial σ R).l2Norm = 1 := by rw [X, l2Norm_monomial, norm_one]

/-- The coefficient $\ell^2$ norm of `1` is `1` when `[NormOneClass R]`. -/
@[simp, grind =] theorem l2Norm_one [NormOneClass R] : (1 : MvPolynomial σ R).l2Norm = 1 := by
  rw [← C_1, l2Norm_C, norm_one]

/-- The $\ell^2$ coefficient norm is nonnegative. -/
theorem l2Norm_nonneg (P : MvPolynomial σ R) : 0 ≤ P.l2Norm := Real.sqrt_nonneg _

/-- The square of `P.l2Norm` equals the sum of squared norms of the coefficients of `P`. -/
theorem l2Norm_sq (P : MvPolynomial σ R) : P.l2Norm ^ 2 = ∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Comparison $\lVert P \rVert_\infty \le \ell_2(P)$ between the supremum and $\ell^2$ norms. -/
theorem supNorm_le_l2Norm (P : MvPolynomial σ R) : P.supNorm ≤ P.l2Norm := by
  rw [supNorm_le_iff P.l2Norm_nonneg]; intro α
  by_cases hα : α ∈ P.support
  · rw [← Real.sqrt_sq (norm_nonneg (P.coeff α)), l2Norm]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun β ↦ ‖P.coeff β‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hα)
  · rw [notMem_support_iff.mp hα, norm_zero]; exact P.l2Norm_nonneg

/-- Comparison $\ell_2(P) \le \ell_1(P)$ between the $\ell^2$ and $\ell^1$ coefficient norms. -/
theorem l2Norm_le_l1Norm (P : MvPolynomial σ R) : P.l2Norm ≤ P.l1Norm := by
  rw [← Real.sqrt_sq P.l1Norm_nonneg, l2Norm, l1Norm_def]
  exact Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)

end CoeffSeminorm

section CoeffNorm
variable {σ R : Type*} [NormedCommRing R]

/-- Over a normed commutative ring, `P.supNorm = 0` if and only if `P = 0`. -/
@[simp, grind =] theorem supNorm_eq_zero_iff (P : MvPolynomial σ R) : P.supNorm = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext α; exact norm_eq_zero.mp (le_antisymm ((P.le_supNorm α).trans_eq h) (norm_nonneg _))

/-- Over a normed commutative ring, `P.l2Norm = 0` if and only if `P = 0`. -/
@[simp, grind =] theorem l2Norm_eq_zero_iff (P : MvPolynomial σ R) : P.l2Norm = 0 ↔ P = 0 :=
  ⟨fun h ↦ P.supNorm_eq_zero_iff.mp (le_antisymm (P.supNorm_le_l2Norm.trans_eq h) P.supNorm_nonneg),
    fun h ↦ by simp [h]⟩

end CoeffNorm

/-! ### Box cardinality bounds under partial-degree constraints -/

section BoxDegreeBounds
variable {σ R : Type*} [SeminormedCommRing R] [Fintype σ]

private lemma card_support_le_prod_of_degreeOf_le {P : MvPolynomial σ R} {L : σ → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) : (P.support.card : ℝ) ≤ ∏ i, ((L i : ℝ) + 1) := by
  classical
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun i ↦ Finset.range (L i + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding
  have hsub : P.support ⊆ box := fun α hα ↦ by
    simp only [box, Finset.mem_map_equiv, Fintype.mem_piFinset, Finset.mem_range]
    exact fun i ↦ Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i hα).trans (hL i))
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_eq (by simp [box, Fintype.card_piFinset])

/-- Multi-index box bound for the $\ell^1$ length: if $\deg_{X_i}(P) \le L_i$ for every $i$, then
$\ell_1(P) \le \bigl(\prod_{i \in \sigma} (L_i + 1)\bigr) \lVert P \rVert_\infty$. -/
theorem l1Norm_le_prod_mul_supNorm {P : MvPolynomial σ R} {L : σ → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) : P.l1Norm ≤ (∏ i, ((L i : ℝ) + 1)) * P.supNorm := by
  rw [l1Norm_def]
  exact ((Finset.sum_le_sum fun α _ ↦ P.le_supNorm α).trans_eq (by simp [nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right (card_support_le_prod_of_degreeOf_le hL) P.supNorm_nonneg)

/-- Multi-index box bound for the $\ell^2$ norm: if $\deg_{X_i}(P) \le L_i$ for every $i$, then
$\ell_2(P) \le \bigl(\prod_{i \in \sigma} (L_i + 1)\bigr)^{1/2} \lVert P \rVert_\infty$. -/
theorem l2Norm_le_sqrt_prod_mul_supNorm {P : MvPolynomial σ R} {L : σ → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) : P.l2Norm ≤ √(∏ i, ((L i : ℝ) + 1)) * P.supNorm := by
  rw [← Real.sqrt_sq P.supNorm_nonneg, ← Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ by positivity),
    l2Norm]
  refine Real.sqrt_le_sqrt (((Finset.sum_le_sum fun α _ ↦ sq_le_sq'
    ((neg_nonpos.mpr P.supNorm_nonneg).trans (norm_nonneg _)) (P.le_supNorm α)).trans_eq
    (by simp [nsmul_eq_mul] : ∑ _α ∈ P.support, P.supNorm ^ 2 = P.support.card * P.supNorm ^ 2)
    ).trans ?_)
  exact mul_le_mul_of_nonneg_right (card_support_le_prod_of_degreeOf_le hL) (sq_nonneg _)

end BoxDegreeBounds

/-! ### Unit torus evaluation, Fourier extraction, and Parseval's identity -/

section TorusEval

/-- The $\mathbb{C}$-algebra homomorphism $\mathrm{ev}_{\mathbb{T}^\sigma} \colon
\mathbb{C}[X_i : i \in \sigma] \to C(\mathbb{T}^\sigma, \mathbb{C})$ evaluating each variable $X_i$
on the fundamental additive torus character $\theta \mapsto e^{2\pi i \theta_i}$. -/
def toUnitAddTorus (σ : Type*) : MvPolynomial σ ℂ →ₐ[ℂ] C(UnitAddTorus σ, ℂ) :=
  aeval fun i ↦ ⟨fun θ ↦ AddCircle.fourier 1 (θ i), by fun_prop⟩

/-- Defining formula for `MvPolynomial.toUnitAddTorus`. -/
theorem toUnitAddTorus_def (σ : Type*) :
    toUnitAddTorus σ = aeval fun i ↦ ⟨fun θ ↦ AddCircle.fourier 1 (θ i), by fun_prop⟩ := rfl

/-- `toUnitAddTorus σ` sends an indeterminate `X i` to the character
`θ ↦ AddCircle.fourier 1 (θ i)`. -/
@[simp, grind =] theorem toUnitAddTorus_X {σ : Type*} (i : σ) :
    toUnitAddTorus σ (X i) = ⟨fun θ ↦ AddCircle.fourier 1 (θ i), by fun_prop⟩ := by
  simp [toUnitAddTorus]

/-- Constant evaluation of `MvPolynomial.toUnitAddTorus`. -/
theorem toUnitAddTorus_C {σ : Type*} (c : ℂ) :
    toUnitAddTorus σ (C c) = ContinuousMap.const (UnitAddTorus σ) c := by
  ext θ; simp [toUnitAddTorus]

/-- Pointwise evaluation of `toUnitAddTorus σ P` at `θ` is
`eval (fun i ↦ AddCircle.fourier 1 (θ i)) P`. -/
@[simp, grind =] theorem toUnitAddTorus_apply {σ : Type*} (P : MvPolynomial σ ℂ)
    (θ : UnitAddTorus σ) :
    toUnitAddTorus σ P θ = eval (fun i ↦ AddCircle.fourier 1 (θ i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, add_apply, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, mul_apply, map_mul, hP]; simp

/-- Compatibility of `toUnitAddTorus` with variable renaming. -/
theorem toUnitAddTorus_rename {σ τ : Type*} (f : σ → τ) (P : MvPolynomial σ ℂ)
    (θ : UnitAddTorus τ) :
    toUnitAddTorus τ (rename f P) θ = toUnitAddTorus σ P (θ ∘ f) := by
  rw [toUnitAddTorus_apply, toUnitAddTorus_apply, eval_rename]; rfl

/-- On a finite index type `σ`, `toUnitAddTorus` maps each monomial `monomial α c` to `c` times
the multivariate Fourier character `mFourier (fun i ↦ (α i : ℤ))`. -/
theorem toUnitAddTorus_monomial {σ : Type*} [Fintype σ] (α : σ →₀ ℕ) (c : ℂ) :
    toUnitAddTorus σ (monomial α c) = c • mFourier (fun i ↦ (α i : ℤ)) := by
  ext θ; rw [toUnitAddTorus_apply, eval_monomial]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mFourier, ContinuousMap.coe_mk]
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  congr 1
  exact Finset.prod_congr rfl fun _ _ ↦ by
    simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]

private lemma mFourierCoeff_mFourier {σ : Type*} [Fintype σ] (m n : σ → ℤ) :
    mFourierCoeff (mFourier m) n = if m = n then (1 : ℂ) else 0 := by
  have horth := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := σ))) n m
  simp only [ContinuousMap.inner_toLp, ← mFourier_neg] at horth
  simpa only [mFourierCoeff, smul_eq_mul, mul_comm (mFourier (-n) _), eq_comm] using horth

private lemma integral_mFourier_mul_star_mFourier {σ : Type*} [Fintype σ] (m n : σ → ℤ) :
    ∫ θ : UnitAddTorus σ, mFourier m θ * star (mFourier n θ) = if m = n then (1 : ℂ) else 0 := by
  rw [show (∫ θ : UnitAddTorus σ, mFourier m θ * star (mFourier n θ)) =
    mFourierCoeff (mFourier m) n by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    congr 1 with θ; rw [mFourier_neg, starRingEnd_apply, smul_eq_mul, mul_comm],
    mFourierCoeff_mFourier]

/-- Every monomial coefficient `P.coeff α` is the `(fun i ↦ (α i : ℤ))`-th Fourier coefficient of
`toUnitAddTorus σ P` on `UnitAddTorus σ`. -/
theorem mFourierCoeff_toUnitAddTorus {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    mFourierCoeff (toUnitAddTorus σ P) (fun i ↦ (α i : ℤ)) = P.coeff α := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [toUnitAddTorus_monomial, show mFourierCoeff (⇑(c • mFourier fun i ↦ (β i : ℤ)))
      (fun i ↦ (α i : ℤ)) = c * mFourierCoeff (mFourier fun i ↦ (β i : ℤ)) (fun i ↦ (α i : ℤ)) by
      simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, ← mul_left_comm c, integral_const_mul],
      mFourierCoeff_mFourier, coeff_monomial]
    simp [show (fun i ↦ (β i : ℤ)) = (fun i ↦ (α i : ℤ)) ↔ α = β from
      ⟨fun h ↦ (Finsupp.ext fun i ↦ Int.ofNat.inj (congr_fun h i)).symm, fun h ↦ by rw [h]⟩]
  | add P Q hP hQ =>
    rw [map_add]
    change mFourierCoeff (⇑(toUnitAddTorus σ P + toUnitAddTorus σ Q)) (fun i ↦ (α i : ℤ)) =
      P.coeff α + Q.coeff α
    rw [← hP, ← hQ]
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, add_apply,
      smul_add]
    exact integral_add
      (((mFourier _).continuous.smul
        (toUnitAddTorus σ P).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((mFourier _).continuous.smul
        (toUnitAddTorus σ Q).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

/-- Explicit torus integral extraction formula for `P.coeff α` against the conjugate character
$\theta \mapsto e^{-2\pi i \langle \alpha, \theta \rangle}$. -/
theorem coeff_eq_integral_toUnitAddTorus {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    P.coeff α = ∫ θ : UnitAddTorus σ,
      toUnitAddTorus σ P θ * mFourier (-(fun i ↦ (α i : ℤ))) θ := by
  rw [← mFourierCoeff_toUnitAddTorus P α, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  congr 1 with θ; rw [smul_eq_mul, mul_comm]

/-- Torus evaluation `toUnitAddTorus σ` is injective on `MvPolynomial σ ℂ` for finite `σ`. -/
theorem toUnitAddTorus_injective (σ : Type*) [Finite σ] :
    Function.Injective (toUnitAddTorus σ) := fun P Q hPQ ↦ by
  let _ := Fintype.ofFinite σ
  ext α; rw [← mFourierCoeff_toUnitAddTorus P α, ← mFourierCoeff_toUnitAddTorus Q α, hPQ]

/-- **Hermitian Parseval identity** on the unit additive torus: the $L^2$ pairing of
`toUnitAddTorus σ P` and `toUnitAddTorus σ Q` equals
$\sum_{\alpha \in \mathrm{supp}(P)} c_\alpha(P) \overline{c_\alpha(Q)}$. -/
theorem integral_toUnitAddTorus_mul_star {σ : Type*} [Fintype σ] (P Q : MvPolynomial σ ℂ) :
    ∫ θ : UnitAddTorus σ, toUnitAddTorus σ P θ * star (toUnitAddTorus σ Q θ) =
      ∑ α ∈ P.support, P.coeff α * star (Q.coeff α) := by
  classical
  let term : (σ →₀ ℕ) → (σ →₀ ℕ) → UnitAddTorus σ → ℂ := fun α β θ ↦
    P.coeff α * mFourier (fun i ↦ (α i : ℤ)) θ *
      (star (Q.coeff β) * star (mFourier (fun i ↦ (β i : ℤ)) θ))
  have hlhs : (fun θ : UnitAddTorus σ ↦ toUnitAddTorus σ P θ * star (toUnitAddTorus σ Q θ)) =
      fun θ ↦ ∑ α ∈ P.support, ∑ β ∈ Q.support, term α β θ := by
    ext θ; conv_lhs => rw [P.as_sum, Q.as_sum]
    simp_rw [map_sum, toUnitAddTorus_monomial, sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, term]
  have hint_term (α β) : Integrable (term α β) volume :=
    (by dsimp [term]; fun_prop : Continuous (term α β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hlhs, integral_finsetSum P.support fun α _ ↦
    integrable_finsetSum Q.support fun β _ ↦ hint_term α β]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum Q.support fun β _ ↦ hint_term α β]
  have hterm : ∀ β ∈ Q.support,
      ∫ θ : UnitAddTorus σ, term α β θ = if β = α then P.coeff α * star (Q.coeff α) else 0 :=
    fun β _ ↦ by
      rw [show term α β = fun θ ↦ (P.coeff α * star (Q.coeff β)) *
        (mFourier (fun i ↦ (α i : ℤ)) θ * star (mFourier (fun i ↦ (β i : ℤ)) θ)) by
        ext θ; dsimp [term]; ring, integral_const_mul, integral_mFourier_mul_star_mFourier]
      have hinj : (fun i ↦ (α i : ℤ)) = (fun i ↦ (β i : ℤ)) ↔ β = α :=
        ⟨fun h ↦ (Finsupp.ext fun i ↦ Int.ofNat.inj (congr_fun h i)).symm, fun h ↦ by rw [h]⟩
      by_cases hβα : β = α; · subst hβα; simp
      · simp [hβα, mt hinj.mp hβα]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hα : α ∈ Q.support <;> simp [hα, notMem_support_iff.mp]

/-- **Parseval's identity** for norms on the unit additive torus:
$\int_{\mathbb{T}^\sigma} \lvert \mathrm{ev}_{\mathbb{T}^\sigma}(P)(\theta) \rvert^2\, d\theta =
\ell_2(P)^2$. -/
theorem integral_norm_sq_toUnitAddTorus {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∫ θ : UnitAddTorus σ, ‖toUnitAddTorus σ P θ‖ ^ 2 = P.l2Norm ^ 2 := by
  have h := congr_arg Complex.re (integral_toUnitAddTorus_mul_star P P)
  have hint : Integrable
      (fun θ : UnitAddTorus σ ↦ toUnitAddTorus σ P θ * star (toUnitAddTorus σ P θ)) volume :=
    ((toUnitAddTorus σ P).continuous.mul
      (continuous_star.comp (toUnitAddTorus σ P).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint] at h
  have hre (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    change (z * conj z).re = ‖z‖ ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [Complex.reCLM_apply, Complex.re_sum, hre] at h
  rw [h, P.l2Norm_sq]

/-- Cauchy's inequality on the unit additive torus: every coefficient of `P` is bounded in modulus
by `‖toUnitAddTorus σ P‖`. -/
theorem norm_coeff_le_norm_toUnitAddTorus {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) : ‖P.coeff α‖ ≤ ‖toUnitAddTorus σ P‖ := by
  let _ := Fintype.ofFinite σ
  rw [coeff_eq_integral_toUnitAddTorus]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖toUnitAddTorus σ P‖)
    (Filter.Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp))
  dsimp only; rw [norm_mul]
  exact (mul_le_mul ((toUnitAddTorus σ P).norm_coe_le_norm θ) ((mFourier _).norm_coe_le_norm θ)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (by rw [mFourier_norm, mul_one])

/-- The $\ell^2$ norm of `P` is bounded above by the uniform torus norm `‖toUnitAddTorus σ P‖`. -/
theorem l2Norm_le_norm_toUnitAddTorus {σ : Type*} [Finite σ] (P : MvPolynomial σ ℂ) :
    P.l2Norm ≤ ‖toUnitAddTorus σ P‖ := by
  let _ := Fintype.ofFinite σ
  rw [← Real.sqrt_sq (norm_nonneg (toUnitAddTorus σ P)), ← Real.sqrt_sq P.l2Norm_nonneg,
    ← integral_norm_sq_toUnitAddTorus]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const (‖toUnitAddTorus σ P‖ ^ 2))
    (Filter.Eventually.of_forall fun θ ↦ ?_)).trans_eq (by simp))
  exact sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _))
    ((toUnitAddTorus σ P).norm_coe_le_norm θ)

/-- Pointwise triangle bound on the torus: `‖toUnitAddTorus σ P θ‖ ≤ P.l1Norm`. -/
theorem norm_toUnitAddTorus_apply_le_l1Norm {σ : Type*} (P : MvPolynomial σ ℂ)
    (θ : UnitAddTorus σ) : ‖toUnitAddTorus σ P θ‖ ≤ P.l1Norm := by
  rw [toUnitAddTorus_apply, eval_eq, l1Norm_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [norm_mul, norm_prod,
    Finset.prod_eq_one fun _ _ ↦ by
      rw [norm_pow, AddCircle.fourier_one, Circle.norm_coe, one_pow], mul_one]

/-- The uniform torus norm `‖toUnitAddTorus σ P‖` is bounded above by `P.l1Norm`. -/
theorem norm_toUnitAddTorus_le_l1Norm {σ : Type*} (P : MvPolynomial σ ℂ) :
    ‖toUnitAddTorus σ P‖ ≤ P.l1Norm :=
  (ContinuousMap.norm_le _ P.l1Norm_nonneg).mpr (norm_toUnitAddTorus_apply_le_l1Norm P)

end TorusEval
end MvPolynomial
end
