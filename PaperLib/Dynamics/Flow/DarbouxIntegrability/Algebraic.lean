module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic Foundations of Darboux Integrability, Extactic Polynomials, and Syzygies

Reusable algebraic infrastructure under standard Lean axioms for polynomial vector fields
`σ → MvPolynomial σ R`, their associated polynomial derivations and Lie brackets, Kolmogorov vector
fields, cofactors and invariant algebraic hypersurfaces, Christopher–Llibre–Pereira extactic
matrices and polynomials, and binary and ternary Koszul syzygy splitting lemmas.

## Main declarations

* `PaperLib.MvPolynomial.mkDerivation_eq_sum_pderiv`,
  `PaperLib.MvPolynomial.mkDerivation_apply_eq_sum_pderiv`,
  `PaperLib.MvPolynomial.vecFieldDegree`, `PaperLib.MvPolynomial.vecFieldDegree_def`,
  `PaperLib.MvPolynomial.vecFieldDegree_zero`,
  `PaperLib.MvPolynomial.totalDegree_le_vecFieldDegree`,
  `PaperLib.MvPolynomial.vecFieldDegree_le_iff`, `PaperLib.MvPolynomial.vecFieldDegree_neg`,
  `PaperLib.MvPolynomial.vecFieldDegree_add_le`, `PaperLib.MvPolynomial.vecFieldDegree_smul_le`,
  `PaperLib.MvPolynomial.vecFieldDegree_C_mul_le`: coordinate partial-derivative expansion of
  `MvPolynomial.mkDerivation` and degree calculus for polynomial vector fields.
* `PaperLib.MvPolynomial.polyLieBracket`, `PaperLib.MvPolynomial.polyLieBracket_def`,
  `PaperLib.MvPolynomial.polyLieBracket_apply`,
  `PaperLib.MvPolynomial.mkDerivation_polyLieBracket`,
  `PaperLib.MvPolynomial.polyLieBracket_self`, `PaperLib.MvPolynomial.polyLieBracket_swap`,
  `PaperLib.MvPolynomial.polyLieBracket_jacobi`,
  `PaperLib.MvPolynomial.isHomogeneous_polyLieBracket`,
  `PaperLib.MvPolynomial.vecFieldDegree_polyLieBracket_le`: polynomial Lie bracket of vector
  fields, compatibility with derivation commutators, Jacobi identity, homogeneity preservation, and
  degree bound.
* `PaperLib.MvPolynomial.IsKolmogorovField`, `PaperLib.MvPolynomial.isKolmogorovField_iff`,
  `PaperLib.MvPolynomial.isKolmogorovField_iff_dvd`,
  `PaperLib.MvPolynomial.IsKolmogorovField.zero`, `PaperLib.MvPolynomial.IsKolmogorovField.add`,
  `PaperLib.MvPolynomial.IsKolmogorovField.neg`, `PaperLib.MvPolynomial.IsKolmogorovField.sub`,
  `PaperLib.MvPolynomial.IsKolmogorovField.smul`,
  `PaperLib.MvPolynomial.IsKolmogorovField.mul_left`,
  `PaperLib.MvPolynomial.IsKolmogorovField.polyLieBracket`: Kolmogorov vector fields
  ($\chi_i = x_i P_i$) and closure under module operations and Lie brackets.
* `PaperLib.MvPolynomial.HasCofactor`, `PaperLib.MvPolynomial.hasCofactor_iff`,
  `PaperLib.MvPolynomial.HasCofactor.zero_right`, `PaperLib.MvPolynomial.HasCofactor.one_right`,
  `PaperLib.MvPolynomial.HasCofactor.C_right`, `PaperLib.MvPolynomial.HasCofactor.mul`,
  `PaperLib.MvPolynomial.HasCofactor.pow`,
  `PaperLib.MvPolynomial.HasCofactor.dvd_iterate_mkDerivation`,
  `PaperLib.MvPolynomial.HasCofactor.eq_of_ne_zero`,
  `PaperLib.MvPolynomial.HasCofactor.polyLieBracket`,
  `PaperLib.MvPolynomial.IsInvariantAlgHypersurface`,
  `PaperLib.MvPolynomial.isInvariantAlgHypersurface_iff`,
  `PaperLib.MvPolynomial.IsInvariantAlgHypersurface.ne_zero`,
  `PaperLib.MvPolynomial.IsInvariantAlgHypersurface.polyLieBracket`,
  `PaperLib.MvPolynomial.IsKolmogorovField.hasCofactor_X`,
  `PaperLib.MvPolynomial.IsKolmogorovField.isInvariantAlgHypersurface_X`: cofactors, invariant
  algebraic hypersurfaces, iterated derivation divisibility, cofactor uniqueness, and Lie
  persistence.
* `PaperLib.MvPolynomial.extacticMatrix`, `PaperLib.MvPolynomial.extacticPoly`,
  `PaperLib.MvPolynomial.extacticPoly_fin_one`, `PaperLib.MvPolynomial.extacticPoly_fin_two`,
  `PaperLib.MvPolynomial.extacticPoly_basisChange`,
  `PaperLib.MvPolynomial.dvd_extacticPoly_of_hasCofactor`: Christopher–Llibre–Pereira extactic
  matrices and polynomials, linear covariance, and the Extactic Divisibility Theorem over fields.
* `PaperLib.MvPolynomial.homogeneousComponent_eq_zero_of_isHomogeneous_dvd`,
  `PaperLib.MvPolynomial.exists_isHomogeneous_of_isHomogeneous_dvd`,
  `PaperLib.MvPolynomial.dvd_homogeneousComponent_of_isHomogeneous`,
  `PaperLib.MvPolynomial.exists_eq_mul_of_mul_add_mul_eq_zero`,
  `PaperLib.MvPolynomial.exists_isHomogeneous_eq_mul_of_mul_add_mul_eq_zero`,
  `PaperLib.MvPolynomial.exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero`,
  `PaperLib.MvPolynomial.exists_isHomogeneous_eq_mul_X_of_mul_X_add_mul_X_eq_zero`,
  `PaperLib.MvPolynomial.exists_totalDegree_le_eq_mul_X_of_mul_X_add_mul_X_eq_zero`,
  `PaperLib.MvPolynomial.exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero`,
  `PaperLib.MvPolynomial.exists_isHomogeneous_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero`,
  `PaperLib.MvPolynomial.exists_totalDegree_le_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero`,
  `PaperLib.MvPolynomial.exists_koszul_fin_three`,
  `PaperLib.MvPolynomial.exists_koszul_fin_three_of_isHomogeneous_one`: homogeneous-component
  divisibility, coprime binary syzygy splitting over decomposition domains, two-variable linear
  syzygies over arbitrary commutative rings, and three-variable Koszul syzygies.
* `PaperLib.MvPolynomial.planarRotationalField`, `PaperLib.MvPolynomial.planarLotkaVolterra`,
  `PaperLib.MvPolynomial.isInvariantAlgHypersurface_circle_rotational`,
  `PaperLib.MvPolynomial.not_isKolmogorovField_rotational`,
  `PaperLib.MvPolynomial.isKolmogorovField_planarLotkaVolterra`,
  `PaperLib.MvPolynomial.extacticPoly_planarLotkaVolterra`,
  `PaperLib.MvPolynomial.extacticPoly_planarLotkaVolterra_ne_zero`,
  `PaperLib.MvPolynomial.dvd_extacticPoly_planarLotkaVolterra_diag`: planar rotational and
  symmetric Lotka–Volterra benchmark witnesses.

## References

* C. Christopher, J. Llibre, and J. V. Pereira, *Multiplicity of invariant algebraic curves in
  polynomial vector fields*, Pacific J. Math. (2007), `doi:10.2140/pjm.2007.229.63`.
* J. Llibre and X. Zhang, *Darboux theory of integrability in $\mathbb{C}^n$ taking into account
  the multiplicity*, J. Differential Equations (2009), `doi:10.1016/j.jde.2008.07.020`.
* F. Dumortier, J. Llibre, and J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Universitext, Springer (2006), `doi:10.1007/978-3-540-32902-2`.
* Supriyo Jana, *Characterization and dynamics of certain classes of polynomial vector fields on
  the torus*, arXiv:2401.07843 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Coordinate Expansion of `mkDerivation` and Vector-Field Degree -/

section CommSemiring

variable {R : Type*} [CommSemiring R] {σ : Type*}

private lemma derivation_sum_apply [Fintype σ]
    (D : σ → Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    (∑ i : σ, D i) f = ∑ i : σ, D i f := by
  change ((∑ i : σ, D i : Derivation R _ _) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) f = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

/-- Over a finite variable index type `σ`, the derivation `mkDerivation R χ` associated to a
polynomial vector field `χ` decomposes as `∑ i, χ i • pderiv i`. -/
theorem mkDerivation_eq_sum_pderiv [Fintype σ] (χ : σ → MvPolynomial σ R) :
    mkDerivation R χ = ∑ i : σ, χ i • pderiv i := by
  classical
  refine derivation_ext fun j ↦ ?_
  rw [mkDerivation_X, derivation_sum_apply]
  simp [pderiv_X, Pi.single_apply, mul_ite]

/-- Evaluating `mkDerivation R χ` on a polynomial `f` over a finite variable set `σ` expands as
`∑ i, χ i * pderiv i f`. -/
theorem mkDerivation_apply_eq_sum_pderiv [Fintype σ] (χ : σ → MvPolynomial σ R)
    (f : MvPolynomial σ R) :
    mkDerivation R χ f = ∑ i : σ, χ i * pderiv i f := by
  rw [mkDerivation_eq_sum_pderiv, derivation_sum_apply]
  simp only [smul_apply, smul_eq_mul]

/-- The degree of a polynomial vector field `χ : σ → MvPolynomial σ R` over a finite variable set
`σ`, defined as the supremum of the total degrees of its coordinate components. -/
noncomputable def vecFieldDegree [Fintype σ] (χ : σ → MvPolynomial σ R) : ℕ :=
  Finset.univ.sup fun i ↦ (χ i).totalDegree

theorem vecFieldDegree_def [Fintype σ] (χ : σ → MvPolynomial σ R) :
    vecFieldDegree χ = Finset.univ.sup fun i ↦ (χ i).totalDegree := by
  rfl

@[simp, grind =]
theorem vecFieldDegree_zero [Fintype σ] :
    vecFieldDegree (0 : σ → MvPolynomial σ R) = 0 := by
  simp [vecFieldDegree_def]

/-- Every coordinate component of `χ` has total degree bounded by `vecFieldDegree χ`. -/
theorem totalDegree_le_vecFieldDegree [Fintype σ] (χ : σ → MvPolynomial σ R) (i : σ) :
    (χ i).totalDegree ≤ vecFieldDegree χ :=
  Finset.le_sup (f := fun j ↦ (χ j).totalDegree) (Finset.mem_univ i)

@[grind =]
theorem vecFieldDegree_le_iff [Fintype σ] {χ : σ → MvPolynomial σ R} {d : ℕ} :
    vecFieldDegree χ ≤ d ↔ ∀ i : σ, (χ i).totalDegree ≤ d := by
  simp [vecFieldDegree_def]

/-- The vector-field degree of a sum is at most the maximum of the summand degrees. -/
theorem vecFieldDegree_add_le [Fintype σ] (χ₁ χ₂ : σ → MvPolynomial σ R) :
    vecFieldDegree (χ₁ + χ₂) ≤ max (vecFieldDegree χ₁) (vecFieldDegree χ₂) := by
  rw [vecFieldDegree_le_iff]
  intro i
  exact (totalDegree_add (χ₁ i) (χ₂ i)).trans
    (max_le_max (totalDegree_le_vecFieldDegree χ₁ i) (totalDegree_le_vecFieldDegree χ₂ i))

/-- Scalar multiplication by `c : R` does not increase `vecFieldDegree`. -/
theorem vecFieldDegree_smul_le [Fintype σ] (c : R) (χ : σ → MvPolynomial σ R) :
    vecFieldDegree (c • χ) ≤ vecFieldDegree χ := by
  rw [vecFieldDegree_le_iff]
  intro i
  exact (totalDegree_smul_le c (χ i)).trans (totalDegree_le_vecFieldDegree χ i)

/-- Componentwise multiplication by a constant polynomial `C c` does not increase
`vecFieldDegree`. -/
theorem vecFieldDegree_C_mul_le [Fintype σ] (c : R) (χ : σ → MvPolynomial σ R) :
    vecFieldDegree (fun i ↦ C c * χ i) ≤ vecFieldDegree χ := by
  have h : (fun i ↦ C c * χ i) = c • χ := by
    ext i : 1
    simp [C_mul']
  rw [h]
  exact vecFieldDegree_smul_le c χ

end CommSemiring

/-! ### 2. Polynomial Lie Bracket, Homogeneity, and Degree Bounds -/

section PolyLieBracket

variable {R : Type*} [CommRing R] {σ : Type*}

@[simp, grind =]
theorem vecFieldDegree_neg [Fintype σ] (χ : σ → MvPolynomial σ R) :
    vecFieldDegree (-χ) = vecFieldDegree χ := by
  simp [vecFieldDegree_def, totalDegree_neg]

/-- The polynomial Lie bracket `[χ₁, χ₂]` of two polynomial vector fields `χ₁, χ₂`, defined
coordinatewise by `D_{χ₁}(χ₂ i) - D_{χ₂}(χ₁ i)`. -/
noncomputable def polyLieBracket (χ₁ χ₂ : σ → MvPolynomial σ R) : σ → MvPolynomial σ R :=
  fun i ↦ mkDerivation R χ₁ (χ₂ i) - mkDerivation R χ₂ (χ₁ i)

theorem polyLieBracket_def (χ₁ χ₂ : σ → MvPolynomial σ R) :
    polyLieBracket χ₁ χ₂ = fun i ↦ mkDerivation R χ₁ (χ₂ i) - mkDerivation R χ₂ (χ₁ i) := by
  rfl

@[simp, grind =]
theorem polyLieBracket_apply (χ₁ χ₂ : σ → MvPolynomial σ R) (i : σ) :
    polyLieBracket χ₁ χ₂ i = mkDerivation R χ₁ (χ₂ i) - mkDerivation R χ₂ (χ₁ i) := by
  rfl

/-- Compatibility of `mkDerivation` with the polynomial Lie bracket and the commutator bracket on
`Derivation R (MvPolynomial σ R) (MvPolynomial σ R)`. -/
@[simp, grind =]
theorem mkDerivation_polyLieBracket (χ₁ χ₂ : σ → MvPolynomial σ R) :
    mkDerivation R (polyLieBracket χ₁ χ₂) = ⁅mkDerivation R χ₁, mkDerivation R χ₂⁆ := by
  refine derivation_ext fun i ↦ ?_
  simp [Derivation.commutator_apply]

@[simp, grind =]
theorem polyLieBracket_self (χ : σ → MvPolynomial σ R) :
    polyLieBracket χ χ = 0 := by
  ext i : 1
  simp

/-- Skew-symmetry of the polynomial Lie bracket. -/
theorem polyLieBracket_swap (χ₁ χ₂ : σ → MvPolynomial σ R) :
    polyLieBracket χ₂ χ₁ = -polyLieBracket χ₁ χ₂ := by
  ext i : 1
  simp only [polyLieBracket_apply, Pi.neg_apply, neg_sub]

/-- The Jacobi identity for the polynomial Lie bracket of polynomial vector fields. -/
theorem polyLieBracket_jacobi (χ₁ χ₂ χ₃ : σ → MvPolynomial σ R) :
    polyLieBracket χ₁ (polyLieBracket χ₂ χ₃) +
      polyLieBracket χ₂ (polyLieBracket χ₃ χ₁) +
      polyLieBracket χ₃ (polyLieBracket χ₁ χ₂) = 0 := by
  have hder :
      ⁅mkDerivation R χ₁, ⁅mkDerivation R χ₂, mkDerivation R χ₃⁆⁆ +
        ⁅mkDerivation R χ₂, ⁅mkDerivation R χ₃, mkDerivation R χ₁⁆⁆ +
        ⁅mkDerivation R χ₃, ⁅mkDerivation R χ₁, mkDerivation R χ₂⁆⁆ = 0 := by
    refine Derivation.ext fun f ↦ ?_
    simp only [add_apply, Derivation.commutator_apply, map_sub, zero_apply]
    ring
  ext i : 1
  have hi := DFunLike.congr_fun hder (X i)
  simp only [add_apply, zero_apply, ← mkDerivation_polyLieBracket, mkDerivation_X] at hi
  simpa [Pi.add_apply] using hi

private lemma isHomogeneous_mkDerivation {χ : σ → MvPolynomial σ R} {f : MvPolynomial σ R}
    {n m : ℕ} (hm : 1 ≤ m) (hχ : ∀ i, (χ i).IsHomogeneous n) (hf : f.IsHomogeneous m) :
    (mkDerivation R χ f).IsHomogeneous (n + m - 1) := by
  classical
  rw [← f.support_sum_monomial_coeff, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_ne : f.coeff s ≠ 0 := mem_support_iff.mp hs
  have hdeg_s : s.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hs_ne
  rw [mkDerivation_monomial, Finsupp.smul_sum]
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  dsimp only
  have hsj : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  rw [smul_eq_mul, ← C_mul']
  have hmon : (monomial (s - Finsupp.single j 1) (s j : R)).IsHomogeneous (m - 1) := by
    apply isHomogeneous_monomial
    have hle : Finsupp.single j 1 ≤ s := Finsupp.single_le_iff.mpr hsj
    have hadd : (s - Finsupp.single j 1).degree + (Finsupp.single j 1).degree = s.degree := by
      rw [← map_add, tsub_add_cancel_of_le hle]
    have hsingle : (Finsupp.single j 1 : σ →₀ ℕ).degree = 1 := by simp
    omega
  have hprod :
      (monomial (s - Finsupp.single j 1) (s j : R) * χ j).IsHomogeneous (m - 1 + n) :=
    hmon.mul (hχ j)
  have heq : m - 1 + n = n + m - 1 := by omega
  rw [← heq]
  exact hprod.C_mul (f.coeff s)

/-- If `χ₁` has homogeneous components of degree `n₁ ≥ 1` and `χ₂` has homogeneous components of
degree `n₂ ≥ 1`, then `polyLieBracket χ₁ χ₂` has homogeneous components of degree
`n₁ + n₂ - 1`. -/
theorem isHomogeneous_polyLieBracket {χ₁ χ₂ : σ → MvPolynomial σ R} {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h₁ : ∀ i, (χ₁ i).IsHomogeneous n₁)
    (h₂ : ∀ i, (χ₂ i).IsHomogeneous n₂) (i : σ) :
    (polyLieBracket χ₁ χ₂ i).IsHomogeneous (n₁ + n₂ - 1) := by
  rw [polyLieBracket_apply]
  have h12 : (mkDerivation R χ₁ (χ₂ i)).IsHomogeneous (n₁ + n₂ - 1) :=
    isHomogeneous_mkDerivation hn₂ h₁ (h₂ i)
  have h21 : (mkDerivation R χ₂ (χ₁ i)).IsHomogeneous (n₂ + n₁ - 1) :=
    isHomogeneous_mkDerivation hn₁ h₂ (h₁ i)
  rw [Nat.add_comm n₂ n₁] at h21
  exact h12.sub h21

private lemma totalDegree_pderiv_le (j : σ) (f : MvPolynomial σ R) :
    (pderiv j f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [pderiv_monomial]
  by_cases hsj : s j = 0
  · simp [hsj]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hs_le : (s.sum fun _ e ↦ e) ≤ f.totalDegree := le_totalDegree hs
    have hle : Finsupp.single j 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hsj)
    have hsum :
        ((s - Finsupp.single j 1).sum fun _ ↦ id) +
          ((Finsupp.single j 1 : σ →₀ ℕ).sum fun _ ↦ id) = s.sum fun _ e ↦ e := by
      have hadd := Finsupp.sum_add_index' (f := s - Finsupp.single j 1) (g := Finsupp.single j 1)
        (h := fun _ e ↦ e) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [tsub_add_cancel_of_le hle] at hadd
      simpa [Function.id_def] using hadd.symm
    have hsingle : ((Finsupp.single j 1 : σ →₀ ℕ).sum fun _ ↦ id) = 1 := by simp
    omega

private lemma pderiv_eq_zero_of_totalDegree_eq_zero {f : MvPolynomial σ R}
    (hf : f.totalDegree = 0) (j : σ) : pderiv j f = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp hf]
  exact pderiv_C

private lemma totalDegree_mkDerivation_le [Fintype σ] {χ : σ → MvPolynomial σ R}
    {f : MvPolynomial σ R} {d₁ d₂ : ℕ} (hχ : vecFieldDegree χ ≤ d₁) (hf : f.totalDegree ≤ d₂) :
    (mkDerivation R χ f).totalDegree ≤ d₁ + d₂ - 1 := by
  rw [mkDerivation_apply_eq_sum_pderiv]
  rcases Nat.eq_zero_or_pos f.totalDegree with hf0 | hf_pos
  · have hzero : (∑ j : σ, χ j * pderiv j f) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pderiv_eq_zero_of_totalDegree_eq_zero hf0 j, mul_zero]
    rw [hzero, totalDegree_zero]
    exact Nat.zero_le _
  · refine totalDegree_finsetSum_le fun j _ ↦ ?_
    have hj : (χ j).totalDegree ≤ d₁ := (vecFieldDegree_le_iff.mp hχ) j
    have hp : (pderiv j f).totalDegree ≤ d₂ - 1 := by
      have := totalDegree_pderiv_le j f
      omega
    have hd₂ : 1 ≤ d₂ := lt_of_lt_of_le hf_pos hf
    have hsum : d₁ + (d₂ - 1) = d₁ + d₂ - 1 := by omega
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hj hp).trans_eq hsum)

/-- If `vecFieldDegree χ₁ ≤ d₁` and `vecFieldDegree χ₂ ≤ d₂` with `1 ≤ d₁ + d₂`, then
`vecFieldDegree (polyLieBracket χ₁ χ₂) ≤ d₁ + d₂ - 1`. -/
theorem vecFieldDegree_polyLieBracket_le [Fintype σ] {χ₁ χ₂ : σ → MvPolynomial σ R} {d₁ d₂ : ℕ}
    (h₁ : vecFieldDegree χ₁ ≤ d₁) (h₂ : vecFieldDegree χ₂ ≤ d₂) (hd : 1 ≤ d₁ + d₂) :
    vecFieldDegree (polyLieBracket χ₁ χ₂) ≤ d₁ + d₂ - 1 := by
  rw [vecFieldDegree_le_iff]
  intro i
  rw [polyLieBracket_apply]
  rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂
  · have hd₁ : 1 ≤ d₁ := by omega
    have hχ₂0 : (χ₂ i).totalDegree = 0 := Nat.eq_zero_of_le_zero ((vecFieldDegree_le_iff.mp h₂) i)
    have h1 : mkDerivation R χ₁ (χ₂ i) = 0 := by
      rw [mkDerivation_apply_eq_sum_pderiv]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pderiv_eq_zero_of_totalDegree_eq_zero hχ₂0 j, mul_zero]
    rw [h1, zero_sub, totalDegree_neg]
    have hb := totalDegree_mkDerivation_le h₂ ((vecFieldDegree_le_iff.mp h₁) i)
    omega
  · have ha : (mkDerivation R χ₁ (χ₂ i)).totalDegree ≤ d₁ + (d₂ - 1) := by
      have := totalDegree_mkDerivation_le h₁ ((vecFieldDegree_le_iff.mp h₂) i)
      omega
    have hb : (mkDerivation R χ₂ (χ₁ i)).totalDegree ≤ d₁ + (d₂ - 1) := by
      have := totalDegree_mkDerivation_le h₂ ((vecFieldDegree_le_iff.mp h₁) i)
      omega
    have hsum : d₁ + (d₂ - 1) = d₁ + d₂ - 1 := (Nat.add_sub_assoc hd₂ d₁).symm
    rw [← hsum]
    exact (totalDegree_sub _ _).trans (max_le ha hb)

end PolyLieBracket

/-! ### 3. Kolmogorov Vector Fields and Closure Properties -/

section KolmogorovField

variable {R : Type*} [CommRing R] {σ : Type*}

/-- A polynomial vector field `χ : σ → MvPolynomial σ R` is a Kolmogorov vector field if every
coordinate component `χ i` is a multiple `X i * P` of its own coordinate variable `X i`. -/
def IsKolmogorovField (χ : σ → MvPolynomial σ R) : Prop :=
  ∀ i : σ, ∃ P : MvPolynomial σ R, χ i = X i * P

@[grind =]
theorem isKolmogorovField_iff {χ : σ → MvPolynomial σ R} :
    IsKolmogorovField χ ↔ ∀ i : σ, ∃ P : MvPolynomial σ R, χ i = X i * P := by
  rfl

/-- Equivalently, `χ` is a Kolmogorov vector field if and only if `X i ∣ χ i` for each `i`. -/
theorem isKolmogorovField_iff_dvd {χ : σ → MvPolynomial σ R} :
    IsKolmogorovField χ ↔ ∀ i : σ, X i ∣ χ i := by
  rfl

namespace IsKolmogorovField

/-- The zero polynomial vector field is a Kolmogorov vector field. -/
@[simp]
theorem zero : IsKolmogorovField (0 : σ → MvPolynomial σ R) :=
  fun i ↦ ⟨0, by simp⟩

/-- Kolmogorov vector fields are closed under addition. -/
theorem add {χ₁ χ₂ : σ → MvPolynomial σ R} (h₁ : IsKolmogorovField χ₁)
    (h₂ : IsKolmogorovField χ₂) : IsKolmogorovField (χ₁ + χ₂) := by
  intro i
  obtain ⟨P₁, hP₁⟩ := h₁ i
  obtain ⟨P₂, hP₂⟩ := h₂ i
  exact ⟨P₁ + P₂, by simp [Pi.add_apply, hP₁, hP₂, mul_add]⟩

/-- Kolmogorov vector fields are closed under negation. -/
theorem neg {χ : σ → MvPolynomial σ R} (h : IsKolmogorovField χ) :
    IsKolmogorovField (-χ) := by
  intro i
  obtain ⟨P, hP⟩ := h i
  exact ⟨-P, by simp [Pi.neg_apply, hP]⟩

/-- Kolmogorov vector fields are closed under subtraction. -/
theorem sub {χ₁ χ₂ : σ → MvPolynomial σ R} (h₁ : IsKolmogorovField χ₁)
    (h₂ : IsKolmogorovField χ₂) : IsKolmogorovField (χ₁ - χ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Kolmogorov vector fields are closed under `R`-scalar multiplication. -/
theorem smul {χ : σ → MvPolynomial σ R} (c : R) (h : IsKolmogorovField χ) :
    IsKolmogorovField (c • χ) := by
  intro i
  obtain ⟨P, hP⟩ := h i
  refine ⟨c • P, ?_⟩
  rw [Pi.smul_apply, hP, ← C_mul', ← C_mul']
  ring

/-- Kolmogorov vector fields are closed under left multiplication by any polynomial `g`. -/
theorem mul_left {χ : σ → MvPolynomial σ R} (g : MvPolynomial σ R) (h : IsKolmogorovField χ) :
    IsKolmogorovField (fun i ↦ g * χ i) := by
  intro i
  obtain ⟨P, hP⟩ := h i
  refine ⟨g * P, ?_⟩
  dsimp only
  rw [hP]
  ring

/-- Kolmogorov vector fields form a Lie subalgebra under `polyLieBracket`. -/
theorem polyLieBracket {χ₁ χ₂ : σ → MvPolynomial σ R} (h₁ : IsKolmogorovField χ₁)
    (h₂ : IsKolmogorovField χ₂) :
    IsKolmogorovField (PaperLib.MvPolynomial.polyLieBracket χ₁ χ₂) := by
  intro i
  obtain ⟨P₁, hP₁⟩ := h₁ i
  obtain ⟨P₂, hP₂⟩ := h₂ i
  refine ⟨mkDerivation R χ₁ P₂ - mkDerivation R χ₂ P₁, ?_⟩
  rw [polyLieBracket_apply]
  have h12 : mkDerivation R χ₁ (χ₂ i) = X i * (P₁ * P₂ + mkDerivation R χ₁ P₂) := by
    rw [hP₂, Derivation.leibniz, mkDerivation_X, smul_eq_mul, smul_eq_mul, hP₁]
    ring
  have h21 : mkDerivation R χ₂ (χ₁ i) = X i * (P₂ * P₁ + mkDerivation R χ₂ P₁) := by
    rw [hP₁, Derivation.leibniz, mkDerivation_X, smul_eq_mul, smul_eq_mul, hP₂]
    ring
  rw [h12, h21]
  ring

end IsKolmogorovField

end KolmogorovField

/-! ### 4. Cofactors and Invariant Algebraic Hypersurfaces -/

section Cofactor

variable {R : Type*} [CommRing R] {σ : Type*}

/-- `HasCofactor χ f K` asserts that `K` is a cofactor of `f` with respect to the polynomial vector
field `χ`, i.e., `mkDerivation R χ f = K * f`. -/
def HasCofactor (χ : σ → MvPolynomial σ R) (f K : MvPolynomial σ R) : Prop :=
  mkDerivation R χ f = K * f

@[grind =]
theorem hasCofactor_iff {χ : σ → MvPolynomial σ R} {f K : MvPolynomial σ R} :
    HasCofactor χ f K ↔ mkDerivation R χ f = K * f := by
  rfl

namespace HasCofactor

/-- The zero polynomial admits any polynomial `K` as a cofactor. -/
@[simp]
theorem zero_right (χ : σ → MvPolynomial σ R) (K : MvPolynomial σ R) :
    HasCofactor χ 0 K := by
  simp [hasCofactor_iff]

/-- The unit polynomial `1` has cofactor `0`. -/
@[simp]
theorem one_right (χ : σ → MvPolynomial σ R) :
    HasCofactor χ 1 0 := by
  simp [hasCofactor_iff]

/-- Every constant polynomial `C c` has cofactor `0`. -/
@[simp]
theorem C_right (χ : σ → MvPolynomial σ R) (c : R) :
    HasCofactor χ (C c) 0 := by
  simp [hasCofactor_iff]

/-- The product of two polynomials with cofactors `K₁` and `K₂` has cofactor `K₁ + K₂`. -/
theorem mul {χ : σ → MvPolynomial σ R} {f₁ f₂ K₁ K₂ : MvPolynomial σ R}
    (h₁ : HasCofactor χ f₁ K₁) (h₂ : HasCofactor χ f₂ K₂) :
    HasCofactor χ (f₁ * f₂) (K₁ + K₂) := by
  rw [hasCofactor_iff] at h₁ h₂ ⊢
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
  ring

/-- The `m`-th power `f ^ m` of a polynomial with cofactor `K` has cofactor `m * K`. -/
theorem pow {χ : σ → MvPolynomial σ R} {f K : MvPolynomial σ R}
    (h : HasCofactor χ f K) (m : ℕ) :
    HasCofactor χ (f ^ m) ((m : MvPolynomial σ R) * K) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ih.mul h

/-- If `f` has a cofactor with respect to `χ`, then `f` divides every positive iterate
`(mkDerivation R χ)^[m] f` (`1 ≤ m`). -/
theorem dvd_iterate_mkDerivation {χ : σ → MvPolynomial σ R} {f K : MvPolynomial σ R}
    (h : HasCofactor χ f K) {m : ℕ} (hm : 1 ≤ m) :
    f ∣ ((mkDerivation R χ)^[m] f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    rw [Nat.add_zero, Function.iterate_one, hasCofactor_iff.mp h]
    exact dvd_mul_left f K
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih (Nat.le_add_right 1 k)
    have hstep :
        (mkDerivation R χ)^[1 + (k + 1)] f =
          mkDerivation R χ ((mkDerivation R χ)^[1 + k] f) := by
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [hstep, hQ, mul_comm f Q, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hasCofactor_iff.mp h]
    exact ⟨mkDerivation R χ Q + Q * K, by ring⟩

/-- Over an integral domain `R`, the cofactor of a nonzero polynomial `f` is unique. -/
theorem eq_of_ne_zero [IsDomain R] {χ : σ → MvPolynomial σ R} {f K₁ K₂ : MvPolynomial σ R}
    (hf : f ≠ 0) (h₁ : HasCofactor χ f K₁) (h₂ : HasCofactor χ f K₂) :
    K₁ = K₂ := by
  rw [hasCofactor_iff] at h₁ h₂
  have heq : K₁ * f = K₂ * f := h₁.symm.trans h₂
  exact mul_right_cancel₀ hf heq

/-- If `f` has cofactor `K₁` under `χ₁` and cofactor `K₂` under `χ₂`, then `f` has cofactor
`D_{χ₁}(K₂) - D_{χ₂}(K₁)` under `polyLieBracket χ₁ χ₂`. -/
theorem polyLieBracket {χ₁ χ₂ : σ → MvPolynomial σ R} {f K₁ K₂ : MvPolynomial σ R}
    (h₁ : HasCofactor χ₁ f K₁) (h₂ : HasCofactor χ₂ f K₂) :
    HasCofactor (PaperLib.MvPolynomial.polyLieBracket χ₁ χ₂) f
      (mkDerivation R χ₁ K₂ - mkDerivation R χ₂ K₁) := by
  rw [hasCofactor_iff] at h₁ h₂ ⊢
  rw [mkDerivation_polyLieBracket, Derivation.commutator_apply, h₂, h₁,
    Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
  ring

end HasCofactor

/-- A polynomial `f` defines an invariant algebraic hypersurface for `χ` if `1 ≤ f.totalDegree` and
`f` admits a cofactor with respect to `χ`. -/
def IsInvariantAlgHypersurface (χ : σ → MvPolynomial σ R) (f : MvPolynomial σ R) : Prop :=
  1 ≤ f.totalDegree ∧ ∃ K : MvPolynomial σ R, HasCofactor χ f K

@[grind =]
theorem isInvariantAlgHypersurface_iff {χ : σ → MvPolynomial σ R} {f : MvPolynomial σ R} :
    IsInvariantAlgHypersurface χ f ↔
      1 ≤ f.totalDegree ∧ ∃ K : MvPolynomial σ R, HasCofactor χ f K := by
  rfl

namespace IsInvariantAlgHypersurface

/-- Every polynomial defining an invariant algebraic hypersurface is nonzero. -/
theorem ne_zero {χ : σ → MvPolynomial σ R} {f : MvPolynomial σ R}
    (hf : IsInvariantAlgHypersurface χ f) : f ≠ 0 := by
  rintro rfl
  have hdeg := hf.1
  simp at hdeg

/-- A common invariant algebraic hypersurface for `χ₁` and `χ₂` is also an invariant algebraic
hypersurface for `polyLieBracket χ₁ χ₂`. -/
theorem polyLieBracket {χ₁ χ₂ : σ → MvPolynomial σ R} {f : MvPolynomial σ R}
    (h₁ : IsInvariantAlgHypersurface χ₁ f) (h₂ : IsInvariantAlgHypersurface χ₂ f) :
    IsInvariantAlgHypersurface (PaperLib.MvPolynomial.polyLieBracket χ₁ χ₂) f := by
  obtain ⟨hdeg, K₁, hK₁⟩ := h₁
  obtain ⟨_, K₂, hK₂⟩ := h₂
  exact ⟨hdeg, _, hK₁.polyLieBracket hK₂⟩

end IsInvariantAlgHypersurface

/-- Every coordinate generator `X i` admits a cofactor with respect to a Kolmogorov vector field. -/
theorem IsKolmogorovField.hasCofactor_X {χ : σ → MvPolynomial σ R} (hχ : IsKolmogorovField χ)
    (i : σ) : ∃ P : MvPolynomial σ R, HasCofactor χ (X i) P := by
  obtain ⟨P, hP⟩ := hχ i
  refine ⟨P, ?_⟩
  rw [hasCofactor_iff, mkDerivation_X, hP, mul_comm]

/-- Over a nontrivial commutative ring, every coordinate hyperplane `X i` is an invariant algebraic
hypersurface for any Kolmogorov vector field. -/
theorem IsKolmogorovField.isInvariantAlgHypersurface_X [Nontrivial R] {χ : σ → MvPolynomial σ R}
    (hχ : IsKolmogorovField χ) (i : σ) :
    IsInvariantAlgHypersurface χ (X i) := by
  refine ⟨?_, hχ.hasCofactor_X i⟩
  rw [totalDegree_X]

end Cofactor

/-! ### 5. Extactic Matrices, Extactic Polynomials, and the Extactic Divisibility Theorem -/

section ExtacticCommRing

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The $m \times m$ Christopher–Llibre–Pereira extactic matrix of an $m$-tuple `v` of polynomials
along a polynomial vector field `χ`, with `(i, j)`-entry `(mkDerivation R χ)^[i.1] (v j)`. -/
noncomputable def extacticMatrix (χ : σ → MvPolynomial σ R) {m : ℕ}
    (v : Fin m → MvPolynomial σ R) : Matrix (Fin m) (Fin m) (MvPolynomial σ R) :=
  Matrix.of fun i j ↦ (mkDerivation R χ)^[i.val] (v j)

theorem extacticMatrix_def (χ : σ → MvPolynomial σ R) {m : ℕ}
    (v : Fin m → MvPolynomial σ R) :
    extacticMatrix χ v = Matrix.of fun i j ↦ (mkDerivation R χ)^[i.val] (v j) := by
  rfl

@[simp, grind =]
theorem extacticMatrix_apply (χ : σ → MvPolynomial σ R) {m : ℕ}
    (v : Fin m → MvPolynomial σ R) (i j : Fin m) :
    extacticMatrix χ v i j = (mkDerivation R χ)^[i.val] (v j) := by
  rfl

/-- The Christopher–Llibre–Pereira extactic polynomial (Wronskian determinant) of an $m$-tuple `v`
with respect to a polynomial vector field `χ`. -/
noncomputable def extacticPoly (χ : σ → MvPolynomial σ R) {m : ℕ}
    (v : Fin m → MvPolynomial σ R) : MvPolynomial σ R :=
  (extacticMatrix χ v).det

theorem extacticPoly_def (χ : σ → MvPolynomial σ R) {m : ℕ}
    (v : Fin m → MvPolynomial σ R) :
    extacticPoly χ v = (extacticMatrix χ v).det := by
  rfl

@[simp, grind =]
theorem extacticPoly_fin_zero (χ : σ → MvPolynomial σ R) (v : Fin 0 → MvPolynomial σ R) :
    extacticPoly χ v = 1 := by
  simp [extacticPoly_def]

/-- For a $1$-tuple `v : Fin 1 → MvPolynomial σ R`, the extactic polynomial equals `v 0`. -/
@[simp, grind =]
theorem extacticPoly_fin_one (χ : σ → MvPolynomial σ R) (v : Fin 1 → MvPolynomial σ R) :
    extacticPoly χ v = v 0 := by
  simp [extacticPoly_def]

/-- For a $2$-tuple `v : Fin 2 → MvPolynomial σ R`, the extactic polynomial is the Wronskian
`v 0 * D_χ(v 1) - v 1 * D_χ(v 0)`. -/
@[simp, grind =]
theorem extacticPoly_fin_two (χ : σ → MvPolynomial σ R) (v : Fin 2 → MvPolynomial σ R) :
    extacticPoly χ v = v 0 * mkDerivation R χ (v 1) - v 1 * mkDerivation R χ (v 0) := by
  simp [extacticPoly_def, Matrix.det_fin_two]

private lemma iterate_mkDerivation_sum_C_mul {ι : Type*} (χ : σ → MvPolynomial σ R) (n : ℕ)
    (s : Finset ι) (c : ι → R) (v : ι → MvPolynomial σ R) :
    (mkDerivation R χ)^[n] (∑ k ∈ s, C (c k) * v k) =
      ∑ k ∈ s, C (c k) * ((mkDerivation R χ)^[n] (v k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [C_mul', Derivation.map_smul, C_mul', Function.iterate_succ_apply']

/-- Linear basis-change covariance of the extactic polynomial: transforming `v` by an $m \times m$
scalar matrix `A` multiplies `extacticPoly χ v` by `C A.det`. -/
theorem extacticPoly_basisChange (χ : σ → MvPolynomial σ R) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (v : Fin m → MvPolynomial σ R) :
    extacticPoly χ (fun j ↦ ∑ k : Fin m, C (A j k) * v k) = C A.det * extacticPoly χ v := by
  let C' : R →+* MvPolynomial σ R := C
  have hmat :
      extacticMatrix χ (fun j ↦ ∑ k : Fin m, C (A j k) * v k) =
        extacticMatrix χ v * C'.mapMatrix A.transpose := by
    refine Matrix.ext fun i j ↦ ?_
    rw [extacticMatrix_apply, iterate_mkDerivation_sum_C_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [C', extacticMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.transpose_apply]
    ring
  rw [extacticPoly_def, hmat, Matrix.det_mul, ← RingHom.map_det C' A.transpose,
    Matrix.det_transpose, mul_comm, ← extacticPoly_def]

end ExtacticCommRing

section ExtacticField

variable {K : Type*} [Field K] {σ : Type*}

/-- **Extactic Divisibility Theorem** (Christopher–Llibre–Pereira): over a field `K`, if `b` is a
finite `K`-basis of a subspace `W ⊆ MvPolynomial σ K` and `0 ≠ f ∈ W` has a cofactor with respect
to `χ`, then `f` divides `extacticPoly χ (fun j ↦ (b j : MvPolynomial σ K))`. -/
theorem dvd_extacticPoly_of_hasCofactor (χ : σ → MvPolynomial σ K)
    {W : Submodule K (MvPolynomial σ K)} {m : ℕ} (b : Module.Basis (Fin m) K W)
    {f g : MvPolynomial σ K} (hfW : f ∈ W) (hf0 : f ≠ 0) (hcof : HasCofactor χ f g) :
    f ∣ extacticPoly χ (fun j ↦ (b j : MvPolynomial σ K)) := by
  let fW : W := ⟨f, hfW⟩
  have hf_sum : f = ∑ k : Fin m, C (b.repr fW k) * (b k : MvPolynomial σ K) := by
    have hsub := congr_arg Subtype.val (b.sum_repr fW)
    rw [Submodule.coe_sum] at hsub
    simp only [Submodule.coe_smul_of_tower, ← C_mul'] at hsub
    exact hsub.symm
  have hex : ∃ j₀ : Fin m, b.repr fW j₀ ≠ 0 := by
    by_contra! hall
    apply hf0
    rw [hf_sum]
    simp [hall]
  obtain ⟨j₀, hj₀⟩ := hex
  let M := extacticMatrix χ (fun j ↦ (b j : MvPolynomial σ K))
  let c : Fin m → MvPolynomial σ K := fun k ↦ C (b.repr fW k)
  have hcol_eq : (fun i : Fin m ↦ ∑ k : Fin m, c k • M i k) =
      fun i : Fin m ↦ (mkDerivation K χ)^[i.val] f := by
    funext i
    simp only [c, M, extacticMatrix_apply, smul_eq_mul]
    rw [hf_sum, iterate_mkDerivation_sum_C_mul]
  have hdet_sum :
      (M.updateCol j₀ (fun i : Fin m ↦ (mkDerivation K χ)^[i.val] f)).det =
        C (b.repr fW j₀) * M.det := by
    have hdet := Matrix.det_updateCol_sum M j₀ c
    rw [hcol_eq] at hdet
    simpa [c, smul_eq_mul] using hdet
  have hdvd_i : ∀ i : Fin m, f ∣ (mkDerivation K χ)^[i.val] f := by
    intro i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [hi0, Function.iterate_zero_apply]
    · exact hcof.dvd_iterate_mkDerivation hipos
  choose q hq using hdvd_i
  have hcol_smul : (fun i : Fin m ↦ (mkDerivation K χ)^[i.val] f) = f • q := by
    funext i
    simp [hq i]
  rw [hcol_smul, Matrix.det_updateCol_smul] at hdet_sum
  have hC_ne : C (b.repr fW j₀) ≠ (0 : MvPolynomial σ K) := by
    simpa using hj₀
  refine ⟨C (b.repr fW j₀)⁻¹ * (M.updateCol j₀ q).det, ?_⟩
  rw [extacticPoly_def]
  apply mul_left_cancel₀ hC_ne
  have hinv : C (b.repr fW j₀) * C (b.repr fW j₀)⁻¹ = (1 : MvPolynomial σ K) := by
    rw [← map_mul, mul_inv_cancel₀ hj₀, map_one]
  calc
    C (b.repr fW j₀) * M.det
      = f * (M.updateCol j₀ q).det := hdet_sum.symm
    _ = (C (b.repr fW j₀) * C (b.repr fW j₀)⁻¹) * (f * (M.updateCol j₀ q).det) := by
        rw [hinv, one_mul]
    _ = C (b.repr fW j₀) * (f * (C (b.repr fW j₀)⁻¹ * (M.updateCol j₀ q).det)) := by ring

end ExtacticField

/-! ### 6. Binary Coprime, Two-Variable Linear, and Three-Variable Koszul Syzygies -/

section CoprimeSyzygy

/-- Over an integral domain `R` that is a `DecompositionMonoid` (such as any UFD or GCD domain), if
`u` and `v` are relatively prime (`IsRelPrime u v`) and `Q₀ * u + Q₁ * v = 0`, then there exists
`A : R` such that `Q₀ = A * v` and `Q₁ = -A * u`. -/
theorem exists_eq_mul_of_mul_add_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [DecompositionMonoid R] {u v Q₀ Q₁ : R} (hrel : IsRelPrime u v)
    (hsyz : Q₀ * u + Q₁ * v = 0) :
    ∃ A : R, Q₀ = A * v ∧ Q₁ = -A * u := by
  by_cases hv : v = 0
  · subst hv
    have hu_unit : IsUnit u := isRelPrime_zero_right.mp hrel
    obtain ⟨u', rfl⟩ := hu_unit
    have hQ₀ : Q₀ = 0 := by
      have h0 : Q₀ * (u' : R) = 0 := by simpa using hsyz
      exact (mul_eq_zero.mp h0).resolve_right u'.ne_zero
    refine ⟨-Q₁ * ↑u'⁻¹, ?_, ?_⟩
    · simp [hQ₀]
    · simp [mul_assoc]
  · have hdvd_prod : v ∣ Q₀ * u := by
      refine ⟨-Q₁, ?_⟩
      linear_combination hsyz
    obtain ⟨A, hA⟩ := hrel.symm.dvd_of_dvd_mul_right hdvd_prod
    refine ⟨A, ?_, ?_⟩
    · rw [hA, mul_comm]
    · have hcancel : (A * u + Q₁) * v = 0 := by
        linear_combination hsyz - u * hA
      have hAu : A * u + Q₁ = 0 := (mul_eq_zero.mp hcancel).resolve_right hv
      linear_combination hAu

end CoprimeSyzygy

section HomogeneousDivisibility

variable {R : Type*} [CommRing R] {σ : Type*}

private lemma homogeneousComponent_mul_of_isHomogeneous_right (B v : MvPolynomial σ R) {k dv : ℕ}
    (hv : v.IsHomogeneous dv) :
    homogeneousComponent (k + dv) (B * v) = homogeneousComponent k B * v := by
  conv_lhs => rw [← sum_homogeneousComponent B]
  rw [Finset.sum_mul, map_sum]
  have hsum :
      ∑ i ∈ Finset.range (B.totalDegree + 1),
          homogeneousComponent (k + dv) (homogeneousComponent i B * v) =
        homogeneousComponent (k + dv) (homogeneousComponent k B * v) := by
    by_cases hk : k ∈ Finset.range (B.totalDegree + 1)
    · refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk' ↦ absurd hk hk')
      have hmem : homogeneousComponent i B * v ∈ homogeneousSubmodule σ R (i + dv) :=
        (homogeneousComponent_isHomogeneous i B).mul hv
      rw [homogeneousComponent_of_mem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    · have hk_gt : B.totalDegree < k := by
        rw [Finset.mem_range, not_lt] at hk
        omega
      rw [homogeneousComponent_eq_zero k B hk_gt, zero_mul, map_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hmem : homogeneousComponent i B * v ∈ homogeneousSubmodule σ R (i + dv) :=
        (homogeneousComponent_isHomogeneous i B).mul hv
      rw [homogeneousComponent_of_mem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  rw [hsum]
  exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous k B).mul hv)

/-- If a homogeneous polynomial `L` of degree `d` divides `E`, then every homogeneous component of
`E` of degree `k < d` vanishes. -/
theorem homogeneousComponent_eq_zero_of_isHomogeneous_dvd {L E : MvPolynomial σ R} {d k : ℕ}
    (hL : L.IsHomogeneous d) (hdvd : L ∣ E) (hk : k < d) :
    homogeneousComponent k E = 0 := by
  obtain ⟨B, rfl⟩ := hdvd
  rw [← sum_homogeneousComponent B, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hm : (L * homogeneousComponent i B).IsHomogeneous (d + i) :=
    hL.mul (homogeneousComponent_isHomogeneous i B)
  rw [homogeneousComponent_of_mem hm, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- If a homogeneous polynomial `L` of degree `d` divides `E` and `d ≤ k`, then the degree-`k`
homogeneous component of `E` factors as `L * Q` for a homogeneous polynomial `Q` of degree
`k - d`. -/
theorem exists_isHomogeneous_of_isHomogeneous_dvd {L E : MvPolynomial σ R} {d k : ℕ}
    (hL : L.IsHomogeneous d) (hdvd : L ∣ E) (hdk : d ≤ k) :
    ∃ Q : MvPolynomial σ R, Q.IsHomogeneous (k - d) ∧ homogeneousComponent k E = L * Q := by
  obtain ⟨B, rfl⟩ := hdvd
  refine ⟨homogeneousComponent (k - d) B, homogeneousComponent_isHomogeneous (k - d) B, ?_⟩
  have h := homogeneousComponent_mul_of_isHomogeneous_right B L (k := k - d) hL
  rw [Nat.sub_add_cancel hdk] at h
  rw [mul_comm L B, h, mul_comm]

/-- If a homogeneous polynomial `L` of degree `d` divides `E`, then `L` divides
`homogeneousComponent k E` for every `k : ℕ`. -/
theorem dvd_homogeneousComponent_of_isHomogeneous {L E : MvPolynomial σ R} {d : ℕ}
    (hL : L.IsHomogeneous d) (hdvd : L ∣ E) (k : ℕ) :
    L ∣ homogeneousComponent k E := by
  rcases lt_or_ge k d with hkd | hdk
  · rw [homogeneousComponent_eq_zero_of_isHomogeneous_dvd hL hdvd hkd]
    exact dvd_zero L
  · obtain ⟨Q, _, hQ⟩ := exists_isHomogeneous_of_isHomogeneous_dvd hL hdvd hdk
    exact ⟨Q, hQ⟩

end HomogeneousDivisibility

section HomogeneousCoprimeSyzygy

/-- Homogeneous polynomial refinement of `exists_eq_mul_of_mul_add_mul_eq_zero` over any UFD `R`
(including any field `K`): if relatively prime homogeneous polynomials `u, v` of degrees `d_u, d_v`
satisfy `Q₀ * u + Q₁ * v = 0` for homogeneous polynomials `Q₀, Q₁` of degrees `n₀, n₁` with
`n₀ + d_u = n₁ + d_v`, then there exists `A` homogeneous of degree `n₀ - d_v` with `Q₀ = A * v`
and `Q₁ = -A * u`. -/
theorem exists_isHomogeneous_eq_mul_of_mul_add_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {σ : Type*} {u v Q₀ Q₁ : MvPolynomial σ R}
    {d_u d_v n₀ n₁ : ℕ} (hrel : IsRelPrime u v) (hu : u.IsHomogeneous d_u)
    (hv : v.IsHomogeneous d_v) (hQ₀ : Q₀.IsHomogeneous n₀) (hQ₁ : Q₁.IsHomogeneous n₁)
    (hdeg : n₀ + d_u = n₁ + d_v) (hsyz : Q₀ * u + Q₁ * v = 0) :
    ∃ A : MvPolynomial σ R, A.IsHomogeneous (n₀ - d_v) ∧ Q₀ = A * v ∧ Q₁ = -A * u := by
  obtain ⟨B, hB₀, hB₁⟩ := exists_eq_mul_of_mul_add_mul_eq_zero hrel hsyz
  by_cases hB : B = 0
  · subst hB
    refine ⟨0, isHomogeneous_zero σ R (n₀ - d_v), ?_, ?_⟩ <;> simp [hB₀, hB₁]
  · have hle : d_v ≤ n₀ := by
      by_cases hv0 : v = 0
      · subst hv0
        have hu_unit : IsUnit u := isRelPrime_zero_right.mp hrel
        obtain ⟨u', rfl⟩ := hu_unit
        have hdu : d_u = 0 := by
          have h1 : ((u' : MvPolynomial σ R) * ↑u'⁻¹) = 1 := Units.mul_inv u'
          have hne : (1 : MvPolynomial σ R) ≠ 0 := one_ne_zero
          rw [← sum_homogeneousComponent (↑u'⁻¹ : MvPolynomial σ R), Finset.mul_sum] at h1
          have hcomp := congr_arg (homogeneousComponent 0) h1
          rw [map_sum, homogeneousComponent_eq_self (isHomogeneous_one σ R)] at hcomp
          by_contra hdu0
          have hsum0 :
              ∑ i ∈ Finset.range ((↑u'⁻¹ : MvPolynomial σ R).totalDegree + 1),
                  homogeneousComponent 0 ((u' : MvPolynomial σ R) * homogeneousComponent i ↑u'⁻¹) =
                0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hm : ((u' : MvPolynomial σ R) * homogeneousComponent i ↑u'⁻¹).IsHomogeneous
                (d_u + i) := hu.mul (homogeneousComponent_isHomogeneous i _)
            rw [homogeneousComponent_of_mem hm,
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          rw [hsum0] at hcomp
          exact hne hcomp.symm
        omega
      · have hQ₀_ne : Q₀ ≠ 0 := by
          rw [hB₀]
          exact mul_ne_zero hB hv0
        by_contra hlt
        have hcomp := congr_arg (homogeneousComponent n₀) hB₀
        rw [homogeneousComponent_eq_self hQ₀, ← sum_homogeneousComponent B,
          Finset.sum_mul, map_sum] at hcomp
        have hsum0 :
            ∑ i ∈ Finset.range (B.totalDegree + 1),
                homogeneousComponent n₀ (homogeneousComponent i B * v) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hm : (homogeneousComponent i B * v).IsHomogeneous (i + d_v) :=
            (homogeneousComponent_isHomogeneous i B).mul hv
          rw [homogeneousComponent_of_mem hm,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        rw [hsum0] at hcomp
        exact hQ₀_ne hcomp
    refine ⟨homogeneousComponent (n₀ - d_v) B, homogeneousComponent_isHomogeneous _ B, ?_, ?_⟩
    · have h0 := congr_arg (homogeneousComponent n₀) hB₀
      have hn₀ : n₀ - d_v + d_v = n₀ := Nat.sub_add_cancel hle
      rw [homogeneousComponent_eq_self hQ₀, ← hn₀,
        homogeneousComponent_mul_of_isHomogeneous_right B v hv] at h0
      exact h0
    · have h1 := congr_arg (homogeneousComponent n₁) hB₁
      have hn₁ : n₀ - d_v + d_u = n₁ := by omega
      rw [homogeneousComponent_eq_self hQ₁, neg_mul, map_neg, ← hn₁,
        homogeneousComponent_mul_of_isHomogeneous_right B u hu, ← neg_mul] at h1
      exact h1

end HomogeneousCoprimeSyzygy

section LinearSyzygy

variable {R : Type*} [CommRing R]

private lemma coeff_X_mul_eq_zero_of_apply_eq_zero {σ : Type*} (j : σ) (P : MvPolynomial σ R)
    {s : σ →₀ ℕ} (hs : s j = 0) : (X j * P).coeff s = 0 := by
  classical
  rw [X, coeff_monomial_mul']
  have hnot : ¬ Finsupp.single j 1 ≤ s := by
    rw [Finsupp.single_le_iff]
    omega
  simp [hnot]

/-- Two-variable linear syzygy splitting over an arbitrary commutative ring `R`: for distinct
variables `i ≠ j` in `σ`, if `Q₀ * X i + Q₁ * X j = 0`, then there exists `A : MvPolynomial σ R`
such that `Q₀ = A * X j` and `Q₁ = -A * X i`. -/
theorem exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero {σ : Type*} {i j : σ} (hij : i ≠ j)
    {Q₀ Q₁ : MvPolynomial σ R} (hsyz : Q₀ * X i + Q₁ * X j = 0) :
    ∃ A : MvPolynomial σ R, Q₀ = A * X j ∧ Q₁ = -A * X i := by
  let A := Q₀.divMonomial (Finsupp.single j 1)
  have hmod : Q₀.modMonomial (Finsupp.single j 1) = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases hle : Finsupp.single j 1 ≤ m
    · exact coeff_modMonomial_of_le Q₀ hle
    · rw [coeff_modMonomial_of_not_le Q₀ hle]
      have hmj : m j = 0 := by
        rw [Finsupp.single_le_iff] at hle
        omega
      have h_eq : (Q₀ * X i + X j * Q₁).coeff (m + Finsupp.single i 1) = 0 := by
        have hcomm : Q₀ * X i + X j * Q₁ = 0 := by linear_combination hsyz
        rw [hcomm, AddMonoidAlgebra.coeff_zero, zero_apply]
      have h_second : (X j * Q₁).coeff (m + Finsupp.single i 1) = 0 := by
        apply coeff_X_mul_eq_zero_of_apply_eq_zero
        classical
        simp [hmj, hij]
      rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_mul_X, h_second, add_zero] at h_eq
      exact h_eq
  have hQ₀_eq : Q₀ = A * X j := by
    have hdiv := Q₀.divMonomial_add_modMonomial_single j
    rw [hmod, add_zero, mul_comm] at hdiv
    exact hdiv.symm
  have hQ₁_eq : Q₁ = -A * X i := by
    have hmul : X j * (A * X i + Q₁) = 0 := by
      calc
        X j * (A * X i + Q₁) = A * X j * X i + Q₁ * X j := by ring
        _ = Q₀ * X i + Q₁ * X j := by rw [← hQ₀_eq]
        _ = 0 := hsyz
    have hcancel := congr_arg (fun p ↦ p.divMonomial (Finsupp.single j 1)) hmul
    rw [X_mul_divMonomial, zero_divMonomial] at hcancel
    linear_combination hcancel
  exact ⟨A, hQ₀_eq, hQ₁_eq⟩

/-- Homogeneous refinement of `exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero` over an arbitrary
commutative ring `R`: if `Q₀, Q₁` are homogeneous of degree `d + 1` and `Q₀ * X i + Q₁ * X j = 0`
(`i ≠ j`), then there exists `A` homogeneous of degree `d` with `Q₀ = A * X j` and
`Q₁ = -A * X i`. -/
theorem exists_isHomogeneous_eq_mul_X_of_mul_X_add_mul_X_eq_zero {σ : Type*} {i j : σ}
    (hij : i ≠ j) {Q₀ Q₁ : MvPolynomial σ R} {d : ℕ}
    (hQ₀ : Q₀.IsHomogeneous (d + 1)) (hQ₁ : Q₁.IsHomogeneous (d + 1))
    (hsyz : Q₀ * X i + Q₁ * X j = 0) :
    ∃ A : MvPolynomial σ R, A.IsHomogeneous d ∧ Q₀ = A * X j ∧ Q₁ = -A * X i := by
  obtain ⟨B, hB₀, hB₁⟩ := exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero hij hsyz
  refine ⟨homogeneousComponent d B, homogeneousComponent_isHomogeneous d B, ?_, ?_⟩
  · have h0 := congr_arg (homogeneousComponent (d + 1)) hB₀
    rw [homogeneousComponent_eq_self hQ₀,
      homogeneousComponent_mul_of_isHomogeneous_right B (X j) (isHomogeneous_X R j)] at h0
    exact h0
  · have h1 := congr_arg (homogeneousComponent (d + 1)) hB₁
    rw [homogeneousComponent_eq_self hQ₁, neg_mul, map_neg,
      homogeneousComponent_mul_of_isHomogeneous_right B (X i) (isHomogeneous_X R i),
      ← neg_mul] at h1
    exact h1

private lemma sum_homogeneousComponent_mul_X_eq {σ : Type*} {P G : MvPolynomial σ R} {s : σ}
    {d : ℕ} (hdeg : P.totalDegree ≤ d + 1) (hP : P = G * X s) :
    (∑ k ∈ Finset.range (d + 1), homogeneousComponent k G) * X s = P := by
  have hsumP : ∑ m ∈ Finset.range (d + 2), homogeneousComponent m P = P := by
    conv_rhs => rw [← sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (M := MvPolynomial σ R) (Finset.range_mono (by omega))
      fun m _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    exact homogeneousComponent_eq_zero m P (by omega)
  have h0P : homogeneousComponent 0 P = 0 := by
    rw [hP, mul_comm, homogeneousComponent_zero,
      coeff_X_mul_eq_zero_of_apply_eq_zero s G (zero_apply s), map_zero]
  rw [← hsumP, Finset.sum_range_succ' _ (d + 1), h0P, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hP, homogeneousComponent_mul_of_isHomogeneous_right G (X s) (isHomogeneous_X R s)]

/-- Total-degree refinement of `exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero` over an arbitrary
commutative ring `R`: if `Q₀.totalDegree ≤ d + 1`, `Q₁.totalDegree ≤ d + 1`, and
`Q₀ * X i + Q₁ * X j = 0` (`i ≠ j`), then there exists `A` with `A.totalDegree ≤ d`,
`Q₀ = A * X j`, and `Q₁ = -A * X i`. -/
theorem exists_totalDegree_le_eq_mul_X_of_mul_X_add_mul_X_eq_zero {σ : Type*} {i j : σ}
    (hij : i ≠ j) {Q₀ Q₁ : MvPolynomial σ R} {d : ℕ}
    (hQ₀ : Q₀.totalDegree ≤ d + 1) (hQ₁ : Q₁.totalDegree ≤ d + 1)
    (hsyz : Q₀ * X i + Q₁ * X j = 0) :
    ∃ A : MvPolynomial σ R, A.totalDegree ≤ d ∧ Q₀ = A * X j ∧ Q₁ = -A * X i := by
  obtain ⟨B, hB₀, hB₁⟩ := exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero hij hsyz
  let A : MvPolynomial σ R := ∑ k ∈ Finset.range (d + 1), homogeneousComponent k B
  have hA_deg : A.totalDegree ≤ d := by
    refine totalDegree_finsetSum_le fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact (homogeneousComponent_isHomogeneous k B).totalDegree_le.trans (by omega)
  have h0 : Q₀ = A * X j := (sum_homogeneousComponent_mul_X_eq hQ₀ hB₀).symm
  have h1 : Q₁ = -A * X i := by
    have hneg := (sum_homogeneousComponent_mul_X_eq hQ₁ hB₁).symm
    have hsum_neg :
        (∑ k ∈ Finset.range (d + 1), homogeneousComponent k (-B)) = -A := by
      simp [A, map_neg, Finset.sum_neg_distrib]
    rw [hsum_neg] at hneg
    exact hneg
  exact ⟨A, hA_deg, h0, h1⟩

/-- Specialized three-variable (`Fin 3`) linear syzygy splitting for `Q₀ * X 0 + Q₁ * X 1 = 0`. -/
theorem exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    {Q₀ Q₁ : MvPolynomial (Fin 3) R} (hsyz : Q₀ * X 0 + Q₁ * X 1 = 0) :
    ∃ A : MvPolynomial (Fin 3) R, Q₀ = A * X 1 ∧ Q₁ = -A * X 0 :=
  exists_eq_mul_X_of_mul_X_add_mul_X_eq_zero (by decide) hsyz

/-- Specialized `Fin 3` homogeneous linear syzygy splitting for `Q₀ * X 0 + Q₁ * X 1 = 0`. -/
theorem exists_isHomogeneous_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    {Q₀ Q₁ : MvPolynomial (Fin 3) R} {d : ℕ}
    (hQ₀ : Q₀.IsHomogeneous (d + 1)) (hQ₁ : Q₁.IsHomogeneous (d + 1))
    (hsyz : Q₀ * X 0 + Q₁ * X 1 = 0) :
    ∃ A : MvPolynomial (Fin 3) R, A.IsHomogeneous d ∧ Q₀ = A * X 1 ∧ Q₁ = -A * X 0 :=
  exists_isHomogeneous_eq_mul_X_of_mul_X_add_mul_X_eq_zero (by decide) hQ₀ hQ₁ hsyz

/-- Specialized `Fin 3` total-degree linear syzygy splitting for `Q₀ * X 0 + Q₁ * X 1 = 0`. -/
theorem exists_totalDegree_le_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    {Q₀ Q₁ : MvPolynomial (Fin 3) R} {d : ℕ}
    (hQ₀ : Q₀.totalDegree ≤ d + 1) (hQ₁ : Q₁.totalDegree ≤ d + 1)
    (hsyz : Q₀ * X 0 + Q₁ * X 1 = 0) :
    ∃ A : MvPolynomial (Fin 3) R, A.totalDegree ≤ d ∧ Q₀ = A * X 1 ∧ Q₁ = -A * X 0 :=
  exists_totalDegree_le_eq_mul_X_of_mul_X_add_mul_X_eq_zero (by decide) hQ₀ hQ₁ hsyz

private lemma mem_support_modMonomial_mul_X_two_eq_zero (P : MvPolynomial (Fin 3) R)
    {k : Fin 3} (hk : k ≠ 2) {n : Fin 3 →₀ ℕ}
    (hn : n ∈ (P.modMonomial (Finsupp.single 2 1) * X k).support) : n 2 = 0 := by
  rw [support_mul_X, Finset.mem_map] at hn
  obtain ⟨m, hm, rfl⟩ := hn
  have hm2 : m 2 = 0 := by
    by_contra hm2_ne
    have hle : Finsupp.single (2 : Fin 3) 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm2_ne)
    exact mem_support_iff.mp hm (coeff_modMonomial_of_le P hle)
  change ((m + Finsupp.single k 1 : Fin 3 →₀ ℕ) 2) = 0
  rw [add_apply, hm2, zero_add, Finsupp.single_apply, ite_eq_right hk.symm]

/-- Three-variable Koszul syzygy theorem over an arbitrary commutative ring `R`: if
`Q₀ * X 0 + Q₁ * X 1 + Q₂ * X 2 = 0` in `MvPolynomial (Fin 3) R`, then there exist polynomials
`A, B, C` such that `Q₀ = A * X 1 + B * X 2`, `Q₁ = -A * X 0 + C * X 2`, and
`Q₂ = -B * X 0 - C * X 1`. -/
theorem exists_koszul_fin_three {Q₀ Q₁ Q₂ : MvPolynomial (Fin 3) R}
    (hsyz : Q₀ * X 0 + Q₁ * X 1 + Q₂ * X 2 = 0) :
    ∃ A B C : MvPolynomial (Fin 3) R,
      Q₀ = A * X 1 + B * X 2 ∧ Q₁ = -A * X 0 + C * X 2 ∧ Q₂ = -B * X 0 - C * X 1 := by
  let e₂ : Fin 3 →₀ ℕ := Finsupp.single 2 1
  let B := Q₀.divMonomial e₂
  let Q₀' := Q₀.modMonomial e₂
  let G := Q₁.divMonomial e₂
  let Q₁' := Q₁.modMonomial e₂
  have hQ₀_decomp : Q₀ = Q₀' + B * X 2 := by
    have h := Q₀.modMonomial_add_divMonomial_single 2
    simpa [B, Q₀', e₂, mul_comm] using h.symm
  have hQ₁_decomp : Q₁ = Q₁' + G * X 2 := by
    have h := Q₁.modMonomial_add_divMonomial_single 2
    simpa [G, Q₁', e₂, mul_comm] using h.symm
  have hsplit :
      (0 : MvPolynomial (Fin 3) R) =
        X 2 * (B * X 0 + G * X 1 + Q₂) + (Q₀' * X 0 + Q₁' * X 1) := by
    calc
      (0 : MvPolynomial (Fin 3) R) = Q₀ * X 0 + Q₁ * X 1 + Q₂ * X 2 := hsyz.symm
      _ = (Q₀' + B * X 2) * X 0 + (Q₁' + G * X 2) * X 1 + Q₂ * X 2 := by
            rw [← hQ₀_decomp, ← hQ₁_decomp]
      _ = X 2 * (B * X 0 + G * X 1 + Q₂) + (Q₀' * X 0 + Q₁' * X 1) := by ring
  have hr_supp : ∀ n ∈ (Q₀' * X 0 + Q₁' * X 1).support, n 2 = 0 := by
    intro n hn
    rcases Finset.mem_union.mp (support_add hn) with hn0 | hn1
    · exact mem_support_modMonomial_mul_X_two_eq_zero Q₀ (by decide) hn0
    · exact mem_support_modMonomial_mul_X_two_eq_zero Q₁ (by decide) hn1
  have hdiv0 : B * X 0 + G * X 1 + Q₂ = 0 := by
    have hd := eq_divMonomial_single hsplit hr_supp
    simpa using hd
  have hmod0 : Q₀' * X 0 + Q₁' * X 1 = 0 := by
    have hm := eq_modMonomial_single hsplit hr_supp
    have hzero_mod : (0 : MvPolynomial (Fin 3) R).modMonomial e₂ = 0 := by
      ext m
      by_cases hle : e₂ ≤ m <;> simp [hle]
    exact hm.trans hzero_mod
  obtain ⟨A, hA₀, hA₁⟩ := exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero hmod0
  refine ⟨A, B, G, ?_, ?_, ?_⟩
  · rw [hQ₀_decomp, hA₀]
  · rw [hQ₁_decomp, hA₁]
  · linear_combination hdiv0

/-- Homogeneous degree-$1$ scalar refinement of `exists_koszul_fin_three`: if `Q₀, Q₁, Q₂` are
homogeneous of degree `1` and satisfy `Q₀ * X 0 + Q₁ * X 1 + Q₂ * X 2 = 0`, then there exist
scalars `α, β, γ : R` such that `Q₀ = C α * X 1 + C β * X 2`,
`Q₁ = -C α * X 0 + C γ * X 2`, and `Q₂ = -C β * X 0 - C γ * X 1`. -/
theorem exists_koszul_fin_three_of_isHomogeneous_one {Q₀ Q₁ Q₂ : MvPolynomial (Fin 3) R}
    (hQ₀ : Q₀.IsHomogeneous 1) (hQ₁ : Q₁.IsHomogeneous 1) (hQ₂ : Q₂.IsHomogeneous 1)
    (hsyz : Q₀ * X 0 + Q₁ * X 1 + Q₂ * X 2 = 0) :
    ∃ α β γ : R,
      Q₀ = C α * X 1 + C β * X 2 ∧
        Q₁ = -C α * X 0 + C γ * X 2 ∧
        Q₂ = -C β * X 0 - C γ * X 1 := by
  obtain ⟨A, B, G, h0, h1, h2⟩ := exists_koszul_fin_three hsyz
  have hproj : ∀ (P : MvPolynomial (Fin 3) R) (s : Fin 3),
      homogeneousComponent 1 (P * X s) = C (P.coeff 0) * X s := by
    intro P s
    have h := homogeneousComponent_mul_of_isHomogeneous_right P (X s)
      (k := 0) (isHomogeneous_X R s)
    simpa using h
  refine ⟨A.coeff 0, B.coeff 0, G.coeff 0, ?_, ?_, ?_⟩
  · have hc0 := congr_arg (homogeneousComponent 1) h0
    rw [homogeneousComponent_eq_self hQ₀, map_add, hproj, hproj] at hc0
    exact hc0
  · have hc1 := congr_arg (homogeneousComponent 1) h1
    rw [homogeneousComponent_eq_self hQ₁, map_add, neg_mul, map_neg, hproj, hproj, ← neg_mul] at hc1
    exact hc1
  · have hc2 := congr_arg (homogeneousComponent 1) h2
    rw [homogeneousComponent_eq_self hQ₂, map_sub, neg_mul, map_neg, hproj, hproj, ← neg_mul] at hc2
    exact hc2

end LinearSyzygy

/-! ### 7. Planar Rotational and Symmetric Lotka–Volterra Benchmark Witnesses -/

section Benchmarks

section CommRing

variable {R : Type*} [CommRing R]

/-- The canonical planar rotational polynomial vector field `(-y, x)` on
`MvPolynomial (Fin 2) R`. -/
noncomputable def planarRotationalField : Fin 2 → MvPolynomial (Fin 2) R :=
  ![-X 1, X 0]

theorem planarRotationalField_def :
    planarRotationalField (R := R) = ![-X 1, X 0] := by
  rfl

@[simp, grind =]
theorem planarRotationalField_zero :
    planarRotationalField (R := R) 0 = -X 1 := by
  rfl

@[simp, grind =]
theorem planarRotationalField_one :
    planarRotationalField (R := R) 1 = X 0 := by
  rfl

/-- Over any nontrivial commutative ring `R`, the unit circle `x^2 + y^2 - 1` is an invariant
algebraic hypersurface for `planarRotationalField` with cofactor `0`. -/
theorem isInvariantAlgHypersurface_circle_rotational [Nontrivial R] :
    IsInvariantAlgHypersurface (planarRotationalField (R := R)) (X 0 ^ 2 + X 1 ^ 2 - 1) := by
  refine ⟨?_, 0, ?_⟩
  · have hmem : Finsupp.single (0 : Fin 2) 2 ∈
        (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) R).support := by
      classical
      rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply,
        AddMonoidAlgebra.coeff_add, add_apply, coeff_X_pow, coeff_X_pow, coeff_one]
      simp [Finsupp.single_eq_single_iff]
    have hle := le_totalDegree hmem
    simp at hle
    omega
  · rw [hasCofactor_iff, mkDerivation_apply_eq_sum_pderiv, Fin.sum_univ_two]
    simp only [planarRotationalField_zero, planarRotationalField_one, map_sub, map_add,
      Derivation.map_one_eq_zero, pderiv_pow, Nat.cast_ofNat, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring

/-- Over any nontrivial commutative ring `R`, `planarRotationalField = (-y, x)` is not a
Kolmogorov vector field. -/
theorem not_isKolmogorovField_rotational [Nontrivial R] :
    ¬ IsKolmogorovField (planarRotationalField (R := R)) := by
  rintro h
  obtain ⟨P, hP⟩ := h 0
  have heval := congr_arg (eval ![0, 1]) hP
  simp [planarRotationalField_zero] at heval

/-- The symmetric planar Lotka–Volterra polynomial vector field `(x (1 - y), y (1 - x))`. -/
noncomputable def planarLotkaVolterra : Fin 2 → MvPolynomial (Fin 2) R :=
  ![X 0 * (1 - X 1), X 1 * (1 - X 0)]

theorem planarLotkaVolterra_def :
    planarLotkaVolterra (R := R) = ![X 0 * (1 - X 1), X 1 * (1 - X 0)] := by
  rfl

@[simp, grind =]
theorem planarLotkaVolterra_zero :
    planarLotkaVolterra (R := R) 0 = X 0 * (1 - X 1) := by
  rfl

@[simp, grind =]
theorem planarLotkaVolterra_one :
    planarLotkaVolterra (R := R) 1 = X 1 * (1 - X 0) := by
  rfl

/-- `planarLotkaVolterra` is a Kolmogorov vector field over every commutative ring `R`. -/
theorem isKolmogorovField_planarLotkaVolterra :
    IsKolmogorovField (planarLotkaVolterra (R := R)) := by
  intro i
  fin_cases i
  · exact ⟨1 - X 1, rfl⟩
  · exact ⟨1 - X 0, rfl⟩

/-- Exact formula for the extactic polynomial of `planarLotkaVolterra` on `(x, y)`. -/
theorem extacticPoly_planarLotkaVolterra :
    extacticPoly (planarLotkaVolterra (R := R)) ![X 0, X 1] =
      -X 0 * X 1 * (X 0 - X 1) := by
  rw [extacticPoly_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mkDerivation_X,
    planarLotkaVolterra_zero, planarLotkaVolterra_one]
  ring

/-- Over any nontrivial commutative ring `R`, the extactic polynomial of `planarLotkaVolterra` on
`(x, y)` is nonzero. -/
theorem extacticPoly_planarLotkaVolterra_ne_zero [Nontrivial R] :
    extacticPoly (planarLotkaVolterra (R := R)) ![X 0, X 1] ≠ 0 := by
  rw [extacticPoly_planarLotkaVolterra]
  intro h0
  have hring :
      (-X (0 : Fin 2) * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
        X 0 * X 1 * X 1 - X 0 * X 0 * X 1 := by ring
  rw [hring] at h0
  have hcoeff := congr_arg
    (fun p : MvPolynomial (Fin 2) R ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)) h0
  have h1 :
      (X (0 : Fin 2) * X 1 * X 1 : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1) = 1 := by
    rw [coeff_mul_X, coeff_mul_X, coeff_X_same]
  have h2 :
      (X (0 : Fin 2) * X 0 * X 1 : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1) = 0 := by
    rw [coeff_mul_X, coeff_X_mul, coeff_single_X]
    simp
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, h1, h2, sub_zero, AddMonoidAlgebra.coeff_zero,
    zero_apply] at hcoeff
  exact one_ne_zero hcoeff

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over any field `K`, the invariant diagonal `X 0 - X 1` divides the extactic polynomial
`extacticPoly planarLotkaVolterra ![X 0, X 1]`, witnessed directly via
`dvd_extacticPoly_of_hasCofactor` on the $2$-dimensional linear subspace `span_K {X 0, X 1}`. -/
theorem dvd_extacticPoly_planarLotkaVolterra_diag :
    (X 0 - X 1 : MvPolynomial (Fin 2) K) ∣
      extacticPoly (planarLotkaVolterra (R := K)) ![X 0, X 1] := by
  let v : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1]
  have hlin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have hc := congr_arg (eval ![1, 0]) hg
      simpa [v, Fin.sum_univ_two] using hc
    · have hc := congr_arg (eval ![0, 1]) hg
      simpa [v, Fin.sum_univ_two] using hc
  let b : Module.Basis (Fin 2) K (Submodule.span K (Set.range v)) := Module.Basis.span hlin
  have hb : (fun j ↦ (b j : MvPolynomial (Fin 2) K)) = v := by
    funext j
    exact congr_arg Subtype.val (Module.Basis.span_apply hlin j)
  have hfW : (X 0 - X 1 : MvPolynomial (Fin 2) K) ∈ Submodule.span K (Set.range v) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hf0 : (X 0 - X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h0
    have hev := congr_arg (eval ![1, 0]) h0
    simp at hev
  have hcof : HasCofactor (planarLotkaVolterra (R := K)) (X 0 - X 1) 1 := by
    rw [hasCofactor_iff, map_sub, mkDerivation_X, mkDerivation_X,
      planarLotkaVolterra_zero, planarLotkaVolterra_one]
    ring
  change (X 0 - X 1) ∣ extacticPoly (planarLotkaVolterra (R := K)) v
  rw [← hb]
  exact dvd_extacticPoly_of_hasCofactor (planarLotkaVolterra (R := K)) b hfW hf0 hcof

end Field

end Benchmarks

end PaperLib.MvPolynomial
