module

public import PaperLib.Analysis.OperatorAlgebraClassification.ToeplitzAlgebra
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz

/-!
# Unit-Circle Laurent Star-Algebras, Bilateral Shifts, and Toeplitz Symbol Positivity

Unit-circle `⋆`-algebra structure on `AddMonoidAlgebra R G` and `R[T;T⁻¹]` (without requiring
commutativity of `R`), unit-circle evaluation and discrete roots-of-unity Fourier inversion,
vector-valued bilateral shifts on `ℓ²(ℤ, H)` and Toeplitz sequence operators on `ℓ²(ℕ, H)` with
isometric Hardy inclusion/compression, finite shift expansion, Brown–Halmos invariance, analytic
multiplicativity, boundary Hardy intertwining, and three-way Loewner positivity (`List.TFAE`).

## Main declarations

- `PaperLib.AddMonoidAlgebra.instStarOfAddGroup`,
  `PaperLib.AddMonoidAlgebra.instStarRingOfAddGroup`,
  `PaperLib.AddMonoidAlgebra.instStarModuleOfAddGroup` (scoped in
  `PaperLib.AddGroupStarAlgebra`): unit-circle involution `single g r ↦ single (-g) (star r)`, with
  `PaperLib.LaurentPolynomial.star_C`, `PaperLib.LaurentPolynomial.star_T`,
  `PaperLib.LaurentPolynomial.coeff_star`.
- `PaperLib.LaurentPolynomial.unitCircleEval`: evaluation `∑ k, (z ^ k) • p.coeff k` with
  discrete Fourier inversion `PaperLib.LaurentPolynomial.sum_rootsOfUnity_unitCircleEval`,
  `PaperLib.LaurentPolynomial.unitCircleEval_eq_zero_iff`,
  `PaperLib.LaurentPolynomial.ext_unitCircleEval`, and
  `PaperLib.LaurentPolynomial.isSelfAdjoint_iff_forall_unitCircleEval`.
- `PaperLib.lp.vecBilateralShift`, `PaperLib.lp.vecHardyEmbed`, `PaperLib.lp.vecHardyEmbedCLM`:
  unitary bilateral shift on `ℓ²(ℤ, H)` and isometric Hardy inclusion `ℓ²(ℕ, H) →ₗᵢ[ℂ] ℓ²(ℤ, H)`
  with `PaperLib.lp.adjoint_vecHardyEmbedCLM_comp_self`,
  `PaperLib.lp.vecBilateralShift_comp_vecHardyEmbedCLM`, and
  `PaperLib.lp.adjoint_vecHardyEmbedCLM_comp_vecBilateralShift_comp_self`.
- `PaperLib.LaurentPolynomial.laurentSeqRep`, `PaperLib.LaurentPolynomial.laurentSeqRep_injective`,
  `PaperLib.LaurentPolynomial.scalarLaurentSeqRep`,
  `PaperLib.LaurentPolynomial.scalarLaurentSeqRep_injective`: faithful unital `⋆`-representations on
  `ℓ²(ℤ, H)` and `ℓ²(ℤ, ℂ)`.
- `PaperLib.LaurentPolynomial.toeplitzSeqOp`,
  `PaperLib.LaurentPolynomial.toeplitzSeqOp_eq_compress`,
  `PaperLib.LaurentPolynomial.toeplitzSeqOp_eq_sum`,
  `PaperLib.LaurentPolynomial.scalarToeplitzSeqOp`,
  `PaperLib.LaurentPolynomial.laurentToCircleLinf`: Toeplitz operators on `ℓ²(ℕ, H)` and
  `ℓ²(ℕ, ℂ)`, Brown–Halmos shift invariance
  (`PaperLib.LaurentPolynomial.shiftAdjOp_comp_toeplitzSeqOp_comp_shiftOp`,
  `PaperLib.LaurentPolynomial.adjoint_shiftOp_comp_toeplitzSeqOp_comp_shiftOp`), analytic shift
  commutativity (`PaperLib.LaurentPolynomial.toeplitzSeqOp_comp_shiftOp_of_coeff_neg_eq_zero`),
  Hardy intertwining
  (`PaperLib.LaurentPolynomial.laurentSeqRep_comp_vecHardyEmbedCLM_of_coeff_neg_eq_zero`),
  analytic/co-analytic multiplicativity
  (`PaperLib.LaurentPolynomial.toeplitzSeqOp_comp_of_coeff_neg_eq_zero`,
  `PaperLib.LaurentPolynomial.toeplitzSeqOp_star_comp_of_coeff_neg_eq_zero`), and `TauCeti.toeplitz`
  intertwining.
- `PaperLib.LaurentPolynomial.toeplitzSeqOp_nonneg_tfae`,
  `PaperLib.LaurentPolynomial.scalarToeplitzSeqOp_nonneg_tfae`: `List.TFAE` positivity
  equivalences.

## References

* Yurii Savchuk, Konrad Schmüdgen, *A noncommutative version of the Fejér-Riesz theorem*,
  arXiv:0908.3805 (2009) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProduct InnerProductSpace LaurentPolynomial Polynomial

universe u

/-! ### 1. Unit-Circle `StarRing` and `StarModule` on `AddMonoidAlgebra` and `LaurentPolynomial` -/

namespace PaperLib.AddMonoidAlgebra

open _root_.AddMonoidAlgebra

section StarRing
variable {R G : Type*} [Semiring R] [StarRing R] [AddGroup G]

/-- Additive-group involution `∑ r_g [g] ↦ ∑ (star r_g) [-g]` on `AddMonoidAlgebra R G` over a
semiring `R` with `StarRing R`. Enable with `open scoped PaperLib.AddGroupStarAlgebra`. -/
@[expose, instance_reducible]
def instStarOfAddGroup : Star (_root_.AddMonoidAlgebra R G) :=
  ⟨fun x ↦ map (starAddEquiv : R ≃+ R).toAddMonoidHom (mapDomain (-·) x)⟩

scoped[PaperLib.AddGroupStarAlgebra]
  attribute [instance] PaperLib.AddMonoidAlgebra.instStarOfAddGroup
open scoped PaperLib.AddGroupStarAlgebra

/-- Definitional formula for the additive-group `⋆`-operation on `AddMonoidAlgebra R G`
(under `open scoped PaperLib.AddGroupStarAlgebra`). -/
theorem star_of_addGroup_def (x : _root_.AddMonoidAlgebra R G) :
    star x = map (starAddEquiv : R ≃+ R).toAddMonoidHom (mapDomain (-·) x) := (rfl)

/-- On basis monomials in `AddMonoidAlgebra R G`, `star (single g r) = single (-g) (star r)`
(under `open scoped PaperLib.AddGroupStarAlgebra`). -/
@[simp, grind =] theorem star_single_of_addGroup (g : G) (r : R) :
    star (single g r : _root_.AddMonoidAlgebra R G) = single (-g) (star r) := by
  simp [star_of_addGroup_def]

private theorem star_add_of_addGroup (a b : _root_.AddMonoidAlgebra R G) :
    star (a + b) = star a + star b := by
  simp [star_of_addGroup_def, mapDomain_add, _root_.AddMonoidAlgebra.map_add]

/-- Additive-group `⋆`-ring structure on `AddMonoidAlgebra R G` over a (not necessarily
commutative) semiring `R` with `StarRing R`.
Enable with `open scoped PaperLib.AddGroupStarAlgebra`. -/
@[expose, instance_reducible]
def instStarRingOfAddGroup : StarRing (_root_.AddMonoidAlgebra R G) where
  star := star
  star_involutive x := by
    induction x using _root_.AddMonoidAlgebra.induction_linear with
    | zero => simp [star_of_addGroup_def]
    | add _ _ hx hy => rw [star_add_of_addGroup, star_add_of_addGroup, hx, hy]
    | single _ _ => simp
  star_mul x y := by
    induction x using _root_.AddMonoidAlgebra.induction_linear with
    | zero => simp [star_of_addGroup_def]
    | add _ _ hx₁ hx₂ => rw [add_mul, star_add_of_addGroup, star_add_of_addGroup, hx₁, hx₂, mul_add]
    | single _ _ =>
      induction y using _root_.AddMonoidAlgebra.induction_linear with
      | zero => simp [star_of_addGroup_def]
      | add _ _ hy₁ hy₂ =>
        rw [mul_add, star_add_of_addGroup, star_add_of_addGroup, hy₁, hy₂, add_mul]
      | single _ _ => simp [single_mul_single, neg_add_rev]
  star_add _ _ := by simp [star_of_addGroup_def, mapDomain_add, _root_.AddMonoidAlgebra.map_add]

scoped[PaperLib.AddGroupStarAlgebra]
  attribute [instance] PaperLib.AddMonoidAlgebra.instStarRingOfAddGroup

/-- The `g`-coefficient of `star x` in `AddMonoidAlgebra R G` is `star (x.coeff (-g))`
(under `open scoped PaperLib.AddGroupStarAlgebra`). -/
@[simp, grind =] theorem coeff_star_of_addGroup (x : _root_.AddMonoidAlgebra R G) (g : G) :
    (star x).coeff g = star (x.coeff (-g)) := by
  induction x using _root_.AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single _ _ => classical simp [Finsupp.single_apply, neg_eq_iff_eq_neg, apply_ite star]

end StarRing

section StarModule
open scoped PaperLib.AddGroupStarAlgebra

/-- Additive-group `⋆`-module structure on `AddMonoidAlgebra R G` over a `⋆`-scalar semiring `k`
when `StarModule k R` holds. Enable with `open scoped PaperLib.AddGroupStarAlgebra`. -/
theorem instStarModuleOfAddGroup {k R G : Type*} [Semiring k] [Star k] [Semiring R] [StarRing R]
    [Module k R] [StarModule k R] [AddGroup G] :
    StarModule k (_root_.AddMonoidAlgebra R G) :=
  ⟨fun _ x ↦ by
    induction x using _root_.AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [smul_add, star_add, star_add, hx, hy, smul_add]
    | single _ _ => simp [smul_single]⟩

scoped[PaperLib.AddGroupStarAlgebra]
  attribute [instance] PaperLib.AddMonoidAlgebra.instStarModuleOfAddGroup

end StarModule

end PaperLib.AddMonoidAlgebra

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

section Star
open scoped PaperLib.AddGroupStarAlgebra
variable {R : Type*} [Semiring R] [StarRing R]

/-- Under `PaperLib.AddGroupStarAlgebra`, `star (C r) = C (star r)` in `R[T;T⁻¹]`. -/
@[simp, grind =] theorem star_C (r : R) : star (C r) = C (star r) := by
  rw [← single_eq_C, PaperLib.AddMonoidAlgebra.star_single_of_addGroup, neg_zero, single_eq_C]

/-- Under `PaperLib.AddGroupStarAlgebra`, `star (T n) = T (-n)` in `R[T;T⁻¹]`. -/
@[simp, grind =] theorem star_T (n : ℤ) : star (T n : R[T;T⁻¹]) = T (-n) := by
  rw [T, PaperLib.AddMonoidAlgebra.star_single_of_addGroup, star_one, T]

/-- The `n`-th coefficient of `star p` in `R[T;T⁻¹]` is `star (p.coeff (-n))`. -/
theorem coeff_star (p : R[T;T⁻¹]) (n : ℤ) : (star p).coeff n = star (p.coeff (-n)) :=
  PaperLib.AddMonoidAlgebra.coeff_star_of_addGroup p n

end Star

/-! ### 2. Unit-Circle Evaluation and Discrete Roots-of-Unity Fourier Inversion -/

section UnitCircleEvalSemiring
variable {A : Type*} [Semiring A] [Module ℂ A]

/-- Evaluate a Laurent polynomial `p : A[T;T⁻¹]` with coefficients in a complex module `A` at
`z : ℂ` via `∑ k, (z ^ k) • p.coeff k`. -/
@[expose]
def unitCircleEval (p : A[T;T⁻¹]) (z : ℂ) : A :=
  p.coeff.sum fun k a ↦ (z ^ k) • a

/-- Definitional sum formula for `PaperLib.LaurentPolynomial.unitCircleEval`. -/
theorem unitCircleEval_def (p : A[T;T⁻¹]) (z : ℂ) :
    unitCircleEval p z = p.coeff.sum fun k a ↦ (z ^ k) • a := (rfl)

@[simp, grind =] theorem unitCircleEval_zero (z : ℂ) :
    unitCircleEval (0 : A[T;T⁻¹]) z = 0 := by
  simp [unitCircleEval_def]

@[simp, grind =] theorem unitCircleEval_add (p q : A[T;T⁻¹]) (z : ℂ) :
    unitCircleEval (p + q) z = unitCircleEval p z + unitCircleEval q z := by
  rw [unitCircleEval_def, unitCircleEval_def, unitCircleEval_def,
    _root_.AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ smul_zero _) fun _ _ _ ↦ smul_add _ _ _

@[simp, grind =] theorem unitCircleEval_smul (c : ℂ) (p : A[T;T⁻¹]) (z : ℂ) :
    unitCircleEval (c • p) z = c • unitCircleEval p z := by
  rw [unitCircleEval_def, unitCircleEval_def, _root_.AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index' (fun _ ↦ smul_zero _), Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

@[grind =] theorem unitCircleEval_single (k : ℤ) (a : A) (z : ℂ) :
    unitCircleEval (.single k a) z = (z ^ k) • a := by
  rw [unitCircleEval_def, _root_.AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun k a ↦ (z ^ k) • a) (smul_zero _)]

@[simp, grind =] theorem unitCircleEval_C_mul_T (a : A) (k : ℤ) (z : ℂ) :
    unitCircleEval (C a * T k) z = (z ^ k) • a := by
  rw [← single_eq_C_mul_T, unitCircleEval_single]

@[simp, grind =] theorem unitCircleEval_C (a : A) (z : ℂ) :
    unitCircleEval (C a) z = a := by
  rw [← single_eq_C, unitCircleEval_single, zpow_zero, one_smul]

@[simp, grind =] theorem unitCircleEval_T (k : ℤ) (z : ℂ) :
    unitCircleEval (T k : A[T;T⁻¹]) z = (z ^ k) • (1 : A) :=
  unitCircleEval_single k (1 : A) z

@[simp, grind =] theorem unitCircleEval_one (z : ℂ) :
    unitCircleEval (1 : A[T;T⁻¹]) z = 1 := by
  rw [← map_one C, unitCircleEval_C]

end UnitCircleEvalSemiring

section UnitCircleEvalRing
variable {A : Type*} [Ring A] [Module ℂ A]

@[simp, grind =] theorem unitCircleEval_neg (p : A[T;T⁻¹]) (z : ℂ) :
    unitCircleEval (-p) z = -unitCircleEval p z :=
  eq_neg_of_add_eq_zero_left <| by rw [← unitCircleEval_add, neg_add_cancel, unitCircleEval_zero]

@[simp, grind =] theorem unitCircleEval_sub (p q : A[T;T⁻¹]) (z : ℂ) :
    unitCircleEval (p - q) z = unitCircleEval p z - unitCircleEval q z := by
  rw [sub_eq_add_neg, unitCircleEval_add, unitCircleEval_neg, sub_eq_add_neg]

end UnitCircleEvalRing

section UnitCircleEvalAlgebra
variable {A : Type*} [Semiring A] [Algebra ℂ A]

/-- Multiplicativity of `unitCircleEval` away from `z = 0`. -/
theorem unitCircleEval_mul {z : ℂ} (hz : z ≠ 0) (p q : A[T;T⁻¹]) :
    unitCircleEval (p * q) z = unitCircleEval p z * unitCircleEval q z := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ hp₁ hp₂ => rw [add_mul, unitCircleEval_add, unitCircleEval_add, hp₁, hp₂, add_mul]
  | C_mul_T m a =>
    induction q using _root_.LaurentPolynomial.induction_on' with
    | add _ _ hq₁ hq₂ => rw [mul_add, unitCircleEval_add, unitCircleEval_add, hq₁, hq₂, mul_add]
    | C_mul_T n b =>
      have hprod : C a * T m * (C b * T n) = C (a * b) * T (m + n) := by
        rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, _root_.AddMonoidAlgebra.single_mul_single,
          single_eq_C_mul_T]
      rw [hprod, unitCircleEval_C_mul_T, unitCircleEval_C_mul_T, unitCircleEval_C_mul_T,
        zpow_add₀ hz, smul_mul_smul_comm]

end UnitCircleEvalAlgebra

/-- Evaluating `q.toLaurent` via `unitCircleEval` agrees with `Polynomial.eval` for all `z : ℂ`
(including `z = 0`). -/
@[simp, grind =] theorem unitCircleEval_toLaurent (q : ℂ[X]) (z : ℂ) :
    unitCircleEval q.toLaurent z = q.eval z := by
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, unitCircleEval_add, Polynomial.eval_add, h₁, h₂]
  | monomial n c =>
    rw [Polynomial.toLaurent_C_mul_T, unitCircleEval_C_mul_T, zpow_natCast, smul_eq_mul,
      Polynomial.eval_monomial, mul_comm]

private theorem star_zpow_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    star (z ^ k) = z ^ (-k) := by
  have hmul : star z * z = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  have hstar : star z = z⁻¹ := (inv_eq_of_mul_eq_one_left hmul).symm
  rw [RCLike.star_def, map_zpow₀, ← RCLike.star_def, hstar, inv_zpow, zpow_neg]

section UnitCircleEvalStar
open scoped PaperLib.AddGroupStarAlgebra

/-- On the unit circle `‖z‖ = 1`, `unitCircleEval` intertwines the Laurent `⋆`-involution with
`star` on `A`. -/
theorem unitCircleEval_star {A : Type*} [Semiring A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
    {z : ℂ} (hz : ‖z‖ = 1) (p : A[T;T⁻¹]) :
    unitCircleEval (star p) z = star (unitCircleEval p z) := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [star_add, unitCircleEval_add, unitCircleEval_add, star_add, h₁, h₂]
  | C_mul_T k a =>
    rw [star_mul, star_T, star_C, T_mul, unitCircleEval_C_mul_T, unitCircleEval_C_mul_T,
      star_smul, star_zpow_of_norm_eq_one hz]

/-- On the unit circle `‖z‖ = 1`, `unitCircleEval (star p * p) z` is a Hermitian square
`star (unitCircleEval p z) * unitCircleEval p z`. -/
theorem unitCircleEval_star_mul_self {A : Type*} [Semiring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] {z : ℂ} (hz : ‖z‖ = 1) (p : A[T;T⁻¹]) :
    unitCircleEval (star p * p) z = star (unitCircleEval p z) * unitCircleEval p z := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; exact zero_ne_one hz
  rw [unitCircleEval_mul hz0, unitCircleEval_star hz]

end UnitCircleEvalStar

section FourierInversion

private theorem norm_rootOfUnity_pow (N r : ℕ) :
    ‖(Complex.exp (2 * Real.pi * Complex.I / N)) ^ r‖ = 1 := by
  rw [norm_pow]
  have hexp : Complex.exp (2 * Real.pi * Complex.I / N) =
      Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem sum_rootOfUnity_zpow {N : ℕ} (hN : 0 < N) {d : ℤ} (hd : |d| < (N : ℤ)) :
    (∑ r : Fin N, (Complex.exp (2 * Real.pi * Complex.I / N)) ^ (d * (r : ℤ))) =
      if d = 0 then (N : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [ite_eq_right hd0]
    set ζ : ℂ := ω ^ d
    have hsum : (∑ r : Fin N, ω ^ (d * (r : ℤ))) = ∑ r ∈ Finset.range N, ζ ^ r := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ω ^ (d * (r : ℤ))) N]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← zpow_natCast ζ r, ← zpow_mul]
    rw [hsum]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hωN : ω ^ N = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I := by
        field_simp
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζN : ζ ^ N = 1 := by
      rw [← zpow_natCast ζ N, ← zpow_mul, mul_comm d (N : ℤ), zpow_mul, zpow_natCast, hωN,
        one_zpow]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      have hζexp : ζ = Complex.exp ((d : ℂ) * (2 * Real.pi * Complex.I / N)) :=
        (Complex.exp_intCast_mul d _).symm
      rw [hζexp, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm' : (d : ℂ) = (m : ℂ) * (N : ℂ) := by
        have hdiv : (d : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          simpa [mul_div_assoc, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
        exact (div_eq_iff hN0).mp (mul_right_cancel₀ hpi0 hdiv)
      have hd_eq : d = m * (N : ℤ) := by exact_mod_cast hm'
      have hm0 : m ≠ 0 := fun hm0 ↦ hd0 (by simp [hd_eq, hm0])
      have hle : (N : ℤ) ≤ |d| := by
        have hNabs : |(N : ℤ)| = (N : ℤ) := abs_of_nonneg (Nat.cast_nonneg N)
        rw [hd_eq, abs_mul, hNabs]
        have hm1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
        nlinarith
      exact not_lt_of_ge hle hd
    have hgeom : (∑ r ∈ Finset.range N, ζ ^ r) * (ζ - 1) = 0 := by rw [geom_sum_mul, hζN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1)

/-- **Discrete roots-of-unity Fourier inversion** for Laurent polynomials with coefficients in any
complex module `A`: averaging `(ω ^ (-k r)) • unitCircleEval p (ω ^ r)` over `N`-th roots of
unity recovers `p.coeff k` whenever `|m - k| < N` on the support of `p`. -/
theorem sum_rootsOfUnity_unitCircleEval {A : Type*} [Semiring A] [Module ℂ A]
    (p : A[T;T⁻¹]) (k : ℤ) {N : ℕ} (hN : 0 < N)
    (hsupp : ∀ m ∈ p.coeff.support, |m - k| < (N : ℤ)) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    (N : ℂ)⁻¹ • ∑ r : Fin N, (ω ^ (-(k * (r : ℤ)))) • unitCircleEval p (ω ^ (r : ℕ)) =
      p.coeff k := by
  intro ω
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [unitCircleEval_def, Finsupp.sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ p.coeff.support,
      (∑ r : Fin N, (N : ℂ)⁻¹ • (ω ^ (-(k * (r : ℤ))) • ((ω ^ (r : ℕ)) ^ m • p.coeff m))) =
        if m = k then p.coeff k else 0 := by
    intro m hm
    have hcombine : ∀ r : Fin N,
        (N : ℂ)⁻¹ • (ω ^ (-(k * (r : ℤ))) • ((ω ^ (r : ℕ)) ^ m • p.coeff m)) =
          ((N : ℂ)⁻¹ * ω ^ ((m - k) * (r : ℤ))) • p.coeff m := fun r ↦ by
      rw [smul_smul, smul_smul, ← zpow_natCast ω r, ← zpow_mul, mul_assoc, ← zpow_add₀ hω0]
      have hexp : -(k * (r : ℤ)) + (r : ℤ) * m = (m - k) * (r : ℤ) := by ring
      rw [hexp]
    simp_rw [hcombine, ← Finset.sum_smul, ← Finset.mul_sum]
    rw [sum_rootOfUnity_zpow hN (hsupp m hm)]
    by_cases hmk : m = k
    · subst hmk; simp [inv_mul_cancel₀ hN0]
    · simp [hmk, sub_ne_zero.mpr hmk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ p.coeff.support
  · simp [hk]
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hk).symm
    · intro m hm; simp [show m ≠ k from fun h ↦ hk (h ▸ hm)]

/-- A Laurent polynomial with coefficients in a complex module vanishes identically on the unit
circle if and only if all of its coefficients vanish. -/
@[simp] theorem unitCircleEval_eq_zero_iff {A : Type*} [Semiring A] [Module ℂ A] (p : A[T;T⁻¹]) :
    (∀ z : ℂ, ‖z‖ = 1 → unitCircleEval p z = 0) ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun hp z _ ↦ by simp [hp]⟩
  ext k
  let N : ℕ := (p.coeff.support.sup fun m ↦ (m - k).natAbs) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hsupp : ∀ m ∈ p.coeff.support, |m - k| < (N : ℤ) := fun m hm ↦ by
    have hle := Finset.le_sup (f := fun m' : ℤ ↦ (m' - k).natAbs) hm
    have hlt : ((m - k).natAbs : ℤ) < (N : ℤ) := by exact_mod_cast Nat.lt_succ_of_le hle
    rwa [Int.natCast_natAbs] at hlt
  rw [← sum_rootsOfUnity_unitCircleEval p k hN hsupp, _root_.AddMonoidAlgebra.coeff_zero,
    FunLike.coe_zero, Pi.zero_apply]
  simp [fun r : Fin N ↦ h _ (norm_rootOfUnity_pow N r)]

/-- Two Laurent polynomials with coefficients in a ring module over `ℂ` are equal whenever their
unit-circle evaluations agree at every `z : ℂ` with `‖z‖ = 1`. -/
theorem ext_unitCircleEval {A : Type*} [Ring A] [Module ℂ A] {p q : A[T;T⁻¹]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → unitCircleEval p z = unitCircleEval q z) : p = q := by
  rw [← sub_eq_zero, ← unitCircleEval_eq_zero_iff]
  exact fun z hz ↦ by rw [unitCircleEval_sub, h z hz, sub_self]

section SelfAdjoint
open scoped PaperLib.AddGroupStarAlgebra

/-- Under `PaperLib.AddGroupStarAlgebra`, a Laurent polynomial `p : A[T;T⁻¹]` is self-adjoint if
and only if `unitCircleEval p z` is self-adjoint at every point `z` of the unit circle. -/
theorem isSelfAdjoint_iff_forall_unitCircleEval {A : Type*} [Ring A] [StarRing A] [Module ℂ A]
    [StarModule ℂ A] (p : A[T;T⁻¹]) :
    IsSelfAdjoint p ↔ ∀ z : ℂ, ‖z‖ = 1 → IsSelfAdjoint (unitCircleEval p z) := by
  refine ⟨fun hp z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [isSelfAdjoint_iff, ← unitCircleEval_star hz, hp.star_eq]
  · rw [isSelfAdjoint_iff]
    exact ext_unitCircleEval fun z hz ↦ by rw [unitCircleEval_star hz, (h z hz).star_eq]

end SelfAdjoint

end FourierInversion

end PaperLib.LaurentPolynomial

/-! ### 3. Bilateral Shift, Laurent Representation, and Toeplitz Sequence Operators -/

namespace PaperLib.lp

section VecBilateralShift

private theorem memℓp_int_add {H : Type u} [NormedAddCommGroup H]
    (ξ : lp (fun _ : ℤ ↦ H) 2) (d : ℤ) : Memℓp (fun k : ℤ ↦ ξ (k + d)) 2 := by
  simpa only [Set.indicator_univ, Function.comp_def] using
    (_root_.lp.memℓp ξ).indicator_comp (s := Set.univ) (add_left_injective d).injOn

private theorem memℓp_int_sub {H : Type u} [NormedAddCommGroup H]
    (ξ : lp (fun _ : ℤ ↦ H) 2) (d : ℤ) : Memℓp (fun k : ℤ ↦ ξ (k - d)) 2 := by
  simpa only [Set.indicator_univ, Function.comp_def] using
    (_root_.lp.memℓp ξ).indicator_comp (s := Set.univ) sub_left_injective.injOn

private def vecBilateralShiftBy (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℤ) : lp (fun _ : ℤ ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2 where
  toFun ξ := ⟨fun k ↦ ξ (k - n), memℓp_int_sub ξ n⟩
  invFun ξ := ⟨fun k ↦ ξ (k + n), memℓp_int_add ξ n⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv ξ := by ext k; exact congrArg (⇑ξ) (add_sub_cancel_right k n)
  right_inv ξ := by ext k; exact congrArg (⇑ξ) (sub_add_cancel k n)
  norm_map' ξ := by
    let shiftN : lp (fun _ : ℤ ↦ H) 2 := ⟨fun k ↦ ξ (k - n), memℓp_int_sub ξ n⟩
    have hle₁ : ‖shiftN‖ ≤ ‖ξ‖ :=
      _root_.lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun k : ℤ ↦ k - n) sub_left_injective.injOn fun _ ↦ by simp [shiftN]
    have hle₂ : ‖ξ‖ ≤ ‖shiftN‖ :=
      _root_.lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun k : ℤ ↦ k + n) (add_left_injective n).injOn fun _ ↦ by
          simp [shiftN, add_sub_cancel_right]
    exact le_antisymm hle₁ hle₂

/-- Vector-valued unitary bilateral right shift on `lp (fun _ : ℤ ↦ H) 2`, sending `ξ` to
`fun k ↦ ξ (k - 1)` so `single 2 k v ↦ single 2 (k + 1) v`. -/
def vecBilateralShift (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    lp (fun _ : ℤ ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2 :=
  vecBilateralShiftBy H 1

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp, grind =] theorem vecBilateralShift_apply (ξ : lp (fun _ : ℤ ↦ H) 2) (k : ℤ) :
    vecBilateralShift H ξ k = ξ (k - 1) := (rfl)

@[simp, grind =] theorem vecBilateralShift_symm_apply (ξ : lp (fun _ : ℤ ↦ H) 2) (k : ℤ) :
    (vecBilateralShift H).symm ξ k = ξ (k + 1) := (rfl)

@[simp, grind =] theorem vecBilateralShift_single (k : ℤ) (v : H) :
    vecBilateralShift H (_root_.lp.single 2 k v) = _root_.lp.single 2 (k + 1) v := by
  ext m; rw [vecBilateralShift_apply, _root_.lp.coeFn_single, _root_.lp.coeFn_single]
  by_cases h : m = k + 1
  · subst h; simp
  · simp [h, show m - 1 ≠ k from fun h' ↦ h (eq_add_of_sub_eq h')]

@[simp, grind =] theorem vecBilateralShift_symm_single (k : ℤ) (v : H) :
    (vecBilateralShift H).symm (_root_.lp.single 2 k v) = _root_.lp.single 2 (k - 1) v := by
  apply (vecBilateralShift H).injective
  rw [LinearIsometryEquiv.apply_symm_apply, vecBilateralShift_single, sub_add_cancel]

/-- On a complete complex Hilbert space `H`, the Hilbert-space adjoint of `vecBilateralShift H` is
its inverse `(vecBilateralShift H).symm`. -/
@[simp] theorem adjoint_vecBilateralShift [CompleteSpace H] :
    ((vecBilateralShift H).toLinearIsometry.toContinuousLinearMap)† =
      (vecBilateralShift H).symm.toLinearIsometry.toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ η
  conv_rhs => rw [← (vecBilateralShift H).apply_symm_apply ξ]
  exact ((vecBilateralShift H).inner_map_map _ η).symm

/-- On a complete complex Hilbert space `H`, the operator `⋆`-adjoint of `vecBilateralShift H` is
its inverse `(vecBilateralShift H).symm`. -/
@[simp] theorem star_vecBilateralShift [CompleteSpace H] :
    star ((vecBilateralShift H).toLinearIsometry.toContinuousLinearMap) =
      (vecBilateralShift H).symm.toLinearIsometry.toContinuousLinearMap :=
  (ContinuousLinearMap.star_eq_adjoint _).trans adjoint_vecBilateralShift

end VecBilateralShift

section VecHardyEmbed

private theorem injOn_toNat_nonneg : ({k : ℤ | 0 ≤ k}).InjOn Int.toNat := fun a ha b hb hab ↦ by
  have ha' := Int.toNat_of_nonneg ha; have hb' := Int.toNat_of_nonneg hb; omega

private theorem memℓp_vecHardyEmbed {H : Type u} [NormedAddCommGroup H]
    (ξ : lp (fun _ : ℕ ↦ H) 2) : Memℓp (fun k : ℤ ↦ if 0 ≤ k then ξ k.toNat else 0) 2 := by
  have heq : ({k : ℤ | 0 ≤ k}).indicator (⇑ξ ∘ Int.toNat) =
      fun k : ℤ ↦ if 0 ≤ k then ξ k.toNat else 0 := by ext k; by_cases hk : 0 ≤ k <;> simp [hk]
  exact heq ▸ (_root_.lp.memℓp ξ).indicator_comp injOn_toNat_nonneg

/-- Canonical isometric Hardy inclusion `ℓ²(ℕ, H) →ₗᵢ[ℂ] ℓ²(ℤ, H)` extending a sequence on `ℕ`
by `0` on negative integer coordinates. -/
def vecHardyEmbed (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    lp (fun _ : ℕ ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2 where
  toFun ξ := ⟨fun k : ℤ ↦ if 0 ≤ k then ξ k.toNat else 0, memℓp_vecHardyEmbed ξ⟩
  map_add' _ _ := by
    ext k; simp only [FunLike.coe_add, Pi.add_apply]; by_cases hk : 0 ≤ k <;> simp [hk]
  map_smul' _ _ := by
    ext k; simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
    by_cases hk : 0 ≤ k <;> simp [hk]
  norm_map' ξ :=
    let emb : lp (fun _ : ℤ ↦ H) 2 :=
      ⟨fun k : ℤ ↦ if 0 ≤ k then ξ k.toNat else 0, memℓp_vecHardyEmbed ξ⟩
    le_antisymm
      (_root_.lp.norm_le_of_forall_eq_indicator_comp (s := {k : ℤ | 0 ≤ k})
        (g := Int.toNat) injOn_toNat_nonneg fun k ↦ by
          change emb k = _; by_cases hk : 0 ≤ k <;> simp [emb, hk])
      (_root_.lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun n : ℕ ↦ (n : ℤ)) Nat.cast_injective.injOn fun _ ↦ by simp)

/-- Bounded linear Hardy inclusion `ℓ²(ℕ, H) →L[ℂ] ℓ²(ℤ, H)` underlying
`PaperLib.lp.vecHardyEmbed H`. -/
def vecHardyEmbedCLM (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2 :=
  (vecHardyEmbed H).toContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definitional equality `vecHardyEmbedCLM H = (vecHardyEmbed H).toContinuousLinearMap`. -/
theorem vecHardyEmbedCLM_def :
    vecHardyEmbedCLM H = (vecHardyEmbed H).toContinuousLinearMap := (rfl)

@[simp, grind =] theorem vecHardyEmbed_apply (ξ : lp (fun _ : ℕ ↦ H) 2) (k : ℤ) :
    vecHardyEmbed H ξ k = if 0 ≤ k then ξ k.toNat else 0 := (rfl)

@[simp, grind =] theorem vecHardyEmbedCLM_apply (ξ : lp (fun _ : ℕ ↦ H) 2) (k : ℤ) :
    vecHardyEmbedCLM H ξ k = if 0 ≤ k then ξ k.toNat else 0 := (rfl)

@[simp, grind =] theorem vecHardyEmbed_single (n : ℕ) (v : H) :
    vecHardyEmbed H (_root_.lp.single 2 n v) = _root_.lp.single 2 (n : ℤ) v := by
  ext k; rw [vecHardyEmbed_apply, _root_.lp.coeFn_single]
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, _root_.lp.coeFn_single]
    by_cases hkn : k = (n : ℤ)
    · subst hkn; simp
    · simp [hkn, show k.toNat ≠ n by omega]
  · rw [ite_eq_right hk]; simp [show k ≠ (n : ℤ) by omega]

@[simp, grind =] theorem vecHardyEmbedCLM_single (n : ℕ) (v : H) :
    vecHardyEmbedCLM H (_root_.lp.single 2 n v) = _root_.lp.single 2 (n : ℤ) v :=
  vecHardyEmbed_single n v

/-- Coordinate evaluation of `(vecHardyEmbedCLM H)†`: restricting a bilateral sequence to `ℕ`. -/
@[simp, grind =] theorem adjoint_vecHardyEmbedCLM_apply [CompleteSpace H]
    (η : lp (fun _ : ℤ ↦ H) 2) (n : ℕ) :
    ((vecHardyEmbedCLM H)†) η n = η (n : ℤ) :=
  ext_inner_left ℂ fun v ↦
    (_root_.lp.inner_single_left (G := fun _ : ℕ ↦ H) n v (((vecHardyEmbedCLM H)†) η)).symm.trans
      <| by
      rw [ContinuousLinearMap.adjoint_inner_right, vecHardyEmbedCLM_single,
        _root_.lp.inner_single_left]

/-- Isometric identity `(vecHardyEmbedCLM H)† ∘L vecHardyEmbedCLM H = 1` (`J^* J = I`). -/
@[simp] theorem adjoint_vecHardyEmbedCLM_comp_self [CompleteSpace H] :
    (vecHardyEmbedCLM H)† ∘L vecHardyEmbedCLM H = 1 := by ext ξ n; simp

/-- Shift intertwining `U ∘L J = J ∘L S` between `vecBilateralShift H` and `CStarAlgebra.shiftOp H`
along `vecHardyEmbedCLM H`. -/
theorem vecBilateralShift_comp_vecHardyEmbedCLM :
    (vecBilateralShift H).toLinearIsometry.toContinuousLinearMap ∘L vecHardyEmbedCLM H =
      vecHardyEmbedCLM H ∘L CStarAlgebra.shiftOp H := by
  ext ξ k
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, vecBilateralShift_apply, vecHardyEmbedCLM_apply]
  by_cases hk1 : 0 ≤ k - 1
  · rw [ite_eq_left hk1, ite_eq_left (by omega : 0 ≤ k),
      show k.toNat = (k - 1).toNat + 1 by omega, CStarAlgebra.shiftOp_apply_succ]
  · rw [ite_eq_right hk1]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0, show k.toNat = 0 by omega, CStarAlgebra.shiftOp_apply_zero]
    · rw [ite_eq_right hk0]

/-- Compressing `vecBilateralShift H` by `vecHardyEmbedCLM H` yields `CStarAlgebra.shiftOp H`
(`J^* U J = S`). -/
theorem adjoint_vecHardyEmbedCLM_comp_vecBilateralShift_comp_self [CompleteSpace H] :
    (vecHardyEmbedCLM H)† ∘L
      (vecBilateralShift H).toLinearIsometry.toContinuousLinearMap ∘L vecHardyEmbedCLM H =
      CStarAlgebra.shiftOp H := by
  rw [vecBilateralShift_comp_vecHardyEmbedCLM, ← ContinuousLinearMap.comp_assoc,
    adjoint_vecHardyEmbedCLM_comp_self]; rfl

end VecHardyEmbed

end PaperLib.lp

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

/-- Implicit-instance `DFunLike` lookup on `StarAlgHom` (matching `RingHom.instFunLike`), enabling
coercion and dot notation when carrier type parameters are inferred from the argument. -/
@[macro_inline]
local instance instStarAlgHomFunLikeImplicit {R A B : Type*}
    {_ : CommSemiring R} {_ : Semiring A} {_ : Algebra R A} {_ : Star A} {_ : Semiring B}
    {_ : Algebra R B} {_ : Star B} : DFunLike (A →⋆ₐ[R] B) A (fun _ ↦ B) :=
  @StarAlgHom.instFunLike R A B ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

open scoped PaperLib.AddGroupStarAlgebra

section BilateralShiftHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
private def bilateralShiftMonoidHom :
    Multiplicative ℤ →* (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) where
  toFun m :=
    (PaperLib.lp.vecBilateralShiftBy H m.toAdd).toLinearIsometry.toContinuousLinearMap
  map_one' := by ext ξ k; exact congrArg (⇑ξ) (sub_zero k)
  map_mul' a b := by ext ξ k; exact congrArg (⇑ξ) (sub_sub k a.toAdd b.toAdd).symm

private theorem bilateralShiftMonoidHom_apply_coord (n : ℤ) (ξ : lp (fun _ : ℤ ↦ H) 2) (k : ℤ) :
    bilateralShiftMonoidHom H (Multiplicative.ofAdd n) ξ k = ξ (k - n) := (rfl)

variable (H) in
private def ampliationRingHom :
    (H →L[ℂ] H) →+* (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) where
  toFun := lp.ampliation ℤ 2
  map_one' := lp.ampliation_one
  map_mul' := lp.ampliation_mul
  map_zero' := map_zero _
  map_add' := map_add _

private theorem commute_ampliation_bilateralShift (T : H →L[ℂ] H) (m : Multiplicative ℤ) :
    Commute (ampliationRingHom H T) (bilateralShiftMonoidHom H m) := by
  ext ξ k; simp [ampliationRingHom, bilateralShiftMonoidHom, PaperLib.lp.vecBilateralShiftBy]

end BilateralShiftHelpers

section LaurentAndToeplitz
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem star_bilateralShiftMonoidHom (n : ℤ) :
    star (bilateralShiftMonoidHom H (Multiplicative.ofAdd n)) =
      bilateralShiftMonoidHom H (Multiplicative.ofAdd (-n)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  have hsymm : bilateralShiftMonoidHom H (Multiplicative.ofAdd (-n)) ξ =
      (PaperLib.lp.vecBilateralShiftBy H n).symm ξ := by
    ext k; change ξ (k - -n) = ξ (k + n); rw [sub_neg_eq_add]
  rw [hsymm]; conv_rhs => rw [← (PaperLib.lp.vecBilateralShiftBy H n).apply_symm_apply ξ]
  exact ((PaperLib.lp.vecBilateralShiftBy H n).inner_map_map _ η).symm

section ElaborateLaurentSeqRep
attribute [-instance] lp.instModule lp.instNormedSpace in
/-- Unital `⋆`-algebra representation of operator-valued Laurent polynomials
`p : (H →L[ℂ] H)[T;T⁻¹]` as bounded bilateral Laurent operators on `lp (fun _ : ℤ ↦ H) 2`. -/
def laurentSeqRep :
    (H →L[ℂ] H)[T;T⁻¹] →⋆ₐ[ℂ] (lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2) :=
  { AddMonoidAlgebra.liftNCRingHom (ampliationRingHom H) (bilateralShiftMonoidHom H)
      commute_ampliation_bilateralShift with
    commutes' c := by
      change AddMonoidAlgebra.liftNCRingHom (ampliationRingHom H) (bilateralShiftMonoidHom H)
          commute_ampliation_bilateralShift (.single 0 (c • (1 : H →L[ℂ] H))) = c • 1
      rw [AddMonoidAlgebra.liftNCRingHom_single, ofAdd_zero, map_one, mul_one]
      change lp.ampliation ℤ 2 (c • (1 : H →L[ℂ] H)) = c • 1
      rw [map_smul, lp.ampliation_one]
    map_star' p := by
      let Φ := AddMonoidAlgebra.liftNCRingHom (ampliationRingHom H) (bilateralShiftMonoidHom H)
        commute_ampliation_bilateralShift
      change Φ (star p) = star (Φ p)
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ =>
        simp only [star_add, map_add, h₁, h₂, ContinuousLinearMap.star_eq_adjoint]
      | single n A =>
        rw [PaperLib.AddMonoidAlgebra.star_single_of_addGroup,
          AddMonoidAlgebra.liftNCRingHom_single,
          AddMonoidAlgebra.liftNCRingHom_single, star_mul, star_bilateralShiftMonoidHom]
        change lp.ampliation ℤ 2 (star A) *
            bilateralShiftMonoidHom H (Multiplicative.ofAdd (-n)) =
          bilateralShiftMonoidHom H (Multiplicative.ofAdd (-n)) * star (lp.ampliation ℤ 2 A)
        rw [lp.star_ampliation]
        exact commute_ampliation_bilateralShift (star A) (Multiplicative.ofAdd (-n)) }

end ElaborateLaurentSeqRep

private theorem laurentSeqRep_single_apply_coord (n : ℤ) (A : H →L[ℂ] H)
    (ξ : lp (fun _ : ℤ ↦ H) 2) (k : ℤ) :
    laurentSeqRep (.single n A) ξ k = A (ξ (k - n)) := by
  change (AddMonoidAlgebra.liftNCRingHom (ampliationRingHom H) (bilateralShiftMonoidHom H)
    commute_ampliation_bilateralShift (.single n A)) ξ k = A (ξ (k - n))
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp [ampliationRingHom, bilateralShiftMonoidHom, PaperLib.lp.vecBilateralShiftBy]

/-- On coordinate vectors in `lp (fun _ : ℤ ↦ H) 2`, the `(i, j)` block entry of `laurentSeqRep p`
is `p.coeff (i - j)`. -/
@[simp] theorem inner_single_laurentSeqRep_single (p : (H →L[ℂ] H)[T;T⁻¹]) (i j : ℤ) (v w : H) :
    ⟪lp.single 2 i v, laurentSeqRep p (lp.single 2 j w)⟫_ℂ = ⟪v, p.coeff (i - j) w⟫_ℂ := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [map_add, add_apply, inner_add_right, h₁, h₂, AddMonoidAlgebra.coeff_add, FunLike.coe_add,
      Pi.add_apply, add_apply, inner_add_right]
  | C_mul_T n A =>
    rw [← single_eq_C_mul_T, lp.inner_single_left, laurentSeqRep_single_apply_coord,
      lp.coeFn_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : i - n = j
    · rw [h]; simp [show n = i - j by omega]
    · rw [Pi.single_eq_of_ne h]; simp [show i - j ≠ n by omega]

/-- `laurentSeqRep` sends `T 1` to the vector-valued bilateral right shift
`PaperLib.lp.vecBilateralShift H`. -/
@[simp] theorem laurentSeqRep_T_one :
    laurentSeqRep (T 1 : (H →L[ℂ] H)[T;T⁻¹]) =
      (PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap := by
  ext ξ k; rw [T, laurentSeqRep_single_apply_coord, one_apply_eq_self]; rfl

/-- The bilateral Laurent `⋆`-representation `laurentSeqRep` is faithful (injective) on every
complete complex Hilbert space `H`. -/
theorem laurentSeqRep_injective : Function.Injective (laurentSeqRep (H := H)) := by
  intro p q hpq
  refine _root_.LaurentPolynomial.ext fun k ↦
    ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
  simpa [sub_zero] using congrArg (fun A : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2 ↦
    ⟪lp.single 2 k v, A (lp.single 2 0 w)⟫_ℂ) hpq

variable (H) in
private def scalarToOpLaurent : ℂ[T;T⁻¹] →⋆ₐ[ℂ] (H →L[ℂ] H)[T;T⁻¹] where
  toFun p := AddMonoidAlgebra.map (Algebra.linearMap ℂ (H →L[ℂ] H)).toAddMonoidHom p
  map_one' := _root_.LaurentPolynomial.ext fun k ↦ by
    rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply, ← map_one C, ← map_one C,
      C_apply, C_apply]
    split_ifs <;> simp
  map_mul' p q := map_mul (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℂ (H →L[ℂ] H))) p q
  map_zero' := by simp
  map_add' p q := AddMonoidAlgebra.map_add _ p q
  commutes' c := _root_.LaurentPolynomial.ext fun k ↦ by
    rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
      _root_.LaurentPolynomial.algebraMap_apply, _root_.LaurentPolynomial.algebraMap_apply,
      C_apply, C_apply]
    split_ifs <;> simp
  map_star' p := _root_.LaurentPolynomial.ext fun k ↦ by
    simp [Finsupp.mapRange_apply, Algebra.algebraMap_eq_smul_one, star_smul]

@[simp] private theorem coeff_scalarToOpLaurent (p : ℂ[T;T⁻¹]) (k : ℤ) :
    (scalarToOpLaurent H p).coeff k = p.coeff k • (1 : H →L[ℂ] H) := by
  change (AddMonoidAlgebra.map (Algebra.linearMap ℂ (H →L[ℂ] H)).toAddMonoidHom p).coeff k = _
  rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
  exact Algebra.algebraMap_eq_smul_one (p.coeff k)

/-- Scalar unital `⋆`-algebra representation `ℂ[T;T⁻¹] →⋆ₐ[ℂ] ℬ(ℓ²(ℤ, ℂ))` sending `T 1` to the
bilateral shift `PaperLib.lp.vecBilateralShift ℂ`. -/
def scalarLaurentSeqRep :
    ℂ[T;T⁻¹] →⋆ₐ[ℂ] (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
  laurentSeqRep.comp (scalarToOpLaurent ℂ)

private theorem scalarLaurentSeqRep_eq (p : ℂ[T;T⁻¹]) :
    scalarLaurentSeqRep p = laurentSeqRep (scalarToOpLaurent ℂ p) := (rfl)

@[simp] theorem scalarLaurentSeqRep_C (c : ℂ) :
    scalarLaurentSeqRep (C c) = c • 1 := by
  rw [C_eq_algebraMap, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]

/-- `scalarLaurentSeqRep` sends `T 1` to the bilateral shift `PaperLib.lp.vecBilateralShift ℂ`. -/
@[simp] theorem scalarLaurentSeqRep_T_one :
    scalarLaurentSeqRep (T 1) =
      (PaperLib.lp.vecBilateralShift ℂ).toLinearIsometry.toContinuousLinearMap := by
  ext ξ k
  have h1 : scalarToOpLaurent ℂ (T 1) = .single 1 (1 : ℂ →L[ℂ] ℂ) :=
    _root_.LaurentPolynomial.ext fun m ↦ by
      rw [coeff_scalarToOpLaurent, T_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
  rw [scalarLaurentSeqRep_eq, h1, laurentSeqRep_single_apply_coord]; rfl

/-- Matrix coefficients of `scalarLaurentSeqRep` in the standard coordinate basis of `ℓ²(ℤ, ℂ)`. -/
@[simp] theorem inner_single_scalarLaurentSeqRep_single (p : ℂ[T;T⁻¹]) (i j : ℤ) (v w : ℂ) :
    ⟪lp.single 2 i v, scalarLaurentSeqRep p (lp.single 2 j w)⟫_ℂ =
      ⟪v, p.coeff (i - j) * w⟫_ℂ := by
  rw [scalarLaurentSeqRep_eq, inner_single_laurentSeqRep_single, coeff_scalarToOpLaurent]; rfl

/-- The bilateral Laurent representation `scalarLaurentSeqRep` is faithful (injective). -/
theorem scalarLaurentSeqRep_injective : Function.Injective scalarLaurentSeqRep := by
  intro p q hpq; ext k
  have h := congrArg (fun A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦
    ⟪lp.single 2 k (1 : ℂ), A (lp.single 2 0 (1 : ℂ))⟫_ℂ) hpq
  simpa using h

/-! #### Toeplitz Compression Operators on `ℓ²(ℕ, H)` -/

/-- Toeplitz sequence operator `toeplitzSeqOp p : ℓ²(ℕ, H) →L[ℂ] ℓ²(ℕ, H)` associated to an
operator-valued Laurent polynomial `p : (H →L[ℂ] H)[T;T⁻¹]`, constructed by compressing
`laurentSeqRep p` to nonnegative indices. -/
def toeplitzSeqOp :
    (H →L[ℂ] H)[T;T⁻¹] →ₗ[ℂ] (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) where
  toFun p :=
    (PaperLib.lp.vecHardyEmbedCLM H)† ∘L laurentSeqRep p ∘L PaperLib.lp.vecHardyEmbedCLM H
  map_add' _ _ := by simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' _ _ := by simp [ContinuousLinearMap.smul_comp]

/-- Compression formula `T_p = J^* L_p J` expressing `toeplitzSeqOp p` via `laurentSeqRep p` and
`PaperLib.lp.vecHardyEmbedCLM H`. -/
theorem toeplitzSeqOp_eq_compress (p : (H →L[ℂ] H)[T;T⁻¹]) :
    toeplitzSeqOp p =
      (PaperLib.lp.vecHardyEmbedCLM H)† ∘L laurentSeqRep p ∘L PaperLib.lp.vecHardyEmbedCLM H :=
  (rfl)

/-- On coordinate vectors in `lp (fun _ : ℕ ↦ H) 2`, the `(i, j)` block Toeplitz matrix entry of
`toeplitzSeqOp p` is `p.coeff ((i : ℤ) - (j : ℤ))`. -/
@[simp] theorem inner_single_toeplitzSeqOp_single
    (p : (H →L[ℂ] H)[T;T⁻¹]) (i j : ℕ) (v w : H) :
    ⟪lp.single 2 i v, toeplitzSeqOp p (lp.single 2 j w)⟫_ℂ =
      ⟪v, p.coeff ((i : ℤ) - (j : ℤ)) w⟫_ℂ := by
  rw [toeplitzSeqOp_eq_compress, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, PaperLib.lp.vecHardyEmbedCLM_single,
    PaperLib.lp.vecHardyEmbedCLM_single, inner_single_laurentSeqRep_single]

/-- The Hilbert-space adjoint of `toeplitzSeqOp p` is `toeplitzSeqOp (star p)`. -/
@[simp] theorem adjoint_toeplitzSeqOp (p : (H →L[ℂ] H)[T;T⁻¹]) :
    (toeplitzSeqOp p)† = toeplitzSeqOp (star p) := by
  change ((PaperLib.lp.vecHardyEmbedCLM H)† ∘L laurentSeqRep p ∘L
      PaperLib.lp.vecHardyEmbedCLM H)† =
    (PaperLib.lp.vecHardyEmbedCLM H)† ∘L laurentSeqRep (star p) ∘L
      PaperLib.lp.vecHardyEmbedCLM H
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    ContinuousLinearMap.comp_assoc]

/-- Under `PaperLib.AddGroupStarAlgebra`, `star (toeplitzSeqOp p) = toeplitzSeqOp (star p)`. -/
@[simp] theorem star_toeplitzSeqOp (p : (H →L[ℂ] H)[T;T⁻¹]) :
    star (toeplitzSeqOp p) = toeplitzSeqOp (star p) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (adjoint_toeplitzSeqOp p)

/-- `toeplitzSeqOp` is injective on `(H →L[ℂ] H)[T;T⁻¹]`. -/
theorem toeplitzSeqOp_injective :
    Function.Injective (toeplitzSeqOp :
      (H →L[ℂ] H)[T;T⁻¹] → lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) := by
  intro p q hpq
  refine _root_.LaurentPolynomial.ext fun k ↦
    ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
  have h (i j : ℕ) :
      ⟪v, p.coeff ((i : ℤ) - (j : ℤ)) w⟫_ℂ = ⟪v, q.coeff ((i : ℤ) - (j : ℤ)) w⟫_ℂ := by
    simpa using congrArg (fun A : _ →L[ℂ] _ ↦ ⟪lp.single 2 i v, A (lp.single 2 j w)⟫_ℂ) hpq
  exact if hk : 0 ≤ k then (show (k.toNat : ℤ) - (0 : ℤ) = k by omega) ▸ h k.toNat 0
    else (show (0 : ℤ) - ((-k).toNat : ℤ) = k by omega) ▸ h 0 (-k).toNat

/-- **Hardy intertwining for analytic Laurent symbols**: if `q` has no strictly negative modes
(`∀ k < 0, q.coeff k = 0`), then `laurentSeqRep q` leaves the Hardy subspace invariant and
intertwines `PaperLib.lp.vecHardyEmbedCLM H` with `toeplitzSeqOp q` (`L_q J = J T_q`). -/
theorem laurentSeqRep_comp_vecHardyEmbedCLM_of_coeff_neg_eq_zero
    {q : (H →L[ℂ] H)[T;T⁻¹]} (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    laurentSeqRep q ∘L PaperLib.lp.vecHardyEmbedCLM H =
      PaperLib.lp.vecHardyEmbedCLM H ∘L toeplitzSeqOp q := by
  ext ξ k
  change laurentSeqRep q (PaperLib.lp.vecHardyEmbedCLM H ξ) k =
    PaperLib.lp.vecHardyEmbedCLM H
      (((PaperLib.lp.vecHardyEmbedCLM H)†) (laurentSeqRep q (PaperLib.lp.vecHardyEmbedCLM H ξ))) k
  rw [PaperLib.lp.vecHardyEmbedCLM_apply]
  split_ifs with hk
  · rw [PaperLib.lp.adjoint_vecHardyEmbedCLM_apply, Int.toNat_of_nonneg hk]
  · conv_lhs => rw [(AddMonoidAlgebra.sum_coeff_single q).symm]
    rw [Finsupp.sum, map_sum, sum_apply, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : 0 ≤ m := by
      by_contra hm_neg; exact (Finsupp.mem_support_iff.mp hm) (hq m (lt_of_not_ge hm_neg))
    rw [laurentSeqRep_single_apply_coord, PaperLib.lp.vecHardyEmbedCLM_apply,
      ite_eq_right (show ¬ (0 ≤ k - m) by omega), map_zero]

/-- **Exact analytic multiplicativity of Toeplitz operators**: if `q` has no strictly negative
modes (`∀ k < 0, q.coeff k = 0`), then
`toeplitzSeqOp p ∘L toeplitzSeqOp q = toeplitzSeqOp (p * q)`
for every `p : (H →L[ℂ] H)[T;T⁻¹]`. -/
theorem toeplitzSeqOp_comp_of_coeff_neg_eq_zero (p : (H →L[ℂ] H)[T;T⁻¹])
    {q : (H →L[ℂ] H)[T;T⁻¹]} (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    toeplitzSeqOp p ∘L toeplitzSeqOp q = toeplitzSeqOp (p * q) := by
  rw [toeplitzSeqOp_eq_compress p, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← laurentSeqRep_comp_vecHardyEmbedCLM_of_coeff_neg_eq_zero hq,
    ← ContinuousLinearMap.comp_assoc (laurentSeqRep p), ← ContinuousLinearMap.mul_def, ← map_mul,
    ← toeplitzSeqOp_eq_compress (p * q)]

/-- **Left co-analytic multiplicativity of Toeplitz operators**: if `q` has no strictly negative
modes (`∀ k < 0, q.coeff k = 0`), then
`toeplitzSeqOp (star q) ∘L toeplitzSeqOp p = toeplitzSeqOp (star q * p)` for every
`p : (H →L[ℂ] H)[T;T⁻¹]`. -/
theorem toeplitzSeqOp_star_comp_of_coeff_neg_eq_zero (p : (H →L[ℂ] H)[T;T⁻¹])
    {q : (H →L[ℂ] H)[T;T⁻¹]} (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    toeplitzSeqOp (star q) ∘L toeplitzSeqOp p = toeplitzSeqOp (star q * p) := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, adjoint_toeplitzSeqOp, adjoint_toeplitzSeqOp,
    star_star, toeplitzSeqOp_comp_of_coeff_neg_eq_zero (star p) hq, adjoint_toeplitzSeqOp,
    star_mul, star_star]

/-- For an analytic operator Laurent polynomial `q` (`∀ k < 0, q.coeff k = 0`),
`toeplitzSeqOp (star q) ∘L toeplitzSeqOp q = toeplitzSeqOp (star q * q)`. -/
theorem toeplitzSeqOp_star_comp_self_of_coeff_neg_eq_zero {q : (H →L[ℂ] H)[T;T⁻¹]}
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    toeplitzSeqOp (star q) ∘L toeplitzSeqOp q = toeplitzSeqOp (star q * q) :=
  toeplitzSeqOp_comp_of_coeff_neg_eq_zero (star q) hq

/-- For any operator polynomial `q : (H →L[ℂ] H)[X]`, `toeplitzSeqOp (star q.toLaurent)` composed
with `toeplitzSeqOp q.toLaurent` equals `toeplitzSeqOp (star q.toLaurent * q.toLaurent)`. -/
theorem toeplitzSeqOp_toLaurent_star_comp_self (q : (H →L[ℂ] H)[X]) :
    toeplitzSeqOp (star q.toLaurent) ∘L toeplitzSeqOp q.toLaurent =
      toeplitzSeqOp (star q.toLaurent * q.toLaurent) := by
  refine toeplitzSeqOp_star_comp_self_of_coeff_neg_eq_zero fun k hk ↦ ?_
  rw [← Finsupp.notMem_support_iff, support_coeff_toLaurent]; intro hmem
  rcases Finset.mem_map.mp hmem with ⟨n, _, hnk⟩
  change (n : ℤ) = k at hnk; omega

private theorem coeff_C_of_neg {R : Type*} [Semiring R] (a : R) {k : ℤ} (hk : k < 0) :
    (C a : R[T;T⁻¹]).coeff k = 0 := by rw [C_apply]; exact ite_eq_right (by omega)

private theorem coeff_T_nonneg_of_neg {R : Type*} [Semiring R] {m k : ℤ} (hm : 0 ≤ m) (hk : k < 0) :
    (T m : R[T;T⁻¹]).coeff k = 0 := by rw [T_apply]; exact ite_eq_right (by omega)

/-- `toeplitzSeqOp` maps a constant Laurent polynomial `C A` to the block-diagonal amplification
`lp.ampliation ℕ 2 A`. -/
@[simp] theorem toeplitzSeqOp_C (A : H →L[ℂ] H) :
    toeplitzSeqOp (C A) = lp.ampliation ℕ 2 A := by
  ext ξ n
  change ((PaperLib.lp.vecHardyEmbedCLM H)†)
      (laurentSeqRep (C A) (PaperLib.lp.vecHardyEmbedCLM H ξ)) n = _
  rw [← single_eq_C, PaperLib.lp.adjoint_vecHardyEmbedCLM_apply, laurentSeqRep_single_apply_coord,
    sub_zero, PaperLib.lp.vecHardyEmbedCLM_apply, ite_eq_left (Nat.cast_nonneg n),
    Int.toNat_natCast, lp.ampliation_apply_apply]

/-- `toeplitzSeqOp` maps `T 1` to the unilateral right shift `CStarAlgebra.shiftOp H`. -/
@[simp] theorem toeplitzSeqOp_T_one :
    toeplitzSeqOp (T 1 : (H →L[ℂ] H)[T;T⁻¹]) = CStarAlgebra.shiftOp H := by
  rw [toeplitzSeqOp_eq_compress, laurentSeqRep_T_one,
    PaperLib.lp.adjoint_vecHardyEmbedCLM_comp_vecBilateralShift_comp_self]

/-- `toeplitzSeqOp` maps `T (n : ℤ)` (`n : ℕ`) to `CStarAlgebra.shiftOp H ^ n`. -/
@[simp] theorem toeplitzSeqOp_T_natCast (n : ℕ) :
    toeplitzSeqOp (T (n : ℤ) : (H →L[ℂ] H)[T;T⁻¹]) = CStarAlgebra.shiftOp H ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, T_zero, pow_zero, ← map_one C, toeplitzSeqOp_C, lp.ampliation_one]
  | succ m ih =>
    have hT : (T ((m + 1 : ℕ) : ℤ) : (H →L[ℂ] H)[T;T⁻¹]) = T 1 * T (m : ℤ) := by
      rw [← T_add, add_comm, Nat.cast_add, Nat.cast_one]
    rw [hT, pow_succ', ← toeplitzSeqOp_comp_of_coeff_neg_eq_zero (T 1)
      (fun _ ↦ coeff_T_nonneg_of_neg (Nat.cast_nonneg m)), toeplitzSeqOp_T_one, ih]; rfl

/-- `toeplitzSeqOp` maps `T (-(n : ℤ))` (`n : ℕ`) to `CStarAlgebra.shiftAdjOp H ^ n`. -/
@[simp] theorem toeplitzSeqOp_T_neg_natCast (n : ℕ) :
    toeplitzSeqOp (T (-(n : ℤ)) : (H →L[ℂ] H)[T;T⁻¹]) = CStarAlgebra.shiftAdjOp H ^ n := by
  rw [← star_T, ← star_toeplitzSeqOp, toeplitzSeqOp_T_natCast, star_pow,
    CStarAlgebra.star_shiftOp]

/-- Finite unilateral-shift expansion of `toeplitzSeqOp p` on `ℓ²(ℕ, H)`: `toeplitzSeqOp p`
decomposes over `p.coeff.support` into powers `CStarAlgebra.shiftOp H ^ k.toNat` for `0 ≤ k` and
`CStarAlgebra.shiftAdjOp H ^ (-k).toNat` for `k < 0` composed with constant diagonal operators
`lp.ampliation ℕ 2 (p.coeff k)`. -/
theorem toeplitzSeqOp_eq_sum (p : (H →L[ℂ] H)[T;T⁻¹]) :
    toeplitzSeqOp p = ∑ k ∈ p.coeff.support,
      if 0 ≤ k then (CStarAlgebra.shiftOp H ^ k.toNat) ∘L lp.ampliation ℕ 2 (p.coeff k)
      else lp.ampliation ℕ 2 (p.coeff k) ∘L (CStarAlgebra.shiftAdjOp H ^ (-k).toNat) := by
  conv_lhs => rw [(AddMonoidAlgebra.sum_coeff_single p).symm, Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [single_eq_C_mul_T]
  by_cases hk : 0 ≤ k
  · have hT : (T k : (H →L[ℂ] H)[T;T⁻¹]) = T (k.toNat : ℤ) :=
      congrArg T (Int.toNat_of_nonneg hk).symm
    rw [ite_eq_left hk, hT, ← (commute_T _ (C (p.coeff k))).eq,
      ← toeplitzSeqOp_comp_of_coeff_neg_eq_zero _ (fun _ ↦ coeff_C_of_neg _),
      toeplitzSeqOp_T_natCast, toeplitzSeqOp_C]
  · have hT : (T k : (H →L[ℂ] H)[T;T⁻¹]) = T (-((-k).toNat : ℤ)) := congrArg T (by omega)
    have hC : (C (p.coeff k) : (H →L[ℂ] H)[T;T⁻¹]) = star (C (star (p.coeff k))) := by
      rw [star_C, star_star]
    rw [ite_eq_right hk, hT, hC,
      ← toeplitzSeqOp_star_comp_of_coeff_neg_eq_zero _ (fun _ ↦ coeff_C_of_neg _),
      ← hC, toeplitzSeqOp_C, toeplitzSeqOp_T_neg_natCast]

/-- **Brown–Halmos shift invariance**: `S^* T_p S = T_p` on `ℓ²(ℕ, H)` for every
`p : (H →L[ℂ] H)[T;T⁻¹]`. -/
theorem shiftAdjOp_comp_toeplitzSeqOp_comp_shiftOp (p : (H →L[ℂ] H)[T;T⁻¹]) :
    CStarAlgebra.shiftAdjOp H ∘L toeplitzSeqOp p ∘L CStarAlgebra.shiftOp H =
      toeplitzSeqOp p := by
  have hT1 : ∀ k : ℤ, k < 0 → (T 1 : (H →L[ℂ] H)[T;T⁻¹]).coeff k = 0 :=
    fun _ ↦ coeff_T_nonneg_of_neg zero_le_one
  rw [← CStarAlgebra.star_shiftOp, ← toeplitzSeqOp_T_one, star_toeplitzSeqOp,
    toeplitzSeqOp_comp_of_coeff_neg_eq_zero p hT1,
    toeplitzSeqOp_star_comp_of_coeff_neg_eq_zero (p * T 1) hT1,
    star_T, ← (commute_T 1 p).eq, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

/-- **Brown–Halmos shift invariance** in Hilbert-space adjoint form `(S)† ∘L T_p ∘L S = T_p`. -/
theorem adjoint_shiftOp_comp_toeplitzSeqOp_comp_shiftOp (p : (H →L[ℂ] H)[T;T⁻¹]) :
    (CStarAlgebra.shiftOp H)† ∘L toeplitzSeqOp p ∘L CStarAlgebra.shiftOp H =
      toeplitzSeqOp p := by
  rw [← ContinuousLinearMap.star_eq_adjoint, CStarAlgebra.star_shiftOp,
    shiftAdjOp_comp_toeplitzSeqOp_comp_shiftOp]

/-- An analytic operator Toeplitz operator (`∀ k < 0, q.coeff k = 0`) commutes with the unilateral
right shift `CStarAlgebra.shiftOp H` (`T_q S = S T_q`). -/
theorem toeplitzSeqOp_comp_shiftOp_of_coeff_neg_eq_zero {q : (H →L[ℂ] H)[T;T⁻¹]}
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    toeplitzSeqOp q ∘L CStarAlgebra.shiftOp H =
      CStarAlgebra.shiftOp H ∘L toeplitzSeqOp q := by
  rw [← toeplitzSeqOp_T_one,
    toeplitzSeqOp_comp_of_coeff_neg_eq_zero q (fun _ ↦ coeff_T_nonneg_of_neg zero_le_one),
    toeplitzSeqOp_comp_of_coeff_neg_eq_zero (T 1) hq, (commute_T 1 q).eq]

/-! #### Scalar Toeplitz Operators and Unitary Intertwining with `TauCeti.HardySpace` -/

/-- Scalar Toeplitz sequence operator map `ℂ[T;T⁻¹] →ₗ[ℂ] ℬ(ℓ²(ℕ, ℂ))`. -/
def scalarToeplitzSeqOp :
    ℂ[T;T⁻¹] →ₗ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  toeplitzSeqOp.comp (scalarToOpLaurent ℂ).toAlgHom.toLinearMap

private theorem scalarToeplitzSeqOp_eq (p : ℂ[T;T⁻¹]) :
    scalarToeplitzSeqOp p = toeplitzSeqOp (scalarToOpLaurent ℂ p) := (rfl)

/-- Matrix coefficients of `scalarToeplitzSeqOp p` on standard coordinate vectors in
`ℓ²(ℕ, ℂ)`. -/
@[simp] theorem inner_single_scalarToeplitzSeqOp_single (p : ℂ[T;T⁻¹]) (i j : ℕ) (v w : ℂ) :
    ⟪lp.single 2 i v, scalarToeplitzSeqOp p (lp.single 2 j w)⟫_ℂ =
      ⟪v, p.coeff ((i : ℤ) - (j : ℤ)) * w⟫_ℂ := by
  rw [scalarToeplitzSeqOp_eq, inner_single_toeplitzSeqOp_single, coeff_scalarToOpLaurent]; rfl

@[simp] theorem adjoint_scalarToeplitzSeqOp (p : ℂ[T;T⁻¹]) :
    (scalarToeplitzSeqOp p)† = scalarToeplitzSeqOp (star p) := by
  rw [scalarToeplitzSeqOp_eq, adjoint_toeplitzSeqOp, ← map_star, scalarToeplitzSeqOp_eq]

@[simp] theorem star_scalarToeplitzSeqOp (p : ℂ[T;T⁻¹]) :
    star (scalarToeplitzSeqOp p) = scalarToeplitzSeqOp (star p) :=
  (ContinuousLinearMap.star_eq_adjoint _).trans (adjoint_scalarToeplitzSeqOp p)

/-- Analytic multiplicativity for `scalarToeplitzSeqOp`. -/
theorem scalarToeplitzSeqOp_comp_of_coeff_neg_eq_zero (p : ℂ[T;T⁻¹]) {q : ℂ[T;T⁻¹]}
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    scalarToeplitzSeqOp p ∘L scalarToeplitzSeqOp q = scalarToeplitzSeqOp (p * q) := by
  rw [scalarToeplitzSeqOp_eq, scalarToeplitzSeqOp_eq, scalarToeplitzSeqOp_eq, map_mul]
  exact toeplitzSeqOp_comp_of_coeff_neg_eq_zero _ fun k hk ↦ by
    rw [coeff_scalarToOpLaurent, hq k hk, zero_smul]

/-- For an analytic scalar Laurent polynomial `q` (`∀ k < 0, q.coeff k = 0`),
`scalarToeplitzSeqOp (star q) ∘L scalarToeplitzSeqOp q = scalarToeplitzSeqOp (star q * q)`. -/
theorem scalarToeplitzSeqOp_star_comp_self_of_coeff_neg_eq_zero {q : ℂ[T;T⁻¹]}
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    scalarToeplitzSeqOp (star q) ∘L scalarToeplitzSeqOp q = scalarToeplitzSeqOp (star q * q) :=
  scalarToeplitzSeqOp_comp_of_coeff_neg_eq_zero (star q) hq

/-- For any scalar polynomial `q : ℂ[X]`, `scalarToeplitzSeqOp (star q.toLaurent)` composed with
`scalarToeplitzSeqOp q.toLaurent` equals `scalarToeplitzSeqOp (star q.toLaurent * q.toLaurent)`. -/
theorem scalarToeplitzSeqOp_toLaurent_star_comp_self (q : ℂ[X]) :
    scalarToeplitzSeqOp (star q.toLaurent) ∘L scalarToeplitzSeqOp q.toLaurent =
      scalarToeplitzSeqOp (star q.toLaurent * q.toLaurent) := by
  refine scalarToeplitzSeqOp_star_comp_self_of_coeff_neg_eq_zero fun k hk ↦ ?_
  rw [← Finsupp.notMem_support_iff, support_coeff_toLaurent]; intro hmem
  rcases Finset.mem_map.mp hmem with ⟨n, _, hnk⟩
  change (n : ℤ) = k at hnk; omega

private theorem ext_clm_of_inner_single_one
    {A B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (h : ∀ i j : ℕ, ⟪lp.single 2 i (1 : ℂ), A (lp.single 2 j (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 i (1 : ℂ), B (lp.single 2 j (1 : ℂ))⟫_ℂ) : A = B := by
  have hsingle (j : ℕ) : A (lp.single 2 j (1 : ℂ)) = B (lp.single 2 j (1 : ℂ)) := by
    ext i; simpa [lp.inner_single_left] using h i j
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hhasSum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  refine (hhasSum.mapL A).unique ((hhasSum.mapL B).congr_fun fun n ↦ ?_)
  have hsmul : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (ξ n) =
      (ξ n) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
    ext m; by_cases hmn : m = n <;> simp [hmn]
  change A (lp.single 2 n (ξ n)) = B (lp.single 2 n (ξ n))
  rw [hsmul, map_smul, map_smul, hsingle n]

/-- `scalarToeplitzSeqOp` maps `T (n : ℤ)` (`n : ℕ`) to `CStarAlgebra.shiftOp ℂ ^ n`. -/
@[simp] theorem scalarToeplitzSeqOp_T_natCast (n : ℕ) :
    scalarToeplitzSeqOp (T (n : ℤ)) = CStarAlgebra.shiftOp ℂ ^ n := by
  have hT : scalarToOpLaurent ℂ (T (n : ℤ)) = T (n : ℤ) := _root_.LaurentPolynomial.ext fun k ↦ by
    rw [coeff_scalarToOpLaurent, T_apply, T_apply]; split_ifs <;> simp
  rw [scalarToeplitzSeqOp_eq, hT, toeplitzSeqOp_T_natCast]

/-- `scalarToeplitzSeqOp` maps `T (-(n : ℤ))` (`n : ℕ`) to `star (CStarAlgebra.shiftOp ℂ ^ n)`. -/
@[simp] theorem scalarToeplitzSeqOp_T_neg_natCast (n : ℕ) :
    scalarToeplitzSeqOp (T (-(n : ℤ))) = star (CStarAlgebra.shiftOp ℂ ^ n) := by
  rw [← star_T, ← star_scalarToeplitzSeqOp, scalarToeplitzSeqOp_T_natCast]

@[simp] theorem scalarToeplitzSeqOp_C (c : ℂ) :
    scalarToeplitzSeqOp (C c) = c • 1 := by
  rw [C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, ← T_zero]
  simpa using congrArg (c • ·) (scalarToeplitzSeqOp_T_natCast 0)

/-- Embed a scalar Laurent polynomial `p : ℂ[T;T⁻¹]` into `L^∞(𝕋)` (`UnitAddCircle`) as the
trigonometric polynomial `∑ k, p_k • fourierLp ∞ k`. -/
@[expose]
def laurentToCircleLinf (p : ℂ[T;T⁻¹]) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  p.coeff.sum fun k c ↦ c • AddCircle.fourierLp (T := 1) ∞ k

/-- Definitional formula for `laurentToCircleLinf`. -/
theorem laurentToCircleLinf_def (p : ℂ[T;T⁻¹]) :
    laurentToCircleLinf p = p.coeff.sum fun k c ↦ c • AddCircle.fourierLp (T := 1) ∞ k := (rfl)

@[simp, grind =] theorem laurentToCircleLinf_zero :
    laurentToCircleLinf (0 : ℂ[T;T⁻¹]) = 0 := by simp [laurentToCircleLinf_def]

@[simp, grind =] theorem laurentToCircleLinf_add (p q : ℂ[T;T⁻¹]) :
    laurentToCircleLinf (p + q) = laurentToCircleLinf p + laurentToCircleLinf q := by
  rw [laurentToCircleLinf_def, laurentToCircleLinf_def, laurentToCircleLinf_def,
    AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) fun _ _ _ ↦ add_smul _ _ _

@[simp, grind =] theorem laurentToCircleLinf_C_mul_T (c : ℂ) (k : ℤ) :
    laurentToCircleLinf (C c * T k) = c • AddCircle.fourierLp (T := 1) ∞ k := by
  rw [← single_eq_C_mul_T, laurentToCircleLinf_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun m x ↦ x • AddCircle.fourierLp (T := 1) ∞ m) (zero_smul _ _)]

@[simp, grind =] theorem laurentToCircleLinf_smul (c : ℂ) (p : ℂ[T;T⁻¹]) :
    laurentToCircleLinf (c • p) = c • laurentToCircleLinf p := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [smul_add, laurentToCircleLinf_add, laurentToCircleLinf_add, h₁, h₂, smul_add]
  | C_mul_T k a =>
    rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, laurentToCircleLinf_C_mul_T,
      laurentToCircleLinf_C_mul_T, mul_smul]

@[simp, grind =] theorem laurentToCircleLinf_C (c : ℂ) :
    laurentToCircleLinf (C c) = c • AddCircle.fourierLp (T := 1) ∞ 0 := by
  simpa using laurentToCircleLinf_C_mul_T c 0

@[simp, grind =] theorem laurentToCircleLinf_T (k : ℤ) :
    laurentToCircleLinf (T k : ℂ[T;T⁻¹]) = AddCircle.fourierLp (T := 1) ∞ k := by
  simpa using laurentToCircleLinf_C_mul_T 1 k

@[simp, grind =] theorem laurentToCircleLinf_star (p : ℂ[T;T⁻¹]) :
    laurentToCircleLinf (star p) = star (laurentToCircleLinf p) := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [star_add, laurentToCircleLinf_add, laurentToCircleLinf_add, star_add, h₁, h₂]
  | C_mul_T k c =>
    rw [star_mul, star_T, star_C, T_mul, laurentToCircleLinf_C_mul_T,
      laurentToCircleLinf_C_mul_T, star_smul, RCLike.star_def, TauCeti.star_fourierLp]

/-- The `k`-th Fourier coefficient of `laurentToCircleLinf p` is `p.coeff k`. -/
@[simp] theorem fourierCoeff_laurentToCircleLinf (p : ℂ[T;T⁻¹]) (k : ℤ) :
    AddCircle.fourierCoeff (laurentToCircleLinf p) k = p.coeff k := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [laurentToCircleLinf_add, AddCircle.fourierCoeff_congr_ae (Lp.coeFn_add _ _),
      AddCircle.fourierCoeff_add ((Lp.memLp _).integrable le_top) ((Lp.memLp _).integrable le_top),
      Pi.add_apply, h₁, h₂, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply]
  | C_mul_T n c =>
    rw [laurentToCircleLinf_C_mul_T, AddCircle.fourierCoeff_congr_ae (Lp.coeFn_smul c _),
      AddCircle.fourierCoeff_const_smul, TauCeti.fourierCoeff_fourierLp, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hnk : k = n
    · subst hnk; simp
    · simp [hnk]

/-- **Unitary intertwining with boundary Hardy-space Toeplitz operators**: conjugating
`TauCeti.toeplitz (laurentToCircleLinf p)` on `TauCeti.HardySpace` by `TauCeti.hardyBasis.repr`
yields `scalarToeplitzSeqOp p` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem conj_hardyBasis_repr_toeplitz_laurentToCircleLinf (p : ℂ[T;T⁻¹]) :
    TauCeti.hardyBasis.repr.toLinearIsometry.toContinuousLinearMap ∘L
      TauCeti.toeplitz (laurentToCircleLinf p) ∘L
        TauCeti.hardyBasis.repr.symm.toLinearIsometry.toContinuousLinearMap =
      scalarToeplitzSeqOp p := by
  refine ext_clm_of_inner_single_one fun i j ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.hardyBasis.repr_symm_single j, inner_single_scalarToeplitzSeqOp_single]
  conv_lhs => rw [(TauCeti.hardyBasis.repr_self i).symm]
  rw [TauCeti.hardyBasis.repr.inner_map_map, TauCeti.inner_hardyBasis_toeplitz_hardyBasis,
    fourierCoeff_laurentToCircleLinf]
  simp

/-- Coordinatewise intertwining of `TauCeti.toeplitz (laurentToCircleLinf p)` and
`scalarToeplitzSeqOp p` under `TauCeti.hardyBasis.repr`. -/
@[simp] theorem hardyBasis_repr_toeplitz_laurentToCircleLinf
    (p : ℂ[T;T⁻¹]) (f : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (laurentToCircleLinf p) f) =
      scalarToeplitzSeqOp p (TauCeti.hardyBasis.repr f) := by
  rw [← conj_hardyBasis_repr_toeplitz_laurentToCircleLinf]; simp

/-! ### 4. Three-Way Toeplitz Symbol Positivity `List.TFAE` -/

private theorem card_filter_sub_eq_of_natAbs_le {M : ℕ} {k : ℤ} (hk : k.natAbs ≤ M) :
    ((Finset.range M ×ˢ Finset.range M).filter fun ij : ℕ × ℕ ↦ (ij.1 : ℤ) - (ij.2 : ℤ) = k).card =
      M - k.natAbs := by
  by_cases hk0 : 0 ≤ k
  · set d : ℕ := k.natAbs
    rw [(Int.natAbs_of_nonneg hk0).symm]
    have hbij : (Finset.range (M - d)).image (fun j ↦ (j + d, j)) =
        (Finset.range M ×ˢ Finset.range M).filter
          fun ij : ℕ × ℕ ↦ (ij.1 : ℤ) - (ij.2 : ℤ) = (d : ℤ) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
        Prod.mk.injEq]
      exact ⟨by rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩,
        by rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨b, by omega, by omega, rfl⟩⟩
    rw [← hbij, Finset.card_image_of_injective _ fun _ _ hxy ↦ congrArg Prod.snd hxy,
      Finset.card_range]
  · set d : ℕ := k.natAbs
    rw [show k = -(d : ℤ) by omega]
    have hbij : (Finset.range (M - d)).image (fun i ↦ (i, i + d)) =
        (Finset.range M ×ˢ Finset.range M).filter
          fun ij : ℕ × ℕ ↦ (ij.1 : ℤ) - (ij.2 : ℤ) = -(d : ℤ) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
        Prod.mk.injEq]
      exact ⟨by rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩,
        by rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨a, by omega, rfl, by omega⟩⟩
    rw [← hbij, Finset.card_image_of_injective _ fun _ _ hxy ↦ congrArg Prod.fst hxy,
      Finset.card_range]

private theorem laurentSeqRep_nonneg_of_forall_unitCircleEval_nonneg
    {p : (H →L[ℂ] H)[T;T⁻¹]} (hp : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z) :
    0 ≤ laurentSeqRep p := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  have hsa_p : IsSelfAdjoint p :=
    (isSelfAdjoint_iff_forall_unitCircleEval p).mpr fun z hz ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hp z hz)).isSelfAdjoint
  have hsa : IsSelfAdjoint (laurentSeqRep p) := hsa_p.map laurentSeqRep
  have hadj : (laurentSeqRep p)† = laurentSeqRep p :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa
  refine ⟨hsa, fun ξ ↦ ?_⟩
  have hre_fin : ∀ s : Finset ℤ,
      0 ≤ (laurentSeqRep p).reApplyInnerSelf (∑ j ∈ s, lp.single 2 j (ξ j)) := fun s ↦ by
    set ξs : lp (fun _ : ℤ ↦ H) 2 := ∑ j ∈ s, lp.single 2 j (ξ j)
    have hsymm :
        (laurentSeqRep p).reApplyInnerSelf ξs = RCLike.re ⟪ξs, laurentSeqRep p ξs⟫_ℂ := by
      change RCLike.re ⟪laurentSeqRep p ξs, ξs⟫_ℂ = RCLike.re ⟪ξs, laurentSeqRep p ξs⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    rw [hsymm]
    let Kp : ℕ := p.coeff.support.sup Int.natAbs
    let Ks : ℕ := s.sup Int.natAbs
    let N : ℕ := Kp + 2 * Ks + 1
    have hN : 0 < N := Nat.succ_pos _
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hsupp : ∀ i ∈ s, ∀ j ∈ s, ∀ m ∈ p.coeff.support, |m - (i - j)| < (N : ℤ) :=
      fun i hi j hj m hm ↦ by
        have hm' := abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast Finset.le_sup hm :
          |m| ≤ (Kp : ℤ))
        have hi' := abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast Finset.le_sup hi :
          |i| ≤ (Ks : ℤ))
        have hj' := abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast Finset.le_sup hj :
          |j| ≤ (Ks : ℤ))
        have hN_eq : (N : ℤ) = (Kp : ℤ) + 2 * (Ks : ℤ) + 1 := by simp [N]
        rw [abs_lt]; omega
    have hexpand_ξs : ⟪ξs, laurentSeqRep p ξs⟫_ℂ =
        ∑ i ∈ s, ∑ j ∈ s, ⟪ξ i, p.coeff (i - j) (ξ j)⟫_ℂ := by
      dsimp only [ξs]; rw [map_sum, sum_inner]
      simp_rw [inner_sum, inner_single_laurentSeqRep_single]
    let F : Fin N → H := fun r ↦ ∑ j ∈ s, ((ω ^ (r : ℕ)) ^ j) • ξ j
    have hparseval : ⟪ξs, laurentSeqRep p ξs⟫_ℂ =
        ((N : ℝ)⁻¹ : ℂ) * ∑ r : Fin N, ⟪F r, unitCircleEval p (ω ^ (r : ℕ)) (F r)⟫_ℂ := by
      rw [hexpand_ξs]
      have hij : ∀ i ∈ s, ∀ j ∈ s,
          ⟪ξ i, p.coeff (i - j) (ξ j)⟫_ℂ = ((N : ℝ)⁻¹ : ℂ) * ∑ r : Fin N,
            ⟪((ω ^ (r : ℕ)) ^ i) • ξ i,
              unitCircleEval p (ω ^ (r : ℕ)) (((ω ^ (r : ℕ)) ^ j) • ξ j)⟫_ℂ :=
        fun i hi j hj ↦ by
          rw [← sum_rootsOfUnity_unitCircleEval p (i - j) hN (hsupp i hi j hj)]
          simp only [smul_apply, sum_apply, inner_smul_right, inner_sum, Finset.mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hzr : ‖ω ^ (r : ℕ)‖ = 1 := norm_rootOfUnity_pow N r
          have hzr0 : ω ^ (r : ℕ) ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hzr)
          change (N : ℂ)⁻¹ * (ω ^ (-((i - j) * (r : ℤ))) *
              ⟪ξ i, unitCircleEval p (ω ^ (r : ℕ)) (ξ j)⟫_ℂ) = _
          rw [map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def,
            star_zpow_of_norm_eq_one hzr, ← mul_assoc ((ω ^ (r : ℕ)) ^ (-i)), ← zpow_add₀ hzr0,
            ← zpow_natCast ω r, ← zpow_mul,
            show (r : ℤ) * (-i + j) = -((i - j) * (r : ℤ)) by ring]
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hij i hi j hj]
      simp_rw [← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [F]; rw [map_sum, sum_inner]; simp_rw [inner_sum]; exact Finset.sum_comm
    rw [hparseval, show RCLike.re (((N : ℝ)⁻¹ : ℂ) *
        ∑ r : Fin N, ⟪F r, unitCircleEval p (ω ^ (r : ℕ)) (F r)⟫_ℂ) =
        (N : ℝ)⁻¹ * ∑ r : Fin N, RCLike.re ⟪F r, unitCircleEval p (ω ^ (r : ℕ)) (F r)⟫_ℂ by
      simp [map_sum]]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun r _ ↦ ?_)
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (hp _ (norm_rootOfUnity_pow N r))).re_inner_nonneg_right (F r)
  have hcont :
      Continuous (fun η : lp (fun _ : ℤ ↦ H) 2 ↦ (laurentSeqRep p).reApplyInnerSelf η) := by
    change Continuous (fun η : lp (fun _ : ℤ ↦ H) 2 ↦ RCLike.re ⟪laurentSeqRep p η, η⟫_ℂ)
    fun_prop
  exact ge_of_tendsto'
    ((hcont.tendsto ξ).comp (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ)) hre_fin

private theorem unitCircleEval_nonneg_of_toeplitzSeqOp_nonneg
    {p : (H →L[ℂ] H)[T;T⁻¹]} (hT : 0 ≤ toeplitzSeqOp p) :
    ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z := by
  have hT_pos : (toeplitzSeqOp p).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hsa_p : IsSelfAdjoint p := by
    rw [isSelfAdjoint_iff]; apply toeplitzSeqOp_injective
    rw [← star_toeplitzSeqOp, hT_pos.isSelfAdjoint.star_eq]
  intro z hz
  have hz0 : z ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hz)
  have hsa_z : IsSelfAdjoint (unitCircleEval p z) :=
    (isSelfAdjoint_iff_forall_unitCircleEval p).mp hsa_p z hz
  have hadj_z : (unitCircleEval p z)† = unitCircleEval p z :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa_z
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨hsa_z, fun v ↦ ?_⟩
  have hsymm :
      (unitCircleEval p z).reApplyInnerSelf v = RCLike.re ⟪v, unitCircleEval p z v⟫_ℂ := by
    change RCLike.re ⟪unitCircleEval p z v, v⟫_ℂ = RCLike.re ⟪v, unitCircleEval p z v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj_z]
  rw [hsymm]
  let K : ℕ := p.coeff.support.sup Int.natAbs
  set A : ℝ := RCLike.re ⟪v, unitCircleEval p z v⟫_ℂ
  set B : ℝ := ∑ k ∈ p.coeff.support, (k.natAbs : ℝ) * RCLike.re (z ^ k * ⟪v, p.coeff k v⟫_ℂ)
  have hA_eq : A = ∑ k ∈ p.coeff.support, RCLike.re (z ^ k * ⟪v, p.coeff k v⟫_ℂ) := by
    simp only [A, unitCircleEval_def, Finsupp.sum, sum_apply, smul_apply, inner_sum, map_sum,
      inner_smul_right]
  have hcesaro : ∀ M : ℕ, K ≤ M → 0 ≤ (M : ℝ) * A - B := fun M hKM ↦ by
    let ξM : lp (fun _ : ℕ ↦ H) 2 := ∑ n ∈ Finset.range M, lp.single 2 n ((z ^ (-(n : ℤ))) • v)
    have hnonneg : 0 ≤ RCLike.re ⟪ξM, toeplitzSeqOp p ξM⟫_ℂ := hT_pos.re_inner_nonneg_right ξM
    have hsum_eq : ⟪ξM, toeplitzSeqOp p ξM⟫_ℂ =
        ∑ k ∈ p.coeff.support,
          (((M - k.natAbs : ℕ) : ℝ) : ℂ) * (z ^ k * ⟪v, p.coeff k v⟫_ℂ) := by
      dsimp only [ξM]; rw [map_sum, sum_inner]
      simp_rw [inner_sum, inner_single_toeplitzSeqOp_single]
      have hterm : ∀ i j : ℕ,
          ⟪(z ^ (-(i : ℤ))) • v, p.coeff ((i : ℤ) - (j : ℤ)) ((z ^ (-(j : ℤ))) • v)⟫_ℂ =
            ∑ k ∈ p.coeff.support,
              if (i : ℤ) - (j : ℤ) = k then z ^ k * ⟪v, p.coeff k v⟫_ℂ else 0 := fun i j ↦ by
        rw [map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def,
          star_zpow_of_norm_eq_one hz, neg_neg, ← mul_assoc, ← zpow_add₀ hz0, ← sub_eq_add_neg]
        by_cases hmem : (i : ℤ) - (j : ℤ) ∈ p.coeff.support
        · rw [Finset.sum_ite_eq p.coeff.support ((i : ℤ) - (j : ℤ))
            (fun k ↦ z ^ k * ⟪v, p.coeff k v⟫_ℂ), ite_eq_left hmem]
        · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show (i : ℤ) - (j : ℤ) ≠ k from fun h ↦
              hmem (h ▸ hk)],
            Finsupp.notMem_support_iff.mp hmem, zero_apply, inner_zero_right, mul_zero]
      simp_rw [hterm]; rw [← Finset.sum_product', Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_sub_eq_of_natAbs_le (le_trans (Finset.le_sup hk) hKM)]
      push_cast; rfl
    have hre_eq : RCLike.re ⟪ξM, toeplitzSeqOp p ξM⟫_ℂ = (M : ℝ) * A - B := by
      rw [hsum_eq, hA_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [RCLike.re_to_complex, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_sub (le_trans (Finset.le_sup hk) hKM)]
      ring
    rwa [hre_eq] at hnonneg
  by_contra hA_neg
  have hpos : 0 < -A := neg_pos.mpr (lt_of_not_ge hA_neg)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (K : ℝ) ((-B) / (-A)))
  have hKM : K ≤ M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM).le
  have hmul : -B < (M : ℝ) * (-A) := (div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hM)
  have hge := hcesaro M hKM
  linarith

/-- **Three-way symbol positivity equivalence (`List.TFAE`)** for operator-valued Laurent
polynomials `p : (H →L[ℂ] H)[T;T⁻¹]` on a complete complex Hilbert space `H`:
1. `0 ≤ unitCircleEval p z` for all `z : ℂ` with `‖z‖ = 1`;
2. `0 ≤ laurentSeqRep p` on `ℓ²(ℤ, H)`;
3. `0 ≤ toeplitzSeqOp p` on `ℓ²(ℕ, H)`. -/
theorem toeplitzSeqOp_nonneg_tfae (p : (H →L[ℂ] H)[T;T⁻¹]) :
    [∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z,
      0 ≤ laurentSeqRep p,
      0 ≤ toeplitzSeqOp p].TFAE := by
  tfae_have 1 → 2 := laurentSeqRep_nonneg_of_forall_unitCircleEval_nonneg
  tfae_have 2 → 3 := fun hL ↦ by
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at hL ⊢
    rw [toeplitzSeqOp_eq_compress]
    exact hL.adjoint_conj (PaperLib.lp.vecHardyEmbedCLM H)
  tfae_have 3 → 1 := unitCircleEval_nonneg_of_toeplitzSeqOp_nonneg
  tfae_finish

/-- `toeplitzSeqOp p` is nonnegative if and only if `unitCircleEval p z` is nonnegative at every
point of the unit circle. -/
theorem toeplitzSeqOp_nonneg_iff (p : (H →L[ℂ] H)[T;T⁻¹]) :
    0 ≤ toeplitzSeqOp p ↔ ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z :=
  (toeplitzSeqOp_nonneg_tfae p).out 3 1

section ScalarPositivity
open scoped ComplexOrder

private theorem unitCircleEval_scalarToOpLaurent (p : ℂ[T;T⁻¹]) (z : ℂ) :
    unitCircleEval (scalarToOpLaurent ℂ p) z =
      unitCircleEval p z • (1 : ℂ →L[ℂ] ℂ) := by
  induction p using _root_.LaurentPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    rw [map_add, unitCircleEval_add, unitCircleEval_add, h₁, h₂]
    exact (add_smul _ _ _).symm
  | C_mul_T k c =>
    have hmap : scalarToOpLaurent ℂ (C c * T k) = C (c • (1 : ℂ →L[ℂ] ℂ)) * T k :=
      _root_.LaurentPolynomial.ext fun m ↦ by
        rw [coeff_scalarToOpLaurent, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finsupp.single_apply]
        split_ifs <;> simp
    rw [hmap, unitCircleEval_C_mul_T, unitCircleEval_C_mul_T, smul_eq_mul, mul_smul]

private theorem smul_one_clm_nonneg_iff (w : ℂ) :
    0 ≤ w • (1 : ℂ →L[ℂ] ℂ) ↔ 0 ≤ w := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff]
  exact LinearMap.IsPositive.isPositive_smul_iff LinearMap.isPositive_one one_ne_zero

/-- **Scalar symbol positivity equivalence (`List.TFAE`)** for `p : ℂ[T;T⁻¹]`
(under `open scoped ComplexOrder`):
1. `(unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re` for all `z : ℂ` with `‖z‖ = 1`;
2. `0 ≤ unitCircleEval p z` in `ℂ` for all `z : ℂ` with `‖z‖ = 1`;
3. `0 ≤ scalarLaurentSeqRep p` on `ℓ²(ℤ, ℂ)`;
4. `0 ≤ scalarToeplitzSeqOp p` on `ℓ²(ℕ, ℂ)`. -/
theorem scalarToeplitzSeqOp_nonneg_tfae (p : ℂ[T;T⁻¹]) :
    [∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re,
      ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z,
      0 ≤ scalarLaurentSeqRep p,
      0 ≤ scalarToeplitzSeqOp p].TFAE := by
  have htfae := toeplitzSeqOp_nonneg_tfae (scalarToOpLaurent ℂ p)
  tfae_have 1 ↔ 2 := forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
    rw [Complex.nonneg_iff, eq_comm, and_comm]
  tfae_have 2 ↔ 3 := by
    refine Iff.trans ?_ (htfae.out 1 2)
    refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
    rw [unitCircleEval_scalarToOpLaurent, smul_one_clm_nonneg_iff]
  tfae_have 3 ↔ 4 := htfae.out 2 3
  tfae_finish

/-- `scalarToeplitzSeqOp p` is nonnegative if and only if `unitCircleEval p z` is real and
nonnegative on the unit circle. -/
theorem scalarToeplitzSeqOp_nonneg_iff (p : ℂ[T;T⁻¹]) :
    0 ≤ scalarToeplitzSeqOp p ↔
      ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re :=
  (scalarToeplitzSeqOp_nonneg_tfae p).out 4 1

end ScalarPositivity
end LaurentAndToeplitz
end PaperLib.LaurentPolynomial
