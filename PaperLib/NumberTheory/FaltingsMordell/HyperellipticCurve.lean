module

public import PaperLib.NumberTheory.FaltingsMordell.CurveFiniteness
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.FiniteChart
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Character
import TauCeti.FieldTheory.Galois.SquareRoot.Decomposition
import TauCeti.FieldTheory.Galois.SquareRoot.Involution
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# Hyperelliptic Curves and Faltings's Affine Finiteness Theorem

This module constructs the two-chart scheme model `hyperellipticCurve hf hd` of $y^2 = f(x)$ over
an arbitrary field `K`, proves its properness, smoothness, geometric integrality, genus formula
$g = \lfloor (\deg f - 1) / 2 \rfloor$, and injective affine rational-point map under standard Lean
axioms, and deduces Faltings's finiteness theorem for $\{(x, y) \in K^2 \mid y^2 = f(x)\}$ when
$\deg f \ge 5$ both conditionally under `HasFaltingsMordell K` (under standard Lean axioms) and
over algebraic number fields (`@[megatheorem_corollary]`).

## Main declarations

- `AlgebraicGeometry.affineHyperellipticPoints`, `AlgebraicGeometry.hyperellipticCurve`,
  `AlgebraicGeometry.genus_hyperellipticCurve`,
  `AlgebraicGeometry.smoothOfRelativeDimension_one_hyperellipticCurve`,
  `AlgebraicGeometry.geometricallyIntegral_hyperellipticCurve`,
  `AlgebraicGeometry.hyperellipticAffinePoint_injective`
- `AlgebraicGeometry.finite_rationalPoint_hyperellipticCurve`,
  `AlgebraicGeometry.finite_affineHyperellipticPoints_of_separable`,
  `AlgebraicGeometry.finite_affineHyperellipticPoints`, `AlgebraicGeometry.finite_isSquare_eval`,
  `AlgebraicGeometry.finite_affineHyperellipticPoints_of_numberField`,
  `AlgebraicGeometry.finite_isSquare_eval_of_numberField`
- `AlgebraicGeometry.genus_hyperellipticCurve_X_pow_six_add_one`,
  `AlgebraicGeometry.finite_affineHyperellipticPoints_X_pow_six_add_one_of_finite`,
  `AlgebraicGeometry.infinite_affineHyperellipticPoints_X_rat`,
  `AlgebraicGeometry.infinite_affineHyperellipticPoints_X_pow_six_rat`

## References

* John Cullinan, *On the Irreducibility of the Krawtchouck Polynomials*, arXiv:2212.07539 (2022)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial
open scoped IntermediateField TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Affine hyperelliptic point locus -/
/-- The set of affine `R`-rational points `{(x, y) ∈ R × R | y ^ 2 = f.eval x}` on $y^2 = f(x)$. -/
def affineHyperellipticPoints {R : Type*} [CommSemiring R] (f : Polynomial R) : Set (R × R) :=
  {p : R × R | p.2 ^ 2 = f.eval p.1}

/-- Unfolding equality for `affineHyperellipticPoints`. -/
theorem affineHyperellipticPoints_def {R : Type*} [CommSemiring R] (f : Polynomial R) :
    affineHyperellipticPoints f = {p : R × R | p.2 ^ 2 = f.eval p.1} := by rfl

@[simp, grind =]
theorem mem_affineHyperellipticPoints_iff {R : Type*} [CommSemiring R] {f : Polynomial R}
    {p : R × R} : p ∈ affineHyperellipticPoints f ↔ p.2 ^ 2 = f.eval p.1 := by rfl

/-- First-coordinate projection of `affineHyperellipticPoints f` onto square values of `f`. -/
theorem fst_image_affineHyperellipticPoints {R : Type*} [CommSemiring R] (f : Polynomial R) :
    Prod.fst '' affineHyperellipticPoints f = {x : R | IsSquare (f.eval x)} := by
  ext x; exact ⟨fun ⟨⟨_, b⟩, hab, rfl⟩ ↦ ⟨b, by simpa [sq] using hab.symm⟩,
    fun ⟨b, hb⟩ ↦ ⟨(x, b), by simpa [sq] using hb.symm, rfl⟩⟩

/-! ### 2. Internal polynomial reversal and plane-chart helpers -/
private theorem algHom_aeval_eq {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (ψ : A →ₐ[R] B) (a : A) (p : Polynomial R) :
    ψ (Polynomial.aeval a p) = Polynomial.aeval (ψ a) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial n c => simp [aeval_monomial]

private theorem eq_reverse_reverse_mul_pow_natTrailingDegree {K : Type*} [Field K]
    (p : Polynomial K) : p = p.reverse.reverse * X ^ p.natTrailingDegree := by
  calc p = reflect p.natDegree (reflect p.natDegree p) := reflect_reflect.symm
    _ = reflect (p.reverse.natDegree + p.natTrailingDegree) (p.reverse * 1) := by
        rw [mul_one, ← reverse, ← natDegree_eq_reverse_natDegree_add_natTrailingDegree]
    _ = p.reverse.reverse * X ^ p.natTrailingDegree := by
        rw [reflect_mul _ _ le_rfl (by simp), ← reverse, reflect_one]

private theorem squarefree_reverse {K : Type*} [Field K] {p : Polynomial K} (hp : Squarefree p) :
    Squarefree p.reverse := by
  intro u ⟨q, hq⟩
  have hrev0 : p.reverse.coeff 0 ≠ 0 := coeff_zero_reverse p ▸ leadingCoeff_ne_zero.mpr hp.ne_zero
  have hu0 : u.coeff 0 ≠ 0 := fun h0 ↦ hrev0 (by rw [hq, mul_assoc, mul_coeff_zero, h0, zero_mul])
  have hu_eq : u = u.reverse.reverse := by
    simpa [natTrailingDegree_eq_zero.mpr (Or.inr hu0)] using
      eq_reverse_reverse_mul_pow_natTrailingDegree u
  have hdvd : u.reverse * u.reverse ∣ p := ⟨q.reverse * X ^ p.natTrailingDegree, by
    conv_lhs => rw [eq_reverse_reverse_mul_pow_natTrailingDegree p, hq]
    simp only [reverse_mul_of_domain, mul_assoc]⟩
  obtain ⟨c, hc0, hcrev⟩ := Polynomial.isUnit_iff.mp (hp u.reverse hdvd)
  exact Polynomial.isUnit_iff.mpr ⟨c, hc0, by rw [hu_eq, ← hcrev, reverse_C]⟩

private theorem separable_reverse {K : Type*} [Field K] {p : Polynomial K} (hp : p.Separable) :
    p.reverse.Separable := by
  let Ω := AlgebraicClosure K; rw [← Polynomial.separable_map (algebraMap K Ω)]
  have hrev_map : p.reverse.map (algebraMap K Ω) = (p.map (algebraMap K Ω)).reverse := by
    rw [reverse, reverse, Polynomial.natDegree_map, reflect_map]
  rw [hrev_map, PerfectField.separable_iff_squarefree]
  exact squarefree_reverse (hp.map (f := algebraMap K Ω)).squarefree

private theorem reflect_two_mul_separable_and_pos {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Separable) (hd : 1 ≤ f.natDegree) :
    (reflect (2 * ((f.natDegree + 1) / 2)) f).Separable ∧
      1 ≤ (reflect (2 * ((f.natDegree + 1) / 2)) f).natDegree := by
  have hsqf := hf.squarefree; have hf0 := hsqf.ne_zero; set m := (f.natDegree + 1) / 2
  rcases Nat.even_or_odd f.natDegree with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2m : 2 * m = f.natDegree := by omega
    rw [h2m, ← reverse]
    have htrail : f.natTrailingDegree ≤ 1 := by
      by_contra hgt; refine Polynomial.not_isUnit_X (hsqf X ?_)
      rw [eq_reverse_reverse_mul_pow_natTrailingDegree f, ← sq]
      exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
    have := f.natDegree_eq_reverse_natDegree_add_natTrailingDegree
    exact ⟨separable_reverse hf, by omega⟩
  · have h2m : 2 * m = f.natDegree + 1 := by omega
    have href : reflect (2 * m) f = f.reverse * X := by
      rw [h2m, reverse]
      simpa using reflect_mul f 1 le_rfl (by simp : (1 : Polynomial K).natDegree ≤ 1)
    rw [href]
    have hcop : IsCoprime f.reverse X := ((Irreducible.coprime_iff_not_dvd irreducible_X).mpr <| by
      rw [X_dvd_iff, coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hf0).symm
    refine ⟨(separable_reverse hf).mul separable_X hcop, ?_⟩
    rw [natDegree_mul (reverse_eq_zero.not.mpr hf0) X_ne_zero, natDegree_X]; omega

private def hyperellipticPlanePoly {R : Type*} [CommRing R] (g : Polynomial R) :
    MvPolynomial (Fin 2) R := MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) g

private theorem map_hyperellipticPlanePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Polynomial R) : (hyperellipticPlanePoly g).map φ = hyperellipticPlanePoly (g.map φ) := by
  rw [hyperellipticPlanePoly, hyperellipticPlanePoly, map_sub, map_pow, MvPolynomial.map_X]; congr 1
  induction g using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, Polynomial.map_add, map_add, map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

private theorem locally_isStandardSmooth_hyperellipticPlaneQuotient {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {g : Polynomial K} (hg : g.Separable) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap K (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g})) := by
  obtain ⟨s, t, hst⟩ := hg; set H := hyperellipticPlanePoly g
  set x₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  set x₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a0 := Polynomial.aeval (R := K) x₀
  have hp0 : MvPolynomial.pderiv 0 H = -a0 (Polynomial.derivative g) := by
    simp [H, a0, x₀, hyperellipticPlanePoly, Derivation.leibniz_pow]
  have hp1 : MvPolynomial.pderiv 1 H = 2 * x₁ := by
    simp [H, x₁, hyperellipticPlanePoly, Derivation.leibniz_pow]
  have heval : a0 s * a0 g + a0 t * a0 (Polynomial.derivative g) = 1 := by
    simpa only [map_add, map_mul, map_one] using congrArg a0 hst
  have htwo : MvPolynomial.C (2 : K)⁻¹ * 2 = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have hcomb : (-a0 s) * H + (-a0 t) * MvPolynomial.pderiv 0 H +
      (MvPolynomial.C (2 : K)⁻¹ * a0 s * x₁) * MvPolynomial.pderiv 1 H = 1 := by
    rw [hp0, hp1]
    calc (-a0 s) * (x₁ ^ 2 - a0 g) + (-a0 t) * (-a0 (Polynomial.derivative g)) +
          (MvPolynomial.C (2 : K)⁻¹ * a0 s * x₁) * (2 * x₁)
      _ = (a0 s * a0 g + a0 t * a0 (Polynomial.derivative g)) +
          a0 s * x₁ ^ 2 * (MvPolynomial.C (2 : K)⁻¹ * 2 - 1) := by ring
      _ = 1 := by rw [htwo, sub_self, mul_zero, add_zero, heval]
  have hspan : Ideal.span (insert H (Set.range fun j ↦ MvPolynomial.pderiv j H)) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hcomb]
    exact add_mem (add_mem
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩)))
  simpa using MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient H hspan

/-! ### 3. Explicit holomorphy-chart isomorphism -/
private theorem exists_aeval_decomp_quotient {K : Type*} [Field K] (g : Polynomial K)
    (z : MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g}) :
    let x₀ : MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g} :=
      Ideal.Quotient.mk _ (MvPolynomial.X 0)
    let x₁ : MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g} :=
      Ideal.Quotient.mk _ (MvPolynomial.X 1)
    ∃ p r : Polynomial K, z = Polynomial.aeval x₀ p + Polynomial.aeval x₀ r * x₁ := by
  intro x₀ x₁; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  let π := Ideal.Quotient.mkₐ K (Ideal.span {hyperellipticPlanePoly g})
  have hx1_sq : x₁ ^ 2 = Polynomial.aeval x₀ g := by
    have h0 : π (MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_pow, algHom_aeval_eq] at h0; exact sub_eq_zero.mp h0
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp only [aeval_C, map_zero, zero_mul, add_zero]; rfl⟩
  | add _ _ ih₁ ih₂ => obtain ⟨p₁, r₁, h₁⟩ := ih₁; obtain ⟨p₂, r₂, h₂⟩ := ih₂
                       exact ⟨p₁ + p₂, r₁ + r₂, by rw [map_add, h₁, h₂, map_add, map_add]; ring⟩
  | mul_X P i ih =>
    obtain ⟨p, r, hp⟩ := ih; fin_cases i
    · refine ⟨p * X, r * X, ?_⟩; rw [map_mul, hp, map_mul, map_mul, aeval_X]
      change (Polynomial.aeval x₀ p + Polynomial.aeval x₀ r * x₁) * x₀ = _; ring
    · refine ⟨r * g, p, ?_⟩; rw [map_mul, hp, map_mul, ← hx1_sq]
      change (Polynomial.aeval x₀ p + Polynomial.aeval x₀ r * x₁) * x₁ = _; ring

private theorem ratFunc_linear_indep_of_sq_eq {K F : Type*} [Field K] [Field F]
    [Algebra (RatFunc K) F] {g : Polynomial K} (hg : Squarefree g) (hgd : 1 ≤ g.natDegree)
    {w : F} (hgen : (RatFunc K)⟮w⟯ = ⊤)
    (hw : w ^ 2 = algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) g))
    {a b : RatFunc K} (hab : algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * w = 0) :
    a = 0 ∧ b = 0 := by
  have hrank := TauCeti.finrank_ratFunc_eq_two_of_sq_eq hg hgd hgen hw
  have hb : b = 0 := by
    by_contra hb0
    have hw_eq : w = algebraMap (RatFunc K) F (-a / b) := by
      apply mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap (RatFunc K) F)).mpr hb0)
      rw [← map_mul, mul_div_cancel₀ _ hb0, map_neg]; linear_combination hab
    have hbot := IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨-a / b, hw_eq.symm⟩
    rw [hgen, eq_comm, IntermediateField.bot_eq_top_iff_finrank_eq_one, hrank] at hbot; omega
  subst hb; simpa using hab

private theorem exists_ratFunc_decomp_of_sq_eq {K F : Type*} [Field K] [Field F]
    [Algebra (RatFunc K) F] {g : Polynomial K} {w : F} (hgen : (RatFunc K)⟮w⟯ = ⊤)
    (hw : w ^ 2 = algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) g)) (z : F) :
    ∃ a b : RatFunc K, z = algebraMap (RatFunc K) F a + algebraMap (RatFunc K) F b * w := by
  let ι := algebraMap (RatFunc K) F
  have hw_alg : IsAlgebraic (RatFunc K) w :=
    (_root_.IsIntegral.of_pow two_pos (hw ▸ isIntegral_algebraMap)).isAlgebraic
  have hz_mem : z ∈ Algebra.adjoin (RatFunc K) ({w} : Set F) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hw_alg, hgen]; trivial
  induction hz_mem using Algebra.adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨0, 1, by simp⟩
  | algebraMap c => exact ⟨c, 0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ => obtain ⟨a₁, b₁, rfl⟩ := ih₁; obtain ⟨a₂, b₂, rfl⟩ := ih₂
                           exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a₁, b₁, rfl⟩ := ih₁; obtain ⟨a₂, b₂, rfl⟩ := ih₂
    refine ⟨a₁ * a₂ + b₁ * b₂ * algebraMap (Polynomial K) (RatFunc K) g, a₁ * b₂ + b₁ * a₂, ?_⟩
    simp only [map_add, map_mul]
    calc (ι a₁ + ι b₁ * w) * (ι a₂ + ι b₂ * w)
      _ = ι a₁ * ι a₂ + ι b₁ * ι b₂ * w ^ 2 + (ι a₁ * ι b₂ + ι b₁ * ι a₂) * w := by ring
      _ = _ := by rw [hw]

private theorem ord_adic_nonneg_of_algebraMap_mem_holomorphyRing {K F : Type u} [Field K]
    [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] (hF : TauCeti.IsFunctionField K F) {c : RatFunc K}
    (hc : algebraMap (RatFunc K) F c ∈
      TauCeti.holomorphyRing {P : TauCeti.Place K F |
        algebraMap (RatFunc K) F RatFunc.X ∈ P.integers})
    {q : Polynomial K} (hq : Irreducible q) :
    0 ≤ (TauCeti.Place.adicOfIrreducible hq).ord c := by
  obtain ⟨P, hPQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional
    (TauCeti.IsFunctionField.ratFunc K) hF (TauCeti.Place.adicOfIrreducible hq)
  replace hPQ : P.restrict K (RatFunc K) = TauCeti.Place.adicOfIrreducible hq := hPQ
  have huP : algebraMap (RatFunc K) F RatFunc.X ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P, hPQ]
    exact mul_nonneg (Nat.cast_nonneg _)
      ((TauCeti.Place.adicOfIrreducible hq).mem_integers_iff_ord_nonneg.mp
        (TauCeti.Place.X_mem_integers_adicOfIrreducible hq))
  have hcP := P.mem_integers_iff_ord_nonneg.mp ((TauCeti.mem_holomorphyRing_iff.mp hc) P huP)
  rw [TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) P, hPQ] at hcP
  have := TauCeti.Place.ramificationIdx_pos (RatFunc K) P; nlinarith

private noncomputable def hyperellipticChartEquiv {K F : Type u} [Field K] [Field F]
    [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    (h2 : (2 : K) ≠ 0) {g : Polynomial K} (hg : Squarefree g) (hgd : 1 ≤ g.natDegree)
    {w : F} (hgen : (RatFunc K)⟮w⟯ = ⊤)
    (hw : w ^ 2 = algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) g)) :
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g}) ≃ₐ[K]
      TauCeti.holomorphyRing
        {P : TauCeti.Place K F | algebraMap (RatFunc K) F RatFunc.X ∈ P.integers} := by
  obtain ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hg hgd hgen hw
  have hF : TauCeti.IsFunctionField K F :=
    TauCeti.isFunctionField_iff_functionField.mpr inferInstance
  let ι := algebraMap (RatFunc K) F
  let ιP := algebraMap (Polynomial K) (RatFunc K)
  set u : F := ι RatFunc.X
  set B := TauCeti.holomorphyRing {P : TauCeti.Place K F | u ∈ P.integers}
  have haeval_u (p : Polynomial K) : Polynomial.aeval u p = ι (ιP p) := by
    rw [Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  have huB : u ∈ B := TauCeti.mem_holomorphyRing_iff.mpr fun _ hP ↦ hP
  have hpB (p : Polynomial K) : Polynomial.aeval u p ∈ B := by
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add]; exact B.add_mem h₁ h₂
    | monomial n c => rw [aeval_monomial]; exact B.mul_mem (B.algebraMap_mem c) (B.pow_mem huB n)
  have hwB : w ∈ B := by
    rw [TauCeti.mem_holomorphyRing_iff]; intro P huP
    have hord2 := P.mem_integers_iff_ord_nonneg.mp
      ((hw.trans (haeval_u g).symm) ▸ (TauCeti.mem_holomorphyRing_iff.mp (hpB g)) P huP)
    rw [TauCeti.Place.ord_pow] at hord2; exact P.mem_integers_iff_ord_nonneg.mpr (by omega)
  let evalHom : MvPolynomial (Fin 2) K →ₐ[K] B := MvPolynomial.aeval ![(⟨u, huB⟩ : B), ⟨w, hwB⟩]
  have hker : ∀ P ∈ Ideal.span {hyperellipticPlanePoly g}, evalHom P = 0 := by
    intro P hP; obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hP; rw [map_mul]
    suffices hH : evalHom (hyperellipticPlanePoly g) = 0 by rw [hH, zero_mul]
    apply Subtype.ext; have hx1 : (evalHom (MvPolynomial.X 1) : F) = w := by simp [evalHom]
    have hsub : (evalHom (Polynomial.aeval (MvPolynomial.X 0) g) : F) = Polynomial.aeval u g := by
      have h := algHom_aeval_eq (B.val.comp evalHom) (MvPolynomial.X 0) g
      have hx0 : (B.val.comp evalHom) (MvPolynomial.X 0) = u := by
        change (evalHom (MvPolynomial.X 0) : F) = u; simp [evalHom]
      rwa [hx0] at h
    simp only [hyperellipticPlanePoly, map_sub, map_pow, ZeroMemClass.coe_zero,
      AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, hx1, hsub, haeval_u, hw, ι, ιP, sub_self]
  let φ : (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g}) →ₐ[K] B :=
    Ideal.Quotient.liftₐ (Ideal.span {hyperellipticPlanePoly g}) evalHom hker
  let q0 : MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g} :=
    Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let q1 : MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g} :=
    Ideal.Quotient.mk _ (MvPolynomial.X 1)
  have hφ_x0 (p : Polynomial K) : (φ (Polynomial.aeval q0 p) : F) = ι (ιP p) := by
    rw [← haeval_u]; have h := algHom_aeval_eq (B.val.comp φ) q0 p
    have hx0 : (B.val.comp φ) q0 = u := by change (evalHom _ : F) = u; simp [evalHom]
    rwa [hx0] at h
  have hφ_x1 : (φ q1 : F) = w := by change (evalHom (MvPolynomial.X 1) : F) = w; simp [evalHom]
  refine AlgEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro z₁ z₂ hz; rw [← sub_eq_zero]; set z := z₁ - z₂
    obtain ⟨p, r, hpr⟩ := exists_aeval_decomp_quotient g z
    have h0 : (φ z : F) = 0 := by simp [z, map_sub, hz]
    rw [hpr, map_add, map_mul, AddMemClass.coe_add, MulMemClass.coe_mul, hφ_x0, hφ_x0, hφ_x1] at h0
    obtain ⟨hp0, hr0⟩ := ratFunc_linear_indep_of_sq_eq hg hgd hgen hw h0
    simp [hpr, (RatFunc.algebraMap_injective K) (hp0.trans (map_zero _).symm),
      (RatFunc.algebraMap_injective K) (hr0.trans (map_zero _).symm)]
  · intro z; obtain ⟨a, b, hab⟩ := exists_ratFunc_decomp_of_sq_eq hgen hw (z : F)
    have hrank := TauCeti.finrank_ratFunc_eq_two_of_sq_eq hg hgd hgen hw
    obtain ⟨σ, hσ⟩ := TauCeti.exists_algEquiv_apply_eq_neg_of_sq_eq hrank hgen hw
    have hσzB : σ (z : F) ∈ B := by
      rw [TauCeti.mem_holomorphyRing_iff]; intro P huP
      have hu_smul : u ∈ (σ.symm • P).integers := by
        rw [TauCeti.Place.mem_integers_smul_iff]; simpa [u, ι] using huP
      have hz_smul := (TauCeti.mem_holomorphyRing_iff.mp z.property) (σ.symm • P) hu_smul
      rwa [TauCeti.Place.mem_integers_smul_iff, AlgEquiv.symm_symm] at hz_smul
    have hσz_eq : σ (z : F) = ι a - ι b * w := by
      rw [hab, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσ, mul_neg, sub_eq_add_neg]
    have h2invB : algebraMap K F (2 : K)⁻¹ ∈ B := B.algebraMap_mem (2 : K)⁻¹
    have h2F : algebraMap K F (2 : K)⁻¹ * 2 = 1 := by
      have h := congrArg (algebraMap K F) (inv_mul_cancel₀ h2)
      rwa [map_mul, map_ofNat, map_one] at h
    have haB : ι a ∈ B := by
      have hsum : (z : F) + σ (z : F) = 2 * ι a := by linear_combination hab + hσz_eq
      have hmem := B.mul_mem h2invB (B.add_mem z.property hσzB)
      rwa [hsum, ← mul_assoc, h2F, one_mul] at hmem
    obtain ⟨p, rfl⟩ := TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff.mp fun q hq ↦
      ord_adic_nonneg_of_algebraMap_mem_holomorphyRing hF haB hq
    have hbwB : ι b * w ∈ B := by
      have hdiff : (z : F) - σ (z : F) = 2 * (ι b * w) := by linear_combination hab - hσz_eq
      have hmem := B.mul_mem h2invB (B.sub_mem z.property hσzB)
      rwa [hdiff, ← mul_assoc, h2F, one_mul] at hmem
    have hb2gB : ι (b ^ 2 * ιP g) ∈ B := by
      have hmem := B.pow_mem hbwB 2; rwa [mul_pow, hw, ← map_pow, ← map_mul] at hmem
    have hbord (q : Polynomial K) (hq : Irreducible q) :
        0 ≤ (TauCeti.Place.adicOfIrreducible hq).ord b := by
      rcases eq_or_ne b 0 with rfl | hb0; · simp
      have hord_prod := ord_adic_nonneg_of_algebraMap_mem_holomorphyRing hF hb2gB hq
      rw [(TauCeti.Place.adicOfIrreducible hq).ord_mul (pow_ne_zero 2 hb0)
        (RatFunc.algebraMap_ne_zero hg.ne_zero), TauCeti.Place.ord_pow,
        TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hg] at hord_prod
      split_ifs at hord_prod <;> omega
    obtain ⟨r, rfl⟩ := TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff.mp hbord
    refine ⟨Polynomial.aeval q0 p + Polynomial.aeval q0 r * q1, Subtype.ext ?_⟩
    rw [map_add, map_mul, AddMemClass.coe_add, MulMemClass.coe_mul, hφ_x0, hφ_x0, hφ_x1, ← hab]

private noncomputable def hyperellipticAdjoinChartEquiv {K F : Type u} [Field K] [Field F]
    [Algebra K F] (h2 : (2 : K) ≠ 0) {g : Polynomial K} (hg : Squarefree g)
    (hgd : 1 ≤ g.natDegree) {u w : F} (hut : Transcendental K u) (hgen : K⟮w, u⟯ = ⊤)
    (hw : w ^ 2 = Polynomial.aeval u g) :
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly g}) ≃ₐ[K]
      TauCeti.holomorphyRing {P : TauCeti.Place K F | u ∈ P.integers} := by
  let _ : Algebra (RatFunc K) F := TauCeti.ratFuncAlgebraOfTranscendental hut
  have : IsScalarTower K (RatFunc K) F := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hut
  have hgen' : (RatFunc K)⟮w⟯ = ⊤ := TauCeti.adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hut hgen
  have hu_eq : algebraMap (RatFunc K) F RatFunc.X = u :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hut
  have hw' : w ^ 2 = algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) g) := by
    rw [hw, ← hu_eq, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  exact (hyperellipticChartEquiv h2 hg hgd hgen' hw').trans
    (Subalgebra.equivOfEq _ _ (by rw [hu_eq]))

/-! ### 4. The two-chart hyperelliptic curve scheme and its geometric properties -/
private def HyperellipticPoly {K : Type u} [Field K] {f : Polynomial K} (_hf : Squarefree f)
    (_hd : 1 ≤ f.natDegree) : Polynomial (RatFunc K) := X ^ 2 - C (algebraMap (Polynomial K) _ f)

private theorem irreducible_hyperellipticPoly {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : Irreducible (HyperellipticPoly hf hd) := by
  classical
  rw [HyperellipticPoly]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  obtain ⟨q, hq, hqf⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos f hd) hf.ne_zero
  have hord := congrArg (TauCeti.Place.adicOfIrreducible hq).ord hb
  rw [TauCeti.Place.ord_pow, TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hf,
    ite_eq_left_iff.mpr fun h ↦ absurd hqf h] at hord; omega

private instance instFactIrreducibleHyperellipticPoly {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    Fact (Irreducible (HyperellipticPoly hf hd)) := ⟨irreducible_hyperellipticPoly hf hd⟩

private abbrev HyperellipticFunctionField {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : Type u := AdjoinRoot (HyperellipticPoly hf hd)

private theorem hyperellipticRoot_sq {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    (AdjoinRoot.root (HyperellipticPoly hf hd)) ^ 2 = algebraMap (RatFunc K)
      (HyperellipticFunctionField hf hd) (algebraMap (Polynomial K) (RatFunc K) f) := by
  have hroot := AdjoinRoot.eval₂_root (HyperellipticPoly hf hd)
  rwa [HyperellipticPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot

private theorem adjoin_hyperellipticRoot {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    (RatFunc K)⟮AdjoinRoot.root (HyperellipticPoly hf hd)⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top (HyperellipticPoly hf hd)

private theorem isFunctionField_hyperelliptic {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    TauCeti.IsFunctionField K (HyperellipticFunctionField hf hd) := by
  have hrank := TauCeti.finrank_ratFunc_eq_two_of_sq_eq hf hd (adjoin_hyperellipticRoot hf hd)
    (hyperellipticRoot_sq hf hd)
  have : FiniteDimensional (RatFunc K) (HyperellipticFunctionField hf hd) :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact Nat.zero_lt_two)
  exact TauCeti.isFunctionField_iff_functionField.mpr inferInstance

private abbrev hyperellipticCoordX {K : Type u} [Field K] {f : Polynomial K} (hf : Squarefree f)
    (hd : 1 ≤ f.natDegree) : HyperellipticFunctionField hf hd :=
  algebraMap (RatFunc K) (HyperellipticFunctionField hf hd) RatFunc.X

private theorem transcendental_hyperellipticCoordX {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : Transcendental K (hyperellipticCoordX hf hd) :=
  (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc K) _)).mpr RatFunc.transcendental_X

private theorem hyperellipticCoordX_ne_zero {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : hyperellipticCoordX hf hd ≠ 0 :=
  (transcendental_hyperellipticCoordX hf hd).ne_zero

/-- Proper integral two-chart curve scheme over `Spec K` for $y^2 = f(x)$. -/
def hyperellipticCurve {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : Scheme.{u} :=
  TauCeti.AlgebraicGeometry.twoChartModel (isFunctionField_hyperelliptic hf hd)
    (hyperellipticCoordX_ne_zero hf hd)

/-- Structure morphism `hyperellipticCurve hf hd ⟶ Spec (.of K)` over `Spec K`. -/
def hyperellipticCurveHom {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : hyperellipticCurve hf hd ⟶ Spec (.of K) :=
  TauCeti.AlgebraicGeometry.twoChartModel (isFunctionField_hyperelliptic hf hd)
    (hyperellipticCoordX_ne_zero hf hd) ↘ Spec (.of K)

/-- Canonical `Over (Spec K)` structure on `hyperellipticCurve hf hd`. -/
instance instOverHyperellipticCurve {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : (hyperellipticCurve hf hd).Over (Spec (.of K)) :=
  ⟨hyperellipticCurveHom hf hd⟩

/-- `hyperellipticCurve hf hd` is an integral scheme. -/
instance instIsIntegralHyperellipticCurve {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) : IsIntegral (hyperellipticCurve hf hd) :=
  inferInstanceAs (IsIntegral (TauCeti.AlgebraicGeometry.twoChartModel
    (isFunctionField_hyperelliptic hf hd) (hyperellipticCoordX_ne_zero hf hd)))

/-- The structure morphism `hyperellipticCurve hf hd ↘ Spec (.of K)` is proper. -/
instance instIsProperHyperellipticCurve {K : Type u} [Field K] {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    IsProper (hyperellipticCurve hf hd ↘ Spec (.of K)) :=
  TauCeti.AlgebraicGeometry.twoChartModel.isProper

/-- Automatic finite-dimensionality of `H¹(C_f, 𝒪_{C_f})` over `K`. -/
instance instFiniteDimensionalCohomologyOneTrivialHyperellipticCurve {K : Type u} [Field K]
    {f : Polynomial K} (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (hyperellipticCurve hf hd)).obj 1) := by
  let hF := isFunctionField_hyperelliptic hf hd; let hx := hyperellipticCoordX_ne_zero hf hd
  have hxt := transcendental_hyperellipticCoordX hf hd
  exact TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_isProper K
    (X := TauCeti.AlgebraicGeometry.twoChartModel hF hx)
    (TauCeti.AlgebraicGeometry.twoChartModel.topologicalKrullDim_eq_one hxt)

/-- Away from characteristic `2`, `hyperellipticCurve hf hd` has genus `(f.natDegree - 1) / 2`. -/
theorem genus_hyperellipticCurve {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    (hyperellipticCurve hf hd).genus K = (f.natDegree - 1) / 2 := by
  have hxt := transcendental_hyperellipticCoordX hf hd
  have hk := TauCeti.isIntegrallyClosedIn_of_sq_eq h2 hf hd (adjoin_hyperellipticRoot hf hd)
    (hyperellipticRoot_sq hf hd)
  exact (TauCeti.AlgebraicGeometry.twoChartModel.genus_eq_genus hxt hk).trans
    (TauCeti.genus_eq_of_sq_eq h2 hf hd (adjoin_hyperellipticRoot hf hd)
      (hyperellipticRoot_sq hf hd))

/-- Away from characteristic `2`, for separable `f : Polynomial K` with `1 ≤ f.natDegree`,
`C_f ↘ Spec K` is smooth of relative dimension `1`. -/
theorem smoothOfRelativeDimension_one_hyperellipticCurve {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : f.Separable) (hd : 1 ≤ f.natDegree) :
    SmoothOfRelativeDimension 1 (hyperellipticCurve hf.squarefree hd ↘ Spec (.of K)) := by
  have hsqf := hf.squarefree; let hF := isFunctionField_hyperelliptic hsqf hd
  let hx := hyperellipticCoordX_ne_zero hsqf hd
  have hxt := transcendental_hyperellipticCoordX hsqf hd
  let C := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  have hfin_sm : SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx ≫ (C ↘ Spec (.of K))) := by
    rw [TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    let e := hyperellipticChartEquiv h2 hsqf hd (adjoin_hyperellipticRoot hsqf hd)
      (hyperellipticRoot_sq hsqf hd)
    rw [← e.toAlgHom.comp_algebraMap]
    exact (RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e.toRingEquiv
      (locally_isStandardSmooth_hyperellipticPlaneQuotient h2 hf)
  have hinf_sm : SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity hF hx ≫ (C ↘ Spec (.of K))) := by
    rw [TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity_over,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    set x := hyperellipticCoordX hsqf hd
    set y : HyperellipticFunctionField hsqf hd := AdjoinRoot.root (HyperellipticPoly hsqf hd)
    set u := x⁻¹; set m := (f.natDegree + 1) / 2; set w := y * u ^ m; set f_inf := reflect (2 * m) f
    obtain ⟨hf_inf_sep, hf_inf_deg⟩ := reflect_two_mul_separable_and_pos hf hd
    have hut : Transcendental K u := fun halg ↦ hxt (IsAlgebraic.inv_iff.mp halg)
    have hgen_pair : K⟮w, u⟯ = ⊤ := by
      refine top_le_iff.mp ?_
      have hx_mem : x ∈ K⟮w, u⟯ := by
        simpa [u] using inv_mem (IntermediateField.mem_adjoin_pair_right K w u)
      have hy_mem : y ∈ K⟮w, u⟯ := by
        have heq : w * x ^ m = y := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]
        rw [← heq]; exact mul_mem (IntermediateField.mem_adjoin_pair_left K w u) (pow_mem hx_mem m)
      have hp (p : Polynomial K) :
          algebraMap (RatFunc K) (HyperellipticFunctionField hsqf hd)
            (algebraMap (Polynomial K) (RatFunc K) p) ∈ K⟮w, u⟯ := by
        rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply]
        change Polynomial.aeval x p ∈ K⟮w, u⟯
        induction p using Polynomial.induction_on' with
        | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
        | monomial n c =>
          rw [aeval_monomial]
          exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hx_mem n)
      have hrat (r : RatFunc K) :
          algebraMap (RatFunc K) (HyperellipticFunctionField hsqf hd) r ∈ K⟮w, u⟯ := by
        rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp r.num) (hp r.denom)
      intro z _; obtain ⟨a, b, rfl⟩ := exists_ratFunc_decomp_of_sq_eq
        (adjoin_hyperellipticRoot hsqf hd) (hyperellipticRoot_sq hsqf hd) z
      exact add_mem (hrat a) (mul_mem (hrat b) hy_mem)
    have hw_aeval : w ^ 2 = Polynomial.aeval u f_inf := by
      let _ : Invertible x := invertibleOfNonzero hx
      have href := eval₂_reflect_mul_pow (algebraMap K (HyperellipticFunctionField hsqf hd))
        x (2 * m) f (by omega)
      change Polynomial.aeval u f_inf * x ^ (2 * m) = Polynomial.aeval x f at href
      have hy2 : y ^ 2 = Polynomial.aeval x f := by
        rw [hyperellipticRoot_sq hsqf hd, ← RatFunc.aeval_X_left_eq_algebraMap,
          ← Polynomial.aeval_algebraMap_apply]
      apply mul_right_cancel₀ (pow_ne_zero (2 * m) hx); rw [href, ← hy2]
      calc (y * x⁻¹ ^ m) ^ 2 * x ^ (2 * m) = y ^ 2 * (x⁻¹ * x) ^ (2 * m) := by ring
        _ = y ^ 2 := by rw [inv_mul_cancel₀ hx, one_pow, mul_one]
    let e := hyperellipticAdjoinChartEquiv h2 hf_inf_sep.squarefree hf_inf_deg hut hgen_pair
      hw_aeval
    rw [← e.toAlgHom.comp_algebraMap]
    exact (RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e.toRingEquiv
      (locally_isStandardSmooth_hyperellipticPlaneQuotient h2 hf_inf_sep)
  let 𝒰 := TauCeti.AlgebraicGeometry.twoChartModel.chartCover hF hx
  have (b : Bool) : IsAffine (𝒰.X b) := by cases b <;> exact inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 1) 𝒰 fun b ↦ ?_
  cases b
  · rw [TauCeti.AlgebraicGeometry.twoChartModel.chartCover_f_false]
    exact (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)).mp hfin_sm
  · rw [TauCeti.AlgebraicGeometry.twoChartModel.chartCover_f_true]
    exact (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)).mp hinf_sm

/-- Away from characteristic `2`, for separable `f : Polynomial K` with `1 ≤ f.natDegree`,
`C_f ↘ Spec K` is geometrically integral. -/
theorem geometricallyIntegral_hyperellipticCurve {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : f.Separable) (hd : 1 ≤ f.natDegree) :
    GeometricallyIntegral (hyperellipticCurve hf.squarefree hd ↘ Spec (.of K)) := by
  have := smoothOfRelativeDimension_one_hyperellipticCurve h2 hf hd
  have : Smooth (hyperellipticCurve hf.squarefree hd ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth 1 _
  have hsqf := hf.squarefree; let hF := isFunctionField_hyperelliptic hsqf hd
  let hx := hyperellipticCoordX_ne_zero hsqf hd
  let ιFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  let B := TauCeti.holomorphyRing
    {P : TauCeti.Place K (HyperellipticFunctionField hsqf hd) |
      hyperellipticCoordX hsqf hd ∈ P.integers}
  have : GeometricallyIrreducible (ιFin ≫ (hyperellipticCurve hsqf hd ↘ Spec (.of K))) := by
    change GeometricallyIrreducible
      (ιFin ≫ (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of K)))
    rw [TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over, geometricallyIrreducible_iff,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _
    let eK := hyperellipticChartEquiv h2 hsqf hd (adjoin_hyperellipticRoot hsqf hd)
      (hyperellipticRoot_sq hsqf hd)
    have h2L : (2 : L) ≠ 0 := by rwa [← map_ofNat (algebraMap K L) 2, ne_eq, map_eq_zero]
    set fL : Polynomial L := f.map (algebraMap K L)
    have hfL_sqf : Squarefree fL := (hf.map (f := algebraMap K L)).squarefree
    have hfL_deg : 1 ≤ fL.natDegree := by rwa [Polynomial.natDegree_map]
    let eL := hyperellipticChartEquiv h2L hfL_sqf hfL_deg
      (adjoin_hyperellipticRoot hfL_sqf hfL_deg) (hyperellipticRoot_sq hfL_sqf hfL_deg)
    let eTensor : B ⊗[K] L ≃+*
        TauCeti.holomorphyRing {P : TauCeti.Place L (HyperellipticFunctionField hfL_sqf hfL_deg) |
          hyperellipticCoordX hfL_sqf hfL_deg ∈ P.integers} :=
      (Algebra.TensorProduct.comm K B L).toRingEquiv.trans <|
        (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) eK.symm).toRingEquiv.trans <|
          (Algebra.TensorProduct.tensorQuotientEquiv (R := K) L (MvPolynomial (Fin 2) K) L
            (Ideal.span {hyperellipticPlanePoly f})).toRingEquiv.trans <|
            (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv K L) (by
              rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
              congr 1; ext1; simp [map_hyperellipticPlanePoly, fL])).toRingEquiv.trans
                  eL.toRingEquiv
    have : IsDomain (B ⊗[K] L) := eTensor.toMulEquiv.isDomain _
    exact (pullbackSpecIso K B L).inv.homeomorph.irreducibleSpace_iff.mp inferInstance
  have : IsDominant ιFin := by
    obtain ⟨p⟩ : Nonempty (Spec (.of B)) := inferInstanceAs (Nonempty (PrimeSpectrum B))
    exact ⟨ιFin.isOpenEmbedding.isOpen_range.dense ⟨_, p, rfl⟩⟩
  have : GeometricallyIrreducible (hyperellipticCurve hsqf hd ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant ιFin _
  have : GeometricallyConnected (hyperellipticCurve hsqf hd ↘ Spec (.of K)) := inferInstance
  infer_instance

private noncomputable def hyperellipticPlaneEvalAlgHom {K : Type u} [Field K] {f : Polynomial K}
    (p : affineHyperellipticPoints f) :
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticPlanePoly f}) →ₐ[K] K :=
  Ideal.Quotient.liftₐ (Ideal.span {hyperellipticPlanePoly f})
    (MvPolynomial.aeval ![p.val.1, p.val.2]) fun _ hq ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq
      have haeval : MvPolynomial.aeval ![p.val.1, p.val.2]
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) f) = f.eval p.val.1 := by
        simpa using algHom_aeval_eq (MvPolynomial.aeval ![p.val.1, p.val.2]) (MvPolynomial.X 0) f
      have hx1 : MvPolynomial.aeval ![p.val.1, p.val.2]
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = p.val.2 := by simp
      have hH : MvPolynomial.aeval ![p.val.1, p.val.2] (hyperellipticPlanePoly f) = 0 := by
        rw [hyperellipticPlanePoly, map_sub, map_pow, hx1, haeval, p.property, sub_self]
      rw [map_mul, hH, zero_mul]

private theorem hyperellipticPlaneEvalAlgHom_X_zero {K : Type u} [Field K] {f : Polynomial K}
    (p : affineHyperellipticPoints f) :
    hyperellipticPlaneEvalAlgHom p (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = p.val.1 := by
  simp [hyperellipticPlaneEvalAlgHom]

private theorem hyperellipticPlaneEvalAlgHom_X_one {K : Type u} [Field K] {f : Polynomial K}
    (p : affineHyperellipticPoints f) :
    hyperellipticPlaneEvalAlgHom p (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = p.val.2 := by
  simp [hyperellipticPlaneEvalAlgHom]

/-- `K`-rational point on `hyperellipticCurve` attached to `p : affineHyperellipticPoints f`. -/
def hyperellipticAffinePoint {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {f : Polynomial K}
    (hf : Squarefree f) (hd : 1 ≤ f.natDegree) (p : affineHyperellipticPoints f) :
    (hyperellipticCurve hf hd ↘ Spec (.of K)).RationalPoint K :=
  let hF := isFunctionField_hyperelliptic hf hd; let hx := hyperellipticCoordX_ne_zero hf hd
  let e := hyperellipticChartEquiv h2 hf hd (adjoin_hyperellipticRoot hf hd)
    (hyperellipticRoot_sq hf hd)
  Scheme.Hom.RationalPoint.map (TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over hF hx)
    (Scheme.Hom.rationalPointSpecEquivAlgHom.symm
      ((hyperellipticPlaneEvalAlgHom p).comp e.symm.toAlgHom))

/-- The affine rational-point map `hyperellipticAffinePoint h2 hf hd` is injective. -/
theorem hyperellipticAffinePoint_injective {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {f : Polynomial K} (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    Function.Injective (hyperellipticAffinePoint h2 hf hd) := by
  let hF := isFunctionField_hyperelliptic hf hd; let hx := hyperellipticCoordX_ne_zero hf hd
  let hFin := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite_over hF hx
  let e := hyperellipticChartEquiv h2 hf hd (adjoin_hyperellipticRoot hf hd)
    (hyperellipticRoot_sq hf hd)
  intro p₁ p₂ hp
  change Scheme.Hom.RationalPoint.map hFin (Scheme.Hom.rationalPointSpecEquivAlgHom.symm
      ((hyperellipticPlaneEvalAlgHom p₁).comp e.symm.toAlgHom)) =
    Scheme.Hom.RationalPoint.map hFin (Scheme.Hom.rationalPointSpecEquivAlgHom.symm
      ((hyperellipticPlaneEvalAlgHom p₂).comp e.symm.toAlgHom)) at hp
  have halg := Scheme.Hom.rationalPointSpecEquivAlgHom.symm.injective
    (Scheme.Hom.RationalPoint.map_injective_of_isPreimmersion hFin hp)
  have hx0 := DFunLike.congr_fun halg (e (Ideal.Quotient.mk _ (MvPolynomial.X 0)))
  have hx1 := DFunLike.congr_fun halg (e (Ideal.Quotient.mk _ (MvPolynomial.X 1)))
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    hyperellipticPlaneEvalAlgHom_X_zero, hyperellipticPlaneEvalAlgHom_X_one] at hx0 hx1
  exact Subtype.ext (Prod.ext hx0 hx1)

@[simp, grind =]
theorem hyperellipticAffinePoint_eq_iff {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {f : Polynomial K} (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    {p₁ p₂ : affineHyperellipticPoints f} :
    hyperellipticAffinePoint h2 hf hd p₁ = hyperellipticAffinePoint h2 hf hd p₂ ↔ p₁ = p₂ :=
  (hyperellipticAffinePoint_injective h2 hf hd).eq_iff

/-! ### 5. Finiteness under `HasFaltingsMordell K` (under standard Lean axioms) -/
/-- Finiteness of `(hyperellipticCurve ...) (K)` under `HasFaltingsMordell K` for `deg f ≥ 5`. -/
theorem finite_rationalPoint_hyperellipticCurve {K : Type u} [Field K] [HasFaltingsMordell K]
    (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : f.Separable) (hd : 5 ≤ f.natDegree) :
    Finite ((hyperellipticCurve hf.squarefree
      (Nat.le_trans (Nat.le_add_left 1 4) hd) ↘ Spec (.of K)).RationalPoint K) := by
  have hd1 : 1 ≤ f.natDegree := Nat.le_trans (Nat.le_add_left 1 4) hd
  have := smoothOfRelativeDimension_one_hyperellipticCurve h2 hf hd1
  have := geometricallyIntegral_hyperellipticCurve h2 hf hd1
  have hg : 2 ≤ (hyperellipticCurve hf.squarefree hd1).genus K := by
    rw [genus_hyperellipticCurve h2 hf.squarefree hd1]; omega
  exact HasFaltingsMordell.finite_rationalPoint_of_two_le_genus _ hg

/-- **Faltings's finiteness theorem (general field form)**: under `HasFaltingsMordell K` with
`(2 : K) ≠ 0`, `f.Separable`, and `5 ≤ f.natDegree`, `affineHyperellipticPoints f` is finite. -/
theorem finite_affineHyperellipticPoints_of_separable {K : Type u} [Field K]
    [HasFaltingsMordell K] (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : f.Separable)
    (hd : 5 ≤ f.natDegree) : (affineHyperellipticPoints f).Finite := by
  have := finite_rationalPoint_hyperellipticCurve h2 hf hd
  exact Set.finite_coe_iff.mp (Finite.of_injective _
    (hyperellipticAffinePoint_injective h2 hf.squarefree (Nat.le_trans (Nat.le_add_left 1 4) hd)))

/-- Under `HasFaltingsMordell K` and `(2 : K) ≠ 0`, `{x : K | IsSquare (f.eval x)}` is finite. -/
theorem finite_isSquare_eval_of_separable {K : Type u} [Field K] [HasFaltingsMordell K]
    (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : f.Separable) (hd : 5 ≤ f.natDegree) :
    {x : K | IsSquare (f.eval x)}.Finite := by
  rw [← fst_image_affineHyperellipticPoints]
  exact (finite_affineHyperellipticPoints_of_separable h2 hf hd).image Prod.fst

/-- **Faltings's finiteness theorem over a perfect field**: under `HasFaltingsMordell K`,
`(2 : K) ≠ 0`, `Squarefree f`, and `5 ≤ f.natDegree`, `affineHyperellipticPoints f` is finite. -/
theorem finite_affineHyperellipticPoints {K : Type u} [Field K] [PerfectField K]
    [HasFaltingsMordell K] (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : Squarefree f)
    (hd : 5 ≤ f.natDegree) : (affineHyperellipticPoints f).Finite :=
  finite_affineHyperellipticPoints_of_separable h2 (PerfectField.separable_iff_squarefree.mpr hf) hd

/-- Square-value projection form over a perfect field satisfying `HasFaltingsMordell K`. -/
theorem finite_isSquare_eval {K : Type u} [Field K] [PerfectField K] [HasFaltingsMordell K]
    (h2 : (2 : K) ≠ 0) {f : Polynomial K} (hf : Squarefree f) (hd : 5 ≤ f.natDegree) :
    {x : K | IsSquare (f.eval x)}.Finite :=
  finite_isSquare_eval_of_separable h2 (PerfectField.separable_iff_squarefree.mpr hf) hd

/-! ### 6. Number-field corollaries of Faltings's theorem (`@[megatheorem_corollary]`) -/
/-- **Faltings's theorem for hyperelliptic curve schemes over number fields**. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_hyperellipticCurve_of_numberField {K : Type u} [Field K]
    [NumberField K] {f : Polynomial K} (hf : Squarefree f) (hd : 5 ≤ f.natDegree) :
    Finite ((hyperellipticCurve hf
      (Nat.le_trans (Nat.le_add_left 1 4) hd) ↘ Spec (.of K)).RationalPoint K) := by
  have := hasFaltingsMordell_of_numberField K
  exact finite_rationalPoint_hyperellipticCurve two_ne_zero
    (PerfectField.separable_iff_squarefree.mpr hf) hd

/-- **Faltings's affine finiteness theorem over number fields**: for squarefree `f : Polynomial K`
with `5 ≤ f.natDegree`, `affineHyperellipticPoints f` is finite. -/
@[megatheorem_corollary]
theorem finite_affineHyperellipticPoints_of_numberField {K : Type u} [Field K] [NumberField K]
    {f : Polynomial K} (hf : Squarefree f) (hd : 5 ≤ f.natDegree) :
    (affineHyperellipticPoints f).Finite := by
  have := hasFaltingsMordell_of_numberField K
  exact finite_affineHyperellipticPoints two_ne_zero hf hd

/-- Over a number field `K`, `{x : K | IsSquare (f.eval x)}` is finite for `5 ≤ f.natDegree`. -/
@[megatheorem_corollary]
theorem finite_isSquare_eval_of_numberField {K : Type u} [Field K] [NumberField K]
    {f : Polynomial K} (hf : Squarefree f) (hd : 5 ≤ f.natDegree) :
    {x : K | IsSquare (f.eval x)}.Finite := by
  have := hasFaltingsMordell_of_numberField K; exact finite_isSquare_eval two_ne_zero hf hd

/-! ### 7. Base cases and hypothesis-sharpness witnesses (under standard Lean axioms) -/
private theorem separable_X_pow_six_add_one {K : Type*} [Field K] (h6 : (6 : K) ≠ 0) :
    (X ^ 6 + 1 : Polynomial K).Separable := by
  refine ⟨1, -C (6 : K)⁻¹ * X, ?_⟩
  have hderiv : Polynomial.derivative (X ^ 6 + 1 : Polynomial K) = C 6 * X ^ 5 := by
    simp [derivative_pow]
  have hinv : C (6 : K)⁻¹ * C (6 : K) = 1 := by rw [← map_mul, inv_mul_cancel₀ h6, map_one]
  rw [hderiv]
  calc (1 : Polynomial K) * (X ^ 6 + 1) + (-C (6 : K)⁻¹ * X) * (C 6 * X ^ 5)
    _ = 1 + (1 - C (6 : K)⁻¹ * C 6) * X ^ 6 := by ring
    _ = 1 := by rw [hinv, sub_self, zero_mul, add_zero]

private theorem natDegree_X_pow_six_add_one {K : Type*} [Field K] :
    (X ^ 6 + 1 : Polynomial K).natDegree = 6 := by compute_degree!

/-- **Genus-`2` hyperelliptic model witness**: when `2 ≠ 0` and `6 ≠ 0`, `X ^ 6 + 1` defines a
smooth, proper, geometrically integral curve over `Spec K` of genus `2`. -/
theorem genus_hyperellipticCurve_X_pow_six_add_one {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h6 : (6 : K) ≠ 0) :
    ∃ (hf : Squarefree (X ^ 6 + 1 : Polynomial K))
      (hd : 1 ≤ (X ^ 6 + 1 : Polynomial K).natDegree),
      SmoothOfRelativeDimension 1 (hyperellipticCurve hf hd ↘ Spec (.of K)) ∧
        GeometricallyIntegral (hyperellipticCurve hf hd ↘ Spec (.of K)) ∧
        (hyperellipticCurve hf hd).genus K = 2 := by
  have hsep : (X ^ 6 + 1 : Polynomial K).Separable := separable_X_pow_six_add_one h6
  have hd : 1 ≤ (X ^ 6 + 1 : Polynomial K).natDegree := by rw [natDegree_X_pow_six_add_one]; decide
  have hg : (hyperellipticCurve hsep.squarefree hd).genus K = 2 :=
    (genus_hyperellipticCurve h2 hsep.squarefree hd).trans (by rw [natDegree_X_pow_six_add_one])
  exact ⟨hsep.squarefree, hd, smoothOfRelativeDimension_one_hyperellipticCurve h2 hsep hd,
    geometricallyIntegral_hyperellipticCurve h2 hsep hd, hg⟩

/-- **Unconditional finite-field witness**: over any finite field `K` with `2 ≠ 0` and `6 ≠ 0`,
`X ^ 6 + 1` is separable of degree `6 ≥ 5` with finitely many affine points. -/
theorem finite_affineHyperellipticPoints_X_pow_six_add_one_of_finite {K : Type u} [Field K]
    [Finite K] (h2 : (2 : K) ≠ 0) (h6 : (6 : K) ≠ 0) :
    (X ^ 6 + 1 : Polynomial K).Separable ∧ 5 ≤ (X ^ 6 + 1 : Polynomial K).natDegree ∧
      (affineHyperellipticPoints (X ^ 6 + 1 : Polynomial K)).Finite := by
  have hsep : (X ^ 6 + 1 : Polynomial K).Separable := separable_X_pow_six_add_one h6
  have hd : 5 ≤ (X ^ 6 + 1 : Polynomial K).natDegree := by rw [natDegree_X_pow_six_add_one]; decide
  exact ⟨hsep, hd, finite_affineHyperellipticPoints_of_separable h2 hsep hd⟩

/-- **Concrete `ZMod 5` instantiation**: `2 ≠ 0`, `6 ≠ 0`, and finite affine points. -/
theorem finite_affineHyperellipticPoints_X_pow_six_add_one_zmod_five :
    (2 : ZMod 5) ≠ 0 ∧ (6 : ZMod 5) ≠ 0 ∧
      (affineHyperellipticPoints (X ^ 6 + 1 : Polynomial (ZMod 5))).Finite :=
  ⟨by decide, by decide, Set.toFinite _⟩

/-- **Sharpness of `5 ≤ f.natDegree`**: `X : Polynomial ℚ` is squarefree with infinite locus. -/
theorem infinite_affineHyperellipticPoints_X_rat :
    Squarefree (X : Polynomial ℚ) ∧ (X : Polynomial ℚ).natDegree < 5 ∧
      (affineHyperellipticPoints (X : Polynomial ℚ)).Infinite := by
  refine ⟨irreducible_X.squarefree, by rw [natDegree_X]; decide, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (((n : ℚ) ^ 2, (n : ℚ)) : ℚ × ℚ))
    (fun m n h ↦ Nat.cast_injective (R := ℚ) (congrArg Prod.snd h)) fun n ↦ ?_
  simp [mem_affineHyperellipticPoints_iff]

/-- **Sharpness of `Squarefree f` at degree `6`**: `X ^ 6 : Polynomial ℚ` has infinite locus. -/
theorem infinite_affineHyperellipticPoints_X_pow_six_rat :
    ¬ Squarefree (X ^ 6 : Polynomial ℚ) ∧ 5 ≤ (X ^ 6 : Polynomial ℚ).natDegree ∧
      (affineHyperellipticPoints (X ^ 6 : Polynomial ℚ)).Infinite := by
  have hnsqf : ¬ Squarefree (X ^ 6 : Polynomial ℚ) := fun h ↦
    Polynomial.not_isUnit_X (h X ⟨X ^ 4, by ring⟩)
  refine ⟨hnsqf, by rw [natDegree_X_pow]; decide, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (((n : ℚ), (n : ℚ) ^ 3) : ℚ × ℚ))
    (fun m n h ↦ Nat.cast_injective (R := ℚ) (congrArg Prod.fst h)) fun n ↦ ?_
  rw [mem_affineHyperellipticPoints_iff, eval_pow, eval_X]; ring

/-- **Sharpness of `[HasFaltingsMordell K]`**: over `AlgebraicClosure ℚ`, `X ^ 6 + 1` is separable
of degree `6 ≥ 5` yet has infinitely many affine points. -/
theorem infinite_affineHyperellipticPoints_X_pow_six_add_one_algebraicClosure_rat :
    (2 : AlgebraicClosure ℚ) ≠ 0 ∧ (X ^ 6 + 1 : Polynomial (AlgebraicClosure ℚ)).Separable ∧
      5 ≤ (X ^ 6 + 1 : Polynomial (AlgebraicClosure ℚ)).natDegree ∧
      (affineHyperellipticPoints (X ^ 6 + 1 : Polynomial (AlgebraicClosure ℚ))).Infinite := by
  let Ω := AlgebraicClosure ℚ
  have hsep : (X ^ 6 + 1 : Polynomial Ω).Separable := separable_X_pow_six_add_one (by norm_num)
  have hd : 5 ≤ (X ^ 6 + 1 : Polynomial Ω).natDegree := by rw [natDegree_X_pow_six_add_one]; decide
  have hex (n : ℕ) : ∃ y : Ω, y ^ 2 = (n : Ω) ^ 6 + 1 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 - C ((n : Ω) ^ 6 + 1))
      (by rw [degree_X_pow_sub_C two_pos]; decide)
    exact ⟨y, sub_eq_zero.mp (by simpa [IsRoot] using hy)⟩
  refine ⟨two_ne_zero, hsep, hd, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n : Ω), (hex n).choose))
    (fun m n h ↦ Nat.cast_injective (R := Ω) (congrArg Prod.fst h)) fun n ↦ ?_
  rw [mem_affineHyperellipticPoints_iff]; simpa using (hex n).choose_spec

end AlgebraicGeometry
