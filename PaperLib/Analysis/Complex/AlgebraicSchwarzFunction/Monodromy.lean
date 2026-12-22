module

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.SlitContinuation
import PaperLib.Analysis.Complex.PolynomialRootBounds
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Monodromy and Connectedness of Smooth Planar Algebraic Curves

Global topological and monodromy properties of planar complex algebraic curves `Q(z, w) = 0`:
smooth base locus and affine curve, irreducibility of Wirtinger complexifications of real algebraic
curves with infinitely many real zeros, connectedness of the smooth affine curve of an irreducible
polynomial, global propagation of algebraic reflection relations along branches, and existence of
single-valued analytic branches on shifted half-planes.

## Main declarations

* `Complex.smoothAlgebraicCurveBase`, `Complex.smoothAlgebraicCurveBase_def`,
  `Complex.mem_smoothAlgebraicCurveBase`, `Complex.isOpen_smoothAlgebraicCurveBase`,
  `Complex.finite_compl_smoothAlgebraicCurveBase`, `Complex.isConnected_smoothAlgebraicCurveBase`
* `Complex.smoothAlgebraicCurve`, `Complex.smoothAlgebraicCurve_def`,
  `Complex.mem_smoothAlgebraicCurve`
* `Complex.irreducible_complexifyRealPoly_of_infinite`
* `Complex.isConnected_smoothAlgebraicCurve`
* `Complex.algebraic_relation_on_branch_of_local`
* `Complex.exists_algebraic_branch_on_halfPlane`

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate

/-! ### Section 1: Smooth Algebraic Curve and Base Locus -/

section SmoothCurve

/-- The smooth base locus of a bivariate complex polynomial `Q(z, w)`, consisting of all `z ∈ ℂ`
at which neither the leading `w`-coefficient nor the `w`-discriminant of `toPolyInSecond Q`
vanishes. -/
def smoothAlgebraicCurveBase (Q : MvPolynomial (Fin 2) ℂ) : Set ℂ :=
  {z : ℂ | ((toPolyInSecond Q).leadingCoeff).eval z ≠ 0 ∧ ((toPolyInSecond Q).discr).eval z ≠ 0}

/-- Unfolded characterization of `smoothAlgebraicCurveBase`. -/
theorem smoothAlgebraicCurveBase_def (Q : MvPolynomial (Fin 2) ℂ) :
    smoothAlgebraicCurveBase Q =
      {z : ℂ | ((toPolyInSecond Q).leadingCoeff).eval z ≠ 0 ∧
        ((toPolyInSecond Q).discr).eval z ≠ 0} := by rfl

@[simp, grind =]
theorem mem_smoothAlgebraicCurveBase {Q : MvPolynomial (Fin 2) ℂ} {z : ℂ} :
    z ∈ smoothAlgebraicCurveBase Q ↔
      ((toPolyInSecond Q).leadingCoeff).eval z ≠ 0 ∧
        ((toPolyInSecond Q).discr).eval z ≠ 0 := by rfl

/-- The smooth affine curve associated to `Q(z, w) = 0` over `smoothAlgebraicCurveBase Q`. -/
def smoothAlgebraicCurve (Q : MvPolynomial (Fin 2) ℂ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ∈ smoothAlgebraicCurveBase Q ∧ MvPolynomial.eval ![p.1, p.2] Q = 0}

/-- Unfolded characterization of `smoothAlgebraicCurve`. -/
theorem smoothAlgebraicCurve_def (Q : MvPolynomial (Fin 2) ℂ) :
    smoothAlgebraicCurve Q =
      {p : ℂ × ℂ | p.1 ∈ smoothAlgebraicCurveBase Q ∧ MvPolynomial.eval ![p.1, p.2] Q = 0} := by
  rfl

@[simp, grind =]
theorem mem_smoothAlgebraicCurve {Q : MvPolynomial (Fin 2) ℂ} {p : ℂ × ℂ} :
    p ∈ smoothAlgebraicCurve Q ↔
      p.1 ∈ smoothAlgebraicCurveBase Q ∧ MvPolynomial.eval ![p.1, p.2] Q = 0 := by rfl

/-- The smooth base locus `smoothAlgebraicCurveBase Q` is open in `ℂ`. -/
theorem isOpen_smoothAlgebraicCurveBase (Q : MvPolynomial (Fin 2) ℂ) :
    IsOpen (smoothAlgebraicCurveBase Q) := by
  rw [smoothAlgebraicCurveBase_def]
  exact (isOpen_ne_fun (toPolyInSecond Q).leadingCoeff.continuous continuous_const).inter
    (isOpen_ne_fun (toPolyInSecond Q).discr.continuous continuous_const)

private lemma toPolyInSecond_ne_zero {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0) :
    toPolyInSecond Q ≠ 0 := fun h ↦ hQ (toPolyInSecond.injective (by rw [h, map_zero]))

/-- For an irreducible polynomial `Q ∈ ℂ[z, w]`, the complement of `smoothAlgebraicCurveBase Q`
is finite. -/
theorem finite_compl_smoothAlgebraicCurveBase {Q : MvPolynomial (Fin 2) ℂ} (hQ : Irreducible Q) :
    (smoothAlgebraicCurveBase Q)ᶜ.Finite := by
  classical
  have hB_ne := mul_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr (toPolyInSecond_ne_zero hQ.ne_zero))
    (discr_toPolyInSecond_ne_zero_of_irreducible hQ)
  refine (((toPolyInSecond Q).leadingCoeff * (toPolyInSecond Q).discr).roots.toFinset.finite_toSet
    ).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB_ne, Polynomial.IsRoot,
    Polynomial.eval_mul]
  rw [Set.mem_compl_iff, mem_smoothAlgebraicCurveBase, not_and_or, not_ne_iff, not_ne_iff] at hz
  exact mul_eq_zero.mpr hz

/-- For an irreducible polynomial `Q ∈ ℂ[z, w]`, the smooth base locus `smoothAlgebraicCurveBase Q`
is connected. -/
theorem isConnected_smoothAlgebraicCurveBase {Q : MvPolynomial (Fin 2) ℂ} (hQ : Irreducible Q) :
    IsConnected (smoothAlgebraicCurveBase Q) := by
  simpa only [compl_compl] using
    (finite_compl_smoothAlgebraicCurveBase hQ).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)

end SmoothCurve

/-! ### Section 2: Irreducibility of Complexified Real Polynomials -/

section ComplexificationIrreducibility

private lemma hermitianInvolution_involutive (Q : MvPolynomial (Fin 2) ℂ) :
    hermitianInvolution (hermitianInvolution Q) = Q := by
  simp only [hermitianInvolution_def, MvPolynomial.map_rename]
  rw [MvPolynomial.rename_rename, MvPolynomial.map_map,
    show (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id by
      ext i; fin_cases i <;> rfl,
    show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ by ext x; simp,
    MvPolynomial.rename_id_apply, MvPolynomial.map_id]

private noncomputable def hermitianInvolutionEquiv :
    MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ where
  toFun := hermitianInvolution
  invFun := hermitianInvolution
  left_inv := hermitianInvolution_involutive
  right_inv := hermitianInvolution_involutive
  map_mul' _ _ := by simp [hermitianInvolution_def]
  map_add' _ _ := by simp [hermitianInvolution_def]

private lemma hermitianInvolution_mul (p q : MvPolynomial (Fin 2) ℂ) :
    hermitianInvolution (p * q) = hermitianInvolution p * hermitianInvolution q :=
  hermitianInvolutionEquiv.map_mul p q

private lemma hermitianInvolution_C (c : ℂ) :
    hermitianInvolution (MvPolynomial.C c) = MvPolynomial.C (conj c) := by
  simp [hermitianInvolution_def]

private noncomputable def uncomplexifyAlgHom :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X (0 : Fin 2) - MvPolynomial.C Complex.I * MvPolynomial.X 1]

private noncomputable def complexifyAlgHom :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1),
      MvPolynomial.C (1 / (2 * Complex.I) : ℂ) * (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1)]

private lemma complexifyAlgHom_uncomplexifyAlgHom (Q : MvPolynomial (Fin 2) ℂ) :
    complexifyAlgHom (uncomplexifyAlgHom Q) = Q := by
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) *
      MvPolynomial.C (1 / (2 * Complex.I) : ℂ) = MvPolynomial.C (1 / 2 : ℂ) := by
    rw [← map_mul]; congr 1; field_simp [Complex.I_ne_zero]
  have h2 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (2 : ℂ) = 1 :=
    by rw [← map_mul]; norm_num
  have hcomp : complexifyAlgHom.comp uncomplexifyAlgHom = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i
    · change complexifyAlgHom (uncomplexifyAlgHom (MvPolynomial.X 0)) = MvPolynomial.X 0
      simp only [uncomplexifyAlgHom, complexifyAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, hI, ← mul_add, show (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) +
        (MvPolynomial.X 0 - MvPolynomial.X 1) = MvPolynomial.C (2 : ℂ) * MvPolynomial.X 0 by
          rw [map_ofNat]; ring, ← mul_assoc, h2, one_mul]
    · change complexifyAlgHom (uncomplexifyAlgHom (MvPolynomial.X 1)) = MvPolynomial.X 1
      simp only [uncomplexifyAlgHom, complexifyAlgHom, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, hI, ← mul_sub, show (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) -
        (MvPolynomial.X 0 - MvPolynomial.X 1) = MvPolynomial.C (2 : ℂ) * MvPolynomial.X 1 by
          rw [map_ofNat]; ring, ← mul_assoc, h2, one_mul]
  exact AlgHom.congr_fun hcomp Q

private lemma map_conj_uncomplexifyAlgHom (Q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.map (starRingEnd ℂ) (uncomplexifyAlgHom Q) =
      uncomplexifyAlgHom (hermitianInvolution Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [uncomplexifyAlgHom, hermitianInvolution_C]
  | add p q hp hq => simp only [map_add, hermitianInvolution_def] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, hermitianInvolution_mul, map_mul]; congr 1
    fin_cases i <;> simp [uncomplexifyAlgHom, hermitianInvolution_def, sub_eq_add_neg]

private lemma exists_complexifyRealPoly_eq_of_hermitian {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : hermitianInvolution Q = Q) :
    ∃ P : MvPolynomial (Fin 2) ℝ, complexifyRealPoly P = Q := by
  classical
  set S : MvPolynomial (Fin 2) ℂ := uncomplexifyAlgHom Q
  have hS_conj : MvPolynomial.map (starRingEnd ℂ) S = S := by
    rw [show S = uncomplexifyAlgHom Q from rfl, map_conj_uncomplexifyAlgHom, hQ]
  refine ⟨∑ m ∈ S.support, MvPolynomial.monomial m (S.coeff m).re, ?_⟩
  have hP_map : MvPolynomial.map Complex.ofRealHom
      (∑ m ∈ S.support, MvPolynomial.monomial m (S.coeff m).re) = S := by
    ext m
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_ite_eq, MvPolynomial.mem_support_iff]
    split_ifs with hm
    · exact Complex.conj_eq_iff_re.mp (by
        simpa [MvPolynomial.coeff_map] using congrArg (fun p ↦ p.coeff m) hS_conj)
    · push Not at hm; simp [hm]
  rw [complexifyRealPoly_def]
  exact (congrArg complexifyAlgHom hP_map).trans (complexifyAlgHom_uncomplexifyAlgHom Q)

private lemma finite_real_zeros_of_coprime_factor {R : MvPolynomial (Fin 2) ℂ}
    (hR_irr : Irreducible R) (hnot_assoc : ¬ Associated (hermitianInvolution R) R) :
    {z : ℂ | MvPolynomial.eval ![z, conj z] R = 0 ∧
      MvPolynomial.eval ![z, conj z] (hermitianInvolution R) = 0}.Finite := by
  classical
  let f := toPolyInSecond R
  let g := toPolyInSecond (hermitianInvolution R)
  have hf_irr : Irreducible f := (MulEquiv.irreducible_iff toPolyInSecond.toMulEquiv).mpr hR_irr
  by_cases hdeg : f.natDegree = 0
  · set r : Polynomial ℂ := f.coeff 0
    have hf_eq : f = Polynomial.C r := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hr_ne : r ≠ 0 := fun h0 ↦ hf_irr.ne_zero (by rw [hf_eq, h0, Polynomial.C_0])
    refine (r.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hr_ne, Polynomial.IsRoot]
    have h1 := hz.1
    rwa [← eval_map_toPolyInSecond, show toPolyInSecond R = f from rfl, hf_eq,
      Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom] at h1
  · have hnot_dvd : ¬ f ∣ g := fun hdvd ↦ by
      have hRstar_irr : Irreducible (hermitianInvolution R) :=
        (MulEquiv.irreducible_iff hermitianInvolutionEquiv.toMulEquiv).mpr hR_irr
      obtain ⟨u, hu⟩ := (map_dvd_iff toPolyInSecond.toMulEquiv).mp hdvd
      exact (hRstar_irr.isUnit_or_isUnit hu).elim hR_irr.not_isUnit
        fun huu ↦ hnot_assoc (Associated.symm ⟨huu.unit, hu.symm⟩)
    let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    have hf_prim : f.IsPrimitive := hf_irr.isPrimitive hdeg
    have hcopK := ((hf_prim.irreducible_iff_irreducible_map_fraction_map.mp
      hf_irr).isCoprime_or_dvd (g.map ι)).resolve_right fun hd ↦
        hnot_dvd ((hf_prim.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)).mpr hd)
    have hres_ne : Polynomial.resultant f g ≠ 0 := fun h0 ↦
      Polynomial.resultant_ne_zero _ _ hcopK <| by
        change Polynomial.resultant (f.map ι) (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = 0
        rw [Polynomial.natDegree_map_eq_of_injective hι_inj,
          Polynomial.natDegree_map_eq_of_injective hι_inj, Polynomial.resultant_map_map, h0,
          map_zero]
    obtain ⟨p, q, -, -, hpq⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hdeg)
    refine ((Polynomial.resultant f g).roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hres_ne, Polynomial.IsRoot]
    have hev := congrArg (fun H : Polynomial (Polynomial ℂ) ↦
      (H.map (Polynomial.evalRingHom z)).eval (conj z)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hev
    rw [(eval_map_toPolyInSecond R z (conj z)).trans hz.1,
      (eval_map_toPolyInSecond (hermitianInvolution R) z (conj z)).trans hz.2,
      zero_mul, zero_mul, add_zero] at hev
    exact hev.symm

/-- **Irreducibility of complexified real algebraic curves**: if a real bivariate polynomial
`P ∈ ℝ[x, y]` is irreducible and its real zero locus `realPolyZeroLocus P` is infinite, then its
Wirtinger complexification `complexifyRealPoly P ∈ ℂ[z, w]` is irreducible. -/
theorem irreducible_complexifyRealPoly_of_infinite {P : MvPolynomial (Fin 2) ℝ}
    (hP : Irreducible P) (hinf : (realPolyZeroLocus P).Infinite) :
    Irreducible (complexifyRealPoly P) := by
  classical
  set Q : MvPolynomial (Fin 2) ℂ := complexifyRealPoly P
  have hQ_ne : Q ≠ 0 := complexifyRealPoly_ne_zero hP.ne_zero
  have hQ_herm : hermitianInvolution Q = Q := complexifyRealPoly_hermitian P
  have hQ_not_unit : ¬ IsUnit Q := fun hu ↦ by
    obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hcre : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp <|
      MvPolynomial.C_injective (Fin 2) ℂ (by simpa [hceq, hermitianInvolution_C] using hQ_herm)
    exact hP.not_isUnit (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
      ⟨c.re, IsUnit.mk0 _ fun h0 ↦ hcu.ne_zero (by rw [← hcre, h0, Complex.ofReal_zero]),
        complexifyRealPoly_injective (by rw [complexifyRealPoly_C, hcre, ← hceq])⟩)
  by_contra hred; rw [irreducible_iff] at hred; push Not at hred
  obtain ⟨A, B, hQAB, hAnu, hBnu⟩ := hred hQ_not_unit
  obtain ⟨factors, hfactors_prime, hfactors_prod⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors A fun h0 ↦ hQ_ne (by rw [hQAB, h0, zero_mul])
  obtain ⟨R, hR_mem⟩ := Multiset.exists_mem_of_ne_zero (s := factors) fun h0 ↦
    hAnu (hfactors_prod.isUnit_iff.mp (by rw [h0, Multiset.prod_zero]; exact isUnit_one))
  have hR_irr : Irreducible R := (hfactors_prime R hR_mem).irreducible
  have hR_dvd_A : R ∣ A := (Multiset.dvd_prod hR_mem).trans hfactors_prod.dvd
  have hR_dvd_Q : R ∣ Q := hR_dvd_A.trans ⟨B, hQAB⟩
  have hR_not_assoc_Q : ¬ Associated R Q := by
    rintro ⟨u, hu⟩; obtain ⟨C, hAC⟩ := hR_dvd_A
    have h1 : R * (C * B) = R * (u : MvPolynomial (Fin 2) ℂ) := by
      rw [← mul_assoc, ← hAC, ← hQAB, hu]
    exact hBnu (isUnit_of_mul_isUnit_right ((mul_left_cancel₀ hR_irr.ne_zero h1).symm ▸ u.isUnit))
  set R_star : MvPolynomial (Fin 2) ℂ := hermitianInvolution R
  have hRstar_irr : Irreducible R_star :=
    (MulEquiv.irreducible_iff hermitianInvolutionEquiv.toMulEquiv).mpr hR_irr
  have hRstar_dvd_Q : R_star ∣ Q :=
    hQ_herm ▸ (map_dvd_iff hermitianInvolutionEquiv.toMulEquiv).mpr hR_dvd_Q
  have hherm_factor : ∀ {X₁ X₂ : MvPolynomial (Fin 2) ℂ},
      Q = X₁ * X₂ → hermitianInvolution X₁ = X₁ → X₁ ≠ 0 → IsUnit X₁ ∨ IsUnit X₂ :=
    fun {X₁ X₂} hQ12 hX₁ hX₁_ne ↦ by
      have hX₂ : hermitianInvolution X₂ = X₂ := mul_left_cancel₀ hX₁_ne <| by
        simpa [hQ12, hermitianInvolution_mul, hX₁] using hQ_herm
      obtain ⟨P₁, hP₁⟩ := exists_complexifyRealPoly_eq_of_hermitian hX₁
      obtain ⟨P₂, hP₂⟩ := exists_complexifyRealPoly_eq_of_hermitian hX₂
      have hPP : P = P₁ * P₂ :=
        complexifyRealPoly_injective (by rw [complexifyRealPoly_mul, hP₁, hP₂, ← hQ12])
      exact (hP.isUnit_or_isUnit hPP).imp (fun h ↦ hP₁ ▸ h.map complexifyRealPolyHom)
        (fun h ↦ hP₂ ▸ h.map complexifyRealPolyHom)
  by_cases hassoc : Associated R_star R
  · obtain ⟨u, hu⟩ := hassoc.symm
    obtain ⟨α, _, hαeq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have hRstar_eq : R_star = MvPolynomial.C α * R := by rw [← hu, hαeq, mul_comm]
    have hα_norm : conj α * α = 1 := by
      have h1 : hermitianInvolution R_star = R := hermitianInvolution_involutive R
      rw [hRstar_eq, hermitianInvolution_mul, hermitianInvolution_C,
        show hermitianInvolution R = R_star from rfl, hRstar_eq, ← mul_assoc, ← map_mul] at h1
      exact MvPolynomial.C_injective (Fin 2) ℂ
        (mul_right_cancel₀ hR_irr.ne_zero (by simpa using h1))
    set c : ℂ := if α = -1 then Complex.I else 1 + α
    have hc_ne : c ≠ 0 := by
      dsimp only [c]; split_ifs with hα1
      · exact Complex.I_ne_zero
      · exact fun h0 ↦ hα1 (by linear_combination h0)
    have hc_eq : conj c * α = c := by
      dsimp only [c]; split_ifs with hα1 <;> simp [hα1, add_mul, hα_norm, add_comm]
    set R' : MvPolynomial (Fin 2) ℂ := MvPolynomial.C c * R
    have hR'_herm : hermitianInvolution R' = R' := by
      rw [show R' = MvPolynomial.C c * R from rfl, hermitianInvolution_mul, hermitianInvolution_C,
        show hermitianInvolution R = R_star from rfl, hRstar_eq, ← mul_assoc, ← map_mul, hc_eq]
    obtain ⟨T, hRT⟩ := hR_dvd_Q
    set S' : MvPolynomial (Fin 2) ℂ := MvPolynomial.C c⁻¹ * T
    have hQS' : Q = R' * S' := by
      rw [show R' * S' = MvPolynomial.C (c * c⁻¹) * (R * T) by simp only [R', S', map_mul]; ring,
        mul_inv_cancel₀ hc_ne, map_one, one_mul, hRT]
    rcases hherm_factor hQS' hR'_herm (mul_ne_zero (by simpa using hc_ne) hR_irr.ne_zero) with
      hR'u | hS'u
    · exact hR_irr.not_isUnit (isUnit_of_mul_isUnit_right hR'u)
    · exact hR_not_assoc_Q (Associated.trans
        ⟨((IsUnit.mk0 c hc_ne).map MvPolynomial.C).unit, by simp [R', mul_comm]⟩
        ⟨hS'u.unit, hQS'.symm⟩)
  · have hnot_dvd : ¬ R_star ∣ R := fun ⟨u, hu⟩ ↦
      (hR_irr.isUnit_or_isUnit hu).elim hRstar_irr.not_isUnit fun hu₂ ↦ hassoc ⟨hu₂.unit, hu.symm⟩
    obtain ⟨T, hRT⟩ := hR_dvd_Q
    obtain ⟨W, hTW⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hRstar_irr).dvd_or_dvd
      (hRT ▸ hRstar_dvd_Q)).resolve_left hnot_dvd
    have hQ_eq : Q = (R * R_star) * W := by rw [hRT, hTW]; ring
    have hRR_herm : hermitianInvolution (R * R_star) = R * R_star := by
      rw [hermitianInvolution_mul, show hermitianInvolution R = R_star from rfl,
        hermitianInvolution_involutive, mul_comm]
    have hWu : IsUnit W :=
      (hherm_factor hQ_eq hRR_herm (mul_ne_zero hR_irr.ne_zero hRstar_irr.ne_zero)).resolve_left
        fun hRRu ↦ hR_irr.not_isUnit (isUnit_of_mul_isUnit_left hRRu)
    obtain ⟨w₀, hw₀u, hw₀eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hWu
    refine hinf ((finite_real_zeros_of_coprime_factor hR_irr hassoc).subset fun z hz ↦ ?_)
    have hQz : MvPolynomial.eval ![z, conj z] Q = 0 := by
      rw [show Q = complexifyRealPoly P from rfl, eval_complexifyRealPoly,
        mem_realPolyZeroLocus.mp hz, Complex.ofReal_zero]
    rw [hQ_eq, hw₀eq, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      show MvPolynomial.eval ![z, conj z] R_star = conj (MvPolynomial.eval ![z, conj z] R) by
        simp [R_star]] at hQz
    have hRz : MvPolynomial.eval ![z, conj z] R = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hQz).resolve_right hw₀u.ne_zero)).elim id fun h0 ↦ by
        simpa using congrArg conj h0
    exact ⟨hRz, by simp [hRz]⟩

end ComplexificationIrreducibility

/-! ### Section 3: Connectedness of Smooth Irreducible Algebraic Curves -/

section Connectedness

private lemma natDegree_map_eval_toPolyInSecond {Q : MvPolynomial (Fin 2) ℂ} {z : ℂ}
    (hz : z ∈ smoothAlgebraicCurveBase Q) :
    ((toPolyInSecond Q).map (Polynomial.evalRingHom z)).natDegree = (toPolyInSecond Q).natDegree :=
  Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom z) hz.1

private lemma separable_map_eval_toPolyInSecond {Q : MvPolynomial (Fin 2) ℂ} {z : ℂ}
    (hz : z ∈ smoothAlgebraicCurveBase Q) :
    ((toPolyInSecond Q).map (Polynomial.evalRingHom z)).Separable :=
  ((toPolyInSecond Q).separable_map_iff_map_discr_ne_zero (Polynomial.evalRingHom z) hz.1).mpr hz.2

private lemma exists_local_analytic_sheets {Q : MvPolynomial (Fin 2) ℂ}
    {z₀ : ℂ} (hz₀ : z₀ ∈ smoothAlgebraicCurveBase Q) :
    ∃ (r : ℝ) (σ : Fin (toPolyInSecond Q).natDegree → ℂ → ℂ),
      0 < r ∧ Metric.ball z₀ r ⊆ smoothAlgebraicCurveBase Q ∧
      (∀ i, AnalyticOnNhd ℂ (σ i) (Metric.ball z₀ r)) ∧
      ∀ z ∈ Metric.ball z₀ r,
        Function.Injective (fun i ↦ σ i z) ∧
        ∀ w : ℂ, MvPolynomial.eval ![z, w] Q = 0 ↔ ∃ i, σ i z = w := by
  classical
  let P := toPolyInSecond Q
  let d := P.natDegree
  let X := smoothAlgebraicCurveBase Q
  let Fz : ℂ → Polynomial ℂ := fun z ↦ P.map (Polynomial.evalRingHom z)
  let Fu : ↥X → Polynomial ℂ := fun b ↦ Fz b.val
  have hFu_cont : ∀ i ≤ d, Continuous (fun b : ↥X ↦ (Fu b).coeff i) := fun i _ ↦ by
    simp only [Fu, Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact (P.coeff i).continuous.comp continuous_subtypeVal
  have hFu_deg : ∀ b : ↥X, (Fu b).natDegree = d :=
    fun b ↦ natDegree_map_eval_toPolyInSecond b.property
  have hFu_sep : ∀ b : ↥X, (Fu b).Separable := fun b ↦ separable_map_eval_toPolyInSecond b.property
  obtain ⟨U_sub, hU_sub_open, hz₀_sub, σ_sub, hσ_sub_cont, hσ_sub⟩ :=
    TauCeti.Polynomial.exists_continuousOn_isRoot_iff hFu_cont hFu_deg (hFu_sep ⟨z₀, hz₀⟩)
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp
    ((isOpen_smoothAlgebraicCurveBase Q).isOpenMap_subtypeVal U_sub hU_sub_open)
    z₀ ⟨⟨z₀, hz₀⟩, hz₀_sub, rfl⟩
  have hball_X : Metric.ball z₀ r ⊆ X := fun z hz ↦ let ⟨b, _, h⟩ := hball_sub hz; h ▸ b.property
  have hmemU : ∀ {z : ℂ} (hz : z ∈ Metric.ball z₀ r), (⟨z, hball_X hz⟩ : ↥X) ∈ U_sub :=
    fun {z} hz ↦ by
      obtain ⟨b, hb, hbz⟩ := hball_sub hz; exact (Subtype.ext hbz : b = ⟨z, hball_X hz⟩) ▸ hb
  let σ : Fin d → ℂ → ℂ := fun i z ↦ if hz : z ∈ X then σ_sub i ⟨z, hz⟩ else 0
  have hFz_an : ∀ i ≤ d, AnalyticOnNhd ℂ (fun z ↦ (Fz z).coeff i) (Metric.ball z₀ r) :=
    fun i _ z _ ↦ by
      simp only [Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      exact AnalyticOnNhd.eval_polynomial (P.coeff i) z trivial
  have hσ_an : ∀ i, AnalyticOnNhd ℂ (σ i) (Metric.ball z₀ r) := fun i ↦ by
    have hcont : ContinuousOn (σ i) (Metric.ball z₀ r) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((hσ_sub_cont i).comp_continuous
        (Continuous.subtype_mk continuous_subtypeVal fun z ↦ hball_X z.property)
        fun z ↦ hmemU z.property).congr fun z ↦ by simp [σ, hball_X z.property]
    have hroot : ∀ z ∈ Metric.ball z₀ r, (Fz z).IsRoot (σ i z) := fun z hz ↦ by
      simpa only [σ, dite_eq_left (hball_X hz)] using
        ((hσ_sub ⟨z, hball_X hz⟩ (hmemU hz)).2 (σ_sub i ⟨z, hball_X hz⟩)).mpr ⟨i, rfl⟩
    exact TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot isOpen_ball hFz_an
      (fun z hz ↦ (hFu_deg ⟨z, hball_X hz⟩).le) hcont hroot fun z hz ↦ by
        simpa using (hFu_sep ⟨z, hball_X hz⟩).eval₂_derivative_ne_zero (RingHom.id ℂ) (hroot z hz)
  refine ⟨r, σ, hr_pos, hball_X, hσ_an, fun z hz ↦ ?_⟩
  obtain ⟨hinj, hiff⟩ := hσ_sub ⟨z, hball_X hz⟩ (hmemU hz)
  refine ⟨fun i j hij ↦ hinj (by simpa only [σ, dite_eq_left (hball_X hz)] using hij), fun w ↦ ?_⟩
  rw [← eval_map_toPolyInSecond]
  simpa only [Fu, Fz, Polynomial.IsRoot, σ, dite_eq_left (hball_X hz)] using hiff w

private lemma analyticOnNhd_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι)
    {U : Set ℂ} {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun z ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i z))).coeff j) U := by
  induction s using Finset.cons_induction generalizing j with
  | empty => simpa using analyticOnNhd_const (v := (1 : Polynomial ℂ).coeff j) (s := U)
  | @cons a s has ih =>
    have hs : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) U := fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have heq : (fun z ↦ (∏ i ∈ s.cons a has, (Polynomial.X - Polynomial.C (g i z))).coeff j) =
        fun z ↦ (if j = 0 then (0 : ℂ) else
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i z))).coeff (j - 1)) -
          g a z * (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i z))).coeff j := by
      ext z; rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j <;> simp
    rw [heq]; intro z hz
    have h1 : AnalyticAt ℂ (fun u ↦ if j = 0 then (0 : ℂ) else
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i u))).coeff (j - 1)) z := by
      split_ifs; exacts [analyticAt_const, ih hs (j - 1) z hz]
    exact h1.sub ((hg a (Finset.mem_cons_self a s) z hz).mul (ih hs j z hz))

private lemma norm_coeff_prod_X_sub_C_le (s : Finset ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ w ∈ s, ‖w‖ ≤ B) (j : ℕ) :
    ‖(∏ w ∈ s, (Polynomial.X - Polynomial.C w)).coeff j‖ ≤ (1 + B) ^ s.card := by
  classical
  have hsum : ∀ t : Finset ℂ, (∀ w ∈ t, ‖w‖ ≤ B) →
      ∑ i ∈ Finset.range (t.card + 1),
        ‖(∏ w ∈ t, (Polynomial.X - Polynomial.C w)).coeff i‖ ≤ (1 + B) ^ t.card := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t hat ih =>
      intro ht
      set q : Polynomial ℂ := ∏ w ∈ t, (Polynomial.X - Polynomial.C w)
      have hq_deg : q.natDegree ≤ t.card := (Polynomial.natDegree_prod_le t _).trans (by simp)
      rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
      have h1 : ∑ i ∈ Finset.range (t.card + 1 + 1),
          ‖((Polynomial.X - Polynomial.C a) * q).coeff i‖ ≤
          (∑ i ∈ Finset.range (t.card + 1 + 1), ‖(Polynomial.X * q).coeff i‖) +
            B * ∑ i ∈ Finset.range (t.card + 1 + 1), ‖q.coeff i‖ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        calc ‖(Polynomial.X * q).coeff i - a * q.coeff i‖
            ≤ ‖(Polynomial.X * q).coeff i‖ + ‖a‖ * ‖q.coeff i‖ := by
              simpa [norm_mul] using norm_sub_le ((Polynomial.X * q).coeff i) (a * q.coeff i)
          _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
              (ht a (Finset.mem_insert_self a t)) (norm_nonneg _)) _
      have hX : ∑ i ∈ Finset.range (t.card + 1 + 1), ‖(Polynomial.X * q).coeff i‖ =
          ∑ i ∈ Finset.range (t.card + 1), ‖q.coeff i‖ := by
        rw [Finset.sum_range_succ']; simp
      have hq' : ∑ i ∈ Finset.range (t.card + 1 + 1), ‖q.coeff i‖ =
          ∑ i ∈ Finset.range (t.card + 1), ‖q.coeff i‖ := by
        rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          norm_zero, add_zero]
      rw [hX, hq'] at h1
      calc _ ≤ (1 + B) * ∑ i ∈ Finset.range (t.card + 1), ‖q.coeff i‖ := by linarith
        _ ≤ (1 + B) * (1 + B) ^ t.card := mul_le_mul_of_nonneg_left
            (ih fun w hw ↦ ht w (Finset.mem_insert_of_mem hw)) (by linarith)
        _ = (1 + B) ^ (t.card + 1) := by rw [pow_succ']
  by_cases hj : j < s.card + 1
  · exact (Finset.single_le_sum (f := fun i ↦ ‖(∏ w ∈ s, (Polynomial.X - Polynomial.C w)).coeff i‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hj)).trans (hsum s hs)
  · have hdeg : (∏ w ∈ s, (Polynomial.X - Polynomial.C w)).natDegree ≤ s.card :=
      (Polynomial.natDegree_prod_le s _).trans (by simp)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; positivity

private lemma prod_X_sub_C_dvd_of_isRoot (s : Finset ℂ) {p : Polynomial ℂ}
    (hs : ∀ w ∈ s, p.IsRoot w) : (∏ w ∈ s, (Polynomial.X - Polynomial.C w)) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
        (∏ w ∈ s, (Polynomial.X - Polynomial.C w)) := IsCoprime.prod_right fun w hw ↦
      ⟨Polynomial.C (w - a)⁻¹, -Polynomial.C (w - a)⁻¹, by
        rw [show Polynomial.C (w - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          -Polynomial.C (w - a)⁻¹ * (Polynomial.X - Polynomial.C w) =
          Polynomial.C ((w - a)⁻¹ * (w - a)) by simp only [map_mul, map_sub]; ring]
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr fun (h : w = a) ↦ has (h ▸ hw)), map_one]⟩
    exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr (hs a (Finset.mem_insert_self a s)))
      (ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw))

private lemma meromorphicAt_of_norm_mul_pow_le {f : ℂ → ℂ} {b : ℂ} {r C : ℝ} {m : ℕ}
    (hr : 0 < r) (hf_an : AnalyticOnNhd ℂ f (Metric.ball b r \ {b}))
    (hbd : ∀ z ∈ Metric.ball b r \ {b}, ‖(z - b) ^ m * f z‖ ≤ C) : MeromorphicAt f b := by
  let G : ℂ → ℂ := fun z ↦ (z - b) ^ m * f z
  have hG_an : AnalyticAt ℂ (Function.update G b (limUnder (𝓝[≠] b) G)) b :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds b hr)
      (fun z hz ↦ (((analyticAt_id.sub analyticAt_const).pow m).mul
        (hf_an z hz)).differentiableAt.differentiableWithinAt)
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hbd z hz⟩).analyticAt (ball_mem_nhds b hr)
  refine ((((MeromorphicAt.id b).fun_sub (MeromorphicAt.const b b)).fun_zpow (-(m : ℤ))).fun_mul
    hG_an.meromorphicAt).congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.update_of_ne hz, show G z = (z - b) ^ m * f z from rfl, zpow_neg, zpow_natCast,
    id_eq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hz)), one_mul]

private lemma exists_root_bound_near_point {Q : MvPolynomial (Fin 2) ℂ} (hQ : Irreducible Q)
    (hdeg : 0 < (toPolyInSecond Q).natDegree) (b : ℂ) :
    ∃ (r C : ℝ) (m : ℕ), 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      Metric.ball b r \ {b} ⊆ smoothAlgebraicCurveBase Q ∧
      ∀ z ∈ Metric.ball b r \ {b}, ∀ w : ℂ,
        MvPolynomial.eval ![z, w] Q = 0 → ‖w‖ ≤ C / ‖z - b‖ ^ m := by
  classical
  let P := toPolyInSecond Q
  obtain ⟨q, hq_eq, hq_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr (toPolyInSecond_ne_zero hQ.ne_zero)) b
  set m : ℕ := P.leadingCoeff.rootMultiplicity b
  set c : ℝ := ‖q.eval b‖ / 2
  have hc_pos : 0 < c :=
    half_pos (norm_pos_iff.mpr fun h0 ↦ hq_ndvd (Polynomial.dvd_iff_isRoot.mpr h0))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp q.continuous.continuousAt.norm c hc_pos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp
    (((finite_compl_smoothAlgebraicCurveBase hQ).subset
      (Set.sdiff_subset (t := {b}))).isClosed.isOpen_compl) b (fun h ↦ h.2 rfl)
  set r : ℝ := min (min r₁ r₂) 1
  obtain ⟨C, hC_nn, hC⟩ :=
    Polynomial.exists_norm_le_div_pow_of_le_norm_leadingCoeff_eval P hdeg (M := ‖b‖ + 1) hc_pos m
  refine ⟨r, C, m, lt_min (lt_min hr₁_pos hr₂_pos) zero_lt_one, min_le_right _ _, hC_nn,
    fun z ⟨hzb, hne⟩ ↦ by_contra fun hnot ↦ hr₂
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hzb) ⟨hnot, hne⟩,
    fun z ⟨hzb, hne⟩ w hw ↦ ?_⟩
  have hzb_lt1 : ‖z - b‖ < 1 :=
    (Metric.mem_ball.mp hzb).trans_le (min_le_right _ _) |> fun h ↦ by rwa [← dist_eq_norm]
  have hq_ge : c ≤ ‖q.eval z‖ := by
    have h1 := hr₁ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzb)
    have h2 : 2 * c = ‖q.eval b‖ := by dsimp only [c]; ring
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have hlc_ge : c * ‖z - b‖ ^ m ≤ ‖P.leadingCoeff.eval z‖ := by
    rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left hq_ge (pow_nonneg (norm_nonneg _) m)
  exact hC (z - b) z w (sub_ne_zero.mpr hne) hzb_lt1.le (by linarith [norm_sub_norm_le z b]) hlc_ge
    (by rw [eval_map_toPolyInSecond]; exact hw)

private lemma norm_sum_mul_pow_le {p : Polynomial ℂ} {n M : ℕ} {z : ℂ} (hz1 : 1 ≤ ‖z‖)
    (hn : ∀ j < n, j ≤ M) :
    ‖∑ j ∈ Finset.range n, p.coeff j * z ^ j‖ ≤
      (∑ j ∈ Finset.range n, ‖p.coeff j‖) * ‖z‖ ^ M := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (hn j (Finset.mem_range.mp hj)))
      (norm_nonneg _))

private lemma exists_root_bound_at_infinity {Q : MvPolynomial (Fin 2) ℂ} (hQ : Irreducible Q)
    (hdeg : 0 < (toPolyInSecond Q).natDegree) :
    ∃ (R A : ℝ) (D : ℕ), 1 ≤ R ∧ 1 ≤ A ∧
      {z : ℂ | R < ‖z‖} ⊆ smoothAlgebraicCurveBase Q ∧
      ∀ z : ℂ, R < ‖z‖ → ∀ w : ℂ,
        MvPolynomial.eval ![z, w] Q = 0 → ‖w‖ ≤ A * ‖z‖ ^ D := by
  classical
  let P := toPolyInSecond Q
  let d := P.natDegree
  have hlc_ne := Polynomial.leadingCoeff_ne_zero.mpr (toPolyInSecond_ne_zero hQ.ne_zero)
  obtain ⟨R₀, hR₀⟩ := (finite_compl_smoothAlgebraicCurveBase hQ).isBounded.subset_closedBall (0 : ℂ)
  set L : ℕ := P.leadingCoeff.natDegree
  set α : ℝ := ‖P.leadingCoeff.leadingCoeff‖
  have hα_pos : 0 < α := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hlc_ne)
  set S_lc : ℝ := ∑ j ∈ Finset.range L, ‖P.leadingCoeff.coeff j‖
  set R : ℝ := max (max R₀ 1) (2 * S_lc / α + 1)
  have hR_ge1 : 1 ≤ R := (le_max_right R₀ 1).trans (le_max_left _ _)
  have hR_sub : {z : ℂ | R < ‖z‖} ⊆ smoothAlgebraicCurveBase Q := fun z hz ↦ by_contra fun hnot ↦ by
    have hle : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hnot
    have hR₀R : R₀ ≤ R := (le_max_left R₀ 1).trans (le_max_left _ _)
    linarith only [hle, hR₀R, show R < ‖z‖ from hz]
  have hlc_lb : ∀ z : ℂ, R < ‖z‖ → α / 2 ≤ ‖P.leadingCoeff.eval z‖ := fun z hz ↦ by
    by_cases hL0 : L = 0
    · have : ‖P.leadingCoeff.eval z‖ = α := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hL0, Polynomial.eval_C,
          show P.leadingCoeff.coeff 0 = P.leadingCoeff.leadingCoeff by rw [← hL0]; rfl]
      linarith only [hα_pos, this]
    · have hz1 : 1 ≤ ‖z‖ := hR_ge1.trans hz.le
      have htail : ‖∑ j ∈ Finset.range L, P.leadingCoeff.coeff j * z ^ j‖ ≤ S_lc * ‖z‖ ^ (L - 1) :=
        norm_sum_mul_pow_le hz1 fun j hj ↦ by omega
      have h2Slc : S_lc ≤ (α / 2) * ‖z‖ := by
        have hmul := (div_lt_iff₀ hα_pos).mp (lt_of_le_of_lt
          ((le_add_of_nonneg_right zero_le_one).trans
            (le_max_right (max R₀ 1) (2 * S_lc / α + 1))) hz)
        linarith only [hmul]
      have htri := norm_sub_norm_le (P.leadingCoeff.coeff L * z ^ L)
        (-(∑ j ∈ Finset.range L, P.leadingCoeff.coeff j * z ^ j))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow] at htri
      have hL_eq : ‖z‖ ^ L = ‖z‖ * ‖z‖ ^ (L - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hL0)]
      have hprod1 : 1 ≤ ‖z‖ * ‖z‖ ^ (L - 1) := one_le_mul_of_one_le_of_one_le hz1 (one_le_pow₀ hz1)
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      calc α / 2 ≤ (α / 2) * (‖z‖ * ‖z‖ ^ (L - 1)) :=
            le_mul_of_one_le_right (half_pos hα_pos).le hprod1
        _ = α * (‖z‖ * ‖z‖ ^ (L - 1)) - (α / 2 * ‖z‖) * ‖z‖ ^ (L - 1) := by ring
        _ ≤ α * ‖z‖ ^ L - S_lc * ‖z‖ ^ (L - 1) := by
            rw [← hL_eq]; exact sub_le_sub_left (mul_le_mul_of_nonneg_right h2Slc (by positivity)) _
        _ ≤ ‖P.leadingCoeff.coeff L‖ * ‖z‖ ^ L -
              ‖∑ j ∈ Finset.range L, P.leadingCoeff.coeff j * z ^ j‖ := sub_le_sub_left htail _
        _ ≤ _ := htri
  set D : ℕ := (Finset.range d).sup (fun i ↦ (P.coeff i).natDegree)
  set K : ℝ := (Finset.range d).sup' (Finset.nonempty_range_iff.mpr hdeg.ne')
    (fun i ↦ ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), ‖(P.coeff i).coeff j‖)
  set A : ℝ := max 1 ((d : ℝ) * (K / (α / 2)))
  refine ⟨R, A, D, hR_ge1, le_max_left _ _, hR_sub, fun z hz w hw ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := hR_ge1.trans hz.le
  let Fz : Polynomial ℂ := P.map (Polynomial.evalRingHom z)
  have hFz_deg : Fz.natDegree = d := natDegree_map_eval_toPolyInSecond (hR_sub hz)
  have hFz_pos : 0 < Fz.natDegree := by rw [hFz_deg]; exact hdeg
  refine (Polynomial.norm_le_cauchyPowerBound_of_isRoot hFz_pos
    (by rw [eval_map_toPolyInSecond]; exact hw)).trans ?_
  rw [Polynomial.cauchyPowerBound_of_natDegree_pos hFz_pos]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have hi_lt : i < d := hFz_deg ▸ Finset.mem_range.mp hi
  have hcoeff_bd : ‖(P.coeff i).eval z‖ ≤ K * ‖z‖ ^ D := by
    have hDi : (P.coeff i).natDegree ≤ D :=
      Finset.le_sup (f := fun k ↦ (P.coeff k).natDegree) (Finset.mem_range.mpr hi_lt)
    rw [Polynomial.eval_eq_sum_range]
    exact (norm_sum_mul_pow_le hz1 fun j hj ↦ by omega).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun k ↦ ∑ j ∈ Finset.range ((P.coeff k).natDegree + 1),
        ‖(P.coeff k).coeff j‖) (Finset.mem_range.mpr hi_lt)) (by positivity))
  have hK_nn : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (Finset.le_sup' (f := fun k ↦ ∑ j ∈ Finset.range ((P.coeff k).natDegree + 1),
      ‖(P.coeff k).coeff j‖) (Finset.mem_range.mpr hdeg))
  have hbase_le : (Fz.natDegree : ℝ) * ‖Fz.coeff i / Fz.leadingCoeff‖ ≤ A * ‖z‖ ^ D := by
    rw [hFz_deg, show Fz.leadingCoeff = P.leadingCoeff.eval z by
        simpa [Fz, Polynomial.coe_evalRingHom] using
          Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom z)
            (hR_sub hz).1,
      norm_div, show Fz.coeff i = (P.coeff i).eval z by
        simp [Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]]
    have hdiv : ‖(P.coeff i).eval z‖ / ‖P.leadingCoeff.eval z‖ ≤ (K / (α / 2)) * ‖z‖ ^ D := by
      rw [← mul_div_right_comm]
      exact div_le_div₀ (by positivity) hcoeff_bd (half_pos hα_pos) (hlc_lb z hz)
    exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg d)).trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hdi_pos : (0 : ℝ) < (Fz.natDegree : ℝ) - (i : ℝ) := by
    rw [hFz_deg]; exact sub_pos.mpr (Nat.cast_lt.mpr hi_lt)
  have hexp_le1 : (1 : ℝ) / ((Fz.natDegree : ℝ) - (i : ℝ)) ≤ 1 := by
    rw [div_le_one hdi_pos, hFz_deg]; have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hi_lt
    linarith only [this]
  calc _ ≤ (A * ‖z‖ ^ D) ^ ((1 : ℝ) / ((Fz.natDegree : ℝ) - (i : ℝ))) :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hbase_le
          (div_pos zero_lt_one hdi_pos).le
    _ ≤ (A * ‖z‖ ^ D) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hz1)) hexp_le1
    _ = A * ‖z‖ ^ D := Real.rpow_one _

private noncomputable def evalRatCoeffs (F : Polynomial (RatFunc ℂ)) (z : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1),
    Polynomial.monomial j (ValueDistribution.evalRatFunc (F.coeff j) z)

private lemma coeff_evalRatCoeffs (F : Polynomial (RatFunc ℂ)) (z : ℂ) (j : ℕ) :
    (evalRatCoeffs F z).coeff j = ValueDistribution.evalRatFunc (F.coeff j) z := by
  rw [evalRatCoeffs, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ValueDistribution.evalRatFunc_zero]

private lemma evalRatFunc_sum_eventuallyEq {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℂ) :
    ValueDistribution.evalRatFunc (∑ i ∈ s, g i) =ᶠ[codiscrete ℂ]
      fun z ↦ ∑ i ∈ s, ValueDistribution.evalRatFunc (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun z ↦ by simp [ValueDistribution.evalRatFunc_zero]
  | @insert a s has ih =>
    filter_upwards [ValueDistribution.evalRatFunc_add_eventuallyEq (g a) (∑ i ∈ s, g i), ih]
      with z hadd hsum
    rw [Finset.sum_insert has, Finset.sum_insert has, hadd, hsum]

private lemma evalRatCoeffs_add_eventuallyEq (F G : Polynomial (RatFunc ℂ)) :
    ∀ᶠ z in codiscrete ℂ, evalRatCoeffs (F + G) z = evalRatCoeffs F z + evalRatCoeffs G z := by
  set N : ℕ := max F.natDegree G.natDegree + 1
  have hall : ∀ᶠ z in codiscrete ℂ, ∀ j ∈ Finset.range N,
      ValueDistribution.evalRatFunc ((F + G).coeff j) z =
        ValueDistribution.evalRatFunc (F.coeff j) z +
        ValueDistribution.evalRatFunc (G.coeff j) z := by
    rw [Filter.eventually_all_finset]
    exact fun j _ ↦ (ValueDistribution.evalRatFunc_add_eventuallyEq (F.coeff j) (G.coeff j)).mono
      fun z hz ↦ by simpa [Polynomial.coeff_add] using hz
  filter_upwards [hall] with z hz
  ext j; rw [Polynomial.coeff_add, coeff_evalRatCoeffs, coeff_evalRatCoeffs, coeff_evalRatCoeffs]
  by_cases hj : j < N
  · exact hz j (Finset.mem_range.mpr hj)
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j),
      ValueDistribution.evalRatFunc_zero]

private lemma evalRatCoeffs_mul_eventuallyEq (F G : Polynomial (RatFunc ℂ)) :
    ∀ᶠ z in codiscrete ℂ, evalRatCoeffs (F * G) z = evalRatCoeffs F z * evalRatCoeffs G z := by
  set N : ℕ := F.natDegree + G.natDegree + 1
  have hall : ∀ᶠ z in codiscrete ℂ, ∀ j ∈ Finset.range N,
      ValueDistribution.evalRatFunc ((F * G).coeff j) z =
        ∑ ij ∈ Finset.antidiagonal j,
          ValueDistribution.evalRatFunc (F.coeff ij.1) z *
            ValueDistribution.evalRatFunc (G.coeff ij.2) z := by
    rw [Filter.eventually_all_finset]; intro j _
    have hmul : ∀ᶠ z in codiscrete ℂ, ∀ ij ∈ Finset.antidiagonal j,
        ValueDistribution.evalRatFunc (F.coeff ij.1 * G.coeff ij.2) z =
          ValueDistribution.evalRatFunc (F.coeff ij.1) z *
            ValueDistribution.evalRatFunc (G.coeff ij.2) z := by
      rw [Filter.eventually_all_finset]
      exact fun ij _ ↦ ValueDistribution.evalRatFunc_mul_eventuallyEq (F.coeff ij.1) (G.coeff ij.2)
    filter_upwards [evalRatFunc_sum_eventuallyEq (Finset.antidiagonal j)
        (fun ij ↦ F.coeff ij.1 * G.coeff ij.2), hmul] with z hs hm
    rw [Polynomial.coeff_mul, hs]; exact Finset.sum_congr rfl hm
  filter_upwards [hall] with z hz
  ext j; rw [Polynomial.coeff_mul, coeff_evalRatCoeffs]; simp_rw [coeff_evalRatCoeffs]
  by_cases hj : j < N
  · exact hz j (Finset.mem_range.mpr hj)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)), ValueDistribution.evalRatFunc_zero]
    symm; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have := Finset.mem_antidiagonal.mp hij
    by_cases h1 : F.natDegree < ij.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, ValueDistribution.evalRatFunc_zero, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < ij.2),
        ValueDistribution.evalRatFunc_zero, mul_zero]

private lemma mem_codiscrete_of_finite_compl {S : Set ℂ} (hS : Sᶜ.Finite) : S ∈ codiscrete ℂ := by
  rw [mem_codiscrete_iff_forall_mem_nhdsNE]; intro z
  have hopen : IsOpen (Sᶜ \ {z})ᶜ :=
    (hS.subset (Set.sdiff_subset (t := {z}))).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun w ⟨hne, hc⟩ ↦ by_contra fun hw ↦ hc ⟨hw, hne⟩

private lemma isRationalFunction_fiber_coeff {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {k : ℕ} {fiber : ℂ → Finset ℂ}
    (hcard : ∀ z ∈ smoothAlgebraicCurveBase Q, (fiber z).card = k)
    (hroot : ∀ z ∈ smoothAlgebraicCurveBase Q, ∀ w ∈ fiber z, MvPolynomial.eval ![z, w] Q = 0)
    (han : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun z ↦ (∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w)).coeff j)
      (smoothAlgebraicCurveBase Q)) (j : ℕ) :
    ValueDistribution.IsRationalFunction
      (fun z ↦ (∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w)).coeff j) := by
  let c : ℂ → ℂ := fun z ↦ (∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w)).coeff j
  have hmer : Meromorphic c := fun b ↦ by
    by_cases hbX : b ∈ smoothAlgebraicCurveBase Q
    · exact (han j b hbX).meromorphicAt
    · obtain ⟨r, C, m, hr_pos, hr_le1, hC_nn, hball_sub, hbd⟩ :=
        exists_root_bound_near_point hQ hdeg b
      refine meromorphicAt_of_norm_mul_pow_le (m := m * k) (C := (1 + C) ^ k) hr_pos
        ((han j).mono hball_sub) fun z hz ↦ ?_
      have hzb_pos : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
      have hzb_le1 : ‖z - b‖ ≤ 1 := by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz.1).le.trans hr_le1
      have hzm_pos : 0 < ‖z - b‖ ^ m := pow_pos hzb_pos m
      have hcj := norm_coeff_prod_X_sub_C_le (fiber z) (div_nonneg hC_nn hzm_pos.le)
        (fun w hw ↦ hbd z hz w (hroot z (hball_sub hz) w hw)) j
      rw [hcard z (hball_sub hz)] at hcj
      have hone : 1 + C / ‖z - b‖ ^ m ≤ (1 + C) / ‖z - b‖ ^ m := by
        rw [add_div]; gcongr; exact (one_le_div hzm_pos).mpr (pow_le_one₀ hzb_pos.le hzb_le1)
      rw [norm_mul, norm_pow]
      calc ‖z - b‖ ^ (m * k) * ‖c z‖
          ≤ ‖z - b‖ ^ (m * k) * ((1 + C) / ‖z - b‖ ^ m) ^ k :=
            mul_le_mul_of_nonneg_left (hcj.trans (pow_le_pow_left₀ (by positivity) hone k))
              (pow_nonneg hzb_pos.le _)
        _ = (1 + C) ^ k := by
            rw [div_pow, ← pow_mul, mul_div_cancel₀ _ (pow_ne_zero _ hzb_pos.ne')]
  obtain ⟨R, A, D, hR_ge1, _, hR_sub, hbd⟩ := exists_root_bound_at_infinity hQ hdeg
  refine Complex.isRationalFunction_of_meromorphic_of_norm_le_pow hmer
    (R := R) (C := (1 + A) ^ k) (m := D * k) fun z hz _ ↦ ?_
  have hcj := norm_coeff_prod_X_sub_C_le (fiber z) (by positivity)
    (fun w hw ↦ hbd z hz w (hroot z (hR_sub hz) w hw)) j
  rw [hcard z (hR_sub hz)] at hcj
  have hone : 1 + A * ‖z‖ ^ D ≤ (1 + A) * ‖z‖ ^ D := by
    have : 1 ≤ ‖z‖ ^ D := one_le_pow₀ (hR_ge1.trans hz.le); nlinarith
  calc ‖c z‖ ≤ ((1 + A) * ‖z‖ ^ D) ^ k := hcj.trans (pow_le_pow_left₀ (by positivity) hone k)
    _ = (1 + A) ^ k * ‖z‖ ^ (D * k) := by rw [mul_pow, ← pow_mul]

private lemma not_exists_rational_factor_of_irreducible {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < (toPolyInSecond Q).natDegree)
    {fiber : ℂ → Finset ℂ}
    (hcard : ∀ z ∈ smoothAlgebraicCurveBase Q, (fiber z).card = k)
    (hroot : ∀ z ∈ smoothAlgebraicCurveBase Q, ∀ w ∈ fiber z, MvPolynomial.eval ![z, w] Q = 0)
    (hrat : ∀ j : ℕ, ValueDistribution.IsRationalFunction
      (fun z ↦ (∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w)).coeff j)) :
    False := by
  classical
  let P := toPolyInSecond Q
  let X := smoothAlgebraicCurveBase Q
  let Fz : ℂ → Polynomial ℂ := fun z ↦ P.map (Polynomial.evalRingHom z)
  let Rz : ℂ → Polynomial ℂ := fun z ↦ ∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w)
  have hRz_deg : ∀ z ∈ X, (Rz z).natDegree = k := fun z hzX ↦ by
    rw [show Rz z = ∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w) from rfl,
      Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w]
    simp [hcard z hzX]
  choose r_rat hr_rat using fun j ↦ (ValueDistribution.isRationalFunction_def _).mp (hrat j)
  let R_rat : Polynomial (RatFunc ℂ) :=
    Polynomial.X ^ k + ∑ j ∈ Finset.range k, Polynomial.monomial j (r_rat j)
  have hsum_deg :
      (∑ j ∈ Finset.range k, Polynomial.monomial j (r_rat j)).degree < (k : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦
        (Polynomial.degree_monomial_le j _).trans_lt
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)))
  have hR_rat_monic : R_rat.Monic := by
    simpa [R_rat, add_comm] using Polynomial.monic_X_pow_add hsum_deg
  have hR_rat_deg : R_rat.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some <| by
    rw [show R_rat = Polynomial.X ^ k + ∑ j ∈ Finset.range k, Polynomial.monomial j (r_rat j)
      from rfl, Polynomial.degree_add_eq_left_of_degree_lt (by simpa using hsum_deg),
      Polynomial.degree_X_pow]
  have hR_rat_coeff : ∀ j < k, R_rat.coeff j = r_rat j := fun j hj ↦ by
    rw [show R_rat = Polynomial.X ^ k + ∑ i ∈ Finset.range k, Polynomial.monomial i (r_rat i)
      from rfl, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hj.ne, zero_add,
      Polynomial.finsetSum_coeff]
    simp [Finsupp.single_apply, hj]
  let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  let P_rat : Polynomial (RatFunc ℂ) := P.map ι
  let Quo : Polynomial (RatFunc ℂ) := P_rat /ₘ R_rat
  let Rem : Polynomial (RatFunc ℂ) := P_rat %ₘ R_rat
  have hdiv_eq : P_rat = R_rat * Quo + Rem :=
    (Polynomial.modByMonic_add_div P_rat R_rat).symm.trans (add_comm _ _)
  have hRem_deg : Rem.degree < R_rat.degree := Polynomial.degree_modByMonic_lt P_rat hR_rat_monic
  have hX_cod : X ∈ codiscrete ℂ :=
    mem_codiscrete_of_finite_compl (finite_compl_smoothAlgebraicCurveBase hQ)
  have hRz_eq_eval : ∀ᶠ z in codiscrete ℂ, evalRatCoeffs R_rat z = Rz z := by
    have hall : ∀ᶠ z in codiscrete ℂ, ∀ j ∈ Finset.range k,
        (Rz z).coeff j = ValueDistribution.evalRatFunc (r_rat j) z := by
      rw [Filter.eventually_all_finset]; exact fun j _ ↦ hr_rat j
    filter_upwards [hX_cod, hall] with z hzX hj_eq
    have hRz_monic : (Rz z).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w
    ext j; rw [coeff_evalRatCoeffs]
    by_cases hjk : j < k
    · rw [hR_rat_coeff j hjk, ← hj_eq j (Finset.mem_range.mpr hjk)]
    · rcases eq_or_lt_of_le (not_lt.mp hjk) with rfl | hkj
      · rw [show R_rat.coeff k = 1 from hR_rat_deg ▸ hR_rat_monic.leadingCoeff,
          show (Rz z).coeff k = 1 from (hRz_deg z hzX) ▸ hRz_monic.leadingCoeff,
          ValueDistribution.evalRatFunc_one]
      · have hRzd := hRz_deg z hzX
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R_rat.natDegree < j),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Rz z).natDegree < j),
          ValueDistribution.evalRatFunc_zero]
  have hRem_eval0 : ∀ᶠ z in codiscrete ℂ, evalRatCoeffs Rem z = 0 := by
    filter_upwards [hX_cod, hRz_eq_eval, evalRatCoeffs_add_eventuallyEq (R_rat * Quo) Rem,
      evalRatCoeffs_mul_eventuallyEq R_rat Quo] with z hzX hRz_ev hadd hmul
    have hPz : evalRatCoeffs P_rat z = Fz z := by
      ext j; rw [coeff_evalRatCoeffs, show P_rat = P.map ι from rfl, Polynomial.coeff_map,
        ValueDistribution.evalRatFunc_algebraMap]
      simp [Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    have hRz_dvd_Rem : Rz z ∣ evalRatCoeffs Rem z := by
      have heq : evalRatCoeffs Rem z = Fz z - Rz z * evalRatCoeffs Quo z := by
        have hFz : Fz z = Rz z * evalRatCoeffs Quo z + evalRatCoeffs Rem z := by
          rw [← hPz, hdiv_eq, hadd, hmul, hRz_ev]
        linear_combination -hFz
      rw [heq]
      exact dvd_sub (prod_X_sub_C_dvd_of_isRoot (fiber z) fun w hw ↦ by
        rw [Polynomial.IsRoot, eval_map_toPolyInSecond]; exact hroot z hzX w hw) (dvd_mul_right _ _)
    by_contra hRem_ne
    have hle : k ≤ (evalRatCoeffs Rem z).natDegree :=
      (hRz_deg z hzX) ▸ Polynomial.natDegree_le_of_dvd hRz_dvd_Rem hRem_ne
    have hRem_natDeg : Rem.natDegree < k := by
      rw [Polynomial.degree_eq_natDegree hR_rat_monic.ne_zero, hR_rat_deg] at hRem_deg
      by_cases hR0 : Rem = 0
      · rw [hR0, Polynomial.natDegree_zero]; exact hk_pos
      · rw [Polynomial.degree_eq_natDegree hR0] at hRem_deg; exact WithBot.coe_lt_coe.mp hRem_deg
    have hRem_lt : (evalRatCoeffs Rem z).natDegree < k :=
      lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
        rw [coeff_evalRatCoeffs, Polynomial.coeff_eq_zero_of_natDegree_lt hn,
          ValueDistribution.evalRatFunc_zero]) hRem_natDeg
    omega
  have hRem_zero : Rem = 0 := by
    ext j; rw [Polynomial.coeff_zero]
    exact ValueDistribution.evalRatFunc_injective_codiscrete <| hRem_eval0.mono fun z hz ↦ by
      rw [← coeff_evalRatCoeffs, hz, Polynomial.coeff_zero, ValueDistribution.evalRatFunc_zero]
  rw [hRem_zero, add_zero] at hdiv_eq
  have hP_irr : Irreducible P := (MulEquiv.irreducible_iff toPolyInSecond.toMulEquiv).mpr hQ
  have hPrat_irr : Irreducible P_rat :=
    (hP_irr.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map.mp hP_irr
  have hPrat_deg : P_rat.natDegree = (toPolyInSecond Q).natDegree :=
    Polynomial.natDegree_map_eq_of_injective hι_inj P
  rcases hPrat_irr.isUnit_or_isUnit hdiv_eq with huR | huQ
  · have := Polynomial.natDegree_eq_zero_of_isUnit huR; omega
  · have hQ_ne : Quo ≠ 0 := fun h0 ↦ hPrat_irr.ne_zero (by rw [hdiv_eq, h0, mul_zero])
    have hsum := Polynomial.natDegree_mul hR_rat_monic.ne_zero hQ_ne
    rw [← hdiv_eq, hPrat_deg, hR_rat_deg, Polynomial.natDegree_eq_zero_of_isUnit huQ,
      add_zero] at hsum; omega

/-- **Connectedness of smooth irreducible planar algebraic curves**: if `Q ∈ ℂ[z, w]` is
irreducible with positive `w`-degree, then `smoothAlgebraicCurve Q` is connected. -/
theorem isConnected_smoothAlgebraicCurve {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree) :
    IsConnected (smoothAlgebraicCurve Q) := by
  classical
  let P := toPolyInSecond Q
  let d := P.natDegree
  let X := smoothAlgebraicCurveBase Q
  let Y := smoothAlgebraicCurve Q
  let Fz : ℂ → Polynomial ℂ := fun z ↦ P.map (Polynomial.evalRingHom z)
  have hX_conn : IsConnected X := isConnected_smoothAlgebraicCurveBase hQ
  have hFz_ne : ∀ z ∈ X, Fz z ≠ 0 := fun z hz h0 ↦ hdeg.ne <| by
    have hd0 := natDegree_map_eval_toPolyInSecond hz
    rwa [show (toPolyInSecond Q).map (Polynomial.evalRingHom z) = Fz z from rfl, h0,
      Polynomial.natDegree_zero] at hd0
  have hY_ne : Y.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hX_conn.nonempty
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root (Fz z₀)
      (by rw [Polynomial.degree_eq_natDegree (hFz_ne z₀ hz₀),
        natDegree_map_eval_toPolyInSecond hz₀]; exact_mod_cast hdeg.ne')
    exact ⟨(z₀, w₀), hz₀, by rw [← eval_map_toPolyInSecond]; exact hw₀⟩
  refine ⟨hY_ne, fun U₁ U₂ hU₁ hU₂ hY_cov hYU₁ hYU₂ ↦ ?_⟩
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let Y₀ : Set (ℂ × ℂ) := Y ∩ U₁
  have hY₀_compl : ∀ p ∈ Y, p ∈ Y₀ ↔ p ∉ U₂ := fun p hp ↦
    ⟨fun hp₀ hp₂ ↦ by have : p ∈ Y ∩ (U₁ ∩ U₂) := ⟨hp, hp₀.2, hp₂⟩; rwa [hdisj] at this,
      fun hp₂ ↦ ⟨hp, (hY_cov hp).resolve_right hp₂⟩⟩
  let fiber : ℂ → Finset ℂ := fun z ↦
    if z ∈ X then (Fz z).roots.toFinset.filter (fun w ↦ (z, w) ∈ Y₀) else ∅
  have hmem_fiber : ∀ {z : ℂ} (hz : z ∈ X) (w : ℂ), w ∈ fiber z ↔ (z, w) ∈ Y₀ := fun {z} hz w ↦ by
    simp only [fiber, ite_eq_left hz, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (hFz_ne z hz), Polynomial.IsRoot]
    rw [show (Fz z).eval w = MvPolynomial.eval ![z, w] Q from eval_map_toPolyInSecond Q z w]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.2, h⟩⟩
  have hlocal_sheets : ∀ z₀ ∈ X,
      ∃ (r : ℝ) (σ : Fin d → ℂ → ℂ) (I₀ : Finset (Fin d)),
        0 < r ∧ Metric.ball z₀ r ⊆ X ∧
        (∀ i, AnalyticOnNhd ℂ (σ i) (Metric.ball z₀ r)) ∧
        ∀ z ∈ Metric.ball z₀ r, (fiber z).card = I₀.card ∧
          ∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w) =
            ∏ i ∈ I₀, (Polynomial.X - Polynomial.C (σ i z)) := by
    intro z₀ hz₀
    obtain ⟨r, σ, hr_pos, hball_X, hσ_an, hσ⟩ := exists_local_analytic_sheets hz₀
    let I₀ : Finset (Fin d) := Finset.univ.filter (fun i ↦ (z₀, σ i z₀) ∈ Y₀)
    have hsheet_const : ∀ i : Fin d, ∀ z ∈ Metric.ball z₀ r, (z, σ i z) ∈ Y₀ ↔ i ∈ I₀ := by
      intro i
      let γ : ℂ → ℂ × ℂ := fun z ↦ (z, σ i z)
      have hγ_cont : ContinuousOn γ (Metric.ball z₀ r) :=
        continuousOn_id.prodMk (hσ_an i).continuousOn
      have hγ_Y : ∀ z ∈ Metric.ball z₀ r, γ z ∈ Y := fun z hz ↦
        ⟨hball_X hz, ((hσ z hz).2 (σ i z)).mpr ⟨i, rfl⟩⟩
      have hconn_imp : ∀ {u v : ℂ}, u ∈ Metric.ball z₀ r → v ∈ Metric.ball z₀ r →
          γ u ∈ Y₀ → γ v ∈ Y₀ := fun {u v} hu hv hu0 ↦ by_contra fun hv0 ↦ by
        obtain ⟨w, hw, ⟨-, h1⟩, ⟨-, h2⟩⟩ := Metric.isPreconnected_ball _ _
          (hγ_cont.isOpen_inter_preimage isOpen_ball hU₁)
          (hγ_cont.isOpen_inter_preimage isOpen_ball hU₂)
          (fun z hz ↦ (hY_cov (hγ_Y z hz)).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩))
          ⟨u, hu, hu, hu0.2⟩ ⟨v, hv, hv, not_not.mp ((hY₀_compl _ (hγ_Y v hv)).not.mp hv0)⟩
        have : γ w ∈ Y ∩ (U₁ ∩ U₂) := ⟨hγ_Y w hw, h1, h2⟩; rwa [hdisj] at this
      intro z hz; simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hconn_imp hz (mem_ball_self hr_pos), hconn_imp (mem_ball_self hr_pos) hz⟩
    refine ⟨r, σ, I₀, hr_pos, hball_X, hσ_an, fun z hz ↦ ?_⟩
    have hfib_eq : fiber z = I₀.image (fun i ↦ σ i z) := by
      ext w; rw [hmem_fiber (hball_X hz), Finset.mem_image]
      constructor
      · intro hw0; obtain ⟨i, hi⟩ := ((hσ z hz).2 w).mp hw0.1.2
        exact ⟨i, (hsheet_const i z hz).mp (hi ▸ hw0), hi⟩
      · rintro ⟨i, hi, rfl⟩; exact (hsheet_const i z hz).mpr hi
    have hinj : Set.InjOn (fun i ↦ σ i z) (I₀ : Set (Fin d)) := fun _ _ _ _ h ↦ (hσ z hz).1 h
    exact ⟨by rw [hfib_eq, Finset.card_image_of_injOn hinj],
      by rw [hfib_eq, Finset.prod_image hinj]⟩
  obtain ⟨⟨z_init, w_init⟩, hzw_init⟩ := hYU₁
  set k : ℕ := (fiber z_init).card
  have hcard_eq : ∀ z ∈ X, (fiber z).card = k := by
    have hopen : ∀ pred : ℕ → Prop, IsOpen {z ∈ X | pred (fiber z).card} := fun pred ↦
      Metric.isOpen_iff.mpr fun z hz ↦ by
        obtain ⟨r, _, I₀, hr_pos, hball_X, _, hball_eq⟩ := hlocal_sheets z hz.1
        refine ⟨r, hr_pos, fun u hu ↦ ⟨hball_X hu, ?_⟩⟩
        rw [(hball_eq u hu).1, ← (hball_eq z (mem_ball_self hr_pos)).1]; exact hz.2
    intro z hz; by_contra hne
    obtain ⟨_, -, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hX_conn.isPreconnected _ _ (hopen (· = k)) (hopen (· ≠ k))
      (fun u hu ↦ if h : (fiber u).card = k then Or.inl ⟨hu, h⟩ else Or.inr ⟨hu, h⟩)
      ⟨z_init, hzw_init.1.1, hzw_init.1.1, rfl⟩ ⟨z, hz, hz, hne⟩
    exact h2 h1
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨w_init, (hmem_fiber hzw_init.1.1 w_init).mpr hzw_init⟩
  have hk_lt_d : k < d := by
    obtain ⟨⟨z₂, w₂⟩, hz₂Y, hz₂U₂⟩ := hYU₂
    have hz₂X : z₂ ∈ X := hz₂Y.1
    have hsub : fiber z₂ ⊂ (Fz z₂).roots.toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by simp [fiber, ite_eq_left hz₂X], fun heq ↦ ?_⟩
      have hw₂_mem : w₂ ∈ (Fz z₂).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hFz_ne z₂ hz₂X), Polynomial.IsRoot,
          eval_map_toPolyInSecond]; exact hz₂Y.2
      rw [← heq, hmem_fiber hz₂X] at hw₂_mem
      exact (hY₀_compl (z₂, w₂) hz₂Y).mp hw₂_mem hz₂U₂
    have hcard_roots : (Fz z₂).roots.toFinset.card = d := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots
        (separable_map_eval_toPolyInSecond hz₂X)), IsAlgClosed.card_roots_eq_natDegree,
        natDegree_map_eval_toPolyInSecond hz₂X]
    rw [← hcard_eq z₂ hz₂X, ← hcard_roots]; exact Finset.card_lt_card hsub
  have hc_an : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun z ↦ (∏ w ∈ fiber z, (Polynomial.X - Polynomial.C w)).coeff j) X := fun j z₀ hz₀ ↦ by
    obtain ⟨r, σ, I₀, hr_pos, _, hσ_an, hball_eq⟩ := hlocal_sheets z₀ hz₀
    refine (analyticOnNhd_coeff_prod_X_sub_C I₀ (fun i _ ↦ hσ_an i) j z₀
      (mem_ball_self hr_pos)).congr ?_
    filter_upwards [ball_mem_nhds z₀ hr_pos] with z hz
    rw [(hball_eq z hz).2]
  have hroot : ∀ z ∈ X, ∀ w ∈ fiber z, MvPolynomial.eval ![z, w] Q = 0 :=
    fun z hz w hw ↦ ((hmem_fiber hz w).mp hw).1.2
  exact not_exists_rational_factor_of_irreducible hQ hdeg hk_pos hk_lt_d hcard_eq hroot
    (isRationalFunction_fiber_coeff hQ hdeg hcard_eq hroot hc_an)

end Connectedness

/-! ### Section 4: Propagation of Algebraic Relations Along Branches -/

section BranchRelation

private lemma isConnected_ball_diff_countable (a : ℂ) {r : ℝ} (hr : 0 < r)
    {E : Set ℂ} (hE : E.Countable) : IsConnected (Metric.ball a r \ E) := by
  let e := OpenPartialHomeomorph.univBall a r
  have ht : e.target = Metric.ball a r := OpenPartialHomeomorph.univBall_target a hr
  have hinj : Function.Injective e := fun x y h ↦ by
    rw [← e.left_inv (x := x) (by simp [e]), ← e.left_inv (x := y) (by simp [e]), h]
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have himg : e '' (e ⁻¹' E)ᶜ = Metric.ball a r \ E := Set.ext fun w ↦
    ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨ht ▸ e.map_source (by simp [e]), hz⟩,
      fun ⟨hwB, hwE⟩ ↦ ⟨e.symm w, by simpa [e.right_inv (ht.symm ▸ hwB)] using hwE,
        e.right_inv (ht.symm ▸ hwB)⟩⟩
  rw [← himg]
  exact ((hE.preimage hinj).isConnected_compl_of_one_lt_rank hrank).image e
    (OpenPartialHomeomorph.continuous_univBall a r).continuousOn

private lemma analyticAt_eval_mvPoly {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (R : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun u ↦ MvPolynomial.eval ![f u, g u] R) z := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    fin_cases i
    · simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.fun_mul hf
    · simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.fun_mul hg

private lemma eq_const_of_eval_eq_zero_of_const_branch {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) {a c : ℂ} {r : ℝ} (hr : 0 < r)
    (hroot : ∀ z ∈ Metric.ball a r, MvPolynomial.eval ![z, c] Q = 0) :
    ∀ z w : ℂ, MvPolynomial.eval ![z, w] Q = 0 → w = c := by
  classical
  let P := toPolyInSecond Q
  have hPc : P.eval (Polynomial.C c) = 0 := by
    by_contra hne
    have hfin : {z : ℂ | (P.eval (Polynomial.C c)).eval z = 0}.Finite :=
      ((P.eval (Polynomial.C c)).roots.toFinset.finite_toSet).subset fun z hz ↦ by
        rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    have hsub : Metric.ball a r ⊆ {z : ℂ | (P.eval (Polynomial.C c)).eval z = 0} := fun z hz ↦ by
      change (P.eval (Polynomial.C c)).eval z = 0
      have h2 : (P.eval (Polynomial.C c)).eval z = (P.map (Polynomial.evalRingHom z)).eval c := by
        rw [Polynomial.eval_map]
        simpa [Polynomial.coe_evalRingHom] using
          Polynomial.hom_eval₂ P (RingHom.id (Polynomial ℂ)) (Polynomial.evalRingHom z)
            (Polynomial.C c)
      rw [h2, eval_map_toPolyInSecond]; exact hroot z hz
    obtain ⟨_, hw1, hw2⟩ :=
      (isConnected_ball_diff_countable a hr (hfin.subset hsub).countable).nonempty
    exact hw2 hw1
  have hdvd : toPolyInSecond (MvPolynomial.X 1 - MvPolynomial.C c) ∣ toPolyInSecond Q := by
    simpa [P] using Polynomial.dvd_iff_isRoot.mpr hPc
  obtain ⟨W, hW⟩ := (map_dvd_iff toPolyInSecond.toMulEquiv).mp hdvd
  rcases hQ.isUnit_or_isUnit hW with hu₁ | hu₂
  · exfalso
    have h1 : (toPolyInSecond (MvPolynomial.X 1 - MvPolynomial.C c)).natDegree = 1 := by simp
    have h0 : (toPolyInSecond (MvPolynomial.X 1 - MvPolynomial.C c)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (hu₁.map toPolyInSecond.toRingHom)
    omega
  · obtain ⟨α, hαu, hαeq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu₂
    intro z w hzw
    rw [hW, hαeq, MvPolynomial.eval_mul, MvPolynomial.eval_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, MvPolynomial.eval_C, Matrix.cons_val_one] at hzw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzw).resolve_right hαu.ne_zero)

private lemma countable_preimage_singleton_of_nonconst {B : Set ℂ} (hB_pre : IsPreconnected B)
    {σ : ℂ → ℂ} (hσ : AnalyticOnNhd ℂ σ B) (hnc : ¬ ∃ c : ℂ, ∀ z ∈ B, σ z = c) (c : ℂ) :
    {z ∈ B | σ z = c}.Countable := by
  set S : Set ℂ := {z ∈ B | σ z = c}
  have hdisc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]; intro z hz; by_contra hne_bot
    have : (𝓝[≠] z ⊓ Filter.principal S).NeBot := ⟨hne_bot⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] z, σ w - c = 0 := by
      rw [Filter.frequently_iff]; intro V hV
      obtain ⟨w, hwV, hwS⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem_inf hV (Filter.mem_principal_self S))
      exact ⟨w, hwV, sub_eq_zero.mpr hwS.2⟩
    have hall := (hσ.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hB_pre hz.1 hfreq
    exact hnc ⟨c, fun w hw ↦ sub_eq_zero.mp (hall hw)⟩
  exact (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hdisc

private lemma exists_local_unique_branch {Q : MvPolynomial (Fin 2) ℂ}
    {p : ℂ × ℂ} (hp : p ∈ smoothAlgebraicCurve Q) :
    ∃ (r ε : ℝ) (σ : ℂ → ℂ),
      0 < r ∧ 0 < ε ∧ Metric.ball p.1 r ⊆ smoothAlgebraicCurveBase Q ∧
      AnalyticOnNhd ℂ σ (Metric.ball p.1 r) ∧ σ p.1 = p.2 ∧
      (∀ w ∈ Metric.ball p.1 r, MvPolynomial.eval ![w, σ w] Q = 0) ∧
      ∀ q ∈ smoothAlgebraicCurve Q ∩ (Metric.ball p.1 r ×ˢ Metric.ball p.2 ε), q.2 = σ q.1 := by
  classical
  obtain ⟨r₁, σs, hr₁_pos, hball_X, hσs_an, hσs⟩ := exists_local_analytic_sheets hp.1
  obtain ⟨i₀, hi₀⟩ := ((hσs p.1 (mem_ball_self hr₁_pos)).2 p.2).mp hp.2
  let σ : ℂ → ℂ := σs i₀
  have hF_an : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ MvPolynomial.eval ![v.1, v.2] Q) p := by
    rw [show (fun v : ℂ × ℂ ↦ MvPolynomial.eval ![v.1, v.2] Q) =
      fun v : ℂ × ℂ ↦ ((toPolyInSecond Q).map (Polynomial.evalRingHom v.1)).eval v.2 from
        funext fun v ↦ (eval_map_toPolyInSecond Q v.1 v.2).symm]
    refine TauCeti.Polynomial.analyticAt_eval_of_analyticAt_coeff
      (d := (toPolyInSecond Q).natDegree) (fun i _ ↦ ?_)
      (Eventually.of_forall fun _ ↦ Polynomial.natDegree_map_le) p.2
    simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact AnalyticOnNhd.eval_polynomial ((toPolyInSecond Q).coeff i) p.1 trivial
  have hderiv_ne : deriv (fun w ↦ MvPolynomial.eval ![p.1, w] Q) p.2 ≠ 0 := by
    let Fz0 : Polynomial ℂ := (toPolyInSecond Q).map (Polynomial.evalRingHom p.1)
    rw [show (fun w ↦ MvPolynomial.eval ![p.1, w] Q) = fun w ↦ Fz0.eval w from
      funext fun w ↦ (eval_map_toPolyInSecond Q p.1 w).symm, Polynomial.deriv]
    exact (separable_map_eval_toPolyInSecond hp.1).eval₂_derivative_ne_zero (RingHom.id ℂ)
      (by change Fz0.eval p.2 = 0; rw [eval_map_toPolyInSecond]; exact hp.2)
  obtain ⟨g, -, -, -, hg_iff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hp.2 hderiv_ne
  have hg_eq_σ : g =ᶠ[𝓝 p.1] σ := by
    have hσ_tend : Tendsto (fun w ↦ (w, σ w)) (𝓝 p.1) (𝓝 p) :=
      tendsto_id.prodMk_nhds (hi₀ ▸ (hσs_an i₀ p.1 (mem_ball_self hr₁_pos)).continuousAt.tendsto)
    filter_upwards [ball_mem_nhds p.1 hr₁_pos, hσ_tend.eventually hg_iff] with w hw hiff
    exact hiff.mp (((hσs w hw).2 (σ w)).mpr ⟨i₀, rfl⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp <| by
    filter_upwards [hg_iff, continuous_fst.continuousAt.tendsto.eventually hg_eq_σ] with q hq hqσ
    simpa [hqσ] using hq
  refine ⟨min r₁ (δ / 2), δ / 2, σ, lt_min hr₁_pos (half_pos hδ_pos), half_pos hδ_pos,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_X,
    (hσs_an i₀).mono (Metric.ball_subset_ball (min_le_left _ _)), hi₀,
    fun w hw ↦ ((hσs w (Metric.ball_subset_ball (min_le_left _ _) hw)).2 (σ w)).mpr ⟨i₀, rfl⟩,
    fun q ⟨hqY, hq1, hq2⟩ ↦ ((hδ q ?_).mp hqY.2).symm⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq1)
    ((min_le_right _ _).trans (half_lt_self hδ_pos).le),
    (Metric.mem_ball.mp hq2).trans (half_lt_self hδ_pos)⟩

private lemma isOpen_inter_of_local_box {α : Type*} [TopologicalSpace α] {Y S : Set α}
    (hSY : S ⊆ Y) (hpt : ∀ p ∈ S, ∃ W : Set α, IsOpen W ∧ p ∈ W ∧ Y ∩ W ⊆ S) :
    ∃ U : Set α, IsOpen U ∧ S = Y ∩ U := by
  classical
  choose W hW_open hpW hWY using fun p : ↥S ↦ hpt p.val p.property
  exact ⟨⋃ p : ↥S, W p, isOpen_iUnion hW_open, Set.ext fun p ↦
    ⟨fun hp ↦ ⟨hSY hp, Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩⟩,
      fun ⟨hpY, hpU⟩ ↦ let ⟨q, hq⟩ := Set.mem_iUnion.mp hpU; hWY q ⟨hpY, hq⟩⟩⟩

private lemma eventuallyEq_of_local_unique {Q : MvPolynomial (Fin 2) ℂ}
    {p q : ℂ × ℂ} {r ε r' : ℝ} {σ σ' : ℂ → ℂ}
    (hr' : 0 < r') (hq1 : q.1 ∈ Metric.ball p.1 r) (hq2 : q.2 ∈ Metric.ball p.2 ε)
    (hball_X : Metric.ball p.1 r ⊆ smoothAlgebraicCurveBase Q)
    (hσ'_an : AnalyticOnNhd ℂ σ' (Metric.ball q.1 r')) (hσ'q : σ' q.1 = q.2)
    (hσ'_root : ∀ w ∈ Metric.ball q.1 r', MvPolynomial.eval ![w, σ' w] Q = 0)
    (hloc : ∀ u ∈ smoothAlgebraicCurve Q ∩ (Metric.ball p.1 r ×ˢ Metric.ball p.2 ε), u.2 = σ u.1) :
    σ =ᶠ[𝓝 q.1] σ' := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball q.1 hq1
  have hσ'_tend : Tendsto (fun w ↦ (w, σ' w)) (𝓝 q.1) (𝓝 q) :=
    tendsto_id.prodMk_nhds (hσ'q ▸ (hσ'_an q.1 (mem_ball_self hr')).continuousAt.tendsto)
  filter_upwards [ball_mem_nhds q.1 (lt_min hr₁_pos hr'),
    hσ'_tend.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hq1, hq2⟩)] with w hw hmem
  exact (hloc (w, σ' w) ⟨⟨hball_X (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw)),
    hσ'_root w (Metric.ball_subset_ball (min_le_right _ _) hw)⟩, hmem⟩).symm

private lemma propagate_relation_on_ball {Q' : MvPolynomial (Fin 2) ℂ} {f σ σ' : ℂ → ℂ}
    (hf_mero : Meromorphic f) {a b : ℂ} {r r₁ r' r₂ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hr' : 0 < r') (hr₂ : 0 < r₂) (hσ_an : AnalyticOnNhd ℂ σ (Metric.ball a r))
    (hnc : ¬ ∃ c : ℂ, ∀ w ∈ Metric.ball a r, σ w = c)
    (hb_sub : Metric.ball b r₁ ⊆ Metric.ball a r)
    (heq : ∀ w ∈ Metric.ball b r₂, σ w = σ' w)
    (hrel : ∀ w ∈ Metric.ball b r', AnalyticAt ℂ f w → AnalyticAt ℂ f (conj (σ' w)) →
      MvPolynomial.eval ![f w, conj (f (conj (σ' w)))] Q' = 0) :
    ∀ w ∈ Metric.ball a r, AnalyticAt ℂ f w → AnalyticAt ℂ f (conj (σ w)) →
      MvPolynomial.eval ![f w, conj (f (conj (σ w)))] Q' = 0 := by
  classical
  let Ω_f : Set ℂ := {w : ℂ | AnalyticAt ℂ f w}
  have hΩ_f_open : IsOpen Ω_f := isOpen_analyticAt ℂ f
  have hΩ_f_count : Ω_fᶜ.Countable := hf_mero.countable_compl_analyticAt
  let E : Set ℂ := Ω_fᶜ ∪ ⋃ c ∈ conj '' Ω_fᶜ, {w ∈ Metric.ball a r | σ w = c}
  have hE_count : E.Countable := hΩ_f_count.union <|
    (hΩ_f_count.image _).biUnion fun c _ ↦
      countable_preimage_singleton_of_nonconst Metric.isPreconnected_ball hσ_an hnc c
  let D : Set ℂ := Metric.ball a r \ E
  have hD_an_f : AnalyticOnNhd ℂ f D := fun w hw ↦ not_not.mp fun hnot ↦ hw.2 (Or.inl hnot)
  have hD_an_c : ∀ w ∈ D, AnalyticAt ℂ f (conj (σ w)) := fun w hw ↦ by_contra fun hnot ↦
    hw.2 (Or.inr (Set.mem_biUnion ⟨conj (σ w), hnot, Complex.conj_conj (σ w)⟩ ⟨hw.1, rfl⟩))
  have hΨ_an : AnalyticOnNhd ℂ
      (fun w ↦ MvPolynomial.eval ![f w, conj (f (conj (σ w)))] Q') D := fun w hw ↦
    analyticAt_eval_mvPoly (hD_an_f w hw)
      ((TauCeti.analyticAt_conj_conj_iff.mpr (hD_an_c w hw)).comp (hσ_an w hw.1)) Q'
  have hD_open : IsOpen D := by
    rw [show D = (Metric.ball a r ∩ (fun w ↦ conj (σ w)) ⁻¹' Ω_f) ∩ Ω_f by
      ext w
      simp only [D, E, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Set.mem_image,
        Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_or]
      exact ⟨fun ⟨hwB, hwf, hwc⟩ ↦ ⟨⟨hwB, by_contra fun hnot ↦
          hwc ⟨σ w, ⟨conj (σ w), hnot, Complex.conj_conj (σ w)⟩, hwB, rfl⟩⟩, not_not.mp hwf⟩,
        fun ⟨⟨hwB, hwc⟩, hwf⟩ ↦ ⟨hwB, not_not.mpr hwf,
          by rintro ⟨c, ⟨u, hu, rfl⟩, -, hσw⟩; exact hu (by simpa [hσw] using hwc)⟩⟩]
    exact ((Complex.continuous_conj.comp_continuousOn
      hσ_an.continuousOn).isOpen_inter_preimage isOpen_ball hΩ_f_open).inter hΩ_f_open
  obtain ⟨w₀, hw₀_B₃, hw₀_notE⟩ :=
    (isConnected_ball_diff_countable b (lt_min (lt_min hr₁ hr') hr₂) hE_count).nonempty
  have hw₀_D : w₀ ∈ D :=
    ⟨hb_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw₀_B₃), hw₀_notE⟩
  have hΨ_ev0 : ∀ᶠ w in 𝓝 w₀, MvPolynomial.eval ![f w, conj (f (conj (σ w)))] Q' = 0 := by
    filter_upwards [(isOpen_ball.inter hD_open).mem_nhds ⟨hw₀_B₃, hw₀_D⟩] with w ⟨hwB₃, hwD⟩
    have hfc := hD_an_c w hwD
    rw [heq w (Metric.ball_subset_ball (min_le_right _ _) hwB₃)] at hfc ⊢
    exact hrel w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hwB₃)
      (hD_an_f w hwD) hfc
  have hΨ_all0 := hΨ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_ball_diff_countable a hr hE_count).isPreconnected hw₀_D hΨ_ev0
  intro w hw hfw hfc; refine hΨ_all0 ⟨hw, ?_⟩
  rintro (hnot | hmem)
  · exact hnot hfw
  · obtain ⟨c, ⟨u, hu, rfl⟩, -, hσw⟩ := Set.mem_iUnion₂.mp hmem
    have hfu : AnalyticAt ℂ f u := by simpa [hσw] using hfc
    exact hu hfu

private lemma relation_on_smoothCurve_of_nonconst {Q Q' : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {f : ℂ → ℂ} (hf_mero : Meromorphic f)
    {z₀ : ℂ} {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hB₀_X : Metric.ball z₀ r₀ ⊆ smoothAlgebraicCurveBase Q)
    {S₀ : ℂ → ℂ} (hS₀_an : AnalyticOnNhd ℂ S₀ (Metric.ball z₀ r₀))
    (hS₀_root : ∀ w ∈ Metric.ball z₀ r₀, MvPolynomial.eval ![w, S₀ w] Q = 0)
    (hS₀_rel : ∀ w ∈ Metric.ball z₀ r₀, AnalyticAt ℂ f w → AnalyticAt ℂ f (conj (S₀ w)) →
      MvPolynomial.eval ![f w, conj (f (conj (S₀ w)))] Q' = 0)
    (hnc₀ : ¬ ∃ c : ℂ, ∀ w ∈ Metric.ball z₀ r₀, S₀ w = c) :
    ∀ p ∈ smoothAlgebraicCurve Q, AnalyticAt ℂ f p.1 → AnalyticAt ℂ f (conj p.2) →
      MvPolynomial.eval ![f p.1, conj (f (conj p.2))] Q' = 0 := by
  classical
  let X := smoothAlgebraicCurveBase Q
  let Y := smoothAlgebraicCurve Q
  have hno_const : ∀ (a : ℂ) (r : ℝ) (σ : ℂ → ℂ), 0 < r →
      (∀ w ∈ Metric.ball a r, MvPolynomial.eval ![w, σ w] Q = 0) →
      ¬ ∃ c : ℂ, ∀ w ∈ Metric.ball a r, σ w = c := by
    rintro a r σ hr hσ_root ⟨c, hc⟩
    exact hnc₀ ⟨c, fun w hw ↦ eq_const_of_eval_eq_zero_of_const_branch hQ hr
      (fun u hu ↦ hc u hu ▸ hσ_root u hu) w (S₀ w) (hS₀_root w hw)⟩
  let Z : Set (ℂ × ℂ) := {p ∈ Y |
    ∃ (r : ℝ) (σ : ℂ → ℂ), 0 < r ∧ Metric.ball p.1 r ⊆ X ∧
      AnalyticOnNhd ℂ σ (Metric.ball p.1 r) ∧ σ p.1 = p.2 ∧
      (∀ w ∈ Metric.ball p.1 r, MvPolynomial.eval ![w, σ w] Q = 0) ∧
      ∀ w ∈ Metric.ball p.1 r, AnalyticAt ℂ f w → AnalyticAt ℂ f (conj (σ w)) →
        MvPolynomial.eval ![f w, conj (f (conj (σ w)))] Q' = 0}
  have hZ_open : ∃ U₁ : Set (ℂ × ℂ), IsOpen U₁ ∧ Z = Y ∩ U₁ :=
    isOpen_inter_of_local_box (fun _ h ↦ h.1) fun p hpZ ↦ by
      obtain ⟨r, ε, σ, hr_pos, hε_pos, hball_X, hσ_an, _, hσ_root, hloc⟩ :=
        exists_local_unique_branch hpZ.1
      obtain ⟨r', σ', hr'_pos, _, hσ'_an, hσ'p, hσ'_root, hσ'_rel⟩ := hpZ.2
      obtain ⟨r₁, hr₁_pos, hr₁_eq⟩ := Metric.eventually_nhds_iff_ball.mp <|
        eventuallyEq_of_local_unique hr'_pos (mem_ball_self hr_pos) (mem_ball_self hε_pos)
          hball_X hσ'_an hσ'p hσ'_root hloc
      refine ⟨Metric.ball p.1 (min (min r r') r₁) ×ˢ Metric.ball p.2 ε,
        isOpen_ball.prod isOpen_ball,
        ⟨mem_ball_self (lt_min (lt_min hr_pos hr'_pos) hr₁_pos), mem_ball_self hε_pos⟩,
        fun q ⟨hqY, hq1, hq2⟩ ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball q.1 hq1
      have hδ_r : Metric.ball q.1 δ ⊆ Metric.ball p.1 r :=
        hδ_sub.trans (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
      refine ⟨hqY, δ, σ, hδ_pos, hδ_r.trans hball_X, hσ_an.mono hδ_r,
        (hloc q ⟨hqY, Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq1,
          hq2⟩).symm,
        fun w hw ↦ hσ_root w (hδ_r hw), fun w hw hfw hfcσw ↦ ?_⟩
      rw [hr₁_eq w (Metric.ball_subset_ball (min_le_right _ _) (hδ_sub hw))] at hfcσw ⊢
      exact hσ'_rel w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
        (hδ_sub hw)) hfw hfcσw
  have hZ_closed : ∃ U₂ : Set (ℂ × ℂ), IsOpen U₂ ∧ Y \ Z = Y ∩ U₂ :=
    isOpen_inter_of_local_box (fun _ h ↦ h.1) fun p ⟨hpY, hp_notZ⟩ ↦ by
      obtain ⟨r, ε, σ, hr_pos, hε_pos, hball_X, hσ_an, hσp, hσ_root, hloc⟩ :=
        exists_local_unique_branch hpY
      refine ⟨Metric.ball p.1 r ×ˢ Metric.ball p.2 ε, isOpen_ball.prod isOpen_ball,
        ⟨mem_ball_self hr_pos, mem_ball_self hε_pos⟩, fun q ⟨hqY, hq1, hq2⟩ ↦ ⟨hqY, fun hqZ ↦ ?_⟩⟩
      obtain ⟨r', σ', hr'_pos, _, hσ'_an, hσ'q, hσ'_root, hσ'_rel⟩ := hqZ.2
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball q.1 hq1
      obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ := Metric.eventually_nhds_iff_ball.mp <|
        eventuallyEq_of_local_unique hr'_pos hq1 hq2 hball_X hσ'_an hσ'q hσ'_root hloc
      exact hp_notZ ⟨hpY, r, σ, hr_pos, hball_X, hσ_an, hσp, hσ_root,
        propagate_relation_on_ball hf_mero hr_pos hr₁_pos hr'_pos hr₂_pos hσ_an
          (hno_const p.1 r σ hr_pos hσ_root) hr₁_sub hr₂_eq hσ'_rel⟩
  have hZ_eq_Y : Z = Y := by_contra fun hne ↦ by
    have hdiff_ne : (Y \ Z).Nonempty := Set.ne_empty_iff_nonempty.mp fun hempty ↦
      hne (Set.Subset.antisymm (fun _ h ↦ h.1) (Set.sdiff_eq_empty.mp hempty))
    obtain ⟨U₁, hU₁, hZ_eq⟩ := hZ_open
    obtain ⟨U₂, hU₂, hYZ_eq⟩ := hZ_closed
    have hcov : Y ⊆ U₁ ∪ U₂ := fun p hp ↦
      if hpZ : p ∈ Z then Or.inl (hZ_eq ▸ hpZ).2
      else Or.inr (show p ∈ Y ∩ U₂ from hYZ_eq ▸ show p ∈ Y \ Z from ⟨hp, hpZ⟩).2
    have hZ_ne : Z.Nonempty := ⟨(z₀, S₀ z₀),
      ⟨hB₀_X (mem_ball_self hr₀_pos), hS₀_root z₀ (mem_ball_self hr₀_pos)⟩,
      r₀, S₀, hr₀_pos, hB₀_X, hS₀_an, rfl, hS₀_root, hS₀_rel⟩
    obtain ⟨p, hpY, hp1, hp2⟩ := (isConnected_smoothAlgebraicCurve hQ hdeg).isPreconnected
      U₁ U₂ hU₁ hU₂ hcov (hZ_eq ▸ hZ_ne) (hYZ_eq ▸ hdiff_ne)
    exact (hYZ_eq.symm ▸ (⟨hpY, hp2⟩ : p ∈ Y ∩ U₂) : p ∈ Y \ Z).2
      (hZ_eq.symm ▸ (⟨hpY, hp1⟩ : p ∈ Y ∩ U₁))
  intro p hpY hfp hfc
  obtain ⟨r_p, σ_p, hr_p, _, _, hσ_p_eq, _, hσ_p_rel⟩ := (hZ_eq_Y.symm ▸ hpY : p ∈ Z).2
  have hrel := hσ_p_rel p.1 (mem_ball_self hr_p) hfp (by rw [hσ_p_eq]; exact hfc)
  rwa [hσ_p_eq] at hrel

/-- **Global propagation of algebraic relations along branches**: if `Q ∈ ℂ[z, w]` is irreducible
with positive `w`-degree, `f` is meromorphic on `ℂ`, and a local analytic branch `S₀` of
`Q(z, S₀ z) = 0` on a nonempty open set `U₀` satisfies the reflected algebraic relation
`Q'(f z, conj (f (conj (S₀ z)))) = 0` wherever `f` is analytic at `z` and `conj (S₀ z)`, then the
same relation holds along every analytic branch `S` of `Q(z, S z) = 0` on any open set `U`. -/
theorem algebraic_relation_on_branch_of_local {Q Q' : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {f : ℂ → ℂ} (hf_mero : Meromorphic f)
    {U₀ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₀_ne : U₀.Nonempty)
    {S₀ : ℂ → ℂ} (hS₀_an : AnalyticOnNhd ℂ S₀ U₀)
    (hS₀_root : ∀ z ∈ U₀, MvPolynomial.eval ![z, S₀ z] Q = 0)
    (hS₀_rel : ∀ z ∈ U₀, AnalyticAt ℂ f z → AnalyticAt ℂ f (conj (S₀ z)) →
      MvPolynomial.eval ![f z, conj (f (conj (S₀ z)))] Q' = 0)
    {U : Set ℂ} (hU_open : IsOpen U)
    {S : ℂ → ℂ} (hS_an : AnalyticOnNhd ℂ S U)
    (hS_root : ∀ z ∈ U, MvPolynomial.eval ![z, S z] Q = 0) :
    ∀ z ∈ U, AnalyticAt ℂ f z → AnalyticAt ℂ f (conj (S z)) →
      MvPolynomial.eval ![f z, conj (f (conj (S z)))] Q' = 0 := by
  classical
  let Ω_f : Set ℂ := {w : ℂ | AnalyticAt ℂ f w}
  have hΩ_f_open : IsOpen Ω_f := isOpen_analyticAt ℂ f
  have hΩ_f_compl_count : Ω_fᶜ.Countable := hf_mero.countable_compl_analyticAt
  obtain ⟨z₁, hz₁⟩ := hU₀_ne
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp hU₀_open z₁ hz₁
  obtain ⟨z₀, hz₀_ball, hz₀_not⟩ :=
    (isConnected_ball_diff_countable z₁ hρ
      (finite_compl_smoothAlgebraicCurveBase hQ).countable).nonempty
  obtain ⟨r₀, hr₀_pos, hB₀_sub⟩ := Metric.isOpen_iff.mp
    (hU₀_open.inter (isOpen_smoothAlgebraicCurveBase Q)) z₀ ⟨hball_ρ hz₀_ball, not_not.mp hz₀_not⟩
  by_cases hconst : ∃ c : ℂ, ∀ w ∈ Metric.ball z₀ r₀, S₀ w = c
  · obtain ⟨c, hc⟩ := hconst
    have hS_const := eq_const_of_eval_eq_zero_of_const_branch hQ hr₀_pos fun w hw ↦
      hc w hw ▸ hS₀_root w (hB₀_sub hw).1
    have hΩ_f_conn : IsConnected Ω_f := by
      simpa only [compl_compl] using hΩ_f_compl_count.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
    intro z hz hfz hfcSz; rw [hS_const z (S z) (hS_root z hz)] at hfcSz ⊢
    obtain ⟨w₀, hw₀_B₀, hw₀_not⟩ :=
      (isConnected_ball_diff_countable z₀ hr₀_pos hΩ_f_compl_count).nonempty
    have hΨ_an : AnalyticOnNhd ℂ (fun w ↦ MvPolynomial.eval ![f w, conj (f (conj c))] Q') Ω_f :=
      fun w hw ↦ analyticAt_eval_mvPoly hw analyticAt_const Q'
    have hΨ_ev0 : ∀ᶠ w in 𝓝 w₀, MvPolynomial.eval ![f w, conj (f (conj c))] Q' = 0 := by
      filter_upwards [(isOpen_ball.inter hΩ_f_open).mem_nhds ⟨hw₀_B₀, not_not.mp hw₀_not⟩]
        with w ⟨hwB₀, hwΩ⟩
      have hrel := hS₀_rel w (hB₀_sub hwB₀).1 hwΩ (by rw [hc w hwB₀]; exact hfcSz)
      rwa [hc w hwB₀] at hrel
    exact hΨ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_f_conn.isPreconnected
      (not_not.mp hw₀_not) hΨ_ev0 hfz
  · have hall := relation_on_smoothCurve_of_nonconst hQ hdeg hf_mero hr₀_pos
      (fun w hw ↦ (hB₀_sub hw).2) (hS₀_an.mono fun w hw ↦ (hB₀_sub hw).1)
      (fun w hw ↦ hS₀_root w (hB₀_sub hw).1) (fun w hw ↦ hS₀_rel w (hB₀_sub hw).1) hconst
    intro z hzU hfz hfcSz
    have hΦ_an : AnalyticAt ℂ (fun w ↦ MvPolynomial.eval ![f w, conj (f (conj (S w)))] Q') z :=
      analyticAt_eval_mvPoly hfz
        ((TauCeti.analyticAt_conj_conj_iff.mpr hfcSz).comp (hS_an z hzU)) Q'
    have hΦ_ev0 : ∀ᶠ w in 𝓝[≠] z, MvPolynomial.eval ![f w, conj (f (conj (S w)))] Q' = 0 := by
      have hcS_tend :=
        Complex.continuous_conj.continuousAt.tendsto.comp (hS_an z hzU).continuousAt.tendsto
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp
          (mem_codiscrete_of_finite_compl (finite_compl_smoothAlgebraicCurveBase hQ)) z,
        mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hzU),
        mem_nhdsWithin_of_mem_nhds (hΩ_f_open.mem_nhds hfz),
        mem_nhdsWithin_of_mem_nhds (hcS_tend.eventually (hΩ_f_open.mem_nhds hfcSz))]
        with w hwX hwU hfw hfcSw
      exact hall (w, S w) ⟨hwX, hS_root w hwU⟩ hfw hfcSw
    exact tendsto_nhds_unique hΦ_an.continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' (hΦ_ev0.mono fun _ h ↦ h.symm))

end BranchRelation

/-! ### Section 5: Analytic Branches on Half-Planes -/

section HalfPlaneBranch

/-- **Existence of an analytic branch on a shifted half-plane**: given an irreducible bivariate
polynomial `Q ∈ ℂ[z, w]` with positive `w`-degree and a nonzero direction `ω ≠ 0`, there exist
`M : ℝ` and a single-valued analytic function `S : ℂ → ℂ` on the open half-plane
`H = {z : ℂ | (z / ω).im < M}` such that `H ⊆ smoothAlgebraicCurveBase Q` and
`Q(z, S z) = 0` everywhere on `H`. -/
theorem exists_algebraic_branch_on_halfPlane {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {ω : ℂ} (hω : ω ≠ 0) :
    ∃ (M : ℝ) (S : ℂ → ℂ),
      {z : ℂ | (z / ω).im < M} ⊆ smoothAlgebraicCurveBase Q ∧
      AnalyticOnNhd ℂ S {z : ℂ | (z / ω).im < M} ∧
      ∀ z : ℂ, (z / ω).im < M → MvPolynomial.eval ![z, S z] Q = 0 := by
  classical
  let P := toPolyInSecond Q
  let d := P.natDegree
  have hfin := finite_compl_smoothAlgebraicCurveBase hQ
  set F : Finset ℂ := hfin.toFinset
  set M : ℝ :=
    if hF : F.Nonempty then (F.image (fun z : ℂ ↦ (z / ω).im)).min' (hF.image _) - 1 else 0
  let H : Set ℂ := {z : ℂ | (z / ω).im < M}
  have hH_sub : H ⊆ smoothAlgebraicCurveBase Q := fun z hz ↦ by_contra fun hnot ↦ by
    have hzF : z ∈ F := hfin.mem_toFinset.mpr hnot
    have hFne : F.Nonempty := ⟨z, hzF⟩
    have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w : ℂ ↦ (w / ω).im) hzF)
    have hM_eq : M = (F.image (fun w : ℂ ↦ (w / ω).im)).min' (hFne.image _) - 1 := by simp [M, hFne]
    have hz' : (z / ω).im < M := hz; linarith
  have hH_open : IsOpen H :=
    isOpen_lt (Complex.continuous_im.comp (continuous_id.div_const ω)) continuous_const
  let z₀ : ℂ := (((M - 1 : ℝ) : ℂ) * Complex.I) * ω
  have hz₀H : z₀ ∈ H := by
    change (z₀ / ω).im < M
    rw [show z₀ / ω = ((M - 1 : ℝ) : ℂ) * Complex.I from mul_div_cancel_right₀ _ hω]; simp
  have hH_conv : Convex ℝ H := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change (((a : ℝ) • z₁ + (b : ℝ) • z₂) / ω).im < M
    rw [show (((a : ℝ) • z₁ + (b : ℝ) • z₂) / ω).im = a * (z₁ / ω).im + b * (z₂ / ω).im by
      simp [Complex.real_smul, add_div, mul_div_assoc]]
    have hz₁' : (z₁ / ω).im < M := hz₁; have hz₂' : (z₂ / ω).im < M := hz₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith]; linarith
    · linarith [mul_lt_mul_of_pos_left hz₁' ha_pos, mul_le_mul_of_nonneg_left hz₂'.le hb,
        show a * M + b * M = M by rw [← add_mul, hab, one_mul]]
  have : ContractibleSpace ↥H := hH_conv.contractibleSpace ⟨z₀, hz₀H⟩
  have : SimplyConnectedSpace ↥H := SimplyConnectedSpace.ofContractible ↥H
  have : LocallyPathConnectedSpace ↥H := hH_open.locallyPathConnectedSpace
  let Fz : ℂ → Polynomial ℂ := fun z ↦ P.map (Polynomial.evalRingHom z)
  have hFu_deg : ∀ b : ↥H, (Fz b.val).natDegree = d := fun b ↦
    natDegree_map_eval_toPolyInSecond (hH_sub b.property)
  have hFu_sep : ∀ b : ↥H, (Fz b.val).Separable := fun b ↦
    separable_map_eval_toPolyInSecond (hH_sub b.property)
  have hcov := TauCeti.Polynomial.isCoveringMap_fst_isRoot (F := fun b : ↥H ↦ Fz b.val)
    (fun i _ ↦ by
      simp only [Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      exact (P.coeff i).continuous.comp continuous_subtypeVal)
    hFu_deg hFu_sep
  let a₀ : ↥H := ⟨z₀, hz₀H⟩
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root (Fz a₀.val)
    (by rw [Polynomial.degree_eq_natDegree fun h0 ↦
        hdeg.ne (by have h1 := hFu_deg a₀; rwa [h0, Polynomial.natDegree_zero] at h1),
      hFu_deg a₀]; exact_mod_cast hdeg.ne')
  obtain ⟨L, ⟨-, hLproj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ↥H) a₀ ⟨(a₀, w₀), hw₀⟩ rfl
  let S : ℂ → ℂ := fun z ↦ if hz : z ∈ H then (L ⟨z, hz⟩).val.2 else 0
  have hS_cont : ContinuousOn S H := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp (continuous_subtypeVal.comp L.continuous)).congr fun b ↦ by
      simp [S, b.property]
  have hS_root : ∀ z ∈ H, (Fz z).IsRoot (S z) := fun z hz ↦ by
    simp only [S, dite_eq_left hz]
    have h1 := (L ⟨z, hz⟩).property
    rwa [show (L ⟨z, hz⟩).val.1 = ⟨z, hz⟩ from congrFun hLproj ⟨z, hz⟩] at h1
  have hFz_an : ∀ i ≤ d, AnalyticOnNhd ℂ (fun z ↦ (Fz z).coeff i) H := fun i _ z _ ↦ by
    simp only [Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact AnalyticOnNhd.eval_polynomial (P.coeff i) z trivial
  have hS_an : AnalyticOnNhd ℂ S H :=
    TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot hH_open hFz_an
      (fun z hz ↦ (hFu_deg ⟨z, hz⟩).le) hS_cont hS_root fun z hz ↦ by
        simpa using (hFu_sep ⟨z, hz⟩).eval₂_derivative_ne_zero (RingHom.id ℂ) (hS_root z hz)
  exact ⟨M, S, hH_sub, hS_an, fun z hz ↦ by rw [← eval_map_toPolyInSecond]; exact hS_root z hz⟩

end HalfPlaneBranch

end Complex
