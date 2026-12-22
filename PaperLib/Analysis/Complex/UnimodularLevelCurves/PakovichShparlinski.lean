module

public import PaperLib.Analysis.Complex.UnimodularLevelCurves.BlaschkeQuotient

import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Analysis.Analytic.Inverse

/-!
# Intersection of Unimodular Level Curves of Complex Rational Functions

This module proves the Pakovich–Shparlinski dichotomy for the intersection of the unimodular level
curves `{z ∈ ℂ | ‖p₁(z)‖ = 1}` and `{z ∈ ℂ | ‖p₂(z)‖ = 1}` of two complex rational functions
`p₁, p₂ : RatFunc ℂ`: either the intersection has cardinality at most `(deg p₁ + deg p₂)²`, or
`p₁ = b₁ ∘ q` and `p₂ = b₂ ∘ q` for finite Blaschke quotients `b₁, b₂` and a common rational
function `q`.

## Main declarations

* `Complex.pakovichShparlinski_unimodular_inter`: the Pakovich–Shparlinski unimodular level-curve
  dichotomy (Pakovich–Shparlinski 2020, *Proc. Amer. Math. Soc.* 148(5), Theorem 2.2).
* `Complex.unimodular_inter_X_two_mul_X_eq_empty`,
  `Complex.unimodular_inter_pow_two_pow_three`: concrete examples exhibiting both branches of the
  dichotomy (empty intersection and infinite unit-circle intersection via Blaschke quotients).

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate IntermediateField

namespace Complex

/-! ### Bidegree resultant bound for coprime bivariate polynomials -/

section BidegreeResultant

private lemma coeff_toPolyInSecond_coeff (Q : MvPolynomial (Fin 2) ℂ) (j k : ℕ) :
    ((toPolyInSecond Q).coeff k).coeff j = ((toPolyInFirst Q).coeff j).coeff k := by
  induction Q using MvPolynomial.induction_on generalizing j k with
  | C c =>
    rw [toPolyInSecond_C, toPolyInFirst_C, Polynomial.coeff_C, Polynomial.coeff_C]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk, Polynomial.coeff_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change ((toPolyInSecond (p * MvPolynomial.X 0)).coeff k).coeff j =
        ((toPolyInFirst (p * MvPolynomial.X 0)).coeff j).coeff k
      rw [map_mul, toPolyInSecond_X_zero, map_mul, toPolyInFirst_X_zero, Polynomial.coeff_mul_C]
      cases j with
      | zero => simp
      | succ j' => simp [Polynomial.coeff_mul_X, hp]
    · change ((toPolyInSecond (p * MvPolynomial.X 1)).coeff k).coeff j =
        ((toPolyInFirst (p * MvPolynomial.X 1)).coeff j).coeff k
      rw [map_mul, toPolyInSecond_X_one, map_mul, toPolyInFirst_X_one, Polynomial.coeff_mul_C]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_mul_X, hp]

private lemma natDegree_coeff_toPolyInSecond_le (Q : MvPolynomial (Fin 2) ℂ) (k : ℕ) :
    ((toPolyInSecond Q).coeff k).natDegree ≤ (toPolyInFirst Q).natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_toPolyInSecond_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj,
    Polynomial.coeff_zero]

private lemma natDegree_toPolyInFirst_le_of_coeff_toPolyInSecond_le (Q : MvPolynomial (Fin 2) ℂ)
    {d : ℕ} (h : ∀ k : ℕ, ((toPolyInSecond Q).coeff k).natDegree ≤ d) :
    (toPolyInFirst Q).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext k
  rw [← coeff_toPolyInSecond_coeff, Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h k) hj)

private lemma natDegree_resultant_le (f g : Polynomial (Polynomial ℂ)) {a₁ a₂ m n : ℕ}
    (hf : ∀ k, (f.coeff k).natDegree ≤ a₁) (hg : ∀ k, (g.coeff k).natDegree ≤ a₂) :
    (Polynomial.resultant f g m n).natDegree ≤ m * a₂ + n * a₁ := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun σ : Equiv.Perm (Fin (m + n)) ↦
      Equiv.Perm.sign σ • ∏ i : Fin (m + n), Polynomial.sylvester f g m n (σ i) i) fun σ _ ↦ ?_
  have hunit : ∀ (u : ℤˣ) (p : ℂ[X]), (u • p).natDegree ≤ p.natDegree := fun u p ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine (hunit _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_add]
  refine add_le_add ?_ ?_
  · calc ∑ j₁ : Fin m, (Polynomial.sylvester f g m n (σ (Fin.castAdd n j₁))
            (Fin.castAdd n j₁)).natDegree
        ≤ ∑ _j₁ : Fin m, a₂ := Finset.sum_le_sum fun j₁ _ ↦ by
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hg _
          · simp
      _ = m * a₂ := by simp
  · calc ∑ j₁ : Fin n, (Polynomial.sylvester f g m n (σ (Fin.natAdd m j₁))
            (Fin.natAdd m j₁)).natDegree
        ≤ ∑ _j₁ : Fin n, a₁ := Finset.sum_le_sum fun j₁ _ ↦ by
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hf _
          · simp
      _ = n * a₁ := by simp

private lemma isCoprime_map_ratFunc_of_isRelPrime {f g : Polynomial (Polynomial ℂ)}
    (hrel : IsRelPrime f g) :
    IsCoprime (f.map (algebraMap ℂ[X] (RatFunc ℂ))) (g.map (algebraMap ℂ[X] (RatFunc ℂ))) := by
  classical
  let ι : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have hι_inj : Function.Injective ι := RatFunc.algebraMap_injective ℂ
  have hrelK : IsRelPrime (f.map ι) (g.map ι) := by
    intro d hdf hdg
    have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      have hf0 : f = 0 := Polynomial.map_injective ι hι_inj (by simpa using zero_dvd_iff.mp hdf)
      have hg0 : g = 0 := Polynomial.map_injective ι hι_inj (by simpa using zero_dvd_iff.mp hdg)
      exact not_isUnit_zero (hrel (d := 0) (by simp [hf0]) (by simp [hg0]))
    set d_int : Polynomial (Polynomial ℂ) :=
      IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) d
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) d
    change d_int.map ι = c • d at hc_eq
    have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc_mem
    set d₀ : Polynomial (Polynomial ℂ) := d_int.primPart
    have hd₀_prim : d₀.IsPrimitive := d_int.isPrimitive_primPart
    have hCc_unit : IsUnit (Polynomial.C (ι c)) :=
      (Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hc0))
    have hd₀_map_dvd_d : d₀.map ι ∣ d := by
      have h1 : Polynomial.C (ι d_int.content) * d₀.map ι = Polynomial.C (ι c) * d := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← d_int.eq_C_content_mul_primPart, hc_eq,
          Algebra.smul_def, Polynomial.algebraMap_apply]
      obtain ⟨u, hu⟩ := hCc_unit
      refine ⟨(u⁻¹ : (RatFunc ℂ)[X]ˣ) * Polynomial.C (ι d_int.content), ?_⟩
      calc d = 1 * d := (one_mul d).symm
        _ = ((u⁻¹ : (RatFunc ℂ)[X]ˣ) * Polynomial.C (ι c)) * d := by
          rw [← hu, Units.inv_mul]
        _ = (u⁻¹ : (RatFunc ℂ)[X]ˣ) * (Polynomial.C (ι c) * d) := mul_assoc _ _ _
        _ = (u⁻¹ : (RatFunc ℂ)[X]ˣ) * (Polynomial.C (ι d_int.content) * d₀.map ι) := by rw [← h1]
        _ = d₀.map ι * ((u⁻¹ : (RatFunc ℂ)[X]ˣ) * Polynomial.C (ι d_int.content)) := by ring
    have hd₀_dvd_f : d₀ ∣ f :=
      hd₀_prim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc ℂ) (hd₀_map_dvd_d.trans hdf)
    have hd₀_dvd_g : d₀ ∣ g :=
      hd₀_prim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc ℂ) (hd₀_map_dvd_d.trans hdg)
    exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℂ[X]) hd0
      (hrel hd₀_dvd_f hd₀_dvd_g)
  exact isRelPrime_iff_isCoprime.mp hrelK

private lemma encard_common_zeros_le_of_isRelPrime {A B : MvPolynomial (Fin 2) ℂ}
    (hrel : IsRelPrime A B) :
    {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] A = 0 ∧ MvPolynomial.eval ![z, w] B = 0}.encard ≤
      (((toPolyInSecond A).natDegree * (toPolyInFirst B).natDegree +
        (toPolyInSecond B).natDegree * (toPolyInFirst A).natDegree : ℕ) : ℕ∞) := by
  set f : Polynomial (Polynomial ℂ) := toPolyInSecond A
  set g : Polynomial (Polynomial ℂ) := toPolyInSecond B
  have hrel_fg : IsRelPrime f g := fun d hdf hdg ↦ by
    have hunit := hrel (d := toPolyInSecond.symm d)
      (by obtain ⟨u, hu⟩ := hdf; exact ⟨toPolyInSecond.symm u, by
        simpa [f] using congrArg toPolyInSecond.symm hu⟩)
      (by obtain ⟨u, hu⟩ := hdg; exact ⟨toPolyInSecond.symm u, by
        simpa [g] using congrArg toPolyInSecond.symm hu⟩)
    simpa using hunit.map toPolyInSecond.toRingHom
  by_cases hdeg0 : f.natDegree = 0 ∧ g.natDegree = 0
  · set p₁ : ℂ[X] := f.coeff 0; set p₂ : ℂ[X] := g.coeff 0
    have hfC : f = Polynomial.C p₁ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0.1
    have hgC : g = Polynomial.C p₂ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0.2
    have hrel_p : IsRelPrime p₁ p₂ := fun d hd₁ hd₂ ↦
      Polynomial.isUnit_C.mp (hrel_fg (hfC ▸ map_dvd Polynomial.C hd₁)
        (hgC ▸ map_dvd Polynomial.C hd₂))
    obtain ⟨u, v, huv⟩ := isRelPrime_iff_isCoprime.mp hrel_p
    have hempty : {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] A = 0 ∧
        MvPolynomial.eval ![z, w] B = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hA hB
      have hp₁z : p₁.eval z = 0 := by
        simpa [f, hfC] using (eval_map_toPolyInSecond A z w).trans hA
      have hp₂z : p₂.eval z = 0 := by
        simpa [g, hgC] using (eval_map_toPolyInSecond B z w).trans hB
      have h10 := congrArg (Polynomial.eval z) huv
      simp [hp₁z, hp₂z] at h10
    rw [hempty, Set.encard_empty]; exact bot_le
  · have hne0 : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by tauto
    set R : ℂ[X] := Polynomial.resultant f g
    have hR_ne : R ≠ 0 := by
      intro hR0
      let ι : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
      have hι_inj : Function.Injective ι := RatFunc.algebraMap_injective ℂ
      have hres_ne : Polynomial.resultant (f.map ι) (g.map ι) ≠ 0 :=
        Polynomial.resultant_ne_zero _ _ (isCoprime_map_ratFunc_of_isRelPrime hrel_fg)
      have hmap : Polynomial.resultant (f.map ι) (g.map ι) = ι R := by
        change Polynomial.resultant (f.map ι) (g.map ι) (f.map ι).natDegree (g.map ι).natDegree =
          ι (Polynomial.resultant f g f.natDegree g.natDegree)
        rw [Polynomial.natDegree_map_eq_of_injective hι_inj f,
          Polynomial.natDegree_map_eq_of_injective hι_inj g, Polynomial.resultant_map_map]
      rw [hmap, hR0, map_zero] at hres_ne
      exact hres_ne rfl
    obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hne0
    have hsub : {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] A = 0 ∧
        MvPolynomial.eval ![z, w] B = 0} ⊆ (R.roots.toFinset : Set ℂ) := by
      rintro z ⟨w, hA, hB⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
      have hmap := congrArg (fun h : Polynomial (Polynomial ℂ) ↦
        (h.map (Polynomial.evalRingHom z)).eval w) hpq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom, f, g,
        eval_map_toPolyInSecond, hA, hB, zero_mul, add_zero] at hmap
      exact hmap.symm
    have hdeg_R : R.natDegree ≤
        f.natDegree * (toPolyInFirst B).natDegree + g.natDegree * (toPolyInFirst A).natDegree :=
      natDegree_resultant_le f g (natDegree_coeff_toPolyInSecond_le A)
        (natDegree_coeff_toPolyInSecond_le B)
    calc {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] A = 0 ∧
            MvPolynomial.eval ![z, w] B = 0}.encard
        ≤ (R.roots.toFinset : Set ℂ).encard := Set.encard_le_encard hsub
      _ = (R.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (R.roots.card : ℕ∞) := Nat.cast_le.mpr (Multiset.toFinset_card_le _)
      _ ≤ (R.natDegree : ℕ∞) := Nat.cast_le.mpr (Polynomial.card_roots' R)
      _ ≤ _ := Nat.cast_le.mpr hdeg_R

end BidegreeResultant

/-! ### Hermitian bivariate polynomials of rational functions -/

section HermitianUnimodular

private noncomputable def unimodularBivPoly (p : RatFunc ℂ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p.num *
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (p.num.map (starRingEnd ℂ)) -
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p.denom *
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (p.denom.map (starRingEnd ℂ))

private lemma eval_polyAeval_X_zero (f : ℂ[X]) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f) = f.eval z := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private lemma eval_polyAeval_X_one (f : ℂ[X]) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) f) = f.eval w := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private lemma eval_map_conj_conj (f : ℂ[X]) (z : ℂ) :
    (f.map (starRingEnd ℂ)).eval (conj z) = conj (f.eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def, Polynomial.sum_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma norm_evalRatFunc_eq_one_iff_eval_unimodularBivPoly (p : RatFunc ℂ) (z : ℂ) :
    ‖ValueDistribution.evalRatFunc p z‖ = 1 ↔
      MvPolynomial.eval ![z, conj z] (unimodularBivPoly p) = 0 := by
  have hev : MvPolynomial.eval ![z, conj z] (unimodularBivPoly p) =
      ((‖p.num.eval z‖ ^ 2 - ‖p.denom.eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [unimodularBivPoly, map_sub, map_mul, eval_polyAeval_X_zero, eval_polyAeval_X_one,
      eval_map_conj_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sub,
      Complex.ofReal_pow]
  rw [hev, Complex.ofReal_eq_zero, sub_eq_zero]
  constructor
  · intro h1
    have hden : p.denom.eval z ≠ 0 := fun h0 ↦ by
      rw [ValueDistribution.evalRatFunc_def] at h1; simp [h0] at h1
    have hnorm : ‖p.num.eval z‖ = ‖p.denom.eval z‖ :=
      (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)).mp (by
        rwa [ValueDistribution.evalRatFunc_def, norm_div] at h1)
    rw [hnorm]
  · intro hsq
    have hnorm : ‖p.num.eval z‖ = ‖p.denom.eval z‖ := by
      nlinarith [norm_nonneg (p.num.eval z), norm_nonneg (p.denom.eval z)]
    have hden : p.denom.eval z ≠ 0 := by
      intro h0
      have hnum : p.num.eval z = 0 := norm_eq_zero.mp (by rw [hnorm, h0, norm_zero])
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom p
      have h10 := congrArg (Polynomial.eval z) huv
      simp [hnum, h0] at h10
    rw [ValueDistribution.evalRatFunc_def, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hden)]

private lemma hermitianInvolution_involutive (Q : MvPolynomial (Fin 2) ℂ) :
    hermitianInvolution (hermitianInvolution Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [hermitianInvolution_def]
  | add p q hp hq =>
    simp only [hermitianInvolution_def, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [hermitianInvolution_def, map_mul] at hp ⊢
    rw [hp]; congr 1; fin_cases i <;> simp

private noncomputable def hermitianInvolutionEquiv :
    MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ where
  toFun := hermitianInvolution
  invFun := hermitianInvolution
  left_inv := hermitianInvolution_involutive
  right_inv := hermitianInvolution_involutive
  map_mul' p q := by simp [hermitianInvolution_def]
  map_add' p q := by simp [hermitianInvolution_def]

private lemma hermitianInvolutionEquiv_apply (Q : MvPolynomial (Fin 2) ℂ) :
    hermitianInvolutionEquiv Q = hermitianInvolution Q := rfl

private lemma hermitianInvolution_mul (A B : MvPolynomial (Fin 2) ℂ) :
    hermitianInvolution (A * B) = hermitianInvolution A * hermitianInvolution B :=
  hermitianInvolutionEquiv.map_mul A B

private lemma hermitianInvolution_polyAeval_X_zero (f : ℂ[X]) :
    hermitianInvolution (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f) =
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (f.map (starRingEnd ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    change hermitianInvolutionEquiv (Polynomial.aeval _ (p + q)) = _
    rw [map_add, map_add, Polynomial.map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n c =>
    simp [hermitianInvolution_def, ← Polynomial.C_mul_X_pow_eq_monomial]

private lemma hermitianInvolution_unimodularBivPoly (p : RatFunc ℂ) :
    hermitianInvolution (unimodularBivPoly p) = unimodularBivPoly p := by
  have hterm : ∀ f : ℂ[X],
      hermitianInvolution (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f *
        Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (f.map (starRingEnd ℂ))) =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f *
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (f.map (starRingEnd ℂ)) := fun f ↦ by
    have h1 := hermitianInvolution_polyAeval_X_zero f
    have h2 : hermitianInvolution
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (f.map (starRingEnd ℂ))) =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f := by
      rw [← h1, hermitianInvolution_involutive]
    change hermitianInvolutionEquiv (_ * _) = _
    rw [map_mul]
    change hermitianInvolution _ * hermitianInvolution _ = _
    rw [h1, h2, mul_comm]
  change hermitianInvolutionEquiv (_ - _) = _
  rw [map_sub]
  change hermitianInvolution _ - hermitianInvolution _ = _
  rw [hterm p.num, hterm p.denom, unimodularBivPoly]

private lemma toPolyInSecond_polyAeval_X_zero (f : ℂ[X]) :
    toPolyInSecond (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f) = Polynomial.C f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq, toPolyInSecond_C, toPolyInSecond_X_zero]

private lemma toPolyInSecond_polyAeval_X_one (f : ℂ[X]) :
    toPolyInSecond (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) f) =
      f.map Polynomial.C := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq, toPolyInSecond_C, toPolyInSecond_X_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

private lemma toPolyInSecond_unimodularBivPoly (p : RatFunc ℂ) :
    toPolyInSecond (unimodularBivPoly p) =
      Polynomial.C p.num * (p.num.map (starRingEnd ℂ)).map Polynomial.C -
        Polynomial.C p.denom * (p.denom.map (starRingEnd ℂ)).map Polynomial.C := by
  simp only [unimodularBivPoly, map_sub, map_mul, toPolyInSecond_polyAeval_X_zero,
    toPolyInSecond_polyAeval_X_one]

private lemma natDegree_toPolyInSecond_hermitian_eq (Q : MvPolynomial (Fin 2) ℂ) :
    (toPolyInSecond (hermitianInvolution Q)).natDegree = (toPolyInFirst Q).natDegree := by
  have hrel : toPolyInSecond (hermitianInvolution Q) =
      (toPolyInFirst Q).map (Polynomial.mapRingHom (starRingEnd ℂ)) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [hermitianInvolution_def]
    | add p q hp hq =>
      simp only [hermitianInvolution_def, map_add, Polynomial.map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [hermitianInvolution_def, map_mul, Polynomial.map_mul] at hp ⊢
      rw [hp]; congr 1; fin_cases i
      · change toPolyInSecond ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
          ((MvPolynomial.map (starRingEnd ℂ)) (MvPolynomial.X 0))) = _
        simp
      · change toPolyInSecond ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
          ((MvPolynomial.map (starRingEnd ℂ)) (MvPolynomial.X 1))) = _
        simp
  rw [hrel]
  exact Polynomial.natDegree_map_eq_of_injective
    (Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective) _

private lemma natDegree_toPolyInFirst_hermitian_eq (Q : MvPolynomial (Fin 2) ℂ) :
    (toPolyInFirst (hermitianInvolution Q)).natDegree = (toPolyInSecond Q).natDegree := by
  rw [← natDegree_toPolyInSecond_hermitian_eq, hermitianInvolution_involutive]

private lemma natDegree_toPolyInSecond_unimodularBivPoly_le (p : RatFunc ℂ) :
    (toPolyInSecond (unimodularBivPoly p)).natDegree ≤ RatFunc.ratDegree p := by
  rw [toPolyInSecond_unimodularBivPoly, RatFunc.ratDegree_def]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
      Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
    exact le_max_left _ _
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
      Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
    exact le_max_right _ _

private lemma natDegree_toPolyInFirst_unimodularBivPoly_le (p : RatFunc ℂ) :
    (toPolyInFirst (unimodularBivPoly p)).natDegree ≤ RatFunc.ratDegree p := by
  rw [← natDegree_toPolyInSecond_hermitian_eq, hermitianInvolution_unimodularBivPoly]
  exact natDegree_toPolyInSecond_unimodularBivPoly_le p

private lemma not_forall_eval_coeff_unimodularBivPoly_eq_zero {p : RatFunc ℂ}
    (hp : RatFunc.ratDegree p ≠ 0) (z₀ : ℂ) :
    ∃ k : ℕ, ((toPolyInSecond (unimodularBivPoly p)).coeff k).eval z₀ ≠ 0 := by
  by_contra h
  push Not at h
  have hcoeff : ∀ k : ℕ,
      conj (p.num.eval z₀) * p.num.coeff k = conj (p.denom.eval z₀) * p.denom.coeff k := fun k ↦ by
    have hk := h k
    rw [toPolyInSecond_unimodularBivPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_map, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, sub_eq_zero] at hk
    simpa [mul_comm] using congrArg (starRingEnd ℂ) hk
  have hpoly : Polynomial.C (conj (p.num.eval z₀)) * p.num =
      Polynomial.C (conj (p.denom.eval z₀)) * p.denom := by
    ext k; simp [hcoeff k]
  by_cases hd : p.denom.eval z₀ = 0
  · have hnum_ne : p.num.eval z₀ ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom p
      have := congrArg (Polynomial.eval z₀) huv; simp [h0, hd] at this
    rw [hd, map_zero, Polynomial.C_0, zero_mul] at hpoly
    have hpnum0 : p.num = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left
        (Polynomial.C_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr hnum_ne))
    have hp0 : p = RatFunc.C 0 := by
      rw [← RatFunc.num_div_denom p, hpnum0, map_zero, zero_div, ← RatFunc.algebraMap_eq_C,
        map_zero]
    exact hp ((RatFunc.ratDegree_eq_zero_iff p).mpr ⟨0, hp0⟩)
  · by_cases hn : p.num.eval z₀ = 0
    · rw [hn, map_zero, Polynomial.C_0, zero_mul] at hpoly
      exact RatFunc.denom_ne_zero p ((mul_eq_zero.mp hpoly.symm).resolve_left
        (Polynomial.C_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr hd)))
    · set c : ℂ := conj (p.denom.eval z₀) / conj (p.num.eval z₀)
      have hcn : conj (p.num.eval z₀) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hn
      have hpnum : p.num = Polynomial.C c * p.denom := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcn)
        rw [hpoly, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hcn]
      have hpC : p = RatFunc.C c := by
        rw [← RatFunc.num_div_denom p, hpnum, map_mul, RatFunc.algebraMap_C,
          mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero p))]
      exact hp ((RatFunc.ratDegree_eq_zero_iff p).mpr ⟨c, hpC⟩)

private lemma unimodularBivPoly_ne_zero {p : RatFunc ℂ} (hp : RatFunc.ratDegree p ≠ 0) :
    unimodularBivPoly p ≠ 0 := fun h0 ↦ by
  obtain ⟨k, hk⟩ := not_forall_eval_coeff_unimodularBivPoly_eq_zero hp 0
  simp [h0] at hk

private lemma natDegree_toPolyInSecond_pos_of_dvd_unimodularBivPoly {p : RatFunc ℂ}
    (hp : RatFunc.ratDegree p ≠ 0) {H : MvPolynomial (Fin 2) ℂ} (hdvd : H ∣ unimodularBivPoly p)
    (hnu : ¬ IsUnit H) :
    0 < (toPolyInSecond H).natDegree := by
  by_contra h
  have hdeg0 : (toPolyInSecond H).natDegree = 0 := by omega
  set q : ℂ[X] := (toPolyInSecond H).coeff 0
  have hHC : toPolyInSecond H = Polynomial.C q := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hq_nu : ¬ IsUnit q := fun hu ↦ hnu <| by
    have hCu : IsUnit (toPolyInSecond H) := hHC ▸ Polynomial.isUnit_C.mpr hu
    simpa using hCu.map toPolyInSecond.symm.toRingHom
  have hq0 : q ≠ 0 := fun h0 ↦ unimodularBivPoly_ne_zero hp <| by
    have hH0 : H = 0 := toPolyInSecond.injective (by simp [hHC, h0])
    simpa [hH0] using zero_dvd_iff.mp (hH0 ▸ hdvd)
  have hq_deg : q.degree ≠ 0 := fun hd0 ↦ hq_nu <| by
    rw [Polynomial.eq_C_of_degree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
      hq0 (by rw [Polynomial.eq_C_of_degree_eq_zero hd0, h0, Polynomial.C_0]))
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root q hq_deg
  obtain ⟨u, hu⟩ := hdvd
  have hto := congrArg toPolyInSecond hu
  rw [map_mul, hHC] at hto
  obtain ⟨k, hk⟩ := not_forall_eval_coeff_unimodularBivPoly_eq_zero hp z₀
  apply hk
  rw [hto, Polynomial.coeff_C_mul, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hz₀, zero_mul]

private lemma toPolyInSecond_pderiv_one (Q : MvPolynomial (Fin 2) ℂ) :
    toPolyInSecond (MvPolynomial.pderiv 1 Q) = (toPolyInSecond Q).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change toPolyInSecond (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0)) =
        (toPolyInSecond (p * MvPolynomial.X 0)).derivative
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul, smul_eq_mul,
        toPolyInSecond_X_zero, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
        add_zero, hp]
      simp [mul_comm]
    · change toPolyInSecond (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1)) =
        (toPolyInSecond (p * MvPolynomial.X 1)).derivative
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_same, map_add, map_mul,
        smul_eq_mul, toPolyInSecond_X_one, Polynomial.derivative_mul, Polynomial.derivative_X,
        mul_one, hp]
      ring

private lemma natDegree_toPolyInFirst_pderiv_one_le (Q : MvPolynomial (Fin 2) ℂ) :
    (toPolyInFirst (MvPolynomial.pderiv 1 Q)).natDegree ≤ (toPolyInFirst Q).natDegree := by
  refine natDegree_toPolyInFirst_le_of_coeff_toPolyInSecond_le _ fun k ↦ ?_
  rw [toPolyInSecond_pderiv_one, Polynomial.coeff_derivative]
  exact (Polynomial.natDegree_mul_le).trans <| by
    have hnat : (((k : ℂ[X]) + 1)).natDegree = 0 := by
      rw [← Nat.cast_succ, ← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
    rw [hnat, add_zero]
    exact natDegree_coeff_toPolyInSecond_le Q (k + 1)

private lemma associated_hermitianInvolution_of_associated {A B : MvPolynomial (Fin 2) ℂ}
    (h : Associated A B) : Associated (hermitianInvolution A) (hermitianInvolution B) :=
  h.map hermitianInvolutionEquiv.toRingHom

private lemma irreducible_hermitianInvolution {H : MvPolynomial (Fin 2) ℂ}
    (hH : Irreducible H) : Irreducible (hermitianInvolution H) := by
  have hunit_iff : ∀ Q : MvPolynomial (Fin 2) ℂ,
      IsUnit (hermitianInvolution Q) → IsUnit Q := fun Q hQ ↦ by
    have h := hQ.map hermitianInvolutionEquiv.toRingHom
    change IsUnit (hermitianInvolution (hermitianInvolution Q)) at h
    rwa [hermitianInvolution_involutive] at h
  refine ⟨fun hu ↦ hH.not_isUnit (hunit_iff H hu), fun a b hab ↦ ?_⟩
  have hab' : H = hermitianInvolution a * hermitianInvolution b := by
    have h := congrArg hermitianInvolution hab
    rwa [hermitianInvolution_involutive, hermitianInvolution_mul] at h
  rcases hH.isUnit_or_isUnit hab' with ha | hb
  · exact Or.inl (hunit_iff a ha)
  · exact Or.inr (hunit_iff b hb)

end HermitianUnimodular

/-! ### Subcase A: Resultant counting bound without a regular Hermitian component -/

section SubcaseA

private lemma sum_sq_le_sq_sum (M : Multiset ℕ) : (M.map (· ^ 2)).sum ≤ M.sum ^ 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hsq : (a + s.sum) ^ 2 = a ^ 2 + 2 * a * s.sum + s.sum ^ 2 := by ring
    omega

private lemma sum_toFinset_le_sum_map {α : Type*} [DecidableEq α] (M : Multiset α) (f : α → ℕ) :
    ∑ x ∈ M.toFinset, f x ≤ (M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.toFinset_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private lemma sum_map_add_multiset {α : Type*} (M : Multiset α) (f g : α → ℕ) :
    (M.map fun x ↦ f x + g x).sum = (M.map f).sum + (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]; omega

private lemma natDegree_toPolyInSecond_associated {A B : MvPolynomial (Fin 2) ℂ}
    (h : Associated A B) : (toPolyInSecond A).natDegree = (toPolyInSecond B).natDegree := by
  obtain ⟨u, rfl⟩ := h
  have hu : IsUnit (toPolyInSecond (u : MvPolynomial (Fin 2) ℂ)) :=
    u.isUnit.map toPolyInSecond.toRingHom
  obtain ⟨c, hcu, hceq⟩ := Polynomial.isUnit_iff.mp hu
  rw [map_mul, ← hceq, mul_comm, Polynomial.natDegree_C_mul hcu.ne_zero]

private lemma natDegree_toPolyInFirst_associated {A B : MvPolynomial (Fin 2) ℂ}
    (h : Associated A B) : (toPolyInFirst A).natDegree = (toPolyInFirst B).natDegree := by
  rw [← natDegree_toPolyInSecond_hermitian_eq, ← natDegree_toPolyInSecond_hermitian_eq]
  exact natDegree_toPolyInSecond_associated (associated_hermitianInvolution_of_associated h)

private lemma natDegree_toPolyInSecond_multiset_prod (M : Multiset (MvPolynomial (Fin 2) ℂ))
    (h0 : ∀ H ∈ M, H ≠ 0) :
    (toPolyInSecond M.prod).natDegree = (M.map fun H ↦ (toPolyInSecond H).natDegree).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons H s ih =>
    have hH0 : toPolyInSecond H ≠ 0 := fun h ↦
      h0 H (Multiset.mem_cons_self _ _) (toPolyInSecond.injective (by simpa using h))
    have hs0 : toPolyInSecond s.prod ≠ 0 := fun h ↦
      h0 0 (Multiset.mem_cons_of_mem
        (Multiset.prod_eq_zero_iff.mp (toPolyInSecond.injective (by simpa using h)))) rfl
    rw [Multiset.prod_cons, map_mul, Polynomial.natDegree_mul hH0 hs0, Multiset.map_cons,
      Multiset.sum_cons, ih (fun K hK ↦ h0 K (Multiset.mem_cons_of_mem hK))]

private lemma natDegree_toPolyInFirst_multiset_prod (M : Multiset (MvPolynomial (Fin 2) ℂ))
    (h0 : ∀ H ∈ M, H ≠ 0) :
    (toPolyInFirst M.prod).natDegree = (M.map fun H ↦ (toPolyInFirst H).natDegree).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons H s ih =>
    have hH0 : toPolyInFirst H ≠ 0 := fun h ↦
      h0 H (Multiset.mem_cons_self _ _) (toPolyInFirst.injective (by simpa using h))
    have hs0 : toPolyInFirst s.prod ≠ 0 := fun h ↦
      h0 0 (Multiset.mem_cons_of_mem
        (Multiset.prod_eq_zero_iff.mp (toPolyInFirst.injective (by simpa using h)))) rfl
    rw [Multiset.prod_cons, map_mul, Polynomial.natDegree_mul hH0 hs0, Multiset.map_cons,
      Multiset.sum_cons, ih (fun K hK ↦ h0 K (Multiset.mem_cons_of_mem hK))]

private lemma encard_vanishing_prime_factor_le {H : MvPolynomial (Fin 2) ℂ} (hH : Irreducible H)
    (hpos : 0 < (toPolyInSecond H).natDegree)
    (hsing : Associated (hermitianInvolution H) H →
      ∀ z : ℂ, MvPolynomial.eval ![z, conj z] H = 0 →
        MvPolynomial.eval ![z, conj z] (MvPolynomial.pderiv 1 H) = 0) :
    {z : ℂ | MvPolynomial.eval ![z, conj z] H = 0}.encard ≤
      (((toPolyInFirst H).natDegree ^ 2 + (toPolyInSecond H).natDegree ^ 2 : ℕ) : ℕ∞) := by
  by_cases hherm : Associated (hermitianInvolution H) H
  · have heq_deg : (toPolyInFirst H).natDegree = (toPolyInSecond H).natDegree := by
      rw [← natDegree_toPolyInSecond_hermitian_eq]
      exact natDegree_toPolyInSecond_associated hherm
    have hder_ne : MvPolynomial.pderiv 1 H ≠ 0 := by
      intro h0
      have hder0 : (toPolyInSecond H).derivative = 0 := by
        rw [← toPolyInSecond_pderiv_one, h0, map_zero]
      have hcoeff :
          ((toPolyInSecond H).derivative).coeff ((toPolyInSecond H).natDegree - 1) ≠ 0 := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos]
        have hlc : (toPolyInSecond H).coeff (toPolyInSecond H).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr fun hH0 ↦ hH.ne_zero
            (toPolyInSecond.injective (by simpa using hH0))
        have hnat : ((((toPolyInSecond H).natDegree - 1 : ℕ) : ℂ[X]) + 1) ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        exact mul_ne_zero hlc hnat
      exact hcoeff (by rw [hder0, Polynomial.coeff_zero])
    have hder_deg : (toPolyInSecond (MvPolynomial.pderiv 1 H)).natDegree <
        (toPolyInSecond H).natDegree := by
      rw [toPolyInSecond_pderiv_one]
      exact (Polynomial.natDegree_derivative_le _).trans_lt (Nat.sub_lt hpos zero_lt_one)
    have hrel : IsRelPrime H (MvPolynomial.pderiv 1 H) := by
      intro d hdH hdP
      rcases hH.dvd_iff.mp hdH with hu | hass
      · exact hu
      · exfalso
        obtain ⟨u, hu⟩ := hass.dvd.trans hdP
        have hto := congrArg toPolyInSecond hu
        rw [map_mul] at hto
        have hH0 : toPolyInSecond H ≠ 0 := fun h ↦
          hH.ne_zero (toPolyInSecond.injective (by simpa using h))
        have hu0 : toPolyInSecond u ≠ 0 := fun h ↦
          hder_ne (toPolyInSecond.injective (by simp [hto, h]))
        have hle : (toPolyInSecond H).natDegree ≤
            (toPolyInSecond (MvPolynomial.pderiv 1 H)).natDegree := by
          rw [hto, Polynomial.natDegree_mul hH0 hu0]; exact Nat.le_add_right _ _
        omega
    have hsub : {z : ℂ | MvPolynomial.eval ![z, conj z] H = 0} ⊆
        {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] H = 0 ∧
          MvPolynomial.eval ![z, w] (MvPolynomial.pderiv 1 H) = 0} :=
      fun z hz ↦ ⟨conj z, hz, hsing hherm z hz⟩
    refine (Set.encard_le_encard hsub).trans ((encard_common_zeros_le_of_isRelPrime hrel).trans ?_)
    exact Nat.cast_le.mpr <| by
      have h1 := natDegree_toPolyInFirst_pderiv_one_le H
      nlinarith [heq_deg, hder_deg]
  · have hrel : IsRelPrime H (hermitianInvolution H) := by
      intro d hdH hdH'
      rcases hH.dvd_iff.mp hdH with hu | hass
      · exact hu
      · exfalso
        rcases (irreducible_hermitianInvolution hH).dvd_iff.mp (hass.dvd.trans hdH') with hu | hass'
        · exact hH.not_isUnit hu
        · exact hherm hass'
    have hsub : {z : ℂ | MvPolynomial.eval ![z, conj z] H = 0} ⊆
        {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] H = 0 ∧
          MvPolynomial.eval ![z, w] (hermitianInvolution H) = 0} := fun z hz ↦
      ⟨conj z, hz, by rw [hermitianInvolution_eval, Complex.conj_conj, hz, map_zero]⟩
    refine (Set.encard_le_encard hsub).trans ((encard_common_zeros_le_of_isRelPrime hrel).trans ?_)
    rw [natDegree_toPolyInFirst_hermitian_eq, natDegree_toPolyInSecond_hermitian_eq]
    exact Nat.cast_le.mpr (by ring_nf; exact le_rfl)

private lemma encard_bound_of_no_regular_hermitian {p₁ p₂ : RatFunc ℂ}
    (hp₁ : RatFunc.ratDegree p₁ ≠ 0) (hp₂ : RatFunc.ratDegree p₂ ≠ 0)
    (G F₁' F₂' : MvPolynomial (Fin 2) ℂ)
    (hF₁ : unimodularBivPoly p₁ = G * F₁') (hF₂ : unimodularBivPoly p₂ = G * F₂')
    (hrel : IsRelPrime F₁' F₂') (hG_herm : Associated (hermitianInvolution G) G)
    (hno_reg : ∀ H : MvPolynomial (Fin 2) ℂ, Irreducible H → H ∣ G →
      Associated (hermitianInvolution H) H →
      ∀ z : ℂ, MvPolynomial.eval ![z, conj z] H = 0 →
        MvPolynomial.eval ![z, conj z] (MvPolynomial.pderiv 1 H) = 0) :
    {z : ℂ | ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc p₂ z‖ = 1}.encard ≤
      (((RatFunc.ratDegree p₁ + RatFunc.ratDegree p₂) ^ 2 : ℕ) : ℕ∞) := by
  classical
  have hG0 : G ≠ 0 := fun h0 ↦ unimodularBivPoly_ne_zero hp₁ (by simp [hF₁, h0])
  have hF₁'0 : F₁' ≠ 0 := fun h0 ↦ unimodularBivPoly_ne_zero hp₁ (by simp [hF₁, h0])
  have hF₂'0 : F₂' ≠ 0 := fun h0 ↦ unimodularBivPoly_ne_zero hp₂ (by simp [hF₂, h0])
  set d : ℕ := (toPolyInSecond G).natDegree
  have hd_first : (toPolyInFirst G).natDegree = d := by
    rw [← natDegree_toPolyInSecond_hermitian_eq]
    exact natDegree_toPolyInSecond_associated hG_herm
  have hdeg_add : ∀ {Q : MvPolynomial (Fin 2) ℂ} {p : RatFunc ℂ},
      Q ≠ 0 → unimodularBivPoly p = G * Q →
      d + (toPolyInSecond Q).natDegree ≤ RatFunc.ratDegree p ∧
        d + (toPolyInFirst Q).natDegree ≤ RatFunc.ratDegree p := fun {Q p} hQ0 hmul ↦ by
    have hG2 : toPolyInSecond G ≠ 0 := fun h ↦ hG0 (toPolyInSecond.injective (by simpa using h))
    have hQ2 : toPolyInSecond Q ≠ 0 := fun h ↦ hQ0 (toPolyInSecond.injective (by simpa using h))
    have hG1 : toPolyInFirst G ≠ 0 := fun h ↦ hG0 (toPolyInFirst.injective (by simpa using h))
    have hQ1 : toPolyInFirst Q ≠ 0 := fun h ↦ hQ0 (toPolyInFirst.injective (by simpa using h))
    refine ⟨?_, ?_⟩
    · have := natDegree_toPolyInSecond_unimodularBivPoly_le p
      rwa [hmul, map_mul, Polynomial.natDegree_mul hG2 hQ2] at this
    · have := natDegree_toPolyInFirst_unimodularBivPoly_le p
      rwa [hmul, map_mul, Polynomial.natDegree_mul hG1 hQ1, hd_first] at this
  obtain ⟨h2₁, h1₁⟩ := hdeg_add hF₁'0 hF₁
  obtain ⟨h2₂, h1₂⟩ := hdeg_add hF₂'0 hF₂
  obtain ⟨factors, hfactors_prime, hfactors_prod⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors G hG0
  have hS_sub : {z : ℂ | ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc p₂ z‖ = 1} ⊆
      {z : ℂ | ∃ w : ℂ, MvPolynomial.eval ![z, w] F₁' = 0 ∧ MvPolynomial.eval ![z, w] F₂' = 0} ∪
      ⋃ H ∈ factors.toFinset, {z : ℂ | MvPolynomial.eval ![z, conj z] H = 0} := by
    rintro z ⟨hz₁, hz₂⟩
    rw [norm_evalRatFunc_eq_one_iff_eval_unimodularBivPoly, hF₁, map_mul, mul_eq_zero] at hz₁
    rw [norm_evalRatFunc_eq_one_iff_eval_unimodularBivPoly, hF₂, map_mul, mul_eq_zero] at hz₂
    by_cases hGz : MvPolynomial.eval ![z, conj z] G = 0
    · right
      obtain ⟨u, hu⟩ := hfactors_prod
      have hprod0 : (factors.map fun H ↦ MvPolynomial.eval ![z, conj z] H).prod = 0 := by
        rw [← hu, map_mul] at hGz
        obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
        have hu_ne : MvPolynomial.eval ![z, conj z] (u : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
          rw [hceq, MvPolynomial.eval_C]; exact hcu.ne_zero
        simpa [map_multiset_prod] using (mul_eq_zero.mp hGz).resolve_right hu_ne
      obtain ⟨H, hHmem, hHz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
      exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hHmem) hHz
    · left; exact ⟨conj z, hz₁.resolve_left hGz, hz₂.resolve_left hGz⟩
  have hbiUnion_le : ∀ (s : Finset (MvPolynomial (Fin 2) ℂ))
      (f : MvPolynomial (Fin 2) ℂ → Set ℂ),
      (⋃ H ∈ s, f H).encard ≤ ∑ H ∈ s, (f H).encard := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)
  have hG_encard : (⋃ H ∈ factors.toFinset, {z : ℂ | MvPolynomial.eval ![z, conj z] H = 0}).encard ≤
      ((2 * d ^ 2 : ℕ) : ℕ∞) := by
    refine (hbiUnion_le _ _).trans ?_
    have hterm : ∀ H ∈ factors.toFinset,
        {z : ℂ | MvPolynomial.eval ![z, conj z] H = 0}.encard ≤
          (((toPolyInFirst H).natDegree ^ 2 + (toPolyInSecond H).natDegree ^ 2 : ℕ) : ℕ∞) := by
      intro H hHmem
      have hHp : Prime H := hfactors_prime H (Multiset.mem_toFinset.mp hHmem)
      have hH_dvd_G : H ∣ G :=
        (Multiset.dvd_prod (Multiset.mem_toFinset.mp hHmem)).trans hfactors_prod.dvd
      have hpos : 0 < (toPolyInSecond H).natDegree :=
        natDegree_toPolyInSecond_pos_of_dvd_unimodularBivPoly hp₁
          (hH_dvd_G.trans ⟨F₁', hF₁⟩) hHp.not_isUnit
      exact encard_vanishing_prime_factor_le hHp.irreducible hpos
        (hno_reg H hHp.irreducible hH_dvd_G)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    have hne : ∀ H ∈ factors, H ≠ 0 := fun H hH ↦ (hfactors_prime H hH).ne_zero
    have hsum1 : (factors.map fun H ↦ (toPolyInFirst H).natDegree).sum = d := by
      rw [← natDegree_toPolyInFirst_multiset_prod factors hne,
        natDegree_toPolyInFirst_associated hfactors_prod, hd_first]
    have hsum2 : (factors.map fun H ↦ (toPolyInSecond H).natDegree).sum = d := by
      rw [← natDegree_toPolyInSecond_multiset_prod factors hne,
        natDegree_toPolyInSecond_associated hfactors_prod]
    have hsq1 := sum_sq_le_sq_sum (factors.map fun H ↦ (toPolyInFirst H).natDegree)
    have hsq2 := sum_sq_le_sq_sum (factors.map fun H ↦ (toPolyInSecond H).natDegree)
    rw [Multiset.map_map] at hsq1 hsq2
    calc ∑ H ∈ factors.toFinset,
            ((toPolyInFirst H).natDegree ^ 2 + (toPolyInSecond H).natDegree ^ 2)
        ≤ (factors.map fun H ↦ (toPolyInFirst H).natDegree ^ 2 +
            (toPolyInSecond H).natDegree ^ 2).sum := sum_toFinset_le_sum_map factors _
      _ = (factors.map fun H ↦ (toPolyInFirst H).natDegree ^ 2).sum +
            (factors.map fun H ↦ (toPolyInSecond H).natDegree ^ 2).sum :=
          sum_map_add_multiset factors _ _
      _ ≤ d ^ 2 + d ^ 2 := add_le_add (hsum1 ▸ hsq1) (hsum2 ▸ hsq2)
      _ = 2 * d ^ 2 := by ring
  refine (Set.encard_le_encard hS_sub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add (encard_common_zeros_le_of_isRelPrime hrel) hG_encard).trans ?_
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (by nlinarith)

end SubcaseA

/-! ### Subcase B: Regular Hermitian component, Lüroth factorization, and Blaschke quotients -/

section SubcaseB

private lemma exists_realPoly_of_associated_hermitian {H : MvPolynomial (Fin 2) ℂ} (hH0 : H ≠ 0)
    (hherm : Associated (hermitianInvolution H) H) :
    ∃ (c : ℂ) (P : MvPolynomial (Fin 2) ℝ),
      c ≠ 0 ∧ complexifyRealPoly P = MvPolynomial.C c * H := by
  obtain ⟨u, hu⟩ := hherm.symm
  obtain ⟨α, _, hαeq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hH_inv : hermitianInvolution H = MvPolynomial.C α * H := by rw [← hu, hαeq, mul_comm]
  have hα_mul : conj α * α = 1 := by
    have h2 := congrArg hermitianInvolution hH_inv
    rw [hermitianInvolution_involutive] at h2
    have hmul : hermitianInvolution (MvPolynomial.C α * H) =
        MvPolynomial.C (conj α * α) * H := by
      rw [hermitianInvolution_mul, hermitianInvolution_def, MvPolynomial.map_C,
        MvPolynomial.rename_C, hH_inv, ← mul_assoc, ← map_mul]
    rw [hmul] at h2
    have hdiff : MvPolynomial.C (conj α * α - 1) * H = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, ← h2, sub_self]
    have hC0 : MvPolynomial.C (conj α * α - 1) = (MvPolynomial.C 0 : MvPolynomial (Fin 2) ℂ) := by
      rw [map_zero]; exact (mul_eq_zero.mp hdiff).resolve_right hH0
    exact sub_eq_zero.mp (MvPolynomial.C_injective (Fin 2) ℂ hC0)
  set lam : ℂ := if α = -1 then Complex.I else 1 + α
  have hlam0 : lam ≠ 0 := by
    by_cases hα1 : α = -1
    · simp [lam, hα1, Complex.I_ne_zero]
    · simp only [lam, ite_eq_right hα1]
      intro h0; exact hα1 (eq_neg_of_add_eq_zero_right h0)
  have hlam_eq : conj lam * α = lam := by
    by_cases hα1 : α = -1
    · simp [lam, hα1]
    · simp only [lam, ite_eq_right hα1, map_add, map_one]
      calc (1 + conj α) * α = α + conj α * α := by ring
        _ = 1 + α := by rw [hα_mul]; ring
  set H₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C lam * H
  have hH₁_herm : hermitianInvolution H₁ = H₁ := by
    rw [hermitianInvolution_mul, hermitianInvolution_def, MvPolynomial.map_C,
      MvPolynomial.rename_C, hH_inv, ← mul_assoc, ← map_mul, hlam_eq]
  set decomp : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C Complex.I * MvPolynomial.X 1,
        MvPolynomial.X (0 : Fin 2) - MvPolynomial.C Complex.I * MvPolynomial.X 1]
  have hdecomp_conj : ∀ Q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.map (starRingEnd ℂ) (decomp Q) = decomp (hermitianInvolution Q) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [decomp, hermitianInvolution_def]
    | add p q hp hq =>
      simp only [map_add, hermitianInvolution_def] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hermitianInvolution_def] at hp ⊢
      rw [hp]; congr 1; fin_cases i
      · change MvPolynomial.map (starRingEnd ℂ) (decomp (MvPolynomial.X 0)) =
          decomp ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
            ((MvPolynomial.map (starRingEnd ℂ)) (MvPolynomial.X 0)))
        simp [decomp, sub_eq_add_neg]
      · change MvPolynomial.map (starRingEnd ℂ) (decomp (MvPolynomial.X 1)) =
          decomp ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
            ((MvPolynomial.map (starRingEnd ℂ)) (MvPolynomial.X 1)))
        simp [decomp, sub_eq_add_neg]
  set R_C : MvPolynomial (Fin 2) ℂ := decomp H₁
  have hRC_real : MvPolynomial.map (starRingEnd ℂ) R_C = R_C := by
    rw [hdecomp_conj, hH₁_herm]
  set P : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ R_C.support, MvPolynomial.monomial m (R_C.coeff m).re
  have hP_map : MvPolynomial.map Complex.ofRealHom P = R_C := by
    ext m
    rw [MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe]
    have hcoeff_P : P.coeff m = (R_C.coeff m).re := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq,
        MvPolynomial.mem_support_iff]
      split_ifs with hm
      · rfl
      · push Not at hm; simp [hm]
    rw [hcoeff_P]
    have hcm : conj (R_C.coeff m) = R_C.coeff m := by
      have h := congrArg (fun Q : MvPolynomial (Fin 2) ℂ ↦ Q.coeff m) hRC_real
      simpa [MvPolynomial.coeff_map] using h
    exact Complex.conj_eq_iff_re.mp hcm
  have hcomp_decomp : ∀ Q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval
        ![MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1),
          MvPolynomial.C (1 / (2 * Complex.I) : ℂ) *
            (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1)] (decomp Q) = Q := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [decomp]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) *
          MvPolynomial.C (1 / (2 * Complex.I)) = MvPolynomial.C (1 / 2) := by
        rw [← map_mul]; congr 1; field_simp [h2i]
      fin_cases i
      · change MvPolynomial.aeval _ (decomp (p * MvPolynomial.X 0)) = p * MvPolynomial.X 0
        rw [map_mul, map_mul, hp]; congr 1
        simp only [decomp, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_add, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_one]
        rw [← mul_assoc, hI, ← mul_add]
        have h2 : MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 +
            (MvPolynomial.X 0 - MvPolynomial.X 1) = MvPolynomial.C (2 : ℂ) * MvPolynomial.X 0 := by
          rw [map_ofNat]; ring
        rw [h2, ← mul_assoc, ← map_mul]; norm_num
      · change MvPolynomial.aeval _ (decomp (p * MvPolynomial.X 1)) = p * MvPolynomial.X 1
        rw [map_mul, map_mul, hp]; congr 1
        simp only [decomp, MvPolynomial.aeval_X, Matrix.cons_val_one, map_sub, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero]
        rw [← mul_assoc, hI, ← mul_sub]
        have h2 : MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 -
            (MvPolynomial.X 0 - MvPolynomial.X 1) = MvPolynomial.C (2 : ℂ) * MvPolynomial.X 1 := by
          rw [map_ofNat]; ring
        rw [h2, ← mul_assoc, ← map_mul]; norm_num
  refine ⟨lam, P, hlam0, ?_⟩
  rw [complexifyRealPoly_def, hP_map]
  exact hcomp_decomp H₁

private lemma analyticAt_eval_real_mvPoly_comp (P : MvPolynomial (Fin 2) ℝ) {u v : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] P) p := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const (v := c)
  | add f g hf hg => simpa only [map_add] using hf.fun_add hg
  | mul_X f i hf =>
    fin_cases i
    · have hfun : (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] (f * MvPolynomial.X 0)) =
          fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] f * u x := by ext x; simp
      change AnalyticAt ℝ (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] (f * MvPolynomial.X 0)) p
      rw [hfun]; exact hf.fun_mul hu
    · have hfun : (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] (f * MvPolynomial.X 1)) =
          fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] f * v x := by ext x; simp
      change AnalyticAt ℝ (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![u x, v x] (f * MvPolynomial.X 1)) p
      rw [hfun]; exact hf.fun_mul hv

private lemma hasDerivAt_eval_real_mvPoly_fst (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![t, y] P)
      (MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 P)) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const x c
  | add f g hf hg =>
    have hfun : (fun t : ℝ ↦ MvPolynomial.eval ![t, y] (f + g)) =
        fun t : ℝ ↦ MvPolynomial.eval ![t, y] f + MvPolynomial.eval ![t, y] g := by ext t; simp
    rw [hfun, map_add, map_add]
    exact hf.fun_add hg
  | mul_X f i hf =>
    fin_cases i
    · have hfun : (fun t : ℝ ↦ MvPolynomial.eval ![t, y] (f * MvPolynomial.X 0)) =
          fun t : ℝ ↦ MvPolynomial.eval ![t, y] f * t := by ext t; simp
      change HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![t, y] (f * MvPolynomial.X 0))
        (MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 (f * MvPolynomial.X 0))) x
      rw [hfun]
      refine (hf.fun_mul (hasDerivAt_id x)).congr_deriv ?_
      simp [Derivation.leibniz, MvPolynomial.pderiv_X]; ring
    · have hfun : (fun t : ℝ ↦ MvPolynomial.eval ![t, y] (f * MvPolynomial.X 1)) =
          fun t : ℝ ↦ MvPolynomial.eval ![t, y] f * y := by ext t; simp
      change HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![t, y] (f * MvPolynomial.X 1))
        (MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 (f * MvPolynomial.X 1))) x
      rw [hfun]
      refine (hf.mul_const y).congr_deriv ?_
      simp [Derivation.leibniz, MvPolynomial.pderiv_X]; ring

private lemma hasDerivAt_eval_real_mvPoly_snd (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![x, t] P)
      (MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 P)) y := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const y c
  | add f g hf hg =>
    have hfun : (fun t : ℝ ↦ MvPolynomial.eval ![x, t] (f + g)) =
        fun t : ℝ ↦ MvPolynomial.eval ![x, t] f + MvPolynomial.eval ![x, t] g := by ext t; simp
    rw [hfun, map_add, map_add]
    exact hf.fun_add hg
  | mul_X f i hf =>
    fin_cases i
    · have hfun : (fun t : ℝ ↦ MvPolynomial.eval ![x, t] (f * MvPolynomial.X 0)) =
          fun t : ℝ ↦ MvPolynomial.eval ![x, t] f * x := by ext t; simp
      change HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![x, t] (f * MvPolynomial.X 0))
        (MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 (f * MvPolynomial.X 0))) y
      rw [hfun]
      refine (hf.mul_const x).congr_deriv ?_
      simp [Derivation.leibniz, MvPolynomial.pderiv_X]; ring
    · have hfun : (fun t : ℝ ↦ MvPolynomial.eval ![x, t] (f * MvPolynomial.X 1)) =
          fun t : ℝ ↦ MvPolynomial.eval ![x, t] f * t := by ext t; simp
      change HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval ![x, t] (f * MvPolynomial.X 1))
        (MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 (f * MvPolynomial.X 1))) y
      rw [hfun]
      refine (hf.fun_mul (hasDerivAt_id y)).congr_deriv ?_
      simp [Derivation.leibniz, MvPolynomial.pderiv_X]; ring

private lemma infinite_realPolyZeroLocus_of_isRegularPointOfRealPoly {P : MvPolynomial (Fin 2) ℝ}
    {z₀ : ℂ} (hreg : IsRegularPointOfRealPoly P z₀) :
    (realPolyZeroLocus P).Infinite := by
  rcases hreg.2 with hpx | hpy
  · have han_swap : AnalyticAt ℝ (fun v : ℝ × ℝ ↦ MvPolynomial.eval ![v.2, v.1] P)
        (z₀.im, z₀.re) :=
      analyticAt_eval_real_mvPoly_comp P analyticAt_snd analyticAt_fst
    have hderiv_ne : deriv (fun t : ℝ ↦ MvPolynomial.eval ![t, z₀.im] P) z₀.re ≠ 0 := by
      rw [(hasDerivAt_eval_real_mvPoly_fst P z₀.re z₀.im).deriv]; exact hpx
    obtain ⟨g, _, _, hg0, _⟩ :=
      han_swap.exists_analyticAt_eventually_eq_zero_iff hreg.1 hderiv_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg0
    have hIoo_sub : Set.Ioo (z₀.im - δ) (z₀.im + δ) ⊆ Metric.ball z₀.im δ := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    refine ((Set.Ioo_infinite (by linarith : z₀.im - δ < z₀.im + δ)).image (f := fun y : ℝ ↦
      (g y : ℂ) + (y : ℂ) * Complex.I) fun y₁ _ y₂ _ h ↦ by
        simpa using congrArg Complex.im h).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_realPolyZeroLocus]
    simpa using hball y (hIoo_sub hy)
  · have han : AnalyticAt ℝ (fun v : ℝ × ℝ ↦ MvPolynomial.eval ![v.1, v.2] P) (z₀.re, z₀.im) :=
      analyticAt_eval_real_mvPoly_comp P analyticAt_fst analyticAt_snd
    have hderiv_ne : deriv (fun t : ℝ ↦ MvPolynomial.eval ![z₀.re, t] P) z₀.im ≠ 0 := by
      rw [(hasDerivAt_eval_real_mvPoly_snd P z₀.re z₀.im).deriv]; exact hpy
    obtain ⟨g, _, _, hg0, _⟩ :=
      han.exists_analyticAt_eventually_eq_zero_iff hreg.1 hderiv_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg0
    have hIoo_sub : Set.Ioo (z₀.re - δ) (z₀.re + δ) ⊆ Metric.ball z₀.re δ := fun x hx ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    refine ((Set.Ioo_infinite (by linarith : z₀.re - δ < z₀.re + δ)).image (f := fun x : ℝ ↦
      (x : ℂ) + (g x : ℂ) * Complex.I) fun x₁ _ x₂ _ h ↦ by
        simpa using congrArg Complex.re h).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_realPolyZeroLocus]
    simpa using hball x (hIoo_sub hx)

private lemma exists_mvPoly_div_of_mem_adjoin_pair {p₁ p₂ x : RatFunc ℂ}
    (hx : x ∈ IntermediateField.adjoin ℂ ({p₁, p₂} : Set (RatFunc ℂ))) :
    ∃ A B : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval ![p₁, p₂] B ≠ 0 ∧
      x = MvPolynomial.aeval ![p₁, p₂] A / MvPolynomial.aeval ![p₁, p₂] B := by
  let S : IntermediateField ℂ (RatFunc ℂ) :=
    { carrier := {y : RatFunc ℂ | ∃ A B : MvPolynomial (Fin 2) ℂ,
        MvPolynomial.aeval ![p₁, p₂] B ≠ 0 ∧
        y = MvPolynomial.aeval ![p₁, p₂] A / MvPolynomial.aeval ![p₁, p₂] B}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
        refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, by simpa using mul_ne_zero hB₁ hB₂, ?_⟩
        simp only [map_add, map_mul]
        rw [div_add_div _ _ hB₁ hB₂]; ring
      mul_mem' := by
        rintro _ _ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
        exact ⟨A₁ * A₂, B₁ * B₂, by simpa using mul_ne_zero hB₁ hB₂, by
          simp [div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨A, B, hB, rfl⟩
        by_cases hA : MvPolynomial.aeval ![p₁, p₂] A = 0
        · exact ⟨0, 1, by simp, by simp [hA]⟩
        · exact ⟨B, A, hA, by rw [inv_div]⟩
      algebraMap_mem' := fun c ↦ ⟨MvPolynomial.C c, 1, by simp, by simp⟩ }
  have hle : IntermediateField.adjoin ℂ ({p₁, p₂} : Set (RatFunc ℂ)) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact ⟨MvPolynomial.X 0, 1, by simp, by simp⟩
    · exact ⟨MvPolynomial.X 1, 1, by simp, by simp⟩
  exact hle hx

private lemma evalRatFunc_mvPoly_aeval_eventuallyEq_cofinite (M : MvPolynomial (Fin 2) ℂ)
    (u₁ u₂ : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (MvPolynomial.aeval ![u₁, u₂] M) =ᶠ[Filter.cofinite]
      fun z ↦ MvPolynomial.eval ![ValueDistribution.evalRatFunc u₁ z,
        ValueDistribution.evalRatFunc u₂ z] M := by
  induction M using MvPolynomial.induction_on with
  | C c =>
    filter_upwards with z; simp [RatFunc.algebraMap_eq_C]
  | add f g hf hg =>
    rw [map_add]
    filter_upwards [evalRatFunc_add_eventuallyEq_cofinite (MvPolynomial.aeval ![u₁, u₂] f)
      (MvPolynomial.aeval ![u₁, u₂] g), hf, hg] with z hadd h1 h2
    simp [hadd, h1, h2]
  | mul_X f i hf =>
    fin_cases i
    · change ValueDistribution.evalRatFunc (MvPolynomial.aeval ![u₁, u₂] (f * MvPolynomial.X 0))
        =ᶠ[Filter.cofinite] _
      rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      filter_upwards [evalRatFunc_mul_eventuallyEq_cofinite (MvPolynomial.aeval ![u₁, u₂] f) u₁,
        hf] with z hmul h1
      simp [hmul, h1]
    · change ValueDistribution.evalRatFunc (MvPolynomial.aeval ![u₁, u₂] (f * MvPolynomial.X 1))
        =ᶠ[Filter.cofinite] _
      rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one]
      filter_upwards [evalRatFunc_mul_eventuallyEq_cofinite (MvPolynomial.aeval ![u₁, u₂] f) u₂,
        hf] with z hmul h1
      simp [hmul, h1]

private lemma finite_fiber_evalRatFunc {q : RatFunc ℂ} (hq : RatFunc.ratDegree q ≠ 0) (w : ℂ) :
    {z : ℂ | ValueDistribution.evalRatFunc q z = w}.Finite := by
  have hpoly : q.num - Polynomial.C w * q.denom ≠ 0 := fun h0 ↦ hq <|
    (RatFunc.ratDegree_eq_zero_iff q).mpr ⟨w, by
      rw [← RatFunc.num_div_denom q, sub_eq_zero.mp h0, map_mul, RatFunc.algebraMap_C,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero q))]⟩
  have hfin_den : {z : ℂ | q.denom.eval z = 0}.Finite :=
    q.denom.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.denom_ne_zero q)]
      exact hz
  have hfin_poly : {z : ℂ | (q.num - Polynomial.C w * q.denom).eval z = 0}.Finite :=
    (q.num - Polynomial.C w * q.denom).roots.toFinset.finite_toSet.subset fun _ hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly]; exact hz
  refine (hfin_den.union hfin_poly).subset fun z hz ↦ ?_
  by_cases hd : q.denom.eval z = 0
  · exact Or.inl hd
  · right
    change (q.num - Polynomial.C w * q.denom).eval z = 0
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
    exact (div_eq_iff hd).mp (ValueDistribution.evalRatFunc_def q z ▸ hz)

private lemma ratComp_mvPoly_aeval (M : MvPolynomial (Fin 2) ℂ) (r₁ r₂ : RatFunc ℂ)
    {q : RatFunc ℂ} (hq : RatFunc.ratDegree q ≠ 0) :
    RatFunc.ratComp (MvPolynomial.aeval ![r₁, r₂] M) q =
      MvPolynomial.aeval ![RatFunc.ratComp r₁ q, RatFunc.ratComp r₂ q] M := by
  induction M using MvPolynomial.induction_on with
  | C c => simp [RatFunc.algebraMap_eq_C]
  | add f g hf hg => rw [map_add, RatFunc.ratComp_add _ _ hq, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, RatFunc.ratComp_mul _ _ hq, hf, map_mul]
    fin_cases i <;> simp

private lemma exists_rational_schwarz_on_image {p₁ p₂ r₁ r₂ q : RatFunc ℂ}
    (hq_deg : RatFunc.ratDegree q ≠ 0) (hp₁_comp : p₁ = RatFunc.ratComp r₁ q)
    (hp₂_comp : p₂ = RatFunc.ratComp r₂ q)
    {A B : MvPolynomial (Fin 2) ℂ}
    (hq_eq : q = MvPolynomial.aeval ![p₁, p₂] A / MvPolynomial.aeval ![p₁, p₂] B)
    {Γ : Set ℂ} (hΓ_inf : Γ.Infinite)
    (hΓ : ∀ z ∈ Γ, ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc p₂ z‖ = 1) :
    ∃ (h : RatFunc ℂ) (Δ : Set ℂ), Δ.Infinite ∧
      (∀ u ∈ Δ, h.denom.eval u ≠ 0 ∧ ValueDistribution.evalRatFunc h u = conj u) ∧
      (∀ u ∈ Δ, ‖ValueDistribution.evalRatFunc r₁ u‖ = 1 ∧
        ‖ValueDistribution.evalRatFunc r₂ u‖ = 1) := by
  set A_c : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (starRingEnd ℂ) A
  set B_c : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (starRingEnd ℂ) B
  set h_num : RatFunc ℂ := MvPolynomial.aeval ![r₁⁻¹, r₂⁻¹] A_c
  set h_den : RatFunc ℂ := MvPolynomial.aeval ![r₁⁻¹, r₂⁻¹] B_c
  set h : RatFunc ℂ := h_num / h_den
  have hcomp_h : RatFunc.ratComp h q =
      MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] A_c / MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] B_c := by
    rw [RatFunc.ratComp_div h_num h_den hq_deg, ratComp_mvPoly_aeval A_c r₁⁻¹ r₂⁻¹ hq_deg,
      ratComp_mvPoly_aeval B_c r₁⁻¹ r₂⁻¹ hq_deg, RatFunc.ratComp_inv r₁ hq_deg,
      RatFunc.ratComp_inv r₂ hq_deg, ← hp₁_comp, ← hp₂_comp]
  have hconj_eval : ∀ (M : MvPolynomial (Fin 2) ℂ) (w₁ w₂ : ℂ),
      MvPolynomial.eval ![conj w₁, conj w₂] (MvPolynomial.map (starRingEnd ℂ) M) =
        conj (MvPolynomial.eval ![w₁, w₂] M) := fun M w₁ w₂ ↦ by
    rw [MvPolynomial.eval_map]
    have hvec : ![conj w₁, conj w₂] = fun i : Fin 2 ↦ (starRingEnd ℂ) (![w₁, w₂] i) := by
      ext i; fin_cases i <;> simp
    rw [hvec]
    exact (MvPolynomial.hom_eval₂ M (RingHom.id ℂ) (starRingEnd ℂ) ![w₁, w₂]).symm
  have hpre_hden : ∀ᶠ z : ℂ in Filter.cofinite,
      h.denom.eval (ValueDistribution.evalRatFunc q z) ≠ 0 := by
    have hroots : {w : ℂ | h.denom.eval w = 0}.Finite :=
      h.denom.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.denom_ne_zero h)]
        exact hz
    exact (hroots.biUnion fun w _ ↦ finite_fiber_evalRatFunc hq_deg w).subset fun z hz ↦
      Set.mem_biUnion (not_not.mp hz) rfl
  let good : ℂ → Prop := fun z ↦
    ValueDistribution.evalRatFunc (RatFunc.ratComp h q) z =
      ValueDistribution.evalRatFunc h (ValueDistribution.evalRatFunc q z) ∧
    ValueDistribution.evalRatFunc (RatFunc.ratComp h q) z =
      ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] A_c) z /
        ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] B_c) z ∧
    ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] A_c) z =
      MvPolynomial.eval ![ValueDistribution.evalRatFunc p₁⁻¹ z,
        ValueDistribution.evalRatFunc p₂⁻¹ z] A_c ∧
    ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] B_c) z =
      MvPolynomial.eval ![ValueDistribution.evalRatFunc p₁⁻¹ z,
        ValueDistribution.evalRatFunc p₂⁻¹ z] B_c ∧
    ValueDistribution.evalRatFunc p₁⁻¹ z = (ValueDistribution.evalRatFunc p₁ z)⁻¹ ∧
    ValueDistribution.evalRatFunc p₂⁻¹ z = (ValueDistribution.evalRatFunc p₂ z)⁻¹ ∧
    ValueDistribution.evalRatFunc q z =
      ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁, p₂] A) z /
        ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁, p₂] B) z ∧
    ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁, p₂] A) z =
      MvPolynomial.eval ![ValueDistribution.evalRatFunc p₁ z,
        ValueDistribution.evalRatFunc p₂ z] A ∧
    ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁, p₂] B) z =
      MvPolynomial.eval ![ValueDistribution.evalRatFunc p₁ z,
        ValueDistribution.evalRatFunc p₂ z] B ∧
    h.denom.eval (ValueDistribution.evalRatFunc q z) ≠ 0 ∧
    ValueDistribution.evalRatFunc p₁ z =
      ValueDistribution.evalRatFunc r₁ (ValueDistribution.evalRatFunc q z) ∧
    ValueDistribution.evalRatFunc p₂ z =
      ValueDistribution.evalRatFunc r₂ (ValueDistribution.evalRatFunc q z)
  have hgood_cof : ∀ᶠ z : ℂ in Filter.cofinite, good z := by
    have hq_div : ValueDistribution.evalRatFunc q =ᶠ[Filter.cofinite]
        fun z ↦ ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁, p₂] A) z /
          ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁, p₂] B) z := by
      rw [hq_eq]; exact evalRatFunc_div_eventuallyEq_cofinite _ _
    have hch_div : ValueDistribution.evalRatFunc (RatFunc.ratComp h q) =ᶠ[Filter.cofinite]
        fun z ↦ ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] A_c) z /
          ValueDistribution.evalRatFunc (MvPolynomial.aeval ![p₁⁻¹, p₂⁻¹] B_c) z := by
      rw [hcomp_h]; exact evalRatFunc_div_eventuallyEq_cofinite _ _
    have hp₁_ev : ValueDistribution.evalRatFunc p₁ =ᶠ[Filter.cofinite]
        fun z ↦ ValueDistribution.evalRatFunc r₁ (ValueDistribution.evalRatFunc q z) := by
      rw [hp₁_comp]; exact evalRatFunc_ratComp_eventuallyEq_cofinite r₁ q
    have hp₂_ev : ValueDistribution.evalRatFunc p₂ =ᶠ[Filter.cofinite]
        fun z ↦ ValueDistribution.evalRatFunc r₂ (ValueDistribution.evalRatFunc q z) := by
      rw [hp₂_comp]; exact evalRatFunc_ratComp_eventuallyEq_cofinite r₂ q
    filter_upwards [evalRatFunc_ratComp_eventuallyEq_cofinite h q, hch_div,
      evalRatFunc_mvPoly_aeval_eventuallyEq_cofinite A_c p₁⁻¹ p₂⁻¹,
      evalRatFunc_mvPoly_aeval_eventuallyEq_cofinite B_c p₁⁻¹ p₂⁻¹,
      evalRatFunc_inv_eventuallyEq_cofinite p₁, evalRatFunc_inv_eventuallyEq_cofinite p₂,
      hq_div, evalRatFunc_mvPoly_aeval_eventuallyEq_cofinite A p₁ p₂,
      evalRatFunc_mvPoly_aeval_eventuallyEq_cofinite B p₁ p₂, hpre_hden,
      hp₁_ev, hp₂_ev] with z c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    dsimp only [good]
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  set Γ' : Set ℂ := Γ ∩ {z : ℂ | good z}
  have hΓ'_inf : Γ'.Infinite := by
    have hbad : {z : ℂ | ¬ good z}.Finite := hgood_cof
    refine (hΓ_inf.sdiff hbad).mono fun z hz ↦ ?_
    exact ⟨hz.1, not_not.mp hz.2⟩
  set Δ : Set ℂ := ValueDistribution.evalRatFunc q '' Γ'
  have hΔ_inf : Δ.Infinite := fun hfin ↦ hΓ'_inf <|
    (hfin.biUnion fun w _ ↦ finite_fiber_evalRatFunc hq_deg w).subset fun z hz ↦
      Set.mem_biUnion ⟨z, hz, rfl⟩ rfl
  refine ⟨h, Δ, hΔ_inf, ?_, ?_⟩
  · rintro _ ⟨z, ⟨hzΓ, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, _, _⟩, rfl⟩
    refine ⟨c10, ?_⟩
    have hinv1 :
        (ValueDistribution.evalRatFunc p₁ z)⁻¹ = conj (ValueDistribution.evalRatFunc p₁ z) :=
      inv_eq_of_mul_eq_one_right (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (hΓ z hzΓ).1]; norm_num)
    have hinv2 :
        (ValueDistribution.evalRatFunc p₂ z)⁻¹ = conj (ValueDistribution.evalRatFunc p₂ z) :=
      inv_eq_of_mul_eq_one_right (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (hΓ z hzΓ).2]; norm_num)
    rw [← c1, c2, c3, c4, c5, c6, hinv1, hinv2, hconj_eval A, hconj_eval B, c7, c8, c9, map_div₀]
  · rintro _ ⟨z, ⟨hzΓ, _, _, _, _, _, _, _, _, _, _, c11, c12⟩, rfl⟩
    rw [← c11, ← c12]; exact hΓ z hzΓ

private lemma exists_blaschke_factorization_of_infinite_inter {p₁ p₂ : RatFunc ℂ}
    (hp₁ : RatFunc.ratDegree p₁ ≠ 0)
    {Γ : Set ℂ} (hΓ_inf : Γ.Infinite)
    (hΓ : ∀ z ∈ Γ, ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc p₂ z‖ = 1) :
    ∃ (b₁ b₂ q : RatFunc ℂ),
      IsBlaschkeQuotientRatFunc b₁ ∧ IsBlaschkeQuotientRatFunc b₂ ∧
      p₁ = RatFunc.ratComp b₁ q ∧ p₂ = RatFunc.ratComp b₂ q := by
  set E : IntermediateField ℂ (RatFunc ℂ) := IntermediateField.adjoin ℂ ({p₁, p₂} : Set (RatFunc ℂ))
  have hp₁E : p₁ ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
  have hp₂E : p₂ ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
  have hE_ne : E ≠ ⊥ := fun hbot ↦ by
    rw [hbot, IntermediateField.mem_bot] at hp₁E
    obtain ⟨c, hc⟩ := hp₁E
    exact hp₁ ((RatFunc.ratDegree_eq_zero_iff p₁).mpr ⟨c, by
      simpa [RatFunc.algebraMap_eq_C] using hc.symm⟩)
  set q : RatFunc ℂ := RatFunc.Luroth.generator E
  have hq_deg : RatFunc.ratDegree q ≠ 0 :=
    mt (RatFunc.ratDegree_eq_zero_iff q).mp (RatFunc.Luroth.generator_ne_C hE_ne)
  let eL : RatFunc ℂ ≃ₐ[ℂ] E := RatFunc.Luroth.algEquiv hE_ne
  set r₁ : RatFunc ℂ := eL.symm ⟨p₁, hp₁E⟩
  set r₂ : RatFunc ℂ := eL.symm ⟨p₂, hp₂E⟩
  have hp₁_comp : p₁ = RatFunc.ratComp r₁ q := by
    have h1 : (eL r₁ : RatFunc ℂ) = p₁ := congrArg Subtype.val (eL.apply_symm_apply ⟨p₁, hp₁E⟩)
    rw [← h1, RatFunc.Luroth.algEquiv_apply hE_ne r₁]; rfl
  have hp₂_comp : p₂ = RatFunc.ratComp r₂ q := by
    have h2 : (eL r₂ : RatFunc ℂ) = p₂ := congrArg Subtype.val (eL.apply_symm_apply ⟨p₂, hp₂E⟩)
    rw [← h2, RatFunc.Luroth.algEquiv_apply hE_ne r₂]; rfl
  obtain ⟨A, B, _, hq_eq⟩ := exists_mvPoly_div_of_mem_adjoin_pair RatFunc.Luroth.generator_mem
  have hq_eq' : q = MvPolynomial.aeval ![p₁, p₂] A / MvPolynomial.aeval ![p₁, p₂] B := hq_eq
  obtain ⟨h, Δ, hΔ_inf, hΔ_S, hΔ_r⟩ :=
    exists_rational_schwarz_on_image hq_deg hp₁_comp hp₂_comp hq_eq' hΓ_inf hΓ
  obtain ⟨_, _, a, b, c, d, hdet, _, hW_inf⟩ :=
    exists_mobius_mapsTo_unitCircle_of_rational_schwarz hΔ_inf hΔ_S
  set m : RatFunc ℂ := TauCeti.RatFunc.mobiusOf a b c d
  set m_inv : RatFunc ℂ := TauCeti.RatFunc.mobiusOf d (-b) (-c) a
  set q' : RatFunc ℂ := RatFunc.ratComp m q
  have hm_deg : RatFunc.ratDegree m ≠ 0 := by
    rw [RatFunc.ratDegree_mobiusOf hdet]; exact one_ne_zero
  have hq'_deg : RatFunc.ratDegree q' ≠ 0 := by
    rw [RatFunc.ratDegree_ratComp_eq_mul m hq_deg]; exact mul_ne_zero hm_deg hq_deg
  have hcomp_eq : ∀ r : RatFunc ℂ, RatFunc.ratComp (RatFunc.ratComp r m_inv) q' =
      RatFunc.ratComp r q := fun r ↦ by
    rw [RatFunc.ratComp_assoc r m_inv hq'_deg, ← RatFunc.ratComp_assoc m_inv m hq_deg,
      RatFunc.ratComp_mobiusOf_inv_left hdet, RatFunc.ratComp_X]
  have hbl_of_r : ∀ r : RatFunc ℂ,
      (∀ u ∈ Δ, ‖ValueDistribution.evalRatFunc r u‖ = 1) →
      IsBlaschkeQuotientRatFunc (RatFunc.ratComp r m_inv) := fun r hrΔ ↦ by
    refine isBlaschkeQuotientRatFunc_of_infinite_unitCircle ?_
    have hrm : RatFunc.ratComp (RatFunc.ratComp r m_inv) m = r := by
      rw [RatFunc.ratComp_assoc r m_inv hm_deg, RatFunc.ratComp_mobiusOf_inv_left hdet,
        RatFunc.ratComp_X_right]
    have hbad_u : {u : ℂ | ValueDistribution.evalRatFunc r u ≠
        ValueDistribution.evalRatFunc (RatFunc.ratComp r m_inv)
          (ValueDistribution.evalRatFunc m u)}.Finite := by
      have h1 := evalRatFunc_ratComp_eventuallyEq_cofinite (RatFunc.ratComp r m_inv) m
      rwa [hrm] at h1
    refine (hW_inf.sdiff (hbad_u.image (ValueDistribution.evalRatFunc m))).mono fun w hw ↦ ?_
    obtain ⟨⟨hw1, u, huΔ, _, hmu⟩, hwnot⟩ := hw
    have hu_good : ValueDistribution.evalRatFunc r u =
        ValueDistribution.evalRatFunc (RatFunc.ratComp r m_inv)
          (ValueDistribution.evalRatFunc m u) := by
      by_contra hne; exact hwnot ⟨u, hne, hmu⟩
    refine ⟨mem_sphere_zero_iff_norm.mp hw1, ?_⟩
    rw [← hmu, ← hu_good]
    exact hrΔ u huΔ
  exact ⟨RatFunc.ratComp r₁ m_inv, RatFunc.ratComp r₂ m_inv, q',
    hbl_of_r r₁ fun u hu ↦ (hΔ_r u hu).1, hbl_of_r r₂ fun u hu ↦ (hΔ_r u hu).2,
    hp₁_comp.trans (hcomp_eq r₁).symm, hp₂_comp.trans (hcomp_eq r₂).symm⟩

end SubcaseB

/-! ### Main theorem and concrete witness examples -/

section MainTheorem

/-- **Pakovich–Shparlinski unimodular level-curve dichotomy** (Pakovich–Shparlinski 2020,
*Proc. Amer. Math. Soc.* 148(5)): for any two complex rational functions
`p₁, p₂ : RatFunc ℂ`, either the intersection of their unimodular level curves
`{z : ℂ | ‖p₁(z)‖ = 1 ∧ ‖p₂(z)‖ = 1}` has cardinality at most `(deg p₁ + deg p₂)²`, or `p₁` and
`p₂` admit a common right composition factor `q` with finite Blaschke quotient left factors
`b₁, b₂`. -/
theorem pakovichShparlinski_unimodular_inter (p₁ p₂ : RatFunc ℂ) :
    ({z : ℂ | ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc p₂ z‖ = 1}.encard ≤
      ((RatFunc.ratDegree p₁ + RatFunc.ratDegree p₂) ^ 2 : ℕ)) ∨
    ∃ (b₁ b₂ q : RatFunc ℂ),
      IsBlaschkeQuotientRatFunc b₁ ∧ IsBlaschkeQuotientRatFunc b₂ ∧
      p₁ = RatFunc.ratComp b₁ q ∧ p₂ = RatFunc.ratComp b₂ q := by
  by_cases hp₁ : RatFunc.ratDegree p₁ = 0
  · obtain ⟨c, rfl⟩ := (RatFunc.ratDegree_eq_zero_iff p₁).mp hp₁
    by_cases hc : ‖c‖ = 1
    · exact Or.inr ⟨RatFunc.C c, RatFunc.X, p₂, isBlaschkeQuotientRatFunc_C hc,
        isBlaschkeQuotientRatFunc_X, by simp, by simp⟩
    · left
      have hempty : {z : ℂ | ‖ValueDistribution.evalRatFunc (RatFunc.C c) z‖ = 1 ∧
          ‖ValueDistribution.evalRatFunc p₂ z‖ = 1} = ∅ := by
        ext z; simp [ValueDistribution.evalRatFunc_C, hc]
      rw [hempty, Set.encard_empty]; exact bot_le
  · by_cases hp₂ : RatFunc.ratDegree p₂ = 0
    · obtain ⟨c, rfl⟩ := (RatFunc.ratDegree_eq_zero_iff p₂).mp hp₂
      by_cases hc : ‖c‖ = 1
      · exact Or.inr ⟨RatFunc.X, RatFunc.C c, p₁, isBlaschkeQuotientRatFunc_X,
          isBlaschkeQuotientRatFunc_C hc, by simp, by simp⟩
      · left
        have hempty : {z : ℂ | ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
            ‖ValueDistribution.evalRatFunc (RatFunc.C c) z‖ = 1} = ∅ := by
          ext z; simp [ValueDistribution.evalRatFunc_C, hc]
        rw [hempty, Set.encard_empty]; exact bot_le
    · classical
      let _ : GCDMonoid (MvPolynomial (Fin 2) ℂ) :=
        UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) ℂ)
      set G : MvPolynomial (Fin 2) ℂ := gcd (unimodularBivPoly p₁) (unimodularBivPoly p₂)
      obtain ⟨F₁', hF₁⟩ := gcd_dvd_left (unimodularBivPoly p₁) (unimodularBivPoly p₂)
      obtain ⟨F₂', hF₂⟩ := gcd_dvd_right (unimodularBivPoly p₁) (unimodularBivPoly p₂)
      change unimodularBivPoly p₁ = G * F₁' at hF₁
      change unimodularBivPoly p₂ = G * F₂' at hF₂
      have hG0 : G ≠ 0 := fun h0 ↦ unimodularBivPoly_ne_zero hp₁ (by rw [hF₁, h0, zero_mul])
      have hrel : IsRelPrime F₁' F₂' := by
        intro d hd₁ hd₂
        have hdvd1 : G * d ∣ unimodularBivPoly p₁ := by
          obtain ⟨u, rfl⟩ := hd₁; exact ⟨u, by rw [hF₁]; ring⟩
        have hdvd2 : G * d ∣ unimodularBivPoly p₂ := by
          obtain ⟨u, rfl⟩ := hd₂; exact ⟨u, by rw [hF₂]; ring⟩
        obtain ⟨u, hu⟩ := dvd_gcd hdvd1 hdvd2
        have hdu : d * u = 1 := mul_left_cancel₀ hG0 (by
          calc G * (d * u) = G * d * u := (mul_assoc _ _ _).symm
            _ = G := hu.symm
            _ = G * 1 := (mul_one G).symm)
        exact isUnit_iff_exists_inv.mpr ⟨u, hdu⟩
      have hG_herm : Associated (hermitianInvolution G) G := by
        have hd1 : hermitianInvolution G ∣ unimodularBivPoly p₁ := by
          rw [← hermitianInvolution_unimodularBivPoly p₁]
          refine ⟨hermitianInvolution F₁', ?_⟩
          have h := congrArg hermitianInvolution hF₁; rwa [hermitianInvolution_mul] at h
        have hd2 : hermitianInvolution G ∣ unimodularBivPoly p₂ := by
          rw [← hermitianInvolution_unimodularBivPoly p₂]
          refine ⟨hermitianInvolution F₂', ?_⟩
          have h := congrArg hermitianInvolution hF₂; rwa [hermitianInvolution_mul] at h
        have h1 : hermitianInvolution G ∣ G := dvd_gcd hd1 hd2
        have h2 : G ∣ hermitianInvolution G := by
          obtain ⟨u, hu⟩ := h1
          refine ⟨hermitianInvolution u, ?_⟩
          have h := congrArg hermitianInvolution hu
          rwa [hermitianInvolution_mul, hermitianInvolution_involutive] at h
        exact associated_of_dvd_dvd h1 h2
      by_cases hreg_ex : ∃ (H : MvPolynomial (Fin 2) ℂ) (z₀ : ℂ),
          Irreducible H ∧ H ∣ G ∧ Associated (hermitianInvolution H) H ∧
          MvPolynomial.eval ![z₀, conj z₀] H = 0 ∧
          MvPolynomial.eval ![z₀, conj z₀] (MvPolynomial.pderiv 1 H) ≠ 0
      · right
        obtain ⟨H, z₀, hHirr, hHG, hHherm, hHz₀, hHpz₀⟩ := hreg_ex
        obtain ⟨lam, P, hlam0, hPeq⟩ :=
          exists_realPoly_of_associated_hermitian hHirr.ne_zero hHherm
        have hz₀P : z₀ ∈ realPolyZeroLocus P := by
          rw [mem_realPolyZeroLocus]
          have h := eval_complexifyRealPoly P z₀
          rw [hPeq, MvPolynomial.eval_mul, MvPolynomial.eval_C, hHz₀, mul_zero] at h
          exact Complex.ofReal_eq_zero.mp h.symm
        have hregP : IsRegularPointOfRealPoly P z₀ := by
          rw [← eval_pderiv_one_complexifyRealPoly_ne_zero_iff hz₀P, hPeq, Derivation.leibniz]
          simp [mul_ne_zero hlam0 hHpz₀]
        have hΓ_sub : ∀ z ∈ realPolyZeroLocus P,
            ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
              ‖ValueDistribution.evalRatFunc p₂ z‖ = 1 := by
          intro z hzP
          have hHz : MvPolynomial.eval ![z, conj z] H = 0 := by
            have h := eval_complexifyRealPoly P z
            rw [hPeq, MvPolynomial.eval_mul, MvPolynomial.eval_C, hzP, Complex.ofReal_zero] at h
            exact (mul_eq_zero.mp h).resolve_left hlam0
          obtain ⟨u, hu⟩ := hHG
          have hGz : MvPolynomial.eval ![z, conj z] G = 0 := by
            rw [hu, MvPolynomial.eval_mul, hHz, zero_mul]
          rw [norm_evalRatFunc_eq_one_iff_eval_unimodularBivPoly,
            norm_evalRatFunc_eq_one_iff_eval_unimodularBivPoly, hF₁, hF₂,
            MvPolynomial.eval_mul, MvPolynomial.eval_mul, hGz, zero_mul, zero_mul]
          exact ⟨rfl, rfl⟩
        exact exists_blaschke_factorization_of_infinite_inter hp₁
          (infinite_realPolyZeroLocus_of_isRegularPointOfRealPoly hregP) hΓ_sub
      · left
        push Not at hreg_ex
        exact encard_bound_of_no_regular_hermitian hp₁ hp₂ G F₁' F₂' hF₁ hF₂ hrel hG_herm
          fun H hHirr hHG hHherm z hz ↦ hreg_ex H z hHirr hHG hHherm hz

/-- Concrete witness for the finite-intersection branch of `pakovichShparlinski_unimodular_inter`:
`z ↦ z` and `z ↦ 2 * z` have disjoint unimodular level curves. -/
theorem unimodular_inter_X_two_mul_X_eq_empty :
    {z : ℂ | ‖ValueDistribution.evalRatFunc RatFunc.X z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc (RatFunc.C 2 * RatFunc.X) z‖ = 1} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have hmul : ValueDistribution.evalRatFunc (RatFunc.C 2 * RatFunc.X) z = 2 * z := by
    have hnum : (RatFunc.C (2 : ℂ) * RatFunc.X) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C 2 * Polynomial.X) := by
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hnum, ValueDistribution.evalRatFunc_algebraMap]
    simp
  rw [ValueDistribution.evalRatFunc_X] at h1
  rw [hmul, norm_mul, h1, mul_one] at h2
  norm_num at h2

/-- Concrete witness for the Blaschke-quotient branch of `pakovichShparlinski_unimodular_inter`:
`p₁ = X ^ 2` and `p₂ = X ^ 3` share the infinite unit circle as their unimodular level curve and
factor through `q = X` via Blaschke quotients `X ^ 2` and `X ^ 3`. -/
theorem unimodular_inter_pow_two_pow_three :
    {z : ℂ | ‖ValueDistribution.evalRatFunc (RatFunc.X ^ 2) z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc (RatFunc.X ^ 3) z‖ = 1} = Metric.sphere (0 : ℂ) 1 ∧
    IsBlaschkeQuotientRatFunc (RatFunc.X ^ 2) ∧
    IsBlaschkeQuotientRatFunc (RatFunc.X ^ 3) ∧
    (RatFunc.X : RatFunc ℂ) ^ 2 = RatFunc.ratComp ((RatFunc.X : RatFunc ℂ) ^ 2) RatFunc.X ∧
    (RatFunc.X : RatFunc ℂ) ^ 3 = RatFunc.ratComp ((RatFunc.X : RatFunc ℂ) ^ 3) RatFunc.X := by
  have heval_pow : ∀ (n : ℕ) (z : ℂ), ValueDistribution.evalRatFunc (RatFunc.X ^ n) z = z ^ n := by
    intro n z
    have h : (RatFunc.X : RatFunc ℂ) ^ n =
        algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X : ℂ[X]) ^ n) := by
      rw [map_pow, RatFunc.algebraMap_X]
    rw [h, ValueDistribution.evalRatFunc_algebraMap, Polynomial.eval_pow, Polynomial.eval_X]
  have hbl2 : IsBlaschkeQuotientRatFunc (RatFunc.X ^ 2) := by
    rw [sq]; exact isBlaschkeQuotientRatFunc_mul isBlaschkeQuotientRatFunc_X
      isBlaschkeQuotientRatFunc_X
  have hbl3 : IsBlaschkeQuotientRatFunc (RatFunc.X ^ 3) := by
    rw [pow_succ]; exact isBlaschkeQuotientRatFunc_mul hbl2 isBlaschkeQuotientRatFunc_X
  refine ⟨?_, hbl2, hbl3, (RatFunc.ratComp_X_right _).symm, (RatFunc.ratComp_X_right _).symm⟩
  ext z
  simp only [Set.mem_ofPred_eq, heval_pow, norm_pow, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨h2, _⟩
    nlinarith [norm_nonneg z]
  · intro h1; simp [h1]

end MainTheorem

end Complex
