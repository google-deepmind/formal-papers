module

public import PaperLib.NumberTheory.FunctionField.FourierAnalysis
public import PaperLib.NumberTheory.FunctionField.HayesLFunction
public import PaperLib.NumberTheory.FunctionField.StickelbergerSwan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.FunctionField.HayesWeilRH
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dirichlet Approximation, Hayes Möbius Series, and Hayes Fourier Bounds

This module provides reusable function-field analytic number theory infrastructure over an
arbitrary finite field `F`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Dirichlet approximation in `LaurentSeries F`**
   (`PaperLib.LaurentSeries.exists_dirichlet_approx_poly`): for every `ξ : LaurentSeries F` and
   cutoff `Q : ℕ`, linear-algebra dimension counting yields `a, r : F[X]` with `r.Monic`,
   `r.natDegree ≤ Q`, and `ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹` either zero or of
   infinity-degree at most `-(r.natDegree + Q + 1)`.
2. **Polynomial divisor bounds** (`PaperLib.Polynomial.card_monicDivisors_le_two_pow`,
   `PaperLib.Polynomial.card_monicDivisors_filter_irreducible_le`): elementary bounds
   `(monicDivisors f).card ≤ 2 ^ f.natDegree` and
   `((monicDivisors f).filter Irreducible).card ≤ f.natDegree` for every nonzero `f : F[X]`.
3. **Hayes Möbius power series and coefficient bounds** (`PaperLib.Polynomial.hayesMoebiusSeries`,
   `PaperLib.Polynomial.hayesLSeries_mul_hayesMoebiusSeries_eq_one`,
   `PaperLib.Polynomial.norm_sum_moebius_coprime_le`,
   `PaperLib.Polynomial.norm_sum_moebius_mul_hayesCharacter_le`): proves
   `hayesLSeries χ * hayesMoebiusSeries χ = 1`, establishes the trivial-character bound via
   `one_sub_card_mul_hayesLSeries_one`, and proves the nontrivial-character bound
   `‖∑ f ∈ monicPolysOfNatDegree F m, μ(f) χ(f)‖ ≤ 2 ^ (m + ℓ + M.natDegree) * |F| ^ (m / 2)`
   unconditionally under standard Lean axioms from
   `PaperLib.Polynomial.hayesLPoly_eq_prod_and_norm_mem`
   (`PaperLib.NumberTheory.FunctionField.HayesWeilRH`).
4. **Finite-group Fourier analysis on `(MonicModHayes F ℓ M)ˣ`**
   (`PaperLib.Polynomial.hayesUnitFourier`, `PaperLib.Polynomial.hayesUnitFourier_inversion`,
   `PaperLib.Polynomial.hayesUnitFourier_parseval`, `PaperLib.Polynomial.hayesTopShift`,
   `PaperLib.Polynomial.norm_sum_hayesUnitFourier_le_of_topShift`): establishes Fourier inversion
   and Parseval on the Hayes unit group together with the top-coefficient shift subgroup saving of
   factor `|F| ^ (-1 / 2)` for `1 ≤ ℓ`.

## Main definitions

* `PaperLib.Polynomial.hayesMoebiusSeries`
* `PaperLib.Polynomial.hayesUnitFourier`
* `PaperLib.Polynomial.hayesTopShift`

## Main results

* `PaperLib.LaurentSeries.exists_dirichlet_approx_poly`
* `PaperLib.Polynomial.card_monicDivisors_le_two_pow`
* `PaperLib.Polynomial.card_monicDivisors_filter_irreducible_le`
* `PaperLib.Polynomial.hayesMoebiusSeries_def`, `PaperLib.Polynomial.coeff_hayesMoebiusSeries`,
  `PaperLib.Polynomial.hayesLSeries_mul_hayesMoebiusSeries_eq_one`
* `PaperLib.Polynomial.norm_sum_moebius_coprime_le`
* `PaperLib.Polynomial.norm_sum_moebius_mul_hayesCharacter_le`
* `PaperLib.Polynomial.hayesUnitFourier_def`,
  `PaperLib.Polynomial.sum_hayesCharactersFinset_units_mul_conj`,
  `PaperLib.Polynomial.hayesUnitFourier_inversion`,
  `PaperLib.Polynomial.hayesUnitFourier_parseval`,
  `PaperLib.Polynomial.monicModHayesEquivProd_hayesTopShift_mul`,
  `PaperLib.Polynomial.norm_sum_hayesUnitFourier_le_of_topShift`

## References

* S. Porritt, *A note on exponential-möbius sums over $\mathbb{F}_q[t]$*,
  Finite Fields Appl. 51 (2018), 298–305.
* P.-Y. Bienvenu and T. H. Lê, *Linear and quadratic uniformity of the Möbius function over
  $\mathbb{F}_q[t]$*, Mathematika 65(3) (2019), 505–529.
* G. W. Effinger and D. R. Hayes, *Additive Number Theory of Polynomials over a Finite Field*,
  Oxford Univ. Press, 1991.
* Lior Bary-Soroker, Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
  coefficients*, arXiv:2404.13559 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped LaurentSeries Polynomial PowerSeries

/-! ### 1. Dirichlet Approximation in `LaurentSeries F` -/

section

open LaurentSeries

namespace PaperLib.LaurentSeries

section DirichletApprox

private theorem coeff_sum_monomial {F : Type*} [Semiring F] (N : ℕ) (v : Fin N → F) (k : ℕ) :
    (∑ j : Fin N, Polynomial.monomial j.val (v j)).coeff k =
      if h : k < N then v ⟨k, h⟩ else 0 := by
  classical
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjk
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (fun h ↦ hjk (Fin.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]

/-- **Dirichlet approximation in `LaurentSeries F`**: for every field `F`, every Laurent series
`ξ : LaurentSeries F`, and every degree cutoff `Q : ℕ`, there exist polynomials `a, r : F[X]` with
`r.Monic` and `r.natDegree ≤ Q` such that the approximation error
`β = ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹` is either zero or satisfies
`infDeg β ≤ -((r.natDegree : ℤ) + Q + 1)`. -/
theorem exists_dirichlet_approx_poly {F : Type*} [Field F] (ξ : LaurentSeries F) (Q : ℕ) :
    ∃ (a r : F[X]), r.Monic ∧ r.natDegree ≤ Q ∧
      let β : LaurentSeries F :=
        ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹
      β = 0 ∨ infDeg β ≤ -((r.natDegree : ℤ) + Q + 1) := by
  let polyMap : (Fin (Q + 1) → F) →ₗ[F] F[X] :=
    { toFun := fun v ↦ ∑ j : Fin (Q + 1), Polynomial.monomial j.val (v j)
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, ← Polynomial.smul_monomial, ← Finset.smul_sum] }
  let L : (Fin (Q + 1) → F) →ₗ[F] (Fin Q → F) :=
    { toFun := fun v i ↦ (ξ * polyToLaurentInf F (polyMap v)).coeff ((i.val : ℤ) + 1)
      map_add' := fun v w ↦ by
        ext i; simp only [Pi.add_apply, map_add, mul_add, HahnSeries.coeff_add]
      map_smul' := fun c v ↦ by
        ext i
        have hsm : polyToLaurentInf F (c • polyMap v) =
            HahnSeries.C c * polyToLaurentInf F (polyMap v) := by
          rw [Polynomial.smul_eq_C_mul, map_mul, polyToLaurentInf_C]
        change (ξ * polyToLaurentInf F (polyMap (c • v))).coeff ((i.val : ℤ) + 1) =
          c * (ξ * polyToLaurentInf F (polyMap v)).coeff ((i.val : ℤ) + 1)
        rw [map_smul polyMap, hsm, ← mul_assoc, mul_comm ξ (HahnSeries.C c), mul_assoc,
          HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]
        rfl }
  have hlt : Module.finrank F (Fin Q → F) < Module.finrank F (Fin (Q + 1) → F) := by
    simp
  have hnotinj : ¬ Function.Injective L := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hlt
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨v, hvL, hvne⟩ := hnotinj
  set r₀ : F[X] := polyMap v
  have hr₀_ne : r₀ ≠ 0 := by
    intro hr₀
    apply hvne
    ext j
    have hcj := congrArg (fun p : F[X] ↦ p.coeff j.val) hr₀
    rw [Polynomial.coeff_zero] at hcj
    have hcm := coeff_sum_monomial (Q + 1) v j.val
    rw [dite_eq_left j.isLt] at hcm
    exact hcm.symm.trans hcj
  have hr₀_deg : r₀.natDegree ≤ Q := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hcm := coeff_sum_monomial (Q + 1) v k
    rw [dite_eq_right (by omega)] at hcm
    exact hcm
  set c : F := r₀.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr₀_ne)
  set r : F[X] := Polynomial.C c * r₀
  have hr_monic : r.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr₀_ne)]
  have hr_deg : r.natDegree ≤ Q := by
    simpa [r, Polynomial.natDegree_C_mul hc_ne] using hr₀_deg
  set a : F[X] := infPolyPart F (ξ * polyToLaurentInf F r)
  refine ⟨a, r, hr_monic, hr_deg, ?_⟩
  dsimp only
  set γ : LaurentSeries F := infFracPart F (ξ * polyToLaurentInf F r)
  have hpr_ne : polyToLaurentInf F r ≠ 0 := by
    rw [polyToLaurentInf_eq_toLaurentInf]
    exact fun h ↦ hr_monic.ne_zero (by
      have h0 : algebraMap F[X] (RatFunc F) r = 0 :=
        RatFunc.toLaurentInf_injective F (h.trans (map_zero _).symm)
      exact (IsFractionRing.injective F[X] (RatFunc F)) (h0.trans (map_zero _).symm))
  have hdecomp : ξ * polyToLaurentInf F r - polyToLaurentInf F a = γ := by
    have hsum := toLaurentInf_infPolyPart_add_infFracPart (ξ * polyToLaurentInf F r)
    rw [← polyToLaurentInf_eq_toLaurentInf] at hsum
    change ξ * polyToLaurentInf F r - polyToLaurentInf F a = γ
    rw [← hsum]
    ring
  have hβ_eq : ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹ =
      γ * (polyToLaurentInf F r)⁻¹ := by
    have h1 : (ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹) * polyToLaurentInf F r = γ := by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hpr_ne, mul_one, hdecomp]
    calc ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹
        = (ξ - polyToLaurentInf F a * (polyToLaurentInf F r)⁻¹) * polyToLaurentInf F r *
            (polyToLaurentInf F r)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hpr_ne, mul_one]
      _ = γ * (polyToLaurentInf F r)⁻¹ := by rw [h1]
  rw [hβ_eq]
  by_cases hγ : γ = 0
  · left; rw [hγ, zero_mul]
  · right
    have hγ_coeff : ∀ m < ((Q : ℤ) + 1), γ.coeff m = 0 := by
      intro m hm
      rw [coeff_infFracPart]
      split_ifs with hm1
      · have hidx : (m - 1).toNat < Q := by omega
        have hi : (L v) ⟨(m - 1).toNat, hidx⟩ = 0 := congrFun hvL ⟨(m - 1).toNat, hidx⟩
        have hm_eq : (((m - 1).toNat : ℤ) + 1) = m := by omega
        have hmul : polyToLaurentInf F r = HahnSeries.C c * polyToLaurentInf F r₀ := by
          rw [show r = Polynomial.C c * r₀ from rfl, map_mul, polyToLaurentInf_C]
        rw [hmul, ← mul_assoc, mul_comm ξ (HahnSeries.C c), mul_assoc, HahnSeries.C_apply,
          HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
        have h0 : (ξ * polyToLaurentInf F r₀).coeff m = 0 := by
          rw [← hm_eq]
          exact hi
        rw [h0, mul_zero]
      · rfl
    have hγ_deg : infDeg γ ≤ -((Q : ℤ) + 1) := by
      rw [infDeg_le_iff_forall_coeff_eq_zero hγ]
      intro m hm
      exact hγ_coeff m (by omega)
    have hpr_deg : infDeg (polyToLaurentInf F r) = (r.natDegree : ℤ) := by
      rw [polyToLaurentInf_eq_toLaurentInf, infDeg_toLaurentInf_poly]
    rw [infDeg_mul hγ (inv_ne_zero hpr_ne), infDeg_inv, hpr_deg]
    omega

end DirichletApprox

end PaperLib.LaurentSeries

end

/-! ### 2. Polynomial Divisor Bounds and Hayes Möbius Power Series -/

open Polynomial

namespace PaperLib.Polynomial

section DivisorBounds

private theorem exists_monic_irreducible_pow_split {F : Type*} [Field F] {f : F[X]}
    (hf : f ≠ 0) (hd : 1 ≤ f.natDegree) :
    ∃ (P g : F[X]) (k : ℕ), P.Monic ∧ Irreducible P ∧ 1 ≤ k ∧ g ≠ 0 ∧
      IsCoprime (P ^ k) g ∧ f = P ^ k * g ∧ g.natDegree < f.natDegree := by
  classical
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨P₀, hP₀_irr, hP₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf
  have hP₀_ne : P₀ ≠ 0 := hP₀_irr.ne_zero
  set P : F[X] := C P₀.leadingCoeff⁻¹ * P₀
  have hlc_ne : P₀.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP₀_ne)
  have hP_monic : P.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP₀_ne)]
  have hP_assoc : Associated P₀ P :=
    ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc_ne)).unit, by simp [P, mul_comm]⟩
  have hP_irr : Irreducible P := hP_assoc.irreducible hP₀_irr
  have hP_dvd : P ∣ f := hP_assoc.dvd_iff_dvd_left.mp hP₀_dvd
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hP_monic.ne_zero, hdeg0]; rfl))
  have hbd : ∀ m : ℕ, P ^ m ∣ f → m ≤ f.natDegree := fun m hm ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hm hf
    rw [natDegree_pow] at hle
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * P.natDegree := Nat.mul_le_mul_left m hP_deg
      _ ≤ f.natDegree := hle
  let S : Finset ℕ := (Finset.range (f.natDegree + 1)).filter fun m ↦ P ^ m ∣ f
  have h1S : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa using hP_dvd⟩
  set k : ℕ := S.max' ⟨1, h1S⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  have hk1 : 1 ≤ k := Finset.le_max' S 1 h1S
  have hk_dvd : P ^ k ∣ f := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ¬ P ^ (k + 1) ∣ f := fun hsucc ↦ by
    have hmem : k + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hbd (k + 1) hsucc), hsucc⟩
    have hle := Finset.le_max' S (k + 1) hmem
    omega
  obtain ⟨g, hfg⟩ := hk_dvd
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf (by rw [hfg, hg0, mul_zero])
  have hP_ndvd_g : ¬ P ∣ g := fun hPg ↦ by
    obtain ⟨g', rfl⟩ := hPg
    apply hk_max
    refine ⟨g', ?_⟩
    rw [hfg, pow_succ]; ring
  have hcop_P : IsCoprime P g :=
    (hP_irr.coprime_iff_not_dvd).mpr hP_ndvd_g
  have hcop : IsCoprime (P ^ k) g := hcop_P.pow_left
  have hdeg_eq : f.natDegree = k * P.natDegree + g.natDegree := by
    rw [hfg, natDegree_mul (pow_ne_zero k hP_monic.ne_zero) hg_ne, natDegree_pow]
  have hkp_pos : 1 ≤ k * P.natDegree := Nat.mul_pos (by omega) (by omega)
  exact ⟨P, g, k, hP_monic, hP_irr, hk1, hg_ne, hcop, hfg, by omega⟩

/-- For every nonzero polynomial `f : F[X]` over a field `F`, the number of monic divisors of `f`
is at most `2 ^ f.natDegree`. -/
theorem card_monicDivisors_le_two_pow {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (monicDivisors f).card ≤ 2 ^ f.natDegree := by
  suffices h : ∀ d : ℕ, ∀ g : F[X], g ≠ 0 → g.natDegree ≤ d →
      (monicDivisors g).card ≤ 2 ^ g.natDegree from h f.natDegree f hf le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g hg hgd
    by_cases hdeg0 : g.natDegree = 0
    · have hu : IsUnit g := isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hg, hdeg0]; rfl)
      rw [monicDivisors_of_isUnit hu, Finset.card_singleton, hdeg0, pow_zero]
    · obtain ⟨P, h, k, hPm, hPi, hk1, hhne, hcop, rfl, hlt⟩ :=
        exists_monic_irreducible_pow_split hg (by omega)
      have hP_deg : 1 ≤ P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        exact hPi.not_isUnit (isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hPm.ne_zero, hd0]; rfl))
      have hih : (monicDivisors h).card ≤ 2 ^ h.natDegree :=
        ih h.natDegree (lt_of_lt_of_le hlt hgd) h hhne le_rfl
      have hcnt : (monicDivisors (P ^ k * h)).card = (k + 1) * (monicDivisors h).card := by
        rw [← polyDivisorCount_def, polyDivisorCount_mul_of_isCoprime hcop,
          polyDivisorCount_prime_pow hPi k, polyDivisorCount_def]
      have hk_le : k + 1 ≤ 2 ^ k := by
        clear * -
        induction k with
        | zero => norm_num
        | succ m ihm =>
          rw [pow_succ]; omega
      have hdeg_mul : (P ^ k * h).natDegree = k * P.natDegree + h.natDegree := by
        rw [natDegree_mul (pow_ne_zero k hPm.ne_zero) hhne, natDegree_pow]
      rw [hcnt, hdeg_mul, pow_add]
      refine Nat.mul_le_mul ?_ hih
      exact hk_le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right k hP_deg))

/-- For every nonzero polynomial `f : F[X]` over a field `F`, the number of distinct monic
irreducible divisors of `f` is at most `f.natDegree`. -/
theorem card_monicDivisors_filter_irreducible_le {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    ((monicDivisors f).filter Irreducible).card ≤ f.natDegree := by
  classical
  suffices h : ∀ d : ℕ, ∀ g : F[X], g ≠ 0 → g.natDegree ≤ d →
      ((monicDivisors g).filter Irreducible).card ≤ g.natDegree by
    convert h f.natDegree f hf le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g hg hgd
    by_cases hdeg0 : g.natDegree = 0
    · have hu : IsUnit g := isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hg, hdeg0]; rfl)
      rw [monicDivisors_of_isUnit hu, hdeg0]
      have hemp : ({1} : Finset F[X]).filter Irreducible = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl h1; exact h1.not_isUnit isUnit_one
      rw [hemp, Finset.card_empty]
    · obtain ⟨P, h, k, hPm, hPi, hk1, hhne, _, rfl, hlt⟩ :=
        exists_monic_irreducible_pow_split hg (by omega)
      have hP_deg : 1 ≤ P.natDegree := by
        by_contra h0
        have hd0 : P.natDegree = 0 := by omega
        exact hPi.not_isUnit (isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hPm.ne_zero, hd0]; rfl))
      have hih := ih h.natDegree (lt_of_lt_of_le hlt hgd) h hhne le_rfl
      have hsub : (monicDivisors (P ^ k * h)).filter Irreducible ⊆
          insert P ((monicDivisors h).filter Irreducible) := by
        intro Q hQ
        rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hg] at hQ
        obtain ⟨⟨hQm, hQdvd⟩, hQirr⟩ := hQ
        rw [Finset.mem_insert, Finset.mem_filter, mem_monicDivisors_of_ne_zero hhne]
        rcases hQirr.prime.dvd_or_dvd hQdvd with hQP | hQh
        · left
          have hQP1 : Q ∣ P := hQirr.prime.dvd_of_dvd_pow hQP
          obtain ⟨u, hu⟩ := hQP1
          have hu_unit : IsUnit u := (hPi.isUnit_or_isUnit hu).resolve_left hQirr.not_isUnit
          have hlc := congrArg leadingCoeff hu
          rw [leadingCoeff_mul, hQm.leadingCoeff, one_mul, hPm.leadingCoeff] at hlc
          have hu_eq : u = 1 := by
            have hu_deg : u.natDegree = 0 := natDegree_eq_zero_of_isUnit hu_unit
            rw [eq_C_of_natDegree_eq_zero hu_deg]
            have hlc' : u.coeff 0 = 1 := by
              rw [← hu_deg]; exact hlc.symm
            rw [hlc', C_1]
          rw [hu_eq, mul_one] at hu
          exact hu.symm
        · right; exact ⟨⟨hQm, hQh⟩, hQirr⟩
      have hdeg_mul : (P ^ k * h).natDegree = k * P.natDegree + h.natDegree := by
        rw [natDegree_mul (pow_ne_zero k hPm.ne_zero) hhne, natDegree_pow]
      calc ((monicDivisors (P ^ k * h)).filter Irreducible).card
          ≤ (insert P ((monicDivisors h).filter Irreducible)).card := Finset.card_le_card hsub
        _ ≤ ((monicDivisors h).filter Irreducible).card + 1 := Finset.card_insert_le _ _
        _ ≤ h.natDegree + 1 := Nat.add_le_add_right hih 1
        _ ≤ k * P.natDegree + h.natDegree := by
            have : 1 ≤ k * P.natDegree := Nat.mul_pos (by omega) hP_deg
            omega
        _ = (P ^ k * h).natDegree := hdeg_mul.symm

end DivisorBounds

section PowerSeriesInvBounds

private theorem norm_coeff_inv_prod_one_sub_C_mul_X_le :
    ∀ {d : ℕ} {γ : Fin d → ℂ} {B : ℝ}, 0 ≤ B → (∀ i, ‖γ i‖ ≤ B) →
      ∀ {M : ℂ⟦X⟧},
        ((∏ i : Fin d, (1 - Polynomial.C (γ i) * Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) * M = 1 →
        ∀ m : ℕ, ‖PowerSeries.coeff m M‖ ≤ (Nat.choose (m + d) d : ℝ) * B ^ m
  | 0, _, B, hB, _, M, hM, m => by
    simp only [Fin.prod_univ_zero, Polynomial.coe_one, one_mul] at hM
    subst hM
    rw [PowerSeries.coeff_one, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    split_ifs with hm
    · subst hm; simp
    · simp [pow_nonneg hB]
  | d + 1, γ, B, hB, hγ, M, hM, m => by
    set L0 : ℂ⟦X⟧ := ((1 - Polynomial.C (γ 0) * Polynomial.X : ℂ[X]) : ℂ⟦X⟧)
    set M' : ℂ⟦X⟧ := L0 * M
    have hM' :
        ((∏ i : Fin d, (1 - Polynomial.C (γ i.succ) * Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) * M' = 1 := by
      have hsplit :
          ((∏ i : Fin (d + 1), (1 - Polynomial.C (γ i) * Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) =
            L0 * ((∏ i : Fin d, (1 - Polynomial.C (γ i.succ) * Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) := by
        rw [Fin.prod_univ_succ, Polynomial.coe_mul]
      rw [hsplit, mul_assoc] at hM
      rw [← mul_assoc, mul_comm _ L0, mul_assoc]
      exact hM
    have ih_d := norm_coeff_inv_prod_one_sub_C_mul_X_le hB (fun i ↦ hγ i.succ) hM'
    have hL0 : L0 = 1 - PowerSeries.C (γ 0) * PowerSeries.X := by
      simp [L0]
    have hrec : ∀ k : ℕ,
        ‖PowerSeries.coeff k M‖ ≤ (Nat.choose (k + (d + 1)) (d + 1) : ℝ) * B ^ k := by
      intro k
      induction k with
      | zero =>
        have h0 : PowerSeries.coeff 0 M' = PowerSeries.coeff 0 M := by
          change PowerSeries.coeff 0 (L0 * M) = PowerSeries.coeff 0 M
          rw [hL0, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
        rw [← h0, pow_zero, mul_one, zero_add, Nat.choose_self, Nat.cast_one]
        simpa using ih_d 0
      | succ k ihk =>
        have hk : PowerSeries.coeff (k + 1) M' =
            PowerSeries.coeff (k + 1) M - γ 0 * PowerSeries.coeff k M := by
          change PowerSeries.coeff (k + 1) (L0 * M) = _
          rw [hL0, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul]
        have hstep : PowerSeries.coeff (k + 1) M =
            PowerSeries.coeff (k + 1) M' + γ 0 * PowerSeries.coeff k M := by
          linear_combination -hk
        calc ‖PowerSeries.coeff (k + 1) M‖
            = ‖PowerSeries.coeff (k + 1) M' + γ 0 * PowerSeries.coeff k M‖ := by rw [hstep]
          _ ≤ ‖PowerSeries.coeff (k + 1) M'‖ + ‖γ 0 * PowerSeries.coeff k M‖ := norm_add_le _ _
          _ = ‖PowerSeries.coeff (k + 1) M'‖ + ‖γ 0‖ * ‖PowerSeries.coeff k M‖ := by rw [norm_mul]
          _ ≤ (Nat.choose (k + 1 + d) d : ℝ) * B ^ (k + 1) +
                B * ((Nat.choose (k + (d + 1)) (d + 1) : ℝ) * B ^ k) := by
              gcongr
              · exact ih_d (k + 1)
              · exact hγ 0
          _ = ((Nat.choose (k + d + 1) d + Nat.choose (k + d + 1) (d + 1) : ℕ) : ℝ) *
                B ^ (k + 1) := by
              have h1 : k + 1 + d = k + d + 1 := by omega
              have h2 : k + (d + 1) = k + d + 1 := by omega
              rw [h1, h2, pow_succ']
              push_cast
              ring
          _ = (Nat.choose (k + 1 + (d + 1)) (d + 1) : ℝ) * B ^ (k + 1) := by
              congr 1
              have h3 : k + 1 + (d + 1) = (k + d + 1) + 1 := by omega
              rw [h3]
              exact_mod_cast (Nat.choose_succ_succ (k + d + 1) d).symm
    exact hrec m

private theorem norm_coeff_inv_prod_one_sub_X_pow_le {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ s, 1 ≤ e i) :
    ∀ {A : ℂ⟦X⟧},
      (∏ i ∈ s, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ e i)) * A = 1 →
      ∀ m : ℕ, ‖PowerSeries.coeff m A‖ ≤ (Nat.choose (m + s.card) s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro A hA m
    rw [Finset.prod_empty, one_mul] at hA
    subst hA
    rw [Finset.card_empty, add_zero, Nat.choose_zero_right, Nat.cast_one, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    intro A hA m
    have he_a : 1 ≤ e a := he a (Finset.mem_insert_self a s)
    have he_s : ∀ i ∈ s, 1 ≤ e i := fun i hi ↦ he i (Finset.mem_insert_of_mem hi)
    set A' : ℂ⟦X⟧ := (1 - (PowerSeries.X : ℂ⟦X⟧) ^ e a) * A
    have hA' : (∏ i ∈ s, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ e i)) * A' = 1 := by
      rw [Finset.prod_insert ha, mul_assoc] at hA
      rw [← mul_assoc, mul_comm _ (1 - (PowerSeries.X : ℂ⟦X⟧) ^ e a), mul_assoc]
      exact hA
    have ih_s := ih he_s hA'
    have hrec : ∀ k : ℕ,
        ‖PowerSeries.coeff k A‖ ≤ (Nat.choose (k + (s.card + 1)) (s.card + 1) : ℝ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        have hk_eq : PowerSeries.coeff k A' =
            PowerSeries.coeff k A -
              if e a ≤ k then PowerSeries.coeff (k - e a) A else 0 := by
          change PowerSeries.coeff k ((1 - (PowerSeries.X : ℂ⟦X⟧) ^ e a) * A) = _
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
        by_cases hle : e a ≤ k
        · rw [ite_eq_left hle] at hk_eq
          have hstep : PowerSeries.coeff k A =
              PowerSeries.coeff k A' + PowerSeries.coeff (k - e a) A := by
            linear_combination -hk_eq
          have hlt : k - e a < k := by omega
          have hprev := ihk (k - e a) hlt
          have hmono : Nat.choose (k - e a + (s.card + 1)) (s.card + 1) ≤
              Nat.choose (k - 1 + (s.card + 1)) (s.card + 1) :=
            Nat.choose_le_choose _ (by omega)
          calc ‖PowerSeries.coeff k A‖
              = ‖PowerSeries.coeff k A' + PowerSeries.coeff (k - e a) A‖ := by rw [hstep]
            _ ≤ ‖PowerSeries.coeff k A'‖ + ‖PowerSeries.coeff (k - e a) A‖ := norm_add_le _ _
            _ ≤ (Nat.choose (k + s.card) s.card : ℝ) +
                  (Nat.choose (k - 1 + (s.card + 1)) (s.card + 1) : ℝ) := by
                gcongr
                · exact ih_s k
                · exact hprev.trans (by exact_mod_cast hmono)
            _ = ((Nat.choose (k + s.card) s.card +
                  Nat.choose (k + s.card) (s.card + 1) : ℕ) : ℝ) := by
                push_cast
                rw [show k - 1 + (s.card + 1) = k + s.card by omega]
            _ = (Nat.choose (k + (s.card + 1)) (s.card + 1) : ℝ) := by
                rw [show k + (s.card + 1) = (k + s.card) + 1 by omega, Nat.choose_succ_succ]
        · rw [ite_eq_right hle, sub_zero] at hk_eq
          rw [← hk_eq]
          have hmono : Nat.choose (k + s.card) s.card ≤
              Nat.choose (k + (s.card + 1)) (s.card + 1) := by
            rw [show k + (s.card + 1) = (k + s.card) + 1 by omega, Nat.choose_succ_succ]
            omega
          exact (ih_s k).trans (by exact_mod_cast hmono)
    rw [Finset.card_insert_of_notMem ha]
    exact hrec m

private theorem choose_le_two_pow (a b : ℕ) : Nat.choose a b ≤ 2 ^ a := by
  by_cases h : b ≤ a
  · calc Nat.choose a b
        ≤ ∑ i ∈ Finset.range (a + 1), Nat.choose a i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ a := Nat.sum_range_choose a
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

end PowerSeriesInvBounds

section HayesMoebiusSeries

/-- Formal Möbius-twisted $L$-series attached to a Hayes character `χ : HayesCharacter F ℂ ℓ M`:
its `n`-th coefficient is `∑ f ∈ monicPolysOfNatDegree F n, μ(f) * χ.evalPoly f`. -/
noncomputable def hayesMoebiusSeries {F : Type*} [Field F] [Finite F] {ℓ : ℕ} {M : F[X]}
    (χ : HayesCharacter F ℂ ℓ M) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ f ∈ monicPolysOfNatDegree F n,
      (UniqueFactorizationMonoid.moebius f : ℂ) * χ.evalPoly f

/-- Definitional unfolding of `Polynomial.hayesMoebiusSeries`. -/
theorem hayesMoebiusSeries_def {F : Type*} [Field F] [Finite F] {ℓ : ℕ} {M : F[X]}
    (χ : HayesCharacter F ℂ ℓ M) :
    hayesMoebiusSeries χ =
      PowerSeries.mk fun n ↦
        ∑ f ∈ monicPolysOfNatDegree F n,
          (UniqueFactorizationMonoid.moebius f : ℂ) * χ.evalPoly f := by
  unfold hayesMoebiusSeries; rfl

/-- Coefficient formula for `Polynomial.hayesMoebiusSeries`. -/
@[simp, grind =]
theorem coeff_hayesMoebiusSeries {F : Type*} [Field F] [Finite F] {ℓ : ℕ} {M : F[X]}
    (χ : HayesCharacter F ℂ ℓ M) (n : ℕ) :
    PowerSeries.coeff n (hayesMoebiusSeries χ) =
      ∑ f ∈ monicPolysOfNatDegree F n,
        (UniqueFactorizationMonoid.moebius f : ℂ) * χ.evalPoly f := by
  rw [hayesMoebiusSeries_def, PowerSeries.coeff_mk]

/-- Fundamental Dirichlet-inverse identity in `ℂ⟦X⟧`: for every Hayes character `χ`,
`hayesLSeries χ * hayesMoebiusSeries χ = 1`. -/
theorem hayesLSeries_mul_hayesMoebiusSeries_eq_one {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F ℂ ℓ M) :
    hayesLSeries χ * hayesMoebiusSeries χ = 1 := by
  classical
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp_rw [coeff_hayesLSeries, coeff_hayesMoebiusSeries]
  have h1 :
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        (∑ f ∈ monicPolysOfNatDegree F p.1, χ.evalPoly f) *
          (∑ g ∈ monicPolysOfNatDegree F p.2,
            (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g) =
      ∑ h ∈ monicPolysOfNatDegree F n,
        χ.evalPoly h * ∑ g ∈ monicDivisors h, (UniqueFactorizationMonoid.moebius g : ℂ) := by
    let S := (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)).sigma fun p ↦
      (monicPolysOfNatDegree F p.1).sigma fun _ ↦ monicPolysOfNatDegree F p.2
    let T := (monicPolysOfNatDegree F n).sigma fun h ↦ monicDivisors h
    have hLHS :
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
          (∑ f ∈ monicPolysOfNatDegree F p.1, χ.evalPoly f) *
            (∑ g ∈ monicPolysOfNatDegree F p.2,
              (UniqueFactorizationMonoid.moebius g : ℂ) * χ.evalPoly g) =
        ∑ x ∈ S, χ.evalPoly x.2.1 * ((UniqueFactorizationMonoid.moebius x.2.2 : ℂ) *
          χ.evalPoly x.2.2) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      simp only [S, Finset.sum_sigma']
    have hRHS :
        ∑ h ∈ monicPolysOfNatDegree F n,
          χ.evalPoly h * ∑ g ∈ monicDivisors h, (UniqueFactorizationMonoid.moebius g : ℂ) =
        ∑ y ∈ T, χ.evalPoly y.1 * (UniqueFactorizationMonoid.moebius y.2 : ℂ) := by
      simp_rw [Finset.mul_sum]
      simp only [T, Finset.sum_sigma']
    rw [hLHS, hRHS]
    refine Finset.sum_bij (s := S) (t := T)
      (fun x _ ↦ ⟨x.2.1 * x.2.2, x.2.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨i, j⟩, f, g⟩ hx
      simp only [S, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        mem_monicPolysOfNatDegree] at hx
      obtain ⟨hij, ⟨hfm, hfd⟩, ⟨hgm, hgd⟩⟩ := hx
      simp only [T, Finset.mem_sigma, mem_monicPolysOfNatDegree]
      have hmulm : (f * g).Monic := hfm.mul hgm
      have hmuld : (f * g).natDegree = n := by
        rw [natDegree_mul hfm.ne_zero hgm.ne_zero, hfd, hgd, hij]
      exact ⟨⟨hmulm, hmuld⟩,
        (mem_monicDivisors_of_ne_zero hmulm.ne_zero).mpr ⟨hgm, dvd_mul_left g f⟩⟩
    · intro ⟨⟨i₁, j₁⟩, f₁, g₁⟩ hx₁ ⟨⟨i₂, j₂⟩, f₂, g₂⟩ hx₂ heq
      simp only [S, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        mem_monicPolysOfNatDegree] at hx₁ hx₂
      have hg_eq : g₁ = g₂ := by simpa using congrArg Sigma.snd heq
      have hmul_eq : f₁ * g₁ = f₂ * g₂ := by simpa using congrArg Sigma.fst heq
      subst hg_eq
      have hf_eq : f₁ = f₂ := mul_right_cancel₀ hx₁.2.2.1.ne_zero hmul_eq
      subst hf_eq
      have hi_eq : i₁ = i₂ := hx₁.2.1.2.symm.trans hx₂.2.1.2
      have hj_eq : j₁ = j₂ := hx₁.2.2.2.symm.trans hx₂.2.2.2
      subst hi_eq; subst hj_eq; rfl
    · intro ⟨h, g⟩ hy
      simp only [T, Finset.mem_sigma, mem_monicPolysOfNatDegree] at hy
      obtain ⟨⟨hhm, hhd⟩, hgmem⟩ := hy
      obtain ⟨hgm, f, hfg⟩ := (mem_monicDivisors_of_ne_zero hhm.ne_zero).mp hgmem
      have hmul : f * g = h := by rw [mul_comm, ← hfg]
      have hfm : f.Monic := by
        have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
          rw [← leadingCoeff_mul, hmul, hhm.leadingCoeff]
        rw [hgm.leadingCoeff, mul_one] at hlc
        exact hlc
      have hdeg : f.natDegree + g.natDegree = n := by
        rw [← natDegree_mul hfm.ne_zero hgm.ne_zero, hmul, hhd]
      refine ⟨⟨(f.natDegree, g.natDegree), f, g⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
          mem_monicPolysOfNatDegree]
        exact ⟨hdeg, ⟨hfm, trivial⟩, ⟨hgm, trivial⟩⟩
      · simp [hmul]
    · intro ⟨⟨i, j⟩, f, g⟩ hx
      simp only [S, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        mem_monicPolysOfNatDegree] at hx
      rw [HayesCharacter.evalPoly_mul_of_monic χ hx.2.1.1 hx.2.2.1]
      ring
  rw [h1]
  have hinner : ∀ h ∈ monicPolysOfNatDegree F n,
      ∑ g ∈ monicDivisors h, (UniqueFactorizationMonoid.moebius g : ℂ) =
        if n = 0 then 1 else 0 := fun h hh ↦ by
    obtain ⟨hhm, hhd⟩ := (mem_monicPolysOfNatDegree n).mp hh
    rw [← Int.cast_sum, sum_monicDivisors_moebius hhm.ne_zero, hhd]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun h hh ↦ by rw [hinner h hh]]
  split_ifs with hn
  · subst hn
    have h0 : monicPolysOfNatDegree F 0 = {1} := by
      ext f; rw [mem_monicPolysOfNatDegree, Finset.mem_singleton]
      exact ⟨fun ⟨hfm, hfd⟩ ↦ eq_one_of_monic_natDegree_zero hfm hfd,
        fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
    rw [h0, Finset.sum_singleton, HayesCharacter.evalPoly_one, mul_one]
  · simp

/-- **Unconditional trivial-character Möbius bound under standard Lean axioms**: for every finite
field `F`, nonzero modulus `M : F[X]`, and degree `m ≥ 1`,
`‖∑ f ∈ monicPolysOfNatDegree F m, μ(f) * (1 : HayesCharacter F ℂ 0 M).evalPoly f‖` is at most
`2 * |F| * 2 ^ (m + M.natDegree)`. -/
theorem norm_sum_moebius_coprime_le {F : Type*} [Field F] [Finite F] {M : F[X]} (hM : M ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖∑ f ∈ monicPolysOfNatDegree F m,
        (UniqueFactorizationMonoid.moebius f : ℂ) *
          (1 : HayesCharacter F ℂ 0 M).evalPoly f‖ ≤
      2 * (Nat.card F : ℝ) * (2 : ℝ) ^ (m + M.natDegree) := by
  classical
  set q : ℝ := (Nat.card F : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by
    change (1 : ℝ) ≤ (Nat.card F : ℝ)
    exact_mod_cast (Finite.one_lt_card (α := F)).le
  set S : Finset F[X] := (monicDivisors M).filter Irreducible
  set P : ℂ⟦X⟧ := ∏ p ∈ S, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ p.natDegree)
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hpd : 1 ≤ p.natDegree := by
      have hp_irr := (Finset.mem_filter.mp hp).2
      have hp_m := ((mem_monicDivisors_of_ne_zero hM).mp (Finset.mem_filter.mp hp).1).1
      by_contra h0
      exact hp_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hp_m.ne_zero, show p.natDegree = 0 by omega]; rfl))
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hPunit : IsUnit P :=
    (PowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hP0]; exact isUnit_one)
  obtain ⟨uP, huP⟩ := hPunit
  set A : ℂ⟦X⟧ := ((uP⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)
  have hPA : P * A = 1 := by rw [← huP]; exact_mod_cast uP.mul_inv
  have hhe : ∀ p ∈ S, 1 ≤ p.natDegree := fun p hp ↦ by
    have hp_irr := (Finset.mem_filter.mp hp).2
    have hp_m := ((mem_monicDivisors_of_ne_zero hM).mp (Finset.mem_filter.mp hp).1).1
    by_contra h0
    exact hp_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hp_m.ne_zero, show p.natDegree = 0 by omega]; rfl))
  have hA_bd : ∀ k : ℕ, ‖PowerSeries.coeff k A‖ ≤ (2 : ℝ) ^ (k + M.natDegree) := fun k ↦ by
    have h1 := norm_coeff_inv_prod_one_sub_X_pow_le S Polynomial.natDegree hhe hPA k
    have hScard : S.card ≤ M.natDegree := card_monicDivisors_filter_irreducible_le hM
    have hch : Nat.choose (k + S.card) S.card ≤ 2 ^ (k + M.natDegree) :=
      (choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact h1.trans (by exact_mod_cast hch)
  have hL1 : (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
      hayesLSeries (1 : HayesCharacter F ℂ 0 M) = P := by
    have h0 := one_sub_card_mul_hayesLSeries_one (F := F) 0 hM
    refine h0.trans ?_
    change ∏ p ∈ M.monicDivisors with Irreducible p, _ = ∏ p ∈ S, _
    congr 1
  have hinv := hayesLSeries_mul_hayesMoebiusSeries_eq_one (1 : HayesCharacter F ℂ 0 M)
  have hM_eq : hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M) =
      (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) * A := by
    have h1 : P * hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M) =
        1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X := by
      calc P * hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M)
          = ((1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
              hayesLSeries (1 : HayesCharacter F ℂ 0 M)) *
              hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M) := by rw [← hL1]
        _ = (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) * 1 := by rw [mul_assoc, hinv]
        _ = 1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X := mul_one _
    calc hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M)
        = (A * P) * hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M) := by
          rw [mul_comm A P, hPA, one_mul]
      _ = A * (P * hayesMoebiusSeries (1 : HayesCharacter F ℂ 0 M)) := mul_assoc _ _ _
      _ = (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) * A := by rw [h1, mul_comm]
  rw [← coeff_hayesMoebiusSeries, hM_eq, sub_mul, one_mul, mul_assoc, map_sub,
    PowerSeries.coeff_C_mul]
  rcases m with _ | m
  · omega
  · rw [PowerSeries.coeff_succ_X_mul]
    calc ‖PowerSeries.coeff (m + 1) A - (Nat.card F : ℂ) * PowerSeries.coeff m A‖
        ≤ ‖PowerSeries.coeff (m + 1) A‖ + ‖(Nat.card F : ℂ) * PowerSeries.coeff m A‖ :=
          norm_sub_le _ _
      _ = ‖PowerSeries.coeff (m + 1) A‖ + q * ‖PowerSeries.coeff m A‖ := by
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ (2 : ℝ) ^ (m + 1 + M.natDegree) + q * (2 : ℝ) ^ (m + M.natDegree) := by
          gcongr
          · exact hA_bd (m + 1)
          · exact hA_bd m
      _ ≤ q * (2 : ℝ) ^ (m + 1 + M.natDegree) + q * (2 : ℝ) ^ (m + 1 + M.natDegree) := by
          have hpow : (2 : ℝ) ^ (m + M.natDegree) ≤ (2 : ℝ) ^ (m + 1 + M.natDegree) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h1 : (2 : ℝ) ^ (m + 1 + M.natDegree) ≤ q * (2 : ℝ) ^ (m + 1 + M.natDegree) :=
            le_mul_of_one_le_left (by positivity) hq1
          have h2 : q * (2 : ℝ) ^ (m + M.natDegree) ≤ q * (2 : ℝ) ^ (m + 1 + M.natDegree) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          linarith
      _ = 2 * q * (2 : ℝ) ^ (m + 1 + M.natDegree) := by ring

universe u

/-- **Nontrivial Hayes character Möbius sum bound** under standard Lean axioms (via the
unconditional Weil–Rhin Riemann Hypothesis `PaperLib.Polynomial.hayesLPoly_eq_prod_and_norm_mem`):
for every nonzero modulus `M : F[X]`, every nontrivial `χ : HayesCharacter F ℂ ℓ M`, and every
`m : ℕ`, `‖∑ f ∈ monicPolysOfNatDegree F m, μ(f) * χ.evalPoly f‖` is at most
`2 ^ (m + ℓ + M.natDegree) * |F| ^ (m / 2)`. -/
theorem norm_sum_moebius_mul_hayesCharacter_le {F : Type u} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) (m : ℕ) :
    ‖∑ f ∈ monicPolysOfNatDegree F m,
        (UniqueFactorizationMonoid.moebius f : ℂ) * χ.evalPoly f‖ ≤
      (2 : ℝ) ^ (m + ℓ + M.natDegree) * (Nat.card F : ℝ) ^ ((m : ℝ) / 2) := by
  obtain ⟨γ, hprod, hnorm⟩ := hayesLPoly_eq_prod_and_norm_mem hM hχ
  set q : ℝ := (Nat.card F : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by
    change (1 : ℝ) ≤ (Nat.card F : ℝ)
    exact_mod_cast (Finite.one_lt_card (α := F)).le
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hγ_le : ∀ i, ‖γ i‖ ≤ Real.sqrt q := fun i ↦ by
    rcases hnorm i with h1 | hsq
    · exact h1.le.trans (Real.one_le_sqrt.mpr hq1)
    · exact hsq.le
  have hmul :
      ((∏ i : Fin (hayesLPoly χ).natDegree, (1 - Polynomial.C (γ i) * Polynomial.X) : ℂ[X]) :
          ℂ⟦X⟧) * hayesMoebiusSeries χ = 1 := by
    rw [← hprod, coe_hayesLPoly_eq_hayesLSeries hM hχ]
    exact hayesLSeries_mul_hayesMoebiusSeries_eq_one χ
  have hbd := norm_coeff_inv_prod_one_sub_C_mul_X_le (Real.sqrt_nonneg q) hγ_le hmul m
  rw [coeff_hayesMoebiusSeries] at hbd
  have hsqrt_pow : Real.sqrt q ^ m = q ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; congr 1; ring
  rw [hsqrt_pow] at hbd
  have hd_le : (hayesLPoly χ).natDegree ≤ ℓ + M.natDegree :=
    (natDegree_hayesLPoly_le hM hχ).trans (Nat.sub_le _ _)
  have hch : Nat.choose (m + (hayesLPoly χ).natDegree) (hayesLPoly χ).natDegree ≤
      2 ^ (m + ℓ + M.natDegree) :=
    (choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact hbd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (Real.rpow_nonneg hq0 _))

end HayesMoebiusSeries

/-! ### 3. Finite-Group Fourier Analysis on `(MonicModHayes F ℓ M)ˣ` -/

section HayesUnitFourier

variable {F : Type*} [Field F] [Finite F]

/-- Discrete Fourier coefficient of `Φ : (MonicModHayes F ℓ M)ˣ → ℂ` at a Hayes character `χ`. -/
noncomputable def hayesUnitFourier {ℓ : ℕ} {M : F[X]} [Fintype (MonicModHayes F ℓ M)ˣ]
    (Φ : (MonicModHayes F ℓ M)ˣ → ℂ) (χ : HayesCharacter F ℂ ℓ M) : ℂ :=
  ∑ u : (MonicModHayes F ℓ M)ˣ,
    Φ u * starRingEnd ℂ (χ (u : MonicModHayes F ℓ M))

omit [Finite F] in
/-- Definitional unfolding of `PaperLib.Polynomial.hayesUnitFourier`. -/
theorem hayesUnitFourier_def {ℓ : ℕ} {M : F[X]} [Fintype (MonicModHayes F ℓ M)ˣ]
    (Φ : (MonicModHayes F ℓ M)ˣ → ℂ) (χ : HayesCharacter F ℂ ℓ M) :
    hayesUnitFourier Φ χ =
      ∑ u : (MonicModHayes F ℓ M)ˣ,
        Φ u * starRingEnd ℂ (χ (u : MonicModHayes F ℓ M)) := by
  unfold hayesUnitFourier; rfl

/-- Unit-level column orthogonality for complex Hayes characters (`M ≠ 0`). -/
theorem sum_hayesCharactersFinset_units_mul_conj {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    (u v : (MonicModHayes F ℓ M)ˣ) [Decidable (u = v)] :
    ∑ χ ∈ hayesCharactersFinset F ℓ M,
        χ (u : MonicModHayes F ℓ M) * starRingEnd ℂ (χ (v : MonicModHayes F ℓ M)) =
      if u = v then (Nat.card F ^ ℓ * polyTotient M : ℂ) else 0 := by
  classical
  obtain ⟨f, hf⟩ := hayesQuotMk_surjective ℓ M (u : MonicModHayes F ℓ M)
  obtain ⟨g, hg⟩ := hayesQuotMk_surjective ℓ M (v : MonicModHayes F ℓ M)
  have hgc : IsCoprime g.val M := (isUnit_hayesQuotMk_iff ℓ hM g).mp (hg.symm ▸ v.isUnit)
  have hsum := HayesCharacter.sum_hayesCharactersFinset_evalPoly_mul_conj
    (F := F) (ℓ := ℓ) hM f.property g.property hgc
  have hrel : hayesRel ℓ M f g ↔ u = v := by
    rw [← hayesQuotMk_eq_iff, hf, hg, Units.ext_iff]
  have hcongr :
      ∑ χ ∈ hayesCharactersFinset F ℓ M,
        χ (u : MonicModHayes F ℓ M) * starRingEnd ℂ (χ (v : MonicModHayes F ℓ M)) =
      ∑ χ ∈ hayesCharactersFinset F ℓ M,
        χ.evalPoly f.val * starRingEnd ℂ (χ.evalPoly g.val) := by
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [HayesCharacter.evalPoly_of_monic χ f.property, HayesCharacter.evalPoly_of_monic χ
        g.property, hf, hg]
  rw [hcongr, hsum]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hrel.mp h1) h2
  · exact absurd (hrel.mpr h2) h1
  · rfl

/-- **Fourier inversion on `(MonicModHayes F ℓ M)ˣ`** (`M ≠ 0`). -/
theorem hayesUnitFourier_inversion {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    [Fintype (MonicModHayes F ℓ M)ˣ]
    (Φ : (MonicModHayes F ℓ M)ˣ → ℂ) (u : (MonicModHayes F ℓ M)ˣ) :
    Φ u = ((Nat.card F ^ ℓ * polyTotient M : ℂ))⁻¹ *
      ∑ χ ∈ hayesCharactersFinset F ℓ M,
        hayesUnitFourier Φ χ * χ (u : MonicModHayes F ℓ M) := by
  classical
  have hH_pos : 0 < Nat.card F ^ ℓ * polyTotient M := by
    rw [← natCard_monicModHayes_units ℓ hM]
    exact Nat.card_pos
  have hH_ne : (Nat.card F ^ ℓ * polyTotient M : ℂ) ≠ 0 := by
    exact_mod_cast hH_pos.ne'
  have hsum :
      ∑ χ ∈ hayesCharactersFinset F ℓ M,
        hayesUnitFourier Φ χ * χ (u : MonicModHayes F ℓ M) =
      (Nat.card F ^ ℓ * polyTotient M : ℂ) * Φ u := by
    simp_rw [hayesUnitFourier_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ v : (MonicModHayes F ℓ M)ˣ,
          ∑ χ ∈ hayesCharactersFinset F ℓ M,
            Φ v * starRingEnd ℂ (χ (v : MonicModHayes F ℓ M)) * χ (u : MonicModHayes F ℓ M)
        = ∑ v : (MonicModHayes F ℓ M)ˣ,
            Φ v * ∑ χ ∈ hayesCharactersFinset F ℓ M,
              χ (u : MonicModHayes F ℓ M) * starRingEnd ℂ (χ (v : MonicModHayes F ℓ M)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = ∑ v : (MonicModHayes F ℓ M)ˣ,
            Φ v * (if u = v then (Nat.card F ^ ℓ * polyTotient M : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun v _ ↦ by
            rw [sum_hayesCharactersFinset_units_mul_conj hM u v]
      _ = (Nat.card F ^ ℓ * polyTotient M : ℂ) * Φ u := by
          rw [Finset.sum_eq_single u]
          · simp [mul_comm]
          · intro v _ hvu; rw [ite_eq_right hvu.symm, mul_zero]
          · exact fun h ↦ absurd (Finset.mem_univ u) h
  rw [hsum, inv_mul_cancel_left₀ hH_ne]

/-- **Parseval identity on `(MonicModHayes F ℓ M)ˣ`** (`M ≠ 0`). -/
theorem hayesUnitFourier_parseval {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    [Fintype (MonicModHayes F ℓ M)ˣ] (Φ : (MonicModHayes F ℓ M)ˣ → ℂ) :
    ∑ χ ∈ hayesCharactersFinset F ℓ M, ‖hayesUnitFourier Φ χ‖ ^ 2 =
      (Nat.card F ^ ℓ * polyTotient M : ℝ) * ∑ u : (MonicModHayes F ℓ M)ˣ, ‖Φ u‖ ^ 2 := by
  classical
  have hC :
      ((∑ χ ∈ hayesCharactersFinset F ℓ M, ‖hayesUnitFourier Φ χ‖ ^ 2 : ℝ) : ℂ) =
      ((Nat.card F ^ ℓ * polyTotient M : ℝ) * ∑ u : (MonicModHayes F ℓ M)ˣ, ‖Φ u‖ ^ 2 : ℝ) := by
    have hnormsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnormsq]
    have hexpand :
        ∑ χ ∈ hayesCharactersFinset F ℓ M,
          hayesUnitFourier Φ χ * starRingEnd ℂ (hayesUnitFourier Φ χ) =
        ∑ u : (MonicModHayes F ℓ M)ˣ, ∑ v : (MonicModHayes F ℓ M)ˣ,
          Φ u * starRingEnd ℂ (Φ v) *
            ∑ χ ∈ hayesCharactersFinset F ℓ M,
              χ (v : MonicModHayes F ℓ M) * starRingEnd ℂ (χ (u : MonicModHayes F ℓ M)) := by
      simp_rw [hayesUnitFourier_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_congr rfl fun χ _ ↦ by ring
    rw [hexpand]
    simp_rw [sum_hayesCharactersFinset_units_mul_conj hM]
    have hdiag :
        ∑ u : (MonicModHayes F ℓ M)ˣ, ∑ v : (MonicModHayes F ℓ M)ˣ,
          Φ u * starRingEnd ℂ (Φ v) *
            (if v = u then (Nat.card F ^ ℓ * polyTotient M : ℂ) else 0) =
        (Nat.card F ^ ℓ * polyTotient M : ℂ) *
          ∑ u : (MonicModHayes F ℓ M)ˣ, Φ u * starRingEnd ℂ (Φ u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · simp [mul_comm]
      · intro v _ hvu; rw [ite_eq_right hvu, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ u) h
    rw [hdiag, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [hnormsq]
    push_cast
    rfl
  exact_mod_cast hC

/-- The top-coefficient shift unit `hayesTopShift ℓ hM t : (MonicModHayes F ℓ M)ˣ` for `1 ≤ ℓ` and
`M ≠ 0`, characterized under `monicModHayesEquivProd ℓ hM` by having first `ℓ - 1` next-to-leading
coefficients equal to `0`, `ℓ`-th next-to-leading coefficient `t`, and residue `1 mod M`. -/
noncomputable def hayesTopShift {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) {M : F[X]} (hM : M ≠ 0) (t : F) :
    (MonicModHayes F ℓ M)ˣ :=
  let c : MonicModHayes F ℓ M :=
    (monicModHayesEquivProd ℓ hM).symm (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t else 0, 1)
  have hc_unit : IsUnit c := by
    obtain ⟨f, hf⟩ := hayesQuotMk_surjective ℓ M c
    rw [← hf, isUnit_hayesQuotMk_iff ℓ hM]
    have hprod : monicModHayesEquivProd ℓ hM (hayesQuotMk ℓ M f) =
        (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t else 0, (1 : F[X] ⧸ Ideal.span {M})) := by
      rw [hf]
      exact (monicModHayesEquivProd ℓ hM).apply_symm_apply _
    rw [monicModHayesEquivProd_apply_mk] at hprod
    have hmod : Ideal.Quotient.mk (Ideal.span {M}) f.val = 1 := congrArg Prod.snd hprod
    have hdvd : M ∣ (f.val - 1) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmod)
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨1, -q, by linear_combination hq⟩
  hc_unit.unit

omit [Finite F] in
/-- Action of `hayesTopShift` on `monicModHayesEquivProd ℓ hM`: multiplying by
`hayesTopShift hℓ hM t` preserves the residue modulo `M` and the first `ℓ - 1` next-to-leading
coefficients, while shifting the `ℓ`-th next-to-leading coefficient by `+ t`. -/
theorem monicModHayesEquivProd_hayesTopShift_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : F[X]} (hM : M ≠ 0)
    (t : F) (x : (MonicModHayes F ℓ M)ˣ) :
    monicModHayesEquivProd ℓ hM
        (((hayesTopShift hℓ hM t * x : (MonicModHayes F ℓ M)ˣ) : MonicModHayes F ℓ M)) =
      (fun j : Fin ℓ ↦
        (monicModHayesEquivProd ℓ hM (x : MonicModHayes F ℓ M)).1 j +
          if j.val + 1 = ℓ then t else 0,
       (monicModHayesEquivProd ℓ hM (x : MonicModHayes F ℓ M)).2) := by
  set c : MonicModHayes F ℓ M := (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)
  have hc_prod : monicModHayesEquivProd ℓ hM c =
      (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t else 0, 1) := by
    change monicModHayesEquivProd ℓ hM
      ((monicModHayesEquivProd ℓ hM).symm (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t else 0, 1)) = _
    exact (monicModHayesEquivProd ℓ hM).apply_symm_apply _
  obtain ⟨k, hk⟩ := hayesQuotMk_surjective ℓ M c
  obtain ⟨f, hf⟩ := hayesQuotMk_surjective ℓ M (x : MonicModHayes F ℓ M)
  have hk_prod : monicModHayesEquivProd ℓ hM (hayesQuotMk ℓ M k) =
      (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t else 0, (1 : F[X] ⧸ Ideal.span {M})) := by
    rw [hk]; exact hc_prod
  rw [monicModHayesEquivProd_apply_mk] at hk_prod
  have hk_ntlc : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
      nextToLeadingCoeff k.val j = if j = ℓ then t else 0 := fun j hj1 hj2 ↦ by
    have h1 := congrFun (congrArg Prod.fst hk_prod) ⟨j - 1, by omega⟩
    simpa [Nat.sub_add_cancel hj1] using h1
  have hk_mod : Ideal.Quotient.mk (Ideal.span {M}) k.val = 1 := congrArg Prod.snd hk_prod
  have hmul_mk : ((hayesTopShift hℓ hM t * x : (MonicModHayes F ℓ M)ˣ) : MonicModHayes F ℓ M) =
      hayesQuotMk ℓ M (k * f) := by
    rw [Units.val_mul, map_mul, hk, hf]
  rw [hmul_mk, monicModHayesEquivProd_apply_mk, ← hf, monicModHayesEquivProd_apply_mk]
  refine Prod.ext ?_ ?_
  · ext j
    change nextToLeadingCoeff (k.val * f.val) (j.val + 1) =
      nextToLeadingCoeff f.val (j.val + 1) + if j.val + 1 = ℓ then t else 0
    rw [nextToLeadingCoeff_mul_of_monic k.property f.property]
    have h0mem : (0, j.val + 1) ∈
        (Finset.HasAntidiagonal.antidiagonal (j.val + 1) : Finset (ℕ × ℕ)) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0 : nextToLeadingCoeff k.val 0 * nextToLeadingCoeff f.val (j.val + 1) =
        nextToLeadingCoeff f.val (j.val + 1) := by
      rw [nextToLeadingCoeff_zero_right k.property, one_mul]
    rw [h0]
    congr 1
    by_cases hj : j.val + 1 = ℓ
    · rw [ite_eq_left hj]
      rw [Finset.sum_eq_single (j.val + 1, 0)]
      · rw [hk_ntlc (j.val + 1) (by omega) (by omega), ite_eq_left hj,
          nextToLeadingCoeff_zero_right f.property, mul_one]
      · intro p hp hne
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1_ne0 : p.1 ≠ 0 := fun h0' ↦ hp.1 (Prod.ext h0' (by omega))
        have hp1_ne : p.1 ≠ ℓ := fun hℓ' ↦ hne (Prod.ext (by omega) (by omega))
        rw [hk_ntlc p.1 (by omega) (by omega), ite_eq_right hp1_ne, zero_mul]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by simp, add_zero _⟩
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1_ne0 : p.1 ≠ 0 := fun h0' ↦ hp.1 (Prod.ext h0' (by omega))
      rw [hk_ntlc p.1 (by omega) (by omega), ite_eq_right (by omega), zero_mul]
  · change Ideal.Quotient.mk (Ideal.span {M}) (k.val * f.val) =
      Ideal.Quotient.mk (Ideal.span {M}) f.val
    rw [map_mul, hk_mod, one_mul]

omit [Finite F] in
private theorem hayesTopShift_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : F[X]} (hM : M ≠ 0) :
    hayesTopShift hℓ hM 0 = 1 := by
  apply Units.ext
  apply (monicModHayesEquivProd ℓ hM).injective
  have h1 : monicModHayesEquivProd ℓ hM (1 : MonicModHayes F ℓ M) = (fun _ ↦ 0, 1) := by
    rw [← hayesQuotMk_mk_one ℓ M monic_one, monicModHayesEquivProd_apply_mk]
    refine Prod.ext ?_ (map_one _)
    ext j; simp [nextToLeadingCoeff_def]
  change monicModHayesEquivProd ℓ hM
    ((monicModHayesEquivProd ℓ hM).symm (fun j : Fin ℓ ↦ if j.val + 1 =
        ℓ then (0 : F) else 0, 1)) = _
  rw [(monicModHayesEquivProd ℓ hM).apply_symm_apply, Units.val_one, h1]
  refine Prod.ext ?_ rfl
  ext j; simp

omit [Finite F] in
private theorem hayesTopShift_add {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : F[X]} (hM : M ≠ 0) (t₁ t₂ : F) :
    hayesTopShift hℓ hM (t₁ + t₂) = hayesTopShift hℓ hM t₁ * hayesTopShift hℓ hM t₂ := by
  apply Units.ext
  apply (monicModHayesEquivProd ℓ hM).injective
  rw [monicModHayesEquivProd_hayesTopShift_mul]
  change monicModHayesEquivProd ℓ hM
    ((monicModHayesEquivProd ℓ hM).symm (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t₁ + t₂ else 0, 1)) =
    (fun j : Fin ℓ ↦
      (monicModHayesEquivProd ℓ hM ((monicModHayesEquivProd ℓ hM).symm
        (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t₂ else 0, 1))).1 j +
        if j.val + 1 = ℓ then t₁ else 0,
     (monicModHayesEquivProd ℓ hM ((monicModHayesEquivProd ℓ hM).symm
        (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t₂ else 0, 1))).2)
  rw [(monicModHayesEquivProd ℓ hM).apply_symm_apply,
    (monicModHayesEquivProd ℓ hM).apply_symm_apply]
  refine Prod.ext ?_ rfl
  ext j; dsimp only; split_ifs <;> ring

omit [Finite F] in
private theorem hayesTopShift_eq_one_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : F[X]} (hM : M ≠ 0) (t : F) :
    hayesTopShift hℓ hM t = 1 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hayesTopShift_zero hℓ hM⟩
  have h1 : monicModHayesEquivProd ℓ hM (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
      monicModHayesEquivProd ℓ hM (1 : MonicModHayes F ℓ M) := by
    have hval := congrArg (fun u : (MonicModHayes F ℓ M)ˣ ↦
      monicModHayesEquivProd ℓ hM (u : MonicModHayes F ℓ M)) h
    simpa only [Units.val_one] using hval
  have h0 : monicModHayesEquivProd ℓ hM (1 : MonicModHayes F ℓ M) = (fun _ ↦ 0, 1) := by
    rw [← hayesQuotMk_mk_one ℓ M monic_one, monicModHayesEquivProd_apply_mk]
    refine Prod.ext ?_ (map_one _)
    ext j; simp [nextToLeadingCoeff_def]
  have hval := congrFun (congrArg Prod.fst h1) ⟨ℓ - 1, by omega⟩
  rw [h0] at hval
  change (monicModHayesEquivProd ℓ hM ((monicModHayesEquivProd ℓ hM).symm
    (fun j : Fin ℓ ↦ if j.val + 1 = ℓ then t else 0, 1))).1 ⟨ℓ - 1, by omega⟩ = 0 at hval
  rw [(monicModHayesEquivProd ℓ hM).apply_symm_apply] at hval
  simpa [Nat.sub_add_cancel hℓ] using hval

/-- **Top-coefficient shift Fourier saving on `(MonicModHayes F ℓ M)ˣ`**: if `1 ≤ ℓ`, `M ≠ 0`,
`c ≠ 0`, and `Φ : (MonicModHayes F ℓ M)ˣ → ℂ` satisfies `‖Φ u‖ = 1` and the equivariance law
`Φ (hayesTopShift hℓ hM t * u) = ffAddChar F (single 1 (t * c)) * Φ u` for all `t : F`, then:
1. `hayesUnitFourier Φ 1 = 0`, and
2. `∑ χ ∈ hayesCharactersFinset F ℓ M, ‖hayesUnitFourier Φ χ‖` is bounded above by
   `Real.sqrt (|F| ^ (ℓ - 1) * polyTotient M) * (|F| ^ ℓ * polyTotient M)`. -/
theorem norm_sum_hayesUnitFourier_le_of_topShift {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : F[X]} (hM : M ≠ 0)
    [Fintype (MonicModHayes F ℓ M)ˣ] {c : F} (hc : c ≠ 0)
    (Φ : (MonicModHayes F ℓ M)ˣ → ℂ) (hΦ_norm : ∀ u, ‖Φ u‖ = 1)
    (hΦ_shift : ∀ (t : F) (u : (MonicModHayes F ℓ M)ˣ),
      Φ (hayesTopShift hℓ hM t * u) =
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) * Φ u) :
    hayesUnitFourier Φ 1 = 0 ∧
      ∑ χ ∈ hayesCharactersFinset F ℓ M, ‖hayesUnitFourier Φ χ‖ ≤
        Real.sqrt ((Nat.card F : ℝ) ^ (ℓ - 1) * (polyTotient M : ℝ)) *
          ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ)) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hchar_eq : ∀ χ : HayesCharacter F ℂ ℓ M, hayesUnitFourier Φ χ ≠ 0 →
      ∀ t : F, χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) := by
    intro χ hne t
    have hshift : hayesUnitFourier Φ χ =
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) *
          starRingEnd ℂ (χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)) *
            hayesUnitFourier Φ χ := by
      rw [hayesUnitFourier_def, Finset.mul_sum]
      calc ∑ u : (MonicModHayes F ℓ M)ˣ, Φ u * starRingEnd ℂ (χ (u : MonicModHayes F ℓ M))
          = ∑ u : (MonicModHayes F ℓ M)ˣ,
              Φ (hayesTopShift hℓ hM t * u) *
                starRingEnd ℂ (χ ((hayesTopShift hℓ hM t * u : (MonicModHayes F ℓ M)ˣ) :
                  MonicModHayes F ℓ M)) :=
            (Fintype.sum_equiv (Equiv.mulLeft (hayesTopShift hℓ hM t)) _ _ fun _ ↦ rfl).symm
        _ = ∑ u : (MonicModHayes F ℓ M)ˣ,
              LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) *
                starRingEnd ℂ (χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)) *
                  (Φ u * starRingEnd ℂ (χ (u : MonicModHayes F ℓ M))) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hΦ_shift, Units.val_mul, map_mul χ, map_mul (starRingEnd ℂ)]; ring
    have h1 : LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) *
        starRingEnd ℂ (χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)) = 1 :=
      mul_right_cancel₀ hne (hshift.symm.trans (one_mul _).symm)
    have hunit_norm : ‖χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)‖ = 1 := by
      obtain ⟨f, hf⟩ := hayesQuotMk_surjective ℓ M (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)
      have hfc : IsCoprime f.val M :=
        (isUnit_hayesQuotMk_iff ℓ hM f).mp (hf.symm ▸ (hayesTopShift hℓ hM t).isUnit)
      rw [← hf, ← HayesCharacter.evalPoly_of_monic χ f.property]
      exact HayesCharacter.norm_evalPoly_of_isCoprime χ hM f.property hfc
    have hmul_conj :
        starRingEnd ℂ (χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)) *
          χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit_norm, one_pow,
        Complex.ofReal_one]
    calc χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)
        = (LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) *
            starRingEnd ℂ (χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M))) *
              χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) := by rw [h1, one_mul]
      _ = LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) := by
          rw [mul_assoc, hmul_conj, mul_one]
  have htriv : hayesUnitFourier Φ 1 = 0 := by
    by_contra hne
    have hall := hchar_eq 1 hne
    have hsum0 := LaurentSeries.sum_ffAddChar_single_one c
    rw [ite_eq_right hc] at hsum0
    have hsum1 : ∑ t : F, LaurentSeries.ffAddChar F (HahnSeries.single 1 (c * t)) =
        (Nat.card F : ℂ) := by
      have h1 : ∀ t : F, LaurentSeries.ffAddChar F (HahnSeries.single 1 (c * t)) = 1 := fun t ↦ by
        rw [mul_comm, ← hall t, MulChar.one_apply_coe]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_one, Nat.card_eq_fintype_card]
    rw [hsum1] at hsum0
    have hpos : (0 : ℕ) < Nat.card F := Nat.card_pos
    exact (Nat.cast_ne_zero.mpr hpos.ne') hsum0
  refine ⟨htriv, ?_⟩
  set S : Finset (HayesCharacter F ℂ ℓ M) :=
    (hayesCharactersFinset F ℓ M).filter fun χ ↦
      ∀ t : F, χ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
        LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c))
  set Kperp : Finset (HayesCharacter F ℂ ℓ M) :=
    (hayesCharactersFinset F ℓ M).filter fun ψ ↦
      ∀ t : F, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) = 1
  have hKperp_card : Kperp.card * Nat.card F = Nat.card F ^ ℓ * polyTotient M := by
    have hLHS :
        ∑ ψ ∈ hayesCharactersFinset F ℓ M,
          ∑ t : F, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
        (Kperp.card : ℂ) * (Nat.card F : ℂ) := by
      have hinner : ∀ ψ ∈ hayesCharactersFinset F ℓ M,
          ∑ t : F, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
            if ψ ∈ Kperp then (Nat.card F : ℂ) else 0 := fun ψ hψ ↦ by
        split_ifs with hmem
        · have hall := (Finset.mem_filter.mp hmem).2
          simp_rw [hall, Finset.sum_const, Finset.card_univ, nsmul_one, Nat.card_eq_fintype_card]
        · have hnot : ¬ ∀ t : F, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) = 1 := fun h ↦
            hmem (Finset.mem_filter.mpr ⟨hψ, h⟩)
          push Not at hnot
          obtain ⟨t₀, ht₀⟩ := hnot
          set sumT : ℂ := ∑ t : F, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M)
          have hmul : ψ (hayesTopShift hℓ hM t₀ : MonicModHayes F ℓ M) * sumT = sumT := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.addLeft t₀) _ _ fun t ↦ ?_
            change _ = ψ (hayesTopShift hℓ hM (t₀ + t) : MonicModHayes F ℓ M)
            rw [hayesTopShift_add, Units.val_mul, map_mul]
          have hz : (ψ (hayesTopShift hℓ hM t₀ : MonicModHayes F ℓ M) - 1) * sumT = 0 := by
            rw [sub_mul, hmul, one_mul, sub_self]
          exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht₀)
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_mem, Finset.inter_eq_right.mpr
        (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
    have hRHS :
        ∑ ψ ∈ hayesCharactersFinset F ℓ M,
          ∑ t : F, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
        (Nat.card F ^ ℓ * polyTotient M : ℂ) := by
      rw [Finset.sum_comm]
      have hinner : ∀ t : F,
          ∑ ψ ∈ hayesCharactersFinset F ℓ M, ψ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
            if t = 0 then (Nat.card F ^ ℓ * polyTotient M : ℂ) else 0 := fun t ↦ by
        have hcol := sum_hayesCharactersFinset_units_mul_conj hM (hayesTopShift hℓ hM t) 1
        simp only [Units.val_one, map_one, mul_one] at hcol
        simp only [hcol, hayesTopShift_eq_one_iff]
      simp_rw [hinner]
      rw [Finset.sum_eq_single (0 : F)]
      · simp
      · intro t _ ht; rw [ite_eq_right ht]
      · exact fun h ↦ absurd (Finset.mem_univ (0 : F)) h
    have hEqC : ((Kperp.card * Nat.card F : ℕ) : ℂ) =
        ((Nat.card F ^ ℓ * polyTotient M : ℕ) : ℂ) := by
      push_cast; exact hLHS.symm.trans hRHS
    exact_mod_cast hEqC
  have hS_le_Kperp : S.card ≤ Kperp.card := by
    by_cases hS : S.Nonempty
    · obtain ⟨χ₀, hχ₀⟩ := hS
      refine Finset.card_le_card_of_injOn (fun χ ↦ χ * χ₀⁻¹) ?_ ?_
      · intro χ hχ
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨mem_hayesCharactersFinset hM _, fun t ↦ ?_⟩
        have hinv : χ₀⁻¹ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) =
            (χ₀ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M))⁻¹ := by
          have h1 : (χ₀ * χ₀⁻¹) (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) = 1 := by
            rw [mul_inv_cancel, MulChar.one_apply_coe]
          rw [MulChar.mul_apply] at h1
          have hne0 : χ₀ (hayesTopShift hℓ hM t : MonicModHayes F ℓ M) ≠ 0 := by
            rw [(Finset.mem_filter.mp hχ₀).2 t]
            intro h0
            have := LaurentSeries.norm_ffAddChar (HahnSeries.single 1 (t * c))
            rw [h0, norm_zero] at this
            exact zero_ne_one this
          exact eq_inv_of_mul_eq_one_right h1
        rw [MulChar.mul_apply, hinv,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hχ)).2 t, (Finset.mem_filter.mp hχ₀).2 t]
        have hne0 : LaurentSeries.ffAddChar F (HahnSeries.single 1 (t * c)) ≠ 0 := fun h0 ↦ by
          have := LaurentSeries.norm_ffAddChar (HahnSeries.single 1 (t * c))
          rw [h0, norm_zero] at this
          exact zero_ne_one this
        exact mul_inv_cancel₀ hne0
      · intro χ₁ _ χ₂ _ heq
        exact mul_right_cancel heq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _
  have hS_card_le : S.card ≤ Nat.card F ^ (ℓ - 1) * polyTotient M := by
    have hmul : S.card * Nat.card F ≤ (Nat.card F ^ (ℓ - 1) * polyTotient M) * Nat.card F := by
      calc S.card * Nat.card F
          ≤ Kperp.card * Nat.card F := Nat.mul_le_mul_right _ hS_le_Kperp
        _ = Nat.card F ^ ℓ * polyTotient M := hKperp_card
        _ = (Nat.card F ^ (ℓ - 1) * polyTotient M) * Nat.card F := by
            rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hℓ]
    exact Nat.le_of_mul_le_mul_right hmul Nat.card_pos
  have hsum_eq :
      ∑ χ ∈ hayesCharactersFinset F ℓ M, ‖hayesUnitFourier Φ χ‖ =
        ∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun χ hχ hnotS ↦ ?_
    rw [norm_eq_zero]
    by_contra hne
    exact hnotS (Finset.mem_filter.mpr ⟨hχ, hchar_eq χ hne⟩)
  rw [hsum_eq]
  have hcs :
      (∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖) ^ 2 ≤
        (S.card : ℝ) * ∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖ ^ 2 := by
    simpa [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun χ ↦ ‖hayesUnitFourier Φ χ‖)
  have hparseval := hayesUnitFourier_parseval hM Φ
  have hΦ_sq : ∑ u : (MonicModHayes F ℓ M)ˣ, ‖Φ u‖ ^ 2 =
      (Nat.card F ^ ℓ * polyTotient M : ℝ) := by
    simp_rw [hΦ_norm, one_pow, Finset.sum_const, Finset.card_univ, nsmul_one,
      ← Nat.card_eq_fintype_card, natCard_monicModHayes_units ℓ hM]
    push_cast; rfl
  rw [hΦ_sq] at hparseval
  have hsub_le : ∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖ ^ 2 ≤
      ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ)) ^ 2 := by
    calc ∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖ ^ 2
        ≤ ∑ χ ∈ hayesCharactersFinset F ℓ M, ‖hayesUnitFourier Φ χ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ)) ^ 2 := by
          rw [hparseval]; ring
  have hsq :
      (∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖) ^ 2 ≤
        (Real.sqrt ((Nat.card F : ℝ) ^ (ℓ - 1) * (polyTotient M : ℝ)) *
          ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖) ^ 2
        ≤ (S.card : ℝ) * ∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖ ^ 2 := hcs
      _ ≤ ((Nat.card F : ℝ) ^ (ℓ - 1) * (polyTotient M : ℝ)) *
            ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ)) ^ 2 := by
          gcongr
          exact_mod_cast hS_card_le
  have hnonneg : 0 ≤ Real.sqrt ((Nat.card F : ℝ) ^ (ℓ - 1) * (polyTotient M : ℝ)) *
      ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ)) := by positivity
  nlinarith [sq_nonneg ((∑ χ ∈ S, ‖hayesUnitFourier Φ χ‖) -
      Real.sqrt ((Nat.card F : ℝ) ^ (ℓ - 1) * (polyTotient M : ℝ)) *
        ((Nat.card F : ℝ) ^ ℓ * (polyTotient M : ℝ))),
    Finset.sum_nonneg (s := S) fun χ _ ↦ norm_nonneg (hayesUnitFourier Φ χ)]

end HayesUnitFourier

end PaperLib.Polynomial
