module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
public import TauCeti.NumberTheory.NumberField.Units.Signature.Integer
public import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
public import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
public import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
public import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription
public import TauCeti.NumberTheory.QuadraticForm.Global.Signature

import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy

/-!
# Hasse–Minkowski Criteria for Shlapentokh's $S$-Integer Definability Theorem

This module assembles unconditional ternary, quaternary, and rank-five Hasse–Minkowski isotropy
theorems over arbitrary number fields from `TauCeti`'s quadratic Hasse norm theorem and local-global
quadratic-form reduction steps, and derives two Diophantine building blocks used to prove
Shlapentokh's $S$-integer definability theorem:

1. **Unconditional Hasse–Minkowski in ranks 3, 4, and 5**
   (`NumberField.hasseMinkowski_ternary_presentedForm`, `NumberField.hasseMinkowski_quaternary`,
   `NumberField.hasseMinkowski_rank_five`).
2. **Quaternary Pfister square-class criterion**
   (`NumberField.exists_pfister_repr_iff_not_isSquare`): for any two distinct finite places `v, v'`
   of `K`, there exist nonzero `a, b : 𝓞 K` such that a nonzero `c : K` is represented by
   `a * y₁² + b * y₂² - a * b * y₃²` over `K` if and only if `c` is a nonsquare in both
   `v.adicCompletion K` and `v'.adicCompletion K`.
3. **Real-place positivity criterion** (`NumberField.exists_realPlace_pos_quadForm`):
   for any real place `w` of `K`, there exists a nonzero `b : 𝓞 K` such that `0 < σ_w(x)` holds if
   and only if `x ≠ 0` and `x = y₁² + b * y₂² + y₃² + y₄²` over `K`.

## Main declarations

- `NumberField.hasseMinkowski_ternary_presentedForm`
- `NumberField.hasseMinkowski_quaternary`
- `NumberField.hasseMinkowski_rank_five`
- `NumberField.pfister_repr_iff_not_isSquare`
- `NumberField.exists_pfister_repr_iff_not_isSquare`
- `NumberField.realPlace_pos_iff_exists_quadForm`
- `NumberField.exists_realPlace_pos_quadForm`

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti

namespace PaperLib.Shlapentokh

/-! ### 1. Unconditional Hasse–Minkowski in Ranks 3, 4, and 5 -/

private lemma exists_sq_sub_mul_sq_of_not_anisotropic_ternary {F : Type*} [Field F]
    (w : Fin 3 → Fˣ) (hiso : ¬ (QuadraticMap.weightedSumSquares F fun i => (w i : F)).Anisotropic)
    (hnsq : ¬ IsSquare (-(w 1 : F) / (w 0 : F))) :
    ∃ x y : F, -(w 2 : F) / (w 0 : F) = x ^ 2 - (-(w 1 : F) / (w 0 : F)) * y ^ 2 := by
  rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
  obtain ⟨v, hv_ne, hv_zero⟩ := hiso
  have hsum : (w 0 : F) * (v 0) ^ 2 + (w 1 : F) * (v 1) ^ 2 + (w 2 : F) * (v 2) ^ 2 = 0 := by
    simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, sq, mul_assoc] using hv_zero
  have hv2 : v 2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, add_zero] at hsum
    have hv1 : v 1 ≠ 0 := by
      intro h1
      rw [h1, zero_pow two_ne_zero, mul_zero, add_zero] at hsum
      have h00 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsum).resolve_left (w 0).ne_zero)
      apply hv_ne
      ext i
      fin_cases i <;> simp [h00, h1, h0]
    apply hnsq
    refine ⟨v 0 / v 1, ?_⟩
    have hw0 : (w 0 : F) ≠ 0 := (w 0).ne_zero
    field_simp [hw0, hv1]
    linear_combination -hsum
  refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
  have hw0 : (w 0 : F) ≠ 0 := (w 0).ne_zero
  field_simp [hw0, hv2]
  linear_combination -hsum

private lemma not_anisotropic_ternary_of_exists_sq_sub_mul_sq {F : Type*} [Field F]
    (w : Fin 3 → Fˣ) {x y : F}
    (h : -(w 2 : F) / (w 0 : F) = x ^ 2 - (-(w 1 : F) / (w 0 : F)) * y ^ 2) :
    ¬ (QuadraticMap.weightedSumSquares F fun i => (w i : F)).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  refine ⟨![x, y, 1], fun h0 => one_ne_zero (congrFun h0 2), ?_⟩
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul]
  change (w 0 : F) * (x * x) + (w 1 : F) * (y * y) + (w 2 : F) * (1 * 1) = 0
  have hw0 : (w 0 : F) ≠ 0 := (w 0).ne_zero
  have h' : -(w 2 : F) = (w 0 : F) * x ^ 2 + (w 1 : F) * y ^ 2 := by
    have hmul := congrArg ((w 0 : F) * ·) h
    field_simp [hw0] at hmul
    linear_combination hmul
  linear_combination -h'

/-- **Ternary Hasse–Minkowski theorem for diagonal forms** over any number field `K`: if a regular
diagonal ternary form is isotropic at every finite and real place, then it is isotropic over `K`. -/
theorem hasseMinkowski_ternary_presentedForm {K : Type*} [Field K] [NumberField K]
    (p : RegularFormPresentation K) (hp : p.1 = 3)
    (hloc : (presentedForm p).IsLocallyIsotropic) :
    ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp
  subst hp
  rw [presentedForm_eq_weightedSumSquares_coe] at hloc ⊢
  rw [QuadraticForm.isLocallyIsotropic_iff] at hloc
  set d : K := -(w 1 : K) / (w 0 : K)
  set a : K := -(w 2 : K) / (w 0 : K)
  by_cases hsq : IsSquare d
  · obtain ⟨r, hr⟩ := hsq
    rw [QuadraticMap.not_anisotropic_iff_exists]
    refine ⟨![r, 1, 0], fun h0 => one_ne_zero (congrFun h0 1), ?_⟩
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul]
    change (w 0 : K) * (r * r) + (w 1 : K) * (1 * 1) + (w 2 : K) * (0 * 0) = 0
    have hw0 : (w 0 : K) ≠ 0 := (w 0).ne_zero
    have hr' : (w 0 : K) * (r * r) = -(w 1 : K) := by
      have hmul := congrArg ((w 0 : K) * ·) hr.symm
      dsimp only [d] at hmul
      field_simp [hw0] at hmul
      linear_combination hmul
    linear_combination hr'
  · have ha_ne : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w 2).ne_zero) (w 0).ne_zero
    have hglob : ∃ x y : K, (Units.mk0 a ha_ne : K) = x ^ 2 - d * y ^ 2 := by
      rw [TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hsq]
      refine ⟨fun v => ?_, fun iw => ?_⟩
      · by_cases hsqv : IsSquare (algebraMap K (v.adicCompletion K) d)
        · obtain ⟨r, hr⟩ := hsqv
          have h2 : (2 : v.adicCompletion K) ≠ 0 := two_ne_zero
          have hr_ne : r ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hr
            have hd_ne : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w 1).ne_zero) (w 0).ne_zero
            exact hd_ne ((algebraMap K (v.adicCompletion K)).injective (by simpa using hr))
          let av := algebraMap K (v.adicCompletion K) a
          refine ⟨(av + 1) / 2, (av - 1) / (2 * r), ?_⟩
          have hr2 : algebraMap K (v.adicCompletion K) d = r ^ 2 := by simpa [sq] using hr
          rw [hr2]
          change av = ((av + 1) / 2) ^ 2 - r ^ 2 * ((av - 1) / (2 * r)) ^ 2
          field_simp [h2, hr_ne]
          ring
        · have hv := hloc.1 v
          rw [QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v (fun i => (w i : K))⟩] at hv
          let wv : Fin 3 → (v.adicCompletion K)ˣ := fun i => v.unitAtFinitePlace (w i)
          have hwv_eq : (fun i => algebraMap K (v.adicCompletion K) (w i : K)) =
              (fun i => (wv i : v.adicCompletion K)) := funext fun i => by simp [wv]
          rw [hwv_eq] at hv
          have hd_eq : -(wv 1 : v.adicCompletion K) / (wv 0 : v.adicCompletion K) =
              algebraMap K (v.adicCompletion K) d := by
            simp [wv, d]
          have ha_eq : -(wv 2 : v.adicCompletion K) / (wv 0 : v.adicCompletion K) =
              algebraMap K (v.adicCompletion K) a := by
            simp [wv, a]
          have hnsqv : ¬ IsSquare (-(wv 1 : v.adicCompletion K) / (wv 0 : v.adicCompletion K)) := by
            rwa [hd_eq]
          obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_of_not_anisotropic_ternary wv hv hnsqv
          exact ⟨x, y, by simpa [ha_eq, hd_eq] using hxy⟩
      · rcases iw.isReal_or_isComplex with hreal | hcomp
        · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hreal
          have hcomp_eq : ∀ z : K, e (algebraMap K iw.Completion z) = embedding_of_isReal hreal z :=
            fun z => by simp [e, NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]
          suffices hR : ∃ x y : ℝ, embedding_of_isReal hreal a =
              x ^ 2 - embedding_of_isReal hreal d * y ^ 2 by
            obtain ⟨x, y, hxy⟩ := hR
            refine ⟨e.symm x, e.symm y, e.injective ?_⟩
            simpa [map_sub, map_mul, map_pow, hcomp_eq] using hxy
          by_cases hsqR : IsSquare (embedding_of_isReal hreal d)
          · obtain ⟨r, hr⟩ := hsqR
            have hr_ne : r ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hr
              have hd_ne : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w 1).ne_zero) (w 0).ne_zero
              exact hd_ne ((embedding_of_isReal hreal).injective (by simpa using hr))
            refine ⟨(embedding_of_isReal hreal a + 1) / 2,
              (embedding_of_isReal hreal a - 1) / (2 * r), ?_⟩
            have hr2 : embedding_of_isReal hreal d = r ^ 2 := by simpa [sq] using hr
            rw [hr2]
            field_simp [hr_ne]
            ring
          · have hrw := hloc.2 ⟨iw, hreal⟩
            rw [QuadraticMap.Equivalent.anisotropic_iff
              ⟨QuadraticForm.atRealPlaceWeightedSumSquares ⟨iw, hreal⟩ (fun i => (w i : K))⟩] at hrw
            let wR : Fin 3 → ℝˣ := fun i => unitAtRealPlace ⟨iw, hreal⟩ (w i)
            have hwR_eq : (fun i => embedding_of_isReal hreal (w i : K)) =
                (fun i => (wR i : ℝ)) := funext fun i => by simp [wR]
            rw [hwR_eq] at hrw
            have hd_eq : -(wR 1 : ℝ) / (wR 0 : ℝ) = embedding_of_isReal hreal d := by
              simp [wR, d]
            have ha_eq : -(wR 2 : ℝ) / (wR 0 : ℝ) = embedding_of_isReal hreal a := by
              simp [wR, a]
            have hnsqR : ¬ IsSquare (-(wR 1 : ℝ) / (wR 0 : ℝ)) := by rwa [hd_eq]
            obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_of_not_anisotropic_ternary wR hrw hnsqR
            exact ⟨x, y, by simpa [ha_eq, hd_eq] using hxy⟩
        · let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hcomp
          obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (e (algebraMap K iw.Completion a))
          refine ⟨e.symm r, 0, e.injective ?_⟩
          simp [sq, hr]
    obtain ⟨x, y, hxy⟩ := hglob
    exact not_anisotropic_ternary_of_exists_sq_sub_mul_sq w hxy

/-- **Quaternary Hasse–Minkowski theorem** over any number field `K`. -/
theorem hasseMinkowski_quaternary {K : Type*} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (_hQ : Q.Nondegenerate) (hrank : Module.finrank K V = 4)
    (hloc : Q.IsLocallyIsotropic) :
    ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary hrank hloc

/-- **Rank-five Hasse–Minkowski theorem** over any number field `K`. -/
theorem hasseMinkowski_rank_five {K : Type*} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (hrank : Module.finrank K V = 5)
    (hloc : Q.IsLocallyIsotropic) :
    ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank hQ (by omega) hloc
    fun p hp hploc =>
      hasseMinkowski_quaternary (nondegenerate_presentedForm p)
        (by rw [Module.finrank_fin_fun]; omega) hploc

/-! ### 2. Quaternary Pfister Square-Class Criterion -/

private lemma anisotropic_neg_weightedSumSquares_iff {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (a : ι → F) :
    (QuadraticMap.weightedSumSquares F fun i => -a i).Anisotropic ↔
      (QuadraticMap.weightedSumSquares F a).Anisotropic := by
  have hneg : ∀ x : ι → F,
      QuadraticMap.weightedSumSquares F (fun i => -a i) x =
        -(QuadraticMap.weightedSumSquares F a x) := fun x => by
    simp [QuadraticMap.weightedSumSquares_apply, Finset.sum_neg_distrib]
  constructor
  · intro h x hx
    exact h x (by rw [hneg, hx, neg_zero])
  · intro h x hx
    exact h x (neg_eq_zero.mp (by rw [← hneg, hx]))

private lemma anisotropic_pfister_neg_iff {F : Type*} [Field F] [Invertible (2 : F)]
    (a b : Fˣ) :
    (presentedForm ⟨4, ![a, b, -(a * b), -1]⟩).Anisotropic ↔ hilbertSymbol a b = -1 := by
  have hpf : (presentedForm ⟨4, ![(1 : Fˣ), -a, -b, a * b]⟩).Anisotropic ↔
      hilbertSymbol a b = -1 := by
    have hcls : pfisterFormClass ![a, b] =
        Quotient.mk (regularFormSetoid F) ⟨4, ![(1 : Fˣ), -a, -b, a * b]⟩ := by
      rw [pfisterFormClass_two]
    rw [← anisotropic_pfisterFormClass_two_iff_hilbertSymbol_eq_neg_one a b, hcls,
      RegularFormClass.anisotropic_mk]
  rw [← hpf]
  have heq : (presentedForm ⟨4, ![a, b, -(a * b), -1]⟩).Equivalent
      (presentedForm ⟨4, ![-1, a, b, -(a * b)]⟩) := by
    let σ : Fin 4 ≃ Fin 4 :=
      { toFun := ![1, 2, 3, 0]
        invFun := ![3, 0, 1, 2]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine ⟨{ toLinearEquiv := LinearEquiv.piCongrLeft' F (fun _ => F) σ
              map_app' := fun x => ?_ }⟩
    change (presentedForm ⟨4, ![-1, a, b, -(a * b)]⟩)
        (LinearEquiv.piCongrLeft' F (fun _ => F) σ x) =
      (presentedForm ⟨4, ![a, b, -(a * b), -1]⟩) x
    rw [presentedForm_apply, presentedForm_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [LinearEquiv.piCongrLeft'_apply, σ, Equiv.coe_fn_symm_mk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Units.val_neg, Units.val_one]
    ring
  rw [QuadraticMap.Equivalent.anisotropic_iff heq,
    presentedForm_eq_weightedSumSquares_coe, presentedForm_eq_weightedSumSquares_coe]
  have hneg : (fun i : Fin 4 => (![(-1 : Fˣ), a, b, -(a * b)] i : F)) =
      fun i : Fin 4 => -((![(1 : Fˣ), -a, -b, a * b] i : F)) := by
    ext i; fin_cases i <;> simp
  rw [hneg]
  exact anisotropic_neg_weightedSumSquares_iff _

private lemma pfister_formClass_local_anisotropic_iff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Invertible (2 : F)]
    (a b c : Fˣ) :
    (QuadraticMap.weightedSumSquares F
        ![(a : F), (b : F), -((a : F) * (b : F)), -(c : F)]).Anisotropic ↔
      hilbertSymbol a b = -1 ∧ IsSquare (c : F) := by
  let w : Fin 4 → Fˣ := ![a, b, -(a * b), -c]
  have hw_eq : ![(a : F), (b : F), -((a : F) * (b : F)), -(c : F)] = fun i => (w i : F) := by
    ext i; fin_cases i <;> simp [w]
  rw [hw_eq, ← presentedForm_eq_weightedSumSquares_coe]
  let cls : RegularFormClass F := Quotient.mk (regularFormSetoid F) ⟨4, w⟩
  have hani_cls : (presentedForm ⟨4, w⟩).Anisotropic ↔ cls.Anisotropic :=
    (RegularFormClass.anisotropic_mk ⟨4, w⟩).symm
  have hrank : cls.rank = 4 := RegularFormClass.rank_mk ⟨4, w⟩
  have hprod : w 0 * w 1 * w 2 * w 3 = (a * b) ^ 2 * c := by
    ext
    change (a : F) * (b : F) * -((a : F) * (b : F)) * -(c : F) = ((a : F) * (b : F)) ^ 2 * (c : F)
    ring
  have hsq_prod : IsSquare (w 0 * w 1 * w 2 * w 3) ↔ IsSquare (c : F) := by
    rw [hprod, Units.isSquare_coe_iff]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r * (a * b)⁻¹, ?_⟩
      ext
      have hr' : ((a : F) * (b : F)) ^ 2 * (c : F) = (r : F) * (r : F) :=
        congrArg Units.val hr
      have hab : (a : F) * (b : F) ≠ 0 := mul_ne_zero a.ne_zero b.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp [hab]
      linear_combination hr'
    · rintro ⟨r, hr⟩
      refine ⟨a * b * r, ?_⟩
      ext
      have hr' : (c : F) = (r : F) * (r : F) := congrArg Units.val hr
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hr']; ring
  have hdiscr : RegularFormClass.discr cls = 0 ↔ IsSquare (c : F) := by
    rw [RegularFormClass.discr_mk, Fin.prod_univ_four, squareClass_eq_zero_iff, hsq_prod]
  have heq_of_sq : ∀ {u : Fˣ}, c = u * u →
      (presentedForm ⟨4, w⟩).Equivalent (presentedForm ⟨4, ![a, b, -(a * b), -1]⟩) := by
    intro u hu
    refine ⟨{ toLinearEquiv := LinearEquiv.piCongrRight fun i =>
                match i with
                | ⟨0, _⟩ => LinearEquiv.refl F F
                | ⟨1, _⟩ => LinearEquiv.refl F F
                | ⟨2, _⟩ => LinearEquiv.refl F F
                | ⟨3, _⟩ => LinearEquiv.smulOfUnit u
              map_app' := fun x => ?_ }⟩
    have hu' : (c : F) = (u : F) * (u : F) := congrArg Units.val hu
    have hsmul : (LinearEquiv.smulOfUnit u) (x 3) = (u : F) * x 3 := rfl
    dsimp only [LinearEquiv.coe_toLinearMap, LinearMap.toFun_eq_coe]
    rw [presentedForm_apply, presentedForm_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [w, Fin.isValue, LinearEquiv.piCongrRight_apply, LinearEquiv.refl_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Units.val_neg, Units.val_one]
    rw [hu', hsmul]; ring
  constructor
  · intro hani
    have hdiscr0 : RegularFormClass.discr cls = 0 := by
      by_contra hne
      exact ((RegularFormClass.not_anisotropic_iff_discr_ne_zero_or_localHasse_eq_of_rank_eq_four
        hrank).mpr (Or.inl hne)) (hani_cls.mp hani)
    have hc_sq : IsSquare (c : F) := hdiscr.mp hdiscr0
    obtain ⟨u, hu⟩ := Units.isSquare_coe_iff.mp hc_sq
    refine ⟨?_, hc_sq⟩
    rw [← anisotropic_pfister_neg_iff a b, ← QuadraticMap.Equivalent.anisotropic_iff (heq_of_sq hu)]
    exact hani
  · rintro ⟨hab, hc_sq⟩
    obtain ⟨u, hu⟩ := Units.isSquare_coe_iff.mp hc_sq
    rw [QuadraticMap.Equivalent.anisotropic_iff (heq_of_sq hu), anisotropic_pfister_neg_iff a b]
    exact hab

/-- **Quaternary Pfister square-class criterion**: if `a, b : Kˣ` have Hilbert symbol `-1` at `v`
and `v'` and `+1` at all other finite and real places, then a nonzero `c : K` is represented by
`a * y₁² + b * y₂² - a * b * y₃²` over `K` if and only if `c` is a nonsquare in both completions
`v.adicCompletion K` and `v'.adicCompletion K`. -/
theorem pfister_repr_iff_not_isSquare {K : Type*} [Field K] [NumberField K]
    {v v' : HeightOneSpectrum (𝓞 K)} {a b : Kˣ}
    (hfin_v : hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = -1)
    (hfin_v' : hilbertSymbol (v'.unitAtFinitePlace a) (v'.unitAtFinitePlace b) = -1)
    (hfin_other : ∀ p : HeightOneSpectrum (𝓞 K), p ≠ v → p ≠ v' →
      hilbertSymbol (p.unitAtFinitePlace a) (p.unitAtFinitePlace b) = 1)
    (hreal : ∀ w : {w : InfinitePlace K // w.IsReal},
      hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = 1)
    {c : K} (hc : c ≠ 0) :
    (∃ y₁ y₂ y₃ : K, (a : K) * y₁ ^ 2 + (b : K) * y₂ ^ 2 - (a : K) * (b : K) * y₃ ^ 2 = c) ↔
      ¬ IsSquare (algebraMap K (v.adicCompletion K) c) ∧
      ¬ IsSquare (algebraMap K (v'.adicCompletion K) c) := by
  let cu : Kˣ := Units.mk0 c hc
  let coeff : Fin 4 → K := ![(a : K), (b : K), -((a : K) * (b : K)), -c]
  let Q : _root_.QuadraticForm K (Fin 4 → K) := QuadraticMap.weightedSumSquares K coeff
  have hQ_nondeg : Q.Nondegenerate := by
    let w : Fin 4 → Kˣ := ![a, b, -(a * b), -cu]
    have hcoeff : coeff = fun i => (w i : K) := by
      ext i; fin_cases i <;> simp [coeff, w, cu]
    rw [show Q = presentedForm ⟨4, w⟩ by
      rw [presentedForm_eq_weightedSumSquares_coe]; simp [Q, hcoeff]]
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    exact nondegenerate_presentedForm ⟨4, w⟩
  have hQ_at_fin : ∀ p : HeightOneSpectrum (𝓞 K),
      (Q.atFinitePlace p).Anisotropic ↔
        (p = v ∨ p = v') ∧ IsSquare (algebraMap K (p.adicCompletion K) c) := fun p => by
    rw [QuadraticMap.Equivalent.anisotropic_iff
      ⟨QuadraticForm.atFinitePlaceWeightedSumSquares p coeff⟩]
    let : Invertible (2 : p.adicCompletion K) := invertibleOfNonzero two_ne_zero
    have hmap : (fun i => algebraMap K (p.adicCompletion K) (coeff i)) =
        ![(p.unitAtFinitePlace a : p.adicCompletion K),
          (p.unitAtFinitePlace b : p.adicCompletion K),
          -((p.unitAtFinitePlace a : p.adicCompletion K) *
            (p.unitAtFinitePlace b : p.adicCompletion K)),
          -(p.unitAtFinitePlace cu : p.adicCompletion K)] := by
      ext i; fin_cases i <;> simp [coeff, cu]
    rw [hmap, pfister_formClass_local_anisotropic_iff]
    simp only [IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace_apply, cu, Units.val_mk0]
    by_cases hpv : p = v
    · subst hpv; simp [hfin_v]
    · by_cases hpv' : p = v'
      · subst hpv'; simp [hfin_v']
      · rw [hfin_other p hpv hpv']
        simp [hpv, hpv']
  have hQ_at_real : ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ (Q.atRealPlace w).Anisotropic := by
    intro w hani
    rw [QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff] at hani
    have hne : ¬ (embedding_of_isReal w.property (a : K) < 0 ∧
      embedding_of_isReal w.property (b : K) < 0) := by
      rw [← hilbertSymbol_unitAtRealPlace_eq_neg_one_iff w a b, hreal w]
      decide
    rcases hani with hpos | hneg
    · have ha0 : 0 < embedding_of_isReal w.property (a : K) := hpos 0
      have hb0 : 0 < embedding_of_isReal w.property (b : K) := hpos 1
      have hab0 : 0 < embedding_of_isReal w.property (-((a : K) * (b : K))) := hpos 2
      rw [map_neg, map_mul] at hab0
      nlinarith
    · exact hne ⟨hneg 0, hneg 1⟩
  constructor
  · rintro ⟨y₁, y₂, y₃, hy⟩
    have hiso : ¬ Q.Anisotropic := by
      rw [QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![y₁, y₂, y₃, 1], fun h0 => one_ne_zero (congrFun h0 3), ?_⟩
      simp only [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul]
      change (a : K) * (y₁ * y₁) + (b : K) * (y₂ * y₂) +
        -((a : K) * (b : K)) * (y₃ * y₃) + -c * (1 * 1) = 0
      linear_combination hy
    have hloc := (QuadraticForm.isLocallyIsotropic_iff Q).mp
      (Q.isLocallyIsotropic_of_not_anisotropic hiso)
    refine ⟨fun hsq => hloc.1 v ((hQ_at_fin v).mpr ⟨Or.inl rfl, hsq⟩),
      fun hsq => hloc.1 v' ((hQ_at_fin v').mpr ⟨Or.inr rfl, hsq⟩)⟩
  · rintro ⟨hv_nsq, hv'_nsq⟩
    have hloc : Q.IsLocallyIsotropic := by
      rw [QuadraticForm.isLocallyIsotropic_iff]
      refine ⟨fun p hani => ?_, hQ_at_real⟩
      obtain ⟨rfl | rfl, hsq⟩ := (hQ_at_fin p).mp hani
      · exact hv_nsq hsq
      · exact hv'_nsq hsq
    have hiso := hasseMinkowski_quaternary hQ_nondeg (by rw [Module.finrank_fin_fun]) hloc
    rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
    obtain ⟨x, hx_ne, hx_zero⟩ := hiso
    have hsum : (a : K) * x 0 ^ 2 + (b : K) * x 1 ^ 2 - (a : K) * (b : K) * x 2 ^ 2 =
        c * x 3 ^ 2 := by
      simp only [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four,
        smul_eq_mul] at hx_zero
      change (a : K) * (x 0 * x 0) + (b : K) * (x 1 * x 1) +
        -((a : K) * (b : K)) * (x 2 * x 2) + -c * (x 3 * x 3) = 0 at hx_zero
      linear_combination hx_zero
    have hx3 : x 3 ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hsum
      have hv_ani : (QuadraticMap.weightedSumSquares (v.adicCompletion K)
          ![(v.unitAtFinitePlace a : v.adicCompletion K),
            (v.unitAtFinitePlace b : v.adicCompletion K),
            -((v.unitAtFinitePlace a : v.adicCompletion K) *
              (v.unitAtFinitePlace b : v.adicCompletion K)),
            -((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)]).Anisotropic := by
        let : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
        rw [pfister_formClass_local_anisotropic_iff]
        exact ⟨hfin_v, IsSquare.one⟩
      have hv_zero : QuadraticMap.weightedSumSquares (v.adicCompletion K)
          ![(v.unitAtFinitePlace a : v.adicCompletion K),
            (v.unitAtFinitePlace b : v.adicCompletion K),
            -((v.unitAtFinitePlace a : v.adicCompletion K) *
              (v.unitAtFinitePlace b : v.adicCompletion K)),
            -((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)]
          ![algebraMap K (v.adicCompletion K) (x 0),
            algebraMap K (v.adicCompletion K) (x 1),
            algebraMap K (v.adicCompletion K) (x 2), 0] = 0 := by
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, Fin.isValue,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace_apply, Units.val_one]
        have hmap := congrArg (algebraMap K (v.adicCompletion K)) hsum
        simp only [map_sub, map_add, map_mul, map_pow, map_zero] at hmap
        linear_combination hmap
      have hv_vec0 := hv_ani _ hv_zero
      apply hx_ne
      ext i
      fin_cases i
      · exact (algebraMap K (v.adicCompletion K)).injective
          (by simpa using congrFun hv_vec0 0)
      · exact (algebraMap K (v.adicCompletion K)).injective
          (by simpa using congrFun hv_vec0 1)
      · exact (algebraMap K (v.adicCompletion K)).injective
          (by simpa using congrFun hv_vec0 2)
      · exact h0
    refine ⟨x 0 / x 3, x 1 / x 3, x 2 / x 3, ?_⟩
    field_simp [hx3]
    linear_combination hsum

/-! ### 3. Integral Coefficients for Pfister and Real-Place Criteria -/

/-- For any two distinct finite places `v, v'` of a number field `K`, there exist nonzero algebraic
integers `a, b : 𝓞 K` such that for every nonzero `c : K`, `c` is represented by
`a * y₁² + b * y₂² - a * b * y₃²` over `K` if and only if `c` is a nonsquare in both completions
`v.adicCompletion K` and `v'.adicCompletion K`. -/
theorem exists_pfister_repr_iff_not_isSquare {K : Type*} [Field K] [NumberField K]
    {v v' : HeightOneSpectrum (𝓞 K)} (hvv' : v ≠ v') :
    ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ {c : K}, c ≠ 0 →
        ((∃ y₁ y₂ y₃ : K,
          (a : K) * y₁ ^ 2 + (b : K) * y₂ ^ 2 - (a : K) * (b : K) * y₃ ^ 2 = c) ↔
          ¬ IsSquare (algebraMap K (v.adicCompletion K) c) ∧
          ¬ IsSquare (algebraMap K (v'.adicCompletion K) c)) := by
  classical
  have heven : Even (({v, v'} : Finset (HeightOneSpectrum (𝓞 K))).card +
      (∅ : Finset {w : InfinitePlace K // w.IsReal}).card) := by
    rw [Finset.card_pair hvv', Finset.card_empty, add_zero]
    exact even_two
  obtain ⟨a₀, b₀, hfin₀, hreal₀⟩ :=
    TauCeti.NumberField.QuadraticForm.exists_pair_hilbertSymbol_eq_ite {v, v'} ∅ heven
  obtain ⟨ra, sa, hsa_mem, hsa_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (a₀ : K)
  obtain ⟨rb, sb, hsb_mem, hsb_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (b₀ : K)
  have hsa_ne : (sa : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero hsa_mem)
  have hsb_ne : (sb : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero hsb_mem)
  let a : 𝓞 K := ra * sa
  let b : 𝓞 K := rb * sb
  have ha_eq : (a : K) = (a₀ : K) * (sa : K) ^ 2 := by
    change algebraMap (𝓞 K) K (ra * sa) = (a₀ : K) * (algebraMap (𝓞 K) K sa) ^ 2
    rw [map_mul, ← hsa_eq]
    field_simp [hsa_ne]
  have hb_eq : (b : K) = (b₀ : K) * (sb : K) ^ 2 := by
    change algebraMap (𝓞 K) K (rb * sb) = (b₀ : K) * (algebraMap (𝓞 K) K sb) ^ 2
    rw [map_mul, ← hsb_eq]
    field_simp [hsb_ne]
  have haK_ne : (a : K) ≠ 0 := by
    rw [ha_eq]; exact mul_ne_zero a₀.ne_zero (pow_ne_zero 2 hsa_ne)
  have hbK_ne : (b : K) ≠ 0 := by
    rw [hb_eq]; exact mul_ne_zero b₀.ne_zero (pow_ne_zero 2 hsb_ne)
  have ha_ne : a ≠ 0 := fun h0 => haK_ne (by simp [h0])
  have hb_ne : b ≠ 0 := fun h0 => hbK_ne (by simp [h0])
  let au : Kˣ := Units.mk0 (a : K) haK_ne
  let bu : Kˣ := Units.mk0 (b : K) hbK_ne
  let sau : Kˣ := Units.mk0 (sa : K) hsa_ne
  let sbu : Kˣ := Units.mk0 (sb : K) hsb_ne
  have hau : au = a₀ * sau ^ 2 := Units.ext (by simpa [au, sau] using ha_eq)
  have hbu : bu = b₀ * sbu ^ 2 := Units.ext (by simpa [bu, sbu] using hb_eq)
  have hfin_eq : ∀ p : HeightOneSpectrum (𝓞 K),
      hilbertSymbol (p.unitAtFinitePlace au) (p.unitAtFinitePlace bu) =
        if p ∈ ({v, v'} : Finset (HeightOneSpectrum (𝓞 K))) then -1 else 1 := fun p => by
    rw [hau, hbu, map_mul, map_mul, map_pow, map_pow,
      hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right, hfin₀ p]
  have hfin_v : hilbertSymbol (v.unitAtFinitePlace au) (v.unitAtFinitePlace bu) = -1 := by
    simp [hfin_eq v]
  have hfin_v' : hilbertSymbol (v'.unitAtFinitePlace au) (v'.unitAtFinitePlace bu) = -1 := by
    simp [hfin_eq v']
  have hfin_other : ∀ p : HeightOneSpectrum (𝓞 K), p ≠ v → p ≠ v' →
      hilbertSymbol (p.unitAtFinitePlace au) (p.unitAtFinitePlace bu) = 1 := fun p hpv hpv' => by
    simp [hfin_eq p, hpv, hpv']
  have hreal : ∀ w : {w : InfinitePlace K // w.IsReal},
      hilbertSymbol (unitAtRealPlace w au) (unitAtRealPlace w bu) = 1 := fun w => by
    rw [hau, hbu, map_mul, map_mul, map_pow, map_pow,
      hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right, hreal₀ w]
    simp
  refine ⟨a, b, ha_ne, hb_ne, fun hc => ?_⟩
  simpa [au, bu] using pfister_repr_iff_not_isSquare hfin_v hfin_v' hfin_other hreal hc

/-! ### 4. Real-Place Positivity Criterion -/

/-- **Real-place positivity via a rank-five quadratic form**: if `b : K` is positive at the real
place `w` and negative at every other real place `w' ≠ w`, then `0 < σ_w(x)` holds if and only if
`x ≠ 0` and `x = y₁² + b * y₂² + y₃² + y₄²` over `K`. -/
theorem realPlace_pos_iff_exists_quadForm {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // w.IsReal}) {b : K}
    (hbw : 0 < embedding_of_isReal w.property b)
    (hb_other : ∀ w' : {w : InfinitePlace K // w.IsReal}, w' ≠ w →
      embedding_of_isReal w'.property b < 0)
    (x : K) :
    0 < embedding_of_isReal w.property x ↔
      x ≠ 0 ∧ ∃ y₁ y₂ y₃ y₄ : K, y₁ ^ 2 + b * y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 = x := by
  constructor
  · intro hxpos
    have hx_ne : x ≠ 0 := fun h0 => by simp [h0] at hxpos
    refine ⟨hx_ne, ?_⟩
    have hb_ne : b ≠ 0 := fun h0 => by simp [h0] at hbw
    let coeff : Fin 5 → K := ![1, b, 1, 1, -x]
    let Q : _root_.QuadraticForm K (Fin 5 → K) := QuadraticMap.weightedSumSquares K coeff
    have hQ_nondeg : Q.Nondegenerate := by
      let wu : Fin 5 → Kˣ := ![1, Units.mk0 b hb_ne, 1, 1, -Units.mk0 x hx_ne]
      have hcoeff : coeff = fun i => (wu i : K) := by
        ext i; fin_cases i <;> simp [coeff, wu]
      rw [show Q = presentedForm ⟨5, wu⟩ by
        rw [presentedForm_eq_weightedSumSquares_coe]; simp [Q, hcoeff]]
      let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
      exact nondegenerate_presentedForm ⟨5, wu⟩
    have hloc : Q.IsLocallyIsotropic := by
      rw [QuadraticForm.isLocallyIsotropic_iff]
      refine ⟨fun v => QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank Q
        (by rw [Module.finrank_fin_fun]) v, fun w' hani => ?_⟩
      rw [QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff] at hani
      by_cases hw' : w' = w
      · rw [hw'] at hani
        rcases hani with hpos | hneg
        · have h4 : 0 < embedding_of_isReal w.property (-x) := hpos 4
          rw [map_neg] at h4
          linarith
        · have h0 : embedding_of_isReal w.property (1 : K) < 0 := hneg 0
          rw [map_one] at h0
          linarith
      · rcases hani with hpos | hneg
        · have h1 : 0 < embedding_of_isReal w'.property b := hpos 1
          linarith [hb_other w' hw']
        · have h0 : embedding_of_isReal w'.property (1 : K) < 0 := hneg 0
          rw [map_one] at h0
          linarith
    have hiso := hasseMinkowski_rank_five hQ_nondeg (by rw [Module.finrank_fin_fun]) hloc
    rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
    obtain ⟨v, hv_ne, hv_zero⟩ := hiso
    have hsum : v 0 ^ 2 + b * v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = x * v 4 ^ 2 := by
      simp only [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five,
        smul_eq_mul] at hv_zero
      change 1 * (v 0 * v 0) + b * (v 1 * v 1) + 1 * (v 2 * v 2) + 1 * (v 3 * v 3) +
        -x * (v 4 * v 4) = 0 at hv_zero
      linear_combination hv_zero
    have hv4 : v 4 ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hsum
      have hmap := congrArg (embedding_of_isReal w.property) hsum
      simp only [map_add, map_mul, map_pow, map_zero] at hmap
      have hs0 := sq_nonneg (embedding_of_isReal w.property (v 0))
      have hs1 := sq_nonneg (embedding_of_isReal w.property (v 1))
      have hs2 := sq_nonneg (embedding_of_isReal w.property (v 2))
      have hs3 := sq_nonneg (embedding_of_isReal w.property (v 3))
      have h00 : embedding_of_isReal w.property (v 0) = 0 := sq_eq_zero_iff.mp (by nlinarith)
      have h10 : embedding_of_isReal w.property (v 1) = 0 := sq_eq_zero_iff.mp (by nlinarith)
      have h20 : embedding_of_isReal w.property (v 2) = 0 := sq_eq_zero_iff.mp (by nlinarith)
      have h30 : embedding_of_isReal w.property (v 3) = 0 := sq_eq_zero_iff.mp (by nlinarith)
      apply hv_ne
      ext i
      fin_cases i
      · exact (embedding_of_isReal w.property).injective (by simpa using h00)
      · exact (embedding_of_isReal w.property).injective (by simpa using h10)
      · exact (embedding_of_isReal w.property).injective (by simpa using h20)
      · exact (embedding_of_isReal w.property).injective (by simpa using h30)
      · exact h0
    refine ⟨v 0 / v 4, v 1 / v 4, v 2 / v 4, v 3 / v 4, ?_⟩
    field_simp [hv4]
    linear_combination hsum
  · rintro ⟨hx_ne, y₁, y₂, y₃, y₄, hy⟩
    have hmap := congrArg (embedding_of_isReal w.property) hy
    simp only [map_add, map_mul, map_pow] at hmap
    have hx_emb_ne : embedding_of_isReal w.property x ≠ 0 := by
      intro h0
      exact hx_ne ((embedding_of_isReal w.property).injective (by simpa using h0))
    have hnn : 0 ≤ embedding_of_isReal w.property x := by
      rw [← hmap]
      nlinarith [sq_nonneg (embedding_of_isReal w.property y₁),
        sq_nonneg (embedding_of_isReal w.property y₂),
        sq_nonneg (embedding_of_isReal w.property y₃),
          sq_nonneg (embedding_of_isReal w.property y₄)]
    exact lt_of_le_of_ne hnn hx_emb_ne.symm

/-- For every real place `w` of a number field `K`, there exists a nonzero `b : 𝓞 K` positive at
`w` and negative at every other real place `w' ≠ w`, hence certifying `0 < σ_w(x)` via
`x = y₁² + b * y₂² + y₃² + y₄²`. -/
theorem exists_realPlace_pos_quadForm {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // w.IsReal}) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ 0 < embedding_of_isReal w.property (b : K) ∧
      (∀ w' : {w : InfinitePlace K // w.IsReal}, w' ≠ w →
        embedding_of_isReal w'.property (b : K) < 0) ∧
      ∀ x : K, 0 < embedding_of_isReal w.property x ↔
        x ≠ 0 ∧ ∃ y₁ y₂ y₃ y₄ : K, y₁ ^ 2 + (b : K) * y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 = x := by
  classical
  let s : {w : InfinitePlace K // w.IsReal} → ℤˣ := fun w' => if w' = w then 1 else -1
  obtain ⟨b₀, hb₀⟩ := TauCeti.GlobalNumberFields.signHom_surjective (K := K) s
  obtain ⟨rb, sb, hsb_mem, hsb_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (b₀ : K)
  have hsb_ne : (sb : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero hsb_mem)
  let b : 𝓞 K := rb * sb
  have hb_eq : (b : K) = (b₀ : K) * (sb : K) ^ 2 := by
    change algebraMap (𝓞 K) K (rb * sb) = (b₀ : K) * (algebraMap (𝓞 K) K sb) ^ 2
    rw [map_mul, ← hsb_eq]
    field_simp [hsb_ne]
  have hb_ne : b ≠ 0 := fun h0 => by
    have : (b : K) = 0 := by simp [h0]
    rw [hb_eq] at this
    exact (mul_ne_zero b₀.ne_zero (pow_ne_zero 2 hsb_ne)) this
  have hsb_sq_pos : ∀ w' : {w : InfinitePlace K // w.IsReal},
      0 < (embedding_of_isReal w'.property (sb : K)) ^ 2 := fun w' =>
    sq_pos_of_ne_zero fun h0 =>
      hsb_ne ((embedding_of_isReal w'.property).injective (by simpa using h0))
  have hbw : 0 < embedding_of_isReal w.property (b : K) := by
    have h0 : 0 < embedding_of_isReal w.property (b₀ : K) :=
      (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff b₀ w).mp (by rw [hb₀]; simp [s])
    rw [hb_eq, map_mul, map_pow]
    exact mul_pos h0 (hsb_sq_pos w)
  have hb_other : ∀ w' : {w : InfinitePlace K // w.IsReal}, w' ≠ w →
      embedding_of_isReal w'.property (b : K) < 0 := fun w' hw' => by
    have h0 : embedding_of_isReal w'.property (b₀ : K) < 0 :=
      (TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff b₀ w').mp
        (by rw [hb₀]; simp [s, hw'])
    rw [hb_eq, map_mul, map_pow]
    exact mul_neg_of_neg_of_pos h0 (hsb_sq_pos w')
  exact ⟨b, hb_ne, hbw, hb_other, realPlace_pos_iff_exists_quadForm w hbw hb_other⟩

end PaperLib.Shlapentokh
