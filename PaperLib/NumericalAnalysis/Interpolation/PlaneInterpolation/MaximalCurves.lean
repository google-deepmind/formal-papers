module

public import PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Maximal Curves, Line Division, and Node Replacement in the Plane

Algebraic-curve machinery for bivariate polynomial interpolation over a field `K` (and
algebraically closed extensions):

* Line division (`PaperLib.PlaneInterpolation.dvd_of_eval_eq_zero_on_line`): a bivariate
  polynomial of total degree `≤ n` vanishing at `≥ n + 1` points on a line `l` is divisible by `l`.
* Maximal-curve capacity bound (`PaperLib.PlaneInterpolation.card_subset_curve_le`,
  `PaperLib.PlaneInterpolation.IsMaximalCurve.squarefree`): any `n`-independent subset on a
  degree-`k` curve (`k ≤ n`) has size at most `d(n, k)`, and every maximal curve is squarefree.
* Factorization criterion (`PaperLib.PlaneInterpolation.isIndependent_curve_iff_forall_dvd`) and
  `n`-poised characterization
  (`PaperLib.PlaneInterpolation.IsPoised.isMaximalCurve_iff_forall_dvd`).
* Curve extension and node replacement over algebraically closed fields
  (`PaperLib.PlaneInterpolation.exists_eval_eq_zero_forall_ne_zero_of_irreducible`,
   `PaperLib.PlaneInterpolation.exists_isMaximalCurve_superset`,
   `PaperLib.PlaneInterpolation.isIndependent_replace_of_eval_ne_zero`,
   `PaperLib.PlaneInterpolation.exists_replace_unique_irreducible_factor`,
   `PaperLib.PlaneInterpolation.exists_replace_on_curve`).

## Main results

* `PaperLib.PlaneInterpolation.dvd_of_eval_eq_zero_on_line`
* `PaperLib.PlaneInterpolation.exists_mul_restrictTotalDegree_of_eval_eq_zero_on_line`
* `PaperLib.PlaneInterpolation.card_subset_curve_le`
* `PaperLib.PlaneInterpolation.IsMaximalCurve.squarefree`
* `PaperLib.PlaneInterpolation.isIndependent_curve_iff_forall_dvd`
* `PaperLib.PlaneInterpolation.IsPoised.isMaximalCurve_iff_forall_dvd`
* `PaperLib.PlaneInterpolation.exists_eval_eq_zero_forall_ne_zero_of_irreducible`
* `PaperLib.PlaneInterpolation.exists_isMaximalCurve_superset`
* `PaperLib.PlaneInterpolation.isIndependent_replace_of_eval_ne_zero`
* `PaperLib.PlaneInterpolation.exists_replace_unique_irreducible_factor`
* `PaperLib.PlaneInterpolation.exists_replace_on_curve`

## References

* M. Gasca and J. I. Maeztu, *On Lagrange and Hermite interpolation in ℝ^k*, Numer. Math. 39
  (1982), 1–14, `doi:10.1007/bf01399308`.
* H. Hakopian, K. Jetter, and G. Zimmermann, *A new proof of the Gasca–Maeztu conjecture for
  n = 4*, J. Approx. Theory 159 (2009), 224–242, `doi:10.1016/j.jat.2009.04.006`.
* H. Hakopian, K. Jetter, and G. Zimmermann, *The Gasca–Maeztu conjecture for n = 5*, Numer. Math.
  127 (2013), 685–713, `doi:10.1007/s00211-013-0599-4`.
* Hakop Hakopian, Harutyun Kloyan, *On the dimension of spaces of algebraic curves passing
  through $n$-independent nodes*, arXiv:1903.10874 (2019) (source licensed under CC BY 4.0).
-/

public section

open Module

namespace PaperLib.PlaneInterpolation

section LineAndCurveBounds

variable {K : Type*} [Field K]

private lemma totalDegree_C_mul_le (c : K) (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

private lemma totalDegree_aeval_linear_le {n : ℕ} (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) {p : MvPolynomial (Fin 2) K} (hp : p.totalDegree ≤ n) :
    (MvPolynomial.aeval f p).totalDegree ≤ n := by
  have hp_mem : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) K n :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p).mpr hp
  exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp
    (MvPolynomial.aeval_mem_restrictTotalDegree p (fun i _ ↦ hf i) hp_mem)

private lemma line_coeffs {l : MvPolynomial (Fin 2) K} (hl : IsLine K l) :
    ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0) ∧
      l = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
        MvPolynomial.C c := by
  classical
  have hl_deg : l.totalDegree = 1 := hl
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have h0 := DFunLike.congr_fun h 0; simp at h0
  have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have h01' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  refine ⟨l.coeff (Finsupp.single 0 1), l.coeff (Finsupp.single 1 1), l.coeff 0, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    rcases hzero with ⟨ha, hb⟩
    have hl0 : l = MvPolynomial.C (l.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      by_cases hd : d ∈ l.support
      · have hle : d 0 + d 1 ≤ 1 := by
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
          omega
        have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by
          omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd0; simp
        · have hd1 : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd1
          rw [ha]
          symm
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm h00
        · have hd2 : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd2
          rw [hb]
          symm
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm h01'
      · have hcz : l.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
        split_ifs with hzd
        · subst hzd; rfl
        · exact hcz
    have hd0 : l.totalDegree = 0 := by rw [hl0]; exact MvPolynomial.totalDegree_C _
    omega
  · ext d
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, MvPolynomial.coeff_C]
    by_cases hd : d ∈ l.support
    · have hle : d 0 + d 1 ≤ 1 := by
        have := MvPolynomial.le_totalDegree hd
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by
        omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hd0 : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
        subst hd0; simp [h00, h01']
      · have hd1 : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
        subst hd1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h00)]
        ring
      · have hd2 : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
        subst hd2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h01),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h01')]
        ring
    · have hcz : l.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [hcz]
      split_ifs <;> simp_all

open scoped Polynomial.Bivariate in
private lemma dvd_X1_of_eval_zero {n : ℕ} {p : MvPolynomial (Fin 2) K}
    (hp : p.totalDegree ≤ n) {X : Finset (Fin 2 → K)} (hcard : n + 1 ≤ X.card)
    (hX : ∀ A ∈ X, A 1 = 0) (hpX : ∀ A ∈ X, MvPolynomial.eval A p = 0) :
    MvPolynomial.X 1 ∣ p := by
  classical
  let e : K[X][Y] ≃ₐ[K] MvPolynomial (Fin 2) K := Polynomial.Bivariate.equivMvPolynomial K
  let q : K[X][Y] := e.symm p
  have heq : e q = p := e.apply_symm_apply p
  have hq0 : q.coeff 0 = 0 := by
    let S : Finset K := X.image (fun A ↦ A 0)
    have hS_inj : Set.InjOn (fun A : Fin 2 → K ↦ A 0) X := by
      intro A hA B hB hab
      ext i; fin_cases i
      · exact hab
      · simp [hX A hA, hX B hB]
    have hS_card : n + 1 ≤ S.card := by
      rw [Finset.card_image_of_injOn hS_inj]; exact hcard
    have hdeg_q0 : (q.coeff 0).natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hcm : (q.coeff 0).coeff m = p.coeff (Finsupp.single 0 m) := by
        rw [← heq]
        clear heq
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp [ha, hb]
        | monomial k c =>
          rw [Polynomial.coeff_monomial_apply]
          by_cases hk : k = 0
          · subst hk
            simp only [↓reduceIte]
            induction c using Polynomial.induction_on' with
            | add u v hu hv => simp [hu, hv]
            | monomial d r =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul_X_pow,
                ← Polynomial.C_mul_X_pow_eq_monomial]
              simp only [pow_zero, mul_one, Polynomial.C_eq_algebraMap, Polynomial.algebraMap_eq]
              have hmono : e (Polynomial.C (Polynomial.C r * Polynomial.X ^ d)) =
                  MvPolynomial.C r * MvPolynomial.X 0 ^ d := by
                simp [e]
              change (if m = d then r else 0) =
                (e (Polynomial.C (Polynomial.C r * Polynomial.X ^ d))).coeff (Finsupp.single 0 m)
              rw [hmono]
              have hsingle : Finsupp.single (0 : Fin 2) m =
                  Finsupp.single 0 m + Finsupp.single 1 0 := by simp
              rw [hsingle, MvPolynomial.coeff_C_mul, ← mul_one (MvPolynomial.X 0 ^ d),
                ← pow_zero (MvPolynomial.X 1 : MvPolynomial (Fin 2) K),
                MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
              by_cases hdm : m = d
              · subst hdm
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), mul_one]
              · have hdm' : d ≠ m := Ne.symm hdm
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdm),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hdm'), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), Polynomial.coeff_zero]
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              Polynomial.Bivariate.equivMvPolynomial_X]
            induction c using Polynomial.induction_on' with
            | add u v hu hv =>
              simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, add_apply]
              rw [← hu, ← hv, add_zero]
            | monomial d r =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
                map_mul, map_pow, Polynomial.Bivariate.equivMvPolynomial_C_C,
                Polynomial.Bivariate.equivMvPolynomial_C_X, mul_assoc, MvPolynomial.coeff_C_mul]
              have hsingle : Finsupp.single (0 : Fin 2) m =
                  Finsupp.single 0 m + Finsupp.single 1 0 := by simp
              rw [hsingle, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow,
                ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hk), mul_zero]
      rw [hcm]
      refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have hdeg_s : (Finsupp.single (0 : Fin 2) m).degree = m := by simp
      rw [← Finsupp.degree_apply]
      exact (hp.trans_lt hm).trans_eq hdeg_s.symm
    have heval_eq : MvPolynomial.aeval (R := K) (S₁ := Polynomial K)
        (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) p = q.coeff 0 := by
      rw [← heq]
      clear heq hdeg_q0
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.Bivariate.equivMvPolynomial_X]
        simp only [map_mul, map_pow, MvPolynomial.aeval_X]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte]
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          induction c using Polynomial.induction_on' with
          | add u v hu hv => simp [hu, hv]
          | monomial d r =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]
            simp [e]
        · rw [zero_pow hk0, mul_zero, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk0)]
    by_contra hne
    have hsub : S ⊆ (q.coeff 0).roots.toFinset := by
      intro t ht
      obtain ⟨A, hAX, rfl⟩ := Finset.mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hev_pt : (q.coeff 0).eval (A 0) = MvPolynomial.eval A p := by
        rw [← heval_eq, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
          MvPolynomial.aeval_eq_eval]
        refine congrArg (fun f : Fin 2 → K ↦ MvPolynomial.eval f p) ?_
        ext i; fin_cases i
        · simp
        · simp [hX A hAX]
      rw [hev_pt]
      exact hpX A hAX
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hroots := (Polynomial.card_roots' (q.coeff 0)).trans hdeg_q0
    omega
  have hXdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hq0
  have h1 := map_dvd e hXdvd
  simpa [e, q] using h1

/-- **Line division**: if a line `l` (`l.totalDegree = 1`) passes through at least `n + 1` distinct
nodes of `X` and `p ∈ Π_n` vanishes on `X`, then `l` divides `p` in `K[x, y]`. -/
theorem dvd_of_eval_eq_zero_on_line {n : ℕ} {l p : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) (hp : p.totalDegree ≤ n)
    {X : Finset (Fin 2 → K)} (hcard : n + 1 ≤ X.card)
    (hlX : ∀ A ∈ X, MvPolynomial.eval A l = 0)
    (hpX : ∀ A ∈ X, MvPolynomial.eval A p = 0) :
    l ∣ p := by
  classical
  obtain ⟨a, b, c, hab, rfl⟩ := line_coeffs hl
  by_cases hb : b ≠ 0
  · let φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![MvPolynomial.X 0,
        MvPolynomial.C b⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 -
          MvPolynomial.C c)]
    let ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![MvPolynomial.X 0,
        MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
          MvPolynomial.C c]
    have hψφ : ψ.comp φ = AlgHom.id K _ := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i
      · simp [φ, ψ]
      · simp only [AlgHom.coe_comp, Function.comp_apply, φ, MvPolynomial.aeval_X,
          ψ, AlgHom.id_apply]
        have hcb : (MvPolynomial.C b⁻¹ : MvPolynomial (Fin 2) K) * MvPolynomial.C b = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hb, map_one]
        calc MvPolynomial.aeval
                ![MvPolynomial.X 0,
                  MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
                    MvPolynomial.C c]
                (MvPolynomial.C b⁻¹ *
                  (MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C c))
            = (MvPolynomial.C b⁻¹ : MvPolynomial (Fin 2) K) *
                (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
                  MvPolynomial.C c - MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C c) := by
              simp
          _ = (MvPolynomial.C b⁻¹ * MvPolynomial.C b) * MvPolynomial.X 1 := by ring
          _ = MvPolynomial.X 1 := by rw [hcb, one_mul]
    have hφ_deg : (φ p).totalDegree ≤ n := by
      refine totalDegree_aeval_linear_le _ (fun i ↦ ?_) hp
      fin_cases i
      · exact (MvPolynomial.totalDegree_X 0).le
      · refine (totalDegree_C_mul_le _ _).trans ?_
        refine (MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ((MvPolynomial.totalDegree_C c).le.trans (by omega)))
        refine (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (MvPolynomial.totalDegree_X 1).le ?_)
        exact (totalDegree_C_mul_le _ _).trans (MvPolynomial.totalDegree_X 0).le
    have hT_inj : Function.Injective (fun A : Fin 2 → K ↦ ![A 0, a * A 0 + b * A 1 + c]) := by
      intro A B h
      have h0 : A 0 = B 0 := congrFun h 0
      have h1 : a * A 0 + b * A 1 + c = a * B 0 + b * B 1 + c := congrFun h 1
      have hA1 : A 1 = B 1 := by
        apply mul_left_cancel₀ hb
        rw [h0] at h1
        linear_combination h1
      ext i; fin_cases i <;> assumption
    let Y : Finset (Fin 2 → K) := X.image (fun A ↦ ![A 0, a * A 0 + b * A 1 + c])
    have hY_card : n + 1 ≤ Y.card := by
      rw [Finset.card_image_of_injective X hT_inj]; exact hcard
    have hY1 : ∀ B ∈ Y, B 1 = 0 := by
      intro B hB
      obtain ⟨A, hAX, rfl⟩ := Finset.mem_image.mp hB
      simpa using hlX A hAX
    have hφY : ∀ B ∈ Y, MvPolynomial.eval B (φ p) = 0 := by
      intro B hB
      obtain ⟨A, hAX, rfl⟩ := Finset.mem_image.mp hB
      rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
      have hev : (MvPolynomial.aeval ![A 0, a * A 0 + b * A 1 + c]).comp φ =
          MvPolynomial.aeval A := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        fin_cases i
        · simp [φ]
        · simp only [AlgHom.coe_comp, Function.comp_apply, φ, MvPolynomial.aeval_X]
          change MvPolynomial.aeval ![A 0, a * A 0 + b * A 1 + c]
              (MvPolynomial.C b⁻¹ *
                (MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C c)) =
            A 1
          simp only [map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply]
          field_simp [hb]
          ring
      rw [hev, MvPolynomial.aeval_eq_eval]
      exact hpX A hAX
    have hdvd : MvPolynomial.X 1 ∣ φ p := dvd_X1_of_eval_zero hφ_deg hY_card hY1 hφY
    have hψ_dvd := map_dvd ψ hdvd
    have hψp : ψ (φ p) = p := congrArg (fun f ↦ f p) hψφ
    have hψX1 : ψ (MvPolynomial.X 1) =
        MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
          MvPolynomial.C c := by
      simp [ψ]
    rwa [hψp, hψX1] at hψ_dvd
  · have ha : a ≠ 0 := by rcases hab with ha | hb' <;> [exact ha; exact absurd hb' hb]
    push Not at hb
    subst hb
    let φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![MvPolynomial.C a⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C c),
        MvPolynomial.X 0]
    let ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![MvPolynomial.X 1,
        MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c]
    have hψφ : ψ.comp φ = AlgHom.id K _ := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, φ, MvPolynomial.aeval_X,
          ψ, AlgHom.id_apply]
        have hca : (MvPolynomial.C a⁻¹ : MvPolynomial (Fin 2) K) * MvPolynomial.C a = 1 := by
          rw [← map_mul, inv_mul_cancel₀ ha, map_one]
        calc MvPolynomial.aeval
                ![MvPolynomial.X 1, MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c]
                (MvPolynomial.C a⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C c))
            = (MvPolynomial.C a⁻¹ : MvPolynomial (Fin 2) K) *
                (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c - MvPolynomial.C c) := by
              simp
          _ = (MvPolynomial.C a⁻¹ * MvPolynomial.C a) * MvPolynomial.X 0 := by ring
          _ = MvPolynomial.X 0 := by rw [hca, one_mul]
      · simp [φ, ψ]
    have hφ_deg : (φ p).totalDegree ≤ n := by
      refine totalDegree_aeval_linear_le _ (fun i ↦ ?_) hp
      fin_cases i
      · refine (totalDegree_C_mul_le _ _).trans ?_
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (MvPolynomial.totalDegree_X 1).le
            ((MvPolynomial.totalDegree_C c).le.trans (by omega)))
      · exact (MvPolynomial.totalDegree_X 0).le
    have hT_inj : Function.Injective (fun A : Fin 2 → K ↦ ![A 1, a * A 0 + c]) := by
      intro A B h
      have h0 : A 1 = B 1 := congrFun h 0
      have h1 : a * A 0 + c = a * B 0 + c := congrFun h 1
      have hA0 : A 0 = B 0 := mul_left_cancel₀ ha (by linear_combination h1)
      ext i; fin_cases i <;> assumption
    let Y : Finset (Fin 2 → K) := X.image (fun A ↦ ![A 1, a * A 0 + c])
    have hY_card : n + 1 ≤ Y.card := by
      rw [Finset.card_image_of_injective X hT_inj]; exact hcard
    have hY1 : ∀ B ∈ Y, B 1 = 0 := by
      intro B hB
      obtain ⟨A, hAX, rfl⟩ := Finset.mem_image.mp hB
      simpa using hlX A hAX
    have hφY : ∀ B ∈ Y, MvPolynomial.eval B (φ p) = 0 := by
      intro B hB
      obtain ⟨A, hAX, rfl⟩ := Finset.mem_image.mp hB
      rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
      have hev : (MvPolynomial.aeval ![A 1, a * A 0 + c]).comp φ = MvPolynomial.aeval A := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        fin_cases i
        · simp only [AlgHom.coe_comp, Function.comp_apply, φ, MvPolynomial.aeval_X]
          change MvPolynomial.aeval ![A 1, a * A 0 + c]
              (MvPolynomial.C a⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C c)) = A 0
          simp only [map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Algebra.algebraMap_self, RingHom.id_apply]
          change a⁻¹ * (![A 1, a * A 0 + c] 1 - c) = A 0
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [ha]
          ring
        · simp [φ]
      rw [hev, MvPolynomial.aeval_eq_eval]
      exact hpX A hAX
    have hdvd : MvPolynomial.X 1 ∣ φ p := dvd_X1_of_eval_zero hφ_deg hY_card hY1 hφY
    have hψ_dvd := map_dvd ψ hdvd
    have hψp : ψ (φ p) = p := congrArg (fun f ↦ f p) hψφ
    have hψX1 : ψ (MvPolynomial.X 1) =
        MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C 0 * MvPolynomial.X 1 +
          MvPolynomial.C c := by
      simp [ψ]
    rwa [hψp, hψX1] at hψ_dvd

/-- Degree-bounded quotient from line division: if a line `l` divides `p ∈ Π_n`, then either
`n ≥ 1` and `p = l * r` with `r ∈ Π_{n - 1}`, or `n = 0` and `p = 0`. -/
theorem exists_mul_restrictTotalDegree_of_eval_eq_zero_on_line {n : ℕ}
    {l p : MvPolynomial (Fin 2) K} (hl : IsLine K l) (hp : p.totalDegree ≤ n)
    {X : Finset (Fin 2 → K)} (hcard : n + 1 ≤ X.card)
    (hlX : ∀ A ∈ X, MvPolynomial.eval A l = 0)
    (hpX : ∀ A ∈ X, MvPolynomial.eval A p = 0) :
    ∃ r : MvPolynomial (Fin 2) K, r.totalDegree ≤ n - 1 ∧ p = l * r := by
  obtain ⟨r, rfl⟩ := dvd_of_eval_eq_zero_on_line hl hp hcard hlX hpX
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, by simp, rfl⟩
  · have hl0 : l ≠ 0 := hl.ne_zero
    have hdeg : l.totalDegree + r.totalDegree ≤ n := by
      rwa [← MvPolynomial.totalDegree_mul_of_isDomain hl0 hr0]
    have hl1 : l.totalDegree = 1 := hl
    exact ⟨r, by omega, rfl⟩

/-- Multiplication by a nonzero polynomial `q` of degree `k ≤ n` embeds `Π_{n - k}` into
`vanishingSubspace K n X` when `X ⊆ {q = 0}`. -/
private noncomputable def mulVanishingMap {n k : ℕ} (hk : k ≤ n) {q : MvPolynomial (Fin 2) K}
    (hq_deg : q.totalDegree ≤ k) {X : Finset (Fin 2 → K)}
    (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    MvPolynomial.restrictTotalDegree (Fin 2) K (n - k) →ₗ[K] vanishingSubspace K n X where
  toFun r :=
    ⟨⟨q * r.val, (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mpr <|
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        have hr_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) (n - k) r.val).mp r.property
        omega⟩,
      (mem_vanishingSubspace_iff K).mpr fun A hA ↦ by
        simp [hqX A hA]⟩
  map_add' r s := Subtype.ext (Subtype.ext (mul_add q r.val s.val))
  map_smul' c r := Subtype.ext (Subtype.ext (by
    change q * (c • r.val) = c • (q * r.val)
    simp [MvPolynomial.smul_eq_C_mul]; ring))

private lemma mulVanishingMap_injective {n k : ℕ} (hk : k ≤ n) {q : MvPolynomial (Fin 2) K}
    (hq_ne : q ≠ 0) (hq_deg : q.totalDegree ≤ k) {X : Finset (Fin 2 → K)}
    (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    Function.Injective (mulVanishingMap hk hq_deg hqX) := by
  intro r s hrs
  apply Subtype.ext
  have hmul : q * r.val = q * s.val := congrArg (fun z ↦ (z.val : MvPolynomial (Fin 2) K)) hrs
  exact mul_left_cancel₀ hq_ne hmul

/-- Any `n`-independent subset lying on an algebraic curve `q = 0` of total degree `≤ k ≤ n` has
at most `d(n, k)` nodes. -/
theorem card_subset_curve_le_of_totalDegree_le {n k : ℕ} (hk : k ≤ n)
    {q : MvPolynomial (Fin 2) K} (hq_ne : q ≠ 0) (hq_deg : q.totalDegree ≤ k)
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    X.card ≤ curveNodeBound n k := by
  have hinj := mulVanishingMap_injective hk hq_ne hq_deg hqX
  have hfin_le : finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K (n - k)) ≤
      finrank K (vanishingSubspace K n X) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_restrictTotalDegree_fin_two, hX.finrank_vanishingSubspace] at hfin_le
  have hcard := hX.card_le
  have hbound : curveNodeBound n k = planePolyDim n - planePolyDim (n - k) := curveNodeBound_def n k
  have hle_dim : planePolyDim (n - k) ≤ planePolyDim n :=
    planePolyDim_strictMono.monotone (Nat.sub_le n k)
  omega

/-- Any `n`-independent subset lying on an algebraic curve `q = 0` of exact total degree `k ≤ n`
has at most `d(n, k)` nodes. -/
theorem card_subset_curve_le {n k : ℕ} (hk : k ≤ n) {q : MvPolynomial (Fin 2) K}
    (hq_ne : q ≠ 0) (hq_deg : q.totalDegree = k) {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    X.card ≤ curveNodeBound n k :=
  card_subset_curve_le_of_totalDegree_le hk hq_ne hq_deg.le hX hqX

/-- Every maximal curve `μ` of degree `k ≤ n` for an `n`-independent node set is squarefree in
`K[x, y]`. -/
theorem IsMaximalCurve.squarefree {n k : ℕ} {X : Finset (Fin 2 → K)}
    {μ : MvPolynomial (Fin 2) K} (hμ : IsMaximalCurve K n k X μ) :
    Squarefree μ := by
  classical
  rcases hμ with ⟨hk, hX, _, hμ_ne, hμ_deg, hcard⟩
  intro f hf_sq
  by_contra hf_not_unit
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hf_sq
    exact hμ_ne (zero_dvd_iff.mp hf_sq)
  have hf_deg_pos : 0 < f.totalDegree := by
    by_contra h0
    have hdeg0 : f.totalDegree = 0 := by omega
    exact hf_not_unit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hf_ne).mpr hdeg0)
  obtain ⟨g, hg⟩ := hf_sq
  have hqg : μ = f * (f * g) := by rw [hg, mul_assoc]
  let q := f * g
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (by rwa [← hqg])
  have hq_deg : q.totalDegree < k := by
    have := MvPolynomial.totalDegree_mul_of_isDomain hf_ne hq_ne
    rw [← hqg, hμ_deg] at this
    omega
  have hk_pos : 1 ≤ k := by omega
  let Y := X.filter (fun A ↦ MvPolynomial.eval A μ = 0)
  have hY_card : Y.card = curveNodeBound n k := by
    rw [← natCard_subtype_eq_card_filter X (fun A ↦ MvPolynomial.eval A μ = 0)]
    exact hcard
  have hY_ind : IsIndependent K n Y := hX.subset (Finset.filter_subset _ _)
  have hqY : ∀ A ∈ Y, MvPolynomial.eval A q = 0 := by
    intro A hA
    have hμA : MvPolynomial.eval A μ = 0 := (Finset.mem_filter.mp hA).2
    have hqA : MvPolynomial.eval A (f * (f * g)) = 0 := by rwa [← hqg]
    simp only [map_mul, mul_eq_zero] at hqA
    rcases hqA with hf0 | hfg0
    · change MvPolynomial.eval A (f * g) = 0
      simp [hf0]
    · change MvPolynomial.eval A (f * g) = 0
      rcases hfg0 with hf0 | hg0
      · simp [hf0]
      · simp [hg0]
  have hY_le : Y.card ≤ curveNodeBound n (k - 1) :=
    card_subset_curve_le_of_totalDegree_le (by omega) hq_ne (by omega) hY_ind hqY
  have hlt : curveNodeBound n (k - 1) < curveNodeBound n k :=
    curveNodeBound_strictMonoOn n (by simp; omega) (by simp; omega) (by omega)
  omega

/-- A subset `X` of cardinality `d(n, k)` on a degree-`k` curve `q` (`k ≤ n`) is `n`-independent
iff every `p ∈ Π_n` vanishing on `X` is divisible by `q`. -/
theorem isIndependent_curve_iff_forall_dvd {n k : ℕ} (hk : k ≤ n)
    {q : MvPolynomial (Fin 2) K} (hq_ne : q ≠ 0) (hq_deg : q.totalDegree = k)
    {X : Finset (Fin 2 → K)} (hcard : X.card = curveNodeBound n k)
    (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    IsIndependent K n X ↔
      ∀ p : MvPolynomial (Fin 2) K, p.totalDegree ≤ n →
        (∀ A ∈ X, MvPolynomial.eval A p = 0) → q ∣ p := by
  classical
  let φ := mulVanishingMap hk hq_deg.le hqX
  have hinj : Function.Injective φ := mulVanishingMap_injective hk hq_ne hq_deg.le hqX
  have hdim_dom : finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K (n - k)) =
      planePolyDim (n - k) := finrank_restrictTotalDegree_fin_two K (n - k)
  constructor
  · intro hX p hp hpX
    have hdim_cod : finrank K (vanishingSubspace K n X) = planePolyDim (n - k) := by
      rw [hX.finrank_vanishingSubspace, hcard, planePolyDim_sub_curveNodeBound]
    let _ : AddCommGroup ↥(MvPolynomial.restrictTotalDegree (Fin 2) K (n - k)) :=
      Submodule.addCommGroup _
    let _ : AddCommGroup ↥(vanishingSubspace K n X) :=
      Submodule.addCommGroup _
    have hsurj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hdim_dom.trans hdim_cod.symm)).mp hinj
    let p_sub : vanishingSubspace K n X :=
      ⟨⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p).mpr hp⟩,
        (mem_vanishingSubspace_iff K).mpr hpX⟩
    obtain ⟨r, hr⟩ := hsurj p_sub
    have hmul : q * r.val = p := congrArg (fun z ↦ (z.val : MvPolynomial (Fin 2) K)) hr
    exact ⟨r.val, hmul.symm⟩
  · intro hdvd
    have hsurj : Function.Surjective φ := by
      intro p_sub
      have hp_deg : p_sub.val.val.totalDegree ≤ n :=
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p_sub.val.val).mp p_sub.val.property
      have hpX : ∀ A ∈ X, MvPolynomial.eval A p_sub.val.val = 0 :=
        (mem_vanishingSubspace_iff K).mp p_sub.property
      obtain ⟨r, hr⟩ := hdvd p_sub.val.val hp_deg hpX
      have hr_deg : r.totalDegree ≤ n - k := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hq_ne hr0
          rw [← hr, hq_deg] at hdeg
          omega
      refine ⟨⟨r, (MvPolynomial.mem_restrictTotalDegree (Fin 2) (n - k) r).mpr hr_deg⟩, ?_⟩
      ext1; ext1
      exact hr.symm
    have hdim_cod : finrank K (vanishingSubspace K n X) = planePolyDim (n - k) := by
      rw [← hdim_dom, ← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)]
    obtain ⟨Y, hYX, hY_ind, hY_dim⟩ := exists_maxIndependent_subset n X
    have hY_card : Y.card = curveNodeBound n k := by
      rw [hdim_cod] at hY_dim
      have hY_le := hY_ind.card_le
      have hle_dim : planePolyDim (n - k) ≤ planePolyDim n :=
        planePolyDim_strictMono.monotone (Nat.sub_le n k)
      rw [curveNodeBound_def]
      omega
    have hYX_eq : Y = X := Finset.eq_of_subset_of_card_le hYX (by omega)
    rwa [← hYX_eq]

/-- Over an `n`-poised set `X`, a polynomial `μ` of exact degree `k ≤ n` is a maximal curve iff `μ`
divides the unique `n`-fundamental polynomial of every node in `X` outside `{μ = 0}`. -/
theorem IsPoised.isMaximalCurve_iff_forall_dvd {n k : ℕ} (hk : k ≤ n)
    {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) {μ : MvPolynomial (Fin 2) K}
    (hμ_ne : μ ≠ 0) (hμ_deg : μ.totalDegree = k) :
    IsMaximalCurve K n k X μ ↔
      ∀ A ∈ X, MvPolynomial.eval A μ ≠ 0 → μ ∣ fundamentalPoly n X A := by
  classical
  let Y := X.filter (fun A ↦ MvPolynomial.eval A μ = 0)
  let Z := X.filter (fun A ↦ MvPolynomial.eval A μ ≠ 0)
  have hdisj : Disjoint Y Z := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  have hunion : Y ∪ Z = X := by
    ext A
    simp only [Y, Z, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsum_card : Y.card + Z.card = planePolyDim n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hX.card_eq]
  have hY_ind : IsIndependent K n Y := hX.isIndependent.subset (Finset.filter_subset _ _)
  have hY_le : Y.card ≤ curveNodeBound n k :=
    card_subset_curve_le hk hμ_ne hμ_deg hY_ind (fun A hA ↦ (Finset.mem_filter.mp hA).2)
  have hY_natCard : Nat.card {A : X // MvPolynomial.eval A.val μ = 0} = Y.card :=
    natCard_subtype_eq_card_filter X (fun A ↦ MvPolynomial.eval A μ = 0)
  constructor
  · rintro ⟨_, _, _, _, _, hcard_eq⟩ A hAX hμA
    have hY_card : Y.card = curveNodeBound n k := hY_natCard.symm.trans hcard_eq
    have hcrit := (isIndependent_curve_iff_forall_dvd hk hμ_ne hμ_deg hY_card
      (fun B hB ↦ (Finset.mem_filter.mp hB).2)).mp hY_ind
    have hspec := hX.fundamentalPoly_spec hAX
    refine hcrit (fundamentalPoly n X A)
      ((MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp hspec.2.1) fun B hBY ↦ ?_
    obtain ⟨hBX, hμB⟩ := Finset.mem_filter.mp hBY
    have hBA : B ≠ A := by rintro rfl; exact hμA hμB
    exact hspec.2.2.2 B hBX hBA
  · intro hdvd
    choose r hr using fun A : Z ↦ hdvd A.val (Finset.mem_filter.mp A.property).1
        (Finset.mem_filter.mp A.property).2
    have hr_deg : ∀ A : Z, r A ∈ MvPolynomial.restrictTotalDegree (Fin 2) K (n - k) := by
      intro A
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hspec := hX.fundamentalPoly_spec (Finset.mem_filter.mp A.property).1
      have hfp_deg : (fundamentalPoly n X A.val).totalDegree ≤ n :=
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp hspec.2.1
      have hr0 : r A ≠ 0 := by
        rintro h0
        have h1 := hspec.2.2.1
        rw [hr A, h0, mul_zero, map_zero] at h1
        exact zero_ne_one h1
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hμ_ne hr0
      rw [← hr A, hμ_deg] at hmul
      omega
    have hr_lin : LinearIndependent K (fun A : Z ↦
        (⟨r A, hr_deg A⟩ : MvPolynomial.restrictTotalDegree (Fin 2) K (n - k))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum A
      have hsum_poly : μ * (∑ B : Z, c B • r B) = 0 := by
        have hval := congrArg Subtype.val hsum
        simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul,
          Submodule.coe_zero] at hval
        simp only [MvPolynomial.smul_eq_C_mul]
        rw [hval, mul_zero]
      rw [Finset.mul_sum] at hsum_poly
      have hsum_fp : (∑ B : Z, c B • fundamentalPoly n X B.val) = 0 := by
        calc ∑ B : Z, c B • fundamentalPoly n X B.val
            = ∑ B : Z, μ * (MvPolynomial.C (c B) * r B) := by
                refine Finset.sum_congr rfl fun B _ ↦ ?_
                rw [hr B, MvPolynomial.smul_eq_C_mul]; ring
          _ = 0 := by simpa [MvPolynomial.smul_eq_C_mul] using hsum_poly
      have hevA := congrArg (MvPolynomial.eval A.val) hsum_fp
      rw [map_sum, map_zero] at hevA
      rw [Finset.sum_eq_single A] at hevA
      · have hspecA := hX.fundamentalPoly_spec (Finset.mem_filter.mp A.property).1
        simpa [MvPolynomial.smul_eq_C_mul, hspecA.2.2.1] using hevA
      · intro B _ hBA
        have hspecB := hX.fundamentalPoly_spec (Finset.mem_filter.mp B.property).1
        have hAB : A.val ≠ B.val := fun h ↦ hBA (Subtype.ext h.symm)
        simp [MvPolynomial.smul_eq_C_mul, hspecB.2.2.2 A.val
            (Finset.mem_filter.mp A.property).1 hAB]
      · intro hA; exact absurd (Finset.mem_univ A) hA
    have hZ_le : Z.card ≤ planePolyDim (n - k) := by
      have hcard_le := hr_lin.fintype_card_le_finrank
      rw [Fintype.card_coe, finrank_restrictTotalDegree_fin_two] at hcard_le
      exact hcard_le
    have hY_ge : curveNodeBound n k ≤ Y.card := by
      rw [curveNodeBound_def]
      omega
    have hY_eq : Y.card = curveNodeBound n k := le_antisymm hY_le hY_ge
    refine ⟨hk, hX.isIndependent, ?_, hμ_ne, hμ_deg, ?_⟩
    · rw [← hY_eq]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · rw [hY_natCard, hY_eq]

end LineAndCurveBounds

section AlgClosedCurveExtension

variable {K : Type*} [Field K]

open scoped Polynomial Polynomial.Bivariate in
private lemma eval_equivMvPolynomial (p : K[X][Y]) (x y : K) :
    MvPolynomial.eval ![x, y] (Polynomial.Bivariate.equivMvPolynomial K p) = p.evalEval x y := by
  rw [← Polynomial.coe_aevalAeval_eq_evalEval]
  have hcomp :
      (MvPolynomial.aeval ![x, y]).comp (Polynomial.Bivariate.equivMvPolynomial K).toAlgHom =
        Polynomial.aevalAeval x y := by
    refine Polynomial.algHom_ext' (by ext; simp) (by simp)
  simpa [MvPolynomial.aeval_eq_eval] using congrArg (fun φ : K[X][Y] →ₐ[K] K ↦ φ p) hcomp

open scoped Polynomial Polynomial.Bivariate in
private lemma exists_infinite_zeros_of_deg_pos [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} (hf : 1 ≤ f.totalDegree) :
    Set.Infinite {A : Fin 2 → K | MvPolynomial.eval A f = 0} := by
  classical
  let e : K[X][Y] ≃ₐ[K] MvPolynomial (Fin 2) K := Polynomial.Bivariate.equivMvPolynomial K
  let q : K[X][Y] := e.symm f
  have hfe : e q = f := e.apply_symm_apply f
  by_cases hq_deg : 0 < q.natDegree
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hq_deg
      omega
    have hlead_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    let bad : Finset K := q.leadingCoeff.roots.toFinset
    let S : Set K := Set.univ \ (bad : Set K)
    have hS_inf : S.Infinite := Set.Infinite.sdiff Set.infinite_univ bad.finite_toSet
    have hy_ex : ∀ x ∈ S, ∃ y : K, (q.map (Polynomial.evalRingHom x)).eval y = 0 := by
      intro x hx
      have hx_not_bad : x ∉ bad := fun hmem ↦ hx.2 hmem
      have hcoeff_ne : q.leadingCoeff.eval x ≠ 0 := by
        intro h0
        apply hx_not_bad
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hlead_ne, Polynomial.IsRoot]
        exact h0
      have hdeg_map : (q.map (Polynomial.evalRingHom x)).natDegree = q.natDegree :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using hcoeff_ne)
      have hdeg_ne : (q.map (Polynomial.evalRingHom x)).degree ≠ 0 :=
        Polynomial.degree_ne_of_natDegree_ne (by rw [hdeg_map]; exact hq_deg.ne')
      exact IsAlgClosed.exists_root _ hdeg_ne
    let y : K → K := fun x ↦ if hx : x ∈ S then Classical.choose (hy_ex x hx) else 0
    let φ : K → (Fin 2 → K) := fun x ↦ ![x, y x]
    have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ congrFun h 0
    refine Set.Infinite.mono ?_ (hS_inf.image hφ_inj.injOn)
    rintro _ ⟨x, hx, rfl⟩
    change MvPolynomial.eval ![x, y x] f = 0
    rw [← hfe, eval_equivMvPolynomial, ← Polynomial.map_evalRingHom_eval]
    have hyx : (q.map (Polynomial.evalRingHom x)).eval (y x) = 0 := by
      dsimp only [y]
      split_ifs
      exact Classical.choose_spec (hy_ex x hx)
    exact hyx
  · have hq_deg0 : q.natDegree = 0 := by omega
    let c : K[X] := q.coeff 0
    have hqc : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hc_deg : c.natDegree ≠ 0 := by
      intro hc0
      obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hc0
      have hfC : f = MvPolynomial.C r := by
        rw [← hfe, hqc, ← hr, Polynomial.Bivariate.equivMvPolynomial_C_C]
      have hf0 : f.totalDegree = 0 := by rw [hfC]; exact MvPolynomial.totalDegree_C _
      omega
    have hc_deg_ne : c.degree ≠ 0 := Polynomial.degree_ne_of_natDegree_ne hc_deg
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root c hc_deg_ne
    let ψ : K → (Fin 2 → K) := fun t ↦ ![x₀, t]
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦ congrFun h 1
    refine Set.Infinite.mono ?_ (Set.infinite_univ.image hψ_inj.injOn)
    rintro _ ⟨t, _, rfl⟩
    change MvPolynomial.eval ![x₀, t] f = 0
    rw [← hfe, hqc, eval_equivMvPolynomial, Polynomial.evalEval_C]
    exact hx₀

open scoped Polynomial Polynomial.Bivariate in
private lemma finite_fst_common_zeros_of_irreducible
    {w g : MvPolynomial (Fin 2) K} (hw : Irreducible w) (hdvd : ¬ w ∣ g) :
    ∃ S₀ : Finset K, ∀ A : Fin 2 → K,
      MvPolynomial.eval A w = 0 → MvPolynomial.eval A g = 0 → A 0 ∈ S₀ := by
  classical
  let e : K[X][Y] ≃ₐ[K] MvPolynomial (Fin 2) K := Polynomial.Bivariate.equivMvPolynomial K
  let w₁ : K[X][Y] := e.symm w
  let g₁ : K[X][Y] := e.symm g
  have hw₁ : Irreducible w₁ := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hw
  have hdvd₁ : ¬ w₁ ∣ g₁ := fun h ↦ hdvd (by simpa [w₁, g₁, e] using map_dvd e h)
  by_cases hw₁_deg : w₁.natDegree = 0
  · let c : K[X] := w₁.coeff 0
    have hwc : w₁ = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hw₁_deg
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hw₁.ne_zero
      rw [hwc, h0, Polynomial.C_0]
    refine ⟨c.roots.toFinset, fun A hwA _ ↦ ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hc_ne, Polynomial.IsRoot]
    have hA : A = ![A 0, A 1] := by ext i; fin_cases i <;> rfl
    rw [hA, ← e.apply_symm_apply w] at hwA
    change MvPolynomial.eval ![A 0, A 1] (e w₁) = 0 at hwA
    rwa [eval_equivMvPolynomial, hwc, Polynomial.evalEval_C] at hwA
  · have hw₁_prim : w₁.IsPrimitive := hw₁.isPrimitive hw₁_deg
    let F := RatFunc K
    let φ : K[X] →+* F := algebraMap K[X] F
    have hinj : Function.Injective φ := IsFractionRing.injective K[X] F
    let wF : Polynomial F := w₁.map φ
    let gF : Polynomial F := g₁.map φ
    have hwF : Irreducible wF := hw₁_prim.irreducible_iff_irreducible_map_fraction_map.mp hw₁
    have hndvdF : ¬ wF ∣ gF :=
      fun h ↦ hdvd₁ ((hw₁_prim.dvd_iff_fraction_map_dvd_fraction_map F).mpr h)
    have hcop : IsCoprime wF gF := hwF.coprime_iff_not_dvd.mpr hndvdF
    have hresF_ne : Polynomial.resultant wF gF ≠ 0 := Polynomial.resultant_ne_zero wF gF hcop
    let R₀ : K[X] := Polynomial.resultant w₁ g₁
    have hres_map : Polynomial.resultant wF gF = φ R₀ := by
      have hdw : wF.natDegree = w₁.natDegree := Polynomial.natDegree_map_eq_of_injective hinj w₁
      have hdg : gF.natDegree = g₁.natDegree := Polynomial.natDegree_map_eq_of_injective hinj g₁
      change Polynomial.resultant (w₁.map φ) (g₁.map φ) wF.natDegree gF.natDegree = φ R₀
      rw [hdw, hdg, Polynomial.resultant_map_map]
    have hR₀_ne : R₀ ≠ 0 := fun h0 ↦ hresF_ne (by rw [hres_map, h0, map_zero])
    obtain ⟨P, Q, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant w₁ g₁ le_rfl le_rfl
      (Or.inl hw₁_deg)
    refine ⟨R₀.roots.toFinset, fun A hwA hgA ↦ ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR₀_ne, Polynomial.IsRoot]
    have hA : A = ![A 0, A 1] := by ext i; fin_cases i <;> rfl
    have hw_ev : w₁.evalEval (A 0) (A 1) = 0 := by
      have htmp := hwA
      rw [hA, ← e.apply_symm_apply w] at htmp
      change MvPolynomial.eval ![A 0, A 1] (e w₁) = 0 at htmp
      rwa [eval_equivMvPolynomial] at htmp
    have hg_ev : g₁.evalEval (A 0) (A 1) = 0 := by
      have htmp := hgA
      rw [hA, ← e.apply_symm_apply g] at htmp
      change MvPolynomial.eval ![A 0, A 1] (e g₁) = 0 at htmp
      rwa [eval_equivMvPolynomial] at htmp
    have hcomb := congrArg (Polynomial.evalEval (A 0) (A 1)) hbez
    rw [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_mul,
      hw_ev, hg_ev, zero_mul, zero_mul, add_zero, Polynomial.evalEval_C] at hcomb
    exact hcomb.symm

private lemma finite_common_zeros_of_irreducible
    {w g : MvPolynomial (Fin 2) K} (hw : Irreducible w) (hdvd : ¬ w ∣ g) :
    Set.Finite {A : Fin 2 → K | MvPolynomial.eval A w = 0 ∧ MvPolynomial.eval A g = 0} := by
  classical
  obtain ⟨S₀, hS₀⟩ := finite_fst_common_zeros_of_irreducible hw hdvd
  let sw : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  have hw' : Irreducible (sw w) := (MulEquiv.irreducible_iff sw.toMulEquiv).mpr hw
  have hdvd' : ¬ sw w ∣ sw g := fun h ↦ hdvd (by simpa using map_dvd sw.symm h)
  obtain ⟨S₁, hS₁⟩ := finite_fst_common_zeros_of_irreducible hw' hdvd'
  let S : Finset (Fin 2 → K) := (S₀ ×ˢ S₁).image (fun p : K × K ↦ ![p.1, p.2])
  refine S.finite_toSet.subset fun A hA ↦ ?_
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(A 0, A 1), Finset.mem_product.mpr ⟨hS₀ A hA.1 hA.2, ?_⟩, by ext i; fin_cases i <;> rfl⟩
  have hsw (p : MvPolynomial (Fin 2) K) :
      MvPolynomial.eval (A ∘ Equiv.swap (0 : Fin 2) 1) (sw p) = MvPolynomial.eval A p := by
    change MvPolynomial.eval (A ∘ Equiv.swap 0 1) (MvPolynomial.rename (Equiv.swap 0 1) p) = _
    have hcomp : (A ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = A := by
      ext i; simp
    rw [MvPolynomial.eval_rename, hcomp]
  have h0 : (A ∘ Equiv.swap (0 : Fin 2) 1) 0 = A 1 := by simp
  rw [← h0]
  exact hS₁ (A ∘ Equiv.swap 0 1) (by rw [hsw, hA.1]) (by rw [hsw, hA.2])

/-- Over an algebraically closed field `K`, an irreducible bivariate polynomial `w` vanishes at some
point `A' ∈ K^2` where finitely many polynomials `g ∈ G` (none divisible by `w`) are all nonzero. -/
theorem exists_eval_eq_zero_forall_ne_zero_of_irreducible [IsAlgClosed K]
    {w : MvPolynomial (Fin 2) K} (hw : Irreducible w)
    (G : Finset (MvPolynomial (Fin 2) K)) (hG : ∀ g ∈ G, ¬ w ∣ g) :
    ∃ A' : Fin 2 → K, MvPolynomial.eval A' w = 0 ∧ ∀ g ∈ G, MvPolynomial.eval A' g ≠ 0 := by
  have hw_deg : 1 ≤ w.totalDegree := by
    have hne0 : w.totalDegree ≠ 0 := by
      intro h0
      exact hw.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hw.ne_zero).mpr h0)
    omega
  have hZ_inf : Set.Infinite {A : Fin 2 → K | MvPolynomial.eval A w = 0} :=
    exists_infinite_zeros_of_deg_pos hw_deg
  let B : Set (Fin 2 → K) :=
    ⋃ g ∈ (G : Set (MvPolynomial (Fin 2) K)),
      {A : Fin 2 → K | MvPolynomial.eval A w = 0 ∧ MvPolynomial.eval A g = 0}
  have hB_fin : B.Finite :=
    G.finite_toSet.biUnion fun g hg ↦ finite_common_zeros_of_irreducible hw (hG g hg)
  obtain ⟨A', hA'_mem, hA'_not⟩ := (hZ_inf.sdiff hB_fin).nonempty
  refine ⟨A', hA'_mem, fun g hg hAg ↦ hA'_not ?_⟩
  exact Set.mem_biUnion hg ⟨hA'_mem, hAg⟩

private lemma multiset_prod_dvd_of_squarefree {R : Type*} [CommMonoidWithZero R]
    [DecompositionMonoid R] {m : Multiset R} {p : R}
    (hsq : Squarefree m.prod) (hdvd : ∀ w ∈ m, w ∣ p) : m.prod ∣ p := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons] at hsq ⊢
    exact (IsRelPrime.of_squarefree_mul hsq).mul_dvd
      (hdvd a (Multiset.mem_cons_self a s))
      (ih hsq.of_mul_right fun w hw ↦ hdvd w (Multiset.mem_cons_of_mem hw))

private lemma exists_factor_not_dvd_of_squarefree {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {q p : R} (hq_sq : Squarefree q) (hq_ne : q ≠ 0)
    (hndvd : ¬ q ∣ p) :
    ∃ w ∈ UniqueFactorizationMonoid.factors q, ¬ w ∣ p := by
  by_contra h_all
  push Not at h_all
  have hprod_sq : Squarefree (UniqueFactorizationMonoid.factors q).prod :=
    (UniqueFactorizationMonoid.factors_prod hq_ne).squarefree_iff.mpr hq_sq
  exact hndvd ((UniqueFactorizationMonoid.factors_prod hq_ne).dvd'.trans
    (multiset_prod_dvd_of_squarefree hprod_sq h_all))

/-- Over an algebraically closed field `K`, any `n`-independent subset `X` of a squarefree
degree-`k` curve `σ` (`k ≤ n`) extends to a maximal `n`-independent subset `Y ⊆ {σ = 0}` of size
`d(n, k)`. -/
theorem exists_isMaximalCurve_superset [IsAlgClosed K] {n k : ℕ} (hk : k ≤ n)
    {σ : MvPolynomial (Fin 2) K} (hσ_sq : Squarefree σ) (hσ_deg : σ.totalDegree = k)
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hσX : ∀ A ∈ X, MvPolynomial.eval A σ = 0) :
    ∃ Y : Finset (Fin 2 → K), X ⊆ Y ∧ (∀ A ∈ Y, MvPolynomial.eval A σ = 0) ∧
      IsMaximalCurve K n k Y σ := by
  classical
  have hσ_ne : σ ≠ 0 := hσ_sq.ne_zero
  suffices h : ∀ d : ℕ, ∀ X : Finset (Fin 2 → K), IsIndependent K n X →
      (∀ A ∈ X, MvPolynomial.eval A σ = 0) → curveNodeBound n k - X.card = d →
      ∃ Y : Finset (Fin 2 → K), X ⊆ Y ∧ (∀ A ∈ Y, MvPolynomial.eval A σ = 0) ∧
        IsMaximalCurve K n k Y σ from
    h (curveNodeBound n k - X.card) X hX hσX rfl
  intro d
  induction d with
  | zero =>
    intro X hX hσX hd
    have hle := card_subset_curve_le hk hσ_ne hσ_deg hX hσX
    have hcard : X.card = curveNodeBound n k := by omega
    refine ⟨X, Finset.Subset.rfl, hσX, hk, hX, hcard.ge, hσ_ne, hσ_deg, ?_⟩
    rw [natCard_subtype_eq_card_filter X (fun A ↦ MvPolynomial.eval A σ = 0)]
    have hfilt : X.filter (fun A ↦ MvPolynomial.eval A σ = 0) = X :=
      Finset.filter_true_of_mem hσX
    rw [hfilt, hcard]
  | succ d ih =>
    intro X hX hσX hd
    have hX_lt : X.card < curveNodeBound n k := by omega
    have hfin_lt : finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K (n - k)) <
        finrank K (vanishingSubspace K n X) := by
      rw [finrank_restrictTotalDegree_fin_two, hX.finrank_vanishingSubspace]
      have hbound := curveNodeBound_def n k
      have hle_dim : planePolyDim (n - k) ≤ planePolyDim n :=
        planePolyDim_strictMono.monotone (Nat.sub_le n k)
      omega
    let φ := mulVanishingMap hk hσ_deg.le hσX
    have hrange_lt : LinearMap.range φ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have hdim_eq : finrank K (LinearMap.range φ) =
          finrank K (vanishingSubspace K n X) := by
        rw [htop, finrank_top]
      have hinj := mulVanishingMap_injective hk hσ_ne hσ_deg.le hσX
      rw [LinearMap.finrank_range_of_inj hinj] at hdim_eq
      omega
    have hex_not_mem : ∃ p_sub : vanishingSubspace K n X, p_sub ∉ LinearMap.range φ := by
      by_contra h_all
      push Not at h_all
      exact hrange_lt.ne (eq_top_iff.mpr fun x _ ↦ h_all x)
    obtain ⟨p_sub, hp_not_range⟩ := hex_not_mem
    have hndvd : ¬ σ ∣ p_sub.val.val := by
      rintro ⟨r, hr⟩
      rcases eq_or_ne r 0 with rfl | hr0
      · apply hp_not_range
        refine ⟨0, ?_⟩
        ext1; ext1
        simpa using hr.symm
      · have hp_deg : p_sub.val.val.totalDegree ≤ n :=
          (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp p_sub.val.property
        have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hσ_ne hr0
        rw [← hr, hσ_deg] at hdeg
        have hr_deg : r.totalDegree ≤ n - k := by omega
        refine hp_not_range ⟨⟨r, (MvPolynomial.mem_restrictTotalDegree (Fin 2) (n - k) r).mpr
          hr_deg⟩, ?_⟩
        ext1; ext1
        exact hr.symm
    obtain ⟨w, hw_mem, hw_ndvd⟩ := exists_factor_not_dvd_of_squarefree hσ_sq hσ_ne hndvd
    have hw_irr : Irreducible w := UniqueFactorizationMonoid.irreducible_of_factor w hw_mem
    have hw_dvd_σ : w ∣ σ := UniqueFactorizationMonoid.dvd_of_mem_factors hw_mem
    obtain ⟨A', hwA', hpA'⟩ := exists_eval_eq_zero_forall_ne_zero_of_irreducible hw_irr
      {p_sub.val.val} (fun g hg ↦ by rw [Finset.mem_singleton.mp hg]; exact hw_ndvd)
    have hpA'_ne : MvPolynomial.eval A' p_sub.val.val ≠ 0 :=
      hpA' p_sub.val.val (Finset.mem_singleton_self _)
    have hσA' : MvPolynomial.eval A' σ = 0 := by
      obtain ⟨c, hc⟩ := hw_dvd_σ
      rw [hc, map_mul, hwA', zero_mul]
    obtain ⟨hA'X, hX'⟩ := isIndependent_insert_of_vanish hX p_sub.val.property
      ((mem_vanishingSubspace_iff K).mp p_sub.property) hpA'_ne
    have hσX' : ∀ B ∈ insert A' X, MvPolynomial.eval B σ = 0 := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBX
      · exact hσA'
      · exact hσX B hBX
    have hd' : curveNodeBound n k - (insert A' X).card = d := by
      rw [Finset.card_insert_of_notMem hA'X]
      omega
    obtain ⟨Y, hXY, hσY, hmax⟩ := ih (insert A' X) hX' hσX' hd'
    exact ⟨Y, (Finset.subset_insert A' X).trans hXY, hσY, hmax⟩

/-- Node replacement: if `X` is `n`-independent and `p` is an `n`-fundamental polynomial for
`A ∈ X` with `p(A') ≠ 0`, then `insert A' (X.erase A)` is `n`-independent and `A' ∉ X.erase A`. -/
theorem isIndependent_replace_of_eval_ne_zero [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A A' : Fin 2 → K}
    {p : MvPolynomial (Fin 2) K} (hp : IsFundamentalPoly K n X A p)
    (hpA' : MvPolynomial.eval A' p ≠ 0) :
    A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) := by
  have hX_sub : IsIndependent K n (X.erase A) := hX.subset (Finset.erase_subset A X)
  refine isIndependent_insert_of_vanish hX_sub hp.2.1 (fun B hB ↦ ?_) hpA'
  obtain ⟨hBA, hBX⟩ := Finset.mem_erase.mp hB
  exact hp.2.2.2 B hBX hBA

/-- Over an algebraically closed field `K`, if `A ∈ X` lies on a curve `σ` of positive degree, then
`A` can be replaced by a node `A'` lying on a single irreducible factor of `σ` (unique up to
associates) while preserving `n`-independence. -/
theorem exists_replace_unique_irreducible_factor [IsAlgClosed K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A : Fin 2 → K} (hA : A ∈ X)
    {σ : MvPolynomial (Fin 2) K} (hσ_deg : 1 ≤ σ.totalDegree)
    (hσA : MvPolynomial.eval A σ = 0) :
    ∃ A' : Fin 2 → K, A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) ∧
      MvPolynomial.eval A' σ = 0 ∧
      ∃ w : MvPolynomial (Fin 2) K, Irreducible w ∧ w ∣ σ ∧ MvPolynomial.eval A' w = 0 ∧
        ∀ u : MvPolynomial (Fin 2) K, Irreducible u → u ∣ σ →
          MvPolynomial.eval A' u = 0 → Associated u w := by
  classical
  have hσ_ne : σ ≠ 0 := by rintro rfl; simp at hσ_deg
  obtain ⟨p, hp⟩ := hX A hA
  let F := UniqueFactorizationMonoid.factors σ
  have hprod : Associated F.prod σ := UniqueFactorizationMonoid.factors_prod hσ_ne
  have hF_eval : MvPolynomial.eval A F.prod = 0 := by
    obtain ⟨u, hu⟩ := hprod
    have hu_ne : MvPolynomial.eval A (u : MvPolynomial (Fin 2) K) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval A)).ne_zero
    have hmul :
        MvPolynomial.eval A F.prod * MvPolynomial.eval A (u : MvPolynomial (Fin 2) K) = 0 := by
      rw [← map_mul, hu, hσA]
    exact (mul_eq_zero.mp hmul).resolve_right hu_ne
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hF_eval
  obtain ⟨w, hw_mem, hwA⟩ := hF_eval
  have hw_irr : Irreducible w := UniqueFactorizationMonoid.irreducible_of_factor w hw_mem
  have hw_dvd : w ∣ σ := UniqueFactorizationMonoid.dvd_of_mem_factors hw_mem
  have hw_ndvd_p : ¬ w ∣ p := by
    rintro ⟨c, hc⟩
    have h1 := hp.2.2.1
    rw [hc, map_mul, hwA, zero_mul] at h1
    exact zero_ne_one h1
  let G : Finset (MvPolynomial (Fin 2) K) :=
    insert p (F.toFinset.filter (fun g ↦ ¬ Associated g w))
  have hG : ∀ g ∈ G, ¬ w ∣ g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgF
    · exact hw_ndvd_p
    · obtain ⟨hg_mem, hg_nass⟩ := Finset.mem_filter.mp hgF
      have hg_irr : Irreducible g :=
        UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toFinset.mp hg_mem)
      intro hdvd
      apply hg_nass
      have hass : Associated w g :=
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hw_irr).associated_of_dvd
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr) hdvd
      exact hass.symm
  obtain ⟨A', hwA', hGA'⟩ := exists_eval_eq_zero_forall_ne_zero_of_irreducible hw_irr G hG
  have hpA' : MvPolynomial.eval A' p ≠ 0 := hGA' p (Finset.mem_insert_self p _)
  obtain ⟨hA'_not, hX'⟩ := isIndependent_replace_of_eval_ne_zero hX hp hpA'
  refine ⟨A', hA'_not, hX', ?_, w, hw_irr, hw_dvd, hwA', ?_⟩
  · obtain ⟨c, hc⟩ := hw_dvd
    rw [hc, map_mul, hwA', zero_mul]
  · intro u hu_irr hu_dvd huA'
    obtain ⟨g, hg_mem, hug⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hσ_ne hu_irr hu_dvd
    have hgA' : MvPolynomial.eval A' g = 0 := by
      obtain ⟨c, hc⟩ := hug.dvd
      rw [hc, map_mul, huA', zero_mul]
    have hgw : Associated g w := by
      by_contra hg_nass
      have hgG : g ∈ G := Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hg_mem, hg_nass⟩)
      exact hGA' g hgG hgA'
    exact hug.trans hgw

/-- Over an algebraically closed field `K`, if `q` is squarefree of degree `≥ 1` and does not
divide an `n`-fundamental polynomial `p` of `A ∈ X`, then `A` can be replaced by a point `A'` on
`{q = 0}` while preserving `n`-independence. -/
theorem exists_replace_on_curve [IsAlgClosed K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A : Fin 2 → K}
    {p : MvPolynomial (Fin 2) K} (hp : IsFundamentalPoly K n X A p)
    {q : MvPolynomial (Fin 2) K} (hq_sq : Squarefree q) (hq_deg : 1 ≤ q.totalDegree)
    (hq_ndvd : ¬ q ∣ p) :
    ∃ A' : Fin 2 → K, A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) ∧
      MvPolynomial.eval A' q = 0 := by
  classical
  have hq_ne : q ≠ 0 := by rintro rfl; simp at hq_deg
  obtain ⟨w, hw_mem, hw_ndvd⟩ := exists_factor_not_dvd_of_squarefree hq_sq hq_ne hq_ndvd
  have hw_irr : Irreducible w := UniqueFactorizationMonoid.irreducible_of_factor w hw_mem
  have hw_dvd : w ∣ q := UniqueFactorizationMonoid.dvd_of_mem_factors hw_mem
  obtain ⟨A', hwA', hpA'⟩ := exists_eval_eq_zero_forall_ne_zero_of_irreducible hw_irr {p}
    (fun g hg ↦ by rw [Finset.mem_singleton.mp hg]; exact hw_ndvd)
  obtain ⟨hA'_not, hX'⟩ := isIndependent_replace_of_eval_ne_zero hX hp
    (hpA' p (Finset.mem_singleton_self p))
  refine ⟨A', hA'_not, hX', ?_⟩
  obtain ⟨c, hc⟩ := hw_dvd
  rw [hc, map_mul, hwA', zero_mul]

end AlgClosedCurveExtension

end PaperLib.PlaneInterpolation
