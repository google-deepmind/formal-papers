module

public import PaperLib.NumericalAnalysis.Quadrature.TwoPointHermite

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Birkhoff Two-Point Hermite Remainder Bounds in Banach Spaces

Birkhoff and Cauchy–Hermite remainder bounds for two-point Hermite polynomial interpolation
`Quadrature.twoPointHermite` of order `s` on compact intervals `[a, b]` (`a < b`) in any real
normed space `E`:

1. **Pointwise Cauchy–Hermite remainder**:
   $\|f(t) - H_s(f; a, b)(t)\| \le \frac{M}{(2s+2)!} ((t - a)(b - t))^{s + 1} \le
   \frac{M}{(2s+2)!} (b - a)^{2s + 2}$ for $t \in [a, b]$.
2. **Endpoint $(s + 1)$-st derivative remainder**:
   $\|f^{(s+1)}(a) - H_s(f; a, b)^{(s+1)}(a)\| \le \frac{M}{(s+1)!} (b - a)^{s + 1}$ and
   $\|f^{(s+1)}(b) - H_s(f; a, b)^{(s+1)}(b)\| \le \frac{M}{(s+1)!} (b - a)^{s + 1}$.
3. **Rolle intermediate-derivative remainder**:
   $\|f^{(j)}(t) - H_s(f; a, b)^{(j)}(t)\| \le M (b - a)^{2s + 2 - j}$ for all
   $0 \le j \le 2s + 2$ and $t \in [a, b]$.

## Main declarations

* `Quadrature.norm_sub_twoPointHermite_le`: pointwise Cauchy–Hermite interpolation error bound in
  a real normed space.
* `Quadrature.norm_sub_twoPointHermite_le_pow`: interval-width corollary of
  `norm_sub_twoPointHermite_le`.
* `Quadrature.norm_iteratedDerivWithin_sub_twoPointHermite_endpoints_le`: Birkhoff endpoint
  `(s + 1)`-st derivative remainder bound.
* `Quadrature.norm_iteratedDerivWithin_sub_twoPointHermite_le`: Rolle intermediate-derivative
  remainder bound for all `j ≤ 2 * s + 2`.

## References

* Spencer Lee, Daniel Appelö, *Filon Methods for Highly Oscillatory Controlled Quantum Systems*,
  arXiv:2607.13580 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Quadrature

section BirkhoffRemainder

private lemma poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private lemma iteratedDerivWithin_poly_Icc {a b : ℝ} (hab : a < b) (k : ℕ) (p : ℝ[X])
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun x ↦ p.eval x) (Set.Icc a b) t =
      (Polynomial.derivative^[k] p).eval t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (poly_eval_contDiff p _).contDiffAt ht, congrFun (p.iteratedDeriv k) t]

private lemma weightPoly_deriv_props (a b : ℝ) (s : ℕ) :
    let w : ℝ[X] := (Polynomial.X - Polynomial.C a) ^ (s + 1) *
      (Polynomial.C b - Polynomial.X) ^ (s + 1)
    (∀ j ≤ s, (Polynomial.derivative^[j] w).eval a = 0) ∧
    (∀ j ≤ s, (Polynomial.derivative^[j] w).eval b = 0) ∧
    (Polynomial.derivative^[s + 1] w).eval a = ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) ∧
    (Polynomial.derivative^[s + 1] w).eval b =
      (-1 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) ∧
    (∀ t, (Polynomial.derivative^[2 * s + 2] w).eval t =
      (-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) := by
  intro w
  have ha_dvd : (Polynomial.X - Polynomial.C a) ^ (s + 1) ∣ w := ⟨_, rfl⟩
  have hcb : (Polynomial.C b - Polynomial.X) ^ (s + 1) =
      Polynomial.C ((-1 : ℝ) ^ (s + 1)) * (Polynomial.X - Polynomial.C b) ^ (s + 1) := by
    rw [show Polynomial.C b - Polynomial.X =
      Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C b) by simp, mul_pow, ← map_pow]
  have hb_dvd : (Polynomial.X - Polynomial.C b) ^ (s + 1) ∣ w :=
    ⟨(Polynomial.X - Polynomial.C a) ^ (s + 1) * Polynomial.C ((-1 : ℝ) ^ (s + 1)), by
      rw [show w = (Polynomial.X - Polynomial.C a) ^ (s + 1) *
        (Polynomial.C b - Polynomial.X) ^ (s + 1) from rfl, hcb]; ring⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, fun t ↦ ?_⟩
  · have hsub := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j ha_dvd
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      ((dvd_pow_self _ (by omega)).trans hsub) (by simp)
  · have hsub := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j hb_dvd
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      ((dvd_pow_self _ (by omega)).trans hsub) (by simp)
  · rw [Polynomial.iterate_derivative_mul]
    have hterm : ∀ i ∈ Finset.range (s + 1 + 1),
        ((s + 1).choose i •
          (Polynomial.derivative^[s + 1 - i] ((Polynomial.X - Polynomial.C a) ^ (s + 1)) *
            Polynomial.derivative^[i] ((Polynomial.C b - Polynomial.X) ^ (s + 1)))).eval
          a =
          if i = 0 then ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) else 0 := fun i hi ↦ by
      have hi_le := Finset.mem_range.mp hi
      simp only [Polynomial.eval_mul, nsmul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
          Function.iterate_zero_apply, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, ↓reduceIte]
        have hlead : Polynomial.derivative^[s + 1] ((Polynomial.X - Polynomial.C a) ^ (s + 1)) =
            Polynomial.C (((s + 1).factorial : ℝ)) := by
          have hmon : ((Polynomial.X - Polynomial.C a) ^ (s + 1)).Monic :=
            (Polynomial.monic_X_sub_C a).pow _
          have hdeg : ((Polynomial.X - Polynomial.C a) ^ (s + 1)).natDegree = s + 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          have hd0 : (Polynomial.derivative^[s + 1]
              ((Polynomial.X - Polynomial.C a) ^ (s + 1))).natDegree = 0 :=
            Nat.eq_zero_of_le_zero
              ((Polynomial.natDegree_iterate_derivative _ _).trans (by rw [hdeg]; omega))
          have hlc := hmon.leadingCoeff
          rw [Polynomial.leadingCoeff, hdeg] at hlc
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.coeff_iterate_derivative,
            zero_add, Nat.descFactorial_self, hlc, nsmul_eq_mul, mul_one]
        rw [hlead, Polynomial.eval_C, Polynomial.eval_one, one_mul]
      · have hdvd : (Polynomial.X - Polynomial.C a) ∣
            Polynomial.derivative^[s + 1 - i] ((Polynomial.X - Polynomial.C a) ^ (s + 1)) :=
          (dvd_pow_self _ (by omega)).trans
            (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd (s + 1 - i) dvd_rfl)
        rw [Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp), zero_mul, mul_zero]
        simp [hi0]
    rw [Polynomial.eval_finsetSum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  · rw [Polynomial.iterate_derivative_mul]
    have hterm : ∀ i ∈ Finset.range (s + 1 + 1),
        ((s + 1).choose i •
          (Polynomial.derivative^[s + 1 - i] ((Polynomial.X - Polynomial.C a) ^ (s + 1)) *
            Polynomial.derivative^[i] ((Polynomial.C b - Polynomial.X) ^ (s + 1)))).eval
          b =
          if i = s + 1 then
            (-1 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1)
          else 0 := fun i hi ↦ by
      have hi_le := Finset.mem_range.mp hi
      simp only [Polynomial.eval_mul, nsmul_eq_mul]
      by_cases his : i = s + 1
      · subst his
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self,
          Function.iterate_zero_apply, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, ↓reduceIte]
        have hlead : Polynomial.derivative^[s + 1] ((Polynomial.X - Polynomial.C b) ^ (s + 1)) =
            Polynomial.C (((s + 1).factorial : ℝ)) := by
          have hmon : ((Polynomial.X - Polynomial.C b) ^ (s + 1)).Monic :=
            (Polynomial.monic_X_sub_C b).pow _
          have hdeg : ((Polynomial.X - Polynomial.C b) ^ (s + 1)).natDegree = s + 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          have hd0 : (Polynomial.derivative^[s + 1]
              ((Polynomial.X - Polynomial.C b) ^ (s + 1))).natDegree = 0 :=
            Nat.eq_zero_of_le_zero
              ((Polynomial.natDegree_iterate_derivative _ _).trans (by rw [hdeg]; omega))
          have hlc := hmon.leadingCoeff
          rw [Polynomial.leadingCoeff, hdeg] at hlc
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.coeff_iterate_derivative,
            zero_add, Nat.descFactorial_self, hlc, nsmul_eq_mul, mul_one]
        rw [hcb, Polynomial.iterate_derivative_C_mul, hlead, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_one]
        ring
      · have hcb_dvd : (Polynomial.X - Polynomial.C b) ^ (s + 1) ∣
            (Polynomial.C b - Polynomial.X) ^ (s + 1) :=
          ⟨Polynomial.C ((-1 : ℝ) ^ (s + 1)), by rw [hcb, mul_comm]⟩
        have hdvd : (Polynomial.X - Polynomial.C b) ∣
            Polynomial.derivative^[i] ((Polynomial.C b - Polynomial.X) ^ (s + 1)) :=
          (dvd_pow_self _ (by omega)).trans
            (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd i hcb_dvd)
        rw [Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp), mul_zero, mul_zero]
        simp [his]
    rw [Polynomial.eval_finsetSum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  · have hw_eq : w = Polynomial.C ((-1 : ℝ) ^ (s + 1)) * twoPointNodePoly a b s := by
      rw [show w = (Polynomial.X - Polynomial.C a) ^ (s + 1) *
        (Polynomial.C b - Polynomial.X) ^ (s + 1) from rfl, twoPointNodePoly_def, hcb]; ring
    have hd0 : (Polynomial.derivative^[2 * s + 2] (twoPointNodePoly a b s)).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans
        (by rw [natDegree_twoPointNodePoly]; omega))
    have hlead : Polynomial.derivative^[2 * s + 2] (twoPointNodePoly a b s) =
        Polynomial.C (((2 * s + 2).factorial : ℝ)) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, ← natDegree_twoPointNodePoly a b s, Polynomial.coeff_natDegree,
        (monic_twoPointNodePoly a b s).leadingCoeff, nsmul_eq_mul, mul_one]
    rw [hw_eq, Polynomial.iterate_derivative_C_mul, hlead, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C]

private lemma iteratedDerivWithin_linear_comb_real {a b : ℝ} (hab : a < b) (k : ℕ)
    {u v : ℝ → ℝ} (hu_cd : ContDiffOn ℝ k u (Set.Icc a b))
    (hv_cd : ContDiffOn ℝ k v (Set.Icc a b)) (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun z ↦ α * u z - β * v z) (Set.Icc a b) x =
      α * iteratedDerivWithin k u (Set.Icc a b) x -
        β * iteratedDerivWithin k v (Set.Icc a b) x := by
  have huniq := uniqueDiffOn_Icc hab
  change iteratedDerivWithin k ((fun z ↦ α * u z) - (fun z ↦ β * v z)) (Set.Icc a b) x =
    α * iteratedDerivWithin k u (Set.Icc a b) x -
      β * iteratedDerivWithin k v (Set.Icc a b) x
  rw [iteratedDerivWithin_sub hx huniq (contDiffOn_const.mul hu_cd x hx)
      (contDiffOn_const.mul hv_cd x hx),
    iteratedDerivWithin_const_mul_field α u,
    iteratedDerivWithin_const_mul_field β v]

private lemma iteratedDerivWithin_sub_real {a b : ℝ} (hab : a < b) (k : ℕ)
    {u v : ℝ → ℝ} (hu_cd : ContDiffOn ℝ k u (Set.Icc a b))
    (hv_cd : ContDiffOn ℝ k v (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun z ↦ u z - v z) (Set.Icc a b) x =
      iteratedDerivWithin k u (Set.Icc a b) x -
        iteratedDerivWithin k v (Set.Icc a b) x := by
  simpa using iteratedDerivWithin_linear_comb_real hab k hu_cd hv_cd 1 1 hx

private lemma sub_twoPointHermite_endpoint_vanish_real {a b : ℝ} (hab : a < b) (s : ℕ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b)) :
    (∀ j ≤ s, iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) a = 0) ∧
    (∀ j ≤ s,
      iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) b = 0) := by
  obtain ⟨ha_eq, hb_eq, _⟩ := iteratedDerivWithin_twoPointHermite_real hab s f
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
      exact_mod_cast (by omega : j ≤ 2 * s + 2)
    rw [iteratedDerivWithin_sub_real hab j (hf.of_le hj_le)
      ((twoPointHermite_contDiff a b s f).contDiffOn.of_le hj_le)
      (Set.left_mem_Icc.mpr hab.le), ha_eq j hj, sub_self]
  · have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
      exact_mod_cast (by omega : j ≤ 2 * s + 2)
    rw [iteratedDerivWithin_sub_real hab j (hf.of_le hj_le)
      ((twoPointHermite_contDiff a b s f).contDiffOn.of_le hj_le)
      (Set.right_mem_Icc.mpr hab.le), hb_eq j hj, sub_self]

private lemma abs_sub_twoPointHermite_real_le {a b M : ℝ} (hab : a < b) (s : ℕ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - twoPointHermite a b s f t| ≤
      M / ((2 * s + 2).factorial : ℝ) * ((t - a) * (b - t)) ^ (s + 1) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨ha_eq, hb_eq, h2s_eq⟩ := iteratedDerivWithin_twoPointHermite_real hab s f
  obtain ⟨he_a, he_b⟩ := sub_twoPointHermite_endpoint_vanish_real hab s hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  rcases eq_or_lt_of_le ht.1 with hat_eq | hat
  · rw [← hat_eq]
    have he0 : f a - twoPointHermite a b s f a = 0 := by
      simpa using sub_eq_zero.mpr (ha_eq 0 (by omega)).symm
    rw [he0, abs_zero, sub_self, zero_mul, zero_pow (Nat.succ_ne_zero s), mul_zero]
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · rw [htb_eq]
    have he0 : f b - twoPointHermite a b s f b = 0 := by
      simpa using sub_eq_zero.mpr (hb_eq 0 (by omega)).symm
    rw [he0, abs_zero, sub_self, mul_zero, zero_pow (Nat.succ_ne_zero s), mul_zero]
  set w : ℝ[X] :=
    (Polynomial.X - Polynomial.C a) ^ (s + 1) * (Polynomial.C b - Polynomial.X) ^ (s + 1)
  obtain ⟨hwa, hwb, _, _, hw2s⟩ := weightPoly_deriv_props a b s
  have hwt_pos : 0 < w.eval t := by
    simp only [w, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact mul_pos (pow_pos (sub_pos.mpr hat) _) (pow_pos (sub_pos.mpr htb) _)
  let e : ℝ → ℝ := fun x ↦ f x - twoPointHermite a b s f x
  let h : ℝ → ℝ := fun x ↦ w.eval t * e x - e t * w.eval x
  have he_cd : ContDiffOn ℝ (2 * s + 2) e (Set.Icc a b) :=
    ContDiffOn.sub hf (twoPointHermite_contDiff a b s f).contDiffOn
  have hw_cd : ContDiffOn ℝ (2 * s + 2) (fun x ↦ w.eval x) (Set.Icc a b) :=
    (poly_eval_contDiff w _).contDiffOn
  have hh_cd : ContDiffOn ℝ (2 * s + 2) h (Set.Icc a b) :=
    ContDiffOn.sub (contDiffOn_const.mul he_cd) (contDiffOn_const.mul hw_cd)
  let roots : List (ℝ × ℕ) := [(a, s + 1), (t, 1), (b, s + 1)]
  have hpair : roots.Pairwise (fun p q ↦ p.1 < q.1) := by simp [roots, hat, htb, hab]
  have hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
      ∀ j < p.2, iteratedDerivWithin j h (Set.Icc a b) p.1 = 0 := by
    intro p hp
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨Set.left_mem_Icc.mpr hab.le, by omega, fun j hj ↦ ?_⟩
      have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
        exact_mod_cast (by omega : j ≤ 2 * s + 2)
      rw [iteratedDerivWithin_linear_comb_real hab j (he_cd.of_le hj_le) (hw_cd.of_le hj_le)
        _ _ (Set.left_mem_Icc.mpr hab.le), he_a j (by omega),
        iteratedDerivWithin_poly_Icc hab j w (Set.left_mem_Icc.mpr hab.le), hwa j (by omega)]
      ring
    · refine ⟨ht, le_rfl, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      simp [h, mul_comm]
    · refine ⟨Set.right_mem_Icc.mpr hab.le, by omega, fun j hj ↦ ?_⟩
      have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
        exact_mod_cast (by omega : j ≤ 2 * s + 2)
      rw [iteratedDerivWithin_linear_comb_real hab j (he_cd.of_le hj_le) (hw_cd.of_le hj_le)
        _ _ (Set.right_mem_Icc.mpr hab.le), he_b j (by omega),
        iteratedDerivWithin_poly_Icc hab j w (Set.right_mem_Icc.mpr hab.le), hwb j (by omega)]
      ring
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_multiplicity hab hh_cd roots
    hpair hmem (by simp [roots]; omega)
  rw [iteratedDerivWithin_linear_comb_real hab (2 * s + 2) he_cd hw_cd _ _ hc_mem,
    iteratedDerivWithin_poly_Icc hab (2 * s + 2) w hc_mem, hw2s c,
    iteratedDerivWithin_sub_real hab (2 * s + 2) hf
      (twoPointHermite_contDiff a b s f).contDiffOn hc_mem,
    h2s_eq c hc_mem, sub_zero] at hc_zero
  have hfac_pos : (0 : ℝ) < ((2 * s + 2).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have het_eq : e t =
      (-1 : ℝ) ^ (s + 1) * iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c /
        ((2 * s + 2).factorial : ℝ) * w.eval t := by
    have hmul : e t * ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) =
        w.eval t * iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c := by linarith
    have hpow_ne : (-1 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hden_ne : (-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ) ≠ 0 :=
      mul_ne_zero hpow_ne hfac_pos.ne'
    have hpow_sq : (-1 : ℝ) ^ (s + 1) * (-1 : ℝ) ^ (s + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hinv : ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ))⁻¹ =
        (-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ) := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hpow_ne]
      linear_combination ((2 * s + 2).factorial : ℝ) * hpow_sq
    calc e t
        = e t * ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) *
            ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ))⁻¹ :=
          (mul_inv_cancel_right₀ hden_ne _).symm
      _ = (w.eval t * iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c) *
            ((-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ)) := by rw [hmul, hinv]
      _ = (-1 : ℝ) ^ (s + 1) * iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c /
            ((2 * s + 2).factorial : ℝ) * w.eval t := by ring
  have hwt_eq : w.eval t = ((t - a) * (b - t)) ^ (s + 1) := by simp [w, mul_pow]
  rw [show |f t - twoPointHermite a b s f t| = |e t| from rfl, het_eq, abs_mul, abs_div,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hfac_pos,
    abs_of_pos hwt_pos, hwt_eq]
  gcongr
  exact hM c hc_mem

private lemma abs_iteratedDerivWithin_sub_twoPointHermite_endpoints_real_le {a b M : ℝ}
    (hab : a < b) (s : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x| ≤ M) :
    |iteratedDerivWithin (s + 1) (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) a| ≤
      M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) ∧
    |iteratedDerivWithin (s + 1) (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) b| ≤
      M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) := by
  obtain ⟨_, _, h2s_eq⟩ := iteratedDerivWithin_twoPointHermite_real hab s f
  obtain ⟨he_a, he_b⟩ := sub_twoPointHermite_endpoint_vanish_real hab s hf
  set w : ℝ[X] :=
    (Polynomial.X - Polynomial.C a) ^ (s + 1) * (Polynomial.C b - Polynomial.X) ^ (s + 1)
  obtain ⟨hwa, hwb, hwa_s1, hwb_s1, hw2s⟩ := weightPoly_deriv_props a b s
  let e : ℝ → ℝ := fun x ↦ f x - twoPointHermite a b s f x
  have he_cd : ContDiffOn ℝ (2 * s + 2) e (Set.Icc a b) :=
    ContDiffOn.sub hf (twoPointHermite_contDiff a b s f).contDiffOn
  have hw_cd : ContDiffOn ℝ (2 * s + 2) (fun x ↦ w.eval x) (Set.Icc a b) :=
    (poly_eval_contDiff w _).contDiffOn
  have hfac_ratio : (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) ≤
      1 / ((s + 1).factorial : ℝ) := by
    have hpos1 : (0 : ℝ) < ((s + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < ((2 * s + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_div_iff₀ hpos2 hpos1, one_mul]
    have hnat : (s + 1).factorial * (s + 1).factorial ≤ (2 * s + 2).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : s + 1 ≤ 2 * s + 2)
      rw [show 2 * s + 2 - (s + 1) = s + 1 by omega] at hch
      have hpos_ch : 1 ≤ Nat.choose (2 * s + 2) (s + 1) := Nat.choose_pos (by omega)
      nlinarith
    exact_mod_cast hnat
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hfac1_pos : (0 : ℝ) < ((s + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2_pos : (0 : ℝ) < ((2 * s + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  constructor
  · set K : ℝ := ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1)
    set ea : ℝ := iteratedDerivWithin (s + 1) e (Set.Icc a b) a
    let h : ℝ → ℝ := fun x ↦ K * e x - ea * w.eval x
    have hh_cd : ContDiffOn ℝ (2 * s + 2) h (Set.Icc a b) :=
      ContDiffOn.sub (contDiffOn_const.mul he_cd) (contDiffOn_const.mul hw_cd)
    let roots : List (ℝ × ℕ) := [(a, s + 2), (b, s + 1)]
    have hpair : roots.Pairwise (fun p q ↦ p.1 < q.1) := by simp [roots, hab]
    have hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
        ∀ j < p.2, iteratedDerivWithin j h (Set.Icc a b) p.1 = 0 := by
      intro p hp
      simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨Set.left_mem_Icc.mpr hab.le, by omega, fun j hj ↦ ?_⟩
        have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
          exact_mod_cast (by omega : j ≤ 2 * s + 2)
        rw [iteratedDerivWithin_linear_comb_real hab j (he_cd.of_le hj_le) (hw_cd.of_le hj_le)
          _ _ (Set.left_mem_Icc.mpr hab.le),
          iteratedDerivWithin_poly_Icc hab j w (Set.left_mem_Icc.mpr hab.le)]
        rcases lt_or_eq_of_le (by omega : j ≤ s + 1) with hjs | rfl
        · rw [he_a j (by omega), hwa j (by omega)]; ring
        · rw [hwa_s1]; simp [K, ea, mul_comm]
      · refine ⟨Set.right_mem_Icc.mpr hab.le, by omega, fun j hj ↦ ?_⟩
        have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
          exact_mod_cast (by omega : j ≤ 2 * s + 2)
        rw [iteratedDerivWithin_linear_comb_real hab j (he_cd.of_le hj_le) (hw_cd.of_le hj_le)
          _ _ (Set.right_mem_Icc.mpr hab.le), he_b j (by omega),
          iteratedDerivWithin_poly_Icc hab j w (Set.right_mem_Icc.mpr hab.le), hwb j (by omega)]
        ring
    obtain ⟨c, hc_mem, hc_zero⟩ :=
      exists_iteratedDerivWithin_eq_zero_of_multiplicity hab hh_cd roots hpair hmem
        (by simp [roots]; omega)
    rw [iteratedDerivWithin_linear_comb_real hab (2 * s + 2) he_cd hw_cd _ _ hc_mem,
      iteratedDerivWithin_poly_Icc hab (2 * s + 2) w hc_mem, hw2s c,
      iteratedDerivWithin_sub_real hab (2 * s + 2) hf
        (twoPointHermite_contDiff a b s f).contDiffOn hc_mem,
      h2s_eq c hc_mem, sub_zero] at hc_zero
    have hea_eq : ea =
        (-1 : ℝ) ^ (s + 1) * iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
          (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) * (b - a) ^ (s + 1) := by
      have hmul : ea * ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) =
          iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
            (((s + 1).factorial : ℝ) * (b - a) ^ (s + 1)) := by
        dsimp only [K] at hc_zero; linarith
      have hpow_ne : (-1 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hden_ne : (-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ) ≠ 0 :=
        mul_ne_zero hpow_ne hfac2_pos.ne'
      have hpow_sq : (-1 : ℝ) ^ (s + 1) * (-1 : ℝ) ^ (s + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hinv : ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ))⁻¹ =
          (-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ) := by
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hpow_ne]
        linear_combination ((2 * s + 2).factorial : ℝ) * hpow_sq
      calc ea
          = ea * ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) *
              ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ))⁻¹ :=
            (mul_inv_cancel_right₀ hden_ne _).symm
        _ = (iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
              (((s + 1).factorial : ℝ) * (b - a) ^ (s + 1))) *
              ((-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ)) := by rw [hmul, hinv]
        _ = (-1 : ℝ) ^ (s + 1) * iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
              (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) * (b - a) ^ (s + 1) := by ring
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c hc_mem)
    rw [show |iteratedDerivWithin (s + 1) e (Set.Icc a b) a| = |ea| from rfl, hea_eq,
      abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (div_pos hfac1_pos hfac2_pos), abs_of_pos (pow_pos hba_pos _)]
    calc |iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c| *
          (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) * (b - a) ^ (s + 1)
        ≤ M * (1 / ((s + 1).factorial : ℝ)) * (b - a) ^ (s + 1) := by
          gcongr; exact hM c hc_mem
      _ = M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) := by ring
  · set K : ℝ := (-1 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1)
    set eb : ℝ := iteratedDerivWithin (s + 1) e (Set.Icc a b) b
    let h : ℝ → ℝ := fun x ↦ K * e x - eb * w.eval x
    have hh_cd : ContDiffOn ℝ (2 * s + 2) h (Set.Icc a b) :=
      ContDiffOn.sub (contDiffOn_const.mul he_cd) (contDiffOn_const.mul hw_cd)
    let roots : List (ℝ × ℕ) := [(a, s + 1), (b, s + 2)]
    have hpair : roots.Pairwise (fun p q ↦ p.1 < q.1) := by simp [roots, hab]
    have hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
        ∀ j < p.2, iteratedDerivWithin j h (Set.Icc a b) p.1 = 0 := by
      intro p hp
      simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨Set.left_mem_Icc.mpr hab.le, by omega, fun j hj ↦ ?_⟩
        have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
          exact_mod_cast (by omega : j ≤ 2 * s + 2)
        rw [iteratedDerivWithin_linear_comb_real hab j (he_cd.of_le hj_le) (hw_cd.of_le hj_le)
          _ _ (Set.left_mem_Icc.mpr hab.le), he_a j (by omega),
          iteratedDerivWithin_poly_Icc hab j w (Set.left_mem_Icc.mpr hab.le), hwa j (by omega)]
        ring
      · refine ⟨Set.right_mem_Icc.mpr hab.le, by omega, fun j hj ↦ ?_⟩
        have hj_le : (j : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
          exact_mod_cast (by omega : j ≤ 2 * s + 2)
        rw [iteratedDerivWithin_linear_comb_real hab j (he_cd.of_le hj_le) (hw_cd.of_le hj_le)
          _ _ (Set.right_mem_Icc.mpr hab.le),
          iteratedDerivWithin_poly_Icc hab j w (Set.right_mem_Icc.mpr hab.le)]
        rcases lt_or_eq_of_le (by omega : j ≤ s + 1) with hjs | rfl
        · rw [he_b j (by omega), hwb j (by omega)]; ring
        · rw [hwb_s1]; simp [K, eb, mul_comm]
    obtain ⟨c, hc_mem, hc_zero⟩ :=
      exists_iteratedDerivWithin_eq_zero_of_multiplicity hab hh_cd roots hpair hmem
        (by simp [roots]; omega)
    rw [iteratedDerivWithin_linear_comb_real hab (2 * s + 2) he_cd hw_cd _ _ hc_mem,
      iteratedDerivWithin_poly_Icc hab (2 * s + 2) w hc_mem, hw2s c,
      iteratedDerivWithin_sub_real hab (2 * s + 2) hf
        (twoPointHermite_contDiff a b s f).contDiffOn hc_mem,
      h2s_eq c hc_mem, sub_zero] at hc_zero
    have heb_eq : eb =
        iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
          (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) * (b - a) ^ (s + 1) := by
      have hmul : eb * ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) =
          iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
            ((-1 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1)) := by
        dsimp only [K] at hc_zero; linarith
      have hpow_ne : (-1 : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hden_ne : (-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ) ≠ 0 :=
        mul_ne_zero hpow_ne hfac2_pos.ne'
      have hpow_sq : (-1 : ℝ) ^ (s + 1) * (-1 : ℝ) ^ (s + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hinv : ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ))⁻¹ =
          (-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ) := by
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hpow_ne]
        linear_combination ((2 * s + 2).factorial : ℝ) * hpow_sq
      calc eb
          = eb * ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ)) *
              ((-1 : ℝ) ^ (s + 1) * ((2 * s + 2).factorial : ℝ))⁻¹ :=
            (mul_inv_cancel_right₀ hden_ne _).symm
        _ = (iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
              ((-1 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1))) *
              ((-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ)) := by rw [hmul, hinv]
        _ = iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
              (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) * (b - a) ^ (s + 1) := by
            calc (iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
                    ((-1 : ℝ) ^ (s + 1) * ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1))) *
                    ((-1 : ℝ) ^ (s + 1) / ((2 * s + 2).factorial : ℝ))
                = ((-1 : ℝ) ^ (s + 1) * (-1 : ℝ) ^ (s + 1)) *
                    (iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
                    (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) *
                    (b - a) ^ (s + 1)) := by ring
              _ = iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c *
                    (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) *
                    (b - a) ^ (s + 1) := by
                  rw [hpow_sq, one_mul]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c hc_mem)
    rw [show |iteratedDerivWithin (s + 1) e (Set.Icc a b) b| = |eb| from rfl, heb_eq,
      abs_mul, abs_mul, abs_of_pos (div_pos hfac1_pos hfac2_pos), abs_of_pos (pow_pos hba_pos _)]
    calc |iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) c| *
          (((s + 1).factorial : ℝ) / ((2 * s + 2).factorial : ℝ)) * (b - a) ^ (s + 1)
        ≤ M * (1 / ((s + 1).factorial : ℝ)) * (b - a) ^ (s + 1) := by
          gcongr; exact hM c hc_mem
      _ = M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) := by ring

private lemma norm_iteratedDerivWithin_sub_twoPointHermite_real_le {a b M : ℝ} (hab : a < b)
    (s : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x| ≤ M) :
    ∀ m ≤ 2 * s + 2, ∀ t ∈ Set.Icc a b,
      |iteratedDerivWithin (2 * s + 2 - m)
        (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t| ≤ M * (b - a) ^ m := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨_, _, h2s_eq⟩ := iteratedDerivWithin_twoPointHermite_real hab s f
  obtain ⟨he_a, he_b⟩ := sub_twoPointHermite_endpoint_vanish_real hab s hf
  let e : ℝ → ℝ := fun x ↦ f x - twoPointHermite a b s f x
  have he_cd : ContDiffOn ℝ (2 * s + 2) e (Set.Icc a b) :=
    ContDiffOn.sub hf (twoPointHermite_contDiff a b s f).contDiffOn
  intro m
  induction m with
  | zero =>
    intro _ t ht
    rw [Nat.sub_zero, pow_zero, mul_one, iteratedDerivWithin_sub_real hab (2 * s + 2) hf
      (twoPointHermite_contDiff a b s f).contDiffOn ht, h2s_eq t ht, sub_zero]
    exact hM t ht
  | succ m ih =>
    intro hm t ht
    set k := 2 * s + 2 - (m + 1)
    have hk_succ : k + 1 = 2 * s + 2 - m := by omega
    have hk_lt : k + 1 ≤ 2 * s + 2 := by omega
    have hk1_le : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
      exact_mod_cast hk_lt
    have hk_le : (k : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
      exact_mod_cast (by omega : k ≤ 2 * s + 2)
    let roots : List (ℝ × ℕ) := [(a, s + 1), (b, s + 1)]
    have hpair : roots.Pairwise (fun p q ↦ p.1 < q.1) := by simp [roots, hab]
    have hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
        ∀ j < p.2, iteratedDerivWithin j e (Set.Icc a b) p.1 = 0 := by
      intro p hp
      simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Set.left_mem_Icc.mpr hab.le, by omega, fun j hj ↦ he_a j (by omega)⟩
      · exact ⟨Set.right_mem_Icc.mpr hab.le, by omega, fun j hj ↦ he_b j (by omega)⟩
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_multiplicity hab (k := k)
      (he_cd.of_le hk_le) roots hpair hmem (by simp [roots]; omega)
    have hmvt : ‖iteratedDerivWithin k e (Set.Icc a b) t -
        iteratedDerivWithin k e (Set.Icc a b) ξ‖ ≤
        (M * (b - a) ^ m) * ‖t - ξ‖ := by
      refine Convex.norm_image_sub_le_of_norm_derivWithin_le
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) (convex_Icc a b) hξ_mem ht
      · have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin k e (Set.Icc a b)) (Set.Icc a b) :=
          ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp
            (he_cd.of_le hk1_le)).2
        exact ((contDiffOn_one_iff_derivWithin hu).mp hcd1).1 x hx
      · rw [← iteratedDerivWithin_succ, hk_succ, Real.norm_eq_abs]
        exact ih (by omega) x hx
    rw [hξ_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdist : |t - ξ| ≤ b - a :=
      abs_sub_le_iff.mpr ⟨by linarith [ht.2, hξ_mem.1], by linarith [ht.1, hξ_mem.2]⟩
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
    calc |iteratedDerivWithin k e (Set.Icc a b) t|
        ≤ (M * (b - a) ^ m) * |t - ξ| := hmvt
      _ ≤ (M * (b - a) ^ m) * (b - a) := by gcongr
      _ = M * (b - a) ^ (m + 1) := by rw [pow_succ]; ring

private lemma exists_dual_sub_twoPointHermite_iteratedDerivWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b M : ℝ} (hab : a < b) (s : ℕ)
    {f : ℝ → E} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M)
    {j : ℕ} (hj : j ≤ 2 * s + 2) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ (2 * s + 2) g (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, |iteratedDerivWithin (2 * s + 2) g (Set.Icc a b) x| ≤ M) ∧
      ‖iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t‖ =
        |iteratedDerivWithin j (fun x ↦ g x - twoPointHermite a b s g x) (Set.Icc a b) t| := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ
    (iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t)
  have he_cd : ContDiffOn ℝ j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) :=
    (ContDiffOn.sub hf (twoPointHermite_contDiff a b s f).contDiffOn).of_le
      (by exact_mod_cast (by omega : j ≤ 2 * s + 2))
  refine ⟨fun u ↦ φ (f u), φ.contDiff.comp_contDiffOn hf, fun x hx ↦ ?_, ?_⟩
  · rw [iteratedDerivWithin_clm_comp hab φ hf hx, ← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans
      ((mul_le_mul hφ_norm (hM x hx) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  · have hφ_comp : φ (iteratedDerivWithin j
        (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t) =
        iteratedDerivWithin j
          (fun x ↦ φ (f x) - twoPointHermite a b s (fun u ↦ φ (f u)) x) (Set.Icc a b) t := by
      rw [← iteratedDerivWithin_clm_comp hab φ he_cd ht]
      congr 1; ext x; rw [map_sub, continuousLinearMap_comp_twoPointHermite φ hab s
        (hf.of_le (by exact_mod_cast (by omega : s ≤ 2 * s + 2))) x]
    have hnorm_phi :
        ‖iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t‖ =
        ‖φ (iteratedDerivWithin j
          (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t)‖ := by
      rw [hφ_eq]; simp
    rw [hnorm_phi, Real.norm_eq_abs, hφ_comp]

/-- **Cauchy–Hermite two-point remainder bound in a real normed space**: for `a < b`, `s : ℕ`, and
`f : ℝ → E` of class `C^{2s+2}` on `[a, b]` with `‖f^{(2s+2)}‖ ≤ M`, the interpolation error at
any `t ∈ [a, b]` satisfies
`‖f t - twoPointHermite a b s f t‖ ≤ M / (2s + 2)! * ((t - a) * (b - t)) ^ (s + 1)`. -/
theorem norm_sub_twoPointHermite_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} (hab : a < b) (s : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - twoPointHermite a b s f t‖ ≤
      M / ((2 * s + 2).factorial : ℝ) * ((t - a) * (b - t)) ^ (s + 1) := by
  obtain ⟨g, hg_cd, hg_M, hnorm⟩ :=
    exists_dual_sub_twoPointHermite_iteratedDerivWithin hab s hf hM (j := 0) (by omega) ht
  simp only [iteratedDerivWithin_zero] at hnorm
  rw [hnorm]
  exact abs_sub_twoPointHermite_real_le hab s hg_cd hg_M ht

/-- Interval-width corollary of `norm_sub_twoPointHermite_le`: for `t ∈ [a, b]`,
`‖f t - twoPointHermite a b s f t‖ ≤ M / (2s + 2)! * (b - a) ^ (2s + 2)`. -/
theorem norm_sub_twoPointHermite_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} (hab : a < b) (s : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - twoPointHermite a b s f t‖ ≤
      M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  have hprod : (t - a) * (b - t) ≤ (b - a) ^ 2 := by
    have h1 : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have h2 : t - a ≤ b - a := sub_le_sub_right ht.2 a
    have h3 : 0 ≤ b - t := sub_nonneg.mpr ht.2
    have h4 : b - t ≤ b - a := sub_le_sub_left ht.1 b
    calc (t - a) * (b - t) ≤ (b - a) * (b - a) := mul_le_mul h2 h4 h3 (sub_nonneg.mpr hab.le)
      _ = (b - a) ^ 2 := (sq (b - a)).symm
  calc ‖f t - twoPointHermite a b s f t‖
      ≤ M / ((2 * s + 2).factorial : ℝ) * ((t - a) * (b - t)) ^ (s + 1) :=
          norm_sub_twoPointHermite_le hab s hf hM ht
    _ ≤ M / ((2 * s + 2).factorial : ℝ) * ((b - a) ^ 2) ^ (s + 1) := by
          gcongr
          exact mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    _ = M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 2) := by
          rw [← pow_mul, show 2 * (s + 1) = 2 * s + 2 by omega]

/-- **Birkhoff endpoint `(s + 1)`-st derivative remainder bound** in a real normed space:
for `a < b`, `s : ℕ`, and `f : ℝ → E` of class `C^{2s+2}` on `[a, b]` with `‖f^{(2s+2)}‖ ≤ M`,
both endpoint `(s + 1)`-st derivatives of `f - twoPointHermite a b s f` are bounded in norm by
`M / (s + 1)! * (b - a) ^ (s + 1)`. -/
theorem norm_iteratedDerivWithin_sub_twoPointHermite_endpoints_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b M : ℝ} (hab : a < b) (s : ℕ)
    {f : ℝ → E} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M) :
    ‖iteratedDerivWithin (s + 1) (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) a‖ ≤
      M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) ∧
    ‖iteratedDerivWithin (s + 1) (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) b‖ ≤
      M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) := by
  constructor
  · obtain ⟨g, hg_cd, hg_M, hnorm⟩ :=
      exists_dual_sub_twoPointHermite_iteratedDerivWithin hab s hf hM
        (j := s + 1) (by omega) (Set.left_mem_Icc.mpr hab.le)
    rw [hnorm]
    exact (abs_iteratedDerivWithin_sub_twoPointHermite_endpoints_real_le hab s hg_cd hg_M).1
  · obtain ⟨g, hg_cd, hg_M, hnorm⟩ :=
      exists_dual_sub_twoPointHermite_iteratedDerivWithin hab s hf hM
        (j := s + 1) (by omega) (Set.right_mem_Icc.mpr hab.le)
    rw [hnorm]
    exact (abs_iteratedDerivWithin_sub_twoPointHermite_endpoints_real_le hab s hg_cd hg_M).2

/-- **Rolle intermediate-derivative remainder bound** in a real normed space: for `a < b`,
`s : ℕ`, `f : ℝ → E` of class `C^{2s+2}` on `[a, b]` with `‖f^{(2s+2)}‖ ≤ M`, and any
`j ≤ 2 * s + 2` and `t ∈ [a, b]`,
`‖iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t‖ ≤`
`M * (b - a) ^ (2s + 2 - j)`. -/
theorem norm_iteratedDerivWithin_sub_twoPointHermite_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b M : ℝ} (hab : a < b) (s : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M)
    {j : ℕ} (hj : j ≤ 2 * s + 2) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) t‖ ≤
      M * (b - a) ^ (2 * s + 2 - j) := by
  obtain ⟨g, hg_cd, hg_M, hnorm⟩ :=
    exists_dual_sub_twoPointHermite_iteratedDerivWithin hab s hf hM hj ht
  have hreal := norm_iteratedDerivWithin_sub_twoPointHermite_real_le hab s
    hg_cd hg_M (2 * s + 2 - j) (by omega) t ht
  rw [show 2 * s + 2 - (2 * s + 2 - j) = j by omega] at hreal
  rw [hnorm]
  exact hreal

end BirkhoffRemainder

end Quadrature
