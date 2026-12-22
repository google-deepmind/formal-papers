module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Multivariate `C²` Tensor-Product Bernstein Polynomial Approximation

Uniform approximation on hypercubes `[-M, M]^ι` (`[Fintype ι] [DecidableEq ι]`, `0 < M`) of any
`C²` scalar observable `F : (ι → ℝ) → ℝ` simultaneously in value, all first coordinate partial
derivatives `coordPartial i`, and all second coordinate partial derivatives
`coordPartial i (coordPartial j)` by rescaled tensor-product Bernstein polynomials.

## Main declarations

* `ProbabilityTheory.exists_mvPolynomial_approx_contDiff_two`.

## References

* Gabriel Stoltz, *Error estimates and variance reduction for nonequilibrium stochastic
  dynamics*, arXiv:2211.10717 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

private noncomputable def liftPoly1D {ι : Type*} (i : ι) (q : Polynomial ℝ) : MvPolynomial ι ℝ :=
  q.eval₂ MvPolynomial.C (MvPolynomial.X i)

private lemma eval_liftPoly1D {ι : Type*} (x : ι → ℝ) (i : ι) (q : Polynomial ℝ) :
    MvPolynomial.eval x (liftPoly1D i q) = q.eval (x i) := by
  rw [liftPoly1D, MvPolynomial.eval, Polynomial.hom_eval₂]
  have hcomp : (MvPolynomial.eval₂Hom (RingHom.id ℝ) x).comp MvPolynomial.C = RingHom.id ℝ := by
    ext r; simp
  rw [hcomp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; rfl

private lemma pderiv_liftPoly1D {ι : Type*} [DecidableEq ι] (j i : ι) (q : Polynomial ℝ) :
    MvPolynomial.pderiv j (liftPoly1D i q) = if j = i then liftPoly1D i q.derivative else 0 := by
  induction q using Polynomial.induction_on with
  | C a => simp [liftPoly1D]
  | add p q hp hq =>
    rw [liftPoly1D, Polynomial.eval₂_add, map_add, Polynomial.derivative_add]
    rw [← liftPoly1D, ← liftPoly1D, hp, hq]
    split_ifs <;> simp [liftPoly1D]
  | monomial n a _ =>
    simp only [liftPoly1D, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, Nat.add_sub_cancel,
      MvPolynomial.pderiv_X, Pi.single_apply, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := fun h ↦ hji h.symm
      simp [hji, hij]

private lemma pderiv_prod_liftPoly1D_eq_zero {ι : Type*} {j : ι}
    {s : Finset ι} (hj : j ∉ s) (P : ι → Polynomial ℝ) :
    MvPolynomial.pderiv j (∏ r ∈ s, liftPoly1D r (P r)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, pderiv_liftPoly1D j a (P a)]
    split_ifs with hja
    · exact False.elim (hne hja)
    · rw [zero_mul, ih (fun h ↦ hj (Finset.mem_insert_of_mem h)), mul_zero, add_zero]

private lemma sum_mul_derivative_bernsteinPolynomial_poly (m : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2),
        Polynomial.C (c k) * (bernsteinPolynomial ℝ (m + 1) k).derivative =
      Polynomial.C ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (c (k + 1) - c k) * bernsteinPolynomial ℝ m k := by
  rw [Finset.sum_range_succ', bernsteinPolynomial.derivative_zero, Nat.add_sub_cancel]
  have hterm : ∀ k : ℕ, Polynomial.C (c (k + 1)) *
      (bernsteinPolynomial ℝ (m + 1) (k + 1)).derivative = Polynomial.C ((m + 1 : ℕ) : ℝ) *
        (Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ m k -
          Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ m (k + 1)) := fun k ↦ by
    rw [bernsteinPolynomial.derivative_succ, Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift :
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ m (k + 1) =
        (∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ m k) -
          Polynomial.C (c 0) * bernsteinPolynomial ℝ m 0 := by
    rw [show ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ m (k + 1) =
        (∑ k ∈ Finset.range (m + 2), Polynomial.C (c k) * bernsteinPolynomial ℝ m k) -
          Polynomial.C (c 0) * bernsteinPolynomial ℝ m 0 by
        rw [Finset.sum_range_succ'
          (fun k ↦ Polynomial.C (c k) * bernsteinPolynomial ℝ m k) (m + 1)]; ring,
      Finset.sum_range_succ, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m),
      mul_zero, add_zero]
  have hsub :
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (c (k + 1) - c k) * bernsteinPolynomial ℝ m k =
        (∑ k ∈ Finset.range (m + 1), Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ m k) -
          ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ m k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.C_sub]; ring
  rw [hshift, hsub, Polynomial.C_eq_natCast]; ring

private lemma bernsteinPolynomial_eval_eq_bernstein (n k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (bernsteinPolynomial ℝ n k).eval t = bernstein n k ⟨t, ht⟩ := by
  rw [bernstein_apply, bernsteinPolynomial]; simp

private lemma sum_range_bernsteinPolynomial_eval (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval t = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [fun k : Fin (n + 1) ↦ bernsteinPolynomial_eval_eq_bernstein n k.val ht]
  exact bernstein.probability n ⟨t, ht⟩

private lemma sum_piFinset_splitAt {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (t : ι → Finset ℕ) (j : ι) (F : (ι → ℕ) → M) :
    ∑ α ∈ Fintype.piFinset t, F α =
      ∑ β ∈ Fintype.piFinset (Function.update t j {0}), ∑ k ∈ t j, F (Function.update β j k) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun α _ ↦ (Function.update α j 0, α j))
    (fun α hα ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr, Fintype.mem_piFinset.mp hα r],
      Fintype.mem_piFinset.mp hα j⟩)
    (fun α₁ _ α₂ _ h ↦ funext fun r ↦ by
      by_cases hr : r = j
      · subst hr; exact congrArg Prod.snd h
      · have h1 := congrArg (fun q : (ι → ℕ) × ℕ ↦ q.1 r) h
        simpa [hr] using h1)
    (fun p hp ↦ ⟨Function.update p.1 j p.2, Fintype.mem_piFinset.mpr fun r ↦ by
        rcases Finset.mem_product.mp hp with ⟨hβ, hk⟩
        by_cases hr : r = j
        · subst hr; simpa using hk
        · simpa [hr] using Fintype.mem_piFinset.mp hβ r,
      by
        rcases Finset.mem_product.mp hp with ⟨hβ, _⟩
        have hβj : p.1 j = 0 := by simpa using Fintype.mem_piFinset.mp hβ j
        refine Prod.ext (funext fun r ↦ ?_) (by simp)
        by_cases hr : r = j
        · subst hr; simp [hβj]
        · simp [hr]⟩)
    (fun α _ ↦ by
      congr 1; exact funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr])

private lemma sum_piFinset_bernstein_variance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ r, d r ≠ 0) {u : ι → ℝ} (hu : ∀ r, u r ∈ Set.Icc (0 : ℝ) 1) (r₀ : ι) :
    ∑ α ∈ Fintype.piFinset (fun r ↦ Finset.range (d r + 1)),
      (u r₀ - (α r₀ : ℝ) / d r₀) ^ 2 *
        ∏ r : ι, (bernsteinPolynomial ℝ (d r) (α r)).eval (u r) ≤ 1 / (d r₀ : ℝ) := by
  let t (r : ι) : Finset ℕ := Finset.range (d r + 1)
  let b (r : ι) (k : ℕ) : ℝ := (bernsteinPolynomial ℝ (d r) k).eval (u r)
  have heq : ∑ α ∈ Fintype.piFinset t, (u r₀ - (α r₀ : ℝ) / d r₀) ^ 2 * ∏ r : ι, b r (α r) =
      (∑ k ∈ t r₀, (u r₀ - (k : ℝ) / d r₀) ^ 2 * b r₀ k) *
        (∑ β ∈ Fintype.piFinset (Function.update t r₀ {0}),
          ∏ r ∈ Finset.univ.erase r₀, b r (β r)) := by
    rw [sum_piFinset_splitAt (M := ℝ) t r₀
        (fun α ↦ (u r₀ - (α r₀ : ℝ) / d r₀) ^ 2 * ∏ r : ι, b r (α r)),
      Finset.sum_mul,
      Finset.sum_comm (s := Fintype.piFinset (Function.update t r₀ {0})) (t := t r₀)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ b r (Function.update β r₀ k r))
      (Finset.mem_univ r₀), Function.update_self,
      Finset.prod_congr rfl fun r hr ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]]; ring
  have hprod_one :
      ∑ β ∈ Fintype.piFinset (Function.update t r₀ {0}), ∏ r ∈ Finset.univ.erase r₀, b r (β r) =
        1 := by
    rw [show ∑ β ∈ Fintype.piFinset (Function.update t r₀ {0}),
          ∏ r ∈ Finset.univ.erase r₀, b r (β r) =
        ∑ β ∈ Fintype.piFinset (Function.update t r₀ {0}), ∏ r : ι,
          (if r = r₀ then (1 : ℝ) else b r (β r)) from Finset.sum_congr rfl fun β _ ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), ite_eq_left rfl, one_mul]
        exact Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hr)],
      ← Finset.prod_univ_sum (Function.update t r₀ {0})
        (fun r k ↦ if r = r₀ then (1 : ℝ) else b r k)]
    exact Finset.prod_eq_one fun r _ ↦ by
      by_cases hr : r = r₀
      · subst hr; simp [t]
      · simp [hr, t, b, sum_range_bernsteinPolynomial_eval (d r) (hu r)]
  have hvar : ∑ k ∈ t r₀, (u r₀ - (k : ℝ) / d r₀) ^ 2 * b r₀ k = u r₀ * (1 - u r₀) / d r₀ := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (bernstein.variance (hd r₀) ⟨u r₀, hu r₀⟩)
    dsimp only [b]; rw [bernsteinPolynomial_eval_eq_bernstein (d r₀) k.val (hu r₀)]; rfl
  rw [heq, hprod_one, mul_one, hvar]
  exact div_le_div_of_nonneg_right (by have h1 := (hu r₀).1; have h2 := (hu r₀).2; nlinarith)
    (Nat.cast_nonneg _)

private lemma isCompact_unitCube {ι : Type*} :
    IsCompact {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1} := by
  rw [show {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 by
    ext u; exact ⟨fun h r _ ↦ h r, fun h r ↦ h r trivial⟩]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma tendsto_tensorBernstein_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : (ι → ℝ) → ℝ} (hh : Continuous h) {d : ℕ → ι → ℕ} (hd : ∀ n r, n + 1 ≤ d n r)
    {p : ℕ → (ι → ℕ) → (ι → ℝ)}
    (hp_mem : ∀ n α, (∀ r, α r < d n r + 1) → ∀ r, p n α r ∈ Set.Icc (0 : ℝ) 1)
    {η : ℕ → ℝ} (hp_close : ∀ n α, (∀ r, α r < d n r + 1) →
      ∀ r, |p n α r - (α r : ℝ) / d n r| ≤ η n) (hη : Tendsto η atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n u ↦ ∑ α ∈ Fintype.piFinset (fun r ↦ Finset.range (d n r + 1)),
        h (p n α) * ∏ r : ι, (bernsteinPolynomial ℝ (d n r) (α r)).eval (u r))
      h atTop {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1} := by
  classical
  obtain ⟨C, hC⟩ := isCompact_unitCube.exists_bound_of_continuousOn hh.continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg (h 0)).trans (hC 0 fun _ ↦ left_mem_Icc.mpr zero_le_one)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_unitCube.uniformContinuousOn_of_continuous hh.continuousOn) (ε / 2) (half_pos hε)
  let M : ℝ := 2 * C * 4 / δ ^ 2 * (Fintype.card ι : ℝ)
  have hη_ev : ∀ᶠ n in atTop, η n < δ / 2 :=
    ((Metric.tendsto_nhds.mp hη) (δ / 2) (half_pos hδ_pos)).mono fun _ hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
  have hdiv_ev : ∀ᶠ n in atTop, M / ((n + 1 : ℕ) : ℝ) < ε / 2 :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (Iio_mem_nhds (half_pos hε))
  filter_upwards [hη_ev, hdiv_ev] with n hηn hdivn u hu
  let U : Finset (ι → ℕ) := Fintype.piFinset fun r ↦ Finset.range (d n r + 1)
  have hmemU (α : ι → ℕ) (hα : α ∈ U) (r : ι) : α r < d n r + 1 :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp hα r)
  let W (α : ι → ℕ) : ℝ := ∏ r : ι, (bernsteinPolynomial ℝ (d n r) (α r)).eval (u r)
  have hW_nn (α : ι → ℕ) : 0 ≤ W α := Finset.prod_nonneg fun r _ ↦
    (bernsteinPolynomial_eval_eq_bernstein (d n r) (α r) (hu r)).symm ▸ bernstein_nonneg
  have hW_sum : ∑ α ∈ U, W α = 1 := by
    rw [← Finset.prod_univ_sum (fun r ↦ Finset.range (d n r + 1))
      (fun r k ↦ (bernsteinPolynomial ℝ (d n r) k).eval (u r))]
    exact Finset.prod_eq_one fun r _ ↦ sum_range_bernsteinPolynomial_eval (d n r) (hu r)
  let S : Finset (ι → ℕ) := U.filter fun α ↦ ∀ r : ι, |u r - (α r : ℝ) / d n r| < δ / 2
  let Sc : Finset (ι → ℕ) := U.filter fun α ↦ ¬ ∀ r : ι, |u r - (α r : ℝ) / d n r| < δ / 2
  have hS_bd : ∑ α ∈ S, |h u - h (p n α)| * W α ≤ ε / 2 := by
    have hpt : ∀ α ∈ S, |h u - h (p n α)| * W α ≤ (ε / 2) * W α := fun α hα ↦ by
      have hαU := (Finset.mem_filter.mp hα).1
      refine mul_le_mul_of_nonneg_right (huc u hu (p n α) (hp_mem n α (hmemU α hαU)) (by
        rw [dist_pi_lt_iff hδ_pos]; intro r; rw [Real.dist_eq]
        calc |u r - p n α r|
            ≤ |u r - (α r : ℝ) / d n r| + |p n α r - (α r : ℝ) / d n r| := by
              rw [abs_sub_comm (p n α r)]; exact abs_sub_le _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add ((Finset.mem_filter.mp hα).2 r)
              ((hp_close n α (hmemU α hαU) r).trans_lt hηn)
          _ = δ := add_halves δ)).le (hW_nn α)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ hW_nn _) (by positivity)).trans_eq
      (by rw [hW_sum, mul_one])
  have hSc_bd : ∑ α ∈ Sc, |h u - h (p n α)| * W α < ε / 2 := by
    have hind (α : ι → ℕ) (hα : α ∈ Sc) :
        1 ≤ (4 / δ ^ 2) * ∑ r : ι, (u r - (α r : ℝ) / d n r) ^ 2 := by
      have hnot := (Finset.mem_filter.mp hα).2; push Not at hnot; obtain ⟨r₀, hr₀⟩ := hnot
      have hsq : (δ / 2) ^ 2 ≤ (u r₀ - (α r₀ : ℝ) / d n r₀) ^ 2 := by
        rw [← sq_abs (u r₀ - _)]; exact pow_le_pow_left₀ (by positivity) hr₀ 2
      have h4 : 1 ≤ (4 / δ ^ 2) * (δ / 2) ^ 2 := by
        have hδ0 : δ ≠ 0 := hδ_pos.ne'; field_simp; norm_num
      exact h4.trans (mul_le_mul_of_nonneg_left
        (hsq.trans (Finset.single_le_sum (f := fun r ↦ (u r - (α r : ℝ) / d n r) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))) (by positivity))
    have hhd_ne (r : ι) : d n r ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.succ_pos n) (hd n r))
    calc ∑ α ∈ Sc, |h u - h (p n α)| * W α
        ≤ ∑ α ∈ Sc, (2 * C * (4 / δ ^ 2) * ∑ r : ι, (u r - (α r : ℝ) / d n r) ^ 2) * W α := by
          refine Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_right ?_ (hW_nn α)
          have h1 : |h u| ≤ C := by rw [← Real.norm_eq_abs]; exact hC u hu
          have h2 : |h (p n α)| ≤ C := by
            rw [← Real.norm_eq_abs]
            exact hC (p n α) (hp_mem n α (hmemU α (Finset.mem_filter.mp hα).1))
          have hsub : |h u - h (p n α)| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
          exact (hsub.trans (le_mul_of_one_le_right (by positivity) (hind α hα))).trans_eq
            (by ring)
      _ ≤ ∑ α ∈ U, (2 * C * (4 / δ ^ 2) * ∑ r : ι, (u r - (α r : ℝ) / d n r) ^ 2) * W α :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              (hW_nn _)
      _ = (2 * C * 4 / δ ^ 2) * ∑ r : ι, ∑ α ∈ U, (u r - (α r : ℝ) / d n r) ^ 2 * W α := by
          rw [show (∑ α ∈ U, (2 * C * (4 / δ ^ 2) *
                ∑ r : ι, (u r - (α r : ℝ) / d n r) ^ 2) * W α) =
              ∑ α ∈ U, ∑ r : ι, (2 * C * 4 / δ ^ 2) * ((u r - (α r : ℝ) / d n r) ^ 2 * W α) from
            Finset.sum_congr rfl fun α _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring]
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ ≤ (2 * C * 4 / δ ^ 2) * ∑ r : ι, (1 / (d n r : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
            sum_piFinset_bernstein_variance_le hhd_ne hu r) (by positivity)
      _ ≤ (2 * C * 4 / δ ^ 2) * ∑ _r : ι, (1 / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
            div_le_div_of_nonneg_left zero_le_one (by positivity) (Nat.cast_le.mpr (hd n r)))
            (by positivity)
      _ = M / ((n + 1 : ℕ) : ℝ) := by
          dsimp only [M]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < ε / 2 := hdivn
  rw [Real.dist_eq, show h u - ∑ α ∈ U, h (p n α) * W α = ∑ α ∈ U, (h u - h (p n α)) * W α by
    conv_lhs => rw [show h u = ∑ α ∈ U, h u * W α by rw [← Finset.mul_sum, hW_sum, mul_one],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  calc |∑ α ∈ U, (h u - h (p n α)) * W α|
      ≤ ∑ α ∈ U, |h u - h (p n α)| * W α :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun α _ ↦ by
          rw [abs_mul, abs_of_nonneg (hW_nn α)])
    _ = (∑ α ∈ S, |h u - h (p n α)| * W α) + ∑ α ∈ Sc, |h u - h (p n α)| * W α :=
        (Finset.sum_filter_add_sum_filter_not U _ _).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hS_bd hSc_bd
    _ = ε := add_halves ε

private lemma contDiff_one_coordPartial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (j : ι) : ContDiff ℝ 1 (coordPartial j f) := by
  rw [show coordPartial j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) from
    funext fun x ↦ (hf.differentiable two_ne_zero x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private lemma continuous_coordPartial_of_contDiff_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (j : ι) : Continuous (coordPartial j f) := by
  rw [show coordPartial j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) from
    funext fun x ↦ (hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  exact ((hf.fderiv_right (m := 0) le_rfl).continuous).clm_apply continuous_const

private lemma hasDerivAt_update_coordPartial {ι : Type*} [Finite ι] [DecidableEq ι]
    {h : (ι → ℝ) → ℝ} (hh : Differentiable ℝ h) (j : ι) (w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ h (Function.update w j s))
      (coordPartial j h (Function.update w j t)) t := by
  let := Fintype.ofFinite ι
  have hup := differentiable_update_coord w j
  have hd : DifferentiableAt ℝ (fun s ↦ h (Function.update w j s)) t :=
    (hh (Function.update w j t)).comp t (hup t)
  rw [show coordPartial j h (Function.update w j t) =
      deriv (fun s ↦ h (Function.update w j s)) t by
    rw [coordPartial_eq_deriv_update]; simp only [Function.update_idem, Function.update_self]]
  exact hd.hasDerivAt

private lemma exists_coordPartial_eq_diff_of_lt {ι : Type*} [Finite ι] [DecidableEq ι]
    {h : (ι → ℝ) → ℝ} (hh : Differentiable ℝ h) (w : ι → ℝ) (j : ι) {a b : ℝ} (hab : a < b) :
    ∃ θ ∈ Set.Ioo a b,
      h (Function.update w j b) - h (Function.update w j a) =
        (b - a) * coordPartial j h (Function.update w j θ) := by
  have hup : Continuous (Function.update w j) := (differentiable_update_coord w j).continuous
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ h (Function.update w j s))
    (fun s ↦ coordPartial j h (Function.update w j s)) hab
    (hh.continuous.comp hup).continuousOn
    (fun s _ ↦ hasDerivAt_update_coordPartial hh j w s)
  exact ⟨θ, hθ, by rw [hslope, mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩

private lemma exists_coordPartial2_eq_second_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h) (w : ι → ℝ) (i : ι) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ioo a (a + 2 * δ),
      h (Function.update w i (a + 2 * δ)) - 2 * h (Function.update w i (a + δ)) +
          h (Function.update w i a) =
        δ ^ 2 * coordPartial i (coordPartial i h) (Function.update w i θ) := by
  have hdiff : Differentiable ℝ h := hh.differentiable two_ne_zero
  have hup : Continuous (Function.update w i) := (differentiable_update_coord w i).continuous
  let η : ℝ → ℝ := fun t ↦ h (Function.update w i (t + δ)) - h (Function.update w i t)
  let η' : ℝ → ℝ := fun t ↦
    coordPartial i h (Function.update w i (t + δ)) - coordPartial i h (Function.update w i t)
  obtain ⟨ξ₁, hξ₁, hslope⟩ := exists_hasDerivAt_eq_slope η η' (lt_add_of_pos_right a hδ)
    ((hdiff.continuous.comp (hup.comp (continuous_id.add continuous_const))).sub
      (hdiff.continuous.comp hup)).continuousOn
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ h (Function.update w i (s + δ)))
          (coordPartial i h (Function.update w i (t + δ))) t := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          HasDerivAt.comp t (hasDerivAt_update_coordPartial hdiff i w (t + δ))
            ((hasDerivAt_id t).add_const δ)
      exact h1.sub (hasDerivAt_update_coordPartial hdiff i w t))
  obtain ⟨θ, hθ, hdiff_θ⟩ := exists_coordPartial_eq_diff_of_lt
    ((contDiff_one_coordPartial hh i).differentiable one_ne_zero) w i (lt_add_of_pos_right ξ₁ hδ)
  refine ⟨θ, ⟨hξ₁.1.trans hθ.1, hθ.2.trans (by linarith [hξ₁.2])⟩, ?_⟩
  rw [show h (Function.update w i (a + 2 * δ)) - 2 * h (Function.update w i (a + δ)) +
      h (Function.update w i a) = η (a + δ) - η a by
      dsimp [η]; rw [show a + δ + δ = a + 2 * δ by ring]; ring,
    show η (a + δ) - η a = δ * η' ξ₁ by
      rw [hslope, show a + δ - a = δ by ring, mul_div_cancel₀ _ hδ.ne'],
    show η' ξ₁ = δ * coordPartial i (coordPartial i h) (Function.update w i θ) by
      dsimp [η']; rw [hdiff_θ, show ξ₁ + δ - ξ₁ = δ by ring], sq, mul_assoc]

private noncomputable def tensorBernsteinPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (c : (ι → ℕ) → ℝ) : MvPolynomial ι ℝ :=
  ∑ α ∈ Fintype.piFinset (fun r ↦ Finset.range (d r + 1)),
    MvPolynomial.C (c α) * ∏ r : ι, liftPoly1D r (bernsteinPolynomial ℝ (d r) (α r))

private lemma eval_tensorBernsteinPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (c : (ι → ℕ) → ℝ) (u : ι → ℝ) :
    MvPolynomial.eval u (tensorBernsteinPoly d c) =
      ∑ α ∈ Fintype.piFinset (fun r ↦ Finset.range (d r + 1)),
        c α * ∏ r : ι, (bernsteinPolynomial ℝ (d r) (α r)).eval (u r) := by
  simp only [tensorBernsteinPoly, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_prod]
  exact Finset.sum_congr rfl fun α _ ↦
    congrArg (c α * ·) (Finset.prod_congr rfl fun r _ ↦ eval_liftPoly1D u r _)

private lemma pderiv_tensorBernsteinPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (c : (ι → ℕ) → ℝ) (j : ι) (m : ℕ) (hdj : d j = m + 1) :
    MvPolynomial.pderiv j (tensorBernsteinPoly d c) =
      tensorBernsteinPoly (Function.update d j m)
        (fun α ↦ ((m + 1 : ℕ) : ℝ) * (c (Function.update α j (α j + 1)) - c α)) := by
  let t : ι → Finset ℕ := fun r ↦ Finset.range (d r + 1)
  let t' : ι → Finset ℕ := fun r ↦ Finset.range (Function.update d j m r + 1)
  have ht'_update : Function.update t' j {0} = Function.update t j {0} := by
    ext r k; by_cases hr : r = j
    · subst hr; simp
    · simp [hr, t, t']
  rw [show MvPolynomial.pderiv j (tensorBernsteinPoly d c) =
      ∑ α ∈ Fintype.piFinset t, MvPolynomial.C (c α) *
        (liftPoly1D j (bernsteinPolynomial ℝ (m + 1) (α j)).derivative *
          ∏ r ∈ Finset.univ.erase j, liftPoly1D r (bernsteinPolynomial ℝ (d r) (α r))) by
      simp only [tensorBernsteinPoly, map_sum, MvPolynomial.pderiv_C_mul]
      refine Finset.sum_congr rfl fun α _ ↦ congrArg (MvPolynomial.C (c α) * ·) ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), MvPolynomial.pderiv_mul,
        pderiv_liftPoly1D j j, ite_eq_left rfl,
        pderiv_prod_liftPoly1D_eq_zero (Finset.notMem_erase j Finset.univ),
        mul_zero, add_zero, hdj],
    sum_piFinset_splitAt t j]
  have h1D (β : ι → ℕ) :
      (∑ k ∈ t j, MvPolynomial.C (c (Function.update β j k)) *
          (liftPoly1D j (bernsteinPolynomial ℝ (m + 1) k).derivative *
            ∏ r ∈ Finset.univ.erase j,
              liftPoly1D r (bernsteinPolynomial ℝ (d r) (Function.update β j k r)))) =
        (∑ k ∈ Finset.range (m + 1), MvPolynomial.C (((m + 1 : ℕ) : ℝ) *
            (c (Function.update β j (k + 1)) - c (Function.update β j k))) *
            liftPoly1D j (bernsteinPolynomial ℝ m k)) *
          ∏ r ∈ Finset.univ.erase j, liftPoly1D r (bernsteinPolynomial ℝ (d r) (β r)) := by
    have hprod_indep (k : ℕ) : ∏ r ∈ Finset.univ.erase j,
        liftPoly1D r (bernsteinPolynomial ℝ (d r) (Function.update β j k r)) =
        ∏ r ∈ Finset.univ.erase j, liftPoly1D r (bernsteinPolynomial ℝ (d r) (β r)) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    simp_rw [hprod_indep, ← mul_assoc, ← Finset.sum_mul]; congr 1
    rw [show t j = Finset.range (m + 2) by simp [t, hdj]]
    let liftHom : Polynomial ℝ →+* MvPolynomial ι ℝ :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j)
    have hC_eq (r : ℝ) : MvPolynomial.C r = liftHom (Polynomial.C r) := by simp [liftHom]
    have hlift_eq (q : Polynomial ℝ) : liftPoly1D j q = liftHom q := rfl
    simp_rw [hC_eq, hlift_eq, ← map_mul, ← map_sum]
    simpa only [map_sum, map_mul, liftHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Finset.mul_sum, MvPolynomial.C_mul, mul_assoc] using congrArg liftHom
        (sum_mul_derivative_bernsteinPolynomial_poly m (fun k ↦ c (Function.update β j k)))
  simp only [Function.update_self]
  rw [Finset.sum_congr rfl fun β _ ↦ h1D β, tensorBernsteinPoly]
  change _ = ∑ α ∈ Fintype.piFinset t', _
  rw [sum_piFinset_splitAt t' j, ht'_update]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show t' j = Finset.range (m + 1) by simp [t'], Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, show liftPoly1D j (bernsteinPolynomial ℝ m k) *
      ∏ r ∈ Finset.univ.erase j, liftPoly1D r (bernsteinPolynomial ℝ (d r) (β r)) =
      ∏ r : ι, liftPoly1D r
        (bernsteinPolynomial ℝ (Function.update d j m r) (Function.update β j k r)) by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
      Function.update_self]
    exact congrArg (liftPoly1D j (bernsteinPolynomial ℝ m k) * ·)
      (Finset.prod_congr rfl fun r hr ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr),
          Function.update_of_ne (Finset.ne_of_mem_erase hr)])]
  congr 1; congr 1
  simp only [Function.update_self, Function.update_idem]

private lemma pderiv_pderiv_self_tensorBernsteinPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (c : (ι → ℕ) → ℝ) (i : ι) (m : ℕ) (hdi : d i = m + 2) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv i (tensorBernsteinPoly d c)) =
      tensorBernsteinPoly (Function.update d i m)
        (fun α ↦ ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) *
          (c (Function.update α i (α i + 2)) - 2 * c (Function.update α i (α i + 1)) + c α))) := by
  rw [pderiv_tensorBernsteinPoly _ _ i (m + 1) hdi, pderiv_tensorBernsteinPoly _ _ i m (by simp),
    show Function.update (Function.update d i (m + 1)) i m = Function.update d i m by
      ext r; by_cases hr : r = i <;> simp [hr]]
  congr 1; ext α
  have hu1 (x : ℕ) :
      Function.update (Function.update α i (α i + 1)) i x = Function.update α i x := by
    ext r; by_cases hr : r = i <;> simp [hr]
  simp only [hu1, Function.update_self]; ring

private lemma pderiv_pderiv_ne_tensorBernsteinPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (c : (ι → ℕ) → ℝ) {i j : ι} (hij : i ≠ j) (m : ℕ)
    (hdi : d i = m + 1) (hdj : d j = m + 1) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j (tensorBernsteinPoly d c)) =
      tensorBernsteinPoly (Function.update (Function.update d j m) i m)
        (fun α ↦ ((m + 1 : ℕ) : ℝ) ^ 2 *
          (c (Function.update (Function.update α j (α j + 1)) i (α i + 1)) -
           c (Function.update α i (α i + 1)) - c (Function.update α j (α j + 1)) + c α)) := by
  rw [pderiv_tensorBernsteinPoly _ _ j m hdj,
    pderiv_tensorBernsteinPoly _ _ i m (by simp [hij, hdi])]
  congr 1; ext α
  rw [show Function.update (Function.update α i (α i + 1)) j
      ((Function.update α i (α i + 1)) j + 1) =
      Function.update (Function.update α j (α j + 1)) i (α i + 1) by
    rw [Function.update_of_ne hij.symm, Function.update_comm hij]]; ring

private lemma eval_scalePoly {ι : Type*} (M : ℝ) (x : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval (fun r ↦ MvPolynomial.C (1 / (2 * M)) *
        (MvPolynomial.X r + MvPolynomial.C M)) P) =
      MvPolynomial.eval (fun r ↦ (x r + M) / (2 * M)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_C, MvPolynomial.eval_add,
      MvPolynomial.eval_X, hp]; ring

private lemma pderiv_scalePoly {ι : Type*} (M : ℝ) (i : ι) (P : MvPolynomial ι ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.aeval (fun r ↦ MvPolynomial.C (1 / (2 * M)) *
        (MvPolynomial.X r + MvPolynomial.C M)) P) =
      MvPolynomial.C (1 / (2 * M)) * MvPolynomial.aeval (fun r ↦ MvPolynomial.C (1 / (2 * M)) *
        (MvPolynomial.X r + MvPolynomial.C M)) (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    have hmap : ∀ a b : MvPolynomial ι ℝ,
        MvPolynomial.aeval (fun r ↦ MvPolynomial.C (1 / (2 * M)) *
            (MvPolynomial.X r + MvPolynomial.C M)) (a + b) =
          MvPolynomial.aeval (fun r ↦ MvPolynomial.C (1 / (2 * M)) *
            (MvPolynomial.X r + MvPolynomial.C M)) a +
          MvPolynomial.aeval (fun r ↦ MvPolynomial.C (1 / (2 * M)) *
            (MvPolynomial.X r + MvPolynomial.C M)) b := fun _ _ ↦ map_add _ _ _
    rw [map_add, hmap, mul_add]
  | mul_X p m hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, hp, map_add, MvPolynomial.pderiv_C, add_zero]
    split_ifs with him
    · subst him; simp only [mul_one, map_one]; ring
    · simp only [mul_zero, map_zero, add_zero]; ring

private lemma coordPartial_rescale {ι : Type*} [Finite ι] [DecidableEq ι] {h : (ι → ℝ) → ℝ}
    (hh : Differentiable ℝ h) (M : ℝ) (j : ι) (u : ι → ℝ) :
    coordPartial j (fun v ↦ h (fun r ↦ -M + 2 * M * v r)) u =
      (2 * M) * coordPartial j h (fun r ↦ -M + 2 * M * u r) := by
  rw [coordPartial_eq_deriv_update]
  let w : ι → ℝ := fun r ↦ -M + 2 * M * u r
  rw [show (fun t : ℝ ↦ h (fun r ↦ -M + 2 * M * Function.update u j t r)) =
      (fun s : ℝ ↦ h (Function.update w j s)) ∘ (fun t : ℝ ↦ -M + 2 * M * t) by
    ext t; congr 1; ext r; by_cases hr : r = j
    · subst hr; simp [w]
    · simp [hr, w]]
  have h1 : HasDerivAt (fun s : ℝ ↦ h (Function.update w j s)) (coordPartial j h w) (w j) := by
    simpa [w] using hasDerivAt_update_coordPartial hh j w (w j)
  have h2 : HasDerivAt (fun t : ℝ ↦ -M + 2 * M * t) (2 * M) (u j) := by
    simpa using ((hasDerivAt_id (u j)).const_mul (2 * M)).const_add (-M)
  rw [(HasDerivAt.comp (u j) h1 h2).deriv]; ring

private lemma tendstoUniformlyOn_const_mul_left {α : Type*} {K : Set α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1))
    (hf : TendstoUniformlyOn f g atTop K) (hg_bdd : ∃ C : ℝ, ∀ x ∈ K, |g x| ≤ C) :
    TendstoUniformlyOn (fun n x ↦ c n * f n x) g atTop K := by
  obtain ⟨C, hC⟩ := hg_bdd; let C' := max 1 C
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢; intro ε hε
  have hc_lt2 : ∀ᶠ n in atTop, |c n| < 2 :=
    ((Metric.tendsto_nhds.mp hc) 1 zero_lt_one).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn
      rw [show c n = (c n - 1) + 1 by ring]
      exact (abs_add_le (c n - 1) 1).trans_lt (by rw [abs_one]; linarith)
  have hc_diff : ∀ᶠ n in atTop, |c n - 1| < ε / (2 * C') :=
    ((Metric.tendsto_nhds.mp hc) (ε / (2 * C')) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  filter_upwards [hf (ε / 4) (by positivity), hc_lt2, hc_diff] with n hfn hc2 hcd x hx
  simp_rw [Real.dist_eq] at hfn ⊢
  have hgx : |g x| ≤ C' := (hC x hx).trans (le_max_right 1 C)
  calc |g x - c n * f n x| = |c n * (g x - f n x) + (1 - c n) * g x| := by ring_nf
    _ ≤ |c n| * |g x - f n x| + |c n - 1| * |g x| := by
        rw [show c n * (g x - f n x) + (1 - c n) * g x =
          c n * (g x - f n x) + (-(c n - 1)) * g x by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_neg]
    _ < 2 * (ε / 4) + (ε / (2 * C')) * C' := add_lt_add_of_le_of_lt
        (mul_le_mul hc2.le (hfn x hx).le (abs_nonneg _) (by positivity))
        ((mul_le_mul_of_nonneg_left hgx (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hcd hC'_pos))
    _ = ε := by have hC0 : C' ≠ 0 := hC'_pos.ne'; field_simp; ring

private lemma tendstoUniformlyOn_rescale {ι : Type*} {M : ℝ} (hM : 0 < M)
    {Qn : ℕ → (ι → ℝ) → ℝ} {h H : (ι → ℝ) → ℝ} {c : ℝ}
    (hQ : TendstoUniformlyOn Qn h atTop {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1})
    (hH : ∀ x, H x = c * h (fun r ↦ (x r + M) / (2 * M))) :
    TendstoUniformlyOn (fun n x ↦ c * Qn n (fun r ↦ (x r + M) / (2 * M))) H atTop
      {x : ι → ℝ | ∀ r, x r ∈ Set.Icc (-M) M} := by
  rw [Metric.tendstoUniformlyOn_iff] at hQ ⊢; intro ε hε
  let C : ℝ := max 1 |c|; have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 |c|)
  filter_upwards [hQ (ε / C) (div_pos hε hC)] with n hn x hx
  have hLx : ∀ r, (x r + M) / (2 * M) ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    ⟨div_nonneg (by linarith [(hx r).1]) (by positivity),
     div_le_one_of_le₀ (by linarith [(hx r).2]) (by positivity)⟩
  rw [Real.dist_eq, hH x, ← mul_sub, abs_mul]
  calc |c| * |h (fun r ↦ (x r + M) / (2 * M)) - Qn n (fun r ↦ (x r + M) / (2 * M))|
      ≤ C * |h (fun r ↦ (x r + M) / (2 * M)) - Qn n (fun r ↦ (x r + M) / (2 * M))| :=
        mul_le_mul_of_nonneg_right (le_max_right 1 |c|) (abs_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hn _ hLx) hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

private lemma bernstein_mem_and_sub_le {a m N : ℕ} (ha : a ≤ m) (hm : m < N) (hm0 : 0 < m)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo ((a : ℝ) / N) (((a + (N - m) : ℕ) : ℝ) / N)) :
    θ ∈ Set.Icc (0 : ℝ) 1 ∧ |θ - (a : ℝ) / m| ≤ ((N - m : ℕ) : ℝ) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_le_of_lt hm0.le hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  refine ⟨⟨(div_nonneg (Nat.cast_nonneg _) (by positivity)).trans hθ.1.le,
    hθ.2.le.trans (div_le_one_of_le₀ (by exact_mod_cast by omega) (by positivity))⟩, ?_⟩
  have hmN : ((N - m : ℕ) : ℝ) = (N : ℝ) - m := by exact_mod_cast (Nat.cast_sub hm.le)
  have h1 : (a : ℝ) / N ≤ (a : ℝ) / m :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos (Nat.cast_le.mpr hm.le)
  have h2 : (a : ℝ) / m - (a : ℝ) / N ≤ ((N - m : ℕ) : ℝ) / N := by
    rw [div_sub_div _ _ hm_pos.ne' hN_pos.ne', div_le_div_iff₀ (mul_pos hm_pos hN_pos) hN_pos, hmN,
      show ((a : ℝ) * N - m * a) * N = (a : ℝ) * ((N - m) * N) by ring,
      show (N - m : ℝ) * (m * N) = (m : ℝ) * ((N - m) * N) by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha)
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm.le)) hN_pos.le)
  have h3 : ((a + (N - m) : ℕ) : ℝ) / N - (a : ℝ) / m ≤ ((N - m : ℕ) : ℝ) / N := by
    have h4 : ((a + (N - m) : ℕ) : ℝ) / N = (a : ℝ) / N + ((N - m : ℕ) : ℝ) / N := by
      push_cast; ring
    linarith
  rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]

private lemma p0_mem_Icc {n a : ℕ} (ha : a ≤ n + 3) :
    (a : ℝ) / ((n + 3 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
   div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)⟩

private lemma p0_update_eq {ι : Type*} [DecidableEq ι] (n : ℕ) (α : ι → ℕ) (r₀ : ι) (k : ℕ) :
    (fun r ↦ (Function.update α r₀ k r : ℝ) / ((n + 3 : ℕ) : ℝ)) =
      Function.update (fun r ↦ (α r : ℝ) / ((n + 3 : ℕ) : ℝ)) r₀
        ((k : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
  ext r; by_cases hr : r = r₀
  · subst hr; simp
  · simp [hr]

private lemma tendstoUniformlyOn_tensorBernstein_update1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : (ι → ℝ) → ℝ} (hh : Continuous h) (i : ι) (k : ℕ) (_hk : 1 ≤ k ∧ k ≤ 2)
    (c : ℕ → (ι → ℕ) → ℝ)
    (hmvt : ∀ n α, ∃ θ : ℝ, θ ∈ Set.Ioo ((α i : ℝ) / ((n + 3 : ℕ) : ℝ))
        ((((α i + k : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) ∧
      c n α = h (Function.update (fun r ↦ (α r : ℝ) / ((n + 3 : ℕ) : ℝ)) i θ)) :
    TendstoUniformlyOn (fun n u ↦ ∑ α ∈ Fintype.piFinset (fun r ↦
        Finset.range (Function.update (fun _ ↦ n + 3) i (n + 3 - k) r + 1)),
      c n α * ∏ r : ι, (bernsteinPolynomial ℝ
        (Function.update (fun _ ↦ n + 3) i (n + 3 - k) r) (α r)).eval (u r))
      h atTop {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1} := by
  let p0 (n : ℕ) (α : ι → ℕ) (r : ι) : ℝ := (α r : ℝ) / ((n + 3 : ℕ) : ℝ)
  let d1 (n : ℕ) : ι → ℕ := Function.update (fun _ ↦ n + 3) i (n + 3 - k)
  choose θ hθ_mem hθ_eq using hmvt
  let p1 (n : ℕ) (α : ι → ℕ) : ι → ℝ := Function.update (p0 n α) i (θ n α)
  simp_rw [hθ_eq]
  have hmb (n : ℕ) (α : ι → ℕ) (hα : ∀ r, α r < d1 n r + 1) (r : ι) :
      p1 n α r ∈ Set.Icc (0 : ℝ) 1 ∧
        |p1 n α r - (α r : ℝ) / d1 n r| ≤ (k : ℝ) / ((n + 3 : ℕ) : ℝ) := by
    by_cases hr : r = i
    · subst hr; simp only [p1, Function.update_self, show d1 n r = n + 3 - k by simp [d1]]
      simpa [show ((n + 3 - (n + 3 - k) : ℕ) : ℝ) = (k : ℝ) by
        rw [show n + 3 - (n + 3 - k) = k by omega]] using
        bernstein_mem_and_sub_le (m := n + 3 - k) (N := n + 3)
          (Nat.le_of_lt_succ (by simpa [d1] using hα r)) (by omega) (by omega)
          (by simpa [show n + 3 - (n + 3 - k) = k by omega] using hθ_mem n α)
    · simp only [p1, Function.update_of_ne hr, p0, show d1 n r = n + 3 by simp [d1, hr],
        sub_self, abs_zero]
      exact ⟨p0_mem_Icc (Nat.le_of_lt_succ (by simpa [d1, hr] using hα r)), by positivity⟩
  exact tendsto_tensorBernstein_sum hh
    (fun n r ↦ by
      by_cases hr : r = i
      · subst hr; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hr]; omega)
    (fun n α hα r ↦ (hmb n α hα r).1) (fun n α hα r ↦ (hmb n α hα r).2)
    ((tendsto_const_nhds (x := (k : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))

private lemma tendstoUniformlyOn_mvBernstein_pderiv2_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) {i j : ι} (hij : i ≠ j) :
    TendstoUniformlyOn (fun n u ↦ MvPolynomial.eval u (MvPolynomial.pderiv i
        (MvPolynomial.pderiv j (tensorBernsteinPoly (fun _ ↦ n + 3)
          fun α ↦ g (fun r ↦ (α r : ℝ) / ((n + 3 : ℕ) : ℝ))))))
      (coordPartial i (coordPartial j g)) atTop {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1} := by
  let p0 (n : ℕ) (α : ι → ℕ) (r : ι) : ℝ := (α r : ℝ) / ((n + 3 : ℕ) : ℝ)
  let d2 (n : ℕ) : ι → ℕ := Function.update (Function.update (fun _ ↦ n + 3) j (n + 2)) i (n + 2)
  have hmvt (n : ℕ) (α : ι → ℕ) : ∃ (θj θi : ℝ),
      θj ∈ Set.Ioo (p0 n α j) ((((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) ∧
      θi ∈ Set.Ioo (p0 n α i) ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) ∧
      ((n + 3 : ℕ) : ℝ) ^ 2 *
        (g (p0 n (Function.update (Function.update α j (α j + 1)) i (α i + 1))) -
         g (p0 n (Function.update α i (α i + 1))) -
         g (p0 n (Function.update α j (α j + 1))) + g (p0 n α)) =
        coordPartial i (coordPartial j g)
          (Function.update (Function.update (p0 n α) j θj) i θi) := by
    let wi := Function.update (p0 n α) i ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)))
    let ψ (t : ℝ) : ℝ := g (Function.update wi j t) - g (Function.update (p0 n α) j t)
    let ψ' (t : ℝ) : ℝ :=
      coordPartial j g (Function.update wi j t) - coordPartial j g (Function.update (p0 n α) j t)
    have hgd := hg.differentiable two_ne_zero
    have hup1 : Continuous (Function.update wi j) := (differentiable_update_coord wi j).continuous
    have hup2 : Continuous (Function.update (p0 n α) j) :=
      (differentiable_update_coord (p0 n α) j).continuous
    have hlt_j : p0 n α j < (((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (α j)) (by positivity)
    obtain ⟨θj, hθj, hslope_j⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt_j
      ((hgd.continuous.comp hup1).sub (hgd.continuous.comp hup2)).continuousOn
      (fun t _ ↦ (hasDerivAt_update_coordPartial hgd j wi t).sub
        (hasDerivAt_update_coordPartial hgd j (p0 n α) t))
    have hlt_i : Function.update (p0 n α) j θj i < (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
      rw [Function.update_of_ne hij]
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (α i)) (by positivity)
    obtain ⟨θi, hθi, hdiff_i⟩ := exists_coordPartial_eq_diff_of_lt
      ((contDiff_one_coordPartial hg j).differentiable one_ne_zero)
      (Function.update (p0 n α) j θj) i hlt_i
    rw [Function.update_of_ne hij] at hθi
    refine ⟨θj, θi, hθj, hθi, ?_⟩
    have hψ_eq : (g (p0 n (Function.update (Function.update α j (α j + 1)) i (α i + 1))) -
          g (p0 n (Function.update α i (α i + 1))) -
          g (p0 n (Function.update α j (α j + 1))) + g (p0 n α)) =
        ψ ((((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) - ψ (p0 n α j) := by
      simp only [p0, p0_update_eq]; rw [Function.update_comm hij.symm]
      have hwj : Function.update wi j (p0 n α j) = wi := by
        ext r; by_cases hr : r = j <;> simp [p0, wi, hij.symm, hr]
      have hp0j : Function.update (p0 n α) j (p0 n α j) = p0 n α := by
        ext r; by_cases hr : r = j <;> simp [hr]
      have heq1 : Function.update (Function.update (fun r ↦ (α r : ℝ) / ((n + 3 : ℕ) : ℝ))
          i (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) j
          (((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) =
          Function.update wi j (((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) := rfl
      rw [heq1]
      dsimp only [ψ]; rw [hwj, hp0j]; ring
    have hψ'_eq : ψ' θj = ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) - p0 n α i) *
        coordPartial i (coordPartial j g)
          (Function.update (Function.update (p0 n α) j θj) i θi) := by
      dsimp [ψ']
      rw [show Function.update wi j θj = Function.update (Function.update (p0 n α) j θj) i
          ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) by dsimp [wi]; rw [Function.update_comm hij]]
      conv_lhs => rhs; rw [show Function.update (p0 n α) j θj =
        Function.update (Function.update (p0 n α) j θj) i (p0 n α i) by
        ext r; by_cases hri : r = i
        · subst hri; simp [Function.update_of_ne hij]
        · simp [hri]]
      rw [Function.update_of_ne hij] at hdiff_i; exact hdiff_i
    rw [hψ_eq, show ψ ((((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) - ψ (p0 n α j) =
        ((((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) - p0 n α j) * ψ' θj by
        rw [hslope_j, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt_j.ne')], hψ'_eq,
      show (((α j + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) - p0 n α j = 1 / ((n + 3 : ℕ) : ℝ) by
        dsimp [p0]; push_cast; ring,
      show (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) - p0 n α i = 1 / ((n + 3 : ℕ) : ℝ) by
        dsimp [p0]; push_cast; ring]
    have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  choose θj θi hθj_mem hθi_mem hθ_eq using hmvt
  let p2 (n : ℕ) (α : ι → ℕ) : ι → ℝ :=
    Function.update (Function.update (p0 n α) j (θj n α)) i (θi n α)
  rw [show (fun n u ↦ MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv j
        (tensorBernsteinPoly (fun _ ↦ n + 3) fun α ↦ g (p0 n α))))) =
      fun n u ↦ ∑ α ∈ Fintype.piFinset (fun r ↦ Finset.range (d2 n r + 1)),
        coordPartial i (coordPartial j g) (p2 n α) *
          ∏ r : ι, (bernsteinPolynomial ℝ (d2 n r) (α r)).eval (u r) from
    funext fun n ↦ funext fun u ↦ by
      rw [pderiv_pderiv_ne_tensorBernsteinPoly _ _ hij (n + 2) rfl rfl, eval_tensorBernsteinPoly]
      exact Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) (hθ_eq n α)]
  have hmem_sub (n : ℕ) (α : ι → ℕ) (hα : ∀ r, α r < d2 n r + 1) (r : ι) :
      p2 n α r ∈ Set.Icc (0 : ℝ) 1 ∧
        |p2 n α r - (α r : ℝ) / d2 n r| ≤ 1 / ((n + 3 : ℕ) : ℝ) := by
    by_cases hri : r = i
    · subst hri; simp only [p2, Function.update_self, show d2 n r = n + 2 by simp [d2]]
      simpa [p0, show ((n + 3 - (n + 2) : ℕ) : ℝ) = 1 by norm_num] using
        bernstein_mem_and_sub_le (m := n + 2) (N := n + 3)
          (Nat.le_of_lt_succ (by simpa [d2] using hα r)) (by omega) (Nat.succ_pos _)
          (by simpa [p0, show n + 3 - (n + 2) = 1 by omega] using hθi_mem n α)
    · by_cases hrj : r = j
      · have hd2j : d2 n r = n + 2 := by subst hrj; simp [d2, hri]
        have hai : α r ≤ n + 2 := Nat.le_of_lt_succ (hd2j ▸ hα r)
        rw [show p2 n α r = θj n α by subst hrj; simp [p2, Function.update_of_ne hri], hd2j]
        simpa [p0, show ((n + 3 - (n + 2) : ℕ) : ℝ) = 1 by norm_num] using
          bernstein_mem_and_sub_le (m := n + 2) (N := n + 3) hai (by omega) (Nat.succ_pos _)
            (by subst hrj; simpa [p0, show n + 3 - (n + 2) = 1 by omega] using hθj_mem n α)
      · simp only [p2, Function.update_of_ne hri, Function.update_of_ne hrj, p0,
          show d2 n r = n + 3 by simp [d2, hri, hrj], sub_self, abs_zero]
        exact ⟨p0_mem_Icc (Nat.le_of_lt_succ (by simpa [d2, hri, hrj] using hα r)), by positivity⟩
  refine tendsto_tensorBernstein_sum
    (continuous_coordPartial_of_contDiff_one (contDiff_one_coordPartial hg j) i)
    (fun n r ↦ by
      by_cases hri : r = i
      · subst hri; simp [d2]
      · by_cases hrj : r = j
        · subst hrj; simp [d2, hri]
        · simp only [d2, Function.update_of_ne hri, Function.update_of_ne hrj]; omega)
    (fun n α hα r ↦ (hmem_sub n α hα r).1) (fun n α hα r ↦ (hmem_sub n α hα r).2)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))

/-- **Multivariate `C²` tensor-product Bernstein polynomial approximation**: any `F : (ι → ℝ) → ℝ`
with `ContDiff ℝ 2 F` on `ι → ℝ` (`[Fintype ι] [DecidableEq ι]`) is approximated uniformly on
every closed hypercube `[-M, M]^ι` (`0 < M`) by a sequence of multivariate polynomials `Pn`
simultaneously in value, all first coordinate partial derivatives `coordPartial i`, and all second
coordinate partial derivatives `coordPartial i (coordPartial j)`. -/
theorem exists_mvPolynomial_approx_contDiff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {M : ℝ} (hM : 0 < M) :
    ∃ Pn : ℕ → MvPolynomial ι ℝ,
      TendstoUniformlyOn (fun n x ↦ MvPolynomial.eval x (Pn n)) F atTop
        {x : ι → ℝ | ∀ r, x r ∈ Set.Icc (-M) M} ∧
      (∀ i : ι, TendstoUniformlyOn (fun n x ↦ MvPolynomial.eval x (MvPolynomial.pderiv i (Pn n)))
        (coordPartial i F) atTop {x : ι → ℝ | ∀ r, x r ∈ Set.Icc (-M) M}) ∧
      (∀ i j : ι, TendstoUniformlyOn
        (fun n x ↦ MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Pn n))))
        (coordPartial i (coordPartial j F)) atTop {x : ι → ℝ | ∀ r, x r ∈ Set.Icc (-M) M}) := by
  classical
  let K01 : Set (ι → ℝ) := {u : ι → ℝ | ∀ r, u r ∈ Set.Icc (0 : ℝ) 1}
  let T : (ι → ℝ) → (ι → ℝ) := fun u r ↦ -M + 2 * M * u r
  let g : (ι → ℝ) → ℝ := fun u ↦ F (T u)
  have hT_cd : ContDiff ℝ 2 T := contDiff_pi.2 fun r ↦ contDiff_const.add
    (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) r).contDiff)
  have hg_cd : ContDiff ℝ 2 g := hF.comp hT_cd
  have hF_diff : Differentiable ℝ F := hF.differentiable two_ne_zero
  have hTL (x : ι → ℝ) : T (fun r ↦ (x r + M) / (2 * M)) = x := by
    ext r; dsimp [T]; have hM0 : M ≠ 0 := hM.ne'; field_simp; ring
  let scaleMap : ι → MvPolynomial ι ℝ := fun r ↦
    MvPolynomial.C (1 / (2 * M)) * (MvPolynomial.X r + MvPolynomial.C M)
  let p0 (n : ℕ) (α : ι → ℕ) (r : ι) : ℝ := (α r : ℝ) / ((n + 3 : ℕ) : ℝ)
  let Bn (n : ℕ) : MvPolynomial ι ℝ := tensorBernsteinPoly (fun _ ↦ n + 3) fun α ↦ g (p0 n α)
  let Pn (n : ℕ) : MvPolynomial ι ℝ := MvPolynomial.aeval scaleMap (Bn n)
  refine ⟨Pn, ?_, ?_, ?_⟩
  · have hQ0 : TendstoUniformlyOn (fun n u ↦ MvPolynomial.eval u (Bn n)) g atTop K01 := by
      simp_rw [show ∀ n u, MvPolynomial.eval u (Bn n) =
        ∑ α ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range ((n + 3) + 1)),
          g (p0 n α) * ∏ r : ι, (bernsteinPolynomial ℝ (n + 3) (α r)).eval (u r) from
        fun n u ↦ eval_tensorBernsteinPoly _ _ _]
      exact tendsto_tensorBernstein_sum hg_cd.continuous (fun _ _ ↦ by omega)
        (fun n α hα r ↦ p0_mem_Icc (Nat.le_of_lt_succ (hα r)))
        (fun n α _ r ↦ by rw [sub_self, abs_zero]) tendsto_const_nhds
    refine TendstoUniformlyOn.congr
      (tendstoUniformlyOn_rescale hM (c := 1) hQ0 (fun x ↦ by
        simp only [g, one_mul]; exact congrArg F (hTL x).symm)) ?_
    exact Eventually.of_forall fun n x _ ↦ by
      change 1 * MvPolynomial.eval _ (Bn n) = MvPolynomial.eval x (MvPolynomial.aeval _ (Bn n))
      rw [one_mul, eval_scalePoly]
  · intro i
    have hmvt (n : ℕ) (α : ι → ℕ) : ∃ θ : ℝ, θ ∈ Set.Ioo ((α i : ℝ) / ((n + 3 : ℕ) : ℝ))
          ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) ∧
        ((n + 3 : ℕ) : ℝ) * (g (p0 n (Function.update α i (α i + 1))) - g (p0 n α)) =
          coordPartial i g (Function.update (p0 n α) i θ) := by
      have hlt : (α i : ℝ) / ((n + 3 : ℕ) : ℝ) < (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) :=
        div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (α i)) (by positivity)
      obtain ⟨θ, hθ, hdiff⟩ := exists_coordPartial_eq_diff_of_lt
        (hg_cd.differentiable two_ne_zero) (p0 n α) i hlt
      refine ⟨θ, hθ, ?_⟩
      have hp0_self : Function.update (p0 n α) i ((α i : ℝ) / ((n + 3 : ℕ) : ℝ)) = p0 n α := by
        ext r; by_cases hr : r = i <;> simp [p0, hr]
      have hdiff' : g (Function.update (p0 n α) i ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)))) -
          g (p0 n α) = ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) -
            (α i : ℝ) / ((n + 3 : ℕ) : ℝ)) *
            coordPartial i g (Function.update (p0 n α) i θ) := by
        have hp0_i : p0 n α i = (α i : ℝ) / ((n + 3 : ℕ) : ℝ) := rfl
        calc g (Function.update (p0 n α) i (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) - g (p0 n α)
            = g (Function.update (p0 n α) i (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) -
                g (Function.update (p0 n α) i (p0 n α i)) := by rw [hp0_i, hp0_self]
          _ = (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) - p0 n α i) *
                coordPartial i g (Function.update (p0 n α) i θ) := hdiff
          _ = _ := by rw [hp0_i]
      rw [show p0 n (Function.update α i (α i + 1)) =
          Function.update (p0 n α) i ((((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) from
          p0_update_eq n α i (α i + 1),
        hdiff', show (((α i + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) - (α i : ℝ) / ((n + 3 : ℕ) : ℝ) =
          1 / ((n + 3 : ℕ) : ℝ) by push_cast; ring]
      have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hQ1 : TendstoUniformlyOn (fun n u ↦ MvPolynomial.eval u (MvPolynomial.pderiv i (Bn n)))
        (coordPartial i g) atTop K01 := by
      rw [show (fun n u ↦ MvPolynomial.eval u (MvPolynomial.pderiv i (Bn n))) = fun n u ↦
          ∑ α ∈ Fintype.piFinset (fun r ↦
            Finset.range (Function.update (fun _ ↦ n + 3) i (n + 3 - 1) r + 1)),
          (((n + 3 : ℕ) : ℝ) * (g (p0 n (Function.update α i (α i + 1))) - g (p0 n α))) *
            ∏ r : ι, (bernsteinPolynomial ℝ
              (Function.update (fun _ ↦ n + 3) i (n + 3 - 1) r) (α r)).eval (u r) from
        funext fun n ↦ funext fun u ↦ by
          rw [show Bn n = tensorBernsteinPoly (fun _ ↦ n + 3) (fun α ↦ g (p0 n α)) from rfl,
            pderiv_tensorBernsteinPoly _ _ i (n + 2) rfl, show n + 2 = n + 3 - 1 from rfl,
            eval_tensorBernsteinPoly]
          rfl]
      exact tendstoUniformlyOn_tensorBernstein_update1
        (continuous_coordPartial_of_contDiff_one (hg_cd.of_le (by norm_num)) i)
        i 1 ⟨le_rfl, by omega⟩
        (fun n α ↦ ((n + 3 : ℕ) : ℝ) *
          (g (p0 n (Function.update α i (α i + 1))) - g (p0 n α))) hmvt
    refine TendstoUniformlyOn.congr
      (tendstoUniformlyOn_rescale hM (c := 1 / (2 * M)) hQ1 (fun x ↦ by
        rw [coordPartial_rescale hF_diff M i]
        change coordPartial i F x = 1 / (2 * M) * (2 * M * coordPartial i F (T _))
        rw [hTL x]; have hM0 : M ≠ 0 := hM.ne'; field_simp)) ?_
    exact Eventually.of_forall fun n x _ ↦ by
      dsimp only [Pn, scaleMap]
      rw [pderiv_scalePoly, MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_scalePoly]
  · intro i j
    have hFj_diff : Differentiable ℝ (coordPartial j F) :=
      (contDiff_one_coordPartial hF j).differentiable one_ne_zero
    have hQ2 : TendstoUniformlyOn
        (fun n u ↦ MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv j (Bn n))))
        (coordPartial i (coordPartial j g)) atTop K01 := by
      by_cases hij : i = j
      · subst hij
        have hgii_cont : Continuous (coordPartial i (coordPartial i g)) :=
          continuous_coordPartial_of_contDiff_one (contDiff_one_coordPartial hg_cd i) i
        have hmvt (n : ℕ) (α : ι → ℕ) : ∃ θ : ℝ, θ ∈ Set.Ioo (p0 n α i)
              ((((α i + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ))) ∧
            ((n + 3 : ℕ) : ℝ) ^ 2 * (g (p0 n (Function.update α i (α i + 2))) -
              2 * g (p0 n (Function.update α i (α i + 1))) + g (p0 n α)) =
              coordPartial i (coordPartial i g) (Function.update (p0 n α) i θ) := by
          let δ : ℝ := 1 / ((n + 3 : ℕ) : ℝ)
          obtain ⟨θ, hθ, hdiff⟩ := exists_coordPartial2_eq_second_diff hg_cd (p0 n α) i (p0 n α i)
            (by positivity : 0 < δ)
          have hth : θ ∈ Set.Ioo (p0 n α i) (((α i + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
            simpa only [p0, δ, show (α i : ℝ) / ((n + 3 : ℕ) : ℝ) +
              2 * (1 / ((n + 3 : ℕ) : ℝ)) = (((α i + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) by
              push_cast; ring] using hθ
          refine ⟨θ, hth, ?_⟩
          have hu1 : p0 n (Function.update α i (α i + 1)) =
              Function.update (p0 n α) i (p0 n α i + δ) := by
            dsimp only [p0]; rw [p0_update_eq]; dsimp only [δ]; push_cast; ring_nf
          have hu2 : p0 n (Function.update α i (α i + 2)) =
              Function.update (p0 n α) i (p0 n α i + 2 * δ) := by
            dsimp only [p0]; rw [p0_update_eq]; dsimp only [δ]; push_cast; ring_nf
          have hu0 : p0 n α = Function.update (p0 n α) i (p0 n α i) := by
            ext r; by_cases hr : r = i <;> simp [hr]
          rw [hu1, hu2]; conv_lhs => rhs; rhs; rw [hu0]
          rw [hdiff]; dsimp only [δ]; have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        have hsum_unif := tendstoUniformlyOn_tensorBernstein_update1 (c := fun n α ↦
          ((n + 3 : ℕ) : ℝ) ^ 2 * (g (p0 n (Function.update α i (α i + 2))) -
            2 * g (p0 n (Function.update α i (α i + 1))) + g (p0 n α)))
          hgii_cont i 2 ⟨by omega, le_rfl⟩ hmvt
        rw [show (fun n u ↦ MvPolynomial.eval u
              (MvPolynomial.pderiv i (MvPolynomial.pderiv i (Bn n)))) =
            fun n u ↦ (((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) * ∑ α ∈ Fintype.piFinset (fun r ↦
                Finset.range (Function.update (fun _ ↦ n + 3) i (n + 3 - 2) r + 1)),
              (((n + 3 : ℕ) : ℝ) ^ 2 * (g (p0 n (Function.update α i (α i + 2))) -
                2 * g (p0 n (Function.update α i (α i + 1))) + g (p0 n α))) *
                ∏ r : ι, (bernsteinPolynomial ℝ
                  (Function.update (fun _ ↦ n + 3) i (n + 3 - 2) r) (α r)).eval (u r) from
          funext fun n ↦ funext fun u ↦ by
            rw [show Bn n = tensorBernsteinPoly (fun _ ↦ n + 3) (fun α ↦ g (p0 n α)) from rfl,
              pderiv_pderiv_self_tensorBernsteinPoly _ _ i (n + 1) rfl,
              show n + 1 = n + 3 - 2 from rfl, eval_tensorBernsteinPoly, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [show (n + 3 - 2 + 1 : ℕ) = n + 2 from by omega,
              show (n + 3 - 2 + 2 : ℕ) = n + 3 from by omega]; field_simp]
        obtain ⟨Cij, hCij⟩ := isCompact_unitCube.exists_bound_of_continuousOn hgii_cont.continuousOn
        exact tendstoUniformlyOn_const_mul_left (by
          rw [show (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) =
              fun n ↦ 1 - 1 / ((n + 3 : ℕ) : ℝ) from funext fun n ↦ by
            have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp; ring]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))) hsum_unif
          ⟨Cij, fun u hu ↦ by simpa [Real.norm_eq_abs] using hCij u hu⟩
      · exact tendstoUniformlyOn_mvBernstein_pderiv2_ne hg_cd hij
    refine TendstoUniformlyOn.congr
      (tendstoUniformlyOn_rescale hM (c := (1 / (2 * M)) ^ 2) hQ2 (fun x ↦ by
        have heq_g : coordPartial j g = fun v ↦ (2 * M) * coordPartial j F (T v) :=
          funext (coordPartial_rescale hF_diff M j)
        have hconst_mul : coordPartial i (fun v ↦ (2 * M) * coordPartial j F (T v))
              (fun r ↦ (x r + M) / (2 * M)) =
            (2 * M) * coordPartial i (fun v ↦ coordPartial j F (T v))
              (fun r ↦ (x r + M) / (2 * M)) := by
          rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
          exact deriv_const_mul_field (2 * M)
        rw [heq_g, hconst_mul, coordPartial_rescale hFj_diff M i]
        change coordPartial i (coordPartial j F) x =
          (1 / (2 * M)) ^ 2 * (2 * M * (2 * M * coordPartial i (coordPartial j F) (T _)))
        rw [hTL x]; have hM0 : M ≠ 0 := hM.ne'; field_simp)) ?_
    exact Eventually.of_forall fun n x _ ↦ by
      simp only [Pn, scaleMap, pderiv_scalePoly, MvPolynomial.pderiv_C_mul, eval_scalePoly,
        MvPolynomial.eval_mul, MvPolynomial.eval_C]; ring

end ProbabilityTheory

end
