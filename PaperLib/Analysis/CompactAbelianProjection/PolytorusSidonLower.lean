module

public import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidon

import PaperLib.Analysis.BanachUniversality.Hoeffding
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hypercontractive Bohnenblust–Hille Polytorus Sidon Lower Bound

This module gives a self-contained proof under standard Lean axioms of the Kahane–Salem–Zygmund
lower bound on `sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n))` for polytori
`Fin n → Circle`:

$$500^{-m} \Bigl(\frac{n + m}{m}\Bigr)^{\frac{m - 1}{2}} \le
\mathrm{Sid}\bigl(\Lambda_1(m, n)\bigr) \qquad (m \ge 1,\, n \ge 1).$$

The proof combines:
1. An angular $(64 m)^n$-net on `Fin n → Circle` with mesh at most `1 / (8 * m)` in `ℂ`.
2. A univariate Cauchy coefficient extraction on circles of radius `8` reducing the supremum norm
   of an $m$-homogeneous analytic trigonometric polynomial on `Fin n → Circle` to at most twice its
   maximum over the $(64 m)^n$-net via `norm_evalTorusPoly_le_of_ball`.
3. Deterministic finite Hoeffding concentration (`NormedSpace.JohnsonSzankowski.hoeffding_exists`)
   selecting signs `±1` for the `choose (n + m - 1) m` monomials simultaneously across real and
   imaginary parts of the $(64 m)^n$ net evaluations.

## Main declarations

- `PontryaginDual.le_sidonConstant_torusAnalyticL1Sphere`: explicit hypercontractive lower bound
  `500 ^ (-(m : ℤ)) * (((n : ℝ) + m) / m) ^ ((m - 1 : ℝ) / 2)` for `m ≥ 1`, `n ≥ 1`.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Polynomial Real

namespace PontryaginDual

open PaperLib.PontryaginDual

/-! ### 1. Net Discretization on `Fin n → Circle` via Cauchy Coefficient Bounds -/

private lemma integrable_of_cont_circle_low {E : Type*} [NormedAddCommGroup E] {f : Circle → E}
    (hf : Continuous f) : Integrable f (TauCeti.haarProb Circle) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe_zpow_circle_low (k : ℤ) :
    Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k :=
    funext fun z ↦ (Circle.coe_zpow z k).symm
  rw [h]; exact continuous_subtypeVal.comp (continuous_zpow k)

private lemma sum_toNat_eq_of_mem_sphere_low {m n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ torusAnalyticL1Sphere m n) : ∑ j : Fin n, (α j).toNat = m := by
  have hαS := mem_torusAnalyticL1Sphere.mp hα
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← hαS.2]
  exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hαS.1 j)

private lemma norm_circle_exp_sub_le (x y : ℝ) :
    ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ ≤ |x - y| := by
  have harg : (y : ℂ) * Complex.I + Complex.I * ((x - y : ℝ) : ℂ) = (x : ℂ) * Complex.I := by
    push_cast; ring
  have heq : (Circle.exp x : ℂ) - (Circle.exp y : ℂ) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [Circle.coe_exp, Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add, harg]
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private def gridAngle (L : ℕ) (q : Fin L) : ℝ :=
  -Real.pi + 2 * Real.pi * (q : ℝ) / (L : ℝ)

private def gridPt (L : ℕ) (q : Fin L) : Circle :=
  Circle.exp (gridAngle L q)

private lemma exists_gridPt_norm_sub_le {m : ℕ} (hm : 1 ≤ m) (z : Circle) :
    ∃ q : Fin (64 * m), ‖(gridPt (64 * m) q : ℂ) - (z : ℂ)‖ ≤ 1 / (8 * (m : ℝ)) := by
  set L : ℕ := 64 * m
  have hL_pos : 0 < L := by omega
  have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  set t : ℝ := Complex.arg (z : ℂ)
  have ht_lo : -Real.pi < t := Complex.neg_pi_lt_arg (z : ℂ)
  have ht_hi : t ≤ Real.pi := Complex.arg_le_pi (z : ℂ)
  have hz_eq : Circle.exp t = z := Circle.exp_arg z
  set u : ℝ := (L : ℝ) / (2 * Real.pi) * (t + Real.pi)
  have hu_nn : 0 ≤ u := by
    have hpi := Real.pi_pos
    have hsum : 0 ≤ t + Real.pi := by linarith
    positivity
  have hu_le : u ≤ (L : ℝ) := by
    have hsum : (t + Real.pi) / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc u = (L : ℝ) * ((t + Real.pi) / (2 * Real.pi)) := by ring
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum hL_R.le
      _ = (L : ℝ) := mul_one _
  set k : ℕ := ⌊u⌋₊
  have hk_le : k ≤ L := Nat.floor_le_of_le hu_le
  by_cases hk : k < L
  · refine ⟨⟨k, hk⟩, ?_⟩
    rw [gridPt, gridAngle, ← hz_eq]
    refine (norm_circle_exp_sub_le _ _).trans ?_
    have ht_u : t = 2 * Real.pi / (L : ℝ) * u - Real.pi := by
      dsimp [u]; field_simp [Real.pi_pos.ne', hL_R.ne']; ring
    have hdiff : (-Real.pi + 2 * Real.pi * ((⟨k, hk⟩ : Fin L) : ℝ) / (L : ℝ)) - t =
        -(2 * Real.pi / (L : ℝ) * (u - (k : ℝ))) := by
      dsimp only; rw [ht_u]; ring
    have hk_floor : (k : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk_floor))]
    calc (2 * Real.pi / (L : ℝ)) * (u - (k : ℝ))
        ≤ (2 * Real.pi / (L : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Real.pi / (64 * (m : ℝ)) := by dsimp [L]; push_cast; ring
      _ ≤ 2 * 4 / (64 * (m : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (8 * (m : ℝ)) := by ring
  · have hk_eq : k = L := by omega
    have hL_le_u : (L : ℝ) ≤ u := by
      have h := Nat.floor_le hu_nn
      change (k : ℝ) ≤ u at h
      rwa [hk_eq] at h
    have hu_eq : u = (L : ℝ) := le_antisymm hu_le hL_le_u
    have ht_pi : t = Real.pi := by
      dsimp [u] at hu_eq
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)] at hu_eq
      have hL_ne : (L : ℝ) ≠ 0 := hL_R.ne'
      nlinarith [Real.pi_pos]
    refine ⟨⟨0, hL_pos⟩, ?_⟩
    have hpt_eq : gridPt L ⟨0, hL_pos⟩ = z := by
      have hexp_eq : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
        rw [← Circle.exp_add_two_pi (-Real.pi)]
        congr 1; ring
      rw [gridPt, gridAngle, Fin.val_mk, Nat.cast_zero, mul_zero, zero_div, add_zero, ← hz_eq,
        ht_pi, hexp_eq]
    rw [hpt_eq, sub_self, norm_zero]
    positivity

private lemma geom_eighth_sum_le (m : ℕ) :
    ∑ k ∈ Finset.range m, ((8 : ℝ)⁻¹) ^ (k + 1) ≤ (7 : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [Finset.sum_range_succ']
    have hpow : ∑ k ∈ Finset.range r, ((8 : ℝ)⁻¹) ^ (k + 1 + 1) =
        (8 : ℝ)⁻¹ * ∑ k ∈ Finset.range r, ((8 : ℝ)⁻¹) ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpow]
    linarith

private lemma one_add_inv_pow_le_three {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hadd : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  calc (1 + 1 / (m : ℝ)) ^ m
      ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hadd m
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp 1 := by congr 1; exact mul_one_div_cancel hm_pos.ne'
    _ ≤ 3 := lt_trans Real.exp_one_lt_d9 (by norm_num) |>.le

private lemma norm_evalTorusPoly_le_two_mul_grid {m n : ℕ} (hm : 1 ≤ m) (c : (Fin n → ℤ) → ℂ)
    {G : ℝ} (hgrid : ∀ Q : Fin n → Fin (64 * m),
      ‖evalTorusPoly (torusAnalyticL1Sphere m n) c
        (fun j ↦ (gridPt (64 * m) (Q j) : ℂ))‖ ≤ G) :
    ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere m n) c (fun j ↦ (z j : ℂ))‖ ≤ 2 * G := by
  let S := torusAnalyticL1Sphere m n
  let P : (Fin n → ℂ) → ℂ := evalTorusPoly S c
  let f : C(Fin n → Circle, ℂ) :=
    { toFun := fun z ↦ P (fun j ↦ (z j : ℂ))
      continuous_toFun := continuous_finsetSum S fun α _ ↦ continuous_const.mul
        (continuous_finsetProd Finset.univ fun j _ ↦
          (continuous_subtypeVal.comp (continuous_apply j)).pow _) }
  obtain ⟨z₀, _, hz₀_max⟩ := isCompact_univ.exists_isMaxOn
    (⟨fun _ ↦ 1, Set.mem_univ _⟩ : (Set.univ : Set (Fin n → Circle)).Nonempty)
    f.continuous.norm.continuousOn
  set M : ℝ := ‖f z₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have htorus : ∀ z : Fin n → Circle, ‖P (fun j ↦ (z j : ℂ))‖ ≤ M :=
    fun z ↦ hz₀_max (Set.mem_univ z)
  have hQ_ex : ∀ j : Fin n, ∃ q : Fin (64 * m),
      ‖(gridPt (64 * m) q : ℂ) - (z₀ j : ℂ)‖ ≤ 1 / (8 * (m : ℝ)) :=
    fun j ↦ exists_gridPt_norm_sub_le hm (z₀ j)
  let Q : Fin n → Fin (64 * m) := fun j ↦ (hQ_ex j).choose
  have hδ_le : ∀ j : Fin n, ‖(gridPt (64 * m) (Q j) : ℂ) - (z₀ j : ℂ)‖ ≤ 1 / (8 * (m : ℝ)) :=
    fun j ↦ (hQ_ex j).choose_spec
  let a : Fin n → ℂ := fun j ↦ (z₀ j : ℂ)
  let δ : Fin n → ℂ := fun j ↦ (gridPt (64 * m) (Q j) : ℂ) - (z₀ j : ℂ)
  let Qpoly : ℂ[X] := ∑ α ∈ S, Polynomial.C (c α) *
    ∏ j : Fin n, (Polynomial.C (a j) + Polynomial.C (δ j) * Polynomial.X) ^ (α j).toNat
  have hQdeg : Qpoly.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    calc ∑ j : Fin n, ((Polynomial.C (a j) + Polynomial.C (δ j) * Polynomial.X) ^
            (α j).toNat).natDegree
        ≤ ∑ j : Fin n, (α j).toNat * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ Polynomial.natDegree_pow_le_of_le (α j).toNat ?_
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            (by rw [Polynomial.natDegree_C]; exact zero_le_one)
            ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      _ = m := by simp_rw [mul_one]; exact sum_toNat_eq_of_mem_sphere_low hα
  have hQeval : ∀ ζ : ℂ, Qpoly.eval ζ = P (fun j ↦ a j + ζ * δ j) := fun ζ ↦ by
    dsimp [Qpoly, P]
    rw [Polynomial.eval_finsetSum, evalTorusPoly_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm (δ j) ζ]
  have hQ0 : Qpoly.eval 0 = f z₀ := by
    dsimp [f]; rw [hQeval 0]; simp [P, a]; rfl
  have hQ1 : Qpoly.eval 1 = P (fun j ↦ (gridPt (64 * m) (Q j) : ℂ)) := by
    rw [hQeval 1]; congr 1; funext j; dsimp [a, δ]; ring
  have hQ8 : ∀ t : Circle, ‖Qpoly.eval (8 * (t : ℂ))‖ ≤ 3 * M := fun t ↦ by
    rw [hQeval]
    set r : ℝ := 1 + 1 / (m : ℝ)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let u : Fin n → ℂ := fun j ↦ (a j + (8 * (t : ℂ)) * δ j) / (r : ℂ)
    have hu : ∀ j : Fin n, ‖u j‖ ≤ 1 := fun j ↦ by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_le_one hr_pos]
      have htn : ‖(t : ℂ)‖ = 1 := Circle.norm_coe t
      calc ‖a j + (8 * (t : ℂ)) * δ j‖
          ≤ ‖a j‖ + ‖(8 * (t : ℂ)) * δ j‖ := norm_add_le _ _
        _ = 1 + 8 * ‖δ j‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, htn, mul_one]
            simp [a]
        _ ≤ 1 + 8 * (1 / (8 * (m : ℝ))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hδ_le j) (by norm_num)) 1
        _ = r := by dsimp [r]; field_simp [hm_pos.ne']
    have hPu : P (fun j ↦ a j + (8 * (t : ℂ)) * δ j) = (r : ℂ) ^ m * P u := by
      dsimp [P]
      rw [evalTorusPoly_def, evalTorusPoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hprod : ∏ j : Fin n, (a j + (8 * (t : ℂ)) * δ j) ^ (α j).toNat =
          (r : ℂ) ^ m * ∏ j : Fin n, u j ^ (α j).toNat := by
        have hj_eq : ∀ j : Fin n, a j + (8 * (t : ℂ)) * δ j = (r : ℂ) * u j := fun j ↦ by
          dsimp [u]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')).symm
        simp_rw [hj_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          sum_toNat_eq_of_mem_sphere_low hα]
      rw [hprod]; ring
    rw [hPu, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul (one_add_inv_pow_le_three hm) (norm_evalTorusPoly_le_of_ball S c htorus hu)
      (norm_nonneg _) (by positivity)
  have hQ_sum : Qpoly =
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (Qpoly.coeff k) * Polynomial.X ^ k :=
    Qpoly.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQdeg)
  have hQ_eval_sum : ∀ z : ℂ,
      Qpoly.eval z = ∑ r ∈ Finset.range (m + 1), Qpoly.coeff r * z ^ r := fun z ↦ by
    conv_lhs => rw [hQ_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hcoeff_bd : ∀ k ∈ Finset.range (m + 1), ‖Qpoly.coeff k‖ * (8 : ℝ) ^ k ≤ 3 * M := by
    intro k hk
    have hcoeff_int : Qpoly.coeff k * (8 : ℂ) ^ k =
        ∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))
          ∂TauCeti.haarProb Circle := by
      have hexpand : ∀ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ)) =
          ∑ r ∈ Finset.range (m + 1),
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ)) := fun t ↦ by
        rw [hQ_eval_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_pow, ← zpow_natCast (t : ℂ) r]
        have htz : (t : ℂ) ^ (-(k : ℤ)) * (t : ℂ) ^ (r : ℤ) = (t : ℂ) ^ ((r : ℤ) - (k : ℤ)) := by
          rw [← zpow_add₀ (Circle.coe_ne_zero t), add_comm, sub_eq_add_neg]
        calc (t : ℂ) ^ (-(k : ℤ)) * (Qpoly.coeff r * ((8 : ℂ) ^ r * (t : ℂ) ^ (r : ℤ)))
            = (Qpoly.coeff r * (8 : ℂ) ^ r) * ((t : ℂ) ^ (-(k : ℤ)) * (t : ℂ) ^ (r : ℤ)) := by
              ring
          _ = _ := by rw [htz]
      have hrew : (∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))
            ∂TauCeti.haarProb Circle) =
          ∫ t : Circle, ∑ r ∈ Finset.range (m + 1),
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
              ∂TauCeti.haarProb Circle :=
        integral_congr_ae (Eventually.of_forall hexpand)
      have hint_sum :
          (∫ t : Circle, ∑ r ∈ Finset.range (m + 1),
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
              ∂TauCeti.haarProb Circle) =
          ∑ r ∈ Finset.range (m + 1), ∫ t : Circle,
            (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
              ∂TauCeti.haarProb Circle :=
        integral_finsetSum (Finset.range (m + 1)) fun r _ ↦ integrable_of_cont_circle_low
          (continuous_const.mul (continuous_coe_zpow_circle_low _))
      rw [hrew, hint_sum]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          (∫ t : Circle, (Qpoly.coeff r * (8 : ℂ) ^ r) * (t : ℂ) ^ ((r : ℤ) - (k : ℤ))
            ∂TauCeti.haarProb Circle) =
          if r = k then Qpoly.coeff r * (8 : ℂ) ^ r else 0 := fun r _ ↦ by
        have hiff : ((r : ℤ) - (k : ℤ) = 0) ↔ r = k := by
          rw [sub_eq_zero]; exact ⟨Int.ofNat.inj, congrArg Nat.cast⟩
        simp only [integral_const_mul, Circle.integral_zpow_haarProb, hiff]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hk]
    have hnorm_lhs : ‖Qpoly.coeff k‖ * (8 : ℝ) ^ k = ‖Qpoly.coeff k * (8 : ℂ) ^ k‖ := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have hint_norm : Integrable
        (fun t : Circle ↦ ‖(t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))‖)
        (TauCeti.haarProb Circle) :=
      integrable_of_cont_circle_low
        (((continuous_coe_zpow_circle_low (-(k : ℤ))).mul
          ((Qpoly.continuous.comp (continuous_const.mul continuous_subtypeVal)))).norm)
    calc ‖Qpoly.coeff k‖ * (8 : ℝ) ^ k
        = ‖∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))
            ∂TauCeti.haarProb Circle‖ := by rw [hnorm_lhs, hcoeff_int]
      _ ≤ ∫ t : Circle, ‖(t : ℂ) ^ (-(k : ℤ)) * Qpoly.eval (8 * (t : ℂ))‖
            ∂TauCeti.haarProb Circle := norm_integral_le_integral_norm _
      _ ≤ ∫ _t : Circle, 3 * M ∂TauCeti.haarProb Circle := by
          refine integral_mono hint_norm (integrable_const _) fun t ↦ ?_
          have htn : ‖(t : ℂ)‖ = 1 := Circle.norm_coe t
          rw [norm_mul, norm_zpow, htn, one_zpow, one_mul]
          exact hQ8 t
      _ = 3 * M := by simp
  have hdiff_bd : ‖Qpoly.eval 1 - Qpoly.eval 0‖ ≤ (3 / 7 : ℝ) * M := by
    have he1 : Qpoly.eval 1 = ∑ k ∈ Finset.range (m + 1), Qpoly.coeff k := by
      rw [hQ_eval_sum]; simp
    have he0 : Qpoly.eval 0 = Qpoly.coeff 0 := (Qpoly.coeff_zero_eq_eval_zero).symm
    rw [he1, he0, Finset.sum_range_succ', add_sub_cancel_right]
    calc ‖∑ k ∈ Finset.range m, Qpoly.coeff (k + 1)‖
        ≤ ∑ k ∈ Finset.range m, ‖Qpoly.coeff (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range m, (3 * M) * ((8 : ℝ)⁻¹) ^ (k + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hbd := hcoeff_bd (k + 1) (Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hk; omega))
          calc ‖Qpoly.coeff (k + 1)‖
              = (‖Qpoly.coeff (k + 1)‖ * (8 : ℝ) ^ (k + 1)) * ((8 : ℝ)⁻¹) ^ (k + 1) := by
                rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
            _ ≤ (3 * M) * ((8 : ℝ)⁻¹) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = (3 * M) * ∑ k ∈ Finset.range m, ((8 : ℝ)⁻¹) ^ (k + 1) := by rw [← Finset.mul_sum]
      _ ≤ (3 * M) * (7 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (geom_eighth_sum_le m) (by positivity)
      _ = (3 / 7 : ℝ) * M := by ring
  have hM_le : M ≤ G + (3 / 7 : ℝ) * M := by
    calc M = ‖Qpoly.eval 0‖ := by rw [hQ0]
      _ = ‖Qpoly.eval 1 - (Qpoly.eval 1 - Qpoly.eval 0)‖ := by ring_nf
      _ ≤ ‖Qpoly.eval 1‖ + ‖Qpoly.eval 1 - Qpoly.eval 0‖ := norm_sub_le _ _
      _ ≤ G + (3 / 7 : ℝ) * M := add_le_add (by rw [hQ1]; exact hgrid Q) hdiff_bd
  have hM_2G : M ≤ 2 * G := by
    have hG_nn : 0 ≤ G := le_trans (norm_nonneg _) (hgrid Q)
    linarith
  exact fun z ↦ (htorus z).trans hM_2G

/-! ### 2. Binomial Lower Bound and Kahane–Salem–Zygmund Sidon Lower Bound -/

private lemma nat_ascFactorial_eq_prod_range_low (a k : ℕ) :
    a.ascFactorial k = ∏ j ∈ Finset.range k, (a + j) := by
  induction k with
  | zero => simp
  | succ r ihr => rw [Nat.ascFactorial_succ, Finset.prod_range_succ, mul_comm, ihr]

private lemma nat_factorial_eq_prod_range_low (k : ℕ) :
    k.factorial = ∏ j ∈ Finset.range k, (j + 1) := by
  induction k with
  | zero => simp
  | succ r ihr => rw [Nat.factorial_succ, Finset.prod_range_succ, mul_comm, ihr]

private lemma pow_le_choose_pred {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (m - 1) ≤ (Nat.choose (n + m - 1) (m - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hprod_nat :
        (∏ j ∈ Finset.range k, (n + 1 + j)) = Nat.choose (n + k) k * k.factorial := by
      have h := Nat.ascFactorial_eq_factorial_mul_choose' (n + 1) k
      have hsum_idx : n + 1 + k - 1 = n + k := by omega
      rw [nat_ascFactorial_eq_prod_range_low (n + 1) k, hsum_idx, mul_comm] at h
      exact h
    have hterm : ∀ j ∈ Finset.range k,
        (((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) * ((j : ℝ) + 1) ≤
          (n : ℝ) + 1 + (j : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      have hj_le : (j : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j + 1 ≤ k + 1)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at hj_le ⊢
      nlinarith
    have hprod_le :
        ∏ j ∈ Finset.range k,
            ((((n : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)) ≤
          ∏ j ∈ Finset.range k, ((n : ℝ) + 1 + (j : ℝ)) := by
      gcongr with j hj
      exact hterm j hj
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod_le
    have hfactR : (∏ j ∈ Finset.range k, ((j : ℝ) + 1)) = (k.factorial : ℝ) := by
      exact_mod_cast (nat_factorial_eq_prod_range_low k).symm
    have hnumR : (∏ j ∈ Finset.range k, ((n : ℝ) + 1 + (j : ℝ))) =
        (Nat.choose (n + k) k : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast hprod_nat
    rw [hfactR, hnumR] at hprod_le
    exact le_of_mul_le_mul_right hprod_le (Nat.cast_pos.mpr k.factorial_pos)

private lemma mul_choose_sphere_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * Nat.choose (n + m - 1) m = n * Nat.choose (n + m - 1) (m - 1) := by
  have hm_eq : (m - 1) + 1 = m := by omega
  have h := Nat.choose_succ_right_eq (n + m - 1) (m - 1)
  rw [hm_eq, show (n + m - 1) - (m - 1) = n by omega] at h
  linarith [mul_comm m (Nat.choose (n + m - 1) m),
    mul_comm n (Nat.choose (n + m - 1) (m - 1))]

private lemma four_mul_sqrt_640_mul_le_500_pow {m : ℕ} (hm : 1 ≤ m) :
    4 * √640 * (m : ℝ) ≤ (500 : ℝ) ^ m := by
  have h640 : √640 ≤ 26 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hm_pow : (m : ℝ) ≤ (500 : ℝ) ^ (m - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel]
    induction r with
    | zero => simp
    | succ k ih =>
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (500 : ℝ) ^ k := ih (by omega)
      have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ((k + 1 + 1 : ℕ) : ℝ)
          = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * ((k + 1 : ℕ) : ℝ) := by linarith
        _ ≤ 500 * ((k + 1 : ℕ) : ℝ) := by linarith
        _ ≤ 500 * (500 : ℝ) ^ k := mul_le_mul_of_nonneg_left hk1 (by norm_num)
        _ = (500 : ℝ) ^ (k + 1) := by rw [pow_succ']
  calc 4 * √640 * (m : ℝ)
      ≤ (4 * 26) * (500 : ℝ) ^ (m - 1) :=
        mul_le_mul (by linarith) hm_pow (Nat.cast_nonneg m) (by positivity)
    _ ≤ 500 * (500 : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (500 : ℝ) ^ m := by
        rw [← pow_succ', show (m - 1) + 1 = m by omega]

/-- **Kahane–Salem–Zygmund hypercontractive lower bound** on the homogeneous polytorus Sidon
constant: for all integers `m ≥ 1` and `n ≥ 1`,
$500^{-m}\bigl(\frac{n + m}{m}\bigr)^{(m - 1)/2} \le \mathrm{Sid}(\Lambda_1(m, n))$. -/
theorem le_sidonConstant_torusAnalyticL1Sphere {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (500 : ℝ) ^ (-(m : ℤ)) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) ≤
      sidonConstant (torusSpectrum (torusAnalyticL1Sphere m n)) := by
  classical
  set S := torusAnalyticL1Sphere m n
  set K : ℕ := S.card
  have hK_eq : K = Nat.choose (n + m - 1) m := card_torusAnalyticL1Sphere m hn
  have hK_pos : 0 < K := by
    rw [hK_eq]
    exact Nat.choose_pos (by omega)
  have hK_R_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hn_R_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_R_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let αEnum : Fin K ≃ ↥S := Fintype.equivOfCardEq (by simp [K])
  let R : ℕ := 2 * (64 * m) ^ n
  have hR_pos : 0 < R := by positivity
  let gridIdx : Fin R ≃ (Fin n → Fin (64 * m)) × Fin 2 :=
    Fintype.equivOfCardEq (by simp [R]; ring)
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let h : Fin R → Fin K → Bool → ℝ := fun r k b ↦
    let q := gridIdx r
    let monom : ℂ := ∏ j : Fin n, (gridPt (64 * m) (q.1 j) : ℂ) ^ ((αEnum k).val j)
    signVal b * (if q.2 = 0 then monom.re else monom.im)
  have hzero : ∀ r k, ∑ b : Bool, h r k b = 0 := fun r k ↦ by
    rw [Fintype.sum_bool]
    dsimp [h, signVal]
    ring
  have hbound : ∀ r k b, |h r k b| ≤ 1 := fun r k b ↦ by
    dsimp [h]
    set q := gridIdx r
    set monom : ℂ := ∏ j : Fin n, (gridPt (64 * m) (q.1 j) : ℂ) ^ ((αEnum k).val j)
    have hmon_norm : ‖monom‖ = 1 := by
      dsimp [monom]
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow]
    have hsign : |signVal b| = 1 := by cases b <;> simp [signVal]
    rw [abs_mul, hsign, one_mul]
    split_ifs
    · exact (Complex.abs_re_le_norm monom).trans_eq hmon_norm
    · exact (Complex.abs_im_le_norm monom).trans_eq hmon_norm
  obtain ⟨ω, hω⟩ := NormedSpace.JohnsonSzankowski.hoeffding_exists
    (ι := Bool) (by decide) K R h (fun _ ↦ 1) (fun _ ↦ zero_le_one) hzero hbound
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hω
  let B : ℝ := √(2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  let c : (Fin n → ℤ) → ℂ := fun α ↦
    if hα : α ∈ S then ((signVal (ω (αEnum.symm ⟨α, hα⟩)) : ℝ) : ℂ) else 0
  have hc_norm : ∀ α ∈ S, ‖c α‖ = 1 := fun α hα ↦ by
    dsimp [c]; rw [dite_eq_left_of_eq_true (eq_true hα), Complex.norm_real]
    cases ω (αEnum.symm ⟨α, hα⟩) <;> simp [signVal]
  have hc_val : ∀ k : Fin K, c (αEnum k).val = ((signVal (ω k) : ℝ) : ℂ) := fun k ↦ by
    dsimp [c]
    split_ifs with hmem
    · simp only [αEnum.symm_apply_apply]
    · exact absurd (αEnum k).property hmem
  have hgrid : ∀ Q : Fin n → Fin (64 * m),
      ‖evalTorusPoly S c (fun j ↦ (gridPt (64 * m) (Q j) : ℂ))‖ ≤ 2 * B := fun Q ↦ by
    let z : Fin n → Circle := fun j ↦ gridPt (64 * m) (Q j)
    have heval : evalTorusPoly S c (fun j ↦ (z j : ℂ)) =
        ∑ k : Fin K, ((signVal (ω k) : ℝ) : ℂ) *
          ∏ j : Fin n, (z j : ℂ) ^ ((αEnum k).val j) := by
      rw [evalTorusPoly_circle S (fun α hα ↦ (mem_torusAnalyticL1Sphere.mp hα).1) c z]
      rw [← Finset.sum_coe_sort S (fun α ↦ c α * ∏ j : Fin n, (z j : ℂ) ^ (α j))]
      rw [← Equiv.sum_comp αEnum]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (hc_val k)
    have hre : |(evalTorusPoly S c (fun j ↦ (z j : ℂ))).re| ≤ B := by
      have hre_eq : (evalTorusPoly S c (fun j ↦ (z j : ℂ))).re =
          ∑ k : Fin K, h (gridIdx.symm (Q, 0)) k (ω k) := by
        rw [heval, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [h]
        rw [Equiv.apply_symm_apply]
        simp [z]
      rw [hre_eq]
      exact hω (gridIdx.symm (Q, 0))
    have him : |(evalTorusPoly S c (fun j ↦ (z j : ℂ))).im| ≤ B := by
      have him_eq : (evalTorusPoly S c (fun j ↦ (z j : ℂ))).im =
          ∑ k : Fin K, h (gridIdx.symm (Q, 1)) k (ω k) := by
        rw [heval, Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [h]
        rw [Equiv.apply_symm_apply]
        have h10 : ((1 : Fin 2) = 0) = False := by decide
        simp [z, h10]
      rw [him_eq]
      exact hω (gridIdx.symm (Q, 1))
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have htorus : ∀ z : Fin n → Circle,
      ‖evalTorusPoly S c (fun j ↦ (z j : ℂ))‖ ≤ 4 * B := fun z ↦
    (norm_evalTorusPoly_le_two_mul_grid hm c hgrid z).trans (by linarith)
  let χOf : (Fin n → ℤ) → PontryaginDual (Fin n → Circle) :=
    fun α ↦ piChar fun j ↦ zpowHom (α j)
  let pFun : C(Fin n → Circle, ℂ) := ∑ α ∈ S, c α • toContinuousMap (χOf α)
  have hp_mem : pFun ∈ trigPolySubmodule (torusSpectrum S) :=
    Submodule.sum_mem _ fun α hα ↦
      Submodule.smul_mem _ _ (toContinuousMap_mem_trigPolySubmodule
        (mem_torusSpectrum_iff.mpr ⟨α, hα, rfl⟩))
  let p : trigPolySubmodule (torusSpectrum S) := ⟨pFun, hp_mem⟩
  have hp_norm : ‖p‖ ≤ 4 * B := by
    change ‖pFun‖ ≤ 4 * B
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦ ?_
    have hpz : pFun z = evalTorusPoly S c (fun j ↦ (z j : ℂ)) := by
      dsimp [pFun]
      rw [FunLike.coe_sum, Finset.sum_apply,
        evalTorusPoly_circle S (fun α hα ↦ (mem_torusAnalyticL1Sphere.mp hα).1) c z]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [smul_apply, toContinuousMap_apply, χOf, piChar_apply,
        zpowHom_apply, smul_eq_mul]
      congr 1
      change Circle.coeHom (∏ j : Fin n, z j ^ α j) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ Circle.coe_zpow (z j) (α j)
    rw [hpz]; exact htorus z
  have hcoeff_sum : ∑ γ ∈ torusSpectrum S, ‖fourierCoeff (p : C(Fin n → Circle, ℂ)) γ‖ =
      (K : ℝ) := by
    change ∑ γ ∈ torusSpectrum S, ‖fourierCoeff pFun γ‖ = (K : ℝ)
    rw [torusSpectrum_def, Finset.sum_map]
    have hcoeff : ∀ α ∈ S, fourierCoeff pFun (χOf α) = c α := fun α hα ↦ by
      rw [← pontryaginFourierCoeffCLM_apply]
      change pontryaginFourierCoeffCLM (χOf α) (∑ β ∈ S, c β • toContinuousMap (χOf β)) = c α
      rw [map_sum]
      have hterm : ∑ β ∈ S, pontryaginFourierCoeffCLM (χOf α) (c β • toContinuousMap (χOf β)) =
          ∑ β ∈ S, if β = α then c β else 0 := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_smul, pontryaginFourierCoeffCLM_apply, fourierCoeff_toContinuousMap, smul_eq_mul]
        simp only [χOf, piChar_zpowHom_injective.eq_iff, @eq_comm _ α β]
        split_ifs <;> simp
      rw [hterm, Finset.sum_ite_eq', ite_eq_left hα]
    calc ∑ α ∈ S, ‖fourierCoeff pFun (χOf α)‖
        = ∑ α ∈ S, ‖c α‖ := Finset.sum_congr rfl fun α hα ↦ by rw [hcoeff α hα]
      _ = ∑ _α ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun α hα ↦ hc_norm α hα
      _ = (K : ℝ) := by simp [K]
  have hK_le_sid : (K : ℝ) ≤ sidonConstant (torusSpectrum S) * (4 * B) :=
    calc (K : ℝ) = ∑ γ ∈ torusSpectrum S, ‖fourierCoeff (p : C(Fin n → Circle, ℂ)) γ‖ :=
          hcoeff_sum.symm
      _ ≤ sidonConstant (torusSpectrum S) * ‖p‖ :=
          sum_norm_fourierCoeff_le_sidonConstant_mul_norm p
      _ ≤ sidonConstant (torusSpectrum S) * (4 * B) :=
          mul_le_mul_of_nonneg_left hp_norm (sidonConstant_nonneg _)
  have hlog_bd : Real.log (2 * (R : ℝ) + 1) ≤ 320 * (n : ℝ) * (m : ℝ) := by
    have hpow_ge1 : (1 : ℝ) ≤ (64 * (m : ℝ)) ^ n :=
      one_le_pow₀ (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
    have h5n : (5 : ℝ) ≤ (5 : ℝ) ^ n := by
      have : (5 : ℝ) ^ 1 ≤ (5 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      simpa using this
    have h2R1 : 2 * (R : ℝ) + 1 ≤ (320 * (m : ℝ)) ^ n := by
      have hR_cast : (R : ℝ) = 2 * (64 * (m : ℝ)) ^ n := by dsimp [R]; push_cast; ring
      calc 2 * (R : ℝ) + 1
          = 4 * (64 * (m : ℝ)) ^ n + 1 := by rw [hR_cast]; ring
        _ ≤ 5 * (64 * (m : ℝ)) ^ n := by linarith
        _ ≤ (5 : ℝ) ^ n * (64 * (m : ℝ)) ^ n :=
            mul_le_mul_of_nonneg_right h5n (by positivity)
        _ = (320 * (m : ℝ)) ^ n := by rw [← mul_pow, ← mul_assoc]; norm_num
    have hlog1 : Real.log (2 * (R : ℝ) + 1) ≤ Real.log ((320 * (m : ℝ)) ^ n) :=
      Real.log_le_log (by positivity) h2R1
    have hlog2 : Real.log (320 * (m : ℝ)) ≤ 320 * (m : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc Real.log (2 * (R : ℝ) + 1)
        ≤ (n : ℝ) * Real.log (320 * (m : ℝ)) := by rwa [Real.log_pow] at hlog1
      _ ≤ (n : ℝ) * (320 * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 320 * (n : ℝ) * (m : ℝ) := by ring
  have hB_bd : B ≤ √640 * √((K : ℝ) * (n : ℝ) * (m : ℝ)) := by
    have harg : 2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1) ≤
        640 * ((K : ℝ) * (n : ℝ) * (m : ℝ)) := by
      calc 2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1)
          ≤ 2 * (K : ℝ) * (320 * (n : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = 640 * ((K : ℝ) * (n : ℝ) * (m : ℝ)) := by ring
    calc B = √(2 * (K : ℝ) * Real.log (2 * (R : ℝ) + 1)) := rfl
      _ ≤ √(640 * ((K : ℝ) * (n : ℝ) * (m : ℝ))) := Real.sqrt_le_sqrt harg
      _ = √640 * √((K : ℝ) * (n : ℝ) * (m : ℝ)) := Real.sqrt_mul (by norm_num) _
  set P : ℕ := Nat.choose (n + m - 1) (m - 1)
  have hP_pos : 0 < P := Nat.choose_pos (by omega)
  have hP_R_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
  have hmK_eq : (m : ℝ) * (K : ℝ) = (n : ℝ) * (P : ℝ) := by
    rw [hK_eq]; exact_mod_cast mul_choose_sphere_eq hm hn
  have hK_id : (K : ℝ) * (m : ℝ) = √((K : ℝ) * (n : ℝ) * (m : ℝ)) * √(P : ℝ) := by
    have hsq : ((K : ℝ) * (m : ℝ)) ^ 2 = (√((K : ℝ) * (n : ℝ) * (m : ℝ)) * √(P : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc ((K : ℝ) ^ 2 * (m : ℝ) ^ 2) = (K : ℝ) * (m : ℝ) * ((m : ℝ) * (K : ℝ)) := by ring
        _ = (K : ℝ) * (m : ℝ) * ((n : ℝ) * (P : ℝ)) := by rw [hmK_eq]
        _ = ((K : ℝ) * (n : ℝ) * (m : ℝ)) * (P : ℝ) := by ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hK_le_sid' : (K : ℝ) ≤
      sidonConstant (torusSpectrum S) * (4 * √640 * √((K : ℝ) * (n : ℝ) * (m : ℝ))) :=
    hK_le_sid.trans (mul_le_mul_of_nonneg_left (by linarith) (sidonConstant_nonneg _))
  have hP_le : √(P : ℝ) ≤ sidonConstant (torusSpectrum S) * (4 * √640 * (m : ℝ)) := by
    have hmul : √((K : ℝ) * (n : ℝ) * (m : ℝ)) * √(P : ℝ) ≤
        √((K : ℝ) * (n : ℝ) * (m : ℝ)) *
          (sidonConstant (torusSpectrum S) * (4 * √640 * (m : ℝ))) := by
      rw [← hK_id]
      calc (K : ℝ) * (m : ℝ)
          ≤ (sidonConstant (torusSpectrum S) * (4 * √640 * √((K : ℝ) * (n : ℝ) * (m : ℝ)))) *
              (m : ℝ) := mul_le_mul_of_nonneg_right hK_le_sid' hm_R_pos.le
        _ = √((K : ℝ) * (n : ℝ) * (m : ℝ)) *
              (sidonConstant (torusSpectrum S) * (4 * √640 * (m : ℝ))) := by ring
    exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.mpr (by positivity))
  have h500_inv : (500 : ℝ) ^ (-(m : ℤ)) ≤ (4 * √640 * (m : ℝ))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (four_mul_sqrt_640_mul_le_500_pow hm)
  have hP_rpow : (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) ≤ √(P : ℝ) := by
    have hrpow_eq : (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) =
        √((((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (m - 1)) := by
      have hm_cast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm_cast, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hrpow_eq]
    exact Real.sqrt_le_sqrt (pow_le_choose_pred hm hn)
  calc (500 : ℝ) ^ (-(m : ℤ)) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2)
      ≤ (4 * √640 * (m : ℝ))⁻¹ * √(P : ℝ) :=
        mul_le_mul h500_inv hP_rpow (by positivity) (by positivity)
    _ ≤ (4 * √640 * (m : ℝ))⁻¹ * (sidonConstant (torusSpectrum S) * (4 * √640 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hP_le (by positivity)
    _ = sidonConstant (torusSpectrum S) := by
        have hden : 4 * √640 * (m : ℝ) ≠ 0 := by positivity
        field_simp [hden]

end PontryaginDual

end
