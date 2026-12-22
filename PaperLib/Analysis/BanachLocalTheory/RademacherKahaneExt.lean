module

public import PaperLib.Analysis.BanachLocalTheory.KahaneLpBounds
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rademacher--Kahane Extensions and Discrete Steinhaus Roots-of-Unity Limits

This module re-exports `PaperLib.Analysis.BanachLocalTheory.KahaneLpBounds` (Pełczyński--Szarek
`ℓ_∞^N` reduction, Latała--Oleszkiewicz `L^p`--`L^2` and `L^p`--`L^q` Kahane inequalities, convex
norm secant-slope monotonicity, and the Rademacher contraction principle) and develops:

1. **General Banach `L^1` Rademacher maximum bound and Pełczyński--Szarek `2^(1/a)` inequality**:
   `‖y i‖ ≤ R_1(y)`, `‖WithLp.toLp ∞ y‖ ≤ R_1(y)`, and the sharp scalar `ℓ^a` bound
   `‖WithLp.toLp a c‖ ≤ 2^(1 / a) * R_1(c)` for `2 ≤ a ≤ ∞` with `Fin 2 → 𝕜` attainment at
   `![1, 1]`.
2. **Exact Latała--Oleszkiewicz Kahane constants**: `R_{s'}(y) ≤ 2^(1 / s - 1 / s') * R_s(y)` and
   `kahaneConst s s' = 2^(1 / s - 1 / s')` for `0 < s ≤ 1` and `s ≤ s' ≤ 2`, plus
   `kahaneConst s 1 = 2 ^ max (1 / s - 1) 0` for all `0 < s`.
3. **Discrete Steinhaus roots-of-unity approximation and bilinear `sec(π / M)` discretization**:
   roots-of-unity phase-shift invariance `steinhausDiscreteAvg_mul_circleExp`, the
   Carl--Núñez--Pellegrino--Rodríguez `sec(π / M)` bilinear bound on `M`-th roots of unity, exact
   `M = 2` Rademacher comparison, two-sided factor-`2` equivalence for even `M = 2 * m`, and
   Riemann-sum convergence to normalized Haar integration on `Fin n → Circle`.

## Main declarations

- `BanachLocalTheory.norm_le_rademacherMoment_one`,
  `BanachLocalTheory.norm_toLp_top_le_rademacherMoment_one`:
  general real Banach `L^1` Rademacher maximum and `ℓ^∞` cotype bounds.
- `BanachLocalTheory.norm_toLp_le_two_rpow_mul_rademacherMoment_one`,
  `BanachLocalTheory.norm_toLp_fin_two_ones_eq_two_rpow_mul_rademacherMoment_one`: sharp
  Pełczyński--Szarek `2^(1 / a)` `L^1`--`ℓ^a` scalar bound (`2 ≤ a ≤ ∞`) and `Fin 2 → 𝕜` witness.
- `BanachLocalTheory.rademacherMoment_le_two_rpow_mul_of_le_one`,
  `BanachLocalTheory.kahaneConst_of_le_one_le_two`,
  `BanachLocalTheory.kahaneConst_one_eq_two_rpow_max`: sharp Latała--Oleszkiewicz Kahane
  inequality and exact universal Kahane constants `kahaneConst s s'` and `kahaneConst s 1`.
- `BanachLocalTheory.steinhausDiscreteAvg`, `BanachLocalTheory.steinhausDiscreteMoment`,
  `BanachLocalTheory.steinhausDiscreteAvg_mul_circleExp`,
  `BanachLocalTheory.abs_bilin_le_sec_pi_div_mul_rootsOfUnity`:
  uniform discrete averages and `p`-th moments over `M`-th roots of unity, phase-shift
  invariance, and the `sec(π / M)` bilinear discretization bound (`3 ≤ M`).
- `BanachLocalTheory.steinhausDiscreteMoment_two`, `BanachLocalTheory.steinhausDiscreteAvg_two`,
  `BanachLocalTheory.steinhausDiscreteMoment_equiv_rademacherMoment`,
  `BanachLocalTheory.steinhausDiscreteAvg_equiv_rademacherMoment_one`,
  `BanachLocalTheory.steinhausDiscreteAvg_one_fin_two_ne_rademacherMoment`: `M = 2` Rademacher
  identity, two-sided even-order (`M = 2 * m`, `1 ≤ m`) equivalence, and `M = 1` counterexample.
- `BanachLocalTheory.tendsto_expect_circleExp_grid`,
  `BanachLocalTheory.tendsto_steinhausDiscreteAvg`,
  `BanachLocalTheory.tendsto_steinhausDiscreteAvg_scalar`,
  `BanachLocalTheory.tendsto_steinhausDiscreteMoment`,
  `BanachLocalTheory.rademacherMoment_equiv_integral_circle`: Riemann-sum convergence on
  `Fin n → Circle` and continuous Steinhaus--Rademacher equivalence.

## References

* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BanachLocalTheory

open PaperLib.BanachLocalTheory TauCeti

/-! ### Discrete Steinhaus Roots-of-Unity Approximation and Continuous Limit -/

section DiscreteSteinhaus

section Definitions

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Discrete Steinhaus average over `M`-th roots of unity on `Circle` (`0` when `M = 0`). -/
def steinhausDiscreteAvg (M : ℕ) (y : ι → E) : ℝ :=
  if M = 0 then 0
  else 𝔼 k : ι → Fin M, ‖∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / M) : ℂ) • y i‖

/-- Defining formula for `BanachLocalTheory.steinhausDiscreteAvg`. -/
theorem steinhausDiscreteAvg_def (M : ℕ) (y : ι → E) :
    steinhausDiscreteAvg M y =
      if M = 0 then 0
      else 𝔼 k : ι → Fin M, ‖∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / M) : ℂ) • y i‖ := by
  rw [steinhausDiscreteAvg]

@[simp]
theorem steinhausDiscreteAvg_zero (y : ι → E) : steinhausDiscreteAvg 0 y = 0 := by
  simp [steinhausDiscreteAvg_def]

theorem steinhausDiscreteAvg_nonneg (M : ℕ) (y : ι → E) : 0 ≤ steinhausDiscreteAvg M y := by
  rw [steinhausDiscreteAvg_def]
  split_ifs
  · exact le_rfl
  · exact expect_nonneg fun _ _ ↦ norm_nonneg _

theorem steinhausDiscreteAvg_smul (M : ℕ) (c : ℂ) (y : ι → E) :
    steinhausDiscreteAvg M (fun i ↦ c • y i) = ‖c‖ * steinhausDiscreteAvg M y := by
  rw [steinhausDiscreteAvg_def, steinhausDiscreteAvg_def]
  split_ifs with hM
  · simp
  · have hs (k : ι → Fin M) :
        ∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / M) : ℂ) • c • y i =
          c • ∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / M) : ℂ) • y i := by
      rw [smul_sum]; exact sum_congr rfl fun i _ ↦ smul_comm _ _ _
    simp_rw [hs, norm_smul, ← mul_expect]

theorem steinhausDiscreteAvg_comp_equiv (M : ℕ) (e : κ ≃ ι) (y : ι → E) :
    steinhausDiscreteAvg M (y ∘ e) = steinhausDiscreteAvg M y := by
  rw [steinhausDiscreteAvg_def, steinhausDiscreteAvg_def]
  split_ifs
  · rfl
  · let eqv : (κ → Fin M) ≃ (ι → Fin M) :=
      { toFun := fun k ↦ k ∘ e.symm
        invFun := fun k ↦ k ∘ e
        left_inv := fun k ↦ funext fun x ↦ by simp
        right_inv := fun k ↦ funext fun x ↦ by simp }
    refine Fintype.expect_equiv eqv _ _ fun k ↦ ?_
    congr 1
    have h1 : ∑ j : κ, (Circle.exp (2 * Real.pi * (k j : ℝ) / M) : ℂ) • (y ∘ e) j =
        ∑ j : κ, (Circle.exp (2 * Real.pi * (eqv k (e j) : ℝ) / M) : ℂ) • y (e j) :=
      sum_congr rfl fun j _ ↦ by simp [eqv]
    exact h1.trans (e.sum_comp fun i ↦
      (Circle.exp (2 * Real.pi * (eqv k i : ℝ) / M) : ℂ) • y i)

/-- Discrete Steinhaus `p`-th moment over `M`-th roots of unity on `Circle` (`0` when `M = 0`). -/
def steinhausDiscreteMoment (p : ℝ) (M : ℕ) (y : ι → E) : ℝ :=
  if M = 0 then 0
  else (𝔼 k : ι → Fin M,
    ‖∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / M) : ℂ) • y i‖ ^ p) ^ p⁻¹

/-- Defining formula for `BanachLocalTheory.steinhausDiscreteMoment`. -/
theorem steinhausDiscreteMoment_def (p : ℝ) (M : ℕ) (y : ι → E) :
    steinhausDiscreteMoment p M y =
      if M = 0 then 0
      else (𝔼 k : ι → Fin M,
        ‖∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / M) : ℂ) • y i‖ ^ p) ^ p⁻¹ := by
  rw [steinhausDiscreteMoment]

@[simp]
theorem steinhausDiscreteMoment_zero (p : ℝ) (y : ι → E) :
    steinhausDiscreteMoment p 0 y = 0 := by
  simp [steinhausDiscreteMoment_def]

theorem steinhausDiscreteMoment_nonneg (p : ℝ) (M : ℕ) (y : ι → E) :
    0 ≤ steinhausDiscreteMoment p M y := by
  rw [steinhausDiscreteMoment_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

@[simp, grind =]
theorem steinhausDiscreteMoment_one (M : ℕ) (y : ι → E) :
    steinhausDiscreteMoment 1 M y = steinhausDiscreteAvg M y := by
  rw [steinhausDiscreteMoment_def, steinhausDiscreteAvg_def]; split_ifs <;> simp

end Definitions

section RademacherComparison

private def finTwoUnitsEquiv : Fin 2 ≃ ℤˣ where
  toFun k := if k = 0 then 1 else -1
  invFun u := if u = 1 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma circleExp_finTwo (k : Fin 2) :
    (Circle.exp (2 * Real.pi * (k : ℝ) / ((2 : ℕ) : ℝ)) : ℂ) =
      ((finTwoUnitsEquiv k : ℤ) : ℂ) := by
  fin_cases k
  · simp [finTwoUnitsEquiv]
  · simp [finTwoUnitsEquiv, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- At `M = 2`, `steinhausDiscreteMoment p 2 y = rademacherMomentKhintchine p y`. -/
@[simp, grind =]
theorem steinhausDiscreteMoment_two {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ) (y : ι → E) :
    steinhausDiscreteMoment p 2 y = rademacherMomentKhintchine p y := by
  rw [steinhausDiscreteMoment_def, ite_eq_right_iff.2 (fun h ↦ absurd h (by decide)),
    rademacherMoment_def_khintchine]
  have hsum (k : ι → Fin 2) :
      ∑ i, (Circle.exp (2 * Real.pi * (k i : ℝ) / ((2 : ℕ) : ℝ)) : ℂ) • y i =
        ∑ i, finTwoUnitsEquiv (k i) • y i :=
    sum_congr rfl fun i _ ↦ by
      rw [circleExp_finTwo (k i), Units.smul_def, Int.cast_smul_eq_zsmul]
  congr 1
  refine Fintype.expect_equiv (Equiv.piCongrRight fun _ ↦ finTwoUnitsEquiv) _ _ fun k ↦ ?_
  exact congrArg (fun v : E ↦ ‖v‖ ^ p) (hsum k)

@[simp, grind =]
theorem steinhausDiscreteAvg_two {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (y : ι → E) :
    steinhausDiscreteAvg 2 y = rademacherMomentKhintchine 1 y := by
  rw [← steinhausDiscreteMoment_one, steinhausDiscreteMoment_two]

private def halfStepEquiv (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m) ≃ Fin (2 * m) where
  toFun k := ⟨(k.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  left_inv k := Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, add_assoc, ← two_mul, Nat.add_mod_right, Nat.mod_eq_of_lt
        k.isLt])
  right_inv k := Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, add_assoc, ← two_mul, Nat.add_mod_right, Nat.mod_eq_of_lt
        k.isLt])

private lemma circleExp_halfStep (m : ℕ) (hm : 1 ≤ m) (k : Fin (2 * m)) :
    (Circle.exp (2 * Real.pi * (halfStepEquiv m hm k : ℝ) / (2 * m : ℕ)) : ℂ) =
      -(Circle.exp (2 * Real.pi * (k : ℝ) / (2 * m : ℕ)) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_cases hk : k.val < m
  · have harg : 2 * Real.pi * ((halfStepEquiv m hm k : ℕ) : ℝ) / (2 * m : ℕ) =
        2 * Real.pi * (k : ℝ) / (2 * m : ℕ) + Real.pi := by
      have hval : (halfStepEquiv m hm k : ℕ) = k.val + m := Nat.mod_eq_of_lt (by omega)
      rw [hval]; push_cast; field_simp [hm_ne]
    rw [harg]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  · have hkm : m ≤ k.val := Nat.le_of_not_lt hk
    have hk2 : k.val < 2 * m := k.isLt
    have hval : (halfStepEquiv m hm k : ℕ) = k.val - m := by
      have : k.val + m = 2 * m + (k.val - m) := by omega
      change (k.val + m) % (2 * m) = k.val - m
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have harg : 2 * Real.pi * ((halfStepEquiv m hm k : ℕ) : ℝ) / (2 * m : ℕ) =
        2 * Real.pi * (k : ℝ) / (2 * m : ℕ) - Real.pi := by
      rw [hval, Nat.cast_sub hkm]; push_cast; field_simp [hm_ne]
    rw [harg]; push_cast; rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private def negStepEquiv (M : ℕ) (hM : 0 < M) : Fin M ≃ Fin M where
  toFun k := ⟨(M - k.val) % M, Nat.mod_lt _ hM⟩
  invFun k := ⟨(M - k.val) % M, Nat.mod_lt _ hM⟩
  left_inv k := Fin.ext (by
    dsimp only; rcases Nat.eq_zero_or_pos k.val with hk | hk
    · simp [hk]
    · rw [Nat.mod_eq_of_lt (by omega : M - k.val < M), Nat.mod_eq_of_lt (by omega)]; omega)
  right_inv k := Fin.ext (by
    dsimp only; rcases Nat.eq_zero_or_pos k.val with hk | hk
    · simp [hk]
    · rw [Nat.mod_eq_of_lt (by omega : M - k.val < M), Nat.mod_eq_of_lt (by omega)]; omega)

private lemma circleExp_negStep (M : ℕ) (hM : 0 < M) (k : Fin M) :
    (Circle.exp (2 * Real.pi * (negStepEquiv M hM k : ℝ) / M) : ℂ) =
      (Circle.exp (2 * Real.pi * (k : ℝ) / M) : ℂ)⁻¹ := by
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg]
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · have h0 : (negStepEquiv M hM k : ℕ) = 0 := by simp [negStepEquiv, hk]
    simp [hk, h0]
  · have hval : (negStepEquiv M hM k : ℕ) = M - k.val := Nat.mod_eq_of_lt (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have harg : 2 * Real.pi * ((negStepEquiv M hM k : ℕ) : ℝ) / M =
        2 * Real.pi - 2 * Real.pi * (k : ℝ) / M := by
      rw [hval, Nat.cast_sub k.isLt.le]; field_simp [hM_ne]
    rw [harg]; push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]

private lemma expect_abs_cos_two_mul_ge (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ 𝔼 k : Fin (2 * m), |Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ))| := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]; norm_num [Real.cos_pi]
  · have hsq_le (k : Fin (2 * m)) :
        Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ)) ^ 2 ≤
          |Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ))| := by
      rw [← sq_abs, pow_two]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hcos_sum : ∑ k : Fin (2 * m),
        Real.cos (2 * (2 * Real.pi * (k : ℝ) / (2 * m : ℕ))) = 0 := by
      set ζ : ℂ := Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        have hre1 : ζ.re = 1 := by rw [h1]; rfl
        have hre2 : ζ.re = Real.cos (2 * Real.pi / m) := Complex.exp_ofReal_mul_I_re _
        have hpos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos (by positivity)
        have hle : 2 * Real.pi / m ≤ Real.pi := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          nlinarith [Real.pi_pos]
        have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.2 Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
        linarith [Real.cos_zero]
      have hpow : ζ ^ (2 * m) = 1 := by
        rw [← Complex.exp_natCast_mul]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hexp : ((2 * m : ℕ) : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hm_ne]
        rw [hexp, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hsum_zero : ∑ k ∈ range (2 * m), ζ ^ k = 0 := by
        have hg := geom_sum_mul ζ (2 * m)
        rw [hpow, sub_self] at hg
        exact (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hζ_ne)
      have hre_sum : ∑ k : Fin (2 * m), (ζ ^ k.val).re = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ζ ^ k).re), ← Complex.re_sum, hsum_zero,
          Complex.zero_re]
      rw [← hre_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_natCast_mul]
      have harg : (k.val : ℂ) * (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((2 * (2 * Real.pi * (k.val : ℝ) / (2 * m : ℕ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    have hexp_sq : 𝔼 k : Fin (2 * m), Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ)) ^ 2 =
        1 / 2 := by
      have hcos2 (k : Fin (2 * m)) :
          Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ)) ^ 2 =
            (1 + Real.cos (2 * (2 * Real.pi * (k : ℝ) / (2 * m : ℕ)))) / 2 := by
        linarith [Real.cos_two_mul (2 * Real.pi * (k : ℝ) / (2 * m : ℕ))]
      simp_rw [hcos2]
      have : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.1 (Nat.mul_pos two_pos hm)
      rw [← expect_div, expect_add_distrib, expect_const univ_nonempty,
        Fintype.expect_eq_sum_div_card, hcos_sum, zero_div, add_zero]
    exact hexp_sq.symm.trans_le (expect_le_expect fun k _ ↦ hsq_le k)

private lemma expect_coord_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [Nonempty M]
    (i₀ : ι) (f : M → ℝ) :
    𝔼 k : ι → M, f (k i₀) = 𝔼 m : M, f m := by
  let e : (ι → M) ≃ M × ({i : ι // i ≠ i₀} → M) :=
    { toFun := fun k ↦ (k i₀, fun j ↦ k j.val)
      invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun k ↦ funext fun i ↦ by by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨m, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  rw [Fintype.expect_equiv e _ (fun p ↦ f p.1) fun k ↦ by simp [e],
    ← univ_product_univ, expect_product]
  simp [expect_const]

/-- **Even-order discrete Steinhaus--Rademacher equivalence (`1 ≤ p`, `M = 2 * m`).**
`(1 / 2) * rademacherMomentKhintchine p y ≤ steinhausDiscreteMoment p (2 * m) y` and
`steinhausDiscreteMoment p (2 * m) y ≤ 2 * rademacherMomentKhintchine p y`. -/
theorem steinhausDiscreteMoment_equiv_rademacherMoment {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (y : ι → E) :
    (1 / 2) * rademacherMomentKhintchine p y ≤ steinhausDiscreteMoment p (2 * m) y ∧
      steinhausDiscreteMoment p (2 * m) y ≤ 2 * rademacherMomentKhintchine p y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM_ne : 2 * m ≠ 0 := by omega
  have : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.1 (Nat.mul_pos two_pos hm)
  let ζ : Fin (2 * m) → ℂ := fun k ↦ Circle.exp (2 * Real.pi * (k : ℝ) / (2 * m : ℕ))
  let flip (ε : ι → ℤˣ) : (ι → Fin (2 * m)) ≃ (ι → Fin (2 * m)) :=
    Equiv.piCongrRight fun i ↦ if ε i = 1 then Equiv.refl _ else halfStepEquiv m hm
  have hflip_val (ε : ι → ℤˣ) (k : ι → Fin (2 * m)) (i : ι) :
      ζ (flip ε k i) • y i = ε i • (ζ (k i) • y i) := by
    rcases Int.units_eq_one_or (ε i) with h1 | h1
    · simp [flip, h1]
    · have hk : flip ε k i = halfStepEquiv m hm (k i) := by
        dsimp [flip]; rw [Equiv.piCongrRight_apply, Pi.map_apply]; simp [h1]
      rw [hk]
      change (Circle.exp (2 * Real.pi * (halfStepEquiv m hm (k i) : ℝ) / (2 * m : ℕ)) : ℂ) •
          y i = ε i • (Circle.exp (2 * Real.pi * (k i : ℝ) / (2 * m : ℕ)) : ℂ) • y i
      rw [circleExp_halfStep m hm (k i), neg_smul, h1, Units.smul_def, Units.val_neg,
        Units.val_one, neg_one_zsmul]
  have hflip_exp (ε : ι → ℤˣ) :
      𝔼 k : ι → Fin (2 * m), ‖∑ i, ε i • (ζ (k i) • y i)‖ ^ p =
        𝔼 k : ι → Fin (2 * m), ‖∑ i, ζ (k i) • y i‖ ^ p := by
    refine Fintype.expect_equiv (flip ε) _ _ fun k ↦ ?_
    congr 2; exact sum_congr rfl fun i _ ↦ (hflip_val ε k i).symm
  have hS_pow : steinhausDiscreteMoment p (2 * m) y ^ p =
      𝔼 k : ι → Fin (2 * m), ‖∑ i, ζ (k i) • y i‖ ^ p := by
    rw [steinhausDiscreteMoment_def, ite_eq_right_iff.2 (fun h ↦ absurd h hM_ne),
      ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  refine ⟨?_, ?_⟩
  · let _ : NormedSpace ℝ E := RestrictScalars.normedSpace ℝ ℂ E
    set c : Fin (2 * m) → ℝ := fun k ↦ Real.cos (2 * Real.pi * (k : ℝ) / (2 * m : ℕ))
    set C : ℝ := 2 * 𝔼 k : Fin (2 * m), |c k|
    have hC_ge : 1 ≤ C := by have := expect_abs_cos_two_mul_ge m hm; dsimp [C, c]; linarith
    have hc_avg (i : ι) : 𝔼 k : ι → Fin (2 * m), 2 * |c (k i)| = C := by
      rw [expect_coord_eq i (fun k ↦ 2 * |c k|), ← mul_expect]
    let N : ℝ := (Fintype.card (ι → Fin (2 * m)) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
    have hjensen (ε : ι → ℤˣ) :
        ‖∑ i, ε i • (C • y i)‖ ^ p ≤
          𝔼 k : ι → Fin (2 * m), ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ ^ p := by
      have hsum_eq : ∑ i, ε i • (C • y i) =
          N⁻¹ • ∑ k : ι → Fin (2 * m), ∑ i, ε i • ((2 * |c (k i)|) • y i) := by
        symm
        simp_rw [smul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        have h1 (k : ι → Fin (2 * m)) :
            N⁻¹ • (ε i • ((2 * |c (k i)|) • y i)) =
              ((ε i : ℝ) * (N⁻¹ * (2 * |c (k i)|))) • y i := by
          rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul]; ring_nf
        simp_rw [h1, ← sum_smul]
        have h2 : ∑ k : ι → Fin (2 * m), (ε i : ℝ) * (N⁻¹ * (2 * |c (k i)|)) =
            (ε i : ℝ) * ∑ k : ι → Fin (2 * m), N⁻¹ * (2 * |c (k i)|) :=
          (mul_sum _ _ _).symm
        have hc_sum : ∑ k : ι → Fin (2 * m), N⁻¹ * (2 * |c (k i)|) = C := by
          rw [← mul_sum, ← hc_avg i, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        rw [h2, hc_sum, mul_comm (ε i : ℝ) C, ← smul_smul, Int.cast_smul_eq_zsmul ℝ,
          ← Units.smul_def, smul_comm]
      have hnorm_le : ‖∑ i, ε i • (C • y i)‖ ≤
          𝔼 k : ι → Fin (2 * m), ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ := by
        rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le),
          Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hN_pos.le)
      have hw1 : ∑ _ : ι → Fin (2 * m), N⁻¹ = 1 := by
        rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hN_pos.ne'
      have hmean := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ ↦ N⁻¹)
        (fun k ↦ ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖)
        (fun _ _ ↦ inv_nonneg.2 hN_pos.le) hw1 (fun _ _ ↦ norm_nonneg _) hp
      have hl : ∑ k : ι → Fin (2 * m), N⁻¹ * ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ =
          𝔼 k : ι → Fin (2 * m), ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ := by
        rw [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      have hr : ∑ k : ι → Fin (2 * m), N⁻¹ * ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ ^ p =
          𝔼 k : ι → Fin (2 * m), ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ ^ p := by
        rw [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      rw [hl, hr] at hmean
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le).trans hmean
    have hC_rad :
        rademacherMomentKhintchine p y ≤ rademacherMomentKhintchine p (fun i ↦ C • y i) := by
      rw [rademacherMoment_smul_khintchine hp0 C y, Real.norm_of_nonneg (zero_le_one.trans hC_ge)]
      exact le_mul_of_one_le_left (rademacherMoment_nonneg_khintchine p y) hC_ge
    have hR_le_exp : rademacherMomentKhintchine p y ^ p ≤
        𝔼 k : ι → Fin (2 * m), 𝔼 ε : ι → ℤˣ,
          ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ ^ p := by
      have h1 := Real.rpow_le_rpow (rademacherMoment_nonneg_khintchine p y) hC_rad hp0.le
      conv_rhs at h1 => rw [rademacherMoment_rpow_khintchine hp0.ne']
      refine h1.trans ?_
      rw [expect_comm]
      exact expect_le_expect fun ε _ ↦ hjensen ε
    have hsign_eq (k : ι → Fin (2 * m)) :
        𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • ((2 * |c (k i)|) • y i)‖ ^ p =
          𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • ((2 * c (k i)) • y i)‖ ^ p := by
      let η : ι → ℤˣ := fun i ↦ if 0 ≤ c (k i) then 1 else -1
      refine Fintype.expect_equiv (Equiv.mulRight η) _ _ fun ε ↦ ?_
      congr 2; refine sum_congr rfl fun i _ ↦ ?_
      have hη : (η i : ℤ) • ((2 * c (k i)) • y i) = (2 * |c (k i)|) • y i := by
        dsimp [η]; rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
        split_ifs with hc
        · simp [abs_of_nonneg hc]
        · push Not at hc; simp [abs_of_neg hc]
      rw [← hη, ← Units.smul_def, smul_smul]; rfl
    have hsplit_vec (k : ι → Fin (2 * m)) (ε : ι → ℤˣ) :
        ∑ i, ε i • ((2 * c (k i)) • y i) =
          (∑ i, ε i • (ζ (k i) • y i)) +
            ∑ i, ε i • ((ζ (negStepEquiv (2 * m) (by omega) (k i))) • y i) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
      rw [← smul_add, ← add_smul]
      have hζ_add : ζ (k i) + ζ (negStepEquiv (2 * m) (by omega) (k i)) =
          ((2 * c (k i) : ℝ) : ℂ) := by
        set θ : ℝ := 2 * Real.pi * (k i : ℝ) / (2 * m : ℕ)
        change (Circle.exp θ : ℂ) +
            (Circle.exp (2 * Real.pi * (negStepEquiv (2 * m) (by omega) (k i) : ℝ) /
              (2 * m : ℕ)) : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ)
        rw [circleExp_negStep (2 * m) (by omega) (k i), Circle.coe_exp, ← Complex.exp_neg,
          show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
          Complex.sin_neg]
        push_cast; ring
      have hreal_smul : (2 * c (k i)) • y i = ((2 * c (k i) : ℝ) : ℂ) • y i :=
        (Complex.coe_smul (2 * c (k i)) (y i)).symm
      rw [hreal_smul, ← hζ_add]
    have hexp_split : rademacherMomentKhintchine p y ^ p ≤
        𝔼 p' : (ι → ℤˣ) × (ι → Fin (2 * m)),
          (‖∑ i, p'.1 i • (ζ (p'.2 i) • y i)‖ +
            ‖∑ i, p'.1 i • (ζ (negStepEquiv (2 * m) (by omega) (p'.2 i)) • y i)‖) ^ p := by
      refine hR_le_exp.trans ?_
      simp_rw [hsign_eq]
      rw [← univ_product_univ, expect_product, expect_comm]
      refine expect_le_expect fun ε _ ↦ expect_le_expect fun k _ ↦ ?_
      rw [hsplit_vec k ε]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le
    let f : (ι → ℤˣ) × (ι → Fin (2 * m)) → ℝ :=
      fun p' ↦ ‖∑ i, p'.1 i • (ζ (p'.2 i) • y i)‖
    let g : (ι → ℤˣ) × (ι → Fin (2 * m)) → ℝ :=
      fun p' ↦ ‖∑ i, p'.1 i • (ζ (negStepEquiv (2 * m) (by omega) (p'.2 i)) • y i)‖
    have hmink := Real.Lp_add_le_of_nonneg (s := (univ : Finset ((ι → ℤˣ) × (ι → Fin (2 * m)))))
      (f := f) (g := g) hp (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    set Mprod : ℝ := (Fintype.card ((ι → ℤˣ) × (ι → Fin (2 * m))) : ℝ)
    have hMp_pos : 0 < Mprod := Nat.cast_pos.2 Fintype.card_pos
    have havg_mink : (𝔼 p' : (ι → ℤˣ) × (ι → Fin (2 * m)), (f p' + g p') ^ p) ^ p⁻¹ ≤
        (𝔼 p', f p' ^ p) ^ p⁻¹ + (𝔼 p', g p' ^ p) ^ p⁻¹ := by
      simp_rw [Fintype.expect_eq_sum_div_card, inv_eq_one_div]
      rw [Real.div_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hMp_pos.le,
        Real.div_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hMp_pos.le,
        Real.div_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hMp_pos.le,
        ← add_div]
      exact div_le_div_of_nonneg_right hmink (by positivity)
    have hf_eq : (𝔼 p' : (ι → ℤˣ) × (ι → Fin (2 * m)), f p' ^ p) =
        steinhausDiscreteMoment p (2 * m) y ^ p := by
      rw [← univ_product_univ, expect_product, hS_pow]
      simp_rw [f, hflip_exp]
      exact expect_const univ_nonempty _
    have hg_eq : (𝔼 p' : (ι → ℤˣ) × (ι → Fin (2 * m)), g p' ^ p) =
        steinhausDiscreteMoment p (2 * m) y ^ p := by
      let negE : (ι → Fin (2 * m)) ≃ (ι → Fin (2 * m)) :=
        Equiv.piCongrRight fun _ ↦ negStepEquiv (2 * m) (by omega)
      rw [← univ_product_univ, expect_product, hS_pow]
      have hin (ε : ι → ℤˣ) : (𝔼 k : ι → Fin (2 * m), g (ε, k) ^ p) =
          𝔼 k : ι → Fin (2 * m), ‖∑ i, ζ (k i) • y i‖ ^ p := by
        rw [← hflip_exp ε]
        exact Fintype.expect_equiv negE _ _ fun k ↦ rfl
      simp_rw [hin]
      exact expect_const univ_nonempty _
    have hpow_r := Real.rpow_le_rpow (Real.rpow_nonneg (rademacherMoment_nonneg_khintchine p y) p)
      hexp_split (inv_nonneg.2 hp0.le)
    rw [← Real.rpow_mul (rademacherMoment_nonneg_khintchine p y), mul_inv_cancel₀ hp0.ne',
      Real.rpow_one] at hpow_r
    have hbound := hpow_r.trans havg_mink
    rw [hf_eq, hg_eq, ← Real.rpow_mul (steinhausDiscreteMoment_nonneg _ _ _),
      mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hbound
    linarith
  · refine (Real.rpow_le_rpow_iff (steinhausDiscreteMoment_nonneg _ _ _)
      (mul_nonneg zero_le_two (rademacherMoment_nonneg_khintchine _ _)) hp0).1 ?_
    rw [hS_pow]
    have havg : 𝔼 k : ι → Fin (2 * m), ‖∑ i, ζ (k i) • y i‖ ^ p =
        𝔼 k : ι → Fin (2 * m), 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (ζ (k i) • y i)‖ ^ p := by
      rw [expect_comm]; simp_rw [hflip_exp]; exact (expect_const univ_nonempty _).symm
    rw [havg]
    calc 𝔼 k : ι → Fin (2 * m), 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (ζ (k i) • y i)‖ ^ p
        ≤ 𝔼 k : ι → Fin (2 * m), (2 * rademacherMomentKhintchine p y) ^ p := by
          refine expect_le_expect fun k _ ↦ ?_
          have h := rademacherMoment_complex_smul_le_two_mul hp (c := fun i ↦ ζ (k i))
            (fun i ↦ (Circle.norm_coe _).le) y
          have hp_le := Real.rpow_le_rpow (rademacherMoment_nonneg_khintchine p _) h hp0.le
          rwa [rademacherMoment_rpow_khintchine hp0.ne'] at hp_le
      _ = (2 * rademacherMomentKhintchine p y) ^ p := expect_const univ_nonempty _

theorem steinhausDiscreteAvg_equiv_rademacherMoment_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 1 ≤ m) (y : ι → E) :
    (1 / 2) * rademacherMomentKhintchine 1 y ≤ steinhausDiscreteAvg (2 * m) y ∧
      steinhausDiscreteAvg (2 * m) y ≤ 2 * rademacherMomentKhintchine 1 y := by
  simpa [steinhausDiscreteMoment_one] using
    steinhausDiscreteMoment_equiv_rademacherMoment le_rfl hm y

/-- Counterexample showing evenness (`2 ∣ M`) is essential in the Steinhaus--Rademacher
comparison: `steinhausDiscreteAvg 1 ![1, -1] = 0 ≠ 1 = rademacherMomentKhintchine 1 ![1, -1]`. -/
theorem steinhausDiscreteAvg_one_fin_two_ne_rademacherMoment :
    steinhausDiscreteAvg 1 (![1, -1] : Fin 2 → ℂ) = 0 ∧
      rademacherMomentKhintchine 1 (![1, -1] : Fin 2 → ℂ) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [steinhausDiscreteAvg_def, ite_eq_right_iff.2 (fun h ↦ absurd h one_ne_zero)]
    have hterm (k : Fin 2 → Fin 1) :
        ‖∑ i : Fin 2, (Circle.exp (2 * Real.pi * (k i : ℝ) / ((1 : ℕ) : ℝ)) : ℂ) •
          (![1, -1] : Fin 2 → ℂ) i‖ = 0 := by
      have hk0 : k 0 = 0 := Subsingleton.elim _ _
      have hk1 : k 1 = 0 := Subsingleton.elim _ _
      rw [Fin.sum_univ_two, hk0, hk1]
      norm_num
    rw [expect_congr rfl fun k _ ↦ hterm k, expect_const univ_nonempty]
  · rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    rw [expect_fin_succ_units (![1, -1] : Fin 2 → ℂ) (fun z : ℂ ↦ ‖z‖)]
    have hterm (ε : Fin 1 → ℤˣ) :
        (‖∑ i : Fin 1, ε i • (![1, -1] : Fin 2 → ℂ) i.succ + (![1, -1] : Fin 2 → ℂ) 0‖ +
          ‖∑ i : Fin 1, ε i • (![1, -1] : Fin 2 → ℂ) i.succ - (![1, -1] : Fin 2 → ℂ) 0‖) / 2 =
          1 := by
      rcases Int.units_eq_one_or (ε 0) with h | h <;> simp [h] <;> norm_num
    rw [expect_congr rfl fun ε _ ↦ hterm ε, expect_const univ_nonempty]

end RademacherComparison

section ContinuousLimit

private lemma dist_circle_exp_le (θ φ : ℝ) :
    dist (Circle.exp θ) (Circle.exp φ) ≤ |θ - φ| := by
  change dist (Circle.exp θ : ℂ) (Circle.exp φ : ℂ) ≤ |θ - φ|
  rw [dist_eq_norm, Circle.coe_exp, Circle.coe_exp]
  have hfac : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - φ)

private noncomputable def iocProb : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private lemma isProbabilityMeasure_iocProb : IsProbabilityMeasure iocProb :=
  ⟨by simp [iocProb]⟩

private lemma integral_circle_eq_expect_iocProb {M : ℕ} (hM : 0 < M) (g : C(Circle, ℝ)) :
    ∫ z : Circle, g z ∂TauCeti.haarProb Circle =
      𝔼 k : Fin M, ∫ s : ℝ, g (Circle.exp (2 * Real.pi * ((k : ℝ) + s) / M)) ∂iocProb := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [Circle.integral_haarProb_eq_zero_two_pi, smul_eq_mul]
  let f : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / M
  have hcomp (k : ℕ) :
      (∫ s : ℝ, g (Circle.exp (2 * Real.pi * ((k : ℝ) + s) / M)) ∂iocProb) =
        (M / (2 * Real.pi)) * ∫ θ in f k..f (k + 1), g (Circle.exp θ) := by
    rw [show (∫ s : ℝ, g (Circle.exp (2 * Real.pi * ((k : ℝ) + s) / M)) ∂iocProb) =
        ∫ s in (0 : ℝ)..1, g (Circle.exp (2 * Real.pi * ((k : ℝ) + s) / M)) from by
      dsimp [iocProb]; exact (intervalIntegral.integral_of_le zero_le_one).symm]
    have hmul := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun θ ↦ g (Circle.exp θ)) (c := 2 * Real.pi / M)
      (hc := show (2 * Real.pi / M : ℝ) ≠ 0 by positivity) (d := f k)
    have heq_arg (s : ℝ) : (2 * Real.pi / M) * s + f k = 2 * Real.pi * ((k : ℝ) + s) / M := by
      dsimp [f]; ring
    have ha0 : 2 * Real.pi * ((k : ℝ) + 0) / M = f k := by simp [f]
    have ha1 : 2 * Real.pi * ((k : ℝ) + 1) / M = f (k + 1) := by dsimp [f]; push_cast; ring
    simp_rw [heq_arg] at hmul
    rw [ha0, ha1, smul_eq_mul, inv_div] at hmul
    exact hmul
  have hsum : ∑ k : Fin M,
      ∫ s : ℝ, g (Circle.exp (2 * Real.pi * ((k : ℝ) + s) / M)) ∂iocProb =
      (M / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Circle.exp θ) := by
    simp_rw [hcomp, ← mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ θ in f k..f (k + 1),
      g (Circle.exp θ))]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun θ ↦ g (Circle.exp θ)) (a := f) (n := M)
      fun k _ ↦ (g.continuous.comp Circle.exp.continuous).intervalIntegrable _ _
    rw [show f 0 = 0 by simp [f], show f M = 2 * Real.pi by dsimp [f]; field_simp [hM_pos.ne']]
      at hadj
    rw [hadj]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, hsum]
  field_simp [hM_pos.ne', Real.two_pi_pos.ne']

private lemma integrable_circle_grid {n M : ℕ} (F : C(Fin n → Circle, ℝ))
    (k : Fin n → Fin M) :
    Integrable (fun s : Fin n → ℝ ↦
      F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)))
      (Measure.pi (fun _ : Fin n ↦ iocProb)) := by
  have : IsProbabilityMeasure iocProb := isProbabilityMeasure_iocProb
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    F.continuous.continuousOn
  refine Integrable.of_bound ?_ C (ae_of_all _ fun s ↦ hC _ (Set.mem_univ _))
  exact (F.continuous.comp (continuous_pi fun j ↦ Circle.exp.continuous.comp
    (by fun_prop))).aestronglyMeasurable

private lemma integral_pi_circle_eq_expect_iocProb (n : ℕ) {M : ℕ} (hM : 0 < M)
    (F : C(Fin n → Circle, ℝ)) :
    ∫ z : Fin n → Circle, F z ∂TauCeti.haarProb (Fin n → Circle) =
      𝔼 k : Fin n → Fin M, ∫ s : Fin n → ℝ,
        F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M))
        ∂Measure.pi (fun _ : Fin n ↦ iocProb) := by
  have : IsProbabilityMeasure iocProb := isProbabilityMeasure_iocProb
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 hM
  induction n with
  | zero =>
    have h1 : ∫ z : Fin 0 → Circle, F z ∂TauCeti.haarProb (Fin 0 → Circle) = F default := by
      rw [integral_unique]; simp [Measure.real]
    have hsub (k : Fin 0 → Fin M) (s : Fin 0 → ℝ) :
        (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)) = default :=
      Subsingleton.elim _ _
    have h2 : (𝔼 k : Fin 0 → Fin M, ∫ s : Fin 0 → ℝ,
        F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M))
        ∂Measure.pi (fun _ : Fin 0 ↦ iocProb)) = F default := by
      simp_rw [hsub]
      rw [integral_const, expect_const univ_nonempty]
      simp [Measure.real]
    exact h1.trans h2.symm
  | succ n ih =>
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
      F.continuous.continuousOn
    have hF_int : Integrable F (TauCeti.haarProb (Fin (n + 1) → Circle)) :=
      Integrable.of_bound F.continuous.aestronglyMeasurable C
        (ae_of_all _ fun z ↦ hC z (mem_univ z))
    rw [Circle.integral_haarProb_pi_fin_succ hF_int]
    let G_fun : Circle → ℝ := fun w ↦
      ∫ z' : Fin n → Circle, F (Fin.cons w z') ∂TauCeti.haarProb (Fin n → Circle)
    have hG_cont : Continuous G_fun := by
      refine continuous_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
      · exact fun w ↦ (F.continuous.comp (continuous_pi fun j ↦ by
          cases j using Fin.cases with
          | zero => exact continuous_const
          | succ j => exact continuous_apply j)).aestronglyMeasurable
      · exact fun w ↦ ae_of_all _ fun z' ↦ hC _ (Set.mem_univ _)
      · exact ae_of_all _ fun z' ↦ F.continuous.comp (continuous_pi fun j ↦ by
          cases j using Fin.cases with
          | zero => exact continuous_id
          | succ j => exact continuous_const)
    let G : C(Circle, ℝ) := ⟨G_fun, hG_cont⟩
    rw [show (∫ w : Circle, G_fun w ∂TauCeti.haarProb Circle) =
        ∫ w : Circle, G w ∂TauCeti.haarProb Circle from rfl,
      integral_circle_eq_expect_iocProb hM G]
    have ih_step (k₀ : Fin M) (s₀ : ℝ) :
        G (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M)) =
          𝔼 k' : Fin n → Fin M, ∫ s' : Fin n → ℝ,
            F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M))
              (fun j ↦ Circle.exp (2 * Real.pi * ((k' j : ℝ) + s' j) / M)))
            ∂Measure.pi (fun _ : Fin n ↦ iocProb) :=
      ih ⟨fun z' ↦ F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M)) z'),
        F.continuous.comp (continuous_pi fun j ↦ by
          cases j using Fin.cases with
          | zero => exact continuous_const
          | succ j => exact continuous_apply j)⟩
    simp_rw [ih_step]
    have hswap (k₀ : Fin M) :
        (∫ s₀ : ℝ, 𝔼 k' : Fin n → Fin M, ∫ s' : Fin n → ℝ,
            F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M))
              (fun j ↦ Circle.exp (2 * Real.pi * ((k' j : ℝ) + s' j) / M)))
            ∂Measure.pi (fun _ : Fin n ↦ iocProb) ∂iocProb) =
          𝔼 k' : Fin n → Fin M, ∫ s₀ : ℝ, ∫ s' : Fin n → ℝ,
            F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M))
              (fun j ↦ Circle.exp (2 * Real.pi * ((k' j : ℝ) + s' j) / M)))
            ∂Measure.pi (fun _ : Fin n ↦ iocProb) ∂iocProb := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum]
      intro k' _
      refine Integrable.of_bound ?_ C (ae_of_all _ fun s₀ ↦ ?_)
      · let Φ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
          F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + p.1) / M))
            (fun j ↦ Circle.exp (2 * Real.pi * ((k' j : ℝ) + p.2 j) / M)))
        have hΦ_int : Integrable Φ (iocProb.prod (Measure.pi fun _ : Fin n ↦ iocProb)) := by
          refine Integrable.of_bound ?_ C (ae_of_all _ fun _ ↦ hC _ (Set.mem_univ _))
          exact (F.continuous.comp (continuous_pi fun j ↦ by
            cases j using Fin.cases with
            | zero => exact Circle.exp.continuous.comp (by fun_prop)
            | succ j => exact Circle.exp.continuous.comp (by fun_prop))).aestronglyMeasurable
        exact hΦ_int.integral_prod_left.aestronglyMeasurable
      · calc ‖∫ s' : Fin n → ℝ, _ ∂Measure.pi (fun _ : Fin n ↦ iocProb)‖
            ≤ ∫ s' : Fin n → ℝ, ‖_‖ ∂Measure.pi (fun _ : Fin n ↦ iocProb) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Fin n → ℝ, C ∂Measure.pi (fun _ : Fin n ↦ iocProb) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const C) (ae_of_all _ fun _ ↦ hC _ (Set.mem_univ _))
          _ = C := by simp
    simp_rw [hswap]
    have hprod (k₀ : Fin M) (k' : Fin n → Fin M) :
        (∫ s₀ : ℝ, ∫ s' : Fin n → ℝ,
            F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M))
              (fun j ↦ Circle.exp (2 * Real.pi * ((k' j : ℝ) + s' j) / M)))
            ∂Measure.pi (fun _ : Fin n ↦ iocProb) ∂iocProb) =
          ∫ s : Fin (n + 1) → ℝ,
            F (fun j ↦ Circle.exp (2 * Real.pi * (((Fin.cons k₀ k' : Fin (n + 1) → Fin M) j : ℝ) +
              s j) / M))
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ iocProb) := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ iocProb) 0
      let Φ : (Fin (n + 1) → ℝ) → ℝ := fun s ↦
        F (fun j ↦ Circle.exp (2 * Real.pi * (((Fin.cons k₀ k' : Fin (n + 1) → Fin M) j : ℝ) +
          s j) / M))
      have hsymm (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
        ext j; cases j using Fin.cases <;> simp [e]
      have hΦ_eq (s₀ : ℝ) (s' : Fin n → ℝ) :
          F (Fin.cons (Circle.exp (2 * Real.pi * ((k₀ : ℝ) + s₀) / M))
            (fun j ↦ Circle.exp (2 * Real.pi * ((k' j : ℝ) + s' j) / M))) =
            Φ (Fin.cons s₀ s') := by
        dsimp [Φ]; congr 1; ext j; cases j using Fin.cases <;> simp
      simp_rw [hΦ_eq]
      symm
      change (∫ s : Fin (n + 1) → ℝ, Φ s ∂Measure.pi fun _ : Fin (n + 1) ↦ iocProb) = _
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding Φ]
      change (∫ z : ℝ × (Fin n → ℝ), (Φ ∘ e.symm) z
          ∂iocProb.prod (Measure.pi fun _ : Fin n ↦ iocProb)) = _
      rw [integral_prod (Φ ∘ e.symm) ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2
          (integrable_circle_grid F (Fin.cons k₀ k')))]
      simp_rw [Function.comp_apply, hsymm]
    simp_rw [hprod]
    let eK : Fin M × (Fin n → Fin M) ≃ (Fin (n + 1) → Fin M) := Fin.consEquiv fun _ ↦ Fin M
    rw [← expect_product' (f := fun k₀ k' ↦ ∫ s : Fin (n + 1) → ℝ,
      F (fun j ↦ Circle.exp (2 * Real.pi * (((Fin.cons k₀ k' : Fin (n + 1) → Fin M) j : ℝ) +
        s j) / M)) ∂Measure.pi (fun _ : Fin (n + 1) ↦ iocProb)),
      univ_product_univ]
    exact Fintype.expect_equiv eK _ (fun k ↦ ∫ s : Fin (n + 1) → ℝ,
      F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M))
      ∂Measure.pi (fun _ : Fin (n + 1) ↦ iocProb)) fun ⟨_, _⟩ ↦ rfl

/-- **Riemann-sum approximation on the `n`-torus `Fin n → Circle`.** -/
theorem tendsto_expect_circleExp_grid {n : ℕ} (F : C(Fin n → Circle, ℝ)) :
    Tendsto (fun M : ℕ ↦ 𝔼 k : Fin n → Fin M,
        F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)))
      atTop (𝓝 (∫ z : Fin n → Circle, F z ∂TauCeti.haarProb (Fin n → Circle))) := by
  have : IsProbabilityMeasure iocProb := isProbabilityMeasure_iocProb
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos ((le_max_right M₀ 1).trans hM)
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 hM_pos
  have hM₀_lt : 2 * Real.pi / δ < (M : ℝ) :=
    hM₀.trans_le (Nat.cast_le.2 ((le_max_left M₀ 1).trans hM))
  have h2pi_lt : 2 * Real.pi / (M : ℝ) < δ :=
    (div_lt_iff₀ (Nat.cast_pos.2 hM_pos)).2
      (((div_lt_iff₀ hδ_pos).1 hM₀_lt).trans_eq (mul_comm _ _))
  rw [integral_pi_circle_eq_expect_iocProb n hM_pos F, Real.dist_eq]
  have hdiff : (𝔼 k : Fin n → Fin M, F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M))) -
      (𝔼 k : Fin n → Fin M, ∫ s : Fin n → ℝ,
        F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M))
        ∂Measure.pi (fun _ : Fin n ↦ iocProb)) =
      𝔼 k : Fin n → Fin M, ∫ s : Fin n → ℝ,
        (F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)) -
          F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)))
        ∂Measure.pi (fun _ : Fin n ↦ iocProb) := by
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun k _ ↦ ?_
    rw [integral_sub (integrable_const _) (integrable_circle_grid F k), integral_const]; simp
  rw [hdiff]
  have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ iocProb), ∀ j : Fin n, s j ∈ Ioc (0 : ℝ) 1 := by
    let S : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Ioc (0 : ℝ) 1
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hS_prob : (Measure.pi fun _ : Fin n ↦ iocProb) S = 1 := by
      simp [S, Measure.pi_pi, iocProb]
    have hcompl : (Measure.pi fun _ : Fin n ↦ iocProb) Sᶜ = 0 := by
      rw [measure_compl hS_meas (measure_ne_top _ _), hS_prob, measure_univ, tsub_self]
    rw [ae_iff]
    convert hcompl using 2
    ext s; simp [S]
  have hterm (k : Fin n → Fin M) :
      |∫ s : Fin n → ℝ, (F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)) -
          F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)))
        ∂Measure.pi (fun _ : Fin n ↦ iocProb)| ≤ ε / 2 := by
    have hbound : ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ iocProb),
        ‖F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)) -
          F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M))‖ ≤ ε / 2 := by
      refine hae.mono fun s hs ↦ ?_
      have hdist : dist (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M))
          (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)) < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro j
        have hstep := dist_circle_exp_le (2 * Real.pi * (k j : ℝ) / M)
          (2 * Real.pi * ((k j : ℝ) + s j) / M)
        have hdiff_arg : |2 * Real.pi * (k j : ℝ) / M -
            2 * Real.pi * ((k j : ℝ) + s j) / M| = 2 * Real.pi * s j / M := by
          have hs0 : 0 ≤ s j := (hs j).1.le
          rw [show 2 * Real.pi * (k j : ℝ) / M - 2 * Real.pi * ((k j : ℝ) + s j) / M =
            -(2 * Real.pi * s j / M) by ring, abs_neg, abs_of_nonneg (by positivity)]
        rw [hdiff_arg] at hstep
        have hle2pi : 2 * Real.pi * s j / M ≤ 2 * Real.pi / M := by
          have := mul_le_mul_of_nonneg_left (hs j).2 Real.two_pi_pos.le
          rw [mul_one] at this
          exact div_le_div_of_nonneg_right this (Nat.cast_pos.2 hM_pos).le
        exact hstep.trans_lt (hle2pi.trans_lt h2pi_lt)
      exact (hδ hdist).le
    have h1 := norm_integral_le_integral_norm
      (μ := Measure.pi fun _ : Fin n ↦ iocProb)
      (fun s : Fin n → ℝ ↦ F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)) -
        F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)))
    have h2 : ∫ s : Fin n → ℝ, ‖F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)) -
          F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M))‖
          ∂Measure.pi (fun _ : Fin n ↦ iocProb) ≤ ε / 2 :=
      (integral_mono_ae (integrable_const _ |>.sub (integrable_circle_grid F k)).norm
        (integrable_const _) hbound).trans_eq (by simp)
    exact h1.trans h2
  have habs : |𝔼 k : Fin n → Fin M, ∫ s : Fin n → ℝ,
      (F (fun j ↦ Circle.exp (2 * Real.pi * (k j : ℝ) / M)) -
        F (fun j ↦ Circle.exp (2 * Real.pi * ((k j : ℝ) + s j) / M)))
      ∂Measure.pi (fun _ : Fin n ↦ iocProb)| ≤ ε / 2 :=
    (abs_expect_le (s := univ) (f := _)).trans
      ((expect_le_expect fun k _ ↦ hterm k).trans_eq (expect_const univ_nonempty _))
  linarith

/-- **Convergence of discrete Steinhaus averages (`prop:blt-steinhaus-discrete-limit`).** -/
theorem tendsto_steinhausDiscreteAvg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (y : Fin n → E) :
    Tendsto (fun M : ℕ ↦ steinhausDiscreteAvg M y) atTop
      (𝓝 (∫ z : Fin n → Circle, ‖∑ j : Fin n, (z j : ℂ) • y j‖
        ∂TauCeti.haarProb (Fin n → Circle))) := by
  let F : C(Fin n → Circle, ℝ) :=
    ⟨fun z ↦ ‖∑ j : Fin n, (z j : ℂ) • y j‖, by fun_prop⟩
  refine (tendsto_expect_circleExp_grid F).congr' (eventually_atTop.2 ⟨1, fun M hM ↦ ?_⟩)
  simp [steinhausDiscreteAvg_def, show M ≠ 0 by omega, F]

/-- **Scalar discrete Steinhaus limit (`a : Fin n → ℂ`).** -/
theorem tendsto_steinhausDiscreteAvg_scalar {n : ℕ} (a : Fin n → ℂ) :
    Tendsto (fun M : ℕ ↦ steinhausDiscreteAvg M a) atTop
      (𝓝 (∫ z : Fin n → Circle, ‖∑ j : Fin n, a j * (z j : ℂ)‖
        ∂TauCeti.haarProb (Fin n → Circle))) := by
  simpa [smul_eq_mul, mul_comm] using tendsto_steinhausDiscreteAvg a

/-- **Convergence of discrete Steinhaus `p`-th moments (`0 < p`).** -/
theorem tendsto_steinhausDiscreteMoment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {p : ℝ} (hp : 0 < p) (y : Fin n → E) :
    Tendsto (fun M : ℕ ↦ steinhausDiscreteMoment p M y) atTop
      (𝓝 ((∫ z : Fin n → Circle, ‖∑ j : Fin n, (z j : ℂ) • y j‖ ^ p
        ∂TauCeti.haarProb (Fin n → Circle)) ^ p⁻¹)) := by
  let F : C(Fin n → Circle, ℝ) :=
    ⟨fun z ↦ ‖∑ j : Fin n, (z j : ℂ) • y j‖ ^ p,
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le⟩
  have hpow := ((Real.continuous_rpow_const (inv_nonneg.2 hp.le)).continuousAt.tendsto).comp
    (tendsto_expect_circleExp_grid F)
  refine hpow.congr' (eventually_atTop.2 ⟨1, fun M hM ↦ ?_⟩)
  simp [steinhausDiscreteMoment_def, show M ≠ 0 by omega, F]

/-- **Continuous Steinhaus--Rademacher equivalence on `Fin n → Circle` (`1 ≤ p`).** -/
theorem rademacherMoment_equiv_integral_circle {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (y : Fin n → E) :
    (1 / 2) * rademacherMomentKhintchine p y ≤
        (∫ z : Fin n → Circle, ‖∑ j : Fin n, (z j : ℂ) • y j‖ ^ p
          ∂TauCeti.haarProb (Fin n → Circle)) ^ p⁻¹ ∧
      (∫ z : Fin n → Circle, ‖∑ j : Fin n, (z j : ℂ) • y j‖ ^ p
          ∂TauCeti.haarProb (Fin n → Circle)) ^ p⁻¹ ≤
        2 * rademacherMomentKhintchine p y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2m : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hlim := (tendsto_steinhausDiscreteMoment hp0 y).comp h2m
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun m ↦
      (steinhausDiscreteMoment_equiv_rademacherMoment hp (Nat.succ_pos m) y).1,
    le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun m ↦
      (steinhausDiscreteMoment_equiv_rademacherMoment hp (Nat.succ_pos m) y).2⟩

end ContinuousLimit

end DiscreteSteinhaus

/-! ### Banach `L^1` Rademacher Maximum Bound and Pełczyński--Szarek `2^(1/a)` Inequality -/

section RademacherMaxAndPelczynskiSzarek

/-- Every member of a finite family in a real seminormed space has norm at most the first
Rademacher moment of the family. -/
theorem norm_le_rademacherMoment_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (y : ι → E) (i : ι) :
    ‖y i‖ ≤ rademacherMomentKhintchine 1 y := by
  let σ := Equiv.mulLeft (-Pi.mulSingle i (-1) : ι → ℤˣ)
  have hσ (ε : ι → ℤˣ) : ∑ j, ε j • y j + ∑ j, σ ε j • y j = (2 : ℤ) • ε i • y i := by
    rw [← sum_add_distrib, ← Fintype.sum_ite_eq' i fun j ↦ (2 : ℤ) • ε j • y j]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp [σ, Units.smul_def, two_zsmul]
    · simp [σ, hj, Units.smul_def]
  have hle (ε : ι → ℤˣ) :
      2 * ‖y i‖ ≤ ‖∑ j, ε j • y j‖ + ‖∑ j, σ ε j • y j‖ := by
    have h2 : ‖(2 : ℤ) • ε i • y i‖ = 2 * ‖y i‖ := by
      rw [norm_zsmul ℝ, norm_units_zsmul]
      norm_num
    rw [← h2, ← hσ ε]
    exact norm_add_le _ _
  have hσe : 𝔼 ε : ι → ℤˣ, ‖∑ j, σ ε j • y j‖ = 𝔼 ε : ι → ℤˣ, ‖∑ j, ε j • y j‖ :=
    Fintype.expect_equiv σ (fun ε ↦ ‖∑ j, σ ε j • y j‖) (fun ε ↦ ‖∑ j, ε j • y j‖)
      fun _ ↦ rfl
  have hexp := expect_le_expect (s := Finset.univ) fun ε _ ↦ hle ε
  rw [expect_const univ_nonempty, expect_add_distrib, hσe, ← two_mul] at hexp
  have hr1 : rademacherMomentKhintchine 1 y = 𝔼 ε : ι → ℤˣ, ‖∑ j, ε j • y j‖ := by
    rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
  linarith

/-- The `ℓ^∞` norm of a finite family in a real seminormed space is at most its first Rademacher
moment. -/
theorem norm_toLp_top_le_rademacherMoment_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (y : ι → E) :
    ‖WithLp.toLp ∞ y‖ ≤ rademacherMomentKhintchine 1 y := by
  rw [PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact ciSup_le fun i ↦ norm_le_rademacherMoment_one y i

/-- **Pełczyński--Szarek `2^(1/a)` Rademacher `L^1`--`ℓ^a` bound** for `2 ≤ a ≤ ∞` over `ℝ` or
`ℂ`. -/
theorem norm_toLp_le_two_rpow_mul_rademacherMoment_one {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {a : ℝ≥0∞} (ha : 2 ≤ a) (c : ι → 𝕜) :
    ‖WithLp.toLp a c‖ ≤ (2 : ℝ) ^ a⁻¹.toReal * rademacherMomentKhintchine 1 c := by
  rcases eq_or_ne a ∞ with rfl | ha_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul]
    exact norm_toLp_top_le_rademacherMoment_one c
  have h2_le_r1 : ‖WithLp.toLp 2 c‖ ≤ √2 * rademacherMomentKhintchine 1 c := by
    have h := one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one c
    rwa [one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 two_pos), mul_comm] at h
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · have hexp : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp [ENNReal.toReal_inv]
    rw [hexp, ← Real.sqrt_eq_rpow]
    exact h2_le_r1
  have ha_real_gt : 2 < a.toReal := by
    simpa using ENNReal.toReal_strict_mono ha_top ha_gt
  have ha_pos : 0 < a.toReal := by linarith
  have hinv_eq : a⁻¹.toReal = a.toReal⁻¹ := ENNReal.toReal_inv a
  set p : ℝ := a.toReal
  set N2 : ℝ := ‖WithLp.toLp 2 c‖
  set Ninf : ℝ := ‖WithLp.toLp ∞ c‖
  have hN2_nn : 0 ≤ N2 := norm_nonneg _
  have hNinf_nn : 0 ≤ Ninf := norm_nonneg _
  have hcoord (i : ι) : ‖c i‖ ≤ Ninf := PiLp.norm_apply_le (WithLp.toLp ∞ c) i
  have hsum_le : ∑ i : ι, ‖c i‖ ^ p ≤ Ninf ^ (p - 2) * N2 ^ 2 := by
    have h2_eq : ∑ i : ι, ‖c i‖ ^ 2 = N2 ^ 2 := by
      simpa [N2, Real.norm_eq_abs, sq_abs] using
        (PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ 𝕜) (WithLp.toLp 2 c)).symm
    rw [← h2_eq, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hpow : ‖c i‖ ^ p = ‖c i‖ ^ (p - 2) * ‖c i‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith : (p - 2) + 2 ≠ 0), sub_add_cancel]
    rw [hpow, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hcoord i) (by linarith)) (sq_nonneg _)
  have hinterp : ‖WithLp.toLp a c‖ ≤ N2 ^ (2 / p) * Ninf ^ (1 - 2 / p) := by
    rw [PiLp.norm_eq_sum ha_pos, one_div]
    have hp_le := Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsum_le (inv_nonneg.2 ha_pos.le)
    refine hp_le.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hNinf_nn _) (sq_nonneg _),
      ← Real.rpow_mul hNinf_nn, ← Real.rpow_two N2, ← Real.rpow_mul hN2_nn, mul_comm (Ninf ^ _)]
    congr 2
    rw [sub_mul, mul_inv_cancel₀ ha_pos.ne', ← div_eq_mul_inv]
  have hinf_le_r1 : Ninf ≤ rademacherMomentKhintchine 1 c := norm_toLp_top_le_rademacherMoment_one c
  have hp1_nn : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one ha_pos]; exact ha_real_gt.le
  calc ‖WithLp.toLp a c‖
      ≤ N2 ^ (2 / p) * Ninf ^ (1 - 2 / p) := hinterp
    _ ≤ (√2 * rademacherMomentKhintchine 1 c) ^ (2 / p) *
          rademacherMomentKhintchine 1 c ^ (1 - 2 / p) :=
        mul_le_mul (Real.rpow_le_rpow hN2_nn h2_le_r1 (by positivity))
          (Real.rpow_le_rpow hNinf_nn hinf_le_r1 hp1_nn) (Real.rpow_nonneg hNinf_nn _)
          (Real.rpow_nonneg
            (mul_nonneg (Real.sqrt_nonneg 2) (rademacherMoment_nonneg_khintchine 1 c)) _)
    _ = (√2) ^ (2 / p) *
          (rademacherMomentKhintchine 1 c ^ (2 / p) *
            rademacherMomentKhintchine 1 c ^ (1 - 2 / p)) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (rademacherMoment_nonneg_khintchine 1 c), mul_assoc]
    _ = (2 : ℝ) ^ a⁻¹.toReal * rademacherMomentKhintchine 1 c := by
        rw [← Real.rpow_add' (rademacherMoment_nonneg_khintchine 1 c)
            (by rw [add_sub_cancel]; exact one_ne_zero),
          add_sub_cancel, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, hinv_eq]
        congr 2; field_simp [ha_pos.ne']

/-- Sharpness witness for the Pełczyński--Szarek `2^(1/a)` bound on `Fin 2 → 𝕜` (`2 ≤ a ≤ ∞`).
-/
theorem norm_toLp_fin_two_ones_eq_two_rpow_mul_rademacherMoment_one (𝕜 : Type*) [RCLike 𝕜]
    {a : ℝ≥0∞} (ha : 2 ≤ a) :
    ‖WithLp.toLp a (![1, 1] : Fin 2 → 𝕜)‖ =
      (2 : ℝ) ^ a⁻¹.toReal * rademacherMomentKhintchine 1 (![1, 1] : Fin 2 → 𝕜) := by
  let f : ℝ →ₗᵢ[ℝ] 𝕜 :=
    { toFun := fun r ↦ (r : 𝕜)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp [Algebra.smul_def]
      norm_map' := fun x ↦ by simp }
  have hf_vec : (fun i : Fin 2 ↦ f ((![1, 1] : Fin 2 → ℝ) i)) = (![1, 1] : Fin 2 → 𝕜) := by
    ext i; fin_cases i <;> simp [f]
  have hR1 : rademacherMomentKhintchine 1 (![1, 1] : Fin 2 → 𝕜) = 1 := by
    rw [← hf_vec, rademacherMoment_map_linearIsometry 1 f (![1, 1] : Fin 2 → ℝ),
      rademacherMoment_one_fin_two_ones.1]
  rw [hR1, mul_one]
  rcases eq_or_ne a ∞ with rfl | ha_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    rw [PiLp.norm_eq_ciSup]
    have hcoord (i : Fin 2) : ‖(WithLp.toLp ∞ (![1, 1] : Fin 2 → 𝕜)) i‖ = 1 := by
      fin_cases i <;> simp
    simp_rw [hcoord]
    exact ciSup_const
  · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos (zero_lt_two.trans_le ha).ne' ha_top
    rw [PiLp.norm_eq_sum ha_pos, ENNReal.toReal_inv, one_div]
    have hcoord (i : Fin 2) : ‖(WithLp.toLp a (![1, 1] : Fin 2 → 𝕜)) i‖ ^ a.toReal = 1 := by
      fin_cases i <;> simp
    simp_rw [hcoord, Fin.sum_univ_two]
    norm_num

end RademacherMaxAndPelczynskiSzarek

/-! ### Exact Latała--Oleszkiewicz Kahane Constants for `0 < s ≤ s' ≤ 2` -/

section LatalaOleszkiewiczRange

/-- **Sharp Latała--Oleszkiewicz Kahane inequality** for `0 < s ≤ 1` and `s ≤ s' ≤ 2`:
`rademacherMomentKhintchine s' y ≤ 2 ^ (1 / s - 1 / s') * rademacherMomentKhintchine s y`. -/
theorem rademacherMoment_le_two_rpow_mul_of_le_one {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s s' : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hss' : s ≤ s') (hs'2 : s' ≤ 2) (y : ι → E) :
    rademacherMomentKhintchine s' y ≤
      (2 : ℝ) ^ (1 / s - 1 / s') * rademacherMomentKhintchine s y := by
  rcases eq_or_lt_of_le hss' with rfl | hs_lt
  · simp
  rcases eq_or_lt_of_le hs'2 with rfl | hs'_lt
  · rw [rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherSecondMoment_le_two_rpow_mul_rademacherMoment hs0 hs1 y
  have hinterp := rademacherMoment_le_rpow_mul_rpow hs0 hs_lt hs'_lt y
  dsimp only at hinterp
  set θ : ℝ := (1 / s' - 1 / 2) / (1 / s - 1 / 2)
  have hden_pos : 0 < 1 / s - 1 / 2 := sub_pos.2 (one_div_lt_one_div_of_lt hs0 (hs_lt.trans hs'_lt))
  have hθ_lt : θ < 1 := (div_lt_one hden_pos).2 (by gcongr)
  have h1mθ_nn : 0 ≤ 1 - θ := sub_nonneg.2 hθ_lt.le
  have hR2 : rademacherMomentKhintchine 2 y ≤
      (2 : ℝ) ^ (1 / s - 1 / 2) * rademacherMomentKhintchine s y := by
    rw [rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherSecondMoment_le_two_rpow_mul_rademacherMoment hs0 hs1 y
  have hR2_pow : rademacherMomentKhintchine 2 y ^ (1 - θ) ≤
      ((2 : ℝ) ^ (1 / s - 1 / 2) * rademacherMomentKhintchine s y) ^ (1 - θ) :=
    Real.rpow_le_rpow (rademacherMoment_nonneg_khintchine _ _) hR2 h1mθ_nn
  have hexp : (1 / s - 1 / 2) * (1 - θ) = 1 / s - 1 / s' := by
    dsimp [θ]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hden_pos.ne']
    ring
  calc rademacherMomentKhintchine s' y
      ≤ rademacherMomentKhintchine s y ^ θ * rademacherMomentKhintchine 2 y ^ (1 - θ) := hinterp
    _ ≤ rademacherMomentKhintchine s y ^ θ *
          ((2 : ℝ) ^ (1 / s - 1 / 2) * rademacherMomentKhintchine s y) ^ (1 - θ) :=
        mul_le_mul_of_nonneg_left hR2_pow
          (Real.rpow_nonneg (rademacherMoment_nonneg_khintchine s y) _)
    _ = ((2 : ℝ) ^ (1 / s - 1 / 2)) ^ (1 - θ) *
          (rademacherMomentKhintchine s y ^ θ * rademacherMomentKhintchine s y ^ (1 - θ)) := by
        rw [Real.mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine s y)]; ring
    _ = (2 : ℝ) ^ (1 / s - 1 / s') * rademacherMomentKhintchine s y := by
        rw [← Real.rpow_mul zero_le_two, hexp,
          ← Real.rpow_add' (rademacherMoment_nonneg_khintchine s y)
            (by rw [add_sub_cancel]; exact one_ne_zero),
          add_sub_cancel, Real.rpow_one]

/-- **Exact evaluation of `kahaneConst s s'` for `0 < s ≤ 1` and `s ≤ s' ≤ 2`**:
`kahaneConst s s' = 2 ^ (1 / s - 1 / s')`. -/
theorem kahaneConst_of_le_one_le_two {s s' : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hss' : s ≤ s') (hs'2 : s' ≤ 2) :
    kahaneConst s s' = (2 : ℝ) ^ (1 / s - 1 / s') := by
  refine le_antisymm ?_ ?_
  · exact kahaneConst_le_of_forall_piLp_top (by positivity)
      fun _ _ y ↦ rademacherMoment_le_two_rpow_mul_of_le_one hs0 hs1 hss' hs'2 y
  · have hs'0 : 0 < s' := hs0.trans_le hss'
    have hbound := rademacherMoment_le_kahaneConst_mul hs0 hs'0 (![1, 1] : Fin 2 → ℝ)
    rw [rademacherMoment_fin_two_ones hs0, rademacherMoment_fin_two_ones hs'0] at hbound
    have hsplit : (2 : ℝ) ^ (1 - 1 / s') = (2 : ℝ) ^ (1 / s - 1 / s') * (2 : ℝ) ^ (1 - 1 / s) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hsplit] at hbound
    exact le_of_mul_le_mul_right hbound (by positivity)

/-- **Exact evaluation of `kahaneConst s 1` for all `0 < s`**:
`kahaneConst s 1 = 2 ^ max (1 / s - 1) 0`. -/
theorem kahaneConst_one_eq_two_rpow_max {s : ℝ} (hs0 : 0 < s) :
    kahaneConst s 1 = (2 : ℝ) ^ max (1 / s - 1) 0 := by
  rcases le_total s 1 with hs1 | hs1
  · have hmax : max (1 / s - 1) 0 = 1 / s - 1 :=
      max_eq_left (sub_nonneg.2 ((one_le_div hs0).2 hs1))
    rw [hmax]
    simpa only [div_one] using kahaneConst_of_le_one_le_two hs0 hs1 hs1 one_le_two
  · have hmax : max (1 / s - 1) 0 = 0 :=
      max_eq_right (sub_nonpos.2 ((div_le_one hs0).2 hs1))
    rw [hmax, Real.rpow_zero]
    exact kahaneConst_eq_one_of_le zero_lt_one hs1

end LatalaOleszkiewiczRange

/-! ### Roots-of-Unity Phase-Shift Invariance and `sec(π / M)` Bilinear Discretization -/

section RootsOfUnityBilinearDiscretization

private def finAddEquiv {M : ℕ} (hM : 0 < M) (r : Fin M) : Fin M ≃ Fin M where
  toFun k := ⟨(k.val + r.val) % M, Nat.mod_lt _ hM⟩
  invFun k := ⟨(k.val + (M - r.val)) % M, Nat.mod_lt _ hM⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le r.isLt.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt])
  right_inv k := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel r.isLt.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt])

private lemma circleExp_finAddEquiv {M : ℕ} (hM : 0 < M) (r k : Fin M) :
    (Circle.exp (2 * Real.pi * (k : ℝ) / M) : ℂ) *
        (Circle.exp (2 * Real.pi * (r : ℝ) / M) : ℂ) =
      (Circle.exp (2 * Real.pi * ((finAddEquiv hM r k : Fin M) : ℝ) / M) : ℂ) := by
  rw [← Circle.coe_mul, ← Circle.exp_add]
  congr 1
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  by_cases hlt : k.val + r.val < M
  · have hval : (finAddEquiv hM r k : ℕ) = k.val + r.val := Nat.mod_eq_of_lt hlt
    congr 1; rw [hval, Nat.cast_add]; ring
  · have hge : M ≤ k.val + r.val := le_of_not_gt hlt
    have hval : (finAddEquiv hM r k : ℕ) = k.val + r.val - M := by
      change (k.val + r.val) % M = k.val + r.val - M
      calc (k.val + r.val) % M = (M + (k.val + r.val - M)) % M := by rw [Nat.add_sub_of_le hge]
        _ = (k.val + r.val - M) % M := Nat.add_mod_left _ _
        _ = k.val + r.val - M := Nat.mod_eq_of_lt (by omega)
    have harg : 2 * Real.pi * (k : ℝ) / M + 2 * Real.pi * (r : ℝ) / M =
        2 * Real.pi * ((finAddEquiv hM r k : ℕ) : ℝ) / M + 2 * Real.pi := by
      rw [hval, Nat.cast_sub hge, Nat.cast_add]; field_simp [hM_ne]; ring
    rw [harg, Circle.exp_add_two_pi]

/-- Coordinatewise `M`-th roots-of-unity phase shifts leave `steinhausDiscreteAvg M` invariant. -/
theorem steinhausDiscreteAvg_mul_circleExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} (hM : 0 < M) (a : ι → ℂ) (w : ι → Fin M) :
    steinhausDiscreteAvg M (fun i ↦ (Circle.exp (2 * Real.pi * (w i : ℝ) / M) : ℂ) * a i) =
      steinhausDiscreteAvg M a := by
  rw [steinhausDiscreteAvg_def, steinhausDiscreteAvg_def,
    ite_eq_right_iff.2 (fun h ↦ absurd h hM.ne'),
    ite_eq_right_iff.2 (fun h ↦ absurd h hM.ne')]
  let eqv : (ι → Fin M) ≃ (ι → Fin M) := Equiv.piCongrRight fun i ↦ finAddEquiv hM (w i)
  refine Fintype.expect_equiv eqv _ _ fun k ↦ ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, ← mul_assoc, eqv, Equiv.piCongrRight_apply, Pi.map_apply]
  rw [circleExp_finAddEquiv hM (w i) (k i)]

private lemma sum_circleExp_rootsOfUnity_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    ∑ j : Fin M, (Circle.exp (2 * Real.pi * (j : ℝ) / M) : ℂ) = 0 := by
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
  set ζ : ℂ := Complex.exp (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hre1 : ζ.re = 1 := by rw [h1]; rfl
    have hre2 : ζ.re = Real.cos (2 * Real.pi / M) := Complex.exp_ofReal_mul_I_re _
    have hpos : 0 < 2 * Real.pi / M := div_pos Real.two_pi_pos hM_real
    have hle : 2 * Real.pi / M ≤ Real.pi := by
      rw [div_le_iff₀ hM_real]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith [Real.pi_pos]
    linarith [Real.strictAntiOn_cos (Set.left_mem_Icc.2 Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos,
      Real.cos_zero]
  have hpow : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
    have hexp : (M : ℂ) * (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by push_cast; field_simp [hM_ne]
    rw [hexp, Complex.exp_two_pi_mul_I]
  have hsum_zero : ∑ j ∈ range M, ζ ^ j = 0 :=
    (mul_eq_zero.1 (by simpa [hpow] using geom_sum_mul ζ M)).resolve_right (sub_ne_zero.2 hζ_ne)
  have hterm (j : ℕ) : (Circle.exp (2 * Real.pi * (j : ℝ) / M) : ℂ) = ζ ^ j := by
    rw [Circle.coe_exp]; dsimp [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j), hsum_zero]

private lemma cos_pi_div_mul_mem_convexHull_rootsOfUnity {M : ℕ} (hM : 3 ≤ M) {u : ℂ}
    (hu : ‖u‖ ≤ 1) :
    ((Real.cos (Real.pi / M) : ℝ) : ℂ) * u ∈
      convexHull ℝ (Set.range fun t : Fin M ↦ (Circle.exp (2 * Real.pi * (t : ℝ) / M) : ℂ)) := by
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  let S : Set ℂ := Set.range fun t : Fin M ↦ (Circle.exp (2 * Real.pi * (t : ℝ) / M) : ℂ)
  have hzero : (0 : ℂ) ∈ convexHull ℝ S := by
    have hsum0 : ∑ j : Fin M, (M : ℝ)⁻¹ •
        (Circle.exp (2 * Real.pi * (j : ℝ) / M) : ℂ) = 0 := by
      rw [← smul_sum, sum_circleExp_rootsOfUnity_eq_zero (by omega), smul_zero]
    refine mem_convexHull_of_exists_fintype (fun _ : Fin M ↦ (M : ℝ)⁻¹)
      (fun j ↦ (Circle.exp (2 * Real.pi * (j : ℝ) / M) : ℂ)) (fun _ ↦ by positivity) ?_
      (fun j ↦ ⟨j, rfl⟩) hsum0
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hM_real.ne']
  have hsector : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 2 * Real.pi / M →
      ((Real.cos (Real.pi / M) : ℝ) : ℂ) * (Circle.exp θ : ℂ) ∈ convexHull ℝ S := by
    intro θ hθ0 hθ_le
    set α : ℝ := Real.pi / M
    have hα_pos : 0 < α := div_pos Real.pi_pos hM_real
    have hα_le : α ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM3
    have hα_lt_half : α < Real.pi / 2 := hα_le.trans_lt (by linarith [Real.pi_pos])
    have h2α_pos : 0 < 2 * α := by linarith
    have h2α_lt_pi : 2 * α < Real.pi := by linarith [Real.pi_pos]
    have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt_half⟩
    have hsin2α_pos : 0 < Real.sin (2 * α) := Real.sin_pos_of_pos_of_lt_pi h2α_pos h2α_lt_pi
    have hθ_le_2α : θ ≤ 2 * α := by simpa [α, mul_div_assoc] using hθ_le
    set c₁ : ℝ := Real.sin (2 * α - θ) * Real.cos α / Real.sin (2 * α)
    set c₂ : ℝ := Real.sin θ * Real.cos α / Real.sin (2 * α)
    have hc₁_nn : 0 ≤ c₁ := div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith)) hcosα_pos.le) hsin2α_pos.le
    have hc₂_nn : 0 ≤ c₂ := div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      (hθ_le_2α.trans h2α_lt_pi.le)) hcosα_pos.le) hsin2α_pos.le
    have hc₁₂_eq : c₁ + c₂ = Real.cos (θ - α) := by
      have hsin_add : Real.sin (2 * α - θ) + Real.sin θ = 2 * Real.sin α * Real.cos (θ - α) := by
        have ha : Real.sin (α + (α - θ)) =
            Real.sin α * Real.cos (α - θ) + Real.cos α * Real.sin (α - θ) := Real.sin_add _ _
        have hb : Real.sin (α - (α - θ)) =
            Real.sin α * Real.cos (α - θ) - Real.cos α * Real.sin (α - θ) := Real.sin_sub _ _
        calc Real.sin (2 * α - θ) + Real.sin θ
            = Real.sin (α + (α - θ)) + Real.sin (α - (α - θ)) := by congr 2 <;> ring
          _ = 2 * Real.sin α * Real.cos (α - θ) := by rw [ha, hb]; ring
          _ = 2 * Real.sin α * Real.cos (θ - α) := by
              rw [← Real.cos_neg (θ - α)]; congr 2; ring
      have hsinα_ne : Real.sin α ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hα_pos (hα_lt_half.trans (by linarith [Real.pi_pos]))).ne'
      dsimp [c₁, c₂]
      rw [← add_div, ← add_mul, hsin_add, Real.sin_two_mul α]
      field_simp [hsinα_ne, hcosα_pos.ne']
    have hc₃_nn : 0 ≤ 1 - c₁ - c₂ := by
      rw [sub_sub, hc₁₂_eq, sub_nonneg]; exact Real.cos_le_one _
    have h0_mem : (1 : ℂ) ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨⟨0, hM_pos⟩, by simp⟩
    have h1_mem : (Circle.exp (2 * α) : ℂ) ∈ convexHull ℝ S := by
      refine subset_convexHull ℝ S ⟨⟨1, by omega⟩, ?_⟩
      dsimp [α]; congr 2; simp; ring
    have hcomb : c₁ • (1 : ℂ) + c₂ • (Circle.exp (2 * α) : ℂ) + (1 - c₁ - c₂) • (0 : ℂ) =
        ((Real.cos α : ℝ) : ℂ) * (Circle.exp θ : ℂ) := by
      rw [smul_zero, add_zero, Complex.real_smul, Complex.real_smul, mul_one,
        Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
          zero_mul, sub_zero, mul_zero, add_zero, Complex.sin_ofReal_im]
        dsimp [c₁, c₂]; rw [Real.sin_sub]; field_simp [hsin2α_pos.ne']; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, zero_mul, mul_one, add_zero,
          Complex.sin_ofReal_im, Complex.cos_ofReal_im, mul_zero]
        dsimp [c₁, c₂]; field_simp [hsin2α_pos.ne']; ring
    let w : Fin 3 → ℝ := ![c₁, c₂, 1 - c₁ - c₂]
    let pts : Fin 3 → ℂ := ![1, (Circle.exp (2 * α) : ℂ), 0]
    have hsum_eq : ∑ i : Fin 3, w i • pts i =
        ((Real.cos α : ℝ) : ℂ) * (Circle.exp θ : ℂ) := by
      rw [Fin.sum_univ_three]; exact hcomb
    rw [← hsum_eq]
    refine (convex_convexHull ℝ S).sum_mem (fun i _ ↦ by fin_cases i <;> assumption)
      (by rw [Fin.sum_univ_three]; dsimp [w]; ring) fun i _ ↦ ?_
    fin_cases i
    · exact h0_mem
    · exact h1_mem
    · exact hzero
  have hcircle : ∀ z : Circle,
      ((Real.cos (Real.pi / M) : ℝ) : ℂ) * (z : ℂ) ∈ convexHull ℝ S := by
    intro z
    obtain ⟨φ, hφ0, hφ2pi, hφ_eq⟩ :
        ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ Circle.exp φ = z := by
      by_cases harg : 0 ≤ z.val.arg
      · exact ⟨z.val.arg, harg, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos]),
          Circle.exp_arg z⟩
      · exact ⟨z.val.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z.val],
          by linarith, by rw [Circle.exp_add_two_pi, Circle.exp_arg]⟩
    set m : ℝ := M * φ / (2 * Real.pi)
    have hm_nn : 0 ≤ m := by positivity
    have hm_lt : m < M := by
      dsimp [m]; rw [div_lt_iff₀ Real.two_pi_pos]; nlinarith [hφ2pi, hM_real]
    set k : ℕ := Nat.floor m
    have hk_lt : k < M := by exact_mod_cast (Nat.floor_le hm_nn).trans_lt hm_lt
    let k₀ : Fin M := ⟨k, hk_lt⟩
    set θ : ℝ := φ - 2 * Real.pi * (k : ℝ) / M
    have hθ0 : 0 ≤ θ := by
      have hk_le := (le_div_iff₀ Real.two_pi_pos).1 (Nat.floor_le hm_nn)
      have h2 : 2 * Real.pi * (k : ℝ) / M ≤ φ := by rw [div_le_iff₀ hM_real]; linarith
      linarith
    have hθ_le : θ ≤ 2 * Real.pi / M := by
      have hlt := (div_lt_iff₀ Real.two_pi_pos).1 (Nat.lt_floor_add_one m)
      have h2 : φ < 2 * Real.pi * ((k : ℝ) + 1) / M := by rw [lt_div_iff₀ hM_real]; linarith
      have h3 : 2 * Real.pi * ((k : ℝ) + 1) / M =
          2 * Real.pi * (k : ℝ) / M + 2 * Real.pi / M := by ring
      linarith
    have hmem_θ := hsector hθ0 hθ_le
    let ζk : ℂ := (Circle.exp (2 * Real.pi * (k₀ : ℝ) / M) : ℂ)
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun x ↦ ζk * x
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }
    have himage_sub : L '' S ⊆ S := by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨finAddEquiv hM_pos k₀ t, ?_⟩
      change (Circle.exp (2 * Real.pi * ((finAddEquiv hM_pos k₀ t : Fin M) : ℝ) / M) : ℂ) =
        ζk * (Circle.exp (2 * Real.pi * (t : ℝ) / M) : ℂ)
      rw [mul_comm ζk, ← circleExp_finAddEquiv hM_pos k₀ t]
    have hz_eq : ((Real.cos (Real.pi / M) : ℝ) : ℂ) * (z : ℂ) =
        L (((Real.cos (Real.pi / M) : ℝ) : ℂ) * (Circle.exp θ : ℂ)) := by
      have hsplit_c : z = Circle.exp (2 * Real.pi * (k₀ : ℝ) / M) * Circle.exp θ := by
        rw [← hφ_eq, ← Circle.exp_add]
        congr 1; dsimp [k₀, θ]; ring
      have hsplit : (z : ℂ) = ζk * (Circle.exp θ : ℂ) := by
        simpa [ζk, Circle.coe_mul] using congrArg ((↑) : Circle → ℂ) hsplit_c
      rw [hsplit]
      change _ = ζk * _
      ring
    rw [hz_eq]
    have hL_mem : L (((Real.cos (Real.pi / M) : ℝ) : ℂ) * (Circle.exp θ : ℂ)) ∈
        L '' convexHull ℝ S := Set.mem_image_of_mem L hmem_θ
    rw [L.image_convexHull S] at hL_mem
    exact convexHull_mono himage_sub hL_mem
  by_cases hu0 : u = 0
  · rw [hu0, mul_zero]; exact hzero
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    let v : Circle := ⟨u / (‖u‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hu_pos.ne'])⟩
    have hv_mem := hcircle v
    have hnv_mem := hcircle (-v)
    let a : ℝ := (1 + ‖u‖) / 2
    let b : ℝ := (1 - ‖u‖) / 2
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hcomb : a • (((Real.cos (Real.pi / M) : ℝ) : ℂ) * (v : ℂ)) +
        b • (((Real.cos (Real.pi / M) : ℝ) : ℂ) * ((-v : Circle) : ℂ)) =
        ((Real.cos (Real.pi / M) : ℝ) : ℂ) * u := by
      have hnv : ((-v : Circle) : ℂ) = -(v : ℂ) := rfl
      have hvu : ((‖u‖ : ℝ) : ℂ) * (v : ℂ) = u := by
        change ((‖u‖ : ℝ) : ℂ) * (u / (‖u‖ : ℂ)) = u
        exact mul_div_cancel₀ u (Complex.ofReal_ne_zero.2 hu_pos.ne')
      have hsub_ab : (a : ℂ) - (b : ℂ) = (‖u‖ : ℂ) := by
        rw [← Complex.ofReal_sub]; congr 1; dsimp [a, b]; ring
      rw [hnv, Complex.real_smul, Complex.real_smul]
      calc (a : ℂ) * (((Real.cos (Real.pi / M) : ℝ) : ℂ) * (v : ℂ)) +
            (b : ℂ) * (((Real.cos (Real.pi / M) : ℝ) : ℂ) * -(v : ℂ))
          = ((Real.cos (Real.pi / M) : ℝ) : ℂ) * (((a : ℂ) - (b : ℂ)) * (v : ℂ)) := by ring
        _ = ((Real.cos (Real.pi / M) : ℝ) : ℂ) * u := by rw [hsub_ab, hvu]
    rw [← hcomb]
    exact (convex_convexHull ℝ S) hv_mem hnv_mem ha0 hb0 hab

/-- **Carl--Núñez--Pellegrino--Rodríguez `sec(π / M)` bilinear discretization bound** (`3 ≤ M`):
a complex bilinear form `A` bounded by `B` on the unit polydisc in the first variable and on
`M`-th roots of unity in the second variable satisfies `‖A z w‖ ≤ (cos (π / M))⁻¹ * B` on the
full unit polydiscs. -/
theorem abs_bilin_le_sec_pi_div_mul_rootsOfUnity {n₁ n₂ M : ℕ} (hM : 3 ≤ M)
    (A : (Fin n₁ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ) →ₗ[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hAM : ∀ (z : Fin n₁ → ℂ) (t : Fin n₂ → Fin M), (∀ k, ‖z k‖ ≤ 1) →
      ‖A z (fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ))‖ ≤ B)
    (z : Fin n₁ → ℂ) (w : Fin n₂ → ℂ) (hz : ∀ k, ‖z k‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖A z w‖ ≤ (Real.cos (Real.pi / M))⁻¹ * B := by
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hpiM_lt : Real.pi / M < Real.pi / 2 :=
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hM3).trans_lt
      (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / M) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hM_real, Real.pi_pos], hpiM_lt⟩
  by_cases hAzw : A z w = 0
  · rw [hAzw, norm_zero]
    exact mul_nonneg (inv_nonneg.2 hcos_pos.le) hB
  let S : Set ℂ := Set.range fun t : Fin M ↦ (Circle.exp (2 * Real.pi * (t : ℝ) / M) : ℂ)
  let Sn : Set (Fin n₂ → ℂ) := Set.univ.pi fun _ : Fin n₂ ↦ S
  have hw_mem : (fun j : Fin n₂ ↦ ((Real.cos (Real.pi / M) : ℝ) : ℂ) * w j) ∈
      convexHull ℝ Sn :=
    mem_convexHull_pi fun j _ ↦ cos_pi_div_mul_mem_convexHull_rootsOfUnity hM (hw j)
  let T : (Fin n₂ → ℂ) →ₗ[ℝ] ℂ := (A z).restrictScalars ℝ
  have hSn_sub : Sn ⊆ T ⁻¹' Metric.closedBall (0 : ℂ) B := by
    intro v hv
    have hv' : ∀ j : Fin n₂, ∃ t : Fin M,
        (Circle.exp (2 * Real.pi * (t : ℝ) / M) : ℂ) = v j := fun j ↦ hv j (Set.mem_univ j)
    choose t ht using hv'
    have hveq : v = fun j ↦ (Circle.exp (2 * Real.pi * (t j : ℝ) / M) : ℂ) :=
      funext fun j ↦ (ht j).symm
    simpa [T, Metric.mem_closedBall, dist_zero_right, hveq] using hAM z t hz
  have hconv : Convex ℝ (T ⁻¹' Metric.closedBall (0 : ℂ) B) :=
    (convex_closedBall (0 : ℂ) B).linear_preimage T
  have hhull_sub : convexHull ℝ Sn ⊆ T ⁻¹' Metric.closedBall (0 : ℂ) B :=
    convexHull_min hSn_sub hconv
  have hbound := hhull_sub hw_mem
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, T,
    LinearMap.coe_restrictScalars] at hbound
  have hsmul : (fun j : Fin n₂ ↦ ((Real.cos (Real.pi / M) : ℝ) : ℂ) * w j) =
      ((Real.cos (Real.pi / M) : ℝ) : ℂ) • w := rfl
  rw [hsmul, map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcos_pos.le]
    at hbound
  exact (le_inv_mul_iff₀ hcos_pos).2 hbound

end RootsOfUnityBilinearDiscretization

end BanachLocalTheory
