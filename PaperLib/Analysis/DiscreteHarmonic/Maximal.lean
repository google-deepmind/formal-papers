module

public import PaperLib.Analysis.DiscreteHarmonic.Morrey
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Discrete Hardy–Littlewood Maximal Operators on `ℤ^d` and `ℤ`

The centered discrete Hardy–Littlewood maximal operators on `ℤ^d` and `ℤ` over symmetric discrete
cubes `S_{m,N} ⊂ ℤ^d` and symmetric discrete intervals `S_{m,N} ⊂ ℤ`, together with the finite
discrete Vitali 3-covering lemma, the weak-type `(1, 1)` inequality, strong-type `(p, p)`
boundedness on `ℓ^p(ℤ^d)` and `ℓ^p(ℤ)` via Marcinkiewicz interpolation, and Gunawan–Schwanke
boundedness on unweighted discrete Morrey spaces `l^p_q(ℤ^d)` and `l^p_q(ℤ)` for `1 < p ≤ q`.

## Main declarations

* `MeasureTheory.discreteCubeMaximalENorm`, `MeasureTheory.discreteCubeMaximal`: the `ℝ≥0∞`-valued
  and real-valued discrete Hardy–Littlewood maximal operators on `ℤ^d`, with nonnegativity, zero
  and constant evaluations, pointwise lower bounds (`MeasureTheory.abs_le_discreteCubeMaximal`),
  sublinearity (`MeasureTheory.discreteCubeMaximalENorm_add_le`), absolute homogeneity
  (`MeasureTheory.discreteCubeMaximalENorm_smul`), monotonicity in `|x|`, `ℓ^∞` bound
  (`MeasureTheory.discreteCubeMaximalENorm_le_of_bdd`), and Morrey finiteness
  (`MeasureTheory.discreteCubeMaximalENorm_lt_top_of_memMorrey`).
* `MeasureTheory.discreteMaximalENorm`, `MeasureTheory.discreteMaximal`: the 1D discrete
  Hardy–Littlewood maximal operators on `ℤ` and their exact `d = 1` cube identification
  (`MeasureTheory.discreteMaximalENorm_eq_cube`, `MeasureTheory.discreteMaximal_eq_cube`).
* `MeasureTheory.exists_discreteSymmCube_vitali`: the finite discrete Vitali 3-covering lemma for
  symmetric cubes in `ℤ^d`.
* `MeasureTheory.discreteCubeMaximal_weak_one_one`, `MeasureTheory.discreteMaximal_weak_one_one`:
  weak-type `(1, 1)` inequalities on `ℤ^d` and `ℤ` with constants `3^d` and `3`.
* `MeasureTheory.discreteCubeMaximal_lp_bound`, `MeasureTheory.discreteMaximal_lp_bound`:
  strong-type `(p, p)` boundedness on `ℓ^p(ℤ^d)` and `ℓ^p(ℤ)` for `1 < p`, proved via
  `TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`.
* `MeasureTheory.discreteCubeMaximal_morrey_bound`, `MeasureTheory.discreteMaximal_morrey_bound`:
  Gunawan–Schwanke boundedness of the discrete Hardy–Littlewood maximal operator on `l^p_q(ℤ^d)`
  and `l^p_q(ℤ)` for `1 < p ≤ q`.

## References

* Sri Sakti Swarup Anupindi, A. Michael Alphonse, *Maximal Ergodic Theorem On Weighted
  $L^p_w(X)$ spaces*, arXiv:2303.00464 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Discrete Hardy–Littlewood Maximal Operators on `ℤ^d` and `ℤ` -/

/-- The `ℝ≥0∞`-valued discrete Hardy–Littlewood maximal operator on `ℤ^d`:
`M x(m) = sup_{N ∈ ℕ} |S_{m,N}|⁻¹ ∑_{k ∈ S_{m,N}} |x(k)|`. -/
noncomputable def discreteCubeMaximalENorm {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal ((∑ k ∈ discreteSymmCube m N, |x k|) / ((discreteSymmCube m N).card : ℝ))

theorem discreteCubeMaximalENorm_def {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm x m =
      ⨆ N : ℕ, ENNReal.ofReal
        ((∑ k ∈ discreteSymmCube m N, |x k|) / ((discreteSymmCube m N).card : ℝ)) := rfl

/-- The real-valued discrete Hardy–Littlewood maximal operator on `ℤ^d`, given by
`(discreteCubeMaximalENorm x m).toReal`. -/
noncomputable def discreteCubeMaximal {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) : ℝ :=
  (discreteCubeMaximalENorm x m).toReal

theorem discreteCubeMaximal_def {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    discreteCubeMaximal x m = (discreteCubeMaximalENorm x m).toReal := rfl

/-- The `ℝ≥0∞`-valued 1D discrete Hardy–Littlewood maximal operator on `ℤ`:
`M x(m) = sup_{N ∈ ℕ} |S_{m,N}|⁻¹ ∑_{k ∈ S_{m,N}} |x(k)|`. -/
noncomputable def discreteMaximalENorm (x : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal
    ((∑ k ∈ discreteSymmInterval m N, |x k|) / ((discreteSymmInterval m N).card : ℝ))

theorem discreteMaximalENorm_def (x : ℤ → ℝ) (m : ℤ) :
    discreteMaximalENorm x m =
      ⨆ N : ℕ, ENNReal.ofReal
        ((∑ k ∈ discreteSymmInterval m N, |x k|) / ((discreteSymmInterval m N).card : ℝ)) := rfl

/-- The real-valued 1D discrete Hardy–Littlewood maximal operator on `ℤ`, given by
`(discreteMaximalENorm x m).toReal`. -/
noncomputable def discreteMaximal (x : ℤ → ℝ) (m : ℤ) : ℝ := (discreteMaximalENorm x m).toReal

theorem discreteMaximal_def (x : ℤ → ℝ) (m : ℤ) :
    discreteMaximal x m = (discreteMaximalENorm x m).toReal := rfl

private lemma cubeCard_pos {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    (0 : ℝ) < ((discreteSymmCube m N).card : ℝ) := by
  exact_mod_cast (discreteSymmCube_nonempty m N).card_pos

private lemma one_le_cubeCard {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    (1 : ℝ) ≤ ((discreteSymmCube m N).card : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty m N).card_pos

private lemma cubeAvg_nonneg {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) (N : ℕ) :
    0 ≤ (∑ k ∈ discreteSymmCube m N, |x k|) / ((discreteSymmCube m N).card : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Exact identification of the 1D discrete maximal extended operator with the `d = 1` cube
operator. -/
theorem discreteMaximalENorm_eq_cube (x : ℤ → ℝ) (m : ℤ) :
    discreteMaximalENorm x m =
      discreteCubeMaximalENorm (d := 1) (fun k ↦ x (k 0)) (fun _ ↦ m) := by
  rw [discreteMaximalENorm_def, discreteCubeMaximalENorm_def]
  refine iSup_congr fun N ↦ ?_
  rw [card_discreteSymmInterval, card_discreteSymmCube, pow_one,
    ← map_discreteSymmCube_fin_one m N, Finset.sum_map]
  rfl

/-- Exact identification of the 1D discrete maximal operator with the `d = 1` cube operator. -/
theorem discreteMaximal_eq_cube (x : ℤ → ℝ) (m : ℤ) :
    discreteMaximal x m = discreteCubeMaximal (d := 1) (fun k ↦ x (k 0)) (fun _ ↦ m) := by
  rw [discreteMaximal_def, discreteMaximalENorm_eq_cube, discreteCubeMaximal_def]

theorem discreteCubeMaximal_nonneg {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    0 ≤ discreteCubeMaximal x m := ENNReal.toReal_nonneg

theorem discreteMaximal_nonneg (x : ℤ → ℝ) (m : ℤ) : 0 ≤ discreteMaximal x m :=
  ENNReal.toReal_nonneg

/-- Every cube average is bounded above by `discreteCubeMaximalENorm`. -/
theorem ofReal_cubeAvg_le_discreteCubeMaximalENorm {d : ℕ} (x : (Fin d → ℤ) → ℝ)
    (m : Fin d → ℤ) (N : ℕ) :
    ENNReal.ofReal ((∑ k ∈ discreteSymmCube m N, |x k|) / ((discreteSymmCube m N).card : ℝ)) ≤
      discreteCubeMaximalENorm x m :=
  le_iSup (f := fun N : ℕ ↦
    ENNReal.ofReal ((∑ k ∈ discreteSymmCube m N, |x k|) / ((discreteSymmCube m N).card : ℝ))) N

@[simp] theorem discreteCubeMaximalENorm_zero {d : ℕ} (m : Fin d → ℤ) :
    discreteCubeMaximalENorm (d := d) 0 m = 0 := by
  rw [discreteCubeMaximalENorm_def]; exact le_antisymm (iSup_le fun _ ↦ by simp) bot_le

@[simp] theorem discreteCubeMaximal_zero {d : ℕ} (m : Fin d → ℤ) :
    discreteCubeMaximal (d := d) 0 m = 0 := by
  rw [discreteCubeMaximal_def, discreteCubeMaximalENorm_zero, ENNReal.toReal_zero]

@[simp] theorem discreteMaximalENorm_zero (m : ℤ) : discreteMaximalENorm 0 m = 0 := by
  rw [discreteMaximalENorm_eq_cube]; exact discreteCubeMaximalENorm_zero (fun _ ↦ m)

@[simp] theorem discreteMaximal_zero (m : ℤ) : discreteMaximal 0 m = 0 := by
  rw [discreteMaximal_def, discreteMaximalENorm_zero, ENNReal.toReal_zero]

/-- Pointwise extended lower bound: `|x(m)| ≤ M x(m)` in `ℝ≥0∞`. -/
theorem ofReal_abs_le_discreteCubeMaximalENorm {d : ℕ} (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    ENNReal.ofReal |x m| ≤ discreteCubeMaximalENorm x m := by
  have h := ofReal_cubeAvg_le_discreteCubeMaximalENorm x m 0
  rwa [discreteSymmCube_zero, Finset.card_singleton, Nat.cast_one, Finset.sum_singleton,
    div_one] at h

/-- Pointwise lower bound: `|x(m)| ≤ M x(m)` whenever `discreteCubeMaximalENorm x m < ⊤`. -/
theorem abs_le_discreteCubeMaximal {d : ℕ} {x : (Fin d → ℤ) → ℝ} {m : Fin d → ℤ}
    (hx : discreteCubeMaximalENorm x m < ⊤) : |x m| ≤ discreteCubeMaximal x m := by
  have h := ENNReal.toReal_mono hx.ne (ofReal_abs_le_discreteCubeMaximalENorm x m)
  rwa [ENNReal.toReal_ofReal (abs_nonneg (x m))] at h

/-- Pointwise 1D extended lower bound: `|x(m)| ≤ M x(m)` in `ℝ≥0∞`. -/
theorem ofReal_abs_le_discreteMaximalENorm (x : ℤ → ℝ) (m : ℤ) :
    ENNReal.ofReal |x m| ≤ discreteMaximalENorm x m := by
  rw [discreteMaximalENorm_eq_cube]
  exact ofReal_abs_le_discreteCubeMaximalENorm (fun k ↦ x (k 0)) (fun _ ↦ m)

/-- Pointwise 1D lower bound: `|x(m)| ≤ M x(m)` whenever `discreteMaximalENorm x m < ⊤`. -/
theorem abs_le_discreteMaximal {x : ℤ → ℝ} {m : ℤ} (hx : discreteMaximalENorm x m < ⊤) :
    |x m| ≤ discreteMaximal x m := by
  rw [discreteMaximal_eq_cube]; rw [discreteMaximalENorm_eq_cube] at hx
  exact abs_le_discreteCubeMaximal hx

/-- Subadditivity of `discreteCubeMaximalENorm`. -/
theorem discreteCubeMaximalENorm_add_le {d : ℕ} (x y : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm (x + y) m ≤
      discreteCubeMaximalENorm x m + discreteCubeMaximalENorm y m := by
  refine iSup_le fun N ↦ ?_
  set S := discreteSymmCube m N
  have hdiv :
      (∑ k ∈ S, |(x + y) k|) / (S.card : ℝ) ≤
        (∑ k ∈ S, |x k|) / (S.card : ℝ) + (∑ k ∈ S, |y k|) / (S.card : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ abs_add_le (x k) (y k)) (Nat.cast_nonneg _)
  calc
    ENNReal.ofReal ((∑ k ∈ S, |(x + y) k|) / (S.card : ℝ))
      ≤ ENNReal.ofReal ((∑ k ∈ S, |x k|) / (S.card : ℝ) + (∑ k ∈ S, |y k|) / (S.card : ℝ)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal ((∑ k ∈ S, |x k|) / (S.card : ℝ)) +
          ENNReal.ofReal ((∑ k ∈ S, |y k|) / (S.card : ℝ)) :=
      ENNReal.ofReal_add (cubeAvg_nonneg x m N) (cubeAvg_nonneg y m N)
    _ ≤ discreteCubeMaximalENorm x m + discreteCubeMaximalENorm y m :=
      add_le_add (ofReal_cubeAvg_le_discreteCubeMaximalENorm x m N)
        (ofReal_cubeAvg_le_discreteCubeMaximalENorm y m N)

/-- Subadditivity of `discreteMaximalENorm`. -/
theorem discreteMaximalENorm_add_le (x y : ℤ → ℝ) (m : ℤ) :
    discreteMaximalENorm (x + y) m ≤ discreteMaximalENorm x m + discreteMaximalENorm y m := by
  rw [discreteMaximalENorm_eq_cube, discreteMaximalENorm_eq_cube, discreteMaximalENorm_eq_cube]
  exact discreteCubeMaximalENorm_add_le (fun k ↦ x (k 0)) (fun k ↦ y (k 0)) (fun _ ↦ m)

/-- Absolute homogeneity of `discreteCubeMaximalENorm`. -/
theorem discreteCubeMaximalENorm_smul {d : ℕ} (c : ℝ) (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm (c • x) m = ENNReal.ofReal |c| * discreteCubeMaximalENorm x m := by
  rw [discreteCubeMaximalENorm_def, discreteCubeMaximalENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun N ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c)]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Absolute homogeneity of `discreteMaximalENorm`. -/
theorem discreteMaximalENorm_smul (c : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    discreteMaximalENorm (c • x) m = ENNReal.ofReal |c| * discreteMaximalENorm x m := by
  rw [discreteMaximalENorm_eq_cube, discreteMaximalENorm_eq_cube]
  exact discreteCubeMaximalENorm_smul c (fun k ↦ x (k 0)) (fun _ ↦ m)

/-- Monotonicity of `discreteCubeMaximalENorm` under pointwise domination in absolute value. -/
theorem discreteCubeMaximalENorm_mono_abs {d : ℕ} {x y : (Fin d → ℤ) → ℝ}
    (hxy : ∀ k, |x k| ≤ |y k|) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm x m ≤ discreteCubeMaximalENorm y m := by
  refine iSup_le fun N ↦ le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_cubeAvg_le_discreteCubeMaximalENorm y m N)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hxy k) (Nat.cast_nonneg _)

/-- Monotonicity of `discreteMaximalENorm` under pointwise domination in absolute value. -/
theorem discreteMaximalENorm_mono_abs {x y : ℤ → ℝ} (hxy : ∀ k, |x k| ≤ |y k|) (m : ℤ) :
    discreteMaximalENorm x m ≤ discreteMaximalENorm y m := by
  rw [discreteMaximalENorm_eq_cube, discreteMaximalENorm_eq_cube]
  exact discreteCubeMaximalENorm_mono_abs (fun k ↦ hxy (k 0)) (fun _ ↦ m)

/-- `ℓ^∞` bound for `discreteCubeMaximalENorm`: if `|x(k)| ≤ M` for all `k`, then
`discreteCubeMaximalENorm x m ≤ ENNReal.ofReal M`. -/
theorem discreteCubeMaximalENorm_le_of_bdd {d : ℕ} {x : (Fin d → ℤ) → ℝ} {M : ℝ}
    (hx : ∀ k, |x k| ≤ M) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm x m ≤ ENNReal.ofReal M := by
  refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (cubeCard_pos m N)]
  calc
    ∑ k ∈ discreteSymmCube m N, |x k| ≤ ∑ _k ∈ discreteSymmCube m N, M :=
      Finset.sum_le_sum fun k _ ↦ hx k
    _ = M * ((discreteSymmCube m N).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `ℓ^∞` bound for `discreteMaximalENorm`. -/
theorem discreteMaximalENorm_le_of_bdd {x : ℤ → ℝ} {M : ℝ} (hx : ∀ k, |x k| ≤ M) (m : ℤ) :
    discreteMaximalENorm x m ≤ ENNReal.ofReal M := by
  rw [discreteMaximalENorm_eq_cube]
  exact discreteCubeMaximalENorm_le_of_bdd (fun k ↦ hx (k 0)) (fun _ ↦ m)

/-- Exact evaluation of `discreteCubeMaximalENorm` on constant sequences. -/
theorem discreteCubeMaximalENorm_const {d : ℕ} (c : ℝ) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm (fun _ ↦ c) m = ENNReal.ofReal |c| :=
  le_antisymm (discreteCubeMaximalENorm_le_of_bdd (fun _ ↦ le_rfl) m)
    (ofReal_abs_le_discreteCubeMaximalENorm (fun _ ↦ c) m)

/-- Comparison with the discrete Morrey extended norm: for `1 ≤ p` and `0 < q`,
`discreteCubeMaximalENorm x m ≤ discreteCubeMorreyENorm p q x`. -/
theorem discreteCubeMaximalENorm_le_discreteCubeMorreyENorm {d : ℕ} {p q : ℝ} (hp : 1 ≤ p)
    (hq : 0 < q) (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm x m ≤ discreteCubeMorreyENorm p q x := by
  refine (iSup_le fun N ↦ ?_).trans (discreteCubeMorreyENorm_le_of_le_left zero_lt_one hp q x)
  set S := discreteSymmCube m N
  have hsum_nonneg : 0 ≤ ∑ k ∈ S, |x k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpow : (S.card : ℝ) ^ (-1 : ℝ) ≤ (S.card : ℝ) ^ (1 / q - 1) := by
    refine Real.rpow_le_rpow_of_exponent_le (one_le_cubeCard m N) ?_
    have hq0 : 0 ≤ 1 / q := one_div_nonneg.mpr hq.le
    linarith
  have hle :
      (∑ k ∈ S, |x k|) / (S.card : ℝ) ≤
        (S.card : ℝ) ^ (1 / q - 1 / (1 : ℝ)) * (∑ k ∈ S, |x k| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
    simp only [Real.rpow_one, div_one]
    rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right hpow hsum_nonneg
  exact (ENNReal.ofReal_le_ofReal hle).trans (ofReal_cube_le_discreteCubeMorreyENorm 1 q x m N)

/-- Morrey finiteness: for `1 ≤ p`, `0 < q`, and `x ∈ l^p_q(ℤ^d)`,
`discreteCubeMaximalENorm x m < ⊤`. -/
theorem discreteCubeMaximalENorm_lt_top_of_memMorrey {d : ℕ} {p q : ℝ} (hp : 1 ≤ p)
    (hq : 0 < q) {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) :
    discreteCubeMaximalENorm x m < ⊤ :=
  (discreteCubeMaximalENorm_le_discreteCubeMorreyENorm hp hq x m).trans_lt hx

/-- Pointwise Morrey norm domination: for `1 ≤ p`, `0 < q`, and `x ∈ l^p_q(ℤ^d)`,
`discreteCubeMaximal x m ≤ discreteCubeMorreyNorm p q x`. -/
theorem discreteCubeMaximal_le_discreteCubeMorreyNorm {d : ℕ} {p q : ℝ} (hp : 1 ≤ p)
    (hq : 0 < q) {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) :
    discreteCubeMaximal x m ≤ discreteCubeMorreyNorm p q x := by
  rw [discreteCubeMaximal_def, discreteCubeMorreyNorm_def]
  exact ENNReal.toReal_mono hx.ne (discreteCubeMaximalENorm_le_discreteCubeMorreyENorm hp hq x m)

/-- 1D Morrey finiteness: for `1 ≤ p`, `0 < q`, and `x ∈ l^p_q(ℤ)`,
`discreteMaximalENorm x m < ⊤`. -/
theorem discreteMaximalENorm_lt_top_of_memMorrey {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    {x : ℤ → ℝ} (hx : MemDiscreteMorrey p q x) (m : ℤ) : discreteMaximalENorm x m < ⊤ := by
  rw [discreteMaximalENorm_eq_cube]
  exact discreteCubeMaximalENorm_lt_top_of_memMorrey hp hq
    ((memDiscreteMorrey_iff_cube p q x).mp hx) (fun _ ↦ m)

/-! ### 2. Discrete Vitali 3-Covering Lemma and Weak-Type `(1, 1)` Bound -/

/-- Finite discrete Vitali 3-covering lemma for symmetric cubes in `ℤ^d`: given any finite set
`F ⊂ ℤ^d` of centers and radii `r : ℤ^d → ℕ`, there exists a subset `G ⊆ F` whose cubes
`{S_{m, r(m)} | m ∈ G}` are pairwise disjoint and whose 3-fold dilates cover every cube
`S_{k, r(k)}` (`k ∈ F`). -/
theorem exists_discreteSymmCube_vitali {d : ℕ} (F : Finset (Fin d → ℤ))
    (r : (Fin d → ℤ) → ℕ) :
    ∃ G ⊆ F,
      (G : Set (Fin d → ℤ)).PairwiseDisjoint (fun m ↦ discreteSymmCube m (r m)) ∧
      ∀ k ∈ F, ∃ m ∈ G, discreteSymmCube k (r k) ⊆ discreteSymmCube m (3 * r m) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨m₀, hm₀F, hm₀max⟩ := Finset.exists_max_image F r hne
      let F' : Finset (Fin d → ℤ) :=
        F.filter fun k ↦ Disjoint (discreteSymmCube k (r k)) (discreteSymmCube m₀ (r m₀))
      have hF'sub : F' ⊆ F := Finset.filter_subset _ F
      have hm₀not : m₀ ∉ F' := by
        simp only [F', Finset.mem_filter, not_and]
        intro _ hdisj
        exact Finset.disjoint_left.mp hdisj
          (self_mem_discreteSymmCube m₀ (r m₀)) (self_mem_discreteSymmCube m₀ (r m₀))
      have hcard : F'.card < n := hn ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hF'sub, fun h ↦ hm₀not (h ▸ hm₀F)⟩)
      obtain ⟨G', hG'F', hG'disj, hG'cov⟩ := ih F'.card hcard F' rfl
      refine ⟨insert m₀ G', Finset.insert_subset hm₀F (hG'F'.trans hF'sub), ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hG'disj.insert fun k hk _ ↦ (Finset.mem_filter.mp (hG'F' hk)).2.symm
      · intro k hkF
        by_cases hdisj : Disjoint (discreteSymmCube k (r k)) (discreteSymmCube m₀ (r m₀))
        · obtain ⟨m, hmG', hmcov⟩ := hG'cov k (Finset.mem_filter.mpr ⟨hkF, hdisj⟩)
          exact ⟨m, Finset.mem_insert_of_mem hmG', hmcov⟩
        · refine ⟨m₀, Finset.mem_insert_self m₀ G', fun y hy ↦ ?_⟩
          obtain ⟨j, hjk, hjm₀⟩ := Finset.not_disjoint_iff.mp hdisj
          have hrk : r k ≤ r m₀ := hm₀max k hkF
          rw [mem_discreteSymmCube] at hy hjk hjm₀ ⊢
          intro i
          have h1 := mem_discreteSymmInterval.mp (hy i)
          have h2 := mem_discreteSymmInterval.mp (hjk i)
          have h3 := mem_discreteSymmInterval.mp (hjm₀ i)
          rw [mem_discreteSymmInterval]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, subset_rfl, by simp, fun _ hk ↦ by simp at hk⟩

private lemma card_discreteSymmCube_mul_le {d : ℕ} (m : Fin d → ℤ) (c N : ℕ) (hc : 1 ≤ c) :
    (discreteSymmCube m (c * N)).card ≤ c ^ d * (discreteSymmCube m N).card := by
  rw [card_discreteSymmCube, card_discreteSymmCube, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) d

/-- Weak-type `(1, 1)` inequality for `discreteCubeMaximalENorm` on `ℤ^d` with constant `3^d`:
for every `x : (Fin d → ℤ) → ℝ` and `t > 0`,
`t · |{m ∈ ℤ^d | M x(m) > t}| ≤ 3^d · ∑_{k ∈ ℤ^d} |x(k)|`. -/
theorem discreteCubeMaximal_weak_one_one {d : ℕ} (x : (Fin d → ℤ) → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        Measure.count {m : Fin d → ℤ | ENNReal.ofReal t < discreteCubeMaximalENorm x m} ≤
      ENNReal.ofReal (3 ^ d) * ∑' k : Fin d → ℤ, ENNReal.ofReal |x k| := by
  classical
  set E : Set (Fin d → ℤ) := {m | ENNReal.ofReal t < discreteCubeMaximalENorm x m}
  have hfin : ∀ F : Finset (Fin d → ℤ), (∀ m ∈ F, m ∈ E) →
      ENNReal.ofReal t * (F.card : ℝ≥0∞) ≤
        ENNReal.ofReal (3 ^ d) * ∑' k : Fin d → ℤ, ENNReal.ofReal |x k| := by
    intro F hFE
    have hex : ∀ m : Fin d → ℤ, ∃ N : ℕ,
        m ∈ F → t * ((discreteSymmCube m N).card : ℝ) ≤ ∑ k ∈ discreteSymmCube m N, |x k| := by
      intro m
      by_cases hm : m ∈ F
      · have hlt : ENNReal.ofReal t < discreteCubeMaximalENorm x m := hFE m hm
        rw [discreteCubeMaximalENorm_def, lt_iSup_iff] at hlt
        obtain ⟨N, hN⟩ := hlt
        have hlt' : t < (∑ k ∈ discreteSymmCube m N, |x k|) / ((discreteSymmCube m N).card : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hN
        exact ⟨N, fun _ ↦ (lt_div_iff₀ (cubeCard_pos m N)).mp hlt' |>.le⟩
      · exact ⟨0, fun h ↦ absurd h hm⟩
    choose r hr using hex
    obtain ⟨G, hGF, hGdisj, hGcov⟩ := exists_discreteSymmCube_vitali F r
    have hFsub : F ⊆ G.biUnion fun m ↦ discreteSymmCube m (3 * r m) := fun k hkF ↦ by
      obtain ⟨m, hmG, hcov⟩ := hGcov k hkF
      exact Finset.mem_biUnion.mpr ⟨m, hmG, hcov (self_mem_discreteSymmCube k (r k))⟩
    have hcard : F.card ≤ 3 ^ d * ∑ m ∈ G, (discreteSymmCube m (r m)).card := by
      calc
        F.card ≤ (G.biUnion fun m ↦ discreteSymmCube m (3 * r m)).card := Finset.card_le_card hFsub
        _ ≤ ∑ m ∈ G, (discreteSymmCube m (3 * r m)).card := Finset.card_biUnion_le
        _ ≤ ∑ m ∈ G, 3 ^ d * (discreteSymmCube m (r m)).card :=
          Finset.sum_le_sum fun m _ ↦ card_discreteSymmCube_mul_le m 3 (r m) (by omega)
        _ = 3 ^ d * ∑ m ∈ G, (discreteSymmCube m (r m)).card := by rw [Finset.mul_sum]
    have hreal :
        t * (F.card : ℝ) ≤
          (3 ^ d : ℝ) * ∑ k ∈ G.biUnion (fun m ↦ discreteSymmCube m (r m)), |x k| := by
      have hcardR :
          (F.card : ℝ) ≤ (3 ^ d : ℝ) * ∑ m ∈ G, ((discreteSymmCube m (r m)).card : ℝ) := by
        exact_mod_cast hcard
      calc
        t * (F.card : ℝ) ≤ t * ((3 ^ d : ℝ) * ∑ m ∈ G, ((discreteSymmCube m (r m)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcardR ht.le
        _ = (3 ^ d : ℝ) * ∑ m ∈ G, t * ((discreteSymmCube m (r m)).card : ℝ) := by
          rw [mul_left_comm, Finset.mul_sum]
        _ ≤ (3 ^ d : ℝ) * ∑ m ∈ G, ∑ k ∈ discreteSymmCube m (r m), |x k| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m hmG ↦ hr m (hGF hmG)) (by positivity)
        _ = (3 ^ d : ℝ) * ∑ k ∈ G.biUnion (fun m ↦ discreteSymmCube m (r m)), |x k| := by
          rw [Finset.sum_biUnion hGdisj]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hof
    exact hof.trans (mul_le_mul_right (sum_le_tsum _) _)
  have hmeas : Measure.count E = ⨆ s : Finset (Fin d → ℤ),
      ((s.filter fun m ↦ m ∈ E).card : ℝ≥0∞) := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_count, tsum_eq_iSup_sum]
    exact iSup_congr fun s ↦ by simp [Set.indicator_apply, Finset.sum_boole]
  rw [hmeas, ENNReal.mul_iSup]
  exact iSup_le fun s ↦ hfin (s.filter fun m ↦ m ∈ E) fun m hm ↦ (Finset.mem_filter.mp hm).2

/-- Weak-type `(1, 1)` inequality for the 1D discrete maximal operator on `ℤ` with constant `3`. -/
theorem discreteMaximal_weak_one_one (x : ℤ → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * Measure.count {m : ℤ | ENNReal.ofReal t < discreteMaximalENorm x m} ≤
      ENNReal.ofReal 3 * ∑' k : ℤ, ENNReal.ofReal |x k| := by
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hpre :
      {m : Fin 1 → ℤ | ENNReal.ofReal t < discreteCubeMaximalENorm (fun k ↦ x (k 0)) m} =
        e ⁻¹' {m : ℤ | ENNReal.ofReal t < discreteMaximalENorm x m} := by
    ext m
    have hm : m = fun _ : Fin 1 ↦ m 0 := funext fun i ↦ congrArg m (Subsingleton.elim i 0)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, e, Equiv.funUnique_apply, Fin.default_eq_zero]
    conv_lhs => rw [hm]
    rw [← discreteMaximalENorm_eq_cube]
  have hcount :
      Measure.count {m : ℤ | ENNReal.ofReal t < discreteMaximalENorm x m} =
        Measure.count {m : Fin 1 → ℤ |
          ENNReal.ofReal t < discreteCubeMaximalENorm (fun k ↦ x (k 0)) m} := by
    rw [hpre, ← lintegral_indicator_one MeasurableSet.of_discrete,
      ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_count, lintegral_count]
    exact (e.tsum_eq (fun m : ℤ ↦
      ({n : ℤ | ENNReal.ofReal t < discreteMaximalENorm x n}).indicator (1 : ℤ → ℝ≥0∞) m)).symm
  have htsum :
      (∑' k : Fin 1 → ℤ, ENNReal.ofReal |x (k 0)|) = ∑' k : ℤ, ENNReal.ofReal |x k| := by
    simpa only [e, Equiv.funUnique_apply, Fin.default_eq_zero] using
      e.tsum_eq (fun k : ℤ ↦ ENNReal.ofReal |x k|)
  have h1 := discreteCubeMaximal_weak_one_one (d := 1) (fun k ↦ x (k 0)) ht
  rw [pow_one, ← hcount, htsum] at h1
  exact h1

/-! ### 3. Strong-Type `(p, p)` Bound via Marcinkiewicz Interpolation -/

private lemma forall_of_ae_count {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {P : α → Prop} (h : ∀ᵐ a ∂Measure.count, P a) (a : α) : P a := by
  by_contra hna
  have h0 : Measure.count {x : α | ¬ P x} = 0 := ae_iff.mp h
  have h1 : (1 : ℝ≥0∞) ≤ Measure.count {x : α | ¬ P x} := by
    simpa [Measure.count_singleton] using
      measure_mono (μ := (Measure.count : Measure α)) (Set.singleton_subset_iff.mpr hna)
  rw [h0] at h1
  exact one_ne_zero (le_antisymm h1 zero_le)

/-- Explicit strong-type `(p, p)` inequality for `discreteCubeMaximalENorm` on `ℤ^d` for `1 < p`,
derived from `discreteCubeMaximal_weak_one_one` and the `ℓ^∞` bound via `TauCeti` Marcinkiewicz
interpolation. -/
theorem discreteCubeMaximalENorm_tsum_rpow_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    (x : (Fin d → ℤ) → ℝ) :
    ∑' m : Fin d → ℤ, discreteCubeMaximalENorm x m ^ p ≤
      ENNReal.ofReal (2 ^ p * p * 3 ^ d / (p - 1)) *
        ∑' k : Fin d → ℤ, ENNReal.ofReal |x k| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hweak : ∀ (g : (Fin d → ℤ) → ℝ), AEMeasurable g Measure.count → ∀ s : ℝ≥0∞,
      s * Measure.count {y | s < discreteCubeMaximalENorm g y} ≤
        ENNReal.ofReal (3 ^ d) * ∫⁻ k, ‖g k‖ₑ ∂Measure.count := by
    intro g _ s
    rcases eq_or_ne s 0 with rfl | hs0; · simp
    rcases eq_or_ne s ⊤ with rfl | hstop; · simp
    have h1 := discreteCubeMaximal_weak_one_one g (ENNReal.toReal_pos hs0 hstop)
    rw [ENNReal.ofReal_toReal hstop] at h1
    simpa only [lintegral_count, Real.eNorm_eq_ofReal_abs] using h1
  have hinfty : ∀ (g : (Fin d → ℤ) → ℝ), AEMeasurable g Measure.count →
      discreteCubeMaximalENorm g ≤ᵐ[Measure.count]
        fun _ ↦ ENNReal.ofReal 1 * eLpNormEssSup g Measure.count := fun g _ ↦
    Filter.Eventually.of_forall fun m ↦ by
      rw [ENNReal.ofReal_one, one_mul]
      rcases eq_or_ne (eLpNormEssSup g Measure.count) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · have hle : ∀ k : Fin d → ℤ, |g k| ≤ (eLpNormEssSup g Measure.count).toReal := fun k ↦ by
          have hk := forall_of_ae_count (ae_le_eLpNormEssSup (f := g) (μ := Measure.count)) k
          have htr := ENNReal.toReal_mono hne hk
          rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg (g k))] at htr
        exact (discreteCubeMaximalENorm_le_of_bdd hle m).trans_eq (ENNReal.ofReal_toReal hne)
  have hadd : ∀ (g h : (Fin d → ℤ) → ℝ), AEMeasurable g Measure.count →
      AEMeasurable h Measure.count →
      discreteCubeMaximalENorm (g + h) ≤ᵐ[Measure.count]
        discreteCubeMaximalENorm g + discreteCubeMaximalENorm h :=
    fun g h _ _ ↦ Filter.Eventually.of_forall (discreteCubeMaximalENorm_add_le g h)
  have hint := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (μ := (Measure.count : Measure (Fin d → ℤ)))
    (ν := (Measure.count : Measure (Fin d → ℤ)))
    (T := discreteCubeMaximalENorm) (v := x) (p := p) (b := 1) (c := 1 / 2) (d := 1 / 2)
    (A := ENNReal.ofReal (3 ^ d))
    (measurable_of_countable x).aemeasurable
    (measurable_of_countable (discreteCubeMaximalENorm x)).aemeasurable
    hp zero_le_one (by norm_num) (by norm_num) (by norm_num) hadd hweak hinfty
  simp only [lintegral_count, Real.eNorm_eq_ofReal_abs] at hint
  have hconst :
      ENNReal.ofReal (p * (1 / 2 : ℝ) ^ (1 - p) / (p - 1)) *
          (ENNReal.ofReal (1 / 2 : ℝ)⁻¹ * ENNReal.ofReal (3 ^ d)) =
        ENNReal.ofReal (2 ^ p * p * 3 ^ d / (p - 1)) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (1 / 2 : ℝ) ^ (1 - p) * (1 / 2 : ℝ)⁻¹ = (2 : ℝ) ^ p := by
      rw [one_div, inv_inv, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num), neg_sub,
        ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    linear_combination (p * (3 ^ d : ℝ) / (p - 1)) * hpow
  rwa [hconst] at hint

/-- Strong-type `(p, p)` boundedness of `discreteCubeMaximalENorm` on `ℓ^p(ℤ^d)` for `1 < p`. -/
theorem discreteCubeMaximal_lp_bound {d : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ x : (Fin d → ℤ) → ℝ,
      (∑' m : Fin d → ℤ, discreteCubeMaximalENorm x m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : Fin d → ℤ, ENNReal.ofReal |x k| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set K : ℝ := 2 ^ p * p * 3 ^ d / (p - 1) with hK_def
  have hK : 0 < K := by positivity
  refine ⟨K ^ (1 / p), Real.rpow_pos_of_pos hK _, fun x ↦ ?_⟩
  have hle := ENNReal.rpow_le_rpow (discreteCubeMaximalENorm_tsum_rpow_le hp x)
    (one_div_nonneg.mpr hp0.le)
  rw [← hK_def, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
    ENNReal.ofReal_rpow_of_nonneg hK.le (one_div_nonneg.mpr hp0.le)] at hle
  exact hle

/-- Strong-type `(p, p)` boundedness of `discreteMaximalENorm` on `ℓ^p(ℤ)` for `1 < p`. -/
theorem discreteMaximal_lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ x : ℤ → ℝ,
      (∑' m : ℤ, discreteMaximalENorm x m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |x k| ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, hbound⟩ := discreteCubeMaximal_lp_bound (d := 1) hp
  refine ⟨C, hC, fun x ↦ ?_⟩
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hLHS :
      (∑' m : ℤ, discreteMaximalENorm x m ^ p) =
        ∑' m : Fin 1 → ℤ, discreteCubeMaximalENorm (fun k ↦ x (k 0)) m ^ p := by
    rw [← e.tsum_eq (fun m : ℤ ↦ discreteMaximalENorm x m ^ p)]
    refine tsum_congr fun m ↦ ?_
    have hm : m = fun _ : Fin 1 ↦ m 0 := funext fun i ↦ congrArg m (Subsingleton.elim i 0)
    simp only [e, Equiv.funUnique_apply, Fin.default_eq_zero]
    conv_rhs => rw [hm]
    rw [discreteMaximalENorm_eq_cube]
  have hRHS :
      (∑' k : ℤ, ENNReal.ofReal |x k| ^ p) =
        ∑' k : Fin 1 → ℤ, ENNReal.ofReal |x (k 0)| ^ p := by
    simpa only [e, Equiv.funUnique_apply, Fin.default_eq_zero] using
      (e.tsum_eq (fun k : ℤ ↦ ENNReal.ofReal |x k| ^ p)).symm
  rw [hLHS, hRHS]
  exact hbound (fun k ↦ x (k 0))

/-! ### 4. Boundedness on Discrete Morrey Spaces `l^p_q(ℤ^d)` and `l^p_q(ℤ)` -/

private lemma cube_local_part_bound {d : ℕ} {p q C_p : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hCp : 0 < C_p)
    (hLp : ∀ y : (Fin d → ℤ) → ℝ,
      (∑' m : Fin d → ℤ, discreteCubeMaximalENorm y m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C_p * (∑' k : Fin d → ℤ, ENNReal.ofReal |y k| ^ p) ^ (1 / p))
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) (N : ℕ) :
    let S := discreteSymmCube m N
    let S2 := discreteSymmCube m (2 * N)
    let x₁ : (Fin d → ℤ) → ℝ := fun k ↦ if k ∈ S2 then x k else 0
    (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x₁ k| ^ p) ^ (1 / p) ≤
      C_p * (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x := by
  intro S S2 x₁
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hx₁_fin : ∀ k, discreteCubeMaximalENorm x₁ k < ⊤ := fun k ↦
    (discreteCubeMaximalENorm_mono_abs
      (fun j ↦ by by_cases hj : j ∈ S2 <;> simp [x₁, hj]) k).trans_lt
      (discreteCubeMaximalENorm_lt_top_of_memMorrey hp.le hq0 hx k)
  have hLp_real :
      (∑ k ∈ S, |discreteCubeMaximal x₁ k| ^ p) ^ (1 / p) ≤
        C_p * (∑ k ∈ S2, |x k| ^ p) ^ (1 / p) := by
    have hsum1 :
        ENNReal.ofReal ((∑ k ∈ S, |discreteCubeMaximal x₁ k| ^ p) ^ (1 / p)) ≤
          (∑' k : Fin d → ℤ, discreteCubeMaximalENorm x₁ k ^ p) ^ (1 / p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (one_div_nonneg.mpr hp0.le),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
      refine ENNReal.rpow_le_rpow ((Finset.sum_congr rfl fun k _ ↦ ?_).trans_le (sum_le_tsum S))
        (one_div_nonneg.mpr hp0.le)
      rw [abs_of_nonneg (discreteCubeMaximal_nonneg x₁ k), discreteCubeMaximal_def,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hx₁_fin k).ne]
    have hRHS :
        ENNReal.ofReal C_p * (∑' k : Fin d → ℤ, ENNReal.ofReal |x₁ k| ^ p) ^ (1 / p) =
          ENNReal.ofReal (C_p * (∑ k ∈ S2, |x k| ^ p) ^ (1 / p)) := by
      have htsum_eq :
          (∑' k : Fin d → ℤ, ENNReal.ofReal |x₁ k| ^ p) = ENNReal.ofReal (∑ k ∈ S2, |x k| ^ p) := by
        rw [tsum_eq_sum (s := S2) fun k hk ↦ by simp [x₁, hk, ENNReal.zero_rpow_of_pos hp0],
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp [x₁, hk, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      rw [htsum_eq, ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (one_div_nonneg.mpr hp0.le), ← ENNReal.ofReal_mul hCp.le]
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCp.le
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))).mp
      (hsum1.trans ((hLp x₁).trans_eq hRHS))
  have hcard_ratio : (S2.card : ℝ) / (S.card : ℝ) ≤ (2 ^ d : ℝ) := by
    rw [div_le_iff₀ (cubeCard_pos m N)]
    exact_mod_cast card_discreteSymmCube_mul_le m 2 N (by omega)
  have hexp0 : 0 ≤ 1 / p - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpq)
  have hexp1 : 1 / p - 1 / q ≤ 1 := by
    linarith [(div_le_one hp0).mpr hp.le, one_div_nonneg.mpr hq0.le]
  have hratio_pow : ((S2.card : ℝ) / (S.card : ℝ)) ^ (1 / p - 1 / q) ≤ (2 ^ d : ℝ) :=
    (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hcard_ratio hexp0).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow d 2 (by omega))
        hexp1).trans_eq (Real.rpow_one _))
  have hcard_eq :
      (S.card : ℝ) ^ (1 / q - 1 / p) =
        ((S2.card : ℝ) / (S.card : ℝ)) ^ (1 / p - 1 / q) * (S2.card : ℝ) ^ (1 / q - 1 / p) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_mul_eq_mul_div,
      ← Real.rpow_add (cubeCard_pos m (2 * N)),
      show 1 / p - 1 / q + (1 / q - 1 / p) = 0 by ring, Real.rpow_zero,
      one_div ((S.card : ℝ) ^ (1 / p - 1 / q)), ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
  calc
    (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x₁ k| ^ p) ^ (1 / p)
      ≤ (S.card : ℝ) ^ (1 / q - 1 / p) * (C_p * (∑ k ∈ S2, |x k| ^ p) ^ (1 / p)) :=
      mul_le_mul_of_nonneg_left hLp_real (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = C_p * ((S2.card : ℝ) / (S.card : ℝ)) ^ (1 / p - 1 / q) *
          ((S2.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S2, |x k| ^ p) ^ (1 / p)) := by
      rw [hcard_eq]; ring
    _ ≤ C_p * (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio_pow hCp.le)
        (cube_rpow_mul_sum_le_discreteCubeMorreyNorm hx m (2 * N))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
        (by positivity)

private lemma discreteSymmCube_subset_add {d : ℕ} {m k : Fin d → ℤ} {N R M : ℕ}
    (hk : k ∈ discreteSymmCube m N) (hM : N + R ≤ M) :
    discreteSymmCube k R ⊆ discreteSymmCube m M := fun j hj ↦ by
  rw [mem_discreteSymmCube] at hk hj ⊢
  intro i
  have h1 := mem_discreteSymmInterval.mp (hk i)
  have h2 := mem_discreteSymmInterval.mp (hj i)
  rw [mem_discreteSymmInterval]; omega

private lemma cube_far_part_pointwise {d : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) (N : ℕ)
    {k : Fin d → ℤ} (hk : k ∈ discreteSymmCube m N) :
    let S := discreteSymmCube m N
    let S2 := discreteSymmCube m (2 * N)
    let x₂ : (Fin d → ℤ) → ℝ := fun j ↦ if j ∈ S2 then 0 else x j
    discreteCubeMaximal x₂ k ≤
      (2 ^ d : ℝ) * (S.card : ℝ) ^ (-(1 / q)) * discreteCubeMorreyNorm p q x := by
  intro S S2 x₂
  have hq0 : 0 < q := (zero_lt_one.trans hp).trans_le hpq
  set B : ℝ := (2 ^ d : ℝ) * (S.card : ℝ) ^ (-(1 / q)) * discreteCubeMorreyNorm p q x
  have hBnonneg : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (discreteCubeMorreyNorm_nonneg p q x)
  have henorm : discreteCubeMaximalENorm x₂ k ≤ ENNReal.ofReal B := by
    refine iSup_le fun R ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hRN : R ≤ N
    · have hzero : ∑ j ∈ discreteSymmCube k R, |x₂ j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjS2 : j ∈ S2 := discreteSymmCube_subset_add hk (by omega : N + R ≤ 2 * N) hj
          simp [x₂, hjS2]
      rw [hzero, zero_div]; exact hBnonneg
    · set T := discreteSymmCube m (2 * R)
      have hsub : discreteSymmCube k R ⊆ T :=
        discreteSymmCube_subset_add hk (by omega : N + R ≤ 2 * R)
      have hsum_le : ∑ j ∈ discreteSymmCube k R, |x₂ j| ≤ ∑ j ∈ T, |x j| :=
        (Finset.sum_le_sum fun j _ ↦ by by_cases hj : j ∈ S2 <;> simp [x₂, hj]).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)
      have hcard_ratio : (T.card : ℝ) ≤ (2 ^ d : ℝ) * ((discreteSymmCube k R).card : ℝ) := by
        have h1 := card_discreteSymmCube_mul_le m 2 R (by omega)
        rw [show (discreteSymmCube m R).card = (discreteSymmCube k R).card by
          simp [card_discreteSymmCube]] at h1
        exact_mod_cast h1
      have havg_ratio :
          (∑ j ∈ discreteSymmCube k R, |x₂ j|) / ((discreteSymmCube k R).card : ℝ) ≤
            (2 ^ d : ℝ) * ((∑ j ∈ T, |x j|) / (T.card : ℝ)) := by
        rw [div_le_iff₀ (cubeCard_pos k R), mul_div_assoc', div_mul_eq_mul_div,
          le_div_iff₀ (cubeCard_pos m (2 * R))]
        exact (mul_le_mul hsum_le hcard_ratio (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq (by ring)
      have hTmorrey : (T.card : ℝ) ^ (1 / q - 1) * (∑ j ∈ T, |x j|) ≤
          discreteCubeMorreyNorm p q x := by
        have h := cube_rpow_mul_sum_le_discreteCubeMorreyNorm
          (hx.mono_left zero_lt_one hp.le) m (2 * R)
        simp only [div_one, Real.rpow_one] at h
        refine h.trans ?_
        rw [discreteCubeMorreyNorm_def, discreteCubeMorreyNorm_def]
        exact ENNReal.toReal_mono hx.ne
          (discreteCubeMorreyENorm_le_of_le_left zero_lt_one hp.le q x)
      have hTavg :
          (∑ j ∈ T, |x j|) / (T.card : ℝ) ≤
            (T.card : ℝ) ^ (-(1 / q)) * discreteCubeMorreyNorm p q x := by
        have hmul := mul_le_mul_of_nonneg_left hTmorrey
          (Real.rpow_nonneg (Nat.cast_nonneg T.card) (-(1 / q)))
        rwa [← mul_assoc, ← Real.rpow_add (cubeCard_pos m (2 * R)),
          show -(1 / q) + (1 / q - 1) = -1 by ring, Real.rpow_neg_one, inv_mul_eq_div] at hmul
      have hpow_le : (T.card : ℝ) ^ (-(1 / q)) ≤ (S.card : ℝ) ^ (-(1 / q)) :=
        Real.rpow_le_rpow_of_nonpos (cubeCard_pos m N)
          (by exact_mod_cast Finset.card_le_card (discreteSymmCube_mono m (by omega : N ≤ 2 * R)))
          (neg_nonpos.mpr (one_div_nonneg.mpr hq0.le))
      calc
        (∑ j ∈ discreteSymmCube k R, |x₂ j|) / ((discreteSymmCube k R).card : ℝ)
          ≤ (2 ^ d : ℝ) * ((∑ j ∈ T, |x j|) / (T.card : ℝ)) := havg_ratio
        _ ≤ (2 ^ d : ℝ) * ((T.card : ℝ) ^ (-(1 / q)) * discreteCubeMorreyNorm p q x) :=
          mul_le_mul_of_nonneg_left hTavg (by positivity)
        _ ≤ (2 ^ d : ℝ) * ((S.card : ℝ) ^ (-(1 / q)) * discreteCubeMorreyNorm p q x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (discreteCubeMorreyNorm_nonneg p q x))
            (by positivity)
        _ = B := by simp only [B]; ring
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
  rwa [ENNReal.toReal_ofReal hBnonneg] at htr

private lemma cube_far_part_bound {d : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) (N : ℕ) :
    let S := discreteSymmCube m N
    let S2 := discreteSymmCube m (2 * N)
    let x₂ : (Fin d → ℤ) → ℝ := fun j ↦ if j ∈ S2 then 0 else x j
    (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x₂ k| ^ p) ^ (1 / p) ≤
      (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x := by
  intro S S2 x₂
  have hp0 : 0 < p := zero_lt_one.trans hp
  set B : ℝ := (2 ^ d : ℝ) * (S.card : ℝ) ^ (-(1 / q)) * discreteCubeMorreyNorm p q x
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (discreteCubeMorreyNorm_nonneg p q x)
  have h1 : ∑ k ∈ S, |discreteCubeMaximal x₂ k| ^ p ≤ (S.card : ℝ) * B ^ p :=
    (Finset.sum_le_sum (g := fun _ ↦ B ^ p) fun k hk ↦ by
      rw [abs_of_nonneg (discreteCubeMaximal_nonneg x₂ k)]
      exact Real.rpow_le_rpow (discreteCubeMaximal_nonneg x₂ k)
        (cube_far_part_pointwise hp hpq hx m N hk) hp0.le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hsum : (∑ k ∈ S, |discreteCubeMaximal x₂ k| ^ p) ^ (1 / p) ≤ (S.card : ℝ) ^ (1 / p) * B :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      h1 (one_div_nonneg.mpr hp0.le)).trans_eq (by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hB p),
        ← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one])
  calc
    (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x₂ k| ^ p) ^ (1 / p)
      ≤ (S.card : ℝ) ^ (1 / q - 1 / p) * ((S.card : ℝ) ^ (1 / p) * B) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ((S.card : ℝ) ^ (1 / q - 1 / p) * (S.card : ℝ) ^ (1 / p) * (S.card : ℝ) ^ (-(1 / q))) *
          ((2 ^ d : ℝ) * discreteCubeMorreyNorm p q x) := by simp only [B]; ring
    _ = (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x := by
      rw [← Real.rpow_add (cubeCard_pos m N), ← Real.rpow_add (cubeCard_pos m N),
        show 1 / q - 1 / p + 1 / p + -(1 / q) = 0 by ring, Real.rpow_zero, one_mul]

/-- Gunawan–Schwanke boundedness of the discrete Hardy–Littlewood maximal operator on
`l^p_q(ℤ^d)`: for any `d : ℕ` and `1 < p ≤ q`, there exists a constant `C > 0` depending only on
`d` and `p` such that `discreteCubeMaximal x ∈ l^p_q(ℤ^d)` and
`‖discreteCubeMaximal x‖_{l^p_q(ℤ^d)} ≤ C ‖x‖_{l^p_q(ℤ^d)}` for every `x ∈ l^p_q(ℤ^d)`. -/
theorem discreteCubeMaximal_morrey_bound {d : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    ∃ C > 0, ∀ x : (Fin d → ℤ) → ℝ, MemDiscreteCubeMorrey p q x →
      MemDiscreteCubeMorrey p q (discreteCubeMaximal x) ∧
        discreteCubeMorreyNorm p q (discreteCubeMaximal x) ≤ C * discreteCubeMorreyNorm p q x := by
  obtain ⟨C_p, hCp, hLp⟩ := discreteCubeMaximal_lp_bound (d := d) hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  refine ⟨(C_p + 1) * (2 ^ d : ℝ), by positivity, fun x hx ↦ ?_⟩
  have hCnonneg : 0 ≤ (C_p + 1) * (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x :=
    mul_nonneg (by positivity) (discreteCubeMorreyNorm_nonneg p q x)
  have henorm :
      discreteCubeMorreyENorm p q (discreteCubeMaximal x) ≤
        ENNReal.ofReal ((C_p + 1) * (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x) := by
    rw [discreteCubeMorreyENorm_def]
    refine iSup₂_le fun m N ↦ ENNReal.ofReal_le_ofReal ?_
    set S := discreteSymmCube m N
    set S2 := discreteSymmCube m (2 * N)
    let x₁ : (Fin d → ℤ) → ℝ := fun j ↦ if j ∈ S2 then x j else 0
    let x₂ : (Fin d → ℤ) → ℝ := fun j ↦ if j ∈ S2 then 0 else x j
    have hsplit : x = x₁ + x₂ := by funext j; by_cases hj : j ∈ S2 <;> simp [x₁, x₂, hj]
    have hx₁_fin : ∀ k, discreteCubeMaximalENorm x₁ k < ⊤ := fun k ↦
      (discreteCubeMaximalENorm_mono_abs
        (fun j ↦ by by_cases hj : j ∈ S2 <;> simp [x₁, hj]) k).trans_lt
        (discreteCubeMaximalENorm_lt_top_of_memMorrey hp.le hq0 hx k)
    have hx₂_fin : ∀ k, discreteCubeMaximalENorm x₂ k < ⊤ := fun k ↦
      (discreteCubeMaximalENorm_mono_abs
        (fun j ↦ by by_cases hj : j ∈ S2 <;> simp [x₂, hj]) k).trans_lt
        (discreteCubeMaximalENorm_lt_top_of_memMorrey hp.le hq0 hx k)
    have hpt : ∀ k, |discreteCubeMaximal x k| ≤
        |discreteCubeMaximal x₁ k + discreteCubeMaximal x₂ k| := fun k ↦ by
      rw [abs_of_nonneg (discreteCubeMaximal_nonneg x k),
        abs_of_nonneg (add_nonneg (discreteCubeMaximal_nonneg x₁ k)
          (discreteCubeMaximal_nonneg x₂ k))]
      have hadd := discreteCubeMaximalENorm_add_le x₁ x₂ k
      rw [← hsplit] at hadd
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hx₁_fin k).ne, (hx₂_fin k).ne⟩)
        hadd).trans_eq (ENNReal.toReal_add (hx₁_fin k).ne (hx₂_fin k).ne)
    have hmink :
        (∑ k ∈ S, |discreteCubeMaximal x k| ^ p) ^ (1 / p) ≤
          (∑ k ∈ S, |discreteCubeMaximal x₁ k| ^ p) ^ (1 / p) +
            (∑ k ∈ S, |discreteCubeMaximal x₂ k| ^ p) ^ (1 / p) :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hpt k) hp0.le)
        (one_div_nonneg.mpr hp0.le)).trans
        (Real.Lp_add_le S (discreteCubeMaximal x₁) (discreteCubeMaximal x₂) hp.le)
    calc
      (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x k| ^ p) ^ (1 / p)
        ≤ (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x₁ k| ^ p) ^ (1 / p) +
            (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |discreteCubeMaximal x₂ k| ^ p) ^ (1 / p) :=
        (mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
          (mul_add _ _ _)
      _ ≤ C_p * (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x +
            (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x :=
        add_le_add (cube_local_part_bound hp hpq hCp hLp hx m N)
          (cube_far_part_bound hp hpq hx m N)
      _ = (C_p + 1) * (2 ^ d : ℝ) * discreteCubeMorreyNorm p q x := by ring
  refine ⟨henorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [discreteCubeMorreyNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq (ENNReal.toReal_ofReal hCnonneg)

/-- Boundedness of the 1D discrete Hardy–Littlewood maximal operator on `l^p_q(ℤ)` for
`1 < p ≤ q`. -/
theorem discreteMaximal_morrey_bound {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    ∃ C > 0, ∀ x : ℤ → ℝ, MemDiscreteMorrey p q x →
      MemDiscreteMorrey p q (discreteMaximal x) ∧
        discreteMorreyNorm p q (discreteMaximal x) ≤ C * discreteMorreyNorm p q x := by
  obtain ⟨C, hC, hbound⟩ := discreteCubeMaximal_morrey_bound (d := 1) hp hpq
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hEq : (fun k : Fin 1 → ℤ ↦ discreteMaximal x (k 0)) =
      discreteCubeMaximal (d := 1) (fun k ↦ x (k 0)) := by
    funext k
    have hk : k = fun _ : Fin 1 ↦ k 0 := funext fun i ↦ congrArg k (Subsingleton.elim i 0)
    conv_rhs => rw [hk]
    exact discreteMaximal_eq_cube x (k 0)
  obtain ⟨hmem, hnorm⟩ := hbound (fun k ↦ x (k 0)) ((memDiscreteMorrey_iff_cube p q x).mp hx)
  refine ⟨(memDiscreteMorrey_iff_cube p q (discreteMaximal x)).mpr (hEq ▸ hmem), ?_⟩
  rw [discreteMorreyNorm_eq_cube, discreteMorreyNorm_eq_cube, hEq]
  exact hnorm

end MeasureTheory
