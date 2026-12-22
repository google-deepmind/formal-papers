module

public import PaperLib.Analysis.Holder.HilbertCurve.Discrete
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Continuous Multidimensional Hilbert Space-Filling Curves

This module constructs the continuous `d`-dimensional Hilbert space-filling curve
`PaperLib.HilbertCurve.hilbertCurve d : ℝ → EuclideanSpace ℝ (Fin d)` as the uniform limit of
level-`n` dyadic subcube-center approximations `PaperLib.HilbertCurve.hilbertCurveApprox d n`
built from `PaperLib.HilbertCurve.hilbertDiscrete`, and proves uniform Cauchy convergence, subcube
containment and space-filling surjectivity onto `[0, 1] ^ d`, `d = 1` smoothness on `[0, 1]`,
Zumbusch's global `1 / d`-Hölder bound with sharp exponent `1 / d`, and nowhere differentiability
on `[0, 1]` for all `d ≥ 2` under standard Lean axioms.

## Main definitions

* `PaperLib.HilbertCurve.unitClamp`, `PaperLib.HilbertCurve.hilbertCellIndex`,
  `PaperLib.HilbertCurve.hilbertCurveApprox`, `PaperLib.HilbertCurve.hilbertSubcube`,
  `PaperLib.HilbertCurve.hilbertCurve`: clamping to `[0, 1]`, discrete cell index `ι_{d, n}`,
  dyadic approximations `s_{d, n}`, closed subcubes `Q_{d, n}(p)`, and `s_d`.

## Main results

* `PaperLib.HilbertCurve.tendstoUniformly_hilbertCurveApprox`,
  `PaperLib.HilbertCurve.continuous_hilbertCurve`,
  `PaperLib.HilbertCurve.image_hilbertCurve_dyadicInterval`,
  `PaperLib.HilbertCurve.image_hilbertCurve_Icc`: uniform convergence, continuity, and
  space-filling surjectivity.
* `PaperLib.HilbertCurve.hilbertCurve_one_of_mem_Icc`,
  `PaperLib.HilbertCurve.contDiffOn_hilbertCurve_one`,
  `PaperLib.HilbertCurve.differentiableOn_hilbertCurve_one`: `d = 1` affine identity and `C^∞`
  smoothness.
* `PaperLib.HilbertCurve.norm_hilbertCurve_sub_le`,
  `PaperLib.HilbertCurve.norm_hilbertCurve_sub_le_of_mem_Icc`,
  `PaperLib.HilbertCurve.not_exists_holder_gt_inv_dim_surjOn`: Zumbusch `1 / d`-Hölder bound and
  optimality.
* `PaperLib.HilbertCurve.not_differentiableWithinAt_hilbertCurve_Icc`,
  `PaperLib.HilbertCurve.not_differentiableAt_hilbertCurve`,
  `PaperLib.HilbertCurve.differentiableOn_hilbertCurve_Icc_iff`: nowhere differentiability for
  `d ≥ 2` and sharp `d ≤ 1` characterization.

## References

* J. Alber and R. Niedermeier, *On Multidimensional Curves with Hilbert Property*, Theory Comput.
  Syst. **33** (2000), 295–312, DOI `10.1007/s002240010003`.
* M. Bader, *Space-Filling Curves*, Springer, 2012, DOI `10.1007/978-3-642-31046-1`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511623813`.
* H. Sagan, *Space-Filling Curves*, Springer, 1994, DOI `10.1007/978-1-4612-0871-6`.
* Michael Griebel, Marc Alexander Schweitzer, Lukas Troska, *A Dimension-Oblivious Domain
  Decomposition Method Based on Space-Filling Curves*, arXiv:2110.11211 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.HilbertCurve

private lemma tendsto_one_half_pow :
    Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma abs_sub_le_of_mem_Icc {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |x - y| ≤ b - a :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma norm_le_sqrt_dim_mul_of_abs_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ j : Fin d, |v j| ≤ B) : ‖v‖ ≤ Real.sqrt d * B := by
  have hsq : ‖v‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin d, ‖v j‖ ^ 2 ≤ ∑ _j : Fin d, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = (d : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB] using
    Real.sqrt_le_sqrt hsq

/-! ### Unit-interval clamping -/

/-- Clamps a real parameter `t` to `[0, 1]` via `min (max t 0) 1`. -/
def unitClamp (t : ℝ) : ℝ := min (max t 0) 1

lemma unitClamp_def (t : ℝ) : unitClamp t = min (max t 0) 1 := by rfl

@[simp, grind =] lemma unitClamp_of_le_zero {t : ℝ} (ht : t ≤ 0) : unitClamp t = 0 := by
  rw [unitClamp_def, max_eq_right ht, min_eq_left zero_le_one]

@[simp, grind =] lemma unitClamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitClamp t = 1 := by
  rw [unitClamp_def, max_eq_left (zero_le_one.trans ht), min_eq_right ht]

@[simp, grind =] lemma unitClamp_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 1) : unitClamp t = t := by
  rw [unitClamp_def, max_eq_left ht.1, min_eq_left ht.2]

@[grind =] lemma unitClamp_zero : unitClamp 0 = 0 := unitClamp_of_le_zero le_rfl

@[grind =] lemma unitClamp_one : unitClamp 1 = 1 := unitClamp_of_one_le le_rfl

@[simp] lemma unitClamp_nonneg (t : ℝ) : 0 ≤ unitClamp t := by
  rw [unitClamp_def]; exact le_min (le_max_right t 0) zero_le_one

@[simp] lemma unitClamp_le_one (t : ℝ) : unitClamp t ≤ 1 := by
  rw [unitClamp_def]; exact min_le_right (max t 0) 1

/-- Every clamped parameter belongs to `[0, 1]`. -/
lemma unitClamp_mem_Icc (t : ℝ) : unitClamp t ∈ Set.Icc 0 1 :=
  ⟨unitClamp_nonneg t, unitClamp_le_one t⟩

@[grind =] lemma unitClamp_idem (t : ℝ) : unitClamp (unitClamp t) = unitClamp t :=
  unitClamp_of_mem_Icc (unitClamp_mem_Icc t)

/-- Unit-interval clamping is `1`-Lipschitz (`nonexpansive`) on `ℝ`. -/
theorem abs_unitClamp_sub_le (x y : ℝ) : |unitClamp x - unitClamp y| ≤ |x - y| := by
  rw [unitClamp_def, unitClamp_def]
  exact (abs_min_sub_min_le_max _ 1 _ 1).trans (by simpa using abs_max_sub_max_le_abs x y 0)

/-- Unit-interval clamping is continuous on `ℝ`. -/
@[fun_prop, continuity] theorem continuous_unitClamp : Continuous unitClamp := by
  rw [funext unitClamp_def]; exact (continuous_id.max continuous_const).min continuous_const

/-! ### Discrete cell index `ι_{d, n}` -/

/-- Level-`n` discrete cell index `min ⌊2 ^ (d * n) * unitClamp t⌋₊ (2 ^ (d * n) - 1)`. -/
noncomputable def hilbertCellIndex (d n : ℕ) (t : ℝ) : Fin (2 ^ (d * n)) :=
  ⟨min ⌊(2 : ℝ) ^ (d * n) * unitClamp t⌋₊ (2 ^ (d * n) - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)⟩

lemma hilbertCellIndex_def (d n : ℕ) (t : ℝ) :
    hilbertCellIndex d n t =
      ⟨min ⌊(2 : ℝ) ^ (d * n) * unitClamp t⌋₊ (2 ^ (d * n) - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
          (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)⟩ := by rfl

@[simp, grind =] lemma val_hilbertCellIndex (d n : ℕ) (t : ℝ) :
    (hilbertCellIndex d n t).val = min ⌊(2 : ℝ) ^ (d * n) * unitClamp t⌋₊ (2 ^ (d * n) - 1) := by
  rfl

@[simp, grind =] lemma hilbertCellIndex_unitClamp (d n : ℕ) (t : ℝ) :
    hilbertCellIndex d n (unitClamp t) = hilbertCellIndex d n t := by ext; simp

@[simp, grind =] lemma hilbertCellIndex_zero (d n : ℕ) : hilbertCellIndex d n 0 = 0 := by ext; simp

@[grind =] lemma val_hilbertCellIndex_one (d n : ℕ) :
    (hilbertCellIndex d n 1).val = 2 ^ (d * n) - 1 := by
  rw [val_hilbertCellIndex, unitClamp_one, mul_one,
    show (2 : ℝ) ^ (d * n) = ((2 ^ (d * n) : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  exact Nat.min_eq_right (Nat.sub_le _ _)

private lemma min_floor_mul_bounds {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ((min ⌊(N : ℝ) * u⌋₊ (N - 1) : ℕ) : ℝ) ≤ (N : ℝ) * u ∧
      (N : ℝ) * u ≤ ((min ⌊(N : ℝ) * u⌋₊ (N - 1) : ℕ) : ℝ) + 1 := by
  have hx0 : 0 ≤ (N : ℝ) * u := mul_nonneg (Nat.cast_nonneg N) hu.1
  refine ⟨le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le hx0), ?_⟩
  by_cases hle : ⌊(N : ℝ) * u⌋₊ ≤ N - 1
  · rw [Nat.min_eq_left hle]; exact (Nat.lt_floor_add_one _).le
  · rw [Nat.min_eq_right (by omega)]
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg N) hu.2]

private lemma hilbertCellIndex_mul_bounds (d n : ℕ) (t : ℝ) :
    (hilbertCellIndex d n t : ℝ) ≤ (2 : ℝ) ^ (d * n) * unitClamp t ∧
      (2 : ℝ) ^ (d * n) * unitClamp t ≤ (hilbertCellIndex d n t : ℝ) + 1 := by
  simpa [val_hilbertCellIndex, show ((2 ^ (d * n) : ℕ) : ℝ) = (2 : ℝ) ^ (d * n) by push_cast; rfl]
    using min_floor_mul_bounds (N := 2 ^ (d * n)) Nat.one_le_two_pow (unitClamp_mem_Icc t)

private lemma floor_two_pow_mul_lt {k : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ⌊(2 : ℝ) ^ k * u⌋₊ < 2 ^ k := by
  rw [Nat.floor_lt (mul_nonneg (by positivity) hu0)]
  exact (mul_lt_mul_of_pos_left hu1 (by positivity)).trans_eq (by push_cast; ring)

/-- On `[p / 2 ^ (d * n), (p + 1) / 2 ^ (d * n))`, the discrete cell index equals `p`. -/
theorem hilbertCellIndex_of_mem_Ico {d n : ℕ} (p : Fin (2 ^ (d * n))) {t : ℝ}
    (ht : t ∈ Set.Ico ((p : ℝ) / (2 : ℝ) ^ (d * n)) (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n))) :
    hilbertCellIndex d n t = p := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d * n) := by positivity
  have hp_le : (p : ℝ) + 1 ≤ (2 : ℝ) ^ (d * n) := by
      exact_mod_cast (p.isLt : p.val + 1 ≤ 2 ^ (d * n))
  have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg _) hpos.le) ht.1
  ext
  rw [val_hilbertCellIndex, unitClamp_of_mem_Icc ⟨ht0, ht.2.le.trans ((div_le_one hpos).mpr hp_le)⟩,
    (Nat.floor_eq_iff (mul_nonneg hpos.le ht0)).mpr
      ⟨by linarith [(div_le_iff₀ hpos).mp ht.1], by linarith [(lt_div_iff₀ hpos).mp ht.2]⟩]
  exact Nat.min_eq_left (Nat.le_sub_one_of_lt p.isLt)

/-- Coarse-graining quotient law for `hilbertCellIndex` across levels `n ≤ m`. -/
theorem val_hilbertCellIndex_div {d n m : ℕ} (hnm : n ≤ m) (t : ℝ) :
    (hilbertCellIndex d m t).val / 2 ^ (d * (m - n)) = (hilbertCellIndex d n t).val := by
  set u := unitClamp t
  have hu0 : 0 ≤ u := unitClamp_nonneg t
  have hu1 : u ≤ 1 := unitClamp_le_one t
  set M := 2 ^ (d * (m - n))
  have hM_pos : 0 < M := Nat.two_pow_pos _
  have hpow_nat : 2 ^ (d * m) = M * 2 ^ (d * n) := by
    rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel hnm]
  rcases eq_or_lt_of_le hu1 with hu_eq | hu_lt
  · rw [← hilbertCellIndex_unitClamp d m t, ← hilbertCellIndex_unitClamp d n t]
    change (hilbertCellIndex d m u).val / M = (hilbertCellIndex d n u).val
    rw [hu_eq, val_hilbertCellIndex_one, val_hilbertCellIndex_one]
    have hN_pos : 1 ≤ 2 ^ (d * n) := Nat.one_le_two_pow
    have hdecomp : 2 ^ (d * m) - 1 = M * (2 ^ (d * n) - 1) + (M - 1) := by
      have : 2 ^ (d * m) = M * (2 ^ (d * n) - 1) + M := by
        calc
          2 ^ (d * m) = M * (2 ^ (d * n) - 1 + 1) := by rw [hpow_nat]; congr 1; omega
          _ = M * (2 ^ (d * n) - 1) + M := by ring
      omega
    rw [hdecomp, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (by omega), add_zero]
  · rw [val_hilbertCellIndex, val_hilbertCellIndex,
      Nat.min_eq_left (Nat.le_sub_one_of_lt (floor_two_pow_mul_lt hu0 hu_lt)),
      Nat.min_eq_left (Nat.le_sub_one_of_lt (floor_two_pow_mul_lt hu0 hu_lt))]
    set k := ⌊(2 : ℝ) ^ (d * n) * u⌋₊
    have hM_real : (2 : ℝ) ^ (d * m) * u = (M : ℝ) * ((2 : ℝ) ^ (d * n) * u) := by
      rw [show (2 : ℝ) ^ (d * m) = (M : ℝ) * (2 : ℝ) ^ (d * n) by exact_mod_cast hpow_nat,
        mul_assoc]
    have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hfl_lo : M * k ≤ ⌊(2 : ℝ) ^ (d * m) * u⌋₊ := Nat.le_floor (by
      rw [hM_real, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) hu0))
        hM_pos_real.le)
    have hfl_hi : ⌊(2 : ℝ) ^ (d * m) * u⌋₊ < M * (k + 1) := by
      rw [Nat.floor_lt (mul_nonneg (by positivity) hu0), hM_real]
      exact (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hM_pos_real).trans_eq
        (by push_cast; ring)
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM_pos).mpr
      (by simpa [mul_comm] using hfl_hi)))
      ((Nat.le_div_iff_mul_le hM_pos).mpr (by simpa [mul_comm] using hfl_lo))

/-- Dividing the level-`(n + 1)` cell index by `2 ^ d` recovers the level-`n` cell index. -/
@[grind =] theorem val_hilbertCellIndex_succ_div (d n : ℕ) (t : ℝ) :
    (hilbertCellIndex d (n + 1) t).val / 2 ^ d = (hilbertCellIndex d n t).val := by
  simpa using val_hilbertCellIndex_div (d := d) (Nat.le_succ n) t

private lemma hilbertCellIndex_sub_le_one {d n : ℕ} {x y : ℝ}
    (h : unitClamp x - unitClamp y < 1 / (2 : ℝ) ^ (d * n)) :
    (hilbertCellIndex d n x : ℤ) - (hilbertCellIndex d n y : ℤ) ≤ 1 := by
  have hmul : (2 : ℝ) ^ (d * n) * (unitClamp x - unitClamp y) < 1 :=
    (lt_div_iff₀' (by positivity)).mp h
  clear h
  obtain ⟨hx_lo, _⟩ := hilbertCellIndex_mul_bounds d n x
  obtain ⟨_, hy_hi⟩ := hilbertCellIndex_mul_bounds d n y
  have hlt : ((hilbertCellIndex d n x : ℕ) : ℝ) - ((hilbertCellIndex d n y : ℕ) : ℝ) < 2 := by
    linarith
  exact Int.le_of_lt_add_one (by exact_mod_cast hlt)

/-- Clamped parameters within `< 2 ^ (-(d * n))` map to equal or adjacent cell indices. -/
theorem abs_hilbertCellIndex_sub_le_one {d n : ℕ} {x y : ℝ}
    (hxy : |unitClamp x - unitClamp y| < 1 / (2 : ℝ) ^ (d * n)) :
    |(hilbertCellIndex d n x : ℤ) - (hilbertCellIndex d n y : ℤ)| ≤ 1 := by
  have hyx : unitClamp y - unitClamp x < 1 / (2 : ℝ) ^ (d * n) := by
    rw [abs_sub_comm] at hxy; exact (abs_lt.mp hxy).2
  exact abs_le.mpr ⟨by linarith [hilbertCellIndex_sub_le_one hyx],
    hilbertCellIndex_sub_le_one (abs_lt.mp hxy).2⟩

/-! ### Dyadic approximations, closed subcubes, and the continuous Hilbert curve -/

/-- Level-`n` dyadic approximation `s_{d, n} : ℝ → EuclideanSpace ℝ (Fin d)` of `hilbertCurve d`. -/
noncomputable def hilbertCurveApprox (d n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    ((hilbertDiscrete d n (hilbertCellIndex d n t) j : ℝ) + 1 / 2) / (2 : ℝ) ^ n

lemma hilbertCurveApprox_def (d n : ℕ) (t : ℝ) :
    hilbertCurveApprox d n t =
      WithLp.toLp 2 fun j ↦
        ((hilbertDiscrete d n (hilbertCellIndex d n t) j : ℝ) + 1 / 2) / (2 : ℝ) ^ n := by rfl

@[simp, grind =] lemma hilbertCurveApprox_apply (d n : ℕ) (t : ℝ) (j : Fin d) :
    hilbertCurveApprox d n t j =
      ((hilbertDiscrete d n (hilbertCellIndex d n t) j : ℝ) + 1 / 2) / (2 : ℝ) ^ n := by rfl

@[simp, grind =] lemma hilbertCurveApprox_unitClamp (d n : ℕ) (t : ℝ) :
    hilbertCurveApprox d n (unitClamp t) = hilbertCurveApprox d n t := by ext j; simp

/-- Closed level-`n` dyadic subcube `Q_{d, n}(p) ⊆ EuclideanSpace ℝ (Fin d)`. -/
def hilbertSubcube (d n : ℕ) (p : Fin (2 ^ (d * n))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ j : Fin d,
    z j ∈ Set.Icc ((hilbertDiscrete d n p j : ℝ) / (2 : ℝ) ^ n)
      (((hilbertDiscrete d n p j : ℝ) + 1) / (2 : ℝ) ^ n)}

lemma hilbertSubcube_def (d n : ℕ) (p : Fin (2 ^ (d * n))) :
    hilbertSubcube d n p =
      {z | ∀ j : Fin d,
        z j ∈ Set.Icc ((hilbertDiscrete d n p j : ℝ) / (2 : ℝ) ^ n)
          (((hilbertDiscrete d n p j : ℝ) + 1) / (2 : ℝ) ^ n)} := by rfl

@[simp, grind =]
lemma mem_hilbertSubcube {d n : ℕ} {p : Fin (2 ^ (d * n))} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ hilbertSubcube d n p ↔
      ∀ j : Fin d, z j ∈ Set.Icc ((hilbertDiscrete d n p j : ℝ) / (2 : ℝ) ^ n)
        (((hilbertDiscrete d n p j : ℝ) + 1) / (2 : ℝ) ^ n) := by rfl

/-- Every dyadic Hilbert subcube `Q_{d, n}(p)` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_hilbertSubcube (d n : ℕ) (p : Fin (2 ^ (d * n))) :
    IsClosed (hilbertSubcube d n p) := by
  rw [show hilbertSubcube d n p =
      ⋂ j : Fin d, (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) ⁻¹'
        Set.Icc ((hilbertDiscrete d n p j : ℝ) / (2 : ℝ) ^ n)
          (((hilbertDiscrete d n p j : ℝ) + 1) / (2 : ℝ) ^ n) by ext z; simp]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)

/-- Every dyadic Hilbert subcube `Q_{d, n}(p)` is contained in `[0, 1] ^ d`. -/
theorem hilbertSubcube_subset_unitCube (d n : ℕ) (p : Fin (2 ^ (d * n))) :
    hilbertSubcube d n p ⊆ {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} := by
  intro z hz j
  obtain ⟨hlo, hhi⟩ := mem_hilbertSubcube.mp hz j
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hc_le : (hilbertDiscrete d n p j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast ((hilbertDiscrete d n p j).isLt : (hilbertDiscrete d n p j).val + 1 ≤ 2 ^ n)
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hpos.le) hlo,
    hhi.trans ((div_le_one hpos).mpr hc_le)⟩

@[simp] lemma hilbertSubcube_level_zero (d : ℕ) (p : Fin (2 ^ (d * 0))) :
    hilbertSubcube d 0 p = {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} := by
  ext z; simp [hilbertSubcube_def]

/-- Continuous `d`-dimensional Hilbert curve `s_d : ℝ → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hilbertCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Filter.limUnder Filter.atTop fun n ↦ hilbertCurveApprox d n t

lemma hilbertCurve_def (d : ℕ) (t : ℝ) :
    hilbertCurve d t = Filter.limUnder Filter.atTop fun n ↦ hilbertCurveApprox d n t := by rfl

/-! ### Uniform convergence, subcube containment, and continuity
( (i)–(ii)) -/

private lemma val_hilbertDiscrete_cellIndex_div {d n m : ℕ} (hnm : n ≤ m) (t : ℝ) (j : Fin d) :
    (hilbertDiscrete d m (hilbertCellIndex d m t) j).val / 2 ^ (m - n) =
      (hilbertDiscrete d n (hilbertCellIndex d n t) j).val := by
  have hdiv := hilbertDiscrete_div_two_pow hnm (hilbertCellIndex d m t) j
  have hk_eq :
      (⟨(hilbertCellIndex d m t).val / 2 ^ (d * (m - n)), by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.mul_add,
          Nat.add_sub_of_le hnm]
        exact (hilbertCellIndex d m t).isLt⟩ : Fin (2 ^ (d * n))) = hilbertCellIndex d n t :=
    Fin.ext (val_hilbertCellIndex_div hnm t)
  rwa [hk_eq] at hdiv

/-- Exact Euclidean step norm between `s_{d, n + 1}(t)` and `s_{d, n}(t)`. -/
theorem norm_hilbertCurveApprox_succ_sub (d n : ℕ) (t : ℝ) :
    ‖hilbertCurveApprox d (n + 1) t - hilbertCurveApprox d n t‖ =
      Real.sqrt d / (2 * (2 : ℝ) ^ (n + 1)) := by
  have hcoord : ∀ j : Fin d,
      ‖(hilbertCurveApprox d (n + 1) t - hilbertCurveApprox d n t) j‖ ^ 2 =
        (1 / (2 * (2 : ℝ) ^ (n + 1))) ^ 2 := fun j ↦ by
    rw [PiLp.sub_apply, hilbertCurveApprox_apply, hilbertCurveApprox_apply, Real.norm_eq_abs,
      sq_abs]
    set a := (hilbertDiscrete d (n + 1) (hilbertCellIndex d (n + 1) t) j).val
    set b := (hilbertDiscrete d n (hilbertCellIndex d n t) j).val
    have hdiv : a / 2 = b := by
      simpa [show n + 1 - n = 1 by omega] using
        val_hilbertDiscrete_cellIndex_div (Nat.le_succ n) t j
    have hdm := (Nat.div_add_mod a 2).symm; rw [hdiv] at hdm
    have ha_real : (a : ℝ) = 2 * (b : ℝ) + ((a % 2 : ℕ) : ℝ) := by exact_mod_cast hdm
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rcases Nat.mod_two_eq_zero_or_one a with hmod | hmod <;>
      · change (((a : ℝ) + 1 / 2) / (2 : ℝ) ^ (n + 1) - ((b : ℝ) + 1 / 2) / (2 : ℝ) ^ n) ^ 2 = _
        rw [ha_real, hmod, hpow]; push_cast; field_simp; ring
  rw [EuclideanSpace.norm_eq]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring

/-- Pointwise convergence of `hilbertCurveApprox d n t` to `hilbertCurve d t` as `n → ∞`. -/
theorem tendsto_hilbertCurveApprox (d : ℕ) (t : ℝ) :
    Filter.Tendsto (fun n ↦ hilbertCurveApprox d n t) Filter.atTop (nhds (hilbertCurve d t)) := by
  have hcauchy : CauchySeq (fun n ↦ hilbertCurveApprox d n t) :=
    cauchySeq_of_le_geometric_two (C := Real.sqrt d / 2) fun n ↦ by
      rw [dist_comm, dist_eq_norm, norm_hilbertCurveApprox_succ_sub, pow_succ]
      exact le_of_eq (by ring)
  rw [hilbertCurve_def]; exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

/-- Explicit uniform tail bound between `hilbertCurve d t` and `hilbertCurveApprox d n t`. -/
theorem norm_hilbertCurve_sub_approx_le (d n : ℕ) (t : ℝ) :
    ‖hilbertCurve d t - hilbertCurveApprox d n t‖ ≤ Real.sqrt d / (2 * (2 : ℝ) ^ n) := by
  have hstep : ∀ m, dist (hilbertCurveApprox d m t) (hilbertCurveApprox d (m + 1) t) ≤
      (Real.sqrt d / 2) / 2 / (2 : ℝ) ^ m := fun m ↦ by
    rw [dist_comm, dist_eq_norm, norm_hilbertCurveApprox_succ_sub, pow_succ]
    exact le_of_eq (by ring)
  have hdist := dist_le_of_le_geometric_two_of_tendsto hstep (tendsto_hilbertCurveApprox d t) n
  rw [dist_comm, dist_eq_norm] at hdist; exact hdist.trans_eq (by ring)

/-- `hilbertCurveApprox d n` converges uniformly on `ℝ` to `hilbertCurve d` as `n → ∞`. -/
theorem tendstoUniformly_hilbertCurveApprox (d : ℕ) :
    TendstoUniformly (hilbertCurveApprox d) (hilbertCurve d) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt d / 2) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using Filter.Tendsto.const_mul (Real.sqrt d / 2) tendsto_one_half_pow
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn t
  rw [dist_eq_norm]
  exact (norm_hilbertCurve_sub_approx_le d n t).trans_lt
    (by rwa [show Real.sqrt d / (2 * (2 : ℝ) ^ n) = (Real.sqrt d / 2) * (1 / 2 : ℝ) ^ n by
      rw [one_div_pow]; ring])

@[simp, grind =] lemma hilbertCurve_unitClamp (d : ℕ) (t : ℝ) :
    hilbertCurve d (unitClamp t) = hilbertCurve d t := by
  rw [hilbertCurve_def, hilbertCurve_def]; simp_rw [hilbertCurveApprox_unitClamp]

/-- For `n ≤ m`, `hilbertCurveApprox d m t ∈ hilbertSubcube d n (hilbertCellIndex d n t)`. -/
theorem hilbertCurveApprox_mem_hilbertSubcube {d n m : ℕ} (hnm : n ≤ m) (t : ℝ) :
    hilbertCurveApprox d m t ∈ hilbertSubcube d n (hilbertCellIndex d n t) := by
  refine mem_hilbertSubcube.mpr fun j ↦ ?_; rw [hilbertCurveApprox_apply]
  set A := (hilbertDiscrete d m (hilbertCellIndex d m t) j).val
  set B := (hilbertDiscrete d n (hilbertCellIndex d n t) j).val
  have hdiv : A / 2 ^ (m - n) = B := val_hilbertDiscrete_cellIndex_div hnm t j
  have hdm := (Nat.div_add_mod A (2 ^ (m - n))).symm
  have hrem := Nat.mod_lt A (Nat.two_pow_pos (m - n)); rw [hdiv] at hdm
  have hlo_nat : 2 ^ (m - n) * B ≤ A := by omega
  have hhi_nat : A + 1 ≤ 2 ^ (m - n) * (B + 1) := by
    have : 2 ^ (m - n) * (B + 1) = 2 ^ (m - n) * B + 2 ^ (m - n) := by ring
    omega
  have hlo_real : (2 : ℝ) ^ (m - n) * (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hlo_nat
  have hhi_real : (A : ℝ) + 1 ≤ (2 : ℝ) ^ (m - n) * ((B : ℝ) + 1) := by exact_mod_cast hhi_nat
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnm]
  have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpos_n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨(div_le_div_iff₀ hpos_n hpos_m).mpr ?_, (div_le_div_iff₀ hpos_m hpos_n).mpr ?_⟩
  · rw [hpow]
    change (B : ℝ) * ((2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n) ≤ ((A : ℝ) + 1 / 2) * (2 : ℝ) ^ n
    nlinarith
  · rw [hpow]
    change ((A : ℝ) + 1 / 2) * (2 : ℝ) ^ n ≤
      ((B : ℝ) + 1) * ((2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n)
    nlinarith

/-- `hilbertCurve d t` belongs to `hilbertSubcube d n (hilbertCellIndex d n t)`. -/
theorem hilbertCurve_mem_hilbertSubcube_cellIndex (d n : ℕ) (t : ℝ) :
    hilbertCurve d t ∈ hilbertSubcube d n (hilbertCellIndex d n t) :=
  (isClosed_hilbertSubcube d n _).mem_of_tendsto (tendsto_hilbertCurveApprox d t)
    (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦ hilbertCurveApprox_mem_hilbertSubcube hm t⟩)

/-- Every value `hilbertCurve d t` belongs to the closed unit cube `[0, 1] ^ d`. -/
theorem hilbertCurve_mem_unitCube (d : ℕ) (t : ℝ) :
    hilbertCurve d t ∈ {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} :=
  hilbertSubcube_subset_unitCube d 0 (hilbertCellIndex d 0 t)
    (hilbertCurve_mem_hilbertSubcube_cellIndex d 0 t)

private lemma norm_sub_le_of_mem_adjacent_hilbertSubcubes {d n : ℕ}
    {px py : Fin (2 ^ (d * n))} (hadj : |(px : ℤ) - (py : ℤ)| ≤ 1)
    {zx zy : EuclideanSpace ℝ (Fin d)}
    (hzx : zx ∈ hilbertSubcube d n px) (hzy : zy ∈ hilbertSubcube d n py) :
    ‖zx - zy‖ ≤ Real.sqrt (d + 3) / (2 : ℝ) ^ n := by
  let δ : Fin d → ℤ := fun j ↦
    |((hilbertDiscrete d n px j).val : ℤ) - ((hilbertDiscrete d n py j).val : ℤ)|
  have hδ_nonneg : ∀ j, 0 ≤ δ j := fun j ↦ abs_nonneg _
  have hsum_le : ∑ j : Fin d, δ j ≤ 1 := by
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hcases : px.val = py.val ∨ px.val = py.val + 1 ∨ py.val = px.val + 1 := by
        rw [abs_le] at hadj; omega
      rcases hcases with heq | hxy | hyx
      · have hp : px = py := Fin.ext heq; dsimp only [δ]; simp [hp]
      · have hk : py.val + 1 < 2 ^ (d * n) := by rw [← hxy]; exact px.isLt
        have hp : px = ⟨py.val + 1, hk⟩ := Fin.ext hxy; dsimp only [δ]; rw [hp]
        exact le_of_eq (sum_abs_hilbertDiscrete_succ_sub hd1 hk)
      · have hk : px.val + 1 < 2 ^ (d * n) := by rw [← hyx]; exact py.isLt
        have hpy : py = ⟨px.val + 1, hk⟩ := Fin.ext hyx
        have hswap : ∑ j : Fin d, δ j =
            ∑ j : Fin d, |((hilbertDiscrete d n ⟨px.val + 1, hk⟩ j).val : ℤ) -
              ((hilbertDiscrete d n ⟨px.val, lt_trans (Nat.lt_succ_self _) hk⟩ j).val : ℤ)| :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp only [δ]; rw [hpy, abs_sub_comm]
        rw [hswap]; exact le_of_eq (sum_abs_hilbertDiscrete_succ_sub hd1 hk)
  have hcoord : ∀ j : Fin d, ‖(zx - zy) j‖ ^ 2 ≤ (((δ j : ℝ) + 1) / (2 : ℝ) ^ n) ^ 2 := fun j ↦ by
    obtain ⟨hx_lo, hx_hi⟩ := mem_hilbertSubcube.mp hzx j
    obtain ⟨hy_lo, hy_hi⟩ := mem_hilbertSubcube.mp hzy j
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set ax : ℝ := (hilbertDiscrete d n px j : ℝ); set ay : ℝ := (hilbertDiscrete d n py j : ℝ)
    have hx1 := (div_le_iff₀ hpos).mp hx_lo; have hx2 := (le_div_iff₀ hpos).mp hx_hi
    have hy1 := (div_le_iff₀ hpos).mp hy_lo; have hy2 := (le_div_iff₀ hpos).mp hy_hi
    have habs : |zx j - zy j| ≤ ((δ j : ℝ) + 1) / (2 : ℝ) ^ n := by
      rw [show (δ j : ℝ) = |ax - ay| by simp [δ, ax, ay], le_div_iff₀ hpos,
        show |zx j - zy j| * (2 : ℝ) ^ n = |zx j * (2 : ℝ) ^ n - zy j * (2 : ℝ) ^ n| by
          rw [← sub_mul, abs_mul, abs_of_pos hpos], abs_le]
      exact ⟨by linarith [neg_le_abs (ax - ay)], by linarith [le_abs_self (ax - ay)]⟩
    rw [PiLp.sub_apply, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hδ_sq : ∀ j : Fin d, (δ j : ℝ) ^ 2 = (δ j : ℝ) := fun j ↦ by
    have hle1 := (Finset.single_le_sum (fun i _ ↦ hδ_nonneg i) (Finset.mem_univ j)).trans hsum_le
    have h01 : δ j = 0 ∨ δ j = 1 := by have := hδ_nonneg j; omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hnorm_sq : ‖zx - zy‖ ^ 2 ≤ ((d : ℝ) + 3) / ((2 : ℝ) ^ n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin d, ‖(zx - zy) j‖ ^ 2
          ≤ ∑ j : Fin d, (((δ j : ℝ) + 1) / (2 : ℝ) ^ n) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j : Fin d, ((δ j : ℝ) ^ 2 + 2 * (δ j : ℝ) + 1)) / ((2 : ℝ) ^ n) ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow]; ring
      _ = (3 * (∑ j : Fin d, (δ j : ℝ)) + (d : ℝ)) / ((2 : ℝ) ^ n) ^ 2 := by
        congr 1; simp_rw [hδ_sq]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      _ ≤ ((d : ℝ) + 3) / ((2 : ℝ) ^ n) ^ 2 := div_le_div_of_nonneg_right
        (by linarith [show ∑ j : Fin d, (δ j : ℝ) ≤ 1 by exact_mod_cast hsum_le]) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity)] at hsqrt

private lemma norm_hilbertCurve_sub_le_of_abs_unitClamp_lt (d n : ℕ) {x y : ℝ}
    (hxy : |unitClamp x - unitClamp y| < 1 / (2 : ℝ) ^ (d * n)) :
    ‖hilbertCurve d x - hilbertCurve d y‖ ≤ Real.sqrt (d + 3) / (2 : ℝ) ^ n :=
  norm_sub_le_of_mem_adjacent_hilbertSubcubes (abs_hilbertCellIndex_sub_le_one hxy)
    (hilbertCurve_mem_hilbertSubcube_cellIndex d n x)
    (hilbertCurve_mem_hilbertSubcube_cellIndex d n y)

/-- The `d`-dimensional Hilbert curve `hilbertCurve d` is continuous. -/
@[fun_prop, continuity] theorem continuous_hilbertCurve (d : ℕ) : Continuous (hilbertCurve d) := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [show hilbertCurve 0 = fun _ ↦ 0 by funext t; ext j; exact j.elim0]; exact continuous_const
  · rw [Metric.continuous_iff]; intro x ε hε
    have htend : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (d + 3) * (1 / 2 : ℝ) ^ n)
        Filter.atTop (nhds 0) := by
      simpa using Filter.Tendsto.const_mul (Real.sqrt (d + 3)) tendsto_one_half_pow
    obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 ε hε).exists
    refine ⟨1 / (2 : ℝ) ^ (d * n), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy; rw [dist_eq_norm]
    exact (norm_hilbertCurve_sub_le_of_abs_unitClamp_lt d n
      ((abs_unitClamp_sub_le y x).trans_lt hy)).trans_lt
      (by rwa [show Real.sqrt (d + 3) / (2 : ℝ) ^ n = Real.sqrt (d + 3) * (1 / 2 : ℝ) ^ n by
        rw [one_div_pow]; ring])

/-- On `[p / 2 ^ (d * n), (p + 1) / 2 ^ (d * n)]`, `hilbertCurve d` maps into `hilbertSubcube`. -/
theorem hilbertCurve_mem_hilbertSubcube_of_mem_Icc {d n : ℕ} (p : Fin (2 ^ (d * n))) {t : ℝ}
    (ht : t ∈ Set.Icc ((p : ℝ) / (2 : ℝ) ^ (d * n)) (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n))) :
    hilbertCurve d t ∈ hilbertSubcube d n p := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · set seq : ℕ → ℝ := fun k ↦
      (((p : ℝ) + 1) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) / (2 : ℝ) ^ (d * n)
    have hseq_mem : ∀ k : ℕ, hilbertCurve d (seq k) ∈ hilbertSubcube d n p := fun k ↦ by
      have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
      have hk_le : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
        linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (n := k)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (d * n) := by positivity
      have hk_mem : seq k ∈
          Set.Ico ((p : ℝ) / (2 : ℝ) ^ (d * n)) (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n)) :=
        ⟨div_le_div_of_nonneg_right (by linarith) hpos.le,
          div_lt_div_of_pos_right (by linarith) hpos⟩
      simpa [hilbertCellIndex_of_mem_Ico p hk_mem] using
        hilbertCurve_mem_hilbertSubcube_cellIndex d n (seq k)
    have htend_half : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      simpa using Filter.Tendsto.const_mul (1 / 2 : ℝ) tendsto_one_half_pow
    have htend_seq : Filter.Tendsto seq Filter.atTop
        (nhds (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n))) := by
      simpa [seq] using ((tendsto_const_nhds (x := (p : ℝ) + 1)).sub htend_half).div_const
        ((2 : ℝ) ^ (d * n))
    exact (isClosed_hilbertSubcube d n p).mem_of_tendsto
      ((continuous_hilbertCurve d).continuousAt.tendsto.comp htend_seq)
      (Filter.Eventually.of_forall hseq_mem)
  · simpa [hilbertCellIndex_of_mem_Ico p ⟨ht.1, hlt⟩] using
      hilbertCurve_mem_hilbertSubcube_cellIndex d n t

/-- `hilbertCurve d` maps `[p / 2 ^ (d * n), (p + 1) / 2 ^ (d * n)]` onto `hilbertSubcube d n p`. -/
theorem image_hilbertCurve_dyadicInterval (d n : ℕ) (p : Fin (2 ^ (d * n))) :
    hilbertCurve d '' Set.Icc ((p : ℝ) / (2 : ℝ) ^ (d * n)) (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n)) =
      hilbertSubcube d n p := by
  refine Set.Subset.antisymm
    (by rintro _ ⟨t, ht, rfl⟩; exact hilbertCurve_mem_hilbertSubcube_of_mem_Icc p ht) fun z hz ↦ ?_
  set I := Set.Icc ((p : ℝ) / (2 : ℝ) ^ (d * n)) (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n))
  have happrox : ∀ k : ℕ, ∃ t ∈ I, ‖hilbertCurve d t - z‖ ≤ Real.sqrt d / (2 : ℝ) ^ (n + k) := by
    intro k; set m := n + k; have hnm : n ≤ m := Nat.le_add_right n k
    let y : Fin d → ℝ := fun j ↦ z j * (2 : ℝ) ^ n - (hilbertDiscrete d n p j : ℝ)
    have hy_mem : ∀ j, y j ∈ Set.Icc 0 1 := fun j ↦ by
      obtain ⟨hz_lo, hz_hi⟩ := mem_hilbertSubcube.mp hz j
      have hpos_n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact ⟨by linarith [(div_le_iff₀ hpos_n).mp hz_lo],
        by linarith [(le_div_iff₀ hpos_n).mp hz_hi]⟩
    let r : Fin d → ℕ := fun j ↦ min ⌊((2 ^ k : ℕ) : ℝ) * y j⌋₊ (2 ^ k - 1)
    have hr_lt : ∀ j, r j < 2 ^ k := fun j ↦
      lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
    let x : Fin d → Fin (2 ^ m) := fun j ↦ ⟨2 ^ k * (hilbertDiscrete d n p j).val + r j, by
      have hc : (hilbertDiscrete d n p j).val + 1 ≤ 2 ^ n := (hilbertDiscrete d n p j).isLt
      have hrj := hr_lt j
      have hmul : 2 ^ k * ((hilbertDiscrete d n p j).val + 1) ≤ 2 ^ m :=
        (Nat.mul_le_mul_left _ hc).trans_eq (by rw [← Nat.pow_add, add_comm])
      have : 2 ^ k * ((hilbertDiscrete d n p j).val + 1) =
          2 ^ k * (hilbertDiscrete d n p j).val + 2 ^ k := by ring
      omega⟩
    have hx_mem : ∀ j : Fin d, 2 ^ (m - n) * (hilbertDiscrete d n p j).val ≤ (x j).val ∧
        (x j).val < 2 ^ (m - n) * ((hilbertDiscrete d n p j).val + 1) := fun j ↦ by
      rw [Nat.add_sub_cancel_left n k]; have hrj := hr_lt j
      have : 2 ^ k * ((hilbertDiscrete d n p j).val + 1) =
          2 ^ k * (hilbertDiscrete d n p j).val + 2 ^ k := by ring
      exact ⟨Nat.le_add_right _ _, by dsimp only [x]; omega⟩
    obtain ⟨s, -, hs_eq⟩ := (hilbertDiscrete_subcube_bijOn hnm p).surjOn hx_mem
    set qk : Fin (2 ^ (d * m)) :=
      ⟨p.val * 2 ^ (d * (m - n)) + s.val, hilbertDiscrete_subcube_index_lt hnm p s⟩
    have hqk_eq : hilbertDiscrete d m qk = x := hs_eq
    set tk : ℝ := ((qk : ℝ) + 1 / 2) / (2 : ℝ) ^ (d * m)
    have hpos_dm : (0 : ℝ) < (2 : ℝ) ^ (d * m) := by positivity
    have hpos_dn : (0 : ℝ) < (2 : ℝ) ^ (d * n) := by positivity
    have htk_I : tk ∈ I := by
      have hpow_dm : (2 : ℝ) ^ (d * m) = (2 : ℝ) ^ (d * n) * (2 : ℝ) ^ (d * (m - n)) := by
        rw [← pow_add, ← mul_add, Nat.add_sub_of_le hnm]
      have hq_lo : (p : ℝ) * (2 : ℝ) ^ (d * (m - n)) ≤ (qk : ℝ) := by
        exact_mod_cast (Nat.le_add_right (p.val * 2 ^ (d * (m - n))) s.val)
      have hq_hi : (qk : ℝ) + 1 ≤ ((p : ℝ) + 1) * (2 : ℝ) ^ (d * (m - n)) := by
        have hs_lt : s.val + 1 ≤ 2 ^ (d * (m - n)) := s.isLt
        have : (p.val + 1) * 2 ^ (d * (m - n)) = p.val * 2 ^ (d * (m - n)) + 2 ^ (d * (m - n)) := by
          ring
        exact_mod_cast (by omega : p.val * 2 ^ (d * (m - n)) + s.val + 1 ≤ _)
      exact ⟨(div_le_div_iff₀ hpos_dn hpos_dm).mpr (by rw [hpow_dm]; nlinarith),
        (div_le_div_iff₀ hpos_dm hpos_dn).mpr (by rw [hpow_dm]; nlinarith)⟩
    have htk_sub : hilbertCurve d tk ∈ hilbertSubcube d m qk :=
      hilbertCurve_mem_hilbertSubcube_of_mem_Icc qk
        ⟨div_le_div_of_nonneg_right (by linarith) hpos_dm.le,
          div_le_div_of_nonneg_right (by linarith) hpos_dm.le⟩
    have hz_sub : z ∈ hilbertSubcube d m qk := mem_hilbertSubcube.mpr fun j ↦ by
      rw [hqk_eq]; have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      obtain ⟨hr_lo, hr_hi⟩ := min_floor_mul_bounds (N := 2 ^ k) Nat.one_le_two_pow (hy_mem j)
      have hzm : z j * (2 : ℝ) ^ m =
          (2 : ℝ) ^ k * (hilbertDiscrete d n p j : ℝ) + ((2 ^ k : ℕ) : ℝ) * y j := by
        dsimp only [y]; rw [show m = n + k from rfl, pow_add]; push_cast; ring
      have hx_cast : (x j : ℝ) = (2 : ℝ) ^ k * (hilbertDiscrete d n p j : ℝ) + (r j : ℝ) := by
        dsimp only [x]; push_cast; ring
      exact ⟨(div_le_iff₀ hpos_m).mpr (by linarith), (le_div_iff₀ hpos_m).mpr (by linarith)⟩
    refine ⟨tk, htk_I, (norm_le_sqrt_dim_mul_of_abs_le (d := d) (v := hilbertCurve d tk - z)
      (B := 1 / (2 : ℝ) ^ m) (by positivity) fun j ↦ ?_).trans_eq (by ring)⟩
    rw [PiLp.sub_apply]
    exact (abs_sub_le_of_mem_Icc (mem_hilbertSubcube.mp htk_sub j)
      (mem_hilbertSubcube.mp hz_sub j)).trans_eq (by ring)
  choose tSeq htSeq_mem htSeq_norm using happrox
  have htend_z : Filter.Tendsto (fun k ↦ hilbertCurve d (tSeq k)) Filter.atTop (nhds z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) htSeq_norm ?_
    have htend : Filter.Tendsto (fun k : ℕ ↦ (Real.sqrt d / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      simpa using Filter.Tendsto.const_mul (Real.sqrt d / (2 : ℝ) ^ n) tendsto_one_half_pow
    exact htend.congr fun k ↦ by rw [one_div_pow, pow_add]; ring
  exact (isCompact_Icc.image (continuous_hilbertCurve d)).isClosed.mem_of_tendsto htend_z
    (Filter.Eventually.of_forall fun k ↦ ⟨tSeq k, htSeq_mem k, rfl⟩)

/-- Space-filling surjectivity: `hilbertCurve d` maps `[0, 1]` onto `[0, 1] ^ d`. -/
theorem image_hilbertCurve_Icc (d : ℕ) :
    hilbertCurve d '' Set.Icc 0 1 = {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} := by
  simpa using image_hilbertCurve_dyadicInterval d 0 0

/-- `Set.SurjOn` formulation of space-filling surjectivity onto `[0, 1] ^ d`. -/
theorem surjOn_hilbertCurve_Icc (d : ℕ) :
    Set.SurjOn (hilbertCurve d) (Set.Icc 0 1)
      {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} := by
  rw [Set.SurjOn, image_hilbertCurve_Icc]

/-! ### Boundary values and `d = 1` smoothness -/

private lemma eq_of_abs_le_inv_two_pow {a b : ℝ} (h : ∀ n : ℕ, |a - b| ≤ 1 / (2 : ℝ) ^ n) :
    a = b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto tendsto_one_half_pow
    (Filter.Eventually.of_forall fun n ↦ by rw [one_div_pow]; exact h n)))

/-- At `t = 0`, the continuous Hilbert curve starts at the origin `0`. -/
@[simp, grind =] theorem hilbertCurve_zero (d : ℕ) : hilbertCurve d 0 = 0 := by
  ext j; rw [PiLp.zero_apply]; refine eq_of_abs_le_inv_two_pow fun n ↦ ?_
  have hmem := hilbertCurve_mem_hilbertSubcube_cellIndex d n 0
  rw [hilbertCellIndex_zero, mem_hilbertSubcube] at hmem; obtain ⟨hlo, hhi⟩ := hmem j
  simp only [hilbertDiscrete_zero, Pi.zero_apply, Fin.val_zero, Nat.cast_zero, zero_div,
    zero_add] at hlo hhi
  rwa [sub_zero, abs_of_nonneg hlo]

/-- For `d ≥ 1`, at `t = 1` the continuous Hilbert curve terminates at `(0, ..., 0, 1)`. -/
theorem hilbertCurve_one_apply {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    hilbertCurve d 1 j = if j.val = d - 1 then 1 else 0 := by
  refine eq_of_abs_le_inv_two_pow fun n ↦ ?_
  have hmem := mem_hilbertSubcube.mp (hilbertCurve_mem_hilbertSubcube_cellIndex d n 1) j
  have hidx : hilbertCellIndex d n 1 =
      ⟨2 ^ (d * n) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩ :=
    Fin.ext (val_hilbertCellIndex_one d n)
  rw [hidx] at hmem; obtain ⟨hlo, hhi⟩ := hmem
  change ((hilbertDiscrete d n _ j).val : ℝ) / (2 : ℝ) ^ n ≤ _ at hlo
  change _ ≤ (((hilbertDiscrete d n _ j).val : ℝ) + 1) / (2 : ℝ) ^ n at hhi
  rw [hilbertDiscrete_last (n := n) hd j] at hlo hhi
  have htarget : (if j.val = d - 1 then (1 : ℝ) else 0) ∈
      Set.Icc (((if j.val = d - 1 then 2 ^ n - 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ n)
        ((((if j.val = d - 1 then 2 ^ n - 1 else 0 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n) := by
    by_cases hj : j.val = d - 1
    · simp only [hj, ↓reduceIte]
      have h1 : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))
      exact ⟨(div_le_one (by positivity)).mpr (by linarith),
        le_of_eq (by rw [h1, div_self (by positivity)])⟩
    · simp only [hj, ↓reduceIte, Nat.cast_zero, zero_div, zero_add]
      exact ⟨le_rfl, by positivity⟩
  exact (abs_sub_le_of_mem_Icc ⟨hlo, hhi⟩ htarget).trans_eq (by ring)

/-- One-dimensional affine identity: `hilbertCurve 1 t j = t` for every `t ∈ [0, 1]`. -/
theorem hilbertCurve_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 1) (j : Fin 1) :
    hilbertCurve 1 t j = t := by
  refine eq_of_abs_le_inv_two_pow fun n ↦ ?_
  obtain ⟨hc_lo, hc_hi⟩ :=
    mem_hilbertSubcube.mp (hilbertCurve_mem_hilbertSubcube_cellIndex 1 n t) j
  obtain ⟨ht_lo, ht_hi⟩ := hilbertCellIndex_mul_bounds 1 n t
  rw [show (2 : ℝ) ^ (1 * n) = (2 : ℝ) ^ n by rw [one_mul], unitClamp_of_mem_Icc ht] at ht_lo ht_hi
  have hdisc : (hilbertDiscrete 1 n (hilbertCellIndex 1 n t) j : ℝ) =
      (hilbertCellIndex 1 n t : ℝ) := by
    exact_mod_cast hilbertDiscrete_one_apply n (hilbertCellIndex 1 n t) j
  rw [hdisc] at hc_lo hc_hi; have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact (abs_sub_le_of_mem_Icc ⟨hc_lo, hc_hi⟩
    ⟨(div_le_iff₀ hpos).mpr (by linarith), (le_div_iff₀ hpos).mpr (by linarith)⟩).trans_eq
    (by ring)

/-- The one-dimensional Hilbert curve `hilbertCurve 1` is `C^∞` smooth on `[0, 1]`. -/
theorem contDiffOn_hilbertCurve_one : ContDiffOn ℝ ⊤ (hilbertCurve 1) (Set.Icc 0 1) :=
  (PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).contDiffOn.congr fun _ ht ↦
    PiLp.ext fun j ↦ hilbertCurve_one_of_mem_Icc ht j

/-- The one-dimensional Hilbert curve `hilbertCurve 1` is differentiable on `[0, 1]`. -/
theorem differentiableOn_hilbertCurve_one : DifferentiableOn ℝ (hilbertCurve 1) (Set.Icc 0 1) :=
  contDiffOn_hilbertCurve_one.differentiableOn (by simp)

/-- `hilbertCurve 1` is differentiable at every interior point `t ∈ (0, 1)`. -/
theorem differentiableAt_hilbertCurve_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ (hilbertCurve 1) t :=
  (differentiableOn_hilbertCurve_one t (Set.Ioo_subset_Icc_self ht)).differentiableAt
    (Icc_mem_nhds ht.1 ht.2)

/-! ### Zumbusch `1 / d`-Hölder bound and optimality -/

/-- Zumbusch's `1 / d`-Hölder locality bound for `hilbertCurve d` on `[0, 1]`. -/
theorem norm_hilbertCurve_sub_le_of_mem_Icc {d : ℕ} (hd : 1 ≤ d) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ‖hilbertCurve d x - hilbertCurve d y‖ ≤
      2 * Real.sqrt (d + 3) * |x - y| ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set u := |x - y|
  have hu_le_one : u ≤ 1 := (abs_sub_le_of_mem_Icc hx hy).trans_eq (by ring)
  rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hu_zero | hu_pos
  · rw [sub_eq_zero.mp (abs_eq_zero.mp hu_zero.symm), sub_self, norm_zero]; positivity
  · rcases eq_or_lt_of_le hu_le_one with hu_one | hu_lt_one
    · have hnorm_le : ‖hilbertCurve d x - hilbertCurve d y‖ ≤ Real.sqrt d := by
        simpa using norm_le_sqrt_dim_mul_of_abs_le (d := d)
          (v := hilbertCurve d x - hilbertCurve d y) (B := 1) zero_le_one fun j ↦ by
            rw [PiLp.sub_apply]
            exact (abs_sub_le_of_mem_Icc (hilbertCurve_mem_unitCube d x j)
              (hilbertCurve_mem_unitCube d y j)).trans_eq (by ring)
      rw [hu_one, Real.one_rpow, mul_one]
      linarith [Real.sqrt_le_sqrt (by linarith : (d : ℝ) ≤ d + 3), Real.sqrt_nonneg (d + 3)]
    · classical
      have hex : ∃ m : ℕ, 1 / (2 : ℝ) ^ (d * m) ≤ u := by
        have hpow_lt : (1 / (2 : ℝ) ^ d) < 1 := by
          rw [div_lt_one (by positivity)]
          exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd : 2 ^ 1 ≤ 2 ^ d)
        obtain ⟨m, hm⟩ := ((tendsto_order.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpow_lt)).2 u hu_pos).exists
        exact ⟨m, hm.le.trans_eq' (by rw [one_div_pow, pow_mul])⟩
      set m := Nat.find hex; have hm_spec : 1 / (2 : ℝ) ^ (d * m) ≤ u := Nat.find_spec hex
      have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, mul_zero, pow_zero, div_one] at hm_spec; linarith
      obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
      have hlo : 1 / (2 : ℝ) ^ (d * (n + 1)) ≤ u := by rwa [← hn_eq]
      have hhi : u < 1 / (2 : ℝ) ^ (d * n) := by
        by_contra! hle; exact Nat.find_min hex (by omega : n < m) hle
      have hclamp_lt : |unitClamp x - unitClamp y| < 1 / (2 : ℝ) ^ (d * n) := by
        rwa [unitClamp_of_mem_Icc hx, unitClamp_of_mem_Icc hy]
      have hstep : ‖hilbertCurve d x - hilbertCurve d y‖ ≤
          Real.sqrt (d + 3) * (1 / (2 : ℝ) ^ n) := by
        simpa [div_eq_mul_inv] using norm_hilbertCurve_sub_le_of_abs_unitClamp_lt d n hclamp_lt
      have hrpow_base : 1 / (2 : ℝ) ^ (n + 1) ≤ u ^ (1 / (d : ℝ)) := by
        rw [← show (1 / (2 : ℝ) ^ (d * (n + 1))) ^ (1 / (d : ℝ)) = 1 / (2 : ℝ) ^ (n + 1) by
          rw [show 1 / (2 : ℝ) ^ (d * (n + 1)) = (1 / (2 : ℝ) ^ (n + 1)) ^ (d : ℝ) by
            rw [Real.rpow_natCast, one_div_pow, ← pow_mul, mul_comm],
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one]]
        exact Real.rpow_le_rpow (by positivity) hlo (by positivity)
      have htwo_pow : 1 / (2 : ℝ) ^ n ≤ 2 * u ^ (1 / (d : ℝ)) := by
        linarith [show 1 / (2 : ℝ) ^ n = 2 * (1 / (2 : ℝ) ^ (n + 1)) by rw [pow_succ]; ring]
      exact (hstep.trans (mul_le_mul_of_nonneg_left htwo_pow (Real.sqrt_nonneg _))).trans_eq
        (by ring)

/-- Global Zumbusch `1 / d`-Hölder bound for `hilbertCurve d` across all `x, y ∈ ℝ`. -/
theorem norm_hilbertCurve_sub_le {d : ℕ} (hd : 1 ≤ d) (x y : ℝ) :
    ‖hilbertCurve d x - hilbertCurve d y‖ ≤
      2 * Real.sqrt (d + 3) * |x - y| ^ (1 / (d : ℝ)) := by
  rw [← hilbertCurve_unitClamp d x, ← hilbertCurve_unitClamp d y]
  exact (norm_hilbertCurve_sub_le_of_mem_Icc hd (unitClamp_mem_Icc x)
    (unitClamp_mem_Icc y)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_unitClamp_sub_le x y) (by positivity))
      (by positivity))

/-- Optimality of the Hölder exponent `1 / d`: for `d ≥ 1` and `α > 1 / d`, no `α`-Hölder map on
`[0, 1]` can cover `[0, 1] ^ d`. -/
theorem not_exists_holder_gt_inv_dim_surjOn {d : ℕ} (hd : 1 ≤ d) {α C : ℝ}
    (hα : 1 / (d : ℝ) < α) :
    ¬ ∃ f : ℝ → EuclideanSpace ℝ (Fin d),
      {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Set.Icc 0 1} ⊆ f '' Set.Icc 0 1 ∧
        ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, ‖f x - f y‖ ≤ C * |x - y| ^ α := by
  rintro ⟨f, hsurj, hhold⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  have hdα_gt : 1 < (d : ℝ) * α := (div_lt_iff₀' hd_pos).mp hα
  have hC_nonneg : 0 ≤ C := by
    have h01 := hhold 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    linarith [norm_nonneg (f 0 - f 1), show C * |(0 : ℝ) - 1| ^ α = C by simp [Real.one_rpow]]
  have hbound_K : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ^ ((d : ℝ) * α - 1) ≤ 2 * C := by
    intro K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    let G := Fin d → Fin (2 * K + 1)
    let v : G → EuclideanSpace ℝ (Fin d) := fun g ↦
      WithLp.toLp 2 fun j ↦ (g j : ℝ) / (2 * (K : ℝ))
    have hv_mem : ∀ g : G, v g ∈ f '' Set.Icc 0 1 := fun g ↦ hsurj fun j ↦
      ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).mpr
        (by exact_mod_cast (Nat.le_of_lt_succ (g j).isLt : (g j).val ≤ 2 * K))⟩
    choose τ hτ_mem hτ_eq using hv_mem
    set M := K ^ d; have hM_pos : 1 ≤ M := Nat.one_le_pow d K hK
    let bin : G → Fin M := fun g ↦ ⟨min ⌊(M : ℝ) * τ g⌋₊ (M - 1),
      lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM_pos Nat.one_pos)⟩
    have hcard_lt : Fintype.card (Fin M) < Fintype.card G := by
      simp only [Fintype.card_fin, G, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
      exact Nat.pow_lt_pow_left (by omega : K < 2 * K + 1) (by omega : d ≠ 0)
    obtain ⟨g₁, g₂, hne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard_lt
    obtain ⟨hb₁_lo, hb₁_hi⟩ := min_floor_mul_bounds hM_pos (hτ_mem g₁)
    obtain ⟨hb₂_lo, hb₂_hi⟩ := min_floor_mul_bounds hM_pos (hτ_mem g₂)
    have hbin_val : min ⌊(M : ℝ) * τ g₁⌋₊ (M - 1) = min ⌊(M : ℝ) * τ g₂⌋₊ (M - 1) :=
      congr_arg Fin.val hbin_eq
    rw [← hbin_val] at hb₂_lo hb₂_hi
    have hτ_dist : |τ g₁ - τ g₂| ≤ 1 / (M : ℝ) := by
      have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hM_dist : |(M : ℝ) * τ g₁ - (M : ℝ) * τ g₂| ≤ 1 :=
        (abs_sub_le_of_mem_Icc ⟨hb₁_lo, hb₁_hi⟩ ⟨hb₂_lo, hb₂_hi⟩).trans_eq (by ring)
      rw [← mul_sub, abs_mul, abs_of_pos hM_real_pos] at hM_dist
      exact (le_div_iff₀' hM_real_pos).mpr hM_dist
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    have hcoord_ge : 1 / (2 * (K : ℝ)) ≤ ‖v g₁ - v g₂‖ := by
      have hne_val : (g₁ j₀).val ≠ (g₂ j₀).val := fun h ↦ hj₀ (Fin.ext h)
      have hdiff_ge : (1 : ℝ) ≤ |(g₁ j₀ : ℝ) - (g₂ j₀ : ℝ)| := by
        exact_mod_cast (by rw [le_abs]; omega : (1 : ℤ) ≤ |((g₁ j₀).val : ℤ) - ((g₂ j₀).val : ℤ)|)
      refine (div_le_div_of_nonneg_right hdiff_ge (by positivity)).trans
        ((le_of_eq ?_).trans (PiLp.norm_apply_le (v g₁ - v g₂) j₀))
      rw [PiLp.sub_apply, Real.norm_eq_abs]; dsimp only [v, PiLp.toLp_apply]
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
    have hM_rpow : (1 / (M : ℝ)) ^ α = 1 / (K : ℝ) ^ ((d : ℝ) * α) := by
      rw [Real.div_rpow zero_le_one (Nat.cast_nonneg M), Real.one_rpow,
        show (M : ℝ) = (K : ℝ) ^ (d : ℝ) by rw [Real.rpow_natCast]; push_cast [M]; rfl,
        ← Real.rpow_mul hK_pos.le]
    have hstep : 1 / (2 * (K : ℝ)) ≤ C * (1 / (K : ℝ) ^ ((d : ℝ) * α)) := by
      refine (by rwa [hτ_eq g₁, hτ_eq g₂] : 1 / (2 * (K : ℝ)) ≤ ‖f (τ g₁) - f (τ g₂)‖).trans
        ((hhold _ (hτ_mem g₁) _ (hτ_mem g₂)).trans ?_)
      rw [← hM_rpow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hτ_dist hα_pos.le) hC_nonneg
    have hKdα_pos : (0 : ℝ) < (K : ℝ) ^ ((d : ℝ) * α) := Real.rpow_pos_of_pos hK_pos _
    have hcross : (K : ℝ) ^ ((d : ℝ) * α) ≤ 2 * C * (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hstep hKdα_pos.le
      rw [one_div_mul_eq_div, show C * (1 / (K : ℝ) ^ ((d : ℝ) * α)) *
        (K : ℝ) ^ ((d : ℝ) * α) = C by field_simp] at h1
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp h1]
    rw [show (d : ℝ) * α = ((d : ℝ) * α - 1) + 1 by ring, Real.rpow_add hK_pos,
      Real.rpow_one] at hcross
    exact le_of_mul_le_mul_right hcross hK_pos
  set β := (d : ℝ) * α - 1
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < β))) (2 * C + 1)).exists
  have hKm := hbound_K (2 ^ m) Nat.one_le_two_pow
  have hpow_eq : ((2 ^ m : ℕ) : ℝ) ^ β = ((2 : ℝ) ^ β) ^ m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  linarith

/-! ### Nowhere differentiability and `d = 1` sharpness
-/

/-- For `d ≥ 2` and `t ∈ [0, 1]`, `hilbertCurve d` is not differentiable within `[0, 1]` at `t`. -/
theorem not_differentiableWithinAt_hilbertCurve_Icc {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : ¬ DifferentiableWithinAt ℝ (hilbertCurve d) (Set.Icc 0 1) t := by
  intro hdiff
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hdiff.isBigO_sub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hM
  set M' := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlip : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |τ - t| < δ →
      ‖hilbertCurve d τ - hilbertCurve d t‖ ≤ M' * |τ - t| := fun τ hτ_mem hτ_dist ↦ by
    have hle : ‖hilbertCurve d τ - hilbertCurve d t‖ ≤ M * ‖τ - t‖ :=
      hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hτ_mem⟩
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _))
  obtain ⟨n, hn_δ, hn_M⟩ := (((tendsto_order.mp tendsto_one_half_pow).2 δ hδ_pos).and
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      (2 * M' + 1))).exists
  set p := hilbertCellIndex d n t
  obtain ⟨hp_lo, hp_hi⟩ := hilbertCellIndex_mul_bounds d n t
  rw [unitClamp_of_mem_Icc ht] at hp_lo hp_hi
  have hpos_dn : (0 : ℝ) < (2 : ℝ) ^ (d * n) := by positivity
  have ht_dyadic :
      t ∈ Set.Icc ((p : ℝ) / (2 : ℝ) ^ (d * n)) (((p : ℝ) + 1) / (2 : ℝ) ^ (d * n)) :=
    ⟨(div_le_iff₀ hpos_dn).mpr (by linarith), (le_div_iff₀ hpos_dn).mpr (by linarith)⟩
  have ht_sub := hilbertCurve_mem_hilbertSubcube_cellIndex d n t; let j₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨hc_lo, hc_hi⟩ := mem_hilbertSubcube.mp ht_sub j₀
  set a := (hilbertDiscrete d n p j₀ : ℝ) / (2 : ℝ) ^ n
  set b := ((hilbertDiscrete d n p j₀ : ℝ) + 1) / (2 : ℝ) ^ n
  have hba : b - a = 1 / (2 : ℝ) ^ n := by dsimp only [a, b]; ring
  have hw_exists : ∃ w ∈ Set.Icc a b, 1 / (2 * (2 : ℝ) ^ n) ≤ |w - hilbertCurve d t j₀| := by
    by_cases hmid : hilbertCurve d t j₀ ≤ (a + b) / 2
    · refine ⟨b, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [show 1 / (2 * (2 : ℝ) ^ n) = (b - a) / 2 by rw [hba]; ring, abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩
      rw [show 1 / (2 * (2 : ℝ) ^ n) = (b - a) / 2 by rw [hba]; ring, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨w, hw_mem, hw_far⟩ := hw_exists
  let z : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j ↦ if j = j₀ then w else hilbertCurve d t j
  have hz_mem : z ∈ hilbertSubcube d n p := mem_hilbertSubcube.mpr fun j ↦ by
    dsimp only [z, PiLp.toLp_apply]
    by_cases hj : j = j₀
    · subst hj; simpa [a, b] using hw_mem
    · simp only [hj, ↓reduceIte]; exact mem_hilbertSubcube.mp ht_sub j
  rw [← image_hilbertCurve_dyadicInterval d n p] at hz_mem; obtain ⟨τ, hτ_dyadic, hτ_eq⟩ := hz_mem
  have hτ_Icc : τ ∈ Set.Icc 0 1 :=
    ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hpos_dn.le) hτ_dyadic.1,
      hτ_dyadic.2.trans ((div_le_one hpos_dn).mpr (by exact_mod_cast (p.isLt : p.val + 1 ≤ _)))⟩
  have hτ_dist_le : |τ - t| ≤ 1 / (2 : ℝ) ^ (d * n) :=
    (abs_sub_le_of_mem_Icc hτ_dyadic ht_dyadic).trans_eq (by ring)
  have hinv_dn_le : 1 / (2 : ℝ) ^ (d * n) ≤ (1 / 2 : ℝ) ^ n := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left n (by omega)))
  have hnorm_ge : 1 / (2 * (2 : ℝ) ^ n) ≤ ‖hilbertCurve d τ - hilbertCurve d t‖ := by
    refine hw_far.trans ((le_of_eq ?_).trans
      ((PiLp.norm_apply_le (z - hilbertCurve d t) j₀).trans_eq (by rw [hτ_eq])))
    rw [PiLp.sub_apply, Real.norm_eq_abs]; dsimp only [z, PiLp.toLp_apply]; simp
  have hchain : 1 / (2 * (2 : ℝ) ^ n) ≤ M' * (1 / (2 : ℝ) ^ (d * n)) :=
    hnorm_ge.trans ((hlip τ hτ_Icc ((hτ_dist_le.trans hinv_dn_le).trans_lt hn_δ)).trans
      (mul_le_mul_of_nonneg_left hτ_dist_le hM'_pos.le))
  have hpow_split : (2 : ℝ) ^ (d * n) = (2 : ℝ) ^ ((d - 1) * n) * (2 : ℝ) ^ n := by
    have hmul_eq : d * n = (d - 1) * n + n := by
      calc
        d * n = (d - 1 + 1) * n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
        _ = (d - 1) * n + n := by ring
    rw [hmul_eq, pow_add]
  have hpow_ge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((d - 1) * n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left n (by omega))
  have hmul_chain := mul_le_mul_of_nonneg_right hchain
    (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (d * n))
  have hlhs : 1 / (2 * (2 : ℝ) ^ n) * (2 * (2 : ℝ) ^ (d * n)) = (2 : ℝ) ^ ((d - 1) * n) := by
    rw [hpow_split]; field_simp
  have hrhs : M' * (1 / (2 : ℝ) ^ (d * n)) * (2 * (2 : ℝ) ^ (d * n)) = 2 * M' := by field_simp
  linarith

/-- For `d ≥ 2` and every `t ∈ [0, 1]`, `hilbertCurve d` is not differentiable at `t`. -/
theorem not_differentiableAt_hilbertCurve {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : ¬ DifferentiableAt ℝ (hilbertCurve d) t :=
  fun h ↦ not_differentiableWithinAt_hilbertCurve_Icc hd ht h.differentiableWithinAt

/-- At any `t ∈ [0, 1]`, `hilbertCurve d` is differentiable within `[0, 1]` at `t` iff `d ≤ 1`. -/
theorem differentiableWithinAt_hilbertCurve_Icc_iff {d : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    DifferentiableWithinAt ℝ (hilbertCurve d) (Set.Icc 0 1) t ↔ d ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · by_contra! hd; exact not_differentiableWithinAt_hilbertCurve_Icc hd ht h
  · have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [show hilbertCurve 0 = fun _ ↦ 0 by funext s; ext j; exact j.elim0]
      exact differentiableWithinAt_const 0
    · exact differentiableOn_hilbertCurve_one t ht

/-- `hilbertCurve d` is differentiable on `[0, 1]` if and only if `d ≤ 1`. -/
theorem differentiableOn_hilbertCurve_Icc_iff (d : ℕ) :
    DifferentiableOn ℝ (hilbertCurve d) (Set.Icc 0 1) ↔ d ≤ 1 :=
  ⟨fun h ↦ (differentiableWithinAt_hilbertCurve_Icc_iff ⟨le_rfl, zero_le_one⟩).mp
      (h 0 ⟨le_rfl, zero_le_one⟩),
    fun hd _ ht ↦ (differentiableWithinAt_hilbertCurve_Icc_iff ht).mpr hd⟩

/-- Sharpness witness contrasting `d = 1` differentiability with `d = 2` nowhere differentiability
on `[0, 1]`. -/
theorem differentiableOn_hilbertCurve_one_and_not_two :
    DifferentiableOn ℝ (hilbertCurve 1) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ DifferentiableWithinAt ℝ (hilbertCurve 2) (Set.Icc 0 1) t :=
  ⟨differentiableOn_hilbertCurve_one,
    fun _ ht ↦ not_differentiableWithinAt_hilbertCurve_Icc (by decide : 2 ≤ 2) ht⟩

end PaperLib.HilbertCurve
