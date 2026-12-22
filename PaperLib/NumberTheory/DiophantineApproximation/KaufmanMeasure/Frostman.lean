module

public import PaperLib.NumberTheory.DiophantineApproximation.KaufmanMeasure.Construction
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Kaufman Block Words, Stopping-Cut Disintegration, and Frostman Bounds

This module develops finite block-word continuants `kaufmanWordDen` / `kaufmanWordDenPrev`,
Möbius cylinder parameterizations `kaufmanWordParam`, block cylinder probabilities
`kaufmanWordProb`, the prefix-free stopping cut `kaufmanStoppingCut`, self-similar integral
disintegration, Frostman ball and interval bounds, and Euclidean continuant-pair injectivity for
Kaufman's continued-fraction block measure, under standard Lean axioms.

## Main definitions

- `PaperLib.DiophantineApproximation.kaufmanWordSeq`,
  `PaperLib.DiophantineApproximation.kaufmanWordDen`,
  `PaperLib.DiophantineApproximation.kaufmanWordDenPrev`,
  `PaperLib.DiophantineApproximation.kaufmanWordParam`: finite block-word continuant denominators
  and Möbius cylinder parameterizations.
- `PaperLib.DiophantineApproximation.kaufmanBlockCyl`,
  `PaperLib.DiophantineApproximation.kaufmanWordProb`,
  `PaperLib.DiophantineApproximation.kaufmanScaleFactor`,
  `PaperLib.DiophantineApproximation.kaufmanStoppingCut`: block cylinder sets, product
  probabilities, scale factor, and prefix-free stopping cuts.

## Main results

- `PaperLib.DiophantineApproximation.exists_forall_ge_kaufmanWordProb_le`,
  `PaperLib.DiophantineApproximation.exists_halfLen_kaufmanWordProb_le`: uniform
  exponential-to-continuant decay `kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')`.
- `PaperLib.DiophantineApproximation.integral_kaufmanMeasure_eq_sum_stoppingCut`: self-similar
  stopping-cut disintegration of integrals against `kaufmanMeasure ℓ`.
- `PaperLib.DiophantineApproximation.isFrostmanMeasure_kaufmanMeasure`,
  `PaperLib.DiophantineApproximation.toReal_kaufmanMeasure_Icc_le`: Frostman ball and interval
  regularity bounds.
- `PaperLib.DiophantineApproximation.kaufman_wordDen_pair_ne_of_ne`: Euclidean continuant-pair
  injectivity on non-empty block words.

## References

- R. Kaufman, *Continued fractions and Fourier transforms*, Mathematika **27** (1980), no. 2,
  262–267. DOI: `10.1112/s0025579300010147`.
- W. M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in Math.
  **1467**, Springer, 1991. DOI: `10.1007/bfb0098246`.
* Eduard Stefanescu, *The dispersion of dilated lacunary sequences, with applications in
  multiplicative Diophantine approximation*, arXiv:2406.19802 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Finset Function GenContFract MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.DiophantineApproximation

/-! ### Finite Block Words, Cylinder Masses, and Parameterization Derivatives -/

/-- `1`-indexed continued-fraction sequence extending a finite block word `u : List (CFBlock ℓ)`
by `2` past `u.length * (2 * ℓ)`. -/
def kaufmanWordSeq {ℓ : ℕ} (u : List (CFBlock ℓ)) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      if hℓ : 0 < 2 * ℓ then
        if hu : j / (2 * ℓ) < u.length then
          (u[j / (2 * ℓ)]).digit ⟨j % (2 * ℓ), Nat.mod_lt j hℓ⟩
        else 2
      else 2

theorem kaufmanWordSeq_def {ℓ : ℕ} (u : List (CFBlock ℓ)) (n : ℕ) :
    kaufmanWordSeq u n =
      match n with
      | 0 => 0
      | j + 1 =>
          if hℓ : 0 < 2 * ℓ then
            if hu : j / (2 * ℓ) < u.length then
              (u[j / (2 * ℓ)]).digit ⟨j % (2 * ℓ), Nat.mod_lt j hℓ⟩
            else 2
          else 2 := by
  cases n <;> rfl

@[simp, grind =]
theorem kaufmanWordSeq_zero {ℓ : ℕ} (u : List (CFBlock ℓ)) : kaufmanWordSeq u 0 = 0 := by rfl

@[simp, grind =]
theorem kaufmanWordSeq_succ {ℓ : ℕ} (u : List (CFBlock ℓ)) (j : ℕ) :
    kaufmanWordSeq u (j + 1) =
      if hℓ : 0 < 2 * ℓ then
        if hu : j / (2 * ℓ) < u.length then
          (u[j / (2 * ℓ)]).digit ⟨j % (2 * ℓ), Nat.mod_lt j hℓ⟩
        else 2
      else 2 := by rfl

theorem kaufmanWordSeq_one_le {ℓ : ℕ} (u : List (CFBlock ℓ)) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ kaufmanWordSeq u n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [kaufmanWordSeq_succ]
  split_ifs
  · exact (u[j / (2 * ℓ)]).one_le_digit _
  · decide
  · decide

theorem kaufmanWordSeq_one_eq_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u : List (CFBlock ℓ)}
    (hu : 1 ≤ u.length) : kaufmanWordSeq u 1 = 2 := by
  have hpos : 0 < 2 * ℓ := by omega
  have h0 : 0 / (2 * ℓ) < u.length := by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hu
  rw [show (1 : ℕ) = 0 + 1 from rfl, kaufmanWordSeq_succ, dite_eq_left hpos, dite_eq_left h0]
  exact (u[0 / (2 * ℓ)]).digit_eq_two_of_val_zero (by simp)

private lemma kaufmanWordSeq_append_left {ℓ : ℕ} (u v : List (CFBlock ℓ)) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ u.length * (2 * ℓ)) :
    kaufmanWordSeq (u ++ v) j = kaufmanWordSeq u j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [kaufmanWordSeq_succ, kaufmanWordSeq_succ]
  by_cases hpos : 0 < 2 * ℓ
  · have hk_lt : k / (2 * ℓ) < u.length := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hk_lt' : k / (2 * ℓ) < (u ++ v).length := by simp; omega
    rw [dite_eq_left hpos, dite_eq_left hpos, dite_eq_left hk_lt', dite_eq_left hk_lt]
    simp [List.getElem_append_left hk_lt]
  · rw [dite_eq_right hpos, dite_eq_right hpos]

private lemma kaufmanWordSeq_append_singleton_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (u : List (CFBlock ℓ)) (b : CFBlock ℓ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * ℓ) :
    kaufmanWordSeq (u ++ [b]) (u.length * (2 * ℓ) + i) = kaufmanBlockSeq b i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hpos : 0 < 2 * ℓ := by omega
  have hk_lt : k < 2 * ℓ := by omega
  have hadd : u.length * (2 * ℓ) + (k + 1) = (u.length * (2 * ℓ) + k) + 1 := by omega
  have hdiv : (u.length * (2 * ℓ) + k) / (2 * ℓ) = u.length := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hk_lt, Nat.zero_add]
  have hmod : (u.length * (2 * ℓ) + k) % (2 * ℓ) = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_lt]
  have hlen : (u.length * (2 * ℓ) + k) / (2 * ℓ) < (u ++ [b]).length := by simp [hdiv]
  rw [hadd, kaufmanWordSeq_succ, kaufmanBlockSeq_succ_of_lt b hk_lt,
    dite_eq_left hpos, dite_eq_left hlen]
  have hget : (u ++ [b])[(u.length * (2 * ℓ) + k) / (2 * ℓ)] = b := by simp [hdiv]
  have hfin : (⟨(u.length * (2 * ℓ) + k) % (2 * ℓ), Nat.mod_lt _ hpos⟩ : Fin (2 * ℓ)) =
      ⟨k, hk_lt⟩ := Fin.ext hmod
  rw [hget, hfin]

/-- Continuant denominator `q_{u.length * (2 * ℓ)}(u)` of a block word `u`. -/
def kaufmanWordDen {ℓ : ℕ} (u : List (CFBlock ℓ)) : ℕ :=
  cfDenSeq (kaufmanWordSeq u) (u.length * (2 * ℓ))

theorem kaufmanWordDen_def {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanWordDen u = cfDenSeq (kaufmanWordSeq u) (u.length * (2 * ℓ)) := by rfl

@[simp, grind =]
theorem kaufmanWordDen_nil {ℓ : ℕ} : kaufmanWordDen ([] : List (CFBlock ℓ)) = 1 := by
  rw [kaufmanWordDen_def, List.length_nil, Nat.zero_mul, cfDenSeq_zero]

/-- Previous continuant denominator `q_{u.length * (2 * ℓ) - 1}(u)` of a block word `u`. -/
def kaufmanWordDenPrev {ℓ : ℕ} (u : List (CFBlock ℓ)) : ℕ :=
  cfDenPrev (kaufmanWordSeq u) (u.length * (2 * ℓ))

theorem kaufmanWordDenPrev_def {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanWordDenPrev u = cfDenPrev (kaufmanWordSeq u) (u.length * (2 * ℓ)) := by rfl

theorem kaufmanWordDen_pos {ℓ : ℕ} (u : List (CFBlock ℓ)) : 0 < kaufmanWordDen u :=
  cfDenSeq_pos (fun _ hj _ ↦ kaufmanWordSeq_one_le u hj)

theorem kaufmanWordDen_singleton {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : CFBlock ℓ) :
    kaufmanWordDen [b] = kaufmanBlockDen b := by
  simp only [kaufmanWordDen_def, kaufmanBlockDen_def, List.length_singleton, Nat.one_mul]
  refine cfDenSeq_congr fun j hj1 hj2 ↦ ?_
  simpa using kaufmanWordSeq_append_singleton_right hℓ [] b hj1 hj2

theorem kaufmanWordDen_append_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : List (CFBlock ℓ))
    (b : CFBlock ℓ) :
    kaufmanWordDen u * kaufmanBlockDen b ≤ kaufmanWordDen (u ++ [b]) ∧
      kaufmanWordDen (u ++ [b]) ≤ 2 * (kaufmanWordDen u * kaufmanBlockDen b) := by
  have hlen : (u ++ [b]).length * (2 * ℓ) = u.length * (2 * ℓ) + 2 * ℓ := by
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
  have hleft : cfDenSeq (kaufmanWordSeq (u ++ [b])) (u.length * (2 * ℓ)) = kaufmanWordDen u :=
    (cfDenSeq_congr fun j hj1 hj2 ↦ kaufmanWordSeq_append_left u [b] hj1 hj2).trans
      (kaufmanWordDen_def u).symm
  have hright : cfDenSeq (fun i ↦ kaufmanWordSeq (u ++ [b]) (u.length * (2 * ℓ) + i)) (2 * ℓ) =
      kaufmanBlockDen b :=
    (cfDenSeq_congr fun i hi1 hi2 ↦ kaufmanWordSeq_append_singleton_right hℓ u b hi1 hi2).trans
      (kaufmanBlockDen_def b).symm
  have ha : ∀ j, 1 ≤ j → j ≤ u.length * (2 * ℓ) + 2 * ℓ →
      1 ≤ kaufmanWordSeq (u ++ [b]) j := fun _ hj _ ↦ kaufmanWordSeq_one_le _ hj
  constructor
  · rw [kaufmanWordDen_def (u ++ [b]), hlen, ← hleft, ← hright]
    exact cfDenSeq_mul_le _ _ _
  · rw [kaufmanWordDen_def (u ++ [b]), hlen, ← hleft, ← hright]
    exact cfDenSeq_add_le_two_mul ha

theorem pow_two_mul_le_kaufmanWordDen {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : List (CFBlock ℓ)) :
    (2 * ℓ) ^ u.length ≤ kaufmanWordDen u := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [List.length_append, List.length_singleton, pow_add, pow_one]
    exact (Nat.mul_le_mul ih (two_mul_le_kaufmanBlockDen b)).trans
      (kaufmanWordDen_append_bounds hℓ u b).1

theorem kaufmanWordDen_le_two_pow_mul_prod {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : List (CFBlock ℓ)) :
    kaufmanWordDen u ≤ 2 ^ u.length * (u.map kaufmanBlockDen).prod := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [List.length_append, List.length_singleton, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, pow_add, pow_one]
    refine (kaufmanWordDen_append_bounds hℓ u b).2.trans ?_
    calc 2 * (kaufmanWordDen u * kaufmanBlockDen b)
        ≤ 2 * ((2 ^ u.length * (u.map kaufmanBlockDen).prod) * kaufmanBlockDen b) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ih)
      _ = 2 ^ u.length * 2 * ((u.map kaufmanBlockDen).prod * kaufmanBlockDen b) := by ring

theorem kaufmanWordDen_prefix_mono {ℓ : ℕ} {u v : List (CFBlock ℓ)} (huv : u <+: v) :
    kaufmanWordDen u ≤ kaufmanWordDen v := by
  obtain ⟨w, rfl⟩ := huv
  have hcongr : kaufmanWordDen u = cfDenSeq (kaufmanWordSeq (u ++ w)) (u.length * (2 * ℓ)) :=
    (cfDenSeq_congr fun j hj1 hj2 ↦ kaufmanWordSeq_append_left u w hj1 hj2).symm
  rw [hcongr, kaufmanWordDen_def]
  exact cfDenSeq_mono (fun _ hj _ ↦ kaufmanWordSeq_one_le _ hj)
    (Nat.mul_le_mul_right _ (by simp))

/-- Möbius cylinder parameterization `(p_n + y * p_{n-1}) / (q_n + y * q_{n-1})` of a block word
`u`. -/
noncomputable def kaufmanWordParam {ℓ : ℕ} (u : List (CFBlock ℓ)) (y : ℝ) : ℝ :=
  cylinderParamEval (kaufmanWordSeq u) (u.length * (2 * ℓ)) y

theorem kaufmanWordParam_def {ℓ : ℕ} (u : List (CFBlock ℓ)) (y : ℝ) :
    kaufmanWordParam u y = cylinderParamEval (kaufmanWordSeq u) (u.length * (2 * ℓ)) y := by rfl

/-- First derivative of `kaufmanWordParam u`: when `1 ≤ u.length`, `n = u.length * (2 * ℓ)` is
even, so `g_u'(y) = 1 / (q_u + y * q'_u) ^ 2` for every `y ≥ 0`. -/
theorem hasDerivAt_kaufmanWordParam {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u : List (CFBlock ℓ)}
    (hu : 1 ≤ u.length) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (kaufmanWordParam u)
      (1 / ((kaufmanWordDen u : ℝ) + y * (kaufmanWordDenPrev u : ℝ)) ^ 2) y := by
  set n : ℕ := u.length * (2 * ℓ)
  set p : ℝ := (cfNumSeqInt 0 (kaufmanWordSeq u) n : ℝ)
  set p' : ℝ := (cfNumZeroPrev (kaufmanWordSeq u) n : ℝ)
  set q : ℝ := (kaufmanWordDen u : ℝ)
  set q' : ℝ := (kaufmanWordDenPrev u : ℝ)
  have hn_pos : 1 ≤ n := by
    have : 1 * 2 ≤ u.length * (2 * ℓ) := Nat.mul_le_mul hu (by omega)
    omega
  have heven : Even n := ⟨u.length * ℓ, by dsimp only [n]; ring⟩
  have hcassini : p' * q - p * q' = 1 := by
    have hc := cfNumZeroPrev_mul_cfDenSeq_sub (kaufmanWordSeq u) n
    have hpow : ((-1 : ℤ) ^ n) = 1 := heven.neg_one_pow
    rw [hpow] at hc
    have hcr : ((p' * q - p * q' : ℝ)) = ((1 : ℤ) : ℝ) := by
      dsimp only [p, p', q, q', kaufmanWordDen, kaufmanWordDenPrev]
      exact_mod_cast hc
    simpa using hcr
  have hq_pos : 0 < q := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
  have hq'_pos : 0 < q' := by
    dsimp only [q', kaufmanWordDenPrev]
    rw [cfDenPrev_eq_sub_one _ hn_pos]
    exact Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ kaufmanWordSeq_one_le u hj)
  have hden_pos : 0 < q + y * q' := by positivity
  have hfun_eq : kaufmanWordParam u =ᶠ[𝓝 y] fun t ↦ p' / q' - (q'⁻¹) * (q + t * q')⁻¹ := by
    have hopen : IsOpen {t : ℝ | 0 < q + t * q'} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
    refine Filter.mem_of_superset (hopen.mem_nhds hden_pos) fun t ht ↦ ?_
    have ht_pos : 0 < q + t * q' := ht
    change kaufmanWordParam u t = p' / q' - q'⁻¹ * (q + t * q')⁻¹
    rw [kaufmanWordParam_def, cylinderParamEval_def]
    change (p + t * p') / (q + t * q') = p' / q' - q'⁻¹ * (q + t * q')⁻¹
    have hq'_ne : q' ≠ 0 := hq'_pos.ne'
    have ht_ne : q + t * q' ≠ 0 := ht_pos.ne'
    field_simp
    linarith [hcassini]
  have hd_lin : HasDerivAt (fun t ↦ q + t * q') q' y := by
    simpa using (hasDerivAt_id y).mul_const q' |>.const_add q
  have hd_inv : HasDerivAt (fun t ↦ (q + t * q')⁻¹) (-q' / (q + y * q') ^ 2) y :=
    hd_lin.inv hden_pos.ne'
  have hd_rhs : HasDerivAt (fun t ↦ p' / q' - q'⁻¹ * (q + t * q')⁻¹)
      (1 / (q + y * q') ^ 2) y := by
    have h := (hd_inv.const_mul (q'⁻¹)).const_sub (p' / q')
    convert h using 1
    have hq'_ne : q' ≠ 0 := hq'_pos.ne'
    field_simp
  exact hd_rhs.congr_of_eventuallyEq hfun_eq

/-- Second derivative of `kaufmanWordParam u`: the derivative of
`y ↦ 1 / (q_u + y * q'_u) ^ 2` is `-2 * q'_u / (q_u + y * q'_u) ^ 3` for `y ≥ 0`. -/
theorem hasDerivAt_kaufmanWordParam_deriv {ℓ : ℕ} (u : List (CFBlock ℓ))
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun t ↦ 1 / ((kaufmanWordDen u : ℝ) + t * (kaufmanWordDenPrev u : ℝ)) ^ 2)
      (-2 * (kaufmanWordDenPrev u : ℝ) /
        ((kaufmanWordDen u : ℝ) + y * (kaufmanWordDenPrev u : ℝ)) ^ 3) y := by
  set q : ℝ := (kaufmanWordDen u : ℝ)
  set q' : ℝ := (kaufmanWordDenPrev u : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
  have hq'_nn : 0 ≤ q' := Nat.cast_nonneg _
  have hden_pos : 0 < q + y * q' := by positivity
  have hd_lin : HasDerivAt (fun t ↦ q + t * q') q' y := by
    simpa using (hasDerivAt_id y).mul_const q' |>.const_add q
  have hd_sq : HasDerivAt (fun t ↦ (q + t * q') ^ 2) (2 * (q + y * q') * q') y := by
    have hm : HasDerivAt (fun t ↦ (q + t * q') * (q + t * q'))
        (q' * (q + y * q') + (q + y * q') * q') y := hd_lin.mul hd_lin
    convert hm using 1
    · ext t; ring
    · ring
  have hd_inv := hd_sq.inv (pow_ne_zero 2 hden_pos.ne')
  convert hd_inv using 1
  · ext t; simp [one_div]
  · have : q + y * q' ≠ 0 := hden_pos.ne'
    field_simp

/-- Exact difference identity for `kaufmanWordParam u` on `[0, ∞)`. -/
theorem abs_kaufmanWordParam_sub {ℓ : ℕ} (u : List (CFBlock ℓ)) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    |kaufmanWordParam u y₁ - kaufmanWordParam u y₂| =
      |y₁ - y₂| /
        (((kaufmanWordDen u : ℝ) + y₁ * (kaufmanWordDenPrev u : ℝ)) *
          ((kaufmanWordDen u : ℝ) + y₂ * (kaufmanWordDenPrev u : ℝ))) := by
  have ha : ∀ j, 1 ≤ j → j ≤ u.length * (2 * ℓ) → 1 ≤ kaufmanWordSeq u j :=
    fun _ hj _ ↦ kaufmanWordSeq_one_le u hj
  have hq_pos : (0 : ℝ) < kaufmanWordDen u := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
  have : (0 : ℝ) ≤ kaufmanWordDenPrev u := Nat.cast_nonneg _
  have hd₁ : (0 : ℝ) < (kaufmanWordDen u : ℝ) + y₁ * (kaufmanWordDenPrev u : ℝ) := by positivity
  have hd₂ : (0 : ℝ) < (kaufmanWordDen u : ℝ) + y₂ * (kaufmanWordDenPrev u : ℝ) := by positivity
  rw [kaufmanWordParam_def, kaufmanWordParam_def,
    cylinderParamEval_sub ha hy₂ hy₁, ← kaufmanWordDen_def, ← kaufmanWordDenPrev_def,
    abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hd₁, abs_of_pos hd₂]

/-- Cylinder set `{ω : ℕ → CFBlock ℓ | ∀ i < u.length, ω i = u[i]}` of paths beginning with `u`. -/
def kaufmanBlockCyl {ℓ : ℕ} (u : List (CFBlock ℓ)) : Set (ℕ → CFBlock ℓ) :=
  (Finset.range u.length : Set ℕ).pi fun i ↦
    if hi : i < u.length then {u[i]} else Set.univ

theorem kaufmanBlockCyl_def {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanBlockCyl u = (Finset.range u.length : Set ℕ).pi fun i ↦
      if hi : i < u.length then {u[i]} else Set.univ := by rfl

theorem mem_kaufmanBlockCyl_iff {ℓ : ℕ} {u : List (CFBlock ℓ)} {ω : ℕ → CFBlock ℓ} :
    ω ∈ kaufmanBlockCyl u ↔ ∀ i (hi : i < u.length), ω i = u[i] := by
  rw [kaufmanBlockCyl_def, Set.mem_pi]
  constructor
  · intro h i hi
    have hm := h i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
    rwa [dite_eq_left hi, Set.mem_singleton_iff] at hm
  · intro h i hi
    have hi' : i < u.length := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    rw [dite_eq_left hi', Set.mem_singleton_iff]
    exact h i hi'

theorem measurableSet_kaufmanBlockCyl {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    MeasurableSet (kaufmanBlockCyl u) :=
  MeasurableSet.pi (Finset.range u.length).countable_toSet fun _ _ ↦ by
    split_ifs
    · exact MeasurableSet.singleton _
    · exact MeasurableSet.univ

theorem kaufmanEval_eq_wordParam_of_mem_blockCyl {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {u : List (CFBlock ℓ)} {ω : ℕ → CFBlock ℓ} (hω : ω ∈ kaufmanBlockCyl u) :
    kaufmanEval ℓ ω = kaufmanWordParam u (kaufmanEval ℓ (fun k ↦ ω (u.length + k))) := by
  rw [kaufmanEval_eq_cylinderParamEval_shift hℓ ω u.length, kaufmanWordParam_def]
  refine cylinderParamEval_congr (fun j hj1 hj2 ↦ ?_) _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have hpos : 0 < 2 * ℓ := by omega
  have hk_lt : k / (2 * ℓ) < u.length := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  rw [kaufmanFlattenDigits_succ, kaufmanWordSeq_succ,
    dite_eq_left hpos, dite_eq_left hpos, dite_eq_left hk_lt]
  have hω_eq := (mem_kaufmanBlockCyl_iff.mp hω) (k / (2 * ℓ)) hk_lt
  rw [hω_eq]

theorem kaufmanEval_mem_openCylinder_of_mem_blockCyl {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {u : List (CFBlock ℓ)} {ω : ℕ → CFBlock ℓ} (hω : ω ∈ kaufmanBlockCyl u) :
    kaufmanEval ℓ ω ∈ openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)) := by
  rw [kaufmanEval_eq_wordParam_of_mem_blockCyl hℓ hω, kaufmanWordParam_def]
  have ha_word : ∀ j, 1 ≤ j → j ≤ u.length * (2 * ℓ) → 1 ≤ kaufmanWordSeq u j :=
    fun _ hj _ ↦ kaufmanWordSeq_one_le u hj
  have ha_sh : ∀ i, 1 ≤ i → 1 ≤ kaufmanFlattenDigits (fun k ↦ ω (u.length + k)) i :=
    fun _ hi ↦ kaufmanFlattenDigits_one_le _ hi
  rw [openCylinder_eq_image ha_word]
  refine ⟨kaufmanEval ℓ (fun k ↦ ω (u.length + k)), ⟨?_, ?_⟩, rfl⟩
  · rw [kaufmanEval_def]; exact infEvalInt_zero_pos ha_sh
  · rw [kaufmanEval_def]; exact infEvalInt_zero_lt_one ha_sh

/-- Real cylinder probability `(kaufmanPathMeasure ℓ (kaufmanBlockCyl u)).toReal`. -/
noncomputable def kaufmanWordProb {ℓ : ℕ} (u : List (CFBlock ℓ)) : ℝ :=
  (kaufmanPathMeasure ℓ (kaufmanBlockCyl u)).toReal

theorem kaufmanWordProb_def {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanWordProb u = (kaufmanPathMeasure ℓ (kaufmanBlockCyl u)).toReal := by rfl

theorem kaufmanWordProb_nonneg {ℓ : ℕ} (u : List (CFBlock ℓ)) : 0 ≤ kaufmanWordProb u :=
  ENNReal.toReal_nonneg

theorem kaufmanPathMeasure_blockCyl_eq {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanPathMeasure ℓ (kaufmanBlockCyl u) =
      ∏ i ∈ Finset.range u.length,
        if hi : i < u.length then
          ENNReal.ofReal (kaufmanBlockWeight u[i] / kaufmanPartitionFn ℓ)
        else 1 := by
  rw [kaufmanPathMeasure_def, kaufmanBlockCyl_def]
  have hmeas_cyl : ∀ i ∈ Finset.range u.length,
      MeasurableSet (if hi : i < u.length then ({u[i]} : Set (CFBlock ℓ)) else Set.univ) :=
    fun _ _ ↦ by split_ifs; exacts [MeasurableSet.singleton _, MeasurableSet.univ]
  rw [Measure.infinitePi_pi _ hmeas_cyl]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < u.length := Finset.mem_range.mp hi
  rw [dite_eq_left hi', dite_eq_left hi',
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    kaufmanBlockPMF_apply]

theorem kaufmanPathMeasure_blockCyl_ne_zero {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanPathMeasure ℓ (kaufmanBlockCyl u) ≠ 0 := by
  rw [kaufmanPathMeasure_blockCyl_eq]
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
  have hi' : i < u.length := Finset.mem_range.mp hi
  rw [dite_eq_left hi']
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (kaufmanBlockWeight_pos _) (kaufmanPartitionFn_pos ℓ))).ne'

theorem kaufmanWordProb_eq_prod {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    kaufmanWordProb u =
      (u.map fun b ↦ kaufmanBlockWeight b / kaufmanPartitionFn ℓ).prod := by
  rw [kaufmanWordProb_def, kaufmanPathMeasure_blockCyl_eq]
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    have hlen_app : (u ++ [b]).length = u.length + 1 := by simp
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hprod_split : (∏ i ∈ Finset.range (u ++ [b]).length,
        if hi : i < (u ++ [b]).length then
          ENNReal.ofReal (kaufmanBlockWeight (u ++ [b])[i] / kaufmanPartitionFn ℓ)
        else 1) =
        (∏ i ∈ Finset.range u.length,
          if hi : i < u.length then
            ENNReal.ofReal (kaufmanBlockWeight u[i] / kaufmanPartitionFn ℓ)
          else 1) * ENNReal.ofReal (kaufmanBlockWeight b / kaufmanPartitionFn ℓ) := by
      have heq_range : Finset.range (u ++ [b]).length = Finset.range (u.length + 1) := by
        rw [hlen_app]
      rw [heq_range, Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi' : i < u.length := Finset.mem_range.mp hi
        have hi'' : i < (u ++ [b]).length := by omega
        rw [dite_eq_left hi'', dite_eq_left hi']
        simp [List.getElem_append_left hi']
      · have hi'' : u.length < (u ++ [b]).length := by omega
        rw [dite_eq_left hi'']
        simp
    rw [hprod_split, ENNReal.toReal_mul, ih,
      ENNReal.toReal_ofReal
        (div_nonneg (kaufmanBlockWeight_pos b).le (kaufmanPartitionFn_pos ℓ).le)]

theorem kaufmanWordProb_le_pow_mul_inv_sq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u : List (CFBlock ℓ)) :
    kaufmanWordProb u ≤ (648 : ℝ) ^ u.length * ((kaufmanWordDen u : ℝ) ^ 2)⁻¹ := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hZ_ge : (1 / 162 : ℝ) ≤ kaufmanPartitionFn ℓ := one_div_162_le_kaufmanPartitionFn hℓ
  have hZ_pos : 0 < kaufmanPartitionFn ℓ := kaufmanPartitionFn_pos ℓ
  have hZ_inv : (kaufmanPartitionFn ℓ)⁻¹ ≤ 162 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 162) hZ_ge
    simpa using this
  have hprod_prob : kaufmanWordProb u ≤
      (162 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ (-2 : ℤ) := by
    rw [kaufmanWordProb_eq_prod]
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [List.length_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        pow_succ', Nat.cast_mul, mul_zpow]
      have hb_le : kaufmanBlockWeight b / kaufmanPartitionFn ℓ ≤
          162 * ((kaufmanBlockDen b : ℝ) ^ (-2 : ℤ)) := by
        rw [kaufmanBlockWeight_def, zpow_neg, zpow_ofNat,
          div_eq_mul_inv (((kaufmanBlockDen b : ℝ) ^ 2)⁻¹), mul_comm _ (kaufmanPartitionFn ℓ)⁻¹]
        exact mul_le_mul_of_nonneg_right hZ_inv (inv_nonneg.mpr (sq_nonneg _))
      calc (kaufmanBlockWeight b / kaufmanPartitionFn ℓ) *
            (u.map fun b ↦ kaufmanBlockWeight b / kaufmanPartitionFn ℓ).prod
          ≤ (162 * (kaufmanBlockDen b : ℝ) ^ (-2 : ℤ)) *
              ((162 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ (-2 : ℤ)) :=
            mul_le_mul hb_le ih
              (List.prod_nonneg fun x hx ↦ by
                obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
                exact div_nonneg (kaufmanBlockWeight_pos c).le hZ_pos.le)
              (by positivity)
        _ = 162 * (162 : ℝ) ^ u.length *
              ((kaufmanBlockDen b : ℝ) ^ (-2 : ℤ) *
                (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ (-2 : ℤ)) := by ring
  have hden_le : (kaufmanWordDen u : ℝ) ≤
      (2 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) := by
    exact_mod_cast kaufmanWordDen_le_two_pow_mul_prod hℓ1 u
  have : (0 : ℝ) < ((u.map kaufmanBlockDen).prod : ℕ) := by
    exact_mod_cast List.prod_pos fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact kaufmanBlockDen_pos c
  have hden_pos : (0 : ℝ) < kaufmanWordDen u := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
  have hsq_inv : (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ (-2 : ℤ) ≤
      (4 : ℝ) ^ u.length * ((kaufmanWordDen u : ℝ) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    have hsq : (kaufmanWordDen u : ℝ) ^ 2 ≤
        (4 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ 2 := by
      calc (kaufmanWordDen u : ℝ) ^ 2
          ≤ ((2 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hden_pos.le hden_le 2
        _ = ((2 : ℝ) ^ 2) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm u.length 2]
        _ = (4 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ 2 := by norm_num
    have hinv := inv_anti₀ (by positivity) hsq
    rw [mul_comm (4 ^ u.length) _, mul_inv, ← div_eq_mul_inv] at hinv
    exact (div_le_iff₀' (by positivity)).mp hinv
  calc kaufmanWordProb u
      ≤ (162 : ℝ) ^ u.length * (((u.map kaufmanBlockDen).prod : ℕ) : ℝ) ^ (-2 : ℤ) := hprod_prob
    _ ≤ (162 : ℝ) ^ u.length * ((4 : ℝ) ^ u.length * ((kaufmanWordDen u : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsq_inv (by positivity)
    _ = ((162 : ℝ) * 4) ^ u.length * ((kaufmanWordDen u : ℝ) ^ 2)⁻¹ := by
        rw [mul_pow]; ring
    _ = (648 : ℝ) ^ u.length * ((kaufmanWordDen u : ℝ) ^ 2)⁻¹ := by norm_num

/-- **Uniform block half-length threshold**: for every `ϱ' ∈ (0, 1)`, there exists `ℓ₀ ≥ 2` such
that for every `ℓ ≥ ℓ₀` and every finite block word `u : List (CFBlock ℓ)`,
`kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')`. -/
theorem exists_forall_ge_kaufmanWordProb_le {ϱ' : ℝ} (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ u : List (CFBlock ℓ),
      kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ') := by
  set δ : ℝ := 2 * (1 - ϱ')
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hϱ'.2]
  let ℓ₀ : ℕ := max 2 ⌈(648 : ℝ) ^ (1 / δ)⌉₊
  have hℓ₀ : 2 ≤ ℓ₀ := le_max_left _ _
  refine ⟨ℓ₀, hℓ₀, fun ℓ hℓ₀ℓ u ↦ ?_⟩
  have hℓ : 2 ≤ ℓ := hℓ₀.trans hℓ₀ℓ
  have h648_le_2ℓ : (648 : ℝ) ≤ (2 * ℓ : ℝ) ^ δ := by
    have hceil : (648 : ℝ) ^ (1 / δ) ≤ (ℓ : ℝ) := by
      calc (648 : ℝ) ^ (1 / δ)
          ≤ (⌈(648 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (ℓ₀ : ℝ) := by exact_mod_cast le_max_right 2 _
        _ ≤ (ℓ : ℝ) := by exact_mod_cast hℓ₀ℓ
    have hle2 : (648 : ℝ) ^ (1 / δ) ≤ (2 * ℓ : ℝ) := by
      have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      linarith
    calc (648 : ℝ)
        = ((648 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      _ ≤ (2 * ℓ : ℝ) ^ δ :=
          Real.rpow_le_rpow (by positivity) hle2 hδ_pos.le
  have hpow_le : (648 : ℝ) ^ u.length ≤ (kaufmanWordDen u : ℝ) ^ δ := by
    have hden_ge : ((2 * ℓ : ℝ) ^ u.length) ≤ (kaufmanWordDen u : ℝ) := by
      exact_mod_cast pow_two_mul_le_kaufmanWordDen (by omega) u
    calc (648 : ℝ) ^ u.length
        ≤ ((2 * ℓ : ℝ) ^ δ) ^ u.length :=
          pow_le_pow_left₀ (by norm_num) h648_le_2ℓ u.length
      _ = ((2 * ℓ : ℝ) ^ u.length) ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm δ (u.length : ℝ),
            Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ (kaufmanWordDen u : ℝ) ^ δ :=
          Real.rpow_le_rpow (by positivity) hden_ge hδ_pos.le
  have hden_pos : (0 : ℝ) < kaufmanWordDen u := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
  calc kaufmanWordProb u
      ≤ (648 : ℝ) ^ u.length * ((kaufmanWordDen u : ℝ) ^ 2)⁻¹ :=
        kaufmanWordProb_le_pow_mul_inv_sq hℓ u
    _ ≤ (kaufmanWordDen u : ℝ) ^ δ * (kaufmanWordDen u : ℝ) ^ (-2 : ℝ) := by
        have hinv : ((kaufmanWordDen u : ℝ) ^ 2)⁻¹ = (kaufmanWordDen u : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hden_pos.le, Real.rpow_two]
        rw [hinv]
        exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (kaufmanWordDen u : ℝ) ^ (-2 * ϱ') := by
        rw [← Real.rpow_add hden_pos]
        congr 1
        dsimp only [δ]; ring

/-- **Block half-length selection**: for every `ϱ' ∈ (0, 1)`, there exists `ℓ ≥ 2` such that
every finite block word `u : List (CFBlock ℓ)` satisfies
`kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')`. -/
theorem exists_halfLen_kaufmanWordProb_le {ϱ' : ℝ} (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ u : List (CFBlock ℓ),
      kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ') := by
  obtain ⟨ℓ₀, hℓ₀, hall⟩ := exists_forall_ge_kaufmanWordProb_le hϱ'
  exact ⟨ℓ₀, hℓ₀, hall ℓ₀ le_rfl⟩

/-! ### Stopping Cut, Self-Similar Disintegration, Frostman Bounds, and Continuant Injectivity -/

private def allWordsOfLen (ℓ : ℕ) : ℕ → Finset (List (CFBlock ℓ))
  | 0 => {[]}
  | m + 1 => (allWordsOfLen ℓ m).biUnion fun u ↦ Finset.univ.image fun b ↦ u ++ [b]

private lemma mem_allWordsOfLen_iff {ℓ : ℕ} :
    ∀ {m : ℕ} {u : List (CFBlock ℓ)}, u ∈ allWordsOfLen ℓ m ↔ u.length = m
  | 0, u => by simp [allWordsOfLen]
  | m + 1, u => by
    rw [allWordsOfLen, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, hb⟩
      rw [Finset.mem_image] at hb
      obtain ⟨b, _, rfl⟩ := hb
      simp [mem_allWordsOfLen_iff.mp hv]
    · intro hlen
      have hne : u ≠ [] := by intro h; simp [h] at hlen
      refine ⟨u.dropLast, mem_allWordsOfLen_iff.mpr (by simp [hlen]), ?_⟩
      rw [Finset.mem_image]
      exact ⟨u.getLast hne, Finset.mem_univ _, List.dropLast_append_getLast hne⟩

/-- Multiplicative scale bound `2 * (4 * ℓ + 1) ^ (2 * ℓ)` for stopping-cut continuants. -/
def kaufmanScaleFactor (ℓ : ℕ) : ℕ :=
  2 * (4 * ℓ + 1) ^ (2 * ℓ)

theorem kaufmanScaleFactor_def (ℓ : ℕ) :
    kaufmanScaleFactor ℓ = 2 * (4 * ℓ + 1) ^ (2 * ℓ) := by rfl

theorem two_le_kaufmanScaleFactor (ℓ : ℕ) : 2 ≤ kaufmanScaleFactor ℓ := by
  rw [kaufmanScaleFactor_def]
  have : 1 ≤ (4 * ℓ + 1) ^ (2 * ℓ) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Prefix-free stopping cut of minimal non-empty block words `u` with `R ≤ kaufmanWordDen u`. -/
noncomputable def kaufmanStoppingCut (ℓ : ℕ) (R : ℝ) : Finset (List (CFBlock ℓ)) :=
  ((Finset.Icc 1 (kaufmanScaleFactor ℓ * ⌈R⌉₊)).biUnion (allWordsOfLen ℓ)).filter fun u ↦
    ⌈R⌉₊ ≤ kaufmanWordDen u ∧ (1 < u.length → kaufmanWordDen u.dropLast < ⌈R⌉₊)

theorem mem_kaufmanStoppingCut_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {u : List (CFBlock ℓ)} :
    u ∈ kaufmanStoppingCut ℓ R ↔
      1 ≤ u.length ∧ R ≤ (kaufmanWordDen u : ℝ) ∧
        (1 < u.length → (kaufmanWordDen u.dropLast : ℝ) < R) := by
  have : 0 ≤ R := by linarith
  rw [kaufmanStoppingCut, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨m, hmI, hmu⟩, hge, hmin⟩
    have hlen : u.length = m := mem_allWordsOfLen_iff.mp hmu
    refine ⟨hlen ▸ (Finset.mem_Icc.mp hmI).1, (Nat.ceil_le.mp hge), fun h1 ↦ ?_⟩
    exact (Nat.lt_ceil.mp (hmin h1))
  · rintro ⟨hu1, hge, hmin⟩
    have hceil_ge : ⌈R⌉₊ ≤ kaufmanWordDen u := Nat.ceil_le.mpr hge
    have hceil_pos : 1 ≤ ⌈R⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have hden_ub : kaufmanWordDen u ≤ kaufmanScaleFactor ℓ * ⌈R⌉₊ := by
      by_cases hgt : 1 < u.length
      · have hne : u ≠ [] := by intro h; simp [h] at hu1
        have heq_app : u.dropLast ++ [u.getLast hne] = u := List.dropLast_append_getLast hne
        have hlt_prev : kaufmanWordDen u.dropLast < ⌈R⌉₊ := Nat.lt_ceil.mpr (hmin hgt)
        have hb_ub := kaufmanBlockDen_le_pow hℓ (u.getLast hne)
        have happ := (kaufmanWordDen_append_bounds hℓ u.dropLast (u.getLast hne)).2
        rw [heq_app] at happ
        calc kaufmanWordDen u
            ≤ 2 * (kaufmanWordDen u.dropLast * kaufmanBlockDen (u.getLast hne)) := happ
          _ ≤ 2 * (⌈R⌉₊ * (4 * ℓ + 1) ^ (2 * ℓ)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul hlt_prev.le hb_ub)
          _ = kaufmanScaleFactor ℓ * ⌈R⌉₊ := by rw [kaufmanScaleFactor_def]; ring
      · have hlen1 : u.length = 1 := by omega
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen1
        rw [kaufmanWordDen_singleton hℓ b]
        calc kaufmanBlockDen b
            ≤ (4 * ℓ + 1) ^ (2 * ℓ) := kaufmanBlockDen_le_pow hℓ b
          _ ≤ 2 * (4 * ℓ + 1) ^ (2 * ℓ) * 1 := by omega
          _ ≤ kaufmanScaleFactor ℓ * ⌈R⌉₊ := by
              rw [kaufmanScaleFactor_def]
              exact Nat.mul_le_mul_left _ hceil_pos
    have hlen_ub : u.length ≤ kaufmanScaleFactor ℓ * ⌈R⌉₊ := by
      have hpow : 2 ^ u.length ≤ (2 * ℓ) ^ u.length :=
        Nat.pow_le_pow_left (by omega) u.length
      have hlt_pow : u.length < 2 ^ u.length := u.length.lt_two_pow_self
      have hden_ge := pow_two_mul_le_kaufmanWordDen hℓ u
      omega
    exact ⟨⟨u.length, Finset.mem_Icc.mpr ⟨hu1, hlen_ub⟩, mem_allWordsOfLen_iff.mpr rfl⟩,
      hceil_ge, fun h1 ↦ Nat.lt_ceil.mpr (hmin h1)⟩

/-- Bounds for every word `u` in `kaufmanStoppingCut ℓ R`: non-empty, even digit length,
`R ≤ q_u ≤ B_ℓ * R`, and `1 ≤ q'_u < q_u`. -/
theorem mem_kaufmanStoppingCut_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {u : List (CFBlock ℓ)} (hu : u ∈ kaufmanStoppingCut ℓ R) :
    1 ≤ u.length ∧ Even (u.length * (2 * ℓ)) ∧
      R ≤ (kaufmanWordDen u : ℝ) ∧
      (kaufmanWordDen u : ℝ) ≤ (kaufmanScaleFactor ℓ : ℝ) * R ∧
      1 ≤ kaufmanWordDenPrev u ∧ kaufmanWordDenPrev u < kaufmanWordDen u := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨hu1, hge, hmin⟩ := (mem_kaufmanStoppingCut_iff hℓ1 hR).mp hu
  have heven : Even (u.length * (2 * ℓ)) := ⟨u.length * ℓ, by ring⟩
  have hub : (kaufmanWordDen u : ℝ) ≤ (kaufmanScaleFactor ℓ : ℝ) * R := by
    by_cases hgt : 1 < u.length
    · have hne : u ≠ [] := by intro h; simp [h] at hu1
      have heq_app : u.dropLast ++ [u.getLast hne] = u := List.dropLast_append_getLast hne
      have hlt_prev : (kaufmanWordDen u.dropLast : ℝ) < R := hmin hgt
      have happ : kaufmanWordDen u ≤
          kaufmanScaleFactor ℓ * kaufmanWordDen u.dropLast := by
        have h1 := (kaufmanWordDen_append_bounds hℓ1 u.dropLast (u.getLast hne)).2
        rw [heq_app] at h1
        calc kaufmanWordDen u
            ≤ 2 * (kaufmanWordDen u.dropLast * kaufmanBlockDen (u.getLast hne)) := h1
          _ ≤ 2 * (kaufmanWordDen u.dropLast * (4 * ℓ + 1) ^ (2 * ℓ)) :=
              Nat.mul_le_mul_left 2
                (Nat.mul_le_mul_left _ (kaufmanBlockDen_le_pow hℓ1 _))
          _ = kaufmanScaleFactor ℓ * kaufmanWordDen u.dropLast := by
              rw [kaufmanScaleFactor_def]; ring
      calc (kaufmanWordDen u : ℝ)
          ≤ (kaufmanScaleFactor ℓ : ℝ) * (kaufmanWordDen u.dropLast : ℝ) := by exact_mod_cast happ
        _ ≤ (kaufmanScaleFactor ℓ : ℝ) * R :=
            mul_le_mul_of_nonneg_left hlt_prev.le (Nat.cast_nonneg _)
    · have hlen1 : u.length = 1 := by omega
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen1
      rw [kaufmanWordDen_singleton hℓ1 b]
      have hb : (kaufmanBlockDen b : ℝ) ≤ (kaufmanScaleFactor ℓ : ℝ) := by
        have h1 := kaufmanBlockDen_le_pow hℓ1 b
        have h2 : (4 * ℓ + 1) ^ (2 * ℓ) ≤ kaufmanScaleFactor ℓ := by
          rw [kaufmanScaleFactor_def]; omega
        exact_mod_cast h1.trans h2
      calc (kaufmanBlockDen b : ℝ)
          ≤ (kaufmanScaleFactor ℓ : ℝ) * 1 := by linarith
        _ ≤ (kaufmanScaleFactor ℓ : ℝ) * R :=
            mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
  have hn_ge4 : 4 ≤ u.length * (2 * ℓ) := by
    have : 1 * 4 ≤ u.length * (2 * ℓ) := Nat.mul_le_mul hu1 (by omega)
    omega
  have hprev_pos : 1 ≤ kaufmanWordDenPrev u := by
    rw [kaufmanWordDenPrev_def, cfDenPrev_eq_sub_one _ (by omega)]
    exact cfDenSeq_pos fun _ hj _ ↦ kaufmanWordSeq_one_le u hj
  have hprev_lt : kaufmanWordDenPrev u < kaufmanWordDen u := by
    rw [kaufmanWordDenPrev_def, kaufmanWordDen_def, cfDenPrev_eq_sub_one _ (by omega)]
    exact cfDenSeq_strictMono_of_pos
      (fun j hj1 _ ↦ kaufmanWordSeq_one_le u hj1) (by omega) (by omega)
  exact ⟨hu1, heven, hge, hub, hprev_pos, hprev_lt⟩

private lemma stoppingCut_prefix_free {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {u v : List (CFBlock ℓ)} (hu : u ∈ kaufmanStoppingCut ℓ R)
    (hv : v ∈ kaufmanStoppingCut ℓ R) (hpref : u <+: v) : u = v := by
  by_contra hne
  obtain ⟨hu1, hge_u, _⟩ := (mem_kaufmanStoppingCut_iff hℓ hR).mp hu
  obtain ⟨hv1, _, hmin_v⟩ := (mem_kaufmanStoppingCut_iff hℓ hR).mp hv
  obtain ⟨w, rfl⟩ := hpref
  have hw_ne : w ≠ [] := by intro hw; simp [hw] at hne
  have hv_gt1 : 1 < (u ++ w).length := by
    have : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
    simp; omega
  have hpref_dl : u <+: (u ++ w).dropLast := by
    rw [List.dropLast_append_of_ne_nil hw_ne]
    exact List.prefix_append u w.dropLast
  have hmono : (kaufmanWordDen u : ℝ) ≤ (kaufmanWordDen (u ++ w).dropLast : ℝ) := by
    exact_mod_cast kaufmanWordDen_prefix_mono hpref_dl
  linarith [hmin_v hv_gt1]

private lemma pairwiseDisjoint_blockCyl_stoppingCut {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R) :
    (kaufmanStoppingCut ℓ R : Set (List (CFBlock ℓ))).PairwiseDisjoint kaufmanBlockCyl := by
  intro u hu v hv hne
  change Disjoint (kaufmanBlockCyl u) (kaufmanBlockCyl v)
  rw [Set.disjoint_left]
  intro ω hωu hωv
  have hpref : u <+: v ∨ v <+: u := by
    rcases le_total u.length v.length with hle | hle
    · left
      refine ⟨v.drop u.length, List.ext_getElem (by simp [hle]) fun i hi₁ hi₂ ↦ ?_⟩
      by_cases hiu : i < u.length
      · rw [List.getElem_append_left hiu]
        exact ((mem_kaufmanBlockCyl_iff.mp hωu) i hiu).symm.trans
          ((mem_kaufmanBlockCyl_iff.mp hωv) i hi₂)
      · rw [List.getElem_append_right (Nat.not_lt.mp hiu), List.getElem_drop]
        congr 1; omega
    · right
      refine ⟨u.drop v.length, List.ext_getElem (by simp [hle]) fun i hi₁ hi₂ ↦ ?_⟩
      by_cases hiv : i < v.length
      · rw [List.getElem_append_left hiv]
        exact ((mem_kaufmanBlockCyl_iff.mp hωv) i hiv).symm.trans
          ((mem_kaufmanBlockCyl_iff.mp hωu) i hi₂)
      · rw [List.getElem_append_right (Nat.not_lt.mp hiv), List.getElem_drop]
        congr 1; omega
  rcases hpref with hp | hp
  · exact hne (stoppingCut_prefix_free hℓ hR (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hp)
  · exact hne (stoppingCut_prefix_free hℓ hR (Finset.mem_coe.mp hv) (Finset.mem_coe.mp hu) hp).symm

private lemma iUnion_blockCyl_stoppingCut {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R) :
    (⋃ u ∈ kaufmanStoppingCut ℓ R, kaufmanBlockCyl u) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let pref : ℕ → List (CFBlock ℓ) := fun m ↦ List.ofFn fun i : Fin m ↦ ω i.val
  have hex : ∃ m : ℕ, 1 ≤ m ∧ R ≤ (kaufmanWordDen (pref m) : ℝ) := by
    let M : ℕ := max 1 ⌈R⌉₊
    refine ⟨M, le_max_left _ _, ?_⟩
    have h1 : M ≤ (2 * ℓ) ^ M := by
      calc M ≤ 2 ^ M := M.lt_two_pow_self.le
        _ ≤ (2 * ℓ) ^ M := Nat.pow_le_pow_left (by omega) M
    have h2 : (2 * ℓ) ^ (pref M).length ≤ kaufmanWordDen (pref M) :=
      pow_two_mul_le_kaufmanWordDen hℓ (pref M)
    have hlen : (pref M).length = M := List.length_ofFn
    rw [hlen] at h2
    calc R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      _ ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 ⌈R⌉₊
      _ ≤ (kaufmanWordDen (pref M) : ℝ) := by exact_mod_cast h1.trans h2
  classical
  let m₀ : ℕ := Nat.find hex
  obtain ⟨hm₀_ge1, hm₀_den⟩ := Nat.find_spec hex
  have hpref_len : 1 ≤ (pref m₀).length := by rw [List.length_ofFn]; exact hm₀_ge1
  refine ⟨pref m₀, (mem_kaufmanStoppingCut_iff hℓ hR).mpr ⟨hpref_len,
    hm₀_den, fun hgt ↦ ?_⟩, ?_⟩
  · have hlen_m₀ : 1 < m₀ := by rwa [List.length_ofFn] at hgt
    have hmin := Nat.find_min hex (m := m₀ - 1) (by omega)
    push Not at hmin
    have hdl_eq : (pref m₀).dropLast = pref (m₀ - 1) := by
      refine List.ext_getElem (by simp [pref]) fun i hi₁ hi₂ ↦ ?_
      simp [pref]
    rw [hdl_eq]
    exact hmin (by omega)
  · rw [mem_kaufmanBlockCyl_iff]
    intro i hi
    simp [pref]

/-- The probabilities `kaufmanWordProb u` over `kaufmanStoppingCut ℓ R` sum to `1`. -/
theorem sum_kaufmanWordProb_stoppingCut {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R) :
    ∑ u ∈ kaufmanStoppingCut ℓ R, kaufmanWordProb u = 1 := by
  have hunion := iUnion_blockCyl_stoppingCut hℓ hR
  have hpdisj := pairwiseDisjoint_blockCyl_stoppingCut hℓ hR
  have hmeas_univ : kaufmanPathMeasure ℓ Set.univ = 1 := measure_univ
  rw [← hunion, measure_biUnion_finset hpdisj (fun u _ ↦ measurableSet_kaufmanBlockCyl u)]
    at hmeas_univ
  have htoReal := congrArg ENNReal.toReal hmeas_univ
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun u _ ↦ measure_ne_top _ _)] at htoReal
  exact htoReal

private lemma map_shift_restrict_blockCyl {ℓ : ℕ} (u : List (CFBlock ℓ)) :
    ((kaufmanPathMeasure ℓ).restrict (kaufmanBlockCyl u)).map (fun ω k ↦ ω (u.length + k)) =
      (kaufmanPathMeasure ℓ (kaufmanBlockCyl u)) • kaufmanPathMeasure ℓ := by
  set ν : Measure (ℕ → CFBlock ℓ) := kaufmanPathMeasure ℓ
  set c : ℝ≥0∞ := ν (kaufmanBlockCyl u)
  set sh : (ℕ → CFBlock ℓ) → (ℕ → CFBlock ℓ) := fun ω k ↦ ω (u.length + k)
  have hsh_meas : Measurable sh := by fun_prop
  set μL : Measure (ℕ → CFBlock ℓ) := (ν.restrict (kaufmanBlockCyl u)).map sh
  have hc_ne0 : c ≠ 0 := kaufmanPathMeasure_blockCyl_ne_zero u
  have hc_top : c ≠ ⊤ := measure_ne_top ν _
  have hinv_eq : c⁻¹ • μL = ν := by
    change c⁻¹ • μL = kaufmanPathMeasure ℓ
    rw [kaufmanPathMeasure_def]
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hpi_meas : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      .pi s.countable_toSet fun i hi ↦ ht i hi
    have hpre_meas : MeasurableSet (sh ⁻¹' Set.pi s t) :=
      hsh_meas hpi_meas
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply hsh_meas hpi_meas,
      Measure.restrict_apply hpre_meas]
    let s' : Finset ℕ := s.image fun k ↦ u.length + k
    have hdisj : Disjoint (Finset.range u.length) s' := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [Finset.mem_range] at hi₁
      rw [Finset.mem_image] at hi₂
      obtain ⟨k, _, rfl⟩ := hi₂
      omega
    let T : ℕ → Set (CFBlock ℓ) := fun i ↦
      if hi : i < u.length then {u[i]} else t (i - u.length)
    have hset_eq : sh ⁻¹' (Set.pi s t) ∩ kaufmanBlockCyl u =
        Set.pi ((Finset.range u.length ∪ s' : Finset ℕ) : Set ℕ) T := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        Finset.mem_union, mem_kaufmanBlockCyl_iff]
      constructor
      · rintro ⟨h1, h2⟩ i (hi_lt | hi_s')
        · rw [Finset.mem_range] at hi_lt
          simp only [T, dite_eq_left hi_lt, Set.mem_singleton_iff]
          exact h2 i hi_lt
        · rw [Finset.mem_image] at hi_s'
          obtain ⟨k, hk, rfl⟩ := hi_s'
          have hnot : ¬ (u.length + k < u.length) := by omega
          simp only [T, dite_eq_right hnot, Nat.add_sub_cancel_left]
          exact h1 k hk
      · intro hall
        refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_⟩
        · have hm := hall (u.length + k) (Or.inr (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
          have hnot : ¬ (u.length + k < u.length) := by omega
          simpa only [T, dite_eq_right hnot, Nat.add_sub_cancel_left] using hm
        · have hm := hall i (Or.inl (Finset.mem_range.mpr hi))
          simpa only [T, dite_eq_left hi, Set.mem_singleton_iff] using hm
    rw [hset_eq]
    have hν_pi : ν (Set.pi ((Finset.range u.length ∪ s' : Finset ℕ) : Set ℕ) T) =
        ∏ i ∈ Finset.range u.length ∪ s', (kaufmanBlockPMF ℓ).toMeasure (T i) := by
      dsimp only [ν]
      rw [kaufmanPathMeasure_def]
      refine Measure.infinitePi_pi _ fun i hi ↦ ?_
      dsimp only [T]
      split_ifs with hlt
      · exact MeasurableSet.singleton _
      · have hi_s' : i ∈ s' :=
          (Finset.mem_union.mp hi).resolve_left (by rw [Finset.mem_range]; exact hlt)
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi_s'
        simpa only [Nat.add_sub_cancel_left] using ht k hk
    rw [hν_pi, Finset.prod_union hdisj]
    have hprod_left : (∏ i ∈ Finset.range u.length, (kaufmanBlockPMF ℓ).toMeasure (T i)) = c := by
      dsimp only [c, ν]
      rw [kaufmanPathMeasure_def, kaufmanBlockCyl_def,
        Measure.infinitePi_pi _ fun _ _ ↦ by
          split_ifs; exacts [MeasurableSet.singleton _, MeasurableSet.univ]]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' : i < u.length := Finset.mem_range.mp hi
      simp only [T, dite_eq_left hi']
    have hprod_right : (∏ i ∈ s', (kaufmanBlockPMF ℓ).toMeasure (T i)) =
        ∏ k ∈ s, (kaufmanBlockPMF ℓ).toMeasure (t k) := by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hnot : ¬ (u.length + k < u.length) := by omega
      simp only [T, dite_eq_right hnot, Nat.add_sub_cancel_left]
    rw [hprod_left, hprod_right, ← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul]
  calc μL = (1 : ℝ≥0∞) • μL := (one_smul _ _).symm
    _ = (c * c⁻¹) • μL := by rw [ENNReal.mul_inv_cancel hc_ne0 hc_top]
    _ = c • (c⁻¹ • μL) := mul_smul c c⁻¹ μL
    _ = c • ν := by rw [hinv_eq]

/-- **Self-similar stopping-cut disintegration**: for every bounded continuous `f : ℝ → ℂ`,
`ℓ ≥ 1`, and `R ≥ 1`, the integral against `kaufmanMeasure ℓ` decomposes over
`kaufmanStoppingCut ℓ R` as a weighted sum of integrals along `kaufmanWordParam u`. -/
theorem integral_kaufmanMeasure_eq_sum_stoppingCut {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {f : ℝ → ℂ} (hf_cont : Continuous f) {M : ℝ} (hf_bound : ∀ x, ‖f x‖ ≤ M) :
    ∫ ξ, f ξ ∂(kaufmanMeasure ℓ) =
      ∑ u ∈ kaufmanStoppingCut ℓ R,
        (kaufmanWordProb u : ℂ) * ∫ y, f (kaufmanWordParam u y) ∂(kaufmanMeasure ℓ) := by
  have hf_comp_cont : Continuous (fun ω ↦ f (kaufmanEval ℓ ω)) :=
    hf_cont.comp (continuous_kaufmanEval hℓ)
  have hf_int_P : Integrable (fun ω ↦ f (kaufmanEval ℓ ω)) (kaufmanPathMeasure ℓ) :=
    Integrable.of_bound hf_comp_cont.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ hf_bound _)
  rw [kaufmanMeasure_def, integral_map (measurable_kaufmanEval hℓ).aemeasurable
    hf_cont.aestronglyMeasurable]
  rw [← setIntegral_univ, ← iUnion_blockCyl_stoppingCut hℓ hR]
  have hunion_int : ∫ ω in ⋃ u ∈ kaufmanStoppingCut ℓ R, kaufmanBlockCyl u,
      f (kaufmanEval ℓ ω) ∂(kaufmanPathMeasure ℓ) =
      ∑ u ∈ kaufmanStoppingCut ℓ R,
        ∫ ω in kaufmanBlockCyl u, f (kaufmanEval ℓ ω) ∂(kaufmanPathMeasure ℓ) :=
    integral_biUnion_finset (kaufmanStoppingCut ℓ R)
      (fun u _ ↦ measurableSet_kaufmanBlockCyl u)
      (pairwiseDisjoint_blockCyl_stoppingCut hℓ hR) (fun _ _ ↦ hf_int_P.integrableOn)
  rw [hunion_int]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let sh : (ℕ → CFBlock ℓ) → (ℕ → CFBlock ℓ) := fun ω k ↦ ω (u.length + k)
  have hsh_meas : Measurable sh := by fun_prop
  have hcongr : EqOn (fun ω ↦ f (kaufmanEval ℓ ω))
      (fun ω ↦ f (kaufmanWordParam u (kaufmanEval ℓ (sh ω)))) (kaufmanBlockCyl u) :=
    fun ω hω ↦ congrArg f (kaufmanEval_eq_wordParam_of_mem_blockCyl hℓ hω)
  rw [setIntegral_congr_fun (measurableSet_kaufmanBlockCyl u) hcongr]
  have hg_meas : AEStronglyMeasurable (fun τ ↦ f (kaufmanWordParam u (kaufmanEval ℓ τ)))
      (((kaufmanPathMeasure ℓ).restrict (kaufmanBlockCyl u)).map sh) := by
    have hparam_meas : Measurable (fun y ↦ f (kaufmanWordParam u y)) := by
      rw [funext (kaufmanWordParam_def u)]
      refine hf_cont.measurable.comp ?_
      rw [funext (cylinderParamEval_def _ _)]
      fun_prop
    exact (hparam_meas.comp (measurable_kaufmanEval hℓ)).aestronglyMeasurable
  rw [← integral_map hsh_meas.aemeasurable hg_meas, map_shift_restrict_blockCyl u,
    integral_smul_measure]
  have hparam_aesm : AEStronglyMeasurable (fun y ↦ f (kaufmanWordParam u y))
      ((kaufmanPathMeasure ℓ).map (kaufmanEval ℓ)) := by
    have hparam_meas : Measurable (fun y ↦ f (kaufmanWordParam u y)) := by
      rw [funext (kaufmanWordParam_def u)]
      refine hf_cont.measurable.comp ?_
      rw [funext (cylinderParamEval_def _ _)]
      fun_prop
    exact hparam_meas.aestronglyMeasurable
  rw [← integral_map (measurable_kaufmanEval hℓ).aemeasurable hparam_aesm,
    ← kaufmanMeasure_def, ← kaufmanWordProb_def, Complex.real_smul]

private lemma disjoint_openCylinder_stoppingCut {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {u v : List (CFBlock ℓ)} (hu : u ∈ kaufmanStoppingCut ℓ R)
    (hv : v ∈ kaufmanStoppingCut ℓ R) (hne : u ≠ v) :
    Disjoint (openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)))
      (openCylinder (kaufmanWordSeq v) (v.length * (2 * ℓ))) := by
  have hpdisj := pairwiseDisjoint_blockCyl_stoppingCut hℓ hR hu hv hne
  wlog hle : u.length ≤ v.length generalizing u v
  · exact (this hv hu hne.symm hpdisj.symm (Nat.le_of_not_le hle)).symm
  have hnot_pref : ¬ (u <+: v) := fun hp ↦ hne (stoppingCut_prefix_free hℓ hR hu hv hp)
  have hex_idx : ∃ i : ℕ, ∃ hi : i < u.length, u[i] ≠ v[i]'((hi.trans_le hle)) := by
    by_contra hall
    push Not at hall
    refine hnot_pref ⟨v.drop u.length, List.ext_getElem (by simp [hle]) fun i hi₁ hi₂ ↦ ?_⟩
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]
      exact hall i hiu
    · rw [List.getElem_append_right (Nat.not_lt.mp hiu), List.getElem_drop]
      congr 1; omega
  obtain ⟨i, hiu, hbi_ne⟩ := hex_idx
  have hiv : i < v.length := hiu.trans_le hle
  have hex_dig : ∃ r : Fin (2 * ℓ), (u[i]).digit r ≠ (v[i]).digit r := by
    by_contra hall
    push Not at hall
    exact hbi_ne (CFBlock.ext hall)
  obtain ⟨r, hr_ne⟩ := hex_dig
  let j : ℕ := i * (2 * ℓ) + r.val + 1
  have hpos : 0 < 2 * ℓ := by omega
  have hj1 : 1 ≤ j := by omega
  have hj2 : j ≤ u.length * (2 * ℓ) := by
    have : (i + 1) * (2 * ℓ) ≤ u.length * (2 * ℓ) := Nat.mul_le_mul_right _ (by omega)
    have hr_lt : r.val < 2 * ℓ := r.isLt
    dsimp only [j]; nlinarith
  have hdiv : (i * (2 * ℓ) + r.val) / (2 * ℓ) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (i * (2 * ℓ) + r.val) % (2 * ℓ) = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hdig_ne : kaufmanWordSeq u j ≠ kaufmanWordSeq v j := by
    dsimp only [j]
    rw [kaufmanWordSeq_succ, kaufmanWordSeq_succ, dite_eq_left hpos, dite_eq_left hpos,
      dite_eq_left (by rw [hdiv]; exact hiu), dite_eq_left (by rw [hdiv]; exact hiv)]
    intro heq
    apply hr_ne
    have hfin : (⟨(i * (2 * ℓ) + r.val) % (2 * ℓ), Nat.mod_lt _ hpos⟩ : Fin (2 * ℓ)) = r :=
      Fin.ext hmod
    have hu_blk : u[(i * (2 * ℓ) + r.val) / (2 * ℓ)]'(by rw [hdiv]; exact hiu) = u[i] := by
      simp [hdiv]
    have hv_blk : v[(i * (2 * ℓ) + r.val) / (2 * ℓ)]'(by rw [hdiv]; exact hiv) = v[i] := by
      simp [hdiv]
    rw [hu_blk, hv_blk, hfin] at heq
    exact heq
  have hsub : openCylinder (kaufmanWordSeq v) (v.length * (2 * ℓ)) ⊆
      openCylinder (kaufmanWordSeq v) (u.length * (2 * ℓ)) :=
    openCylinder_mono_subset (Nat.mul_le_mul_right _ hle)
      (fun _ hk _ ↦ kaufmanWordSeq_one_le v hk)
  exact (disjoint_openCylinder_of_exists_ne
    (fun _ hk _ ↦ kaufmanWordSeq_one_le u hk)
    (fun _ hk _ ↦ kaufmanWordSeq_one_le v hk) ⟨j, hj1, hj2, hdig_ne⟩).mono_right hsub

private lemma toReal_kaufmanMeasure_Icc_symm_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ'))
    (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (kaufmanMeasure ℓ (Set.Icc (x - r) (x + r))).toReal ≤
      8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * r ^ ϱ' := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hprob_μ : IsProbabilityMeasure (kaufmanMeasure ℓ) := isProbabilityMeasure_kaufmanMeasure hℓ1
  have hpos_r_case : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      (kaufmanMeasure ℓ (Set.Icc (x - s) (x + s))).toReal ≤
        8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * s ^ ϱ' := by
    intro s hs0 hs1
    set R₀ : ℝ := s ^ (-(1 / 2 : ℝ))
    have hR₀_ge1 : 1 ≤ R₀ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1 (by norm_num)
    have hR₀_pos : 0 < R₀ := by positivity
    have hR₀_inv_sq : 1 / R₀ ^ 2 = s := by
      dsimp only [R₀]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs0.le, one_div, ← Real.rpow_neg hs0.le]
      norm_num [Real.rpow_one]
    let U : Finset (List (CFBlock ℓ)) := kaufmanStoppingCut ℓ R₀
    classical
    let U_hit : Finset (List (CFBlock ℓ)) := U.filter fun u ↦
      (closedCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)) ∩ Set.Icc (x - s) (x + s)).Nonempty
    have hpre_sub : kaufmanEval ℓ ⁻¹' Set.Icc (x - s) (x + s) ⊆
        ⋃ u ∈ U_hit, kaufmanBlockCyl u := by
      intro ω hω
      have huniv : ω ∈ ⋃ u ∈ U, kaufmanBlockCyl u := by
        rw [iUnion_blockCyl_stoppingCut hℓ1 hR₀_ge1]; trivial
      rw [Set.mem_iUnion₂] at huniv ⊢
      obtain ⟨u, huU, hωu⟩ := huniv
      refine ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨kaufmanEval ℓ ω, ?_, hω⟩⟩, hωu⟩
      exact openCylinder_subset_closedCylinder _ _
        (kaufmanEval_mem_openCylinder_of_mem_blockCyl hℓ1 hωu)
    have hμ_le_sum : (kaufmanMeasure ℓ (Set.Icc (x - s) (x + s))).toReal ≤
        ∑ u ∈ U_hit, kaufmanWordProb u := by
      have hmap : kaufmanMeasure ℓ (Set.Icc (x - s) (x + s)) ≤
          ∑ u ∈ U_hit, kaufmanPathMeasure ℓ (kaufmanBlockCyl u) := by
        rw [kaufmanMeasure_def, Measure.map_apply (measurable_kaufmanEval hℓ1) measurableSet_Icc]
        exact (measure_mono hpre_sub).trans (measure_biUnion_finset_le U_hit _)
      have htop : (∑ u ∈ U_hit, kaufmanPathMeasure ℓ (kaufmanBlockCyl u)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun u _ ↦ measure_ne_top _ _
      exact (ENNReal.toReal_mono htop hmap).trans_eq
        (ENNReal.toReal_sum fun u _ ↦ measure_ne_top _ _)
    have hprob_u_le : ∀ u ∈ U_hit, kaufmanWordProb u ≤ s ^ ϱ' := fun u hu ↦ by
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have hden_ge : R₀ ≤ (kaufmanWordDen u : ℝ) :=
        (mem_kaufmanStoppingCut_bounds hℓ hR₀_ge1 huU).2.2.1
      calc kaufmanWordProb u
          ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ') := hprob u
        _ ≤ R₀ ^ (-2 * ϱ') :=
            Real.rpow_le_rpow_of_nonpos hR₀_pos hden_ge (by linarith [hϱ'.1])
        _ = s ^ ϱ' := by
            dsimp only [R₀]
            rw [← Real.rpow_mul hs0.le]
            congr 1; ring
    have hcard_bound : (U_hit.card : ℝ) ≤ 8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 := by
      set B : ℝ := (kaufmanScaleFactor ℓ : ℝ)
      have hB_pos : 0 < B := by
        have := two_le_kaufmanScaleFactor ℓ
        dsimp only [B]; positivity
      have hopen_sub : ∀ u ∈ U_hit,
          openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)) ⊆
            Set.Icc (x - 2 * s) (x + 2 * s) := fun u hu ↦ by
        obtain ⟨huU, y₀, hy₀_cl, hy₀_Icc⟩ := Finset.mem_filter.mp hu
        have hden_ge : R₀ ≤ (kaufmanWordDen u : ℝ) :=
          (mem_kaufmanStoppingCut_bounds hℓ hR₀_ge1 huU).2.2.1
        have hdiam_le :
            Metric.diam (closedCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ))) ≤ s := by
          calc Metric.diam (closedCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)))
              ≤ 1 / (kaufmanWordDen u : ℝ) ^ 2 :=
                diam_closedCylinder_le_one_div_sq fun _ hj _ ↦ kaufmanWordSeq_one_le u hj
            _ ≤ 1 / R₀ ^ 2 :=
                one_div_le_one_div_of_le (pow_pos hR₀_pos 2)
                  (pow_le_pow_left₀ hR₀_pos.le hden_ge 2)
            _ = s := hR₀_inv_sq
        intro z hz
        have hz_cl := openCylinder_subset_closedCylinder _ _ hz
        have hdist : |z - y₀| ≤ s := by
          rw [← Real.dist_eq]
          exact (Metric.dist_le_diam_of_mem
            (isCompact_closedCylinder _ _).isBounded hz_cl hy₀_cl).trans hdiam_le
        rw [abs_le] at hdist
        exact ⟨by linarith [hy₀_Icc.1, hdist.1], by linarith [hy₀_Icc.2, hdist.2]⟩
      have hvol_lb : ∀ u ∈ U_hit,
          s / (2 * B ^ 2) ≤
            (volume (openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)))).toReal := fun u hu ↦ by
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have hden_ub : (kaufmanWordDen u : ℝ) ≤ B * R₀ :=
          (mem_kaufmanStoppingCut_bounds hℓ hR₀_ge1 huU).2.2.2.1
        have ha : ∀ j, 1 ≤ j → j ≤ u.length * (2 * ℓ) → 1 ≤ kaufmanWordSeq u j :=
          fun _ hj _ ↦ kaufmanWordSeq_one_le u hj
        have hden_pos : (0 : ℝ) < kaufmanWordDen u := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
        rw [volume_openCylinder ha,
          ENNReal.toReal_ofReal (by positivity), ← diam_cylinder ha]
        calc s / (2 * B ^ 2)
            = 1 / (2 * (B * R₀) ^ 2) := by
              rw [mul_pow, ← hR₀_inv_sq]; field_simp
          _ ≤ 1 / (2 * (kaufmanWordDen u : ℝ) ^ 2) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hden_pos.le hden_ub 2) zero_le_two)
          _ ≤ Metric.diam (GenContFract.cylinder (kaufmanWordSeq u) (u.length * (2 * ℓ))) :=
              one_div_two_mul_sq_le_diam_cylinder ha
      have hpdisj_open : (U_hit : Set (List (CFBlock ℓ))).PairwiseDisjoint
          (fun u ↦ openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ))) :=
        fun u hu v hv hne ↦ disjoint_openCylinder_stoppingCut hℓ1 hR₀_ge1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1 hne
      have hunion_vol : volume (⋃ u ∈ U_hit,
            openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ))) ≤
          volume (Set.Icc (x - 2 * s) (x + 2 * s)) :=
        measure_mono (Set.iUnion₂_subset hopen_sub)
      rw [measure_biUnion_finset hpdisj_open (fun _ _ ↦ isOpen_openCylinder _ _ |>.measurableSet),
        Real.volume_Icc] at hunion_vol
      have hsum_le : ∑ u ∈ U_hit,
          (volume (openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)))).toReal ≤ 4 * s := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion_vol
        rw [ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_sum (fun u _ ↦ ne_top_of_le_ne_top
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
            (measure_mono ((openCylinder_subset_closedCylinder _ _).trans
              (closedCylinder_subset_Icc_zero_one fun _ hj _ ↦ kaufmanWordSeq_one_le u hj))))]
          at h1
        linarith
      have hcard_mul : (U_hit.card : ℝ) * (s / (2 * B ^ 2)) ≤ 4 * s := by
        calc (U_hit.card : ℝ) * (s / (2 * B ^ 2))
            = ∑ _u ∈ U_hit, (s / (2 * B ^ 2)) := by simp
          _ ≤ ∑ u ∈ U_hit,
                (volume (openCylinder (kaufmanWordSeq u) (u.length * (2 * ℓ)))).toReal :=
              Finset.sum_le_sum hvol_lb
          _ ≤ 4 * s := hsum_le
      have hdiv_pos : 0 < s / (2 * B ^ 2) := by positivity
      rw [← le_div_iff₀ hdiv_pos] at hcard_mul
      calc (U_hit.card : ℝ)
          ≤ (4 * s) / (s / (2 * B ^ 2)) := hcard_mul
        _ = 8 * B ^ 2 := by field_simp; ring
    calc (kaufmanMeasure ℓ (Set.Icc (x - s) (x + s))).toReal
        ≤ ∑ u ∈ U_hit, kaufmanWordProb u := hμ_le_sum
      _ ≤ ∑ _u ∈ U_hit, s ^ ϱ' := Finset.sum_le_sum hprob_u_le
      _ = (U_hit.card : ℝ) * s ^ ϱ' := by simp
      _ ≤ 8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * s ^ ϱ' :=
          mul_le_mul_of_nonneg_right hcard_bound (by positivity)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [sub_zero, add_zero, Real.zero_rpow hϱ'.1.ne', mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hC_pos : 0 < 8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 := by
      have := two_le_kaufmanScaleFactor ℓ; positivity
    let δ : ℝ := min 1 ((ε / (8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2)) ^ (1 / ϱ'))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hC_pos) _)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hsub_Icc : Set.Icc x x ⊆ Set.Icc (x - δ) (x + δ) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    calc (kaufmanMeasure ℓ (Set.Icc x x)).toReal
        ≤ (kaufmanMeasure ℓ (Set.Icc (x - δ) (x + δ))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_Icc)
      _ ≤ 8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * δ ^ ϱ' := hpos_r_case hδ_pos hδ_le1
      _ ≤ 8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 *
            (((ε / (8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2)) ^ (1 / ϱ')) ^ ϱ') := by
          gcongr
          · exact hϱ'.1.le
          · exact min_le_right _ _
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hϱ'.1.ne', Real.rpow_one]
          exact mul_div_cancel₀ ε hC_pos.ne'
  · exact hpos_r_case hr_pos hr1

/-- **Frostman ball property of Kaufman's block measure**: when every block word satisfies
`kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')`, `kaufmanMeasure ℓ` is a
`(ϱ', ENNReal.ofReal (8 * B_ℓ ^ 2), 1)`-Frostman measure. -/
theorem isFrostmanMeasure_kaufmanMeasure {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')) :
    IsFrostmanMeasure (kaufmanMeasure ℓ) ϱ'
      (ENNReal.ofReal (8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2)) 1 := by
  have hprob_μ : IsProbabilityMeasure (kaufmanMeasure ℓ) :=
    isProbabilityMeasure_kaufmanMeasure (by omega)
  refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofReal_ne_top fun x r hr ↦ ?_
  have hr0 : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hle := toReal_kaufmanMeasure_Icc_symm_le hℓ hϱ' hprob x hr0 hr1
  rw [Real.closedBall_eq_Icc, ← ENNReal.ofReal_toReal (measure_ne_top (kaufmanMeasure ℓ) _)]
  calc ENNReal.ofReal (kaufmanMeasure ℓ (Set.Icc (x - r) (x + r))).toReal
      ≤ ENNReal.ofReal (8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * (r : ℝ) ^ ϱ') :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2) * (r : ℝ≥0∞) ^ ϱ' := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hr0 hϱ'.1.le,
          ENNReal.ofReal_coe_nnreal]

/-- **Frostman interval bound of Kaufman's block measure**: for all `a ≤ b`,
`(kaufmanMeasure ℓ (Set.Icc a b)).toReal ≤ 8 * B_ℓ ^ 2 * (b - a) ^ ϱ'`. -/
theorem toReal_kaufmanMeasure_Icc_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ'))
    {a b : ℝ} (hab : a ≤ b) :
    (kaufmanMeasure ℓ (Set.Icc a b)).toReal ≤
      8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * (b - a) ^ ϱ' := by
  have hprob_μ : IsProbabilityMeasure (kaufmanMeasure ℓ) :=
    isProbabilityMeasure_kaufmanMeasure (by omega)
  set d : ℝ := b - a
  have hd0 : 0 ≤ d := sub_nonneg.mpr hab
  by_cases hd1 : d ≤ 1
  · have hsub : Set.Icc a b ⊆ Set.Icc (a - d) (a + d) :=
      Set.Icc_subset_Icc (by linarith) (by dsimp only [d]; linarith)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (toReal_kaufmanMeasure_Icc_symm_le hℓ hϱ' hprob a hd0 hd1)
  · push Not at hd1
    have hμ_le1 : (kaufmanMeasure ℓ (Set.Icc a b)).toReal ≤ 1 := by
      have h1 : kaufmanMeasure ℓ (Set.Icc a b) ≤ kaufmanMeasure ℓ Set.univ :=
        measure_mono (Set.subset_univ _)
      rw [measure_univ] at h1
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
    have hB : (2 : ℝ) ≤ kaufmanScaleFactor ℓ := by exact_mod_cast two_le_kaufmanScaleFactor ℓ
    have hC_ge1 : (1 : ℝ) ≤ 8 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 := by nlinarith
    have hd_rpow : (1 : ℝ) ≤ d ^ ϱ' := Real.one_le_rpow hd1.le hϱ'.1.le
    exact hμ_le1.trans (one_le_mul_of_one_le_of_one_le hC_ge1 hd_rpow)

/-! ### Euclidean Continuant-Pair Injectivity -/

private lemma cfDenSeq_eq_one_iff_of_two_le_first {a : ℕ → ℕ} {n : ℕ}
    (ha1 : 2 ≤ a 1) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {k : ℕ} (hk : k ≤ n) :
    cfDenSeq a k = 1 ↔ k = 0 := by
  refine ⟨fun h1 ↦ ?_, fun hk0 ↦ hk0 ▸ cfDenSeq_zero a⟩
  by_contra hne
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
  have hge2 : 2 ≤ cfDenSeq a k := by
    calc 2 ≤ a 1 := ha1
      _ = cfDenSeq a 1 := (cfDenSeq_one a).symm
      _ ≤ cfDenSeq a k := cfDenSeq_mono (fun j hj1 hj2 ↦ ha j hj1 (hj2.trans hk)) hk1
  omega

private lemma cfDenSeq_pair_inj {a b : ℕ → ℕ} :
    ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
      2 ≤ a 1 → (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) →
      2 ≤ b 1 → (∀ j, 1 ≤ j → j ≤ m → 1 ≤ b j) →
      cfDenSeq a n = cfDenSeq b m → cfDenSeq a (n - 1) = cfDenSeq b (m - 1) →
      n = m ∧ ∀ j, 1 ≤ j → j ≤ n → a j = b j
  | 0, _, hn, _, _, _, _, _, _, _ => by omega
  | 1, m, _, hm, _, _, hb1, hb, hq, hqp => by
    have h10 : (1 : ℕ) - 1 = 0 := rfl
    rw [h10, cfDenSeq_zero] at hqp
    have hm1_zero : m - 1 = 0 :=
      (cfDenSeq_eq_one_iff_of_two_le_first hb1 hb (Nat.sub_le m 1)).mp hqp.symm
    have hm_eq : m = 1 := by omega
    subst hm_eq
    refine ⟨rfl, fun j hj1 hj2 ↦ ?_⟩
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa [cfDenSeq_one] using hq
  | k + 2, m, _, hm, ha1, ha, hb1, hb, hq, hqp => by
    have hqp_gt1 : 1 < cfDenSeq a (k + 1) := by
      have h1 : cfDenSeq a 1 ≤ cfDenSeq a (k + 1) :=
        cfDenSeq_mono (fun j hj1 hj2 ↦ ha j hj1 (by omega)) (by omega)
      rw [cfDenSeq_one] at h1
      omega
    have hm_sub_ne0 : m - 1 ≠ 0 := by
      intro h0
      have hsub_k : k + 2 - 1 = k + 1 := rfl
      rw [hsub_k, h0, cfDenSeq_zero] at hqp
      omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have hsub_k : k + 2 - 1 = k + 1 := rfl
    have hsub_m : m' + 2 - 1 = m' + 1 := rfl
    rw [hsub_k, hsub_m] at hqp
    have ha_rec := cfDenSeq_add_two a k
    have hb_rec := cfDenSeq_add_two b m'
    have ha_lt : cfDenSeq a k < cfDenSeq a (k + 1) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [cfDenSeq_zero]; exact hqp_gt1
      · exact cfDenSeq_strictMono_of_pos (fun j hj1 hj2 ↦ ha j hj1 (by omega))
          (by omega) (by omega)
    have hb_lt : cfDenSeq b m' < cfDenSeq b (m' + 1) := by
      rcases eq_or_ne m' 0 with rfl | hm'0
      · rw [cfDenSeq_zero, ← hqp]; exact hqp_gt1
      · exact cfDenSeq_strictMono_of_pos (fun j hj1 hj2 ↦ hb j hj1 (by omega))
          (by omega) (by omega)
    have ha_div : cfDenSeq a (k + 2) / cfDenSeq a (k + 1) = a (k + 2) := by
      rw [ha_rec, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt ha_lt, Nat.zero_add]
    have hb_div : cfDenSeq b (m' + 2) / cfDenSeq b (m' + 1) = b (m' + 2) := by
      rw [hb_rec, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hb_lt, Nat.zero_add]
    have ha_mod : cfDenSeq a (k + 2) % cfDenSeq a (k + 1) = cfDenSeq a k := by
      rw [ha_rec, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
    have hb_mod : cfDenSeq b (m' + 2) % cfDenSeq b (m' + 1) = cfDenSeq b m' := by
      rw [hb_rec, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    have hlast_eq : a (k + 2) = b (m' + 2) := by rw [← ha_div, ← hb_div, hq, hqp]
    have hprev2_eq : cfDenSeq a k = cfDenSeq b m' := by rw [← ha_mod, ← hb_mod, hq, hqp]
    obtain ⟨hlen_eq, hdig_eq⟩ := cfDenSeq_pair_inj (n := k + 1) (m := m' + 1)
      (by omega) (by omega) ha1 (fun j h1 h2 ↦ ha j h1 (by omega))
      hb1 (fun j h1 h2 ↦ hb j h1 (by omega)) hqp (by simpa using hprev2_eq)
    have hkm : k = m' := by omega
    subst hkm
    refine ⟨rfl, fun j hj1 hj2 ↦ ?_⟩
    by_cases hj_last : j = k + 2
    · subst hj_last; exact hlast_eq
    · exact hdig_eq j hj1 (by omega)

/-- **Euclidean continuant-pair injectivity**: distinct non-empty block words `u ≠ v` have
distinct continuant pairs `(kaufmanWordDen u, kaufmanWordDenPrev u)`. -/
theorem kaufman_wordDen_pair_ne_of_ne {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u v : List (CFBlock ℓ)}
    (hu : 1 ≤ u.length) (hv : 1 ≤ v.length) (hne : u ≠ v) :
    (kaufmanWordDen u, kaufmanWordDenPrev u) ≠ (kaufmanWordDen v, kaufmanWordDenPrev v) := by
  intro heq
  obtain ⟨hq, hqp⟩ := Prod.mk.inj heq
  have hnu : 1 ≤ u.length * (2 * ℓ) := by
    have : 1 * 2 ≤ u.length * (2 * ℓ) := Nat.mul_le_mul hu (by omega)
    omega
  have hnv : 1 ≤ v.length * (2 * ℓ) := by
    have : 1 * 2 ≤ v.length * (2 * ℓ) := Nat.mul_le_mul hv (by omega)
    omega
  rw [kaufmanWordDenPrev_def, kaufmanWordDenPrev_def,
    cfDenPrev_eq_sub_one _ hnu, cfDenPrev_eq_sub_one _ hnv] at hqp
  obtain ⟨hlen_mul, hdig_eq⟩ := cfDenSeq_pair_inj hnu hnv
    (by rw [kaufmanWordSeq_one_eq_two hℓ hu])
    (fun _ hj _ ↦ kaufmanWordSeq_one_le u hj)
    (by rw [kaufmanWordSeq_one_eq_two hℓ hv])
    (fun _ hj _ ↦ kaufmanWordSeq_one_le v hj) hq hqp
  have hlen : u.length = v.length := Nat.eq_of_mul_eq_mul_right (by omega) hlen_mul
  refine hne (List.ext_getElem hlen fun i hiu hiv ↦ CFBlock.ext fun r ↦ ?_)
  let j : ℕ := i * (2 * ℓ) + r.val + 1
  have hpos : 0 < 2 * ℓ := by omega
  have hj1 : 1 ≤ j := by omega
  have hj2 : j ≤ u.length * (2 * ℓ) := by
    have : (i + 1) * (2 * ℓ) ≤ u.length * (2 * ℓ) := Nat.mul_le_mul_right _ (by omega)
    have hr_lt : r.val < 2 * ℓ := r.isLt
    dsimp only [j]; nlinarith
  have hd := hdig_eq j hj1 hj2
  dsimp only [j] at hd
  have hdiv : (i * (2 * ℓ) + r.val) / (2 * ℓ) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (i * (2 * ℓ) + r.val) % (2 * ℓ) = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  rw [kaufmanWordSeq_succ, kaufmanWordSeq_succ, dite_eq_left hpos, dite_eq_left hpos,
    dite_eq_left (by rw [hdiv]; exact hiu), dite_eq_left (by rw [hdiv]; exact hiv)] at hd
  have hfin : (⟨(i * (2 * ℓ) + r.val) % (2 * ℓ), Nat.mod_lt _ hpos⟩ : Fin (2 * ℓ)) = r :=
    Fin.ext hmod
  have hu_blk : u[(i * (2 * ℓ) + r.val) / (2 * ℓ)]'(by rw [hdiv]; exact hiu) = u[i] := by
    simp [hdiv]
  have hv_blk : v[(i * (2 * ℓ) + r.val) / (2 * ℓ)]'(by rw [hdiv]; exact hiv) = v[i] := by
    simp [hdiv]
  rw [hu_blk, hv_blk, hfin] at hd
  exact hd

end PaperLib.DiophantineApproximation
