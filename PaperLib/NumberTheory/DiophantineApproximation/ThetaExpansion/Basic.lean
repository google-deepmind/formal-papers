module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ENat.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Generalized Gauss Map and Digit Sequences in $\theta$-Expansions

Foundational theory of the generalized Gauss map $T_\theta : \mathbb{R} \to \mathbb{R}$, extended
natural-number and natural-number $\theta$-digits, and non-terminating $\theta$-expansions for
parameters $\theta > 0$ (and in particular $\theta^2 = 1 / m$ for $m \in \mathbb{N}_{>0}$).

## Main declarations

* `ThetaExpansion.gaussMap`, `ThetaExpansion.gaussMap_def`, `ThetaExpansion.gaussMap_zero`,
  `ThetaExpansion.gaussMap_of_mem`, `ThetaExpansion.gaussMap_of_not_mem`,
  `ThetaExpansion.gaussMap_nonneg`, `ThetaExpansion.gaussMap_lt`,
  `ThetaExpansion.iterate_gaussMap_mem_Icc`, `ThetaExpansion.gaussMap_eq_zero_iff`,
  `ThetaExpansion.gaussMap_self_eq_zero`: definition, basic range bounds, forward invariance of
  `[0, θ]`, zero locus, and self-vanishing at $\theta$ when $\theta^2 = 1 / m$.
* `ThetaExpansion.two_le_of_not_isSquare`, `ThetaExpansion.two_le_of_sq_eq_inv`,
  `ThetaExpansion.irrational_of_sq_eq_inv_not_isSquare`, `ThetaExpansion.le_floor_inv_mul`:
  number-theoretic parameter bounds, irrationality of $\theta = 1 / \sqrt{m}$ for non-square $m$,
  and the floor lower bound $m \le \lfloor 1 / (\theta x) \rfloor$ on $(0, \theta]$.
* `ThetaExpansion.digit`, `ThetaExpansion.digit_def`, `ThetaExpansion.digit_zero_left`,
  `ThetaExpansion.digit_zero_right`, `ThetaExpansion.digit_succ`, `ThetaExpansion.digit_succ_succ`,
  `ThetaExpansion.le_digit_of_mem_Icc`, `ThetaExpansion.digit_eq_iff_iterate_mem`,
  `ThetaExpansion.digit_self_succ_succ`: `ℕ∞`-valued $\theta$-expansion digits, shift identities,
  cylinder interval equivalence, and termination of $\theta$ after the first digit.
* `ThetaExpansion.natDigit`, `ThetaExpansion.natDigit_def`, `ThetaExpansion.natDigit_zero_left`,
  `ThetaExpansion.natDigit_zero_right`: `ℕ`-valued digits defaulting to `0` at `⊤`.
* `ThetaExpansion.InfiniteExpansion`, `ThetaExpansion.infiniteExpansion_def`,
  `ThetaExpansion.infiniteExpansion_iff_iterate_ne_zero`,
  `ThetaExpansion.infiniteExpansion_gaussMap`, `ThetaExpansion.coe_natDigit_eq_digit`,
  `ThetaExpansion.le_natDigit_of_infiniteExpansion`, `ThetaExpansion.natDigit_eq_floor`,
  `ThetaExpansion.iterate_gaussMap_eq_inv_add`: non-terminating $\theta$-expansions, orbit
  non-vanishing equivalence, shift invariance, floor representation, and the continued-fraction
  step recurrence $T_\theta^n(x) = 1 / (a_{n+1}\theta + T_\theta^{n+1}(x))$.

## References

* Andreas Rusu, Gabriela Ileana Sebe, *Hausdorff Dimension of Growth Rate Level Sets in
  $θ$-expansions*, arXiv:2604.00587 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ThetaExpansion

section GaussMap

/-- Generalized Gauss map $T_\theta : \mathbb{R} \to \mathbb{R}$ for $\theta > 0$, given by
$\frac{1}{x} - \theta \lfloor \frac{1}{\theta x} \rfloor$ on $(0, \theta]$ and `0` elsewhere. -/
noncomputable def gaussMap (θ x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ θ then 1 / x - θ * ↑⌊1 / (θ * x)⌋ else 0

/-- Definitional unfolding of `ThetaExpansion.gaussMap`. -/
theorem gaussMap_def (θ x : ℝ) :
    gaussMap θ x = if 0 < x ∧ x ≤ θ then 1 / x - θ * ↑⌊1 / (θ * x)⌋ else 0 := rfl

/-- The generalized Gauss map vanishes at `0`. -/
@[simp]
theorem gaussMap_zero (θ : ℝ) : gaussMap θ 0 = 0 := by
  simp [gaussMap]

/-- Explicit formula for `ThetaExpansion.gaussMap` on `(0, θ]`. -/
theorem gaussMap_of_mem {θ x : ℝ} (hx : x ∈ Set.Ioc 0 θ) :
    gaussMap θ x = 1 / x - θ * ↑⌊1 / (θ * x)⌋ := by
  simp [gaussMap, hx.1, hx.2]

/-- Outside `(0, θ]`, `ThetaExpansion.gaussMap` vanishes. -/
theorem gaussMap_of_not_mem {θ x : ℝ} (hx : x ∉ Set.Ioc 0 θ) :
    gaussMap θ x = 0 := by
  rw [gaussMap_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hx

/-- For `0 < θ`, `ThetaExpansion.gaussMap` takes nonnegative values everywhere. -/
theorem gaussMap_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ gaussMap θ x := by
  by_cases hx : x ∈ Set.Ioc 0 θ
  · rw [gaussMap_of_mem hx]
    have hfl : (⌊1 / (θ * x)⌋ : ℝ) ≤ 1 / (θ * x) := Int.floor_le _
    have hmul_le : θ * (⌊1 / (θ * x)⌋ : ℝ) ≤ θ * (1 / (θ * x)) :=
      mul_le_mul_of_nonneg_left hfl hθ.le
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hdiv : θ * (1 / (θ * x)) = 1 / x := by field_simp
    linarith
  · rw [gaussMap_of_not_mem hx]

/-- For `0 < θ`, `ThetaExpansion.gaussMap` is strictly bounded above by `θ` everywhere. -/
theorem gaussMap_lt {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : gaussMap θ x < θ := by
  by_cases hx : x ∈ Set.Ioc 0 θ
  · rw [gaussMap_of_mem hx]
    have hfl : 1 / (θ * x) < (⌊1 / (θ * x)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul_lt : θ * (1 / (θ * x)) < θ * ((⌊1 / (θ * x)⌋ : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hfl hθ
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hdiv : θ * (1 / (θ * x)) = 1 / x := by field_simp
    linarith
  · rw [gaussMap_of_not_mem hx]
    exact hθ

/-- For `0 < θ`, the closed interval `[0, θ]` is forward-invariant under
`ThetaExpansion.gaussMap`. -/
theorem iterate_gaussMap_mem_Icc {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ Set.Icc 0 θ) (n : ℕ) :
    (gaussMap θ)^[n] x ∈ Set.Icc 0 θ := by
  induction n with
  | zero => simpa using hx
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact ⟨gaussMap_nonneg hθ _, (gaussMap_lt hθ _).le⟩

/-- Characterization of the zeros of `ThetaExpansion.gaussMap` on `[0, θ]`. -/
theorem gaussMap_eq_zero_iff {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ Set.Icc 0 θ) :
    gaussMap θ x = 0 ↔ x = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ x = 1 / ((k : ℝ) * θ) := by
  constructor
  · intro h0
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hx_mem : x ∈ Set.Ioc 0 θ := ⟨hx_pos, hx.2⟩
      rw [gaussMap_of_mem hx_mem] at h0
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hfl_eq : (⌊1 / (θ * x)⌋ : ℝ) = 1 / (θ * x) := by
        have h1 : 1 / x = θ * (⌊1 / (θ * x)⌋ : ℝ) := sub_eq_zero.mp h0
        field_simp at h1 ⊢
        linarith
      have hfl_pos : (0 : ℝ) < (⌊1 / (θ * x)⌋ : ℝ) := by
        rw [hfl_eq]
        positivity
      have hfl_int_pos : (0 : ℤ) < ⌊1 / (θ * x)⌋ := Int.cast_pos.mp hfl_pos
      refine ⟨Int.toNat ⌊1 / (θ * x)⌋, by omega, ?_⟩
      have hk_cast : ((Int.toNat ⌊1 / (θ * x)⌋ : ℕ) : ℝ) = 1 / (θ * x) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_int_pos.le, hfl_eq]
      rw [hk_cast]
      field_simp
  · rintro (rfl | ⟨k, hk1, rfl⟩)
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hx_pos : 0 < 1 / ((k : ℝ) * θ) := by positivity
      have hx_mem : 1 / ((k : ℝ) * θ) ∈ Set.Ioc 0 θ := ⟨hx_pos, hx.2⟩
      rw [gaussMap_of_mem hx_mem]
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hinv : 1 / (θ * (1 / ((k : ℝ) * θ))) = (k : ℝ) := by field_simp
      rw [hinv, Int.floor_natCast]
      field_simp
      simp only [Int.cast_natCast]
      ring

/-- When `θ > 0` satisfies `θ ^ 2 = 1 / (m : ℝ)` (`m > 0`), `gaussMap θ θ = 0`. -/
theorem gaussMap_self_eq_zero {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) : gaussMap θ θ = 0 := by
  refine (gaussMap_eq_zero_iff hθ0 ⟨hθ0.le, le_rfl⟩).mpr (Or.inr ⟨m, hm0, ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hθ_ne : θ ≠ 0 := hθ0.ne'
  have hmul : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  field_simp
  linarith

end GaussMap

section ParameterHelpers

/-- A positive natural number that is not a perfect square is at least `2`. -/
theorem two_le_of_not_isSquare {m : ℕ} (hm0 : 0 < m) (hm_nsq : ¬ IsSquare m) : 2 ≤ m := by
  by_contra h
  have hm1 : m = 1 := by omega
  subst hm1
  exact hm_nsq ⟨1, rfl⟩

/-- If `0 < θ < 1` and `θ ^ 2 = 1 / (m : ℝ)` for `m : ℕ`, then `2 ≤ m`. -/
theorem two_le_of_sq_eq_inv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ}
    (hθm : θ ^ 2 = 1 / (m : ℝ)) : 2 ≤ m := by
  by_contra hm
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · simp only [CharP.cast_eq_zero, div_zero] at hθm
    nlinarith
  · simp only [Nat.cast_one, div_one] at hθm
    nlinarith

/-- If `θ > 0` satisfies `θ ^ 2 = 1 / (m : ℝ)` for a non-square `m : ℕ`, then `θ` is
irrational. -/
theorem irrational_of_sq_eq_inv_not_isSquare {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ}
    (hm_nsq : ¬ IsSquare m) (hθm : θ ^ 2 = 1 / (m : ℝ)) : Irrational θ := by
  have hirr : Irrational √(m : ℝ) := irrational_sqrt_natCast_iff.mpr hm_nsq
  have hsq : (θ⁻¹) ^ 2 = (m : ℝ) := by
    rw [inv_pow, hθm, one_div, inv_inv]
  have hsqrt : √(m : ℝ) = θ⁻¹ := by
    rw [← hsq, Real.sqrt_sq (inv_nonneg.mpr hθ0.le)]
  rw [hsqrt] at hirr
  exact hirr.of_inv

/-- Floor lower bound `(m : ℤ) ≤ ⌊1 / (θ * x)⌋` for `x ∈ (0, θ]` when `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem le_floor_inv_mul {θ x : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hx0 : 0 < x) (hxθ : x ≤ θ) :
    (m : ℤ) ≤ ⌊1 / (θ * x)⌋ := by
  rw [Int.le_floor, Int.cast_natCast, le_div_iff₀ (mul_pos hθ0 hx0)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hm_sq : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hm_ne]
  have hmul : (m : ℝ) * (θ * x) ≤ (m : ℝ) * (θ * θ) := by gcongr
  nlinarith

end ParameterHelpers

section Digits

/-- The `n`-th $\theta$-expansion digit of `x : ℝ` in `ℕ∞`, with `digit θ x 0 = ⊤` by
convention and `digit θ x (n + 1) = ⌊1 / (θ * (gaussMap θ)^[n] x)⌋` when
`(gaussMap θ)^[n] x ≠ 0` (and `⊤` when `(gaussMap θ)^[n] x = 0`). -/
noncomputable def digit (θ x : ℝ) (n : ℕ) : ℕ∞ :=
  if n = 0 then ⊤
  else
    let y := (gaussMap θ)^[n - 1] x
    if y = 0 then ⊤ else (Int.toNat ⌊1 / (θ * y)⌋ : ℕ∞)

/-- Definitional unfolding of `ThetaExpansion.digit`. -/
theorem digit_def (θ x : ℝ) (n : ℕ) :
    digit θ x n =
      if n = 0 then ⊤
      else
        let y := (gaussMap θ)^[n - 1] x
        if y = 0 then ⊤ else (Int.toNat ⌊1 / (θ * y)⌋ : ℕ∞) := rfl

/-- Every $\theta$-digit of `0` is `⊤`. -/
@[simp]
theorem digit_zero_left (θ : ℝ) (n : ℕ) : digit θ 0 n = ⊤ := by
  simp [digit, Function.iterate_fixed (gaussMap_zero θ)]

/-- The `0`-th $\theta$-digit of any `x : ℝ` is `⊤` by convention. -/
@[simp]
theorem digit_zero_right (θ x : ℝ) : digit θ x 0 = ⊤ := by
  simp [digit]

/-- Successor step formula for `ThetaExpansion.digit`. -/
theorem digit_succ (θ x : ℝ) (n : ℕ) :
    digit θ x (n + 1) =
      if (gaussMap θ)^[n] x = 0 then ⊤
      else (Int.toNat ⌊1 / (θ * (gaussMap θ)^[n] x)⌋ : ℕ∞) := by
  simp [digit]

/-- Shift identity relating the digits of `x` and `gaussMap θ x`. -/
theorem digit_succ_succ (θ x : ℝ) (n : ℕ) :
    digit θ x (n + 2) = digit θ (gaussMap θ x) (n + 1) := by
  rw [digit_succ, digit_succ, Function.iterate_succ_apply]

/-- Lower bound `(m : ℕ∞) ≤ digit θ x n` for `x ∈ [0, θ]` when `θ ^ 2 = 1 / (m : ℝ)`. -/
theorem le_digit_of_mem_Icc {θ x : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hx : x ∈ Set.Icc 0 θ) (n : ℕ) :
    (m : ℕ∞) ≤ digit θ x n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [digit_succ]
    set y := (gaussMap θ)^[k] x
    have hy : y ∈ Set.Icc 0 θ := iterate_gaussMap_mem_Icc hθ0 hx k
    split_ifs with hy0
    · exact le_top
    · rw [Nat.cast_le]
      have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hfl : (m : ℤ) ≤ ⌊1 / (θ * y)⌋ := le_floor_inv_mul hθ0 hm0 hθm hy_pos hy.2
      omega

/-- Cylinder interval characterization of `digit θ x (n + 1) = (d : ℕ∞)` for `1 ≤ d`. -/
theorem digit_eq_iff_iterate_mem {θ x : ℝ} (hθ0 : 0 < θ) (hx : x ∈ Set.Icc 0 θ) (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    digit θ x (n + 1) = (d : ℕ∞) ↔
      (gaussMap θ)^[n] x ∈ Set.Ioc (1 / (((d : ℝ) + 1) * θ)) (1 / ((d : ℝ) * θ)) := by
  have hy_icc : (gaussMap θ)^[n] x ∈ Set.Icc 0 θ := iterate_gaussMap_mem_Icc hθ0 hx n
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  constructor
  · intro hdig
    rw [digit_succ] at hdig
    split_ifs at hdig with hy0
    · simp at hdig
    · rw [Nat.cast_inj] at hdig
      have hy_pos : 0 < (gaussMap θ)^[n] x := lt_of_le_of_ne hy_icc.1 (Ne.symm hy0)
      have hfl_eq : ⌊1 / (θ * (gaussMap θ)^[n] x)⌋ = (d : ℤ) := by omega
      have hlow : (d : ℝ) ≤ 1 / (θ * (gaussMap θ)^[n] x) := by
        have h := Int.floor_le (1 / (θ * (gaussMap θ)^[n] x))
        rwa [hfl_eq, Int.cast_natCast] at h
      have hhigh : 1 / (θ * (gaussMap θ)^[n] x) < (d : ℝ) + 1 := by
        have h := Int.lt_floor_add_one (1 / (θ * (gaussMap θ)^[n] x))
        rwa [hfl_eq, Int.cast_natCast] at h
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ (mul_pos hd1_pos hθ0)]
        rw [div_lt_iff₀ (mul_pos hθ0 hy_pos)] at hhigh
        linarith
      · rw [le_div_iff₀ (mul_pos hd_pos hθ0)]
        rw [le_div_iff₀ (mul_pos hθ0 hy_pos)] at hlow
        linarith
  · rintro ⟨hlow, hhigh⟩
    have hy_pos : 0 < (gaussMap θ)^[n] x :=
      lt_trans (div_pos one_pos (mul_pos hd1_pos hθ0)) hlow
    have hy0 : (gaussMap θ)^[n] x ≠ 0 := hy_pos.ne'
    rw [div_lt_iff₀ (mul_pos hd1_pos hθ0)] at hlow
    rw [le_div_iff₀ (mul_pos hd_pos hθ0)] at hhigh
    have hfl_low : (d : ℝ) ≤ 1 / (θ * (gaussMap θ)^[n] x) := by
      rw [le_div_iff₀ (mul_pos hθ0 hy_pos)]
      linarith
    have hfl_high : 1 / (θ * (gaussMap θ)^[n] x) < (d : ℝ) + 1 := by
      rw [div_lt_iff₀ (mul_pos hθ0 hy_pos)]
      linarith
    have hfl_eq : ⌊1 / (θ * (gaussMap θ)^[n] x)⌋ = (d : ℤ) :=
      Int.floor_eq_iff.mpr ⟨hfl_low, hfl_high⟩
    rw [digit_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0), hfl_eq]
    simp

/-- For `θ > 0` with `θ ^ 2 = 1 / (m : ℝ)` (`m > 0`), all digits of `θ` from index `2`
onward are `⊤`. -/
theorem digit_self_succ_succ {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (n : ℕ) : digit θ θ (n + 2) = ⊤ := by
  rw [digit_succ_succ, gaussMap_self_eq_zero hθ0 hm0 hθm, digit_zero_left]

/-- Natural-number coercion of `ThetaExpansion.digit θ x n`, defaulting to `0` at `⊤`. -/
noncomputable def natDigit (θ x : ℝ) (n : ℕ) : ℕ :=
  (digit θ x n).untopD 0

/-- Definitional unfolding of `ThetaExpansion.natDigit`. -/
theorem natDigit_def (θ x : ℝ) (n : ℕ) :
    natDigit θ x n = (digit θ x n).untopD 0 := rfl

/-- Every natural-number $\theta$-digit of `0` is `0`. -/
@[simp]
theorem natDigit_zero_left (θ : ℝ) (n : ℕ) : natDigit θ 0 n = 0 := by
  rw [natDigit_def, digit_zero_left]
  rfl

/-- The `0`-th natural-number $\theta$-digit of any `x : ℝ` is `0`. -/
@[simp]
theorem natDigit_zero_right (θ x : ℝ) : natDigit θ x 0 = 0 := by
  rw [natDigit_def, digit_zero_right]
  rfl

end Digits

section InfiniteExpansion

/-- Predicate asserting that `x : ℝ` has a non-terminating $\theta$-expansion, i.e., all
digits at indices `n ≥ 1` are finite (`≠ ⊤`). -/
def InfiniteExpansion (θ x : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → digit θ x n ≠ ⊤

/-- Definitional unfolding of `ThetaExpansion.InfiniteExpansion`. -/
theorem infiniteExpansion_def (θ x : ℝ) :
    InfiniteExpansion θ x = (∀ n : ℕ, 1 ≤ n → digit θ x n ≠ ⊤) := rfl

/-- `0` does not have a non-terminating $\theta$-expansion. -/
@[simp]
theorem not_infiniteExpansion_zero (θ : ℝ) : ¬ InfiniteExpansion θ 0 := by
  intro h
  exact h 1 le_rfl (digit_zero_left θ 1)

/-- A real number `x` has a non-terminating $\theta$-expansion if and only if no forward
iterate `(gaussMap θ)^[n] x` equals `0`. -/
theorem infiniteExpansion_iff_iterate_ne_zero (θ x : ℝ) :
    InfiniteExpansion θ x ↔ ∀ n : ℕ, (gaussMap θ)^[n] x ≠ 0 := by
  rw [infiniteExpansion_def]
  constructor
  · intro h n hn0
    have hdig : digit θ x (n + 1) ≠ ⊤ := h (n + 1) (by omega)
    rw [digit_succ] at hdig
    simp [hn0] at hdig
  · intro h n hn
    cases n with
    | zero => omega
    | succ k =>
      rw [digit_succ, ite_eq_right_iff.mpr (fun hk ↦ absurd hk (h k))]
      exact ENat.natCast_ne_top _

/-- If `x` has a non-terminating $\theta$-expansion, then so does `gaussMap θ x`. -/
theorem infiniteExpansion_gaussMap {θ x : ℝ} (hx : InfiniteExpansion θ x) :
    InfiniteExpansion θ (gaussMap θ x) := by
  rw [infiniteExpansion_iff_iterate_ne_zero] at hx ⊢
  intro n
  rw [← Function.iterate_succ_apply]
  exact hx (n + 1)

/-- For `x` with a non-terminating $\theta$-expansion and `n ≥ 1`, coercing `natDigit θ x n`
to `ℕ∞` recovers `digit θ x n`. -/
theorem coe_natDigit_eq_digit {θ x : ℝ} (hinf : InfiniteExpansion θ x)
    {n : ℕ} (hn : 1 ≤ n) : (natDigit θ x n : ℕ∞) = digit θ x n := by
  rw [natDigit_def]
  cases h : digit θ x n with
  | top => exact absurd h (hinf n hn)
  | coe d => rfl

/-- Lower bound `m ≤ natDigit θ x n` for `x ∈ [0, θ]` having a non-terminating
$\theta$-expansion when `θ ^ 2 = 1 / (m : ℝ)` (`m > 0`). -/
theorem le_natDigit_of_infiniteExpansion {θ x : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hx : x ∈ Set.Icc 0 θ) (hinf : InfiniteExpansion θ x)
    {n : ℕ} (hn : 1 ≤ n) : m ≤ natDigit θ x n := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natDigit_eq_digit hinf hn]
  exact le_digit_of_mem_Icc hθ0 hm0 hθm hx n

/-- Floor formula for `natDigit θ x n` when `x ∈ [0, θ]` has a non-terminating
$\theta$-expansion and `n ≥ 1`. -/
theorem natDigit_eq_floor {θ x : ℝ} (hθ0 : 0 < θ) (hx : x ∈ Set.Icc 0 θ)
    (hinf : InfiniteExpansion θ x) {n : ℕ} (hn : 1 ≤ n) :
    (natDigit θ x n : ℝ) = ⌊1 / (θ * (gaussMap θ)^[n - 1] x)⌋ := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    set y := (gaussMap θ)^[k] x
    have hy0 : y ≠ 0 := (infiniteExpansion_iff_iterate_ne_zero θ x).mp hinf k
    have hy_icc : y ∈ Set.Icc 0 θ := iterate_gaussMap_mem_Icc hθ0 hx k
    have hy_pos : 0 < y := lt_of_le_of_ne hy_icc.1 (Ne.symm hy0)
    have hfl_nonneg : 0 ≤ ⌊1 / (θ * y)⌋ := Int.floor_nonneg.mpr (by positivity)
    rw [natDigit_def, digit_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]
    change ((Int.toNat ⌊1 / (θ * y)⌋ : ℕ) : ℝ) = ⌊1 / (θ * y)⌋
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nonneg]

/-- Continued-fraction recurrence for iterates of `gaussMap θ` along a non-terminating
$\theta$-expansion. -/
theorem iterate_gaussMap_eq_inv_add {θ x : ℝ} (hθ0 : 0 < θ) (hx : x ∈ Set.Icc 0 θ)
    (hinf : InfiniteExpansion θ x) (n : ℕ) :
    (gaussMap θ)^[n] x =
      1 / ((natDigit θ x (n + 1) : ℝ) * θ + (gaussMap θ)^[n + 1] x) := by
  set y := (gaussMap θ)^[n] x
  have hy0 : y ≠ 0 := (infiniteExpansion_iff_iterate_ne_zero θ x).mp hinf n
  have hy_icc : y ∈ Set.Icc 0 θ := iterate_gaussMap_mem_Icc hθ0 hx n
  have hy_ioc : y ∈ Set.Ioc 0 θ := ⟨lt_of_le_of_ne hy_icc.1 (Ne.symm hy0), hy_icc.2⟩
  have hstep : (gaussMap θ)^[n + 1] x = 1 / y - θ * ↑⌊1 / (θ * y)⌋ := by
    rw [Function.iterate_succ_apply', gaussMap_of_mem hy_ioc]
  have hdig : (natDigit θ x (n + 1) : ℝ) = ⌊1 / (θ * y)⌋ := by
    simpa [y] using natDigit_eq_floor hθ0 hx hinf (by omega : 1 ≤ n + 1)
  rw [hdig, hstep]
  have hsum : (⌊1 / (θ * y)⌋ : ℝ) * θ + (1 / y - θ * ↑⌊1 / (θ * y)⌋) = 1 / y := by ring
  rw [hsum, one_div_one_div]

end InfiniteExpansion

end ThetaExpansion
