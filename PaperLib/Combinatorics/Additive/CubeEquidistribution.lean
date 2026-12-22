module

public import PaperLib.Combinatorics.Additive.CubeLinearForm
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Sum Bias and Equidistribution on Combinatorial Cubes

This module establishes exponential-sum bias and Fourier equidistribution bounds for linear forms
over finite prime fields restricted to combinatorial cubes `S ^ n ⊆ (Fin n → ZMod p)`, following
W. T. Gowers and T. Karam (*Electron. J. Combin.* 30 (2023), no. 3, Paper No. 3.41):

1. **Single-coordinate exponential-sum bias (`ZMod.norm_expect_stdAddChar_mul_le`)**: For prime
   `p`, `S : Finset (ZMod p)` with `2 ≤ S.card`, and `t ≠ 0`, the uniform average of
   `ZMod.stdAddChar (t * u)` over `u ∈ S` has complex norm at most `1 - (p : ℝ)⁻¹ ^ 2`.
2. **Fourier equidistribution of separated tuples (`LinearMap.abs_cubeDensity_sub_inv_pow_le`,
   `LinearMap.abs_cubeDensity_bool_sub_inv_pow_le`)**: For an `r`-separated family
   `φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` and `2 ≤ S.card`, every joint fiber
   `∀ i, φ i x = y i` on `S ^ n` (and in particular on `{0, 1} ^ n`) has density within
   `(1 - (p : ℝ)⁻¹ ^ 2) ^ r` of `(p : ℝ)⁻¹ ^ k`.
3. **Strict-subset conjunction bound (`LinearMap.cubeDensity_forall_mem_le_of_isSeparated`)**:
   Summing the fiber equidistribution bound over proper subsets `E i ≠ Finset.univ` bounds the
   cube density of `∀ i, φ i x ∈ E i` by
   `(p - 1 : ℝ) ^ k * ((p : ℝ)⁻¹ ^ k + (1 - (p : ℝ)⁻¹ ^ 2) ^ r)`.
4. **Sharpness and low-prime witnesses**: Concrete positive and negative witnesses on `ZMod 3` and
   `ZMod 5` verifying joint satisfiability and necessity of `2 ≤ S.card` and `t ≠ 0`.

## Main declarations

* `ZMod.norm_expect_stdAddChar_mul_le`: single-coordinate exponential-sum bias bound on `ZMod p`.
* `LinearMap.abs_cubeDensity_sub_inv_pow_le`: Fourier equidistribution bound on `S ^ n` for
  `r`-separated families of `ZMod p`-linear forms.
* `LinearMap.abs_cubeDensity_bool_sub_inv_pow_le`: specialization to the Boolean cube `{0, 1} ^ n`.
* `LinearMap.cubeDensity_forall_mem_le_of_isSeparated`: upper bound on the cube density of
  strict-subset conjunctions `∀ i, φ i x ∈ E i` for `r`-separated linear forms.
* `ZMod.norm_expect_stdAddChar_mul_witness_zmod_three`,
  `ZMod.not_norm_expect_stdAddChar_mul_of_card_one_zmod_three`,
  `ZMod.not_norm_expect_stdAddChar_mul_of_zero_zmod_three`,
  `LinearMap.abs_cubeDensity_bool_witness_zmod_five`: concrete witnesses on `ZMod 3` and `ZMod 5`.

## References

* Thomas Karam, *On small densities defined without pseudorandomness*, arXiv:2405.04391 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Function
open scoped BigOperators

/-! ### Exponential-Sum Bias Bound on `ZMod p` -/

namespace ZMod

section ExpBias

private noncomputable def shiftInt (p : ℕ) (θ : ℝ) (v : ZMod p) : ℤ :=
  round ((2 * Real.pi * (v.val : ℝ) / p - θ) / (2 * Real.pi))

private noncomputable def shiftAngle (p : ℕ) (θ : ℝ) (v : ZMod p) : ℝ :=
  2 * Real.pi * (v.val : ℝ) / p - θ - 2 * Real.pi * (shiftInt p θ v : ℝ)

private lemma abs_shiftAngle_le_pi (p : ℕ) (θ : ℝ) (v : ZMod p) :
    |shiftAngle p θ v| ≤ Real.pi := by
  let x : ℝ := (2 * Real.pi * (v.val : ℝ) / p - θ) / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hshift : shiftAngle p θ v = 2 * Real.pi * (x - (round x : ℝ)) := by
    simp only [shiftAngle, shiftInt, x]
    rw [mul_sub, mul_div_cancel₀ _ hpi.ne']
  rw [hshift, abs_mul, abs_of_pos hpi]
  calc
    2 * Real.pi * |x - (round x : ℝ)| ≤ 2 * Real.pi * (1 / 2) := by
      gcongr
      exact abs_sub_round x
    _ = Real.pi := by ring

private lemma cos_shiftAngle (p : ℕ) (θ : ℝ) (v : ZMod p) :
    Real.cos (shiftAngle p θ v) = Real.cos (2 * Real.pi * (v.val : ℝ) / p - θ) := by
  rw [show 2 * Real.pi * (v.val : ℝ) / p - θ =
      shiftAngle p θ v + (shiftInt p θ v : ℝ) * (2 * Real.pi) by simp only [shiftAngle]; ring,
    Real.cos_add_int_mul_two_pi]

private lemma card_filter_abs_shiftAngle_lt_le {p : ℕ} [Fact p.Prime]
    (T : Finset (ZMod p)) (θ : ℝ) (j : ℕ) :
    (T.filter fun v ↦ |shiftAngle p θ v| < (j : ℝ) * (Real.pi / p)).card ≤ j := by
  let B : Finset (ZMod p) := T.filter fun v ↦ |shiftAngle p θ v| < (j : ℝ) * (Real.pi / p)
  by_cases hB : B.Nonempty
  · let a : ZMod p → ℤ := fun v ↦ (v.val : ℤ) - (p : ℤ) * shiftInt p θ v
    have ha_inj : Function.Injective a := fun _ _ h ↦ by
      simpa [a] using congrArg (Int.cast : ℤ → ZMod p) h
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hα : ∀ v, shiftAngle p θ v = 2 * Real.pi / p * (a v : ℝ) - θ := fun v ↦ by
      simp only [shiftAngle, a, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
      field_simp [hpR.ne']
      ring
    let m : ℤ := (B.image a).min' (hB.image a)
    have hsub : B.image a ⊆ Finset.Ico m (m + (j : ℤ)) := by
      intro y hy
      obtain ⟨v, hvB, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u₀, hu₀B, hu₀_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (B.image a) (hB.image a))
      have hm_le : m ≤ a v := Finset.min'_le (B.image a) (a v) (Finset.mem_image_of_mem a hvB)
      have hv_lt : |shiftAngle p θ v| < (j : ℝ) * (Real.pi / p) := (Finset.mem_filter.mp hvB).2
      have hu₀_lt : |shiftAngle p θ u₀| < (j : ℝ) * (Real.pi / p) :=
        (Finset.mem_filter.mp hu₀B).2
      have hdiffR : 2 * Real.pi / p * ((a v : ℝ) - (a u₀ : ℝ)) < 2 * Real.pi / p * (j : ℝ) := by
        calc
          2 * Real.pi / p * ((a v : ℝ) - (a u₀ : ℝ))
              = shiftAngle p θ v - shiftAngle p θ u₀ := by rw [hα v, hα u₀]; ring
          _ ≤ |shiftAngle p θ v - shiftAngle p θ u₀| := le_abs_self _
          _ ≤ |shiftAngle p θ v| + |shiftAngle p θ u₀| := abs_sub _ _
          _ < (j : ℝ) * (Real.pi / p) + (j : ℝ) * (Real.pi / p) := add_lt_add hv_lt hu₀_lt
          _ = 2 * Real.pi / p * (j : ℝ) := by ring
      have hltZ : a v - a u₀ < (j : ℤ) := Int.cast_lt.mp <| by
        have hpos : 0 ≤ 2 * Real.pi / p := by positivity
        simpa [Int.cast_sub] using lt_of_mul_lt_mul_left hdiffR hpos
      exact Finset.mem_Ico.mpr ⟨hm_le, by linarith [hu₀_eq]⟩
    exact (Finset.card_image_of_injective B ha_inj).symm.trans_le
      ((Finset.card_le_card hsub).trans (by simp [Int.card_Ico]))
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    dsimp only [B] at hB
    simp [hB]

private lemma two_mul_sum_sq_ge {m : ℕ} (hm : 2 ≤ m) :
    m ≤ 2 * ∑ j ∈ Finset.range m, j ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsq : 1 ≤ 2 * k ^ 2 := by nlinarith
    omega

private lemma sum_one_sub_cos_shiftAngle_ge {p : ℕ} [Fact p.Prime]
    {T : Finset (ZMod p)} (hT : 2 ≤ T.card) (θ : ℝ) :
    (T.card : ℝ) / (p : ℝ) ^ 2 ≤ ∑ v ∈ T, (1 - Real.cos (shiftAngle p θ v)) := by
  classical
  let emb : ZMod p ↪ ℝ ×ₗ ℕ :=
    ⟨fun v ↦ toLex (|shiftAngle p θ v|, v.val), fun _ _ h ↦
      ZMod.val_injective p (Prod.mk.inj (congrArg ofLex h)).2⟩
  let U : Finset (ℝ ×ₗ ℕ) := T.map emb
  have hU_card : U.card = T.card := Finset.card_map emb
  let e : Fin T.card ↪o ℝ ×ₗ ℕ := U.orderEmbOfFin hU_card
  have hbound : ∀ j : Fin T.card, (j.val : ℝ) * (Real.pi / p) ≤ (ofLex (e j)).1 := by
    intro j
    by_contra hlt
    push Not at hlt
    let B : Finset (ZMod p) := T.filter fun v ↦ |shiftAngle p θ v| < (j.val : ℝ) * (Real.pi / p)
    let g : Fin (j.val + 1) → ℝ ×ₗ ℕ := fun t ↦ e ⟨t.val, by omega⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Fin.ext (by simpa [g] using congrArg Fin.val (e.injective h))
    have hsub : Finset.univ.image g ⊆ B.map emb := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      let i : Fin T.card := ⟨t.val, by omega⟩
      obtain ⟨v, hvT, hv_eq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem U hU_card i)
      have hij : i ≤ j := Fin.le_def.mpr (Nat.lt_succ_iff.mp t.isLt)
      have hfst' : (ofLex (e i)).1 ≤ (ofLex (e j)).1 := by
        rcases Prod.Lex.le_iff.mp (e.monotone hij) with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hv_fst : |shiftAngle p θ v| = (ofLex (e i)).1 := by rw [← hv_eq]; rfl
      exact Finset.mem_map.mpr
        ⟨v, Finset.mem_filter.mpr ⟨hvT, (hv_fst ▸ hfst').trans_lt hlt⟩, hv_eq⟩
    have hcard_le : j.val + 1 ≤ B.card :=
      (by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin] :
        j.val + 1 = (Finset.univ.image g).card).trans_le
        ((Finset.card_le_card hsub).trans_eq (Finset.card_map emb))
    have hB_le := card_filter_abs_shiftAngle_lt_le T θ j.val
    dsimp only [B] at hcard_le
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    (T.card : ℝ) / (p : ℝ) ^ 2
        ≤ (2 * ∑ j ∈ Finset.range T.card, (j : ℝ) ^ 2) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast two_mul_sum_sq_ge hT) (by positivity)
    _ = ∑ j : Fin T.card, 2 / Real.pi ^ 2 * ((j.val : ℝ) * (Real.pi / p)) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [Real.pi_ne_zero]
    _ ≤ ∑ j : Fin T.card, 2 / Real.pi ^ 2 * ((ofLex (e j)).1) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnonneg : 0 ≤ (j.val : ℝ) * (Real.pi / p) := by positivity
          gcongr
          exact hbound j
    _ = ∑ v ∈ T, 2 / Real.pi ^ 2 * (shiftAngle p θ v) ^ 2 := by
          have hmap : ∑ j : Fin T.card, 2 / Real.pi ^ 2 * ((ofLex (e j)).1) ^ 2 =
              ∑ u ∈ U, 2 / Real.pi ^ 2 * ((ofLex u).1) ^ 2 := by
            rw [← Finset.map_orderEmbOfFin_univ U hU_card, Finset.sum_map]
            rfl
          rw [hmap, Finset.sum_map]
          exact Finset.sum_congr rfl fun v _ ↦ by
            have hsq : (ofLex (emb v)).1 ^ 2 = shiftAngle p θ v ^ 2 := by
              change |shiftAngle p θ v| ^ 2 = shiftAngle p θ v ^ 2
              exact sq_abs _
            rw [hsq]
    _ ≤ ∑ v ∈ T, (1 - Real.cos (shiftAngle p θ v)) :=
          Finset.sum_le_sum fun v _ ↦ by
            linarith [Real.cos_le_one_sub_mul_cos_sq (abs_shiftAngle_le_pi p θ v)]

/-- Exponential-sum bias bound on `ZMod p`: for prime `p`, `S : Finset (ZMod p)` with
`2 ≤ S.card`, and `t ≠ 0`, the average of `ZMod.stdAddChar (t * u)` over `u ∈ S` has norm at
most `1 - (p : ℝ)⁻¹ ^ 2`. -/
theorem norm_expect_stdAddChar_mul_le {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) {t : ZMod p} (ht : t ≠ 0) :
    ‖(S.card : ℂ)⁻¹ * ∑ u ∈ S, ZMod.stdAddChar (t * u)‖ ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
  have hinj : Function.Injective (fun u : ZMod p ↦ t * u) := mul_right_injective₀ ht
  let T : Finset (ZMod p) := S.image (t * ·)
  have hT_card : T.card = S.card := Finset.card_image_of_injective S hinj
  have hsum_eq : ∑ u ∈ S, stdAddChar (t * u) = ∑ v ∈ T, stdAddChar v :=
    (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
  let z : ℂ := ∑ v ∈ T, stdAddChar v
  let θ : ℝ := Complex.arg z
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
    have h1 : Complex.exp (-(θ : ℂ) * Complex.I) * z =
        (‖z‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      ring
    rw [h1, ← Complex.exp_add]
    simp
  have hnorm_z : ‖z‖ = ∑ v ∈ T, Real.cos (shiftAngle p θ v) := by
    have hre := congrArg Complex.re hrot
    rw [Complex.ofReal_re] at hre
    rw [← hre, show z = ∑ v ∈ T, stdAddChar v from rfl, Finset.mul_sum,
      show (∑ v ∈ T, Complex.exp (-(θ : ℂ) * Complex.I) * stdAddChar v).re =
        ∑ v ∈ T, (Complex.exp (-(θ : ℂ) * Complex.I) * stdAddChar v).re from
        map_sum Complex.reAddGroupHom _ T]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show stdAddChar v = stdAddChar ((v.val : ℤ) : ZMod p) by
      rw [Int.cast_natCast, natCast_zmod_val], stdAddChar_coe, ← Complex.exp_add,
      show -(θ : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I * ↑(v.val : ℤ) / ↑p =
        ((2 * Real.pi * (v.val : ℝ) / (p : ℝ) - θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, ← cos_shiftAngle p θ v]
  have hsub_ge : (T.card : ℝ) / (p : ℝ) ^ 2 ≤ (T.card : ℝ) - ‖z‖ := by
    rw [hnorm_z, show (T.card : ℝ) - ∑ v ∈ T, Real.cos (shiftAngle p θ v) =
        ∑ v ∈ T, (1 - Real.cos (shiftAngle p θ v)) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]]
    exact sum_one_sub_cos_shiftAngle_ge (by omega) θ
  have hz_le : ‖z‖ ≤ (S.card : ℝ) * (1 - (p : ℝ)⁻¹ ^ 2) := by
    rw [← hT_card]
    linarith [hsub_ge, show (T.card : ℝ) / (p : ℝ) ^ 2 = (T.card : ℝ) * (p : ℝ)⁻¹ ^ 2 by
      rw [inv_pow, div_eq_mul_inv]]
  rw [hsum_eq]
  change ‖(S.card : ℂ)⁻¹ * z‖ ≤ 1 - (p : ℝ)⁻¹ ^ 2
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (S.card : ℝ)⁻¹ * ‖z‖
        ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * (1 - (p : ℝ)⁻¹ ^ 2)) := by gcongr
    _ = 1 - (p : ℝ)⁻¹ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]

end ExpBias

end ZMod

/-! ### Fourier Equidistribution for Separated Linear Forms -/

namespace LinearMap

section Equidistribution

private lemma stdAddChar_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

private lemma one_sub_inv_sq_nonneg {p : ℕ} [Fact p.Prime] : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
  have hp_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) hp_two
  nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (p : ℝ))]

private lemma cubeDensity_eq_fourier_sum {p n k : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (y : Fin k → ZMod p) :
    (Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) : ℂ) =
      (p : ℂ)⁻¹ ^ k * ∑ a : Fin k → ZMod p,
        (S.card : ℂ)⁻¹ ^ n * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i)) := by
  classical
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpoint : ∀ x : Fin n → ZMod p, (if ∀ i, φ i x = y i then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ ^ k * ∑ a : Fin k → ZMod p,
        ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i)) := fun x ↦ by
    have hfactor : ∀ i : Fin k,
        (p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * (φ i x - y i)) =
          if φ i x = y i then (1 : ℂ) else 0 := fun i ↦ by
      rw [AddChar.sum_mulShift (φ i x - y i) (ZMod.isPrimitive_stdAddChar p), ZMod.card]
      by_cases hi : φ i x = y i
      · simp [hi, inv_mul_cancel₀ hp_ne]
      · simp [hi, sub_eq_zero.not.mpr hi]
    have hprod_ind : (∏ i : Fin k, (if φ i x = y i then (1 : ℂ) else 0)) =
        if ∀ i, φ i x = y i then (1 : ℂ) else 0 := by
      split_ifs with hx
      · exact Finset.prod_eq_one fun i _ ↦ by simp [hx i]
      · obtain ⟨i, _⟩ := not_forall.mp hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by split_ifs; rfl)
    calc
      (if ∀ i, φ i x = y i then (1 : ℂ) else 0)
          = ∏ i : Fin k, ((p : ℂ)⁻¹ * ∑ a : ZMod p,
              ZMod.stdAddChar (a * (φ i x - y i))) := by
            rw [← hprod_ind]
            exact Finset.prod_congr rfl fun i _ ↦ (hfactor i).symm
      _ = (p : ℂ)⁻¹ ^ k * ∑ a : Fin k → ZMod p,
            ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Fintype.prod_sum]
            congr 1
            exact Finset.sum_congr rfl fun a _ ↦ (stdAddChar_sum _ _).symm
  rw [Finset.cubeDensity_def]
  push_cast
  rw [div_eq_inv_mul, ← inv_pow, Finset.card_filter]
  push_cast
  simp_rw [hpoint, ← Finset.mul_sum]
  rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]

private lemma norm_fourier_coeff_le {p n k : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (y : Fin k → ZMod p) (a : Fin k → ZMod p) :
    ‖(S.card : ℂ)⁻¹ ^ n * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
        ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i))‖ ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ (∑ i : Fin k, a i • φ i).zmodSupport.card := by
  let ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := ∑ i : Fin k, a i • φ i
  let c₀ : ZMod p := - ∑ i : Fin k, a i * y i
  have harg : ∀ x : Fin n → ZMod p,
      ∑ i : Fin k, a i * (φ i x - y i) =
        c₀ + ∑ z : Fin n, ψ (Pi.single z 1) * x z := fun x ↦ by
    have h1 : ∑ i : Fin k, a i * (φ i x - y i) =
        (∑ i : Fin k, a i * φ i x) - ∑ i : Fin k, a i * y i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin k, a i * φ i x = ψ x := by
      simp [ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h1, h2, linearForm_apply_eq_sum]
    simp_rw [mul_comm (x _) (ψ _), c₀]
    ring
  have hsum_fact :
      (S.card : ℂ)⁻¹ ^ n * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i)) =
        ZMod.stdAddChar c₀ * ∏ z : Fin n,
          ((S.card : ℂ)⁻¹ * ∑ u ∈ S, ZMod.stdAddChar (ψ (Pi.single z 1) * u)) := by
    calc
      (S.card : ℂ)⁻¹ ^ n * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i))
          = ZMod.stdAddChar c₀ * ((∏ _z : Fin n, (S.card : ℂ)⁻¹) *
              ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
                ∏ z : Fin n, ZMod.stdAddChar (ψ (Pi.single z 1) * x z)) := by
            simp_rw [harg, AddChar.map_add_eq_mul, stdAddChar_sum, ← Finset.mul_sum,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
      _ = ZMod.stdAddChar c₀ * ∏ z : Fin n,
            ((S.card : ℂ)⁻¹ * ∑ u ∈ S, ZMod.stdAddChar (ψ (Pi.single z 1) * u)) := by
            rw [Finset.sum_prod_piFinset S
              (fun z u ↦ ZMod.stdAddChar (ψ (Pi.single z 1) * u)),
              ← Finset.prod_mul_distrib]
  rw [hsum_fact, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, norm_prod]
  have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfactor : ∀ z : Fin n,
      ‖(S.card : ℂ)⁻¹ * ∑ u ∈ S, ZMod.stdAddChar (ψ (Pi.single z 1) * u)‖ ≤
        if z ∈ ψ.zmodSupport then 1 - (p : ℝ)⁻¹ ^ 2 else 1 := fun z ↦ by
    by_cases hz : z ∈ ψ.zmodSupport
    · simp only [hz, ↓reduceIte]
      exact ZMod.norm_expect_stdAddChar_mul_le hS ((mem_zmodSupport_iff ψ z).mp hz)
    · simp only [hz, ↓reduceIte]
      have hz0 : ψ (Pi.single z 1) = 0 := not_ne_iff.mp ((mem_zmodSupport_iff ψ z).not.mp hz)
      simp [hz0, inv_mul_cancel₀ hS_ne]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun z _ ↦ hfactor z).trans_eq ?_
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Fourier equidistribution bound for `r`-separated families of `ZMod p`-linear forms on a
combinatorial cube `S ^ n` with `2 ≤ S.card`: every target `y : Fin k → ZMod p` has fiber
density within `(1 - (p : ℝ)⁻¹ ^ 2) ^ r` of `(p : ℝ)⁻¹ ^ k`. -/
theorem abs_cubeDensity_sub_inv_pow_le {p n k r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : LinearMap.IsSeparated r φ) (y : Fin k → ZMod p) :
    |Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) - (p : ℝ)⁻¹ ^ k| ≤
      (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
  classical
  let F : (Fin k → ZMod p) → ℂ := fun a ↦
    (S.card : ℂ)⁻¹ ^ n * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      ZMod.stdAddChar (∑ i : Fin k, a i * (φ i x - y i))
  have hF0 : F 0 = 1 := by
    have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [F]
    simp [inv_mul_cancel₀ (pow_ne_zero n hS_ne)]
  have hdiff :
      ((Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) - (p : ℝ)⁻¹ ^ k : ℝ) : ℂ) =
        (p : ℂ)⁻¹ ^ k * ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p), F a := by
    push_cast
    rw [cubeDensity_eq_fourier_sum φ y,
      ← Finset.add_sum_erase Finset.univ F (Finset.mem_univ 0), hF0]
    ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbase_le_one : 1 - (p : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p : ℝ)⁻¹]
  rw [show |Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) - (p : ℝ)⁻¹ ^ k| =
      ‖(p : ℂ)⁻¹ ^ k * ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p), F a‖ by
    rw [← hdiff, Complex.norm_real, Real.norm_eq_abs],
    norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hsum_le : ‖∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p), F a‖ ≤
      (p : ℝ) ^ k * (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
    have hterm : ∀ a ∈ Finset.univ.erase (0 : Fin k → ZMod p),
        ‖F a‖ ≤ (1 - (p : ℝ)⁻¹ ^ 2) ^ r :=
      fun a ha ↦ (norm_fourier_coeff_le hS φ y a).trans
        (pow_le_pow_of_le_one one_sub_inv_sq_nonneg hbase_le_one
          ((isSeparated_iff r φ).mp hsep a (Finset.mem_erase.mp ha).1))
    have hcard_le : ((Finset.univ.erase (0 : Fin k → ZMod p)).card : ℝ) ≤ (p : ℝ) ^ k := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp [ZMod.card]))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg one_sub_inv_sq_nonneg r)
  calc
    (p : ℝ)⁻¹ ^ k * ‖∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p), F a‖
        ≤ (p : ℝ)⁻¹ ^ k * ((p : ℝ) ^ k * (1 - (p : ℝ)⁻¹ ^ 2) ^ r) := by gcongr
    _ = (1 - (p : ℝ)⁻¹ ^ 2) ^ r := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp_pos.ne', one_pow, one_mul]

/-- Specialization of `LinearMap.abs_cubeDensity_sub_inv_pow_le` to the Boolean cube
`{0, 1} ^ n ⊆ (Fin n → ZMod p)`. -/
theorem abs_cubeDensity_bool_sub_inv_pow_le {p n k r : ℕ} [Fact p.Prime]
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : LinearMap.IsSeparated r φ) (y : Fin k → ZMod p) :
    |Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ i, φ i x = y i) -
        (p : ℝ)⁻¹ ^ k| ≤ (1 - (p : ℝ)⁻¹ ^ 2) ^ r :=
  abs_cubeDensity_sub_inv_pow_le
    (by rw [Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]) hsep y

/-- Upper bound on the cube density of a conjunction of strict-subset constraints `φ i x ∈ E i`
for an `r`-separated family of linear forms. -/
theorem cubeDensity_forall_mem_le_of_isSeparated {p n k r : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : LinearMap.IsSeparated r φ) {E : Fin k → Finset (ZMod p)}
    (hE : ∀ i, E i ≠ Finset.univ) :
    Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤
      (p - 1 : ℝ) ^ k * ((p : ℝ)⁻¹ ^ k + (1 - (p : ℝ)⁻¹ ^ 2) ^ r) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.cubeDensity_congr (Q := fun _ ↦ True) (fun _ _ ↦ by simp),
      Finset.cubeDensity_true hSne, pow_zero, one_mul, pow_zero]
    linarith [pow_nonneg (one_sub_inv_sq_nonneg (p := p)) r]
  · have hpart := Finset.cubeDensity_eq_sum_filter S
      (fun x ↦ ∀ i, φ i x ∈ E i) (fun x i ↦ φ i x)
    have hsum_eq : Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) =
        ∑ y ∈ Fintype.piFinset E, Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) := by
      rw [hpart, ← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset E))]
      · refine Finset.sum_congr rfl fun y hy ↦ Finset.cubeDensity_congr fun x _ ↦ ?_
        have hy' : ∀ i, y i ∈ E i := Fintype.mem_piFinset.mp hy
        exact ⟨fun ⟨_, hxy⟩ i ↦ congrFun hxy i,
          fun hxy ↦ ⟨fun i ↦ (hxy i).symm ▸ hy' i, funext hxy⟩⟩
      · intro y _ hy
        rw [Finset.cubeDensity_eq_zero_iff]
        rintro x _ ⟨hx, hxy⟩
        exact hy (Fintype.mem_piFinset.mpr fun i ↦ by rw [← congrFun hxy i]; exact hx i)
    have hfiber : ∀ y : Fin k → ZMod p,
        Finset.cubeDensity S (fun x ↦ ∀ i, φ i x = y i) ≤
          (p : ℝ)⁻¹ ^ k + (1 - (p : ℝ)⁻¹ ^ 2) ^ r := fun y ↦ by
      linarith [(abs_le.mp (abs_cubeDensity_sub_inv_pow_le hS hsep y)).2]
    have hcard_E : ((Fintype.piFinset E).card : ℝ) ≤ (p - 1 : ℝ) ^ k := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      calc
        ∏ i : Fin k, ((E i).card : ℝ) ≤ ∏ _i : Fin k, (p - 1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
          have hlt : (E i).card < p := by
            simpa [ZMod.card] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (hE i))
          have hcast : ((E i).card : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pred_of_lt hlt
          rwa [Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one] at hcast
        _ = (p - 1 : ℝ) ^ k := by simp
    have hrhs : 0 ≤ (p : ℝ)⁻¹ ^ k + (1 - (p : ℝ)⁻¹ ^ 2) ^ r :=
      add_nonneg (by positivity) (pow_nonneg one_sub_inv_sq_nonneg r)
    rw [hsum_eq]
    refine ((Finset.sum_le_sum fun y _ ↦ hfiber y).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right hcard_E hrhs)
    rw [Finset.sum_const, nsmul_eq_mul]

end Equidistribution

end LinearMap

/-! ### Concrete Witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

local instance instFactPrimeThreeEquidist : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveEquidist : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace ZMod

/-- Positive witness on `ZMod 3` for `ZMod.norm_expect_stdAddChar_mul_le` at `S = {0, 1}` and
`t = 1`. -/
theorem norm_expect_stdAddChar_mul_witness_zmod_three :
    ‖(({0, 1} : Finset (ZMod 3)).card : ℂ)⁻¹ *
        ∑ u ∈ ({0, 1} : Finset (ZMod 3)), ZMod.stdAddChar ((1 : ZMod 3) * u)‖ ≤
      1 - (3 : ℝ)⁻¹ ^ 2 :=
  norm_expect_stdAddChar_mul_le (p := 3) (S := {0, 1}) (by decide) (by decide)

/-- Negative sharpness witness on `ZMod 3` showing `2 ≤ S.card` is necessary in
`ZMod.norm_expect_stdAddChar_mul_le`. -/
theorem not_norm_expect_stdAddChar_mul_of_card_one_zmod_three :
    ¬ (‖(({0} : Finset (ZMod 3)).card : ℂ)⁻¹ *
          ∑ u ∈ ({0} : Finset (ZMod 3)), ZMod.stdAddChar ((1 : ZMod 3) * u)‖ ≤
        1 - (3 : ℝ)⁻¹ ^ 2) := by
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    AddChar.map_zero_eq_one, norm_one]
  norm_num

/-- Negative sharpness witness on `ZMod 3` showing `t ≠ 0` is necessary in
`ZMod.norm_expect_stdAddChar_mul_le`. -/
theorem not_norm_expect_stdAddChar_mul_of_zero_zmod_three :
    ¬ (‖(({0, 1} : Finset (ZMod 3)).card : ℂ)⁻¹ *
          ∑ u ∈ ({0, 1} : Finset (ZMod 3)), ZMod.stdAddChar ((0 : ZMod 3) * u)‖ ≤
        1 - (3 : ℝ)⁻¹ ^ 2) := by
  have hcard : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  simp [hcard]

end ZMod

namespace LinearMap

/-- Positive witness on `ZMod 5`: `φ _ := x 0 + x 1` is `2`-separated and satisfies the
Boolean-cube Fourier equidistribution bound on `ZMod 5`. -/
theorem abs_cubeDensity_bool_witness_zmod_five :
    let φ : Fin 1 → (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      fun _ ↦ LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 2 ↦ ZMod 5) 0 +
        LinearMap.proj (R := ZMod 5) (φ := fun _ : Fin 2 ↦ ZMod 5) 1
    LinearMap.IsSeparated 2 φ ∧
      |Finset.cubeDensity ({0, 1} : Finset (ZMod 5)) (fun x ↦ ∀ i, φ i x = 1) -
          (5 : ℝ)⁻¹ ^ 1| ≤ (1 - (5 : ℝ)⁻¹ ^ 2) ^ 2 := by
  intro φ
  have hsep : LinearMap.IsSeparated 2 φ := by
    rw [LinearMap.isSeparated_iff]
    intro a ha
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
    rw [show (∑ i : Fin 1, a i • φ i).zmodSupport = Finset.univ by
      ext j; fin_cases j <;> simp [φ, ha0], Finset.card_univ, Fintype.card_fin]
  exact ⟨hsep, abs_cubeDensity_bool_sub_inv_pow_le hsep (fun _ ↦ 1)⟩

end LinearMap

end Witnesses
