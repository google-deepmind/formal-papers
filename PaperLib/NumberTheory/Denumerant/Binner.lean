module

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Denumerant Recursion, Fractional-Part Identities, and Binner's Reduction

This module extends `PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius` (`Nat.denumerant`)
with cardinality bridges, base evaluations on `Fin 0` and `Fin 1`, strictly positive ternary
solution counts, `Fin.snoc` and ternary recursion formulas for integer and natural targets,
fractional-part and compounded-floor identities, and **Binner's pairwise-coprime reduction** for
ternary denumerants.

## Main declarations

- `Nat.denumerant_eq_natCard`, `Nat.denumerant_fin_zero`, `Nat.denumerant_fin_one`,
  `Nat.denumerant_fin_one_natCast`, `Nat.denumerant_fin_three_eq_ncard`,
  `Nat.denumerant_pos_fin_three_eq`: cardinality bridges and low-arity evaluations for
  `Nat.denumerant`.
- `Nat.denumerant_snoc`, `Nat.denumerant_snoc_of_le`, `Nat.denumerant_fin_three_eq_sum`,
  `Nat.denumerant_fin_three_eq_sum_of_le`: head/tail recursion over `Fin.snoc` and `Fin 3`.
- `Int.fract_intCast_div_eq_emod`, `Int.fract_natCast_sub_div`,
  `Int.fract_mul_div_eq_of_modEq`, `Int.floor_div_natCast_div`: fractional-part and compounded
  floor identities.
- `Nat.binner_gcds_pairwise_coprime`, `Nat.binner_reduced_pairwise_coprime`,
  `Nat.exists_binner_inverses`, `Int.binner_dvd_sub`, `Nat.binner_coord_decomp`,
  `Nat.binnerSolEquiv`, `Nat.binnerSolEquiv_apply`, `Nat.binnerSolEquiv_symm_apply`,
  `Nat.denumerant_binner_reduction`: Binner's pairwise-coprime reduction for ternary denumerants.

## References

* Max Aldrich, Daniel Gulbrandsen, Clara Keddy, *Enumerating Integral Points on Triangles in
  $\mathbb{R}^3$*, arXiv:2610.20899 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Cardinality bridges and low-arity evaluations -/

namespace Nat

/-- Expresses `Nat.denumerant a n` as `Nat.card {x : ι → ℕ // ∑ i, (a i : ℤ) * x i = n}`. -/
theorem denumerant_eq_natCard {ι : Type*} [Fintype ι] (a : ι → ℕ) (n : ℤ) :
    denumerant a n = Nat.card {x : ι → ℕ // ∑ i, (a i : ℤ) * (x i : ℤ) = n} := by
  rw [denumerant_def, coinRepSet_def, Set.ncard_ofPred]

/-- Denumerant of the empty tuple of weights: `1` at `n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem denumerant_fin_zero (a : Fin 0 → ℕ) (n : ℤ) :
    denumerant a n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    exact denumerant_zero fun i ↦ Fin.elim0 i
  · have hempty : coinRepSet a n = ∅ := by
      ext x
      simp only [mem_coinRepSet_iff, Fin.sum_univ_zero, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hn h.symm
    rw [denumerant_def, hempty, Set.ncard_empty]

/-- One-variable denumerant for a positive weight `0 < a 0` at `n : ℤ`:
`1` if `0 ≤ n ∧ (a 0 : ℤ) ∣ n`, else `0`. -/
theorem denumerant_fin_one {a : Fin 1 → ℕ} (ha : 0 < a 0) (n : ℤ) :
    denumerant a n = if 0 ≤ n ∧ (a 0 : ℤ) ∣ n then 1 else 0 := by
  rw [denumerant_def]
  split_ifs with hcond
  · obtain ⟨hn0, q, hq⟩ := hcond
    have ha_pos : (0 : ℤ) < a 0 := by exact_mod_cast ha
    have hq_nn : 0 ≤ q := by nlinarith
    let f : Fin 1 → ℕ := fun _ ↦ q.toNat
    have hset : coinRepSet a n = {f} := by
      ext x
      simp only [mem_coinRepSet_iff, Fin.sum_univ_one, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hxq : (a 0 : ℤ) * (x 0 : ℤ) = (a 0 : ℤ) * q := hx.trans hq
        have hx0 : (x 0 : ℤ) = q := mul_left_cancel₀ ha_pos.ne' hxq
        have hxeq : x 0 = q.toNat := by simpa using congrArg Int.toNat hx0
        ext i; fin_cases i
        exact hxeq
      · rintro rfl
        simp only [f, Int.toNat_of_nonneg hq_nn, ← hq]
    rw [hset, Set.ncard_singleton]
  · have hempty : coinRepSet a n = ∅ := by
      ext x
      simp only [mem_coinRepSet_iff, Fin.sum_univ_one, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hcond ⟨hx ▸ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ⟨x 0, hx.symm⟩⟩
    rw [hempty, Set.ncard_empty]

/-- One-variable denumerant for a positive weight `0 < a 0` at a natural target `(n : ℤ)`:
`1` if `a 0 ∣ n`, else `0`. -/
@[simp, grind =]
theorem denumerant_fin_one_natCast {a : Fin 1 → ℕ} (ha : 0 < a 0) (n : ℕ) :
    denumerant a (n : ℤ) = if a 0 ∣ n then 1 else 0 := by
  rw [denumerant_fin_one ha (n : ℤ)]
  simp only [Nat.cast_nonneg, Int.natCast_dvd_natCast, true_and]

/-- Expresses `Nat.denumerant ![a, b, c] (n : ℤ)` as `Set.ncard` of the natural solution set
`{x : Fin 3 → ℕ | a * x 0 + b * x 1 + c * x 2 = n}`. -/
theorem denumerant_fin_three_eq_ncard (a b c n : ℕ) :
    denumerant ![a, b, c] (n : ℤ) =
      {x : Fin 3 → ℕ | a * x 0 + b * x 1 + c * x 2 = n}.ncard := by
  rw [denumerant_def, coinRepSet_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact_mod_cast Iff.rfl

/-- Counts strictly positive ternary solutions (`∀ i, 1 ≤ x i`) to `a * x 0 + b * x 1 + c * x 2 = n`
in terms of `Nat.denumerant ![a, b, c] ((n : ℤ) - a - b - c)`. -/
theorem denumerant_pos_fin_three_eq (a b c n : ℕ) :
    {x : Fin 3 → ℕ | (∀ i, 1 ≤ x i) ∧ a * x 0 + b * x 1 + c * x 2 = n}.ncard =
      denumerant ![a, b, c] ((n : ℤ) - a - b - c) := by
  rw [Set.ncard_ofPred, denumerant_eq_natCard]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨fun i ↦ x.val i - 1, by
        have hx1 := x.property.1
        have hx2 := x.property.2
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        zify [hx1 0, hx1 1, hx1 2] at hx2 ⊢
        linarith⟩
      invFun := fun y ↦ ⟨fun i ↦ y.val i + 1, ⟨fun _ ↦ Nat.succ_pos _, by
        have hy := y.property
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hy
        zify
        linarith⟩⟩
      left_inv := fun x ↦ by
        ext i
        exact Nat.sub_add_cancel (x.property.1 i)
      right_inv := fun y ↦ by
        ext i
        exact Nat.add_sub_cancel (y.val i) 1 }

/-! ### Denumerant recursion -/

private lemma denumerant_eq_zero_of_exists_zero {k : ℕ} {a : Fin k → ℕ} (h0 : ∃ j, a j = 0)
    (n : ℤ) : denumerant a n = 0 := by
  rw [denumerant_def]
  rcases Set.eq_empty_or_nonempty (coinRepSet a n) with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, Set.ncard_empty]
  · obtain ⟨j, hj⟩ := h0
    let f : ℕ → Fin k → ℕ := fun m ↦ Function.update x₀ j m
    have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
      have h' := congrFun h j
      simpa [f] using h'
    have hf_mem : ∀ m : ℕ, f m ∈ coinRepSet a n := fun m ↦ by
      rw [mem_coinRepSet_iff] at hx₀ ⊢
      rw [← hx₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [f, hj]
      · simp [f, Function.update_of_ne hij]
    exact (Set.infinite_of_injective_forall_mem hf_inj hf_mem).ncard

/-- **Denumerant recursion**: splitting off the last positive weight `b > 0` expresses
`Nat.denumerant (Fin.snoc a b) (n : ℤ)` as a sum over `i ≤ n / b`. -/
theorem denumerant_snoc {k : ℕ} (a : Fin k → ℕ) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    denumerant (Fin.snoc a b) (n : ℤ) =
      ∑ i ∈ Finset.range (n / b + 1), denumerant a ((n - i * b : ℕ) : ℤ) := by
  let w : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) a b
  change denumerant w (n : ℤ) = _
  by_cases ha : ∀ j, 0 < a j
  · let e : {x : Fin (k + 1) → ℕ // ∑ j, (w j : ℤ) * (x j : ℤ) = (n : ℤ)} ≃
        Σ i : Finset.range (n / b + 1),
          {y : Fin k → ℕ // ∑ j, (a j : ℤ) * (y j : ℤ) = ((n - i.val * b : ℕ) : ℤ)} :=
      { toFun := fun x ↦
          have hx : ∑ j, w j * x.val j = n := by exact_mod_cast x.property
          have hsum : (∑ j : Fin k, a j * x.val (Fin.castSucc j)) + b * x.val (Fin.last k) = n := by
            simpa [w, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hx
          have hle : x.val (Fin.last k) * b ≤ n := by
            have hmul : b * x.val (Fin.last k) = x.val (Fin.last k) * b := mul_comm _ _
            omega
          have hi : x.val (Fin.last k) ∈ Finset.range (n / b + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).mpr hle))
          ⟨⟨x.val (Fin.last k), hi⟩, ⟨fun j ↦ x.val (Fin.castSucc j), by
            dsimp only
            have hmul : b * x.val (Fin.last k) = x.val (Fin.last k) * b := mul_comm _ _
            exact_mod_cast (by omega : ∑ j : Fin k, a j * x.val (Fin.castSucc j) =
              n - x.val (Fin.last k) * b)⟩⟩
        invFun := fun p ↦
          let x : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) p.2.val p.1.val
          ⟨x, by
            have hle : p.1.val * b ≤ n := (Nat.le_div_iff_mul_le hb).mp
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp p.1.property))
            have hy : ∑ j, a j * p.2.val j = n - p.1.val * b := by exact_mod_cast p.2.property
            have hx_nat : ∑ j, w j * x j = n := by
              simp only [w, x, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
              rw [hy]
              have hmul : b * p.1.val = p.1.val * b := mul_comm _ _
              omega
            exact_mod_cast hx_nat⟩
        left_inv := fun x ↦ by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp
          · simp
        right_inv := fun p ↦ by
          rcases p with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
          refine Sigma.ext (Subtype.ext (by simp)) ?_
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr (funext fun j ↦ by simp) }
    have hfin_fib (i : Finset.range (n / b + 1)) :
        Finite {y : Fin k → ℕ // ∑ j, (a j : ℤ) * (y j : ℤ) = ((n - i.val * b : ℕ) : ℤ)} := by
      have hf := (finite_coinRepSet ha ((n - i.val * b : ℕ) : ℤ)).to_subtype
      rwa [coinRepSet_def] at hf
    rw [denumerant_eq_natCard, Nat.card_congr e, Nat.card_sigma]
    simp_rw [denumerant_eq_natCard]
    exact Finset.sum_coe_sort (Finset.range (n / b + 1))
      (fun i ↦ Nat.card {y : Fin k → ℕ // ∑ j, (a j : ℤ) * (y j : ℤ) = ((n - i * b : ℕ) : ℤ)})
  · push Not at ha
    obtain ⟨j₀, hj₀⟩ := ha
    have hj0_eq : a j₀ = 0 := Nat.eq_zero_of_le_zero hj₀
    have hsnoc0 : ∃ j : Fin (k + 1), w j = 0 := ⟨Fin.castSucc j₀, by simp [w, hj0_eq]⟩
    rw [denumerant_eq_zero_of_exists_zero hsnoc0]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ denumerant_eq_zero_of_exists_zero ⟨j₀, hj0_eq⟩ _

/-- Signed bounded-range variant of `Nat.denumerant_snoc` for arbitrary `n : ℤ` and any
bound `M : ℕ` with `n / (b : ℤ) ≤ M`. -/
theorem denumerant_snoc_of_le {k : ℕ} (a : Fin k → ℕ) {b : ℕ} (hb : 0 < b) {n : ℤ} {M : ℕ}
    (hM : n / (b : ℤ) ≤ M) :
    denumerant (Fin.snoc a b) n =
      ∑ i ∈ Finset.range (M + 1), denumerant a (n - (i : ℤ) * b) := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hMn : n / b ≤ M := by exact_mod_cast hM
    rw [denumerant_snoc a hb n]
    have hsub : n / b + 1 ≤ M + 1 := Nat.succ_le_succ hMn
    rw [← Finset.sum_range_add_sum_Ico _ hsub]
    have hzero : ∑ i ∈ Finset.Ico (n / b + 1) (M + 1),
        denumerant a ((n : ℤ) - (i : ℤ) * b) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt : n / b < i := Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1
      have hmul : n < i * b := (Nat.div_lt_iff_lt_mul hb).mp hlt
      exact denumerant_of_neg a (by omega)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i * b ≤ n :=
      (Nat.le_div_iff_mul_le hb).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    congr 1
    omega
  · have hn_neg : n < 0 := lt_of_not_ge hn
    rw [denumerant_of_neg _ hn_neg]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ denumerant_of_neg a ?_
    have : (0 : ℤ) ≤ (i : ℤ) * b := by positivity
    linarith

/-- Ternary denumerant recursion over the third weight `c > 0` for `n : ℕ`. -/
theorem denumerant_fin_three_eq_sum (a b : ℕ) {c : ℕ} (hc : 0 < c) (n : ℕ) :
    denumerant ![a, b, c] (n : ℤ) =
      ∑ i ∈ Finset.range (n / c + 1), denumerant ![a, b] ((n - i * c : ℕ) : ℤ) := by
  have hsnoc : Fin.snoc ![a, b] c = ![a, b, c] := by
    ext i; fin_cases i <;> rfl
  simpa only [hsnoc] using denumerant_snoc ![a, b] hc n

/-- Ternary denumerant recursion over a bounded range `M ≥ n / (c : ℤ)` for arbitrary `n : ℤ`. -/
theorem denumerant_fin_three_eq_sum_of_le (a b : ℕ) {c : ℕ} (hc : 0 < c) {n : ℤ} {M : ℕ}
    (hM : n / (c : ℤ) ≤ M) :
    denumerant ![a, b, c] n =
      ∑ i ∈ Finset.range (M + 1), denumerant ![a, b] (n - (i : ℤ) * c) := by
  have hsnoc : Fin.snoc ![a, b] c = ![a, b, c] := by
    ext i; fin_cases i <;> rfl
  simpa only [hsnoc] using denumerant_snoc_of_le ![a, b] hc hM

end Nat

/-! ### Fractional-part and compounded-floor identities -/

namespace Int

/-- Fractional part of `k / b` in terms of `k % b`. -/
theorem fract_intCast_div_eq_emod (k : ℤ) {b : ℕ} (hb : 0 < b) :
    Int.fract ((k : ℝ) / b) = ((k % (b : ℤ) : ℤ) : ℝ) / b := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  refine Int.fract_eq_iff.mpr ⟨?_, ?_, k / (b : ℤ), ?_⟩
  · exact div_nonneg (by exact_mod_cast Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hb.ne')) hb_pos.le
  · rw [div_lt_one hb_pos]
    exact_mod_cast Int.emod_lt_of_pos k (by exact_mod_cast hb)
  · rw [sub_eq_iff_eq_add']
    field_simp [hb_pos.ne']
    have hdiv : (k % (b : ℤ)) + (b : ℤ) * (k / (b : ℤ)) = k := Int.emod_add_mul_ediv k (b : ℤ)
    have hcast : ((k % (b : ℤ) : ℤ) : ℝ) + (b : ℝ) * ((k / (b : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hdiv
    linarith

/-- Reflection of fractional parts when `b ∤ a`: `fract (n - a / b) = 1 - fract (a / b)`. -/
theorem fract_natCast_sub_div (n a : ℤ) {b : ℕ} (hb : 0 < b) (hnd : ¬ ((b : ℤ) ∣ a)) :
    Int.fract ((n : ℝ) - (a : ℝ) / b) = 1 - Int.fract ((a : ℝ) / b) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hmod_pos : 0 < a % (b : ℤ) := by
    have h0 := Int.emod_nonneg a (Int.ofNat_ne_zero.mpr hb.ne')
    have hne : a % (b : ℤ) ≠ 0 := fun h ↦ hnd (Int.dvd_of_emod_eq_zero h)
    omega
  have hfract_ne : Int.fract ((a : ℝ) / b) ≠ 0 := by
    rw [fract_intCast_div_eq_emod a hb]
    exact div_ne_zero (by exact_mod_cast hmod_pos.ne') hb_pos.ne'
  rw [sub_eq_add_neg, Int.fract_intCast_add, Int.fract_neg hfract_ne]

/-- Periodicity of `fract (i * a / b)` modulo `b / Int.gcd a b`. -/
theorem fract_mul_div_eq_of_modEq {i j a : ℤ} {b : ℕ} (hb : 0 < b)
    (h : i ≡ j [ZMOD (b / Int.gcd a b : ℕ)]) :
    Int.fract ((i : ℝ) * a / b) = Int.fract ((j : ℝ) * a / b) := by
  have hi : Int.fract ((i : ℝ) * a / b) = Int.fract (((i * a : ℤ) : ℝ) / b) := by
    push_cast; rfl
  have hj : Int.fract ((j : ℝ) * a / b) = Int.fract (((j * a : ℤ) : ℝ) / b) := by
    push_cast; rfl
  rw [hi, hj, fract_intCast_div_eq_emod _ hb, fract_intCast_div_eq_emod _ hb]
  have hdvd_b : Int.gcd a b ∣ b := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a (b : ℤ))
  have hdvd_a : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a (b : ℤ)
  have hmod_ij : ((b / Int.gcd a b : ℕ) : ℤ) ∣ i - j := Int.modEq_iff_dvd.mp h.symm
  have hdiv : (b : ℤ) ∣ (i - j) * a := by
    have hb_eq : (b : ℤ) = (Int.gcd a b : ℤ) * ((b / Int.gcd a b : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd_b).symm
    rw [hb_eq, mul_comm (i - j) a]
    exact mul_dvd_mul hdvd_a hmod_ij
  have hmod : i * a % (b : ℤ) = j * a % (b : ℤ) := by
    refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
    simpa [sub_mul] using hdiv
  rw [hmod]

/-- Compounded floor identity: `⌊⌊x / b⌋ / c⌋ = ⌊x / (b * c)⌋` for `0 < b, c`. -/
theorem floor_div_natCast_div (x : ℝ) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    ⌊(⌊x / b⌋ : ℝ) / c⌋ = ⌊x / ((b * c : ℕ) : ℝ)⌋ := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hbc_pos : (0 : ℝ) < ((b * c : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hc
  apply le_antisymm
  · rw [Int.le_floor, le_div_iff₀ hbc_pos]
    have h1 : (⌊(⌊x / b⌋ : ℝ) / c⌋ : ℝ) * c ≤ ⌊x / b⌋ := (le_div_iff₀ hc_pos).mp (Int.floor_le _)
    have h2 : (⌊x / b⌋ : ℝ) * b ≤ x := (le_div_iff₀ hb_pos).mp (Int.floor_le _)
    have h3 : (⌊(⌊x / b⌋ : ℝ) / c⌋ : ℝ) * ((b * c : ℕ) : ℝ) =
        ((⌊(⌊x / b⌋ : ℝ) / c⌋ : ℝ) * c) * b := by push_cast; ring
    rw [h3]
    exact (mul_le_mul_of_nonneg_right h1 hb_pos.le).trans h2
  · rw [Int.le_floor, le_div_iff₀ hc_pos]
    have hcast : (⌊x / ((b * c : ℕ) : ℝ)⌋ : ℝ) * (c : ℝ) =
        ((⌊x / ((b * c : ℕ) : ℝ)⌋ * (c : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Int.cast_le, Int.le_floor, le_div_iff₀ hb_pos]
    have h1 : (⌊x / ((b * c : ℕ) : ℝ)⌋ : ℝ) * ((b * c : ℕ) : ℝ) ≤ x :=
      (le_div_iff₀ hbc_pos).mp (Int.floor_le _)
    simpa [Nat.cast_mul, mul_assoc, mul_comm (c : ℝ) (b : ℝ)] using h1

end Int

/-! ### Binner's pairwise-coprime reduction -/

namespace Nat

/-- Pairwise coprimality of `b.gcd c`, `a.gcd c`, and `a.gcd b` when `gcd (gcd a b) c = 1`. -/
theorem binner_gcds_pairwise_coprime {a b c : ℕ}
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) :
    (b.gcd c).Coprime (a.gcd c) ∧
      (b.gcd c).Coprime (a.gcd b) ∧
      (a.gcd c).Coprime (a.gcd b) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpb hpa
    have hp1 : p ∣ a.gcd b := Nat.dvd_gcd (hpa.trans (Nat.gcd_dvd_left a c))
      (hpb.trans (Nat.gcd_dvd_left b c))
    have hp2 : p ∣ c := hpb.trans (Nat.gcd_dvd_right b c)
    exact hp.ne_one (Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hp1 hp2))
  · apply Nat.coprime_of_dvd
    intro p hp hpb hpa
    have hp1 : p ∣ a.gcd b := hpa
    have hp2 : p ∣ c := hpb.trans (Nat.gcd_dvd_right b c)
    exact hp.ne_one (Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hp1 hp2))
  · apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have hp1 : p ∣ a.gcd b := hpb
    have hp2 : p ∣ c := hpa.trans (Nat.gcd_dvd_right a c)
    exact hp.ne_one (Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hp1 hp2))

private lemma binner_reduced_coprime_aux {u v w : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hcop : (u.gcd w).Coprime (u.gcd v)) (hcop' : (v.gcd w).Coprime (u.gcd v)) :
    (u / (u.gcd w * u.gcd v)).Coprime (v / (u.gcd v * v.gcd w)) := by
  let g₃ := u.gcd v
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left v hu
  have hu_dvd : u.gcd w * g₃ ∣ u :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left u w) (Nat.gcd_dvd_left u v)
  have hv_dvd : g₃ * v.gcd w ∣ v :=
    hcop'.symm.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_left v w)
  let U := u / (u.gcd w * g₃)
  let V := v / (g₃ * v.gcd w)
  have hU_pos : 0 < U := Nat.div_pos (Nat.le_of_dvd hu hu_dvd)
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left w hu) hg₃)
  have hV_pos : 0 < V := Nat.div_pos (Nat.le_of_dvd hv hv_dvd)
    (Nat.mul_pos hg₃ (Nat.gcd_pos_of_pos_left w hv))
  let d := U.gcd V
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left V hU_pos
  have hd_mul_u : d * g₃ ∣ u := by
    have h1 : d * g₃ ∣ U * g₃ := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left U V) g₃
    have h2 : U * g₃ ∣ u := ⟨u.gcd w, by
      calc u = (u.gcd w * g₃) * U := (Nat.mul_div_cancel' hu_dvd).symm
        _ = (U * g₃) * u.gcd w := by ring⟩
    exact h1.trans h2
  have hd_mul_v : d * g₃ ∣ v := by
    have h1 : d * g₃ ∣ V * g₃ := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right U V) g₃
    have h2 : V * g₃ ∣ v := ⟨v.gcd w, by
      calc v = (g₃ * v.gcd w) * V := (Nat.mul_div_cancel' hv_dvd).symm
        _ = (V * g₃) * v.gcd w := by ring⟩
    exact h1.trans h2
  have hd_le : d * g₃ ≤ g₃ := Nat.le_of_dvd hg₃ (Nat.dvd_gcd hd_mul_u hd_mul_v)
  have hd_le_one : d ≤ 1 := by nlinarith
  exact Nat.le_antisymm hd_le_one hd_pos

/-- Under `0 < a, b, c` and `Nat.gcd (Nat.gcd a b) c = 1`, Binner's reduced coefficients
`A = a / (g₂ * g₃)`, `B = b / (g₃ * g₁)`, `C = c / (g₁ * g₂)` are positive and pairwise coprime. -/
theorem binner_reduced_pairwise_coprime {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) :
    let g₁ := b.gcd c
    let g₂ := a.gcd c
    let g₃ := a.gcd b
    let A := a / (g₂ * g₃)
    let B := b / (g₃ * g₁)
    let C := c / (g₁ * g₂)
    0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C := by
  dsimp only
  obtain ⟨hc12, hc13, hc23⟩ := binner_gcds_pairwise_coprime hgcd
  have ha_dvd : a.gcd c * a.gcd b ∣ a :=
    hc23.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left a b)
  have hb_dvd : a.gcd b * b.gcd c ∣ b :=
    hc13.symm.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left b c)
  have hc_dvd : b.gcd c * a.gcd c ∣ c :=
    hc12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right b c) (Nat.gcd_dvd_right a c)
  have hA : 0 < a / (a.gcd c * a.gcd b) :=
    Nat.div_pos (Nat.le_of_dvd ha ha_dvd)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left c ha) (Nat.gcd_pos_of_pos_left b ha))
  have hB : 0 < b / (a.gcd b * b.gcd c) :=
    Nat.div_pos (Nat.le_of_dvd hb hb_dvd)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_pos_of_pos_left c hb))
  have hC : 0 < c / (b.gcd c * a.gcd c) :=
    Nat.div_pos (Nat.le_of_dvd hc hc_dvd)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left c hb) (Nat.gcd_pos_of_pos_left c ha))
  have hAB : (a / (a.gcd c * a.gcd b)).Coprime (b / (a.gcd b * b.gcd c)) :=
    binner_reduced_coprime_aux ha hb hc23 hc13
  have hAC : (a / (a.gcd c * a.gcd b)).Coprime (c / (b.gcd c * a.gcd c)) := by
    have hc_cb_ac : (c.gcd b).Coprime (a.gcd c) := by
      simpa only [Nat.gcd_comm b c] using hc12
    have haux := binner_reduced_coprime_aux ha hc hc23.symm hc_cb_ac
    simpa only [Nat.gcd_comm c a, Nat.gcd_comm c b, mul_comm (a.gcd b) (a.gcd c),
      mul_comm (a.gcd c) (b.gcd c)] using haux
  have hBC : (b / (a.gcd b * b.gcd c)).Coprime (c / (b.gcd c * a.gcd c)) := by
    have hc_ba_bc : (b.gcd a).Coprime (b.gcd c) := by
      simpa only [Nat.gcd_comm a b] using hc13.symm
    have hc_ca_bc : (c.gcd a).Coprime (b.gcd c) := by
      simpa only [Nat.gcd_comm a c] using hc12.symm
    have haux := binner_reduced_coprime_aux hb hc hc_ba_bc hc_ca_bc
    simpa only [Nat.gcd_comm b a, Nat.gcd_comm c a, mul_comm (b.gcd c) (a.gcd c)] using haux
  exact ⟨hA, hB, hC, hAB, hAC, hBC⟩

/-- Existence of the modular inverses `a', b', c'` required by Binner's reduction. -/
theorem exists_binner_inverses {a b c : ℕ} (hgcd : Nat.gcd (Nat.gcd a b) c = 1) :
    ∃ a' b' c' : ℤ,
      (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)] ∧
      (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)] ∧
      (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)] := by
  have ha : Nat.gcd a (b.gcd c) = 1 := by rw [← Nat.gcd_assoc, hgcd]
  have hb : Nat.gcd b (a.gcd c) = 1 := by rw [Nat.gcd_comm, Nat.gcd_right_comm, hgcd]
  have hc : Nat.gcd c (a.gcd b) = 1 := by rw [Nat.gcd_comm, hgcd]
  refine ⟨Nat.gcdA a (b.gcd c), Nat.gcdA b (a.gcd c), Nat.gcdA c (a.gcd b), ?_, ?_, ?_⟩
  · have h := Nat.gcd_eq_gcd_ab a (b.gcd c)
    rw [ha, Nat.cast_one] at h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB a (b.gcd c), by linarith⟩
  · have h := Nat.gcd_eq_gcd_ab b (a.gcd c)
    rw [hb, Nat.cast_one] at h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB b (a.gcd c), by linarith⟩
  · have h := Nat.gcd_eq_gcd_ab c (a.gcd b)
    rw [hc, Nat.cast_one] at h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB c (a.gcd b), by linarith⟩

end Nat

namespace Int

private lemma binner_dvd_coord {u v w : ℕ} {u' : ℤ}
    (hu' : (u : ℤ) * u' ≡ 1 [ZMOD (v.gcd w : ℕ)]) (n : ℕ) (nv nw : ℤ) :
    (v.gcd w : ℤ) ∣ ((n : ℤ) - u * (((n : ℤ) * u') % (v.gcd w : ℤ)) - v * nv - w * nw) := by
  set g := v.gcd w
  set nu' := ((n : ℤ) * u') % (g : ℤ)
  have hv_dvd : (g : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left v w)
  have hw_dvd : (g : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right v w)
  have hcong : (u : ℤ) * nu' ≡ (n : ℤ) [ZMOD (g : ℤ)] := by
    have hmod : nu' ≡ (n : ℤ) * u' [ZMOD (g : ℤ)] := Int.mod_modEq _ _
    calc (u : ℤ) * nu' ≡ (u : ℤ) * ((n : ℤ) * u') [ZMOD (g : ℤ)] := Int.ModEq.mul_left _ hmod
      _ = (n : ℤ) * ((u : ℤ) * u') := by ring
      _ ≡ (n : ℤ) * 1 [ZMOD (g : ℤ)] := Int.ModEq.mul_left _ hu'
      _ = (n : ℤ) := mul_one _
  have hnu : (g : ℤ) ∣ (n : ℤ) - (u : ℤ) * nu' := Int.modEq_iff_dvd.mp hcong
  exact dvd_sub (dvd_sub hnu (hv_dvd.mul_right nv)) (hw_dvd.mul_right nw)

/-- Divisibility of the shifted right-hand side `n - a * n₁ - b * n₂ - c * n₃` by `g₁ * g₂ * g₃`
in Binner's reduction. -/
theorem binner_dvd_sub {a b c : ℕ} (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    {a' b' c' : ℤ}
    (ha' : (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)])
    (hb' : (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)])
    (hc' : (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)]) (n : ℕ) :
    let g₁ := b.gcd c
    let g₂ := a.gcd c
    let g₃ := a.gcd b
    let n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
    let n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
    let n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
    ((g₁ * g₂ * g₃ : ℕ) : ℤ) ∣ ((n : ℤ) - a * n₁ - b * n₂ - c * n₃) := by
  dsimp only
  set g₁ := b.gcd c
  set g₂ := a.gcd c
  set g₃ := a.gcd b
  set n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
  set n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
  set n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
  set S : ℤ := (n : ℤ) - a * n₁ - b * n₂ - c * n₃
  obtain ⟨hc12, hc13, hc23⟩ := Nat.binner_gcds_pairwise_coprime hgcd
  have h1 : (g₁ : ℤ) ∣ S := binner_dvd_coord ha' n n₂ n₃
  have h2 : (g₂ : ℤ) ∣ S := by
    have h := binner_dvd_coord hb' n n₁ n₃
    have hS : S = (n : ℤ) - b * n₂ - a * n₁ - c * n₃ := by dsimp [S]; ring
    rwa [hS]
  have h3 : (g₃ : ℤ) ∣ S := by
    have h := binner_dvd_coord hc' n n₁ n₂
    have hS : S = (n : ℤ) - c * n₃ - a * n₁ - b * n₂ := by dsimp [S]; ring
    rwa [hS]
  have h12 : (g₁ * g₂ : ℤ) ∣ S :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa)).mul_dvd h1 h2
  have hc12_3 : (g₁ * g₂).Coprime g₃ := hc13.mul_left hc23
  simpa [Nat.cast_mul, mul_assoc] using
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa)).mul_dvd h12 h3

end Int

namespace Nat

/-- Residue congruences and lower bounds for coordinates of a ternary solution under Binner's
reduction. -/
theorem binner_coord_decomp {a b c : ℕ} (hg₁ : 0 < b.gcd c) (hg₂ : 0 < a.gcd c)
    (hg₃ : 0 < a.gcd b) {a' b' c' : ℤ}
    (ha' : (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)])
    (hb' : (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)])
    (hc' : (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)]) {n : ℕ}
    {x : Fin 3 → ℕ} (hx : a * x 0 + b * x 1 + c * x 2 = n) :
    let g₁ := b.gcd c
    let g₂ := a.gcd c
    let g₃ := a.gcd b
    let n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
    let n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
    let n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
    (g₁ : ℤ) ∣ ((x 0 : ℤ) - n₁) ∧ 0 ≤ (x 0 : ℤ) - n₁ ∧
      (g₂ : ℤ) ∣ ((x 1 : ℤ) - n₂) ∧ 0 ≤ (x 1 : ℤ) - n₂ ∧
      (g₃ : ℤ) ∣ ((x 2 : ℤ) - n₃) ∧ 0 ≤ (x 2 : ℤ) - n₃ := by
  dsimp only
  have hx_int : (a : ℤ) * x 0 + (b : ℤ) * x 1 + (c : ℤ) * x 2 = n := by exact_mod_cast hx
  have aux : ∀ {u v w g : ℕ} {u' : ℤ} (hg : 0 < g)
      (hgu : (u : ℤ) * u' ≡ 1 [ZMOD g]) (hgv : g ∣ v) (hgw : g ∣ w) {y z t : ℕ}
      (heq : (u : ℤ) * y + (v : ℤ) * z + (w : ℤ) * t = n),
      (g : ℤ) ∣ ((y : ℤ) - ((n : ℤ) * u') % g) ∧ 0 ≤ (y : ℤ) - ((n : ℤ) * u') % g := by
    intro u v w g u' hg hgu hgv hgw y z t heq
    have hg_pos : (0 : ℤ) < g := by exact_mod_cast hg
    have hgv' : (g : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr hgv
    have hgw' : (g : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr hgw
    have hcong : (u : ℤ) * y ≡ (n : ℤ) [ZMOD g] := Int.modEq_iff_dvd.mpr <| by
      have : (n : ℤ) - (u : ℤ) * y = (v : ℤ) * z + (w : ℤ) * t := by linarith
      rw [this]
      exact dvd_add (hgv'.mul_right (z : ℤ)) (hgw'.mul_right (t : ℤ))
    have hy_cong : (y : ℤ) ≡ ((n : ℤ) * u') % g [ZMOD g] := by
      have h1 : (y : ℤ) = 1 * (y : ℤ) := (one_mul _).symm
      have h2 : (1 : ℤ) * (y : ℤ) ≡ ((u : ℤ) * u') * (y : ℤ) [ZMOD g] :=
        Int.ModEq.mul_right _ hgu.symm
      have h3 : ((u : ℤ) * u') * (y : ℤ) = u' * ((u : ℤ) * y) := by ring
      have h4 : u' * ((u : ℤ) * y) ≡ u' * (n : ℤ) [ZMOD g] := Int.ModEq.mul_left _ hcong
      have h5 : u' * (n : ℤ) = (n : ℤ) * u' := mul_comm _ _
      have h6 : (n : ℤ) * u' ≡ ((n : ℤ) * u') % g [ZMOD g] := (Int.mod_modEq _ _).symm
      rw [h1]
      exact h2.trans (h3 ▸ h4.trans (h5 ▸ h6))
    have hdvd : (g : ℤ) ∣ (y : ℤ) - ((n : ℤ) * u') % g := Int.modEq_iff_dvd.mp hy_cong.symm
    have hmod_lt : ((n : ℤ) * u') % g < g := Int.emod_lt_of_pos _ hg_pos
    have hnonneg : 0 ≤ (y : ℤ) - ((n : ℤ) * u') % g := by
      by_contra hlt
      push Not at hlt
      obtain ⟨q, hq⟩ := hdvd
      have hq_neg : q ≤ -1 := by nlinarith
      have hge : (y : ℤ) - ((n : ℤ) * u') % g ≤ -g := by nlinarith
      linarith [Int.natCast_nonneg y]
    exact ⟨hdvd, hnonneg⟩
  obtain ⟨d1, n1⟩ := aux hg₁ ha' (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_right b c) hx_int
  have hx_int2 : (b : ℤ) * x 1 + (a : ℤ) * x 0 + (c : ℤ) * x 2 = n := by linarith
  obtain ⟨d2, n2⟩ := aux hg₂ hb' (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right a c) hx_int2
  have hx_int3 : (c : ℤ) * x 2 + (a : ℤ) * x 0 + (b : ℤ) * x 1 = n := by linarith
  obtain ⟨d3, n3⟩ := aux hg₃ hc' (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b) hx_int3
  exact ⟨d1, n1, d2, n2, d3, n3⟩

/-- Explicit equivalence between `{x : Fin 3 → ℕ // ∑ i, (![a, b, c] i : ℤ) * (x i : ℤ) = n}`
and `{u : Fin 3 → ℕ // ∑ i, (![A, B, C] i : ℤ) * (u i : ℤ) = N}` where
`N = (n - a * n₁ - b * n₂ - c * n₃) / (g₁ * g₂ * g₃)` for Binner's reduction. -/
noncomputable def binnerSolEquiv {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) {a' b' c' : ℤ}
    (ha' : (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)])
    (hb' : (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)])
    (hc' : (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)]) (n : ℕ) :
    let g₁ := b.gcd c
    let g₂ := a.gcd c
    let g₃ := a.gcd b
    let A := a / (g₂ * g₃)
    let B := b / (g₃ * g₁)
    let C := c / (g₁ * g₂)
    let n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
    let n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
    let n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
    {x : Fin 3 → ℕ // ∑ i, (![a, b, c] i : ℤ) * (x i : ℤ) = (n : ℤ)} ≃
      {u : Fin 3 → ℕ //
        ∑ i, (![A, B, C] i : ℤ) * (u i : ℤ) =
          ((n : ℤ) - a * n₁ - b * n₂ - c * n₃) / ((g₁ * g₂ * g₃ : ℕ) : ℤ)} := by
  let g₁ := b.gcd c
  let g₂ := a.gcd c
  let g₃ := a.gcd b
  let A := a / (g₂ * g₃)
  let B := b / (g₃ * g₁)
  let C := c / (g₁ * g₂)
  let n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
  let n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
  let n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
  have hg₁ : 0 < g₁ := Nat.gcd_pos_of_pos_left c hb
  have hg₂ : 0 < g₂ := Nat.gcd_pos_of_pos_right a hc
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hg_prod : 0 < ((g₁ * g₂ * g₃ : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hg₁ hg₂) hg₃
  obtain ⟨hc12, hc13, hc23⟩ := binner_gcds_pairwise_coprime hgcd
  have ha_eq : (a : ℤ) = (A : ℤ) * (g₂ : ℤ) * (g₃ : ℤ) := by
    have hdvd : g₂ * g₃ ∣ a :=
      hc23.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left a b)
    exact_mod_cast by
      calc a = a / (g₂ * g₃) * (g₂ * g₃) := (Nat.div_mul_cancel hdvd).symm
        _ = A * g₂ * g₃ := by ring
  have hb_eq : (b : ℤ) = (B : ℤ) * (g₃ : ℤ) * (g₁ : ℤ) := by
    have hdvd : g₃ * g₁ ∣ b :=
      hc13.symm.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left b c)
    exact_mod_cast by
      calc b = b / (g₃ * g₁) * (g₃ * g₁) := (Nat.div_mul_cancel hdvd).symm
        _ = B * g₃ * g₁ := by ring
  have hc_eq : (c : ℤ) = (C : ℤ) * (g₁ : ℤ) * (g₂ : ℤ) := by
    have hdvd : g₁ * g₂ ∣ c :=
      hc12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right b c) (Nat.gcd_dvd_right a c)
    exact_mod_cast by
      calc c = c / (g₁ * g₂) * (g₁ * g₂) := (Nat.div_mul_cancel hdvd).symm
        _ = C * g₁ * g₂ := by ring
  have hdvd_N : ((g₁ * g₂ * g₃ : ℕ) : ℤ) ∣ ((n : ℤ) - a * n₁ - b * n₂ - c * n₃) :=
    Int.binner_dvd_sub hgcd ha' hb' hc' n
  have hN_mul : ((g₁ * g₂ * g₃ : ℕ) : ℤ) *
      (((n : ℤ) - a * n₁ - b * n₂ - c * n₃) / ((g₁ * g₂ * g₃ : ℕ) : ℤ)) =
      (n : ℤ) - a * n₁ - b * n₂ - c * n₃ :=
    Int.mul_ediv_cancel' hdvd_N
  have hn1_nonneg : 0 ≤ n₁ := Int.emod_nonneg _ (by exact_mod_cast hg₁.ne')
  have hn2_nonneg : 0 ≤ n₂ := Int.emod_nonneg _ (by exact_mod_cast hg₂.ne')
  have hn3_nonneg : 0 ≤ n₃ := Int.emod_nonneg _ (by exact_mod_cast hg₃.ne')
  exact
    { toFun := fun x ↦
        ⟨![(((x.val 0 : ℤ) - n₁) / g₁).toNat, (((x.val 1 : ℤ) - n₂) / g₂).toNat,
          (((x.val 2 : ℤ) - n₃) / g₃).toNat], by
          have hx_z : (a : ℤ) * x.val 0 + (b : ℤ) * x.val 1 + (c : ℤ) * x.val 2 = n := by
            simpa [Fin.sum_univ_three] using x.property
          have hx' : a * x.val 0 + b * x.val 1 + c * x.val 2 = n := by exact_mod_cast hx_z
          have hdec := binner_coord_decomp hg₁ hg₂ hg₃ ha' hb' hc' hx'
          have hx0 : (g₁ : ℤ) * ((((x.val 0 : ℤ) - n₁) / g₁).toNat : ℤ) = (x.val 0 : ℤ) - n₁ := by
            rw [Int.toNat_of_nonneg (Int.ediv_nonneg hdec.2.1 (by positivity)),
              Int.mul_ediv_cancel' hdec.1]
          have hx1 : (g₂ : ℤ) * ((((x.val 1 : ℤ) - n₂) / g₂).toNat : ℤ) = (x.val 1 : ℤ) - n₂ := by
            rw [Int.toNat_of_nonneg (Int.ediv_nonneg hdec.2.2.2.1 (by positivity)),
              Int.mul_ediv_cancel' hdec.2.2.1]
          have hx2 : (g₃ : ℤ) * ((((x.val 2 : ℤ) - n₃) / g₃).toNat : ℤ) = (x.val 2 : ℤ) - n₃ := by
            rw [Int.toNat_of_nonneg (Int.ediv_nonneg hdec.2.2.2.2.2 (by positivity)),
              Int.mul_ediv_cancel' hdec.2.2.2.2.1]
          apply mul_left_cancel₀ hg_prod.ne'
          rw [hN_mul]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          calc ((g₁ * g₂ * g₃ : ℕ) : ℤ) *
              ((A : ℤ) * ((((x.val 0 : ℤ) - n₁) / g₁).toNat : ℤ) +
                (B : ℤ) * ((((x.val 1 : ℤ) - n₂) / g₂).toNat : ℤ) +
                (C : ℤ) * ((((x.val 2 : ℤ) - n₃) / g₃).toNat : ℤ))
              = (A : ℤ) * g₂ * g₃ * ((g₁ : ℤ) * ((((x.val 0 : ℤ) - n₁) / g₁).toNat : ℤ)) +
                (B : ℤ) * g₃ * g₁ * ((g₂ : ℤ) * ((((x.val 1 : ℤ) - n₂) / g₂).toNat : ℤ)) +
                (C : ℤ) * g₁ * g₂ * ((g₃ : ℤ) * ((((x.val 2 : ℤ) - n₃) / g₃).toNat : ℤ)) := by
                  push_cast; ring
            _ = (a : ℤ) * ((x.val 0 : ℤ) - n₁) + (b : ℤ) * ((x.val 1 : ℤ) - n₂) +
                (c : ℤ) * ((x.val 2 : ℤ) - n₃) := by rw [← ha_eq, ← hb_eq, ← hc_eq, hx0, hx1, hx2]
            _ = (n : ℤ) - a * n₁ - b * n₂ - c * n₃ := by linarith⟩
      invFun := fun u ↦
        ⟨![g₁ * u.val 0 + n₁.toNat, g₂ * u.val 1 + n₂.toNat, g₃ * u.val 2 + n₃.toNat], by
          have hu := u.property
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu ⊢
          have hmul := congrArg (((g₁ * g₂ * g₃ : ℕ) : ℤ) * ·) hu
          rw [hN_mul] at hmul
          set u₀ : ℕ := u.val 0
          set u₁ : ℕ := u.val 1
          set u₂ : ℕ := u.val 2
          push_cast
          rw [Int.toNat_of_nonneg hn1_nonneg, Int.toNat_of_nonneg hn2_nonneg,
            Int.toNat_of_nonneg hn3_nonneg]
          have hterm1 : (a : ℤ) * (g₁ * u₀ + n₁) = (A : ℤ) * g₂ * g₃ * g₁ * u₀ + a * n₁ := by
            rw [ha_eq]; ring
          have hterm2 : (b : ℤ) * (g₂ * u₁ + n₂) = (B : ℤ) * g₃ * g₁ * g₂ * u₁ + b * n₂ := by
            rw [hb_eq]; ring
          have hterm3 : (c : ℤ) * (g₃ * u₂ + n₃) = (C : ℤ) * g₁ * g₂ * g₃ * u₂ + c * n₃ := by
            rw [hc_eq]; ring
          have hsum_eq : (A : ℤ) * g₂ * g₃ * g₁ * u₀ + (B : ℤ) * g₃ * g₁ * g₂ * u₁ +
              (C : ℤ) * g₁ * g₂ * g₃ * u₂ =
              ((g₁ * g₂ * g₃ : ℕ) : ℤ) * ((A : ℤ) * u₀ + (B : ℤ) * u₁ + (C : ℤ) * u₂) := by
            push_cast; ring
          linarith⟩
      left_inv := fun x ↦ by
        have hx_z : (a : ℤ) * x.val 0 + (b : ℤ) * x.val 1 + (c : ℤ) * x.val 2 = n := by
          simpa [Fin.sum_univ_three] using x.property
        have hx' : a * x.val 0 + b * x.val 1 + c * x.val 2 = n := by exact_mod_cast hx_z
        have hdec := binner_coord_decomp hg₁ hg₂ hg₃ ha' hb' hc' hx'
        ext i
        fin_cases i <;> dsimp
        · zify
          rw [Int.toNat_of_nonneg (Int.ediv_nonneg hdec.2.1 (by positivity)),
            Int.toNat_of_nonneg hn1_nonneg, Int.mul_ediv_cancel' hdec.1]
          ring
        · zify
          rw [Int.toNat_of_nonneg (Int.ediv_nonneg hdec.2.2.2.1 (by positivity)),
            Int.toNat_of_nonneg hn2_nonneg, Int.mul_ediv_cancel' hdec.2.2.1]
          ring
        · zify
          rw [Int.toNat_of_nonneg (Int.ediv_nonneg hdec.2.2.2.2.2 (by positivity)),
            Int.toNat_of_nonneg hn3_nonneg, Int.mul_ediv_cancel' hdec.2.2.2.2.1]
          ring
      right_inv := fun u ↦ by
        ext i
        fin_cases i <;> dsimp
        · have : ((g₁ : ℤ) * u.val 0 + n₁.toNat - n₁) / g₁ = (u.val 0 : ℤ) := by
            rw [Int.toNat_of_nonneg hn1_nonneg, add_sub_cancel_right,
              mul_comm (g₁ : ℤ) (u.val 0 : ℤ), Int.mul_ediv_cancel _ (by exact_mod_cast hg₁.ne')]
          rw [this]; simp
        · have : ((g₂ : ℤ) * u.val 1 + n₂.toNat - n₂) / g₂ = (u.val 1 : ℤ) := by
            rw [Int.toNat_of_nonneg hn2_nonneg, add_sub_cancel_right,
              mul_comm (g₂ : ℤ) (u.val 1 : ℤ), Int.mul_ediv_cancel _ (by exact_mod_cast hg₂.ne')]
          rw [this]; simp
        · have : ((g₃ : ℤ) * u.val 2 + n₃.toNat - n₃) / g₃ = (u.val 2 : ℤ) := by
            rw [Int.toNat_of_nonneg hn3_nonneg, add_sub_cancel_right,
              mul_comm (g₃ : ℤ) (u.val 2 : ℤ), Int.mul_ediv_cancel _ (by exact_mod_cast hg₃.ne')]
          rw [this]; simp }

/-- Evaluation formula for the forward map of `Nat.binnerSolEquiv`. -/
@[simp]
theorem binnerSolEquiv_apply {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) {a' b' c' : ℤ}
    (ha' : (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)])
    (hb' : (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)])
    (hc' : (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)]) (n : ℕ)
    (x : {x : Fin 3 → ℕ // ∑ i, (![a, b, c] i : ℤ) * (x i : ℤ) = (n : ℤ)}) :
    (binnerSolEquiv ha hb hc hgcd ha' hb' hc' n x).val =
      ![(((x.val 0 : ℤ) - ((n : ℤ) * a') % (b.gcd c : ℤ)) / (b.gcd c : ℤ)).toNat,
        (((x.val 1 : ℤ) - ((n : ℤ) * b') % (a.gcd c : ℤ)) / (a.gcd c : ℤ)).toNat,
        (((x.val 2 : ℤ) - ((n : ℤ) * c') % (a.gcd b : ℤ)) / (a.gcd b : ℤ)).toNat] :=
  rfl

/-- Evaluation formula for the inverse map of `Nat.binnerSolEquiv`. -/
@[simp]
theorem binnerSolEquiv_symm_apply {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) {a' b' c' : ℤ}
    (ha' : (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)])
    (hb' : (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)])
    (hc' : (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)]) (n : ℕ)
    (u : {u : Fin 3 → ℕ //
      ∑ i, (![a / (a.gcd c * a.gcd b), b / (a.gcd b * b.gcd c),
        c / (b.gcd c * a.gcd c)] i : ℤ) * (u i : ℤ) =
        ((n : ℤ) - a * (((n : ℤ) * a') % (b.gcd c : ℤ)) -
          b * (((n : ℤ) * b') % (a.gcd c : ℤ)) - c * (((n : ℤ) * c') % (a.gcd b : ℤ))) /
          ((b.gcd c * a.gcd c * a.gcd b : ℕ) : ℤ)}) :
    ((binnerSolEquiv ha hb hc hgcd ha' hb' hc' n).symm u).val =
      ![b.gcd c * u.val 0 + (((n : ℤ) * a') % (b.gcd c : ℤ)).toNat,
        a.gcd c * u.val 1 + (((n : ℤ) * b') % (a.gcd c : ℤ)).toNat,
        a.gcd b * u.val 2 + (((n : ℤ) * c') % (a.gcd b : ℤ)).toNat] :=
  rfl

/-- **Binner's pairwise-coprime reduction**: reduces any ternary denumerant
`Nat.denumerant ![a, b, c] (n : ℤ)` with `gcd(a, b, c) = 1` to `Nat.denumerant ![A, B, C] N`
where `A, B, C` are pairwise coprime. -/
theorem denumerant_binner_reduction {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) {a' b' c' : ℤ}
    (ha' : (a : ℤ) * a' ≡ 1 [ZMOD (b.gcd c : ℕ)])
    (hb' : (b : ℤ) * b' ≡ 1 [ZMOD (a.gcd c : ℕ)])
    (hc' : (c : ℤ) * c' ≡ 1 [ZMOD (a.gcd b : ℕ)]) (n : ℕ) :
    let g₁ := b.gcd c
    let g₂ := a.gcd c
    let g₃ := a.gcd b
    let A := a / (g₂ * g₃)
    let B := b / (g₃ * g₁)
    let C := c / (g₁ * g₂)
    let n₁ := ((n : ℤ) * a') % (g₁ : ℤ)
    let n₂ := ((n : ℤ) * b') % (g₂ : ℤ)
    let n₃ := ((n : ℤ) * c') % (g₃ : ℤ)
    denumerant ![a, b, c] (n : ℤ) =
      denumerant ![A, B, C]
        (((n : ℤ) - a * n₁ - b * n₂ - c * n₃) / ((g₁ * g₂ * g₃ : ℕ) : ℤ)) := by
  dsimp only
  rw [denumerant_eq_natCard, denumerant_eq_natCard]
  exact Nat.card_congr (binnerSolEquiv ha hb hc hgcd ha' hb' hc' n)

end Nat
