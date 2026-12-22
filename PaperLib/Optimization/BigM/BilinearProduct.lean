module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Glover–McCormick Linearizations of Continuous–Binary Products

Reusable mixed-integer optimization infrastructure for exclusive binary sums, two-sided box
McCormick envelopes of continuous–binary products `w = u * δ`, their convex-hull characterization,
and nonnegative Glover Big-$M$ product and complementary product linearizations over `ℝ`.

## Main declarations

- **Exclusive binary finite sums**: `Optimization.isBinary_sum_of_le_one`,
  `Optimization.isBinary_sum_subset_of_le_one`, `Optimization.sum_eq_zero_iff_of_isBinary`,
  `Optimization.eq_zero_of_ne_of_sum_le_one`,
  `Optimization.sum_eq_one_iff_existsUnique_of_isBinary`.
- **Two-sided binary box McCormick envelopes**: `Optimization.IsBinaryBoxMcCormick`,
  `Optimization.isBinaryBoxMcCormick_one_sub_iff`,
  `Optimization.isBinaryBoxMcCormick_one_sub_sub_iff`,
  `Optimization.isBinaryBoxMcCormick_zero_iff`, `Optimization.isBinaryBoxMcCormick_one_iff`,
  `Optimization.IsBinaryBoxMcCormick.mono_bounds`,
  `Optimization.IsBinaryBoxMcCormick.mem_Icc_box`, `Optimization.IsBinaryBoxMcCormick.eq_mul`,
  `Optimization.IsBinaryBoxMcCormick.mem_Icc`, `Optimization.isBinaryBoxMcCormick_iff_eq_mul`,
  `Optimization.isBinaryBoxMcCormick_mul_self`, `Optimization.existsUnique_isBinaryBoxMcCormick`,
  `Optimization.convex_isBinaryBoxMcCormick`,
  `Optimization.exists_isBinaryBoxMcCormick_iff_mem_Icc`,
  `Optimization.isBinaryBoxMcCormick_iff_exists_convex_comb`.
- **Nonnegative Glover Big-$M$ products and complements**: `Optimization.IsGloverBigM`,
  `Optimization.IsComplGloverBigM`, `Optimization.isGloverBigM_iff_isBinaryBoxMcCormick`,
  `Optimization.isComplGloverBigM_iff_isGloverBigM_one_sub`,
  `Optimization.isGloverBigM_zero_iff`, `Optimization.isGloverBigM_one_iff`,
  `Optimization.isComplGloverBigM_zero_iff`, `Optimization.isComplGloverBigM_one_iff`,
  `Optimization.IsGloverBigM.mono_bigM`, `Optimization.IsGloverBigM.mono_bigM_of_pos`,
  `Optimization.IsComplGloverBigM.mono_bigM`, `Optimization.IsComplGloverBigM.mono_bigM_of_pos`,
  `Optimization.IsGloverBigM.eq_mul`, `Optimization.IsGloverBigM.nonneg_left`,
  `Optimization.IsGloverBigM.le_bigM`, `Optimization.isGloverBigM_iff_eq_mul`,
  `Optimization.isGloverBigM_mul_self`, `Optimization.existsUnique_isGloverBigM`,
  `Optimization.IsComplGloverBigM.eq_mul_one_sub`, `Optimization.IsComplGloverBigM.nonneg_left`,
  `Optimization.IsComplGloverBigM.le_bigM`, `Optimization.isComplGloverBigM_iff_eq_mul_one_sub`,
  `Optimization.isComplGloverBigM_mul_one_sub_self`, `Optimization.existsUnique_isComplGloverBigM`,
  `Optimization.IsGloverBigM.add_eq_of_compl`, `Optimization.IsGloverBigM.mul_eq_zero_of_compl`,
  `Optimization.IsGloverBigM.sub_eq_mul_two_sub_one_of_compl`,
  `Optimization.IsGloverBigM.sub_eq_ite_of_compl`.
- **Sharpness results**: `Optimization.not_exists_isGloverBigM_of_lt`,
  `Optimization.not_exists_isGloverBigM_one_of_neg`,
  `Optimization.exists_isGloverBigM_fractional_gap`, `Optimization.not_isGloverBigM_mono_of_gt_one`.

## References

* Zeenat Hameed, Chresten Træholt, *BESS Participation Planning for Provision of Grid Services
  in Energy and Regulation Markets*, arXiv:2506.08472 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Exclusive binary finite sums -/

section ExclusiveBinarySums

/-- If `x` takes binary values on `s` and `∑ i ∈ s, x i ≤ 1`, then `∑ i ∈ s, x i` is binary. -/
theorem isBinary_sum_of_le_one {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, IsBinary (x i)) (hsum : ∑ i ∈ s, x i ≤ 1) :
    IsBinary (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isBinary_zero
  | insert a t hat ih =>
    have ha : IsBinary (x a) := hx a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, IsBinary (x i) := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have ht_nonneg : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg fun i hi ↦ (ht i hi).nonneg
    rw [Finset.sum_insert hat] at hsum ⊢
    have hbin_t : IsBinary (∑ i ∈ t, x i) := ih ht (by linarith [ha.nonneg])
    rcases (isBinary_iff (x a)).mp ha with hxa | hxa
    · rcases (isBinary_iff (∑ i ∈ t, x i)).mp hbin_t with hst | hst
      · rw [hxa, hst, zero_add]
        exact isBinary_zero
      · rw [hxa, hst, zero_add]
        exact isBinary_one
    · rcases (isBinary_iff (∑ i ∈ t, x i)).mp hbin_t with hst | hst
      · rw [hxa, hst, add_zero]
        exact isBinary_one
      · exfalso
        linarith

/-- Any sub-sum over `t ⊆ s` of a binary family satisfying `∑ i ∈ s, x i ≤ 1` is binary. -/
theorem isBinary_sum_subset_of_le_one {ι : Type*} {s t : Finset ι} {x : ι → ℝ}
    (hts : t ⊆ s) (hx : ∀ i ∈ s, IsBinary (x i)) (hsum : ∑ i ∈ s, x i ≤ 1) :
    IsBinary (∑ i ∈ t, x i) := by
  classical
  have hle : ∑ i ∈ t, x i ≤ ∑ i ∈ s, x i :=
    Finset.sum_le_sum_of_subset_of_nonneg hts fun i hi _ ↦ (hx i hi).nonneg
  exact isBinary_sum_of_le_one (fun i hi ↦ hx i (hts hi)) (hle.trans hsum)

/-- A finite sum of binary scalars equals `0` if and only if every summand equals `0`. -/
theorem sum_eq_zero_iff_of_isBinary {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, IsBinary (x i)) :
    ∑ i ∈ s, x i = 0 ↔ ∀ i ∈ s, x i = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ (hx i hi).nonneg

/-- Under an exclusive binary sum `∑ k ∈ s, x k ≤ 1`, if `x i = 1` for some `i ∈ s`, then `x j = 0`
for every distinct `j ∈ s`. -/
theorem eq_zero_of_ne_of_sum_le_one {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ k ∈ s, IsBinary (x k)) (hsum : ∑ k ∈ s, x k ≤ 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hxi : x i = 1) :
    x j = 0 := by
  classical
  have hsplit : x i + ∑ k ∈ s.erase i, x k = ∑ k ∈ s, x k := Finset.add_sum_erase s x hi
  have hj_le : x j ≤ ∑ k ∈ s.erase i, x k :=
    Finset.single_le_sum (fun k hk ↦ (hx k (Finset.mem_of_mem_erase hk)).nonneg)
      (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
  have hj_nonneg : 0 ≤ x j := (hx j hj).nonneg
  linarith

/-- For a binary family with `∑ i ∈ s, x i ≤ 1`, the sum equals `1` if and only if there exists
a unique index `i ∈ s` such that `x i = 1`. -/
theorem sum_eq_one_iff_existsUnique_of_isBinary {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, IsBinary (x i)) (hsum : ∑ i ∈ s, x i ≤ 1) :
    ∑ i ∈ s, x i = 1 ↔ ∃! i, i ∈ s ∧ x i = 1 := by
  classical
  constructor
  · intro h1
    have hex : ∃ i ∈ s, x i = 1 := by
      by_contra hnone
      push Not at hnone
      have hall0 : ∀ i ∈ s, x i = 0 := fun i hi ↦ (hx i hi).eq_zero_of_ne_one (hnone i hi)
      have h0 : ∑ i ∈ s, x i = 0 := (sum_eq_zero_iff_of_isBinary hx).mpr hall0
      linarith
    obtain ⟨i, hi, hxi⟩ := hex
    refine ⟨i, ⟨hi, hxi⟩, fun j ⟨hj, hxj⟩ ↦ ?_⟩
    by_contra hji
    have hj0 := eq_zero_of_ne_of_sum_le_one hx hsum hi hj (Ne.symm hji) hxi
    linarith
  · rintro ⟨i, ⟨hi, hxi⟩, huniq⟩
    have hsplit : x i + ∑ j ∈ s.erase i, x j = ∑ j ∈ s, x j := Finset.add_sum_erase s x hi
    have herase0 : ∑ j ∈ s.erase i, x j = 0 := by
      refine (sum_eq_zero_iff_of_isBinary fun j hj ↦ hx j (Finset.mem_of_mem_erase hj)).mpr ?_
      intro j hj
      obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
      exact (hx j hjs).eq_zero_of_ne_one fun hxj ↦ hne (huniq j ⟨hjs, hxj⟩)
    linarith

end ExclusiveBinarySums

/-! ### Two-sided binary box McCormick envelope -/

section BilinearMcCormick

/-- Two-sided box McCormick envelope linearizing the continuous–binary product `w = u * δ` for
`u ∈ [L, U]` and binary `δ`: `L * δ ≤ w ≤ U * δ` and `u - U * (1 - δ) ≤ w ≤ u - L * (1 - δ)`. -/
@[expose]
def IsBinaryBoxMcCormick (L U u δ w : ℝ) : Prop :=
  L * δ ≤ w ∧ w ≤ U * δ ∧ u - U * (1 - δ) ≤ w ∧ w ≤ u - L * (1 - δ)

lemma isBinaryBoxMcCormick_def (L U u δ w : ℝ) :
    IsBinaryBoxMcCormick L U u δ w =
      (L * δ ≤ w ∧ w ≤ U * δ ∧ u - U * (1 - δ) ≤ w ∧ w ≤ u - L * (1 - δ)) := rfl

@[simp, grind =]
lemma isBinaryBoxMcCormick_iff (L U u δ w : ℝ) :
    IsBinaryBoxMcCormick L U u δ w ↔
      L * δ ≤ w ∧ w ≤ U * δ ∧ u - U * (1 - δ) ≤ w ∧ w ≤ u - L * (1 - δ) := Iff.rfl

/-- Complement-variable expansion of `IsBinaryBoxMcCormick L U u (1 - δ) w`. -/
theorem isBinaryBoxMcCormick_one_sub_iff {L U u δ w : ℝ} :
    IsBinaryBoxMcCormick L U u (1 - δ) w ↔
      L * (1 - δ) ≤ w ∧ w ≤ U * (1 - δ) ∧ u - U * δ ≤ w ∧ w ≤ u - L * δ := by
  rw [isBinaryBoxMcCormick_iff, sub_sub_cancel]

/-- Involutive symmetry of `IsBinaryBoxMcCormick` under `(δ, w) ↦ (1 - δ, u - w)`. -/
theorem isBinaryBoxMcCormick_one_sub_sub_iff {L U u δ w : ℝ} :
    IsBinaryBoxMcCormick L U u (1 - δ) (u - w) ↔ IsBinaryBoxMcCormick L U u δ w := by
  rw [isBinaryBoxMcCormick_one_sub_iff, isBinaryBoxMcCormick_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Endpoint characterization of `IsBinaryBoxMcCormick` at `δ = 0`. -/
theorem isBinaryBoxMcCormick_zero_iff {L U u w : ℝ} :
    IsBinaryBoxMcCormick L U u 0 w ↔ w = 0 ∧ u ∈ Set.Icc L U := by
  rw [isBinaryBoxMcCormick_iff, Set.mem_Icc]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hw : w = 0 := by linarith
    exact ⟨hw, by linarith, by linarith⟩
  · rintro ⟨rfl, hL, hU⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Endpoint characterization of `IsBinaryBoxMcCormick` at `δ = 1`. -/
theorem isBinaryBoxMcCormick_one_iff {L U u w : ℝ} :
    IsBinaryBoxMcCormick L U u 1 w ↔ w = u ∧ u ∈ Set.Icc L U := by
  rw [isBinaryBoxMcCormick_iff, Set.mem_Icc]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hw : w = u := by linarith
    exact ⟨hw, by linarith, by linarith⟩
  · rintro ⟨rfl, hL, hU⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Widening the box `[L, U]` to `[L', U']` with `L' ≤ L` and `U ≤ U'` preserves
`IsBinaryBoxMcCormick` whenever `δ ∈ [0, 1]`. -/
theorem IsBinaryBoxMcCormick.mono_bounds {L L' U U' u δ w : ℝ}
    (h : IsBinaryBoxMcCormick L U u δ w) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hL : L' ≤ L) (hU : U ≤ U') :
    IsBinaryBoxMcCormick L' U' u δ w := by
  rw [isBinaryBoxMcCormick_iff] at h ⊢
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  exact ⟨(mul_le_mul_of_nonneg_right hL hδ0).trans h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right hU hδ0),
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hU h1mδ) u).trans h.2.2.1,
    h.2.2.2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hL h1mδ) u)⟩

/-- Feasibility of `IsBinaryBoxMcCormick L U u δ w` unconditionally forces `u ∈ Set.Icc L U`. -/
theorem IsBinaryBoxMcCormick.mem_Icc_box {L U u δ w : ℝ} (h : IsBinaryBoxMcCormick L U u δ w) :
    u ∈ Set.Icc L U := by
  rw [isBinaryBoxMcCormick_iff] at h
  exact ⟨by linarith [h.1, h.2.2.2], by linarith [h.2.1, h.2.2.1]⟩

/-- Unconditional binary soundness: any binary `δ` satisfying `IsBinaryBoxMcCormick L U u δ w`
forces `w = u * δ`. -/
theorem IsBinaryBoxMcCormick.eq_mul {L U u δ w : ℝ}
    (hδ : IsBinary δ) (h : IsBinaryBoxMcCormick L U u δ w) : w = u * δ := by
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · rw [(isBinaryBoxMcCormick_zero_iff.mp h).1, mul_zero]
  · rw [(isBinaryBoxMcCormick_one_iff.mp h).1, mul_one]

/-- Unconditional binary box soundness: any binary `δ` satisfying `IsBinaryBoxMcCormick L U u δ w`
forces `u ∈ Set.Icc L U`. -/
theorem IsBinaryBoxMcCormick.mem_Icc {L U u δ w : ℝ}
    (hδ : IsBinary δ) (h : IsBinaryBoxMcCormick L U u δ w) : u ∈ Set.Icc L U := by
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · exact (isBinaryBoxMcCormick_zero_iff.mp h).2
  · exact (isBinaryBoxMcCormick_one_iff.mp h).2

/-- Relaxation validity: for every `u ∈ [L, U]` and `δ ∈ [0, 1]`, the true product `u * δ`
satisfies `IsBinaryBoxMcCormick L U u δ (u * δ)`. -/
theorem isBinaryBoxMcCormick_mul_self {L U u δ : ℝ}
    (hL : L ≤ u) (hU : u ≤ U) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    IsBinaryBoxMcCormick L U u δ (u * δ) := by
  rw [isBinaryBoxMcCormick_iff]
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  refine ⟨mul_le_mul_of_nonneg_right hL hδ.1, mul_le_mul_of_nonneg_right hU hδ.1, ?_, ?_⟩
  · have hmul : (u - U) * (1 - δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) h1mδ
    linarith
  · have hmul : 0 ≤ (u - L) * (1 - δ) := mul_nonneg (sub_nonneg.mpr hL) h1mδ
    linarith

/-- Exact equivalence on `[L, U]` for binary `δ`: when `L ≤ u ≤ U` and `IsBinary δ`, the
binary box McCormick envelope holds if and only if `w = u * δ`. -/
theorem isBinaryBoxMcCormick_iff_eq_mul {L U u δ w : ℝ}
    (hL : L ≤ u) (hU : u ≤ U) (hδ : IsBinary δ) :
    IsBinaryBoxMcCormick L U u δ w ↔ w = u * δ :=
  ⟨fun h ↦ h.eq_mul hδ, fun hw ↦ hw ▸ isBinaryBoxMcCormick_mul_self hL hU hδ.mem_Icc⟩

/-- Existence and uniqueness of `w` satisfying `IsBinaryBoxMcCormick L U u δ w` for `u ∈ [L, U]`
and binary `δ`. -/
theorem existsUnique_isBinaryBoxMcCormick {L U u δ : ℝ}
    (hL : L ≤ u) (hU : u ≤ U) (hδ : IsBinary δ) :
    ∃! w : ℝ, IsBinaryBoxMcCormick L U u δ w :=
  ⟨u * δ, isBinaryBoxMcCormick_mul_self hL hU hδ.mem_Icc, fun _ hw ↦ hw.eq_mul hδ⟩

/-- Convexity of the relaxed binary box McCormick polytope in `ℝ × ℝ × ℝ`. -/
theorem convex_isBinaryBoxMcCormick (L U : ℝ) :
    Convex ℝ
      {q : ℝ × ℝ × ℝ | q.2.1 ∈ Set.Icc 0 1 ∧ IsBinaryBoxMcCormick L U q.1 q.2.1 q.2.2} := by
  rw [convex_iff_add_mem]
  rintro ⟨u₁, δ₁, w₁⟩ ⟨hδ₁, hmc₁⟩ ⟨u₂, δ₂, w₂⟩ ⟨hδ₂, hmc₂⟩ a b ha hb hab
  rw [Set.mem_Icc] at hδ₁ hδ₂
  rw [isBinaryBoxMcCormick_iff] at hmc₁ hmc₂
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, isBinaryBoxMcCormick_iff,
    Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hδ₁ hmc₁ hδ₂ hmc₂ ⊢
  have h1comb : 1 - (a * δ₁ + b * δ₂) = a * (1 - δ₁) + b * (1 - δ₂) := by
    calc 1 - (a * δ₁ + b * δ₂)
        = (a + b) - (a * δ₁ + b * δ₂) := by rw [hab]
      _ = a * (1 - δ₁) + b * (1 - δ₂) := by ring
  refine ⟨⟨by nlinarith [hδ₁.1, hδ₂.1], by nlinarith [hδ₁.2, hδ₂.2]⟩, ?_, ?_, ?_, ?_⟩
  · calc L * (a * δ₁ + b * δ₂)
        = a * (L * δ₁) + b * (L * δ₂) := by ring
      _ ≤ a * w₁ + b * w₂ := add_le_add (mul_le_mul_of_nonneg_left hmc₁.1 ha)
          (mul_le_mul_of_nonneg_left hmc₂.1 hb)
  · calc a * w₁ + b * w₂
        ≤ a * (U * δ₁) + b * (U * δ₂) := add_le_add (mul_le_mul_of_nonneg_left hmc₁.2.1 ha)
          (mul_le_mul_of_nonneg_left hmc₂.2.1 hb)
      _ = U * (a * δ₁ + b * δ₂) := by ring
  · rw [h1comb]
    calc (a * u₁ + b * u₂) - U * (a * (1 - δ₁) + b * (1 - δ₂))
        = a * (u₁ - U * (1 - δ₁)) + b * (u₂ - U * (1 - δ₂)) := by ring
      _ ≤ a * w₁ + b * w₂ := add_le_add (mul_le_mul_of_nonneg_left hmc₁.2.2.1 ha)
          (mul_le_mul_of_nonneg_left hmc₂.2.2.1 hb)
  · rw [h1comb]
    calc a * w₁ + b * w₂
        ≤ a * (u₁ - L * (1 - δ₁)) + b * (u₂ - L * (1 - δ₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left hmc₁.2.2.2 ha)
            (mul_le_mul_of_nonneg_left hmc₂.2.2.2 hb)
      _ = (a * u₁ + b * u₂) - L * (a * (1 - δ₁) + b * (1 - δ₂)) := by ring

/-- For every `δ ∈ [0, 1]`, a feasible McCormick witness `w` exists if and only if
`u ∈ Set.Icc L U`. -/
theorem exists_isBinaryBoxMcCormick_iff_mem_Icc {L U u δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) :
    (∃ w, IsBinaryBoxMcCormick L U u δ w) ↔ u ∈ Set.Icc L U :=
  ⟨fun ⟨_, hw⟩ ↦ hw.mem_Icc_box, fun hu ↦ ⟨u * δ, isBinaryBoxMcCormick_mul_self hu.1 hu.2 hδ⟩⟩

/-- Balas–Glover disjunctive convex-hull characterization: `(u, δ, w)` lies in the relaxed binary
box McCormick polytope (`δ ∈ [0, 1]` and `IsBinaryBoxMcCormick L U u δ w`) if and only if it is a
convex combination `(1 - δ) • (u₀, 0, 0) + δ • (u₁, 1, u₁)` with `u₀, u₁ ∈ [L, U]`. -/
theorem isBinaryBoxMcCormick_iff_exists_convex_comb {L U u δ w : ℝ} :
    (δ ∈ Set.Icc 0 1 ∧ IsBinaryBoxMcCormick L U u δ w) ↔
      ∃ u₀ ∈ Set.Icc L U, ∃ u₁ ∈ Set.Icc L U,
        δ ∈ Set.Icc 0 1 ∧ u = (1 - δ) * u₀ + δ * u₁ ∧ w = δ * u₁ := by
  constructor
  · rintro ⟨hδ, hmc⟩
    have hu : u ∈ Set.Icc L U := hmc.mem_Icc_box
    rcases hδ.1.eq_or_lt with h0 | hδ_pos
    · have hw0 : w = 0 := (isBinaryBoxMcCormick_zero_iff.mp (h0 ▸ hmc)).1
      refine ⟨u, hu, u, hu, hδ, ?_, ?_⟩
      · rw [← h0]
        ring
      · rw [← h0, hw0]
        ring
    · rcases hδ.2.eq_or_lt with rfl | hδ_lt
      · have hwu : w = u := (isBinaryBoxMcCormick_one_iff.mp hmc).1
        exact ⟨u, hu, u, hu, hδ, by ring, by rw [hwu, one_mul]⟩
      · have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ_lt
        rw [isBinaryBoxMcCormick_iff] at hmc
        refine ⟨(u - w) / (1 - δ), ?_, w / δ, ?_, hδ, ?_, ?_⟩
        · rw [Set.mem_Icc, le_div_iff₀ h1mδ, div_le_iff₀ h1mδ]
          exact ⟨by linarith [hmc.2.2.2], by linarith [hmc.2.2.1]⟩
        · rw [Set.mem_Icc, le_div_iff₀ hδ_pos, div_le_iff₀ hδ_pos]
          exact ⟨hmc.1, hmc.2.1⟩
        · have hne1 : 1 - δ ≠ 0 := h1mδ.ne'
          have hne0 : δ ≠ 0 := hδ_pos.ne'
          symm
          calc (1 - δ) * ((u - w) / (1 - δ)) + δ * (w / δ)
              = (u - w) + w := by rw [mul_div_cancel₀ _ hne1, mul_div_cancel₀ _ hne0]
            _ = u := by ring
        · exact (mul_div_cancel₀ _ hδ_pos.ne').symm
  · rintro ⟨u₀, hu₀, u₁, hu₁, hδ, rfl, rfl⟩
    have h0 : (u₀, (0 : ℝ), (0 : ℝ)) ∈
        {q : ℝ × ℝ × ℝ | q.2.1 ∈ Set.Icc 0 1 ∧ IsBinaryBoxMcCormick L U q.1 q.2.1 q.2.2} :=
      ⟨⟨le_rfl, zero_le_one⟩, isBinaryBoxMcCormick_zero_iff.mpr ⟨rfl, hu₀⟩⟩
    have h1 : (u₁, (1 : ℝ), u₁) ∈
        {q : ℝ × ℝ × ℝ | q.2.1 ∈ Set.Icc 0 1 ∧ IsBinaryBoxMcCormick L U q.1 q.2.1 q.2.2} :=
      ⟨⟨zero_le_one, le_rfl⟩, isBinaryBoxMcCormick_one_iff.mpr ⟨rfl, hu₁⟩⟩
    have hcomb := (convex_isBinaryBoxMcCormick L U).starConvex h0 h1
      (sub_nonneg.mpr hδ.2) hδ.1 (by ring)
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
      add_zero, mul_one, zero_add] using hcomb

end BilinearMcCormick

/-! ### Nonnegative Glover Big-$M$ product and complement linearizations -/

section GloverBigM

/-- Nonnegative Glover Big-$M$ linearization of `w = u * δ` for `0 ≤ u ≤ M` and binary `δ`:
`0 ≤ w`, `w ≤ u`, `w ≤ M * δ`, and `u - M * (1 - δ) ≤ w`. -/
@[expose]
def IsGloverBigM (u M δ w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ u ∧ w ≤ M * δ ∧ u - M * (1 - δ) ≤ w

/-- Complementary Glover Big-$M$ linearization of `w = u * (1 - δ)` for `0 ≤ u ≤ M` and
binary `δ`: `0 ≤ w`, `w ≤ u`, `w ≤ M * (1 - δ)`, and `u - M * δ ≤ w`. -/
@[expose]
def IsComplGloverBigM (u M δ w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ u ∧ w ≤ M * (1 - δ) ∧ u - M * δ ≤ w

lemma isGloverBigM_def (u M δ w : ℝ) :
    IsGloverBigM u M δ w = (0 ≤ w ∧ w ≤ u ∧ w ≤ M * δ ∧ u - M * (1 - δ) ≤ w) := rfl

@[simp, grind =]
lemma isGloverBigM_iff (u M δ w : ℝ) :
    IsGloverBigM u M δ w ↔ 0 ≤ w ∧ w ≤ u ∧ w ≤ M * δ ∧ u - M * (1 - δ) ≤ w := Iff.rfl

lemma isComplGloverBigM_def (u M δ w : ℝ) :
    IsComplGloverBigM u M δ w = (0 ≤ w ∧ w ≤ u ∧ w ≤ M * (1 - δ) ∧ u - M * δ ≤ w) := rfl

@[simp, grind =]
lemma isComplGloverBigM_iff (u M δ w : ℝ) :
    IsComplGloverBigM u M δ w ↔ 0 ≤ w ∧ w ≤ u ∧ w ≤ M * (1 - δ) ∧ u - M * δ ≤ w := Iff.rfl

/-- Bridge to binary box McCormick envelopes: `IsGloverBigM u M δ w` is equivalent to
`IsBinaryBoxMcCormick 0 M u δ w`. -/
theorem isGloverBigM_iff_isBinaryBoxMcCormick {u M δ w : ℝ} :
    IsGloverBigM u M δ w ↔ IsBinaryBoxMcCormick 0 M u δ w := by
  rw [isGloverBigM_iff, isBinaryBoxMcCormick_iff, zero_mul, zero_mul, sub_zero]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h3, h4, h2⟩, fun ⟨h1, h3, h4, h2⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Complement duality: `IsComplGloverBigM u M δ w` is equivalent to
`IsGloverBigM u M (1 - δ) w`. -/
theorem isComplGloverBigM_iff_isGloverBigM_one_sub {u M δ w : ℝ} :
    IsComplGloverBigM u M δ w ↔ IsGloverBigM u M (1 - δ) w := by
  rw [isComplGloverBigM_iff, isGloverBigM_iff, sub_sub_cancel]

/-- Endpoint characterization of `IsGloverBigM` at `δ = 0`. -/
theorem isGloverBigM_zero_iff {u M w : ℝ} :
    IsGloverBigM u M 0 w ↔ w = 0 ∧ 0 ≤ u ∧ u ≤ M := by
  rw [isGloverBigM_iff_isBinaryBoxMcCormick, isBinaryBoxMcCormick_zero_iff, Set.mem_Icc]

/-- Endpoint characterization of `IsGloverBigM` at `δ = 1`. -/
theorem isGloverBigM_one_iff {u M w : ℝ} :
    IsGloverBigM u M 1 w ↔ w = u ∧ 0 ≤ u ∧ u ≤ M := by
  rw [isGloverBigM_iff_isBinaryBoxMcCormick, isBinaryBoxMcCormick_one_iff, Set.mem_Icc]

/-- Endpoint characterization of `IsComplGloverBigM` at `δ = 0`. -/
theorem isComplGloverBigM_zero_iff {u M w : ℝ} :
    IsComplGloverBigM u M 0 w ↔ w = u ∧ 0 ≤ u ∧ u ≤ M := by
  rw [isComplGloverBigM_iff_isGloverBigM_one_sub, sub_zero, isGloverBigM_one_iff]

/-- Endpoint characterization of `IsComplGloverBigM` at `δ = 1`. -/
theorem isComplGloverBigM_one_iff {u M w : ℝ} :
    IsComplGloverBigM u M 1 w ↔ w = 0 ∧ 0 ≤ u ∧ u ≤ M := by
  rw [isComplGloverBigM_iff_isGloverBigM_one_sub, sub_self, isGloverBigM_zero_iff]

/-- Increasing the Big-$M$ constant preserves `IsGloverBigM` whenever `0 ≤ δ ≤ 1`. -/
theorem IsGloverBigM.mono_bigM {u M M' δ w : ℝ}
    (h : IsGloverBigM u M δ w) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : M ≤ M') :
    IsGloverBigM u M' δ w :=
  isGloverBigM_iff_isBinaryBoxMcCormick.mpr
    ((isGloverBigM_iff_isBinaryBoxMcCormick.mp h).mono_bounds hδ0 hδ1 le_rfl hM)

/-- Increasing a strictly positive Big-$M$ constant preserves `IsGloverBigM` unconditionally. -/
theorem IsGloverBigM.mono_bigM_of_pos {u M M' δ w : ℝ}
    (h : IsGloverBigM u M δ w) (hMpos : 0 < M) (hM : M ≤ M') :
    IsGloverBigM u M' δ w := by
  rw [isGloverBigM_iff] at h
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_right (h.1.trans h.2.2.1) hMpos
  have h1mδ : 0 ≤ 1 - δ := nonneg_of_mul_nonneg_right (by linarith [h.2.1, h.2.2.2]) hMpos
  exact (isGloverBigM_iff u M δ w).mpr h |>.mono_bigM hδ0 (by linarith) hM

/-- Increasing the Big-$M$ constant preserves `IsComplGloverBigM` whenever `0 ≤ δ ≤ 1`. -/
theorem IsComplGloverBigM.mono_bigM {u M M' δ w : ℝ}
    (h : IsComplGloverBigM u M δ w) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : M ≤ M') :
    IsComplGloverBigM u M' δ w :=
  isComplGloverBigM_iff_isGloverBigM_one_sub.mpr
    ((isComplGloverBigM_iff_isGloverBigM_one_sub.mp h).mono_bigM
      (sub_nonneg.mpr hδ1) (by linarith) hM)

/-- Increasing a strictly positive Big-$M$ constant preserves `IsComplGloverBigM`. -/
theorem IsComplGloverBigM.mono_bigM_of_pos {u M M' δ w : ℝ}
    (h : IsComplGloverBigM u M δ w) (hMpos : 0 < M) (hM : M ≤ M') :
    IsComplGloverBigM u M' δ w :=
  isComplGloverBigM_iff_isGloverBigM_one_sub.mpr
    ((isComplGloverBigM_iff_isGloverBigM_one_sub.mp h).mono_bigM_of_pos hMpos hM)

/-- Unconditional lower bound `0 ≤ u` from `IsGloverBigM`. -/
theorem IsGloverBigM.nonneg_left {u M δ w : ℝ} (h : IsGloverBigM u M δ w) : 0 ≤ u :=
  (isGloverBigM_iff_isBinaryBoxMcCormick.mp h).mem_Icc_box.1

/-- Unconditional upper bound `u ≤ M` from `IsGloverBigM`. -/
theorem IsGloverBigM.le_bigM {u M δ w : ℝ} (h : IsGloverBigM u M δ w) : u ≤ M :=
  (isGloverBigM_iff_isBinaryBoxMcCormick.mp h).mem_Icc_box.2

/-- Unconditional binary soundness: any binary `δ` satisfying `IsGloverBigM u M δ w` forces
`w = u * δ`. -/
theorem IsGloverBigM.eq_mul {u M δ w : ℝ} (hδ : IsBinary δ) (h : IsGloverBigM u M δ w) :
    w = u * δ :=
  (isGloverBigM_iff_isBinaryBoxMcCormick.mp h).eq_mul hδ

/-- Exactness on `[0, M]` for binary `δ`: when `0 ≤ u ≤ M` and `IsBinary δ`,
`IsGloverBigM u M δ w ↔ w = u * δ`. -/
theorem isGloverBigM_iff_eq_mul {u M δ w : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hδ : IsBinary δ) :
    IsGloverBigM u M δ w ↔ w = u * δ := by
  rw [isGloverBigM_iff_isBinaryBoxMcCormick]
  exact isBinaryBoxMcCormick_iff_eq_mul hu0 huM hδ

/-- Relaxation validity for `IsGloverBigM`: whenever `0 ≤ u ≤ M` and `δ ∈ [0, 1]`, `u * δ`
satisfies `IsGloverBigM u M δ (u * δ)`. -/
theorem isGloverBigM_mul_self {u M δ : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    IsGloverBigM u M δ (u * δ) :=
  isGloverBigM_iff_isBinaryBoxMcCormick.mpr (isBinaryBoxMcCormick_mul_self hu0 huM hδ)

/-- Existence and uniqueness of `w` satisfying `IsGloverBigM u M δ w` for `0 ≤ u ≤ M` and
binary `δ`. -/
theorem existsUnique_isGloverBigM {u M δ : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hδ : IsBinary δ) :
    ∃! w : ℝ, IsGloverBigM u M δ w :=
  ⟨u * δ, isGloverBigM_mul_self hu0 huM hδ.mem_Icc, fun _ hw ↦ hw.eq_mul hδ⟩

/-- Unconditional lower bound `0 ≤ u` from `IsComplGloverBigM`. -/
theorem IsComplGloverBigM.nonneg_left {u M δ w : ℝ} (h : IsComplGloverBigM u M δ w) : 0 ≤ u :=
  (isComplGloverBigM_iff_isGloverBigM_one_sub.mp h).nonneg_left

/-- Unconditional upper bound `u ≤ M` from `IsComplGloverBigM`. -/
theorem IsComplGloverBigM.le_bigM {u M δ w : ℝ} (h : IsComplGloverBigM u M δ w) : u ≤ M :=
  (isComplGloverBigM_iff_isGloverBigM_one_sub.mp h).le_bigM

/-- Unconditional binary soundness: any binary `δ` satisfying `IsComplGloverBigM u M δ w` forces
`w = u * (1 - δ)`. -/
theorem IsComplGloverBigM.eq_mul_one_sub {u M δ w : ℝ}
    (hδ : IsBinary δ) (h : IsComplGloverBigM u M δ w) : w = u * (1 - δ) :=
  (isComplGloverBigM_iff_isGloverBigM_one_sub.mp h).eq_mul hδ.one_sub

/-- Exactness on `[0, M]` for binary `δ`: when `0 ≤ u ≤ M` and `IsBinary δ`,
`IsComplGloverBigM u M δ w ↔ w = u * (1 - δ)`. -/
theorem isComplGloverBigM_iff_eq_mul_one_sub {u M δ w : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hδ : IsBinary δ) :
    IsComplGloverBigM u M δ w ↔ w = u * (1 - δ) := by
  rw [isComplGloverBigM_iff_isGloverBigM_one_sub]
  exact isGloverBigM_iff_eq_mul hu0 huM hδ.one_sub

/-- Relaxation validity for `IsComplGloverBigM`: whenever `0 ≤ u ≤ M` and `δ ∈ [0, 1]`,
`u * (1 - δ)` satisfies `IsComplGloverBigM u M δ (u * (1 - δ))`. -/
theorem isComplGloverBigM_mul_one_sub_self {u M δ : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    IsComplGloverBigM u M δ (u * (1 - δ)) :=
  isComplGloverBigM_iff_isGloverBigM_one_sub.mpr
    (isGloverBigM_mul_self hu0 huM ⟨sub_nonneg.mpr hδ.2, sub_le_self 1 hδ.1⟩)

/-- Existence and uniqueness of `w` satisfying `IsComplGloverBigM u M δ w` for `0 ≤ u ≤ M` and
binary `δ`. -/
theorem existsUnique_isComplGloverBigM {u M δ : ℝ}
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hδ : IsBinary δ) :
    ∃! w : ℝ, IsComplGloverBigM u M δ w :=
  ⟨u * (1 - δ), isComplGloverBigM_mul_one_sub_self hu0 huM hδ.mem_Icc,
    fun _ hw ↦ hw.eq_mul_one_sub hδ⟩

/-- Win–loss conservation: for binary `δ`, Glover win and loss allocations sum to `u`. -/
theorem IsGloverBigM.add_eq_of_compl {u M δ wWon wLost : ℝ}
    (hδ : IsBinary δ) (hw : IsGloverBigM u M δ wWon) (hl : IsComplGloverBigM u M δ wLost) :
    wWon + wLost = u := by
  rw [hw.eq_mul hδ, hl.eq_mul_one_sub hδ]
  ring

/-- Win–loss complementarity: for binary `δ`, `wWon * wLost = 0`. -/
theorem IsGloverBigM.mul_eq_zero_of_compl {u M δ wWon wLost : ℝ}
    (hδ : IsBinary δ) (hw : IsGloverBigM u M δ wWon) (hl : IsComplGloverBigM u M δ wLost) :
    wWon * wLost = 0 := by
  rw [hw.eq_mul hδ, hl.eq_mul_one_sub hδ]
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · norm_num
  · norm_num

/-- Net-payout formula: for binary `δ`, `wWon - wLost = u * (2 * δ - 1)`. -/
theorem IsGloverBigM.sub_eq_mul_two_sub_one_of_compl {u M δ wWon wLost : ℝ}
    (hδ : IsBinary δ) (hw : IsGloverBigM u M δ wWon) (hl : IsComplGloverBigM u M δ wLost) :
    wWon - wLost = u * (2 * δ - 1) := by
  rw [hw.eq_mul hδ, hl.eq_mul_one_sub hδ]
  ring

/-- Branch form of net payout: for binary `δ`, `wWon - wLost = if δ = 1 then u else -u`. -/
theorem IsGloverBigM.sub_eq_ite_of_compl {u M δ wWon wLost : ℝ}
    (hδ : IsBinary δ) (hw : IsGloverBigM u M δ wWon) (hl : IsComplGloverBigM u M δ wLost) :
    wWon - wLost = if δ = 1 then u else -u := by
  rw [hw.sub_eq_mul_two_sub_one_of_compl hδ hl]
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · norm_num
  · norm_num

end GloverBigM

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Big-$M$ upper-bound sharpness: for any binary `δ`, if `M < u`, no `w` satisfies
`IsGloverBigM u M δ w`. -/
theorem not_exists_isGloverBigM_of_lt {u M δ : ℝ} (hδ : IsBinary δ) (hMu : M < u) :
    ¬ ∃ w : ℝ, IsGloverBigM u M δ w := by
  rintro ⟨w, hw⟩
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · exact absurd hw.le_bigM (not_le.mpr hMu)
  · exact absurd hw.le_bigM (not_le.mpr hMu)

/-- Nonnegativity sharpness: if `u < 0`, no `w` satisfies `IsGloverBigM u M 1 w`. -/
theorem not_exists_isGloverBigM_one_of_neg {u M : ℝ} (hu : u < 0) :
    ¬ ∃ w : ℝ, IsGloverBigM u M 1 w := by
  rintro ⟨w, hw⟩
  exact absurd hw.nonneg_left (not_le.mpr hu)

/-- Fractional LP-relaxation gap for `IsGloverBigM`: for any `0 < M`,
`(u, δ, w) = (M / 2, 1 / 2, 0)` satisfies `δ ∈ (0, 1)` and `IsGloverBigM u M δ w`,
yet `w ≠ u * δ`. -/
theorem exists_isGloverBigM_fractional_gap {M : ℝ} (hM : 0 < M) :
    ∃ u δ w : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsGloverBigM u M δ w ∧ w ≠ u * δ := by
  refine ⟨M / 2, 1 / 2, 0, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · simp only [isGloverBigM_iff]
    refine ⟨le_rfl, by linarith, by linarith, by linarith⟩
  · intro heq
    have hpos : 0 < (M / 2) * (1 / 2 : ℝ) := by positivity
    linarith

/-- Sharpness of `δ ≤ 1` in `IsGloverBigM.mono_bigM`: at `(u, M, δ, w) = (0, 0, 2, 0)`,
`0 ≤ δ` and `M = 0 ≤ 1`, yet `IsGloverBigM 0 0 2 0` holds while `IsGloverBigM 0 1 2 0` fails. -/
theorem not_isGloverBigM_mono_of_gt_one :
    IsGloverBigM 0 0 2 0 ∧ ¬ IsGloverBigM 0 1 2 0 := by
  simp only [isGloverBigM_iff]
  norm_num

/-- Concrete rational benchmark verifying both active (`δ = 1`) and inactive (`δ = 0`) branches of
`IsGloverBigM` and `IsComplGloverBigM`, together with negative checks and two-sided McCormick
witnesses on positive rational data `u = 3 / 2`, `M = 4`. -/
private theorem isGloverBigM_concrete_witness :
    (IsGloverBigM (3 / 2) 4 1 (3 / 2) ∧ IsComplGloverBigM (3 / 2) 4 1 0 ∧
      ¬ IsGloverBigM (3 / 2) 4 1 0) ∧
    (IsGloverBigM (3 / 2) 4 0 0 ∧ IsComplGloverBigM (3 / 2) 4 0 (3 / 2) ∧
      ¬ IsGloverBigM (3 / 2) 4 0 (3 / 2)) ∧
    IsBinaryBoxMcCormick (-1 / 2) 4 (3 / 2) 1 (3 / 2) ∧
    IsBinaryBoxMcCormick (-1 / 2) 4 (3 / 2) 0 0 := by
  simp only [isGloverBigM_iff, isComplGloverBigM_iff, isBinaryBoxMcCormick_iff]
  norm_num

end Witnesses

end Optimization
