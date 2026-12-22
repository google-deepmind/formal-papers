module

public import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Rounding Cuts and Dominance over Chvátal–Gomory Rounding

This module develops the single-row mixed-integer rounding (MIR) inequality of Marchand and Wolsey
for mixed-integer linear systems over nonnegative variables:

- The integer-variable MIR coefficient function
  `Optimization.mirCoeff β a = ⌊a⌋ + min 1 (Int.fract a / Int.fract β)` and continuous-variable
  MIR coefficient function `Optimization.mirContCoeff β a = max 0 a / Int.fract β`, together with
  the mixed-coordinate selector `Optimization.mirMixedCoeff I β a j`.
- Exact algebraic identities and order bounds: evaluation at integers (`mirCoeff_intCast`),
  invariance under integer shifts of the right-hand side (`mirCoeff_add_intCast_left`), integer
  translation covariance in the coefficient (`mirCoeff_add_intCast_right`), bounds between `⌊a⌋`
  and `⌈a⌉` (`floor_le_mirCoeff`, `mirCoeff_le_ceil`), and nonpositivity on negated nonnegative
  arguments (`mirCoeff_neg_nonpos`).
- Marchand–Wolsey MIR cut validity (`Optimization.ceil_le_sum_mirMixedCoeff_mul`,
  `Optimization.ceil_le_mir_split_sum`, `Optimization.mixedIntegerHull_subset_mirHalfspace`) over
  `mixedIntPoints I` and `mixedIntegerHull I` whenever `0 < Int.fract β`.
- Dominance over nonnegative Chvátal–Gomory rounding (`Optimization.sum_mirCoeff_mul_le_sum_ceil`)
  and explicit separation and hypothesis-sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

- `Optimization.mirCoeff`, `Optimization.mirContCoeff`, `Optimization.mirMixedCoeff`: MIR
  coefficient functions for integer, continuous, and mixed coordinate sets.
- `Optimization.mirCoeff_intCast`, `Optimization.mirCoeff_add_intCast_left`,
  `Optimization.mirCoeff_le_ceil`, `Optimization.mirCoeff_neg_nonpos`: algebraic and order laws of
  the MIR coefficient map.
- `Optimization.ceil_le_sum_mirMixedCoeff_mul`, `Optimization.ceil_le_mir_split_sum`,
  `Optimization.mixedIntegerHull_subset_mirHalfspace`: Marchand–Wolsey MIR cut validity on
  nonnegative mixed-integer points and their mixed-integer hull.
- `Optimization.exists_mir_strict_separation_fin_two`,
  `Optimization.exists_mir_invalid_of_fract_eq_zero`,
  `Optimization.exists_mir_invalid_of_not_mixedIntPoints`: separation and hypothesis-sharpness
  theorems.

## References

* Gioni Mexi, Felipe Serrano, Timo Berthold, Ambros Gleixner, Jakob Nordström, *Cut-based
  Conflict Analysis in Mixed Integer Programming*, arXiv:2410.15110 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### MIR coefficient functions and algebraic properties -/

/-- The Marchand–Wolsey mixed-integer rounding (MIR) coefficient for an integer variable with
raw coefficient `a : ℝ` relative to right-hand side `β : ℝ`:
`⌊a⌋ + min 1 (Int.fract a / Int.fract β)`. -/
noncomputable def mirCoeff (β a : ℝ) : ℝ :=
  (⌊a⌋ : ℝ) + min 1 (Int.fract a / Int.fract β)

lemma mirCoeff_def (β a : ℝ) :
    mirCoeff β a = (⌊a⌋ : ℝ) + min 1 (Int.fract a / Int.fract β) := by
  rfl

/-- The Marchand–Wolsey mixed-integer rounding (MIR) coefficient for a nonnegative continuous
variable with raw coefficient `a : ℝ` relative to right-hand side `β : ℝ`:
`max 0 a / Int.fract β`. -/
noncomputable def mirContCoeff (β a : ℝ) : ℝ :=
  max 0 a / Int.fract β

lemma mirContCoeff_def (β a : ℝ) :
    mirContCoeff β a = max 0 a / Int.fract β := by
  rfl

/-- Coordinatewise MIR coefficient selector over a variable index type `n` with integer-coordinate
subset `I : Set n`: returns `mirCoeff β (a j)` on `I` and `mirContCoeff β (a j)` outside `I`. -/
noncomputable def mirMixedCoeff {n : Type*} (I : Set n) (β : ℝ) (a : n → ℝ) (j : n) : ℝ :=
  @ite ℝ (j ∈ I) (Classical.propDecidable (j ∈ I)) (mirCoeff β (a j)) (mirContCoeff β (a j))

lemma mirMixedCoeff_def {n : Type*} (I : Set n) (β : ℝ) (a : n → ℝ) (j : n) :
    mirMixedCoeff I β a j =
      @ite ℝ (j ∈ I) (Classical.propDecidable (j ∈ I))
        (mirCoeff β (a j)) (mirContCoeff β (a j)) := by
  rfl

@[simp]
lemma mirMixedCoeff_of_mem {n : Type*} {I : Set n} {β : ℝ} {a : n → ℝ} {j : n} (hj : j ∈ I) :
    mirMixedCoeff I β a j = mirCoeff β (a j) := by
  simp [mirMixedCoeff, hj]

@[simp]
lemma mirMixedCoeff_of_notMem {n : Type*} {I : Set n} {β : ℝ} {a : n → ℝ} {j : n} (hj : j ∉ I) :
    mirMixedCoeff I β a j = mirContCoeff β (a j) := by
  simp [mirMixedCoeff, hj]

/-- On every integer coefficient `(z : ℝ)`, `mirCoeff β (z : ℝ)` equals `(z : ℝ)`. -/
@[simp]
theorem mirCoeff_intCast (β : ℝ) (z : ℤ) : mirCoeff β (z : ℝ) = (z : ℝ) := by
  simp [mirCoeff]

@[simp]
lemma mirCoeff_zero (β : ℝ) : mirCoeff β 0 = 0 := by
  simpa using mirCoeff_intCast β 0

@[simp]
lemma mirCoeff_one (β : ℝ) : mirCoeff β 1 = 1 := by
  simpa using mirCoeff_intCast β 1

/-- Shifting the right-hand side `β` by an integer `(z : ℝ)` leaves `mirCoeff` unchanged. -/
@[simp]
theorem mirCoeff_add_intCast_left (β : ℝ) (z : ℤ) (a : ℝ) :
    mirCoeff (β + (z : ℝ)) a = mirCoeff β a := by
  simp [mirCoeff, Int.fract_add_intCast]

/-- Subtracting an integer `(z : ℝ)` from the right-hand side `β` leaves `mirCoeff` unchanged. -/
@[simp]
theorem mirCoeff_sub_intCast_left (β : ℝ) (z : ℤ) (a : ℝ) :
    mirCoeff (β - (z : ℝ)) a = mirCoeff β a := by
  rw [sub_eq_add_neg]
  simpa using mirCoeff_add_intCast_left β (-z) a

/-- Shifting the raw coefficient `a` by an integer `(z : ℝ)` shifts `mirCoeff β` by `(z : ℝ)`. -/
theorem mirCoeff_add_intCast_right (β a : ℝ) (z : ℤ) :
    mirCoeff β (a + (z : ℝ)) = mirCoeff β a + (z : ℝ) := by
  simp only [mirCoeff, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

/-- When `0 ≤ Int.fract β` (which holds for all real `β`), `mirCoeff β a` is at least `⌊a⌋`. -/
theorem floor_le_mirCoeff (β a : ℝ) : (⌊a⌋ : ℝ) ≤ mirCoeff β a := by
  rw [mirCoeff]
  have hnn : 0 ≤ Int.fract a / Int.fract β :=
    div_nonneg (Int.fract_nonneg a) (Int.fract_nonneg β)
  have hmin : 0 ≤ min 1 (Int.fract a / Int.fract β) := le_min (by norm_num) hnn
  linarith

/-- For every `β, a : ℝ`, `mirCoeff β a ≤ ⌊a⌋ + 1`. -/
theorem mirCoeff_le_floor_add_one (β a : ℝ) : mirCoeff β a ≤ (⌊a⌋ : ℝ) + 1 := by
  rw [mirCoeff]
  linarith [min_le_left 1 (Int.fract a / Int.fract β)]

/-- For every `β, a : ℝ`, the MIR coefficient is bounded above by the Chvátal–Gomory ceiling
coefficient `⌈a⌉`. -/
theorem mirCoeff_le_ceil (β a : ℝ) : mirCoeff β a ≤ (⌈a⌉ : ℝ) := by
  by_cases ha : ∃ z : ℤ, (z : ℝ) = a
  · rcases ha with ⟨z, rfl⟩
    simp
  · have hfract : 0 < Int.fract a := by
      rcases lt_or_eq_of_le (Int.fract_nonneg a) with hpos | hzero
      · exact hpos
      · exfalso
        exact ha ⟨⌊a⌋, by linarith [Int.floor_add_fract a, hzero]⟩
    have hlt : (⌊a⌋ : ℝ) < a := by linarith [Int.floor_add_fract a]
    have hceil : ⌈a⌉ = ⌊a⌋ + 1 := by
      apply le_antisymm
      · exact Int.ceil_le.mpr (by push_cast; linarith [Int.fract_lt_one a, Int.floor_add_fract a])
      · exact Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hlt)
    calc
      mirCoeff β a ≤ (⌊a⌋ : ℝ) + 1 := mirCoeff_le_floor_add_one β a
      _ = (⌈a⌉ : ℝ) := by simp [hceil]

/-- For every nonnegative `a ≥ 0` and every `β : ℝ`, `mirCoeff β (-a) ≤ 0`. -/
theorem mirCoeff_neg_nonpos (β : ℝ) {a : ℝ} (ha : 0 ≤ a) : mirCoeff β (-a) ≤ 0 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · have hfloor : ⌊-a⌋ ≤ -1 := by
      rw [Int.floor_le_iff]
      push_cast
      linarith
    have hfloorR : (⌊-a⌋ : ℝ) ≤ -1 := by exact_mod_cast hfloor
    linarith [mirCoeff_le_floor_add_one β (-a)]

/-- When `0 < a`, `mirContCoeff β a` equals `a / Int.fract β`. -/
theorem mirContCoeff_of_pos (β : ℝ) {a : ℝ} (ha : 0 < a) :
    mirContCoeff β a = a / Int.fract β := by
  simp [mirContCoeff, le_of_lt ha]

/-- When `a ≤ 0`, `mirContCoeff β a` vanishes. -/
theorem mirContCoeff_of_nonpos (β : ℝ) {a : ℝ} (ha : a ≤ 0) :
    mirContCoeff β a = 0 := by
  simp [mirContCoeff, max_eq_left ha]

@[simp]
lemma mirContCoeff_zero (β : ℝ) : mirContCoeff β 0 = 0 :=
  mirContCoeff_of_nonpos β le_rfl

/-- For all `β, a : ℝ`, `0 ≤ mirContCoeff β a`. -/
theorem mirContCoeff_nonneg (β a : ℝ) : 0 ≤ mirContCoeff β a :=
  div_nonneg (le_max_left 0 a) (Int.fract_nonneg β)

/-- Shifting `β` by an integer `(z : ℝ)` leaves `mirContCoeff` unchanged. -/
@[simp]
theorem mirContCoeff_add_intCast_left (β : ℝ) (z : ℤ) (a : ℝ) :
    mirContCoeff (β + (z : ℝ)) a = mirContCoeff β a := by
  simp [mirContCoeff, Int.fract_add_intCast]

/-! ### Marchand–Wolsey MIR cut validity -/

private lemma ceil_eq_floor_add_one_of_fract_pos {β : ℝ} (hβ : 0 < Int.fract β) :
    ⌈β⌉ = ⌊β⌋ + 1 := by
  have hlt : (⌊β⌋ : ℝ) < β := by linarith [Int.floor_add_fract β]
  apply le_antisymm
  · exact Int.ceil_le.mpr (by push_cast; linarith [Int.fract_lt_one β, Int.floor_add_fract β])
  · exact Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hlt)

private lemma int_part_mir_decomp {β a x : ℝ} (hβ : 0 < Int.fract β) (hx : 0 ≤ x) :
    let q : ℤ := if Int.fract a ≤ Int.fract β then ⌊a⌋ else ⌊a⌋ + 1
    let r : ℝ := if Int.fract a ≤ Int.fract β then Int.fract a else 0
    a * x ≤ (q : ℝ) * x + r * x ∧
      (q : ℝ) * x + (r / Int.fract β) * x = mirCoeff β a * x := by
  dsimp only
  by_cases hle : Int.fract a ≤ Int.fract β
  · simp only [hle, ↓reduceIte]
    have hdiv : Int.fract a / Int.fract β ≤ 1 := (div_le_one hβ).mpr hle
    refine ⟨?_, ?_⟩
    · have hid : a * x = (⌊a⌋ : ℝ) * x + Int.fract a * x := by
        calc
          a * x = ((⌊a⌋ : ℝ) + Int.fract a) * x := by rw [Int.floor_add_fract]
          _ = (⌊a⌋ : ℝ) * x + Int.fract a * x := by ring
      exact le_of_eq hid
    · simp only [mirCoeff, min_eq_right hdiv]
      ring
  · simp only [hle, ↓reduceIte, zero_mul, add_zero, zero_div]
    push Not at hle
    have hdiv : 1 ≤ Int.fract a / Int.fract β := (one_le_div hβ).mpr (le_of_lt hle)
    refine ⟨?_, ?_⟩
    · have hal : a ≤ (⌊a⌋ : ℝ) + 1 := by linarith [Int.fract_lt_one a, Int.floor_add_fract a]
      have hmul : a * x ≤ ((⌊a⌋ : ℝ) + 1) * x := mul_le_mul_of_nonneg_right hal hx
      simpa [Int.cast_add, Int.cast_one] using hmul
    · simp [mirCoeff, min_eq_left hdiv]

/-- **Marchand–Wolsey Mixed-Integer Rounding Cut Validity**: for any finite variable set `n`,
integer-coordinate subset `I : Set n`, coefficients `a : n → ℝ`, right-hand side `β : ℝ` with
`0 < Int.fract β`, and nonnegative point `x ∈ mixedIntPoints I` satisfying `β ≤ a ⬝ᵥ x`, the MIR
inequality `(⌈β⌉ : ℝ) ≤ ∑ j, mirMixedCoeff I β a j * x j` holds. -/
theorem ceil_le_sum_mirMixedCoeff_mul {n : Type*} [Fintype n] {I : Set n} {β : ℝ}
    (hβ : 0 < Int.fract β) {a x : n → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hxI : x ∈ mixedIntPoints I)
    (hax : β ≤ a ⬝ᵥ x) :
    (⌈β⌉ : ℝ) ≤ ∑ j, mirMixedCoeff I β a j * x j := by
  classical
  let q : n → ℤ := fun j ↦
    if j ∈ I then (if Int.fract (a j) ≤ Int.fract β then ⌊a j⌋ else ⌊a j⌋ + 1) else 0
  let r : ℝ → ℝ := max 0
  let rem : n → ℝ := fun j ↦
    if j ∈ I then (if Int.fract (a j) ≤ Int.fract β then Int.fract (a j) else 0)
    else r (a j)
  have hterm : ∀ j, a j * x j ≤ (q j : ℝ) * x j + rem j * x j ∧
      (q j : ℝ) * x j + (rem j / Int.fract β) * x j = mirMixedCoeff I β a j * x j := by
    intro j
    by_cases hj : j ∈ I
    · simp only [q, rem, hj, ↓reduceIte, mirMixedCoeff_of_mem hj]
      exact int_part_mir_decomp hβ (hx0 j)
    · simp only [q, rem, r, hj, ↓reduceIte, Int.cast_zero, zero_mul, zero_add,
        mirMixedCoeff_of_notMem hj, mirContCoeff]
      exact ⟨mul_le_mul_of_nonneg_right (le_max_right 0 (a j)) (hx0 j), trivial⟩
  have hr_nonneg : ∀ j, 0 ≤ rem j * x j := by
    intro j
    refine mul_nonneg ?_ (hx0 j)
    by_cases hj : j ∈ I
    · simp only [rem, hj, ↓reduceIte]
      split_ifs
      · exact Int.fract_nonneg (a j)
      · exact le_rfl
    · simp only [rem, r, hj, ↓reduceIte]
      exact le_max_left 0 (a j)
  let FI : Finset n := Finset.univ.filter (· ∈ I)
  let Z : ℤ := ∑ j ∈ FI.attach, q j.val * (hxI j.val (Finset.mem_filter.mp j.property).2).choose
  have hZ_eq : (Z : ℝ) = ∑ j, (q j : ℝ) * x j := by
    rw [Int.cast_sum]
    have hatt :
        ∑ s ∈ FI.attach,
          ((q s.val * (hxI s.val (Finset.mem_filter.mp s.property).2).choose : ℤ) : ℝ) =
        ∑ j ∈ FI, (q j : ℝ) * x j := by
      rw [← Finset.sum_attach FI (fun j ↦ (q j : ℝ) * x j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxj : ((hxI j.val (Finset.mem_filter.mp j.property).2).choose : ℝ) = x j.val :=
        (hxI j.val (Finset.mem_filter.mp j.property).2).choose_spec
      simp [Int.cast_mul, hxj]
    rw [hatt]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
    have hnotI : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ I), (q j : ℝ) * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j ∉ I := (Finset.mem_filter.mp hj).2
      simp [q, hj']
    simp [FI, hnotI]
  let W : ℝ := ∑ j, rem j * x j
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ hr_nonneg j
  have hZW_ge : β ≤ (Z : ℝ) + W := by
    have hsum_le : ∑ j, a j * x j ≤ ∑ j, ((q j : ℝ) * x j + rem j * x j) :=
      Finset.sum_le_sum fun j _ ↦ (hterm j).1
    rw [Finset.sum_add_distrib, ← hZ_eq] at hsum_le
    exact le_trans hax (by simpa [dotProduct] using hsum_le)
  have hLHS_eq : ∑ j, mirMixedCoeff I β a j * x j = (Z : ℝ) + W / Int.fract β := by
    have hsum : ∑ j, mirMixedCoeff I β a j * x j =
        ∑ j, ((q j : ℝ) * x j + (rem j / Int.fract β) * x j) :=
      Finset.sum_congr rfl fun j _ ↦ ((hterm j).2).symm
    rw [hsum, Finset.sum_add_distrib, ← hZ_eq]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hLHS_eq, ceil_eq_floor_add_one_of_fract_pos hβ, Int.cast_add, Int.cast_one]
  by_cases hZ : ⌊β⌋ + 1 ≤ Z
  · have hZR : (⌊β⌋ : ℝ) + 1 ≤ (Z : ℝ) := by exact_mod_cast hZ
    have hWdiv : 0 ≤ W / Int.fract β := div_nonneg hW_nonneg (le_of_lt hβ)
    linarith
  · push Not at hZ
    have hZle : Z ≤ ⌊β⌋ := Int.lt_add_one_iff.mp hZ
    have hZleR : (Z : ℝ) ≤ (⌊β⌋ : ℝ) := by exact_mod_cast hZle
    have hW_lb : ((⌊β⌋ : ℝ) - (Z : ℝ)) + Int.fract β ≤ W := by
      have hβ_eq : β = (⌊β⌋ : ℝ) + Int.fract β := (Int.floor_add_fract β).symm
      linarith
    have hdiv_lb : ((⌊β⌋ : ℝ) - (Z : ℝ)) / Int.fract β + 1 ≤ W / Int.fract β := by
      have h1 : (((⌊β⌋ : ℝ) - (Z : ℝ)) + Int.fract β) / Int.fract β ≤ W / Int.fract β :=
        div_le_div_of_nonneg_right hW_lb (le_of_lt hβ)
      rwa [add_div, div_self (ne_of_gt hβ)] at h1
    have hfract_lt : Int.fract β ≤ 1 := le_of_lt (Int.fract_lt_one β)
    have hdiff_nn : 0 ≤ (⌊β⌋ : ℝ) - (Z : ℝ) := sub_nonneg.mpr hZleR
    have hscale : (⌊β⌋ : ℝ) - (Z : ℝ) ≤ ((⌊β⌋ : ℝ) - (Z : ℝ)) / Int.fract β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith

/-- Disjoint-index formulation of the Marchand–Wolsey MIR cut over `J K : Finset n`: if `J` and `K`
are disjoint, `x` is nonnegative on `J ∪ K` and integer-valued on `J`, `0 < Int.fract β`, and
`β ≤ ∑ j ∈ J ∪ K, a j * x j`, then
`(⌈β⌉ : ℝ) ≤ ∑ j ∈ K with 0 < a j, (a j / Int.fract β) * x j + ∑ j ∈ J, mirCoeff β (a j) * x j`. -/
theorem ceil_le_mir_split_sum {n : Type*} [DecidableEq n] {J K : Finset n} (hJK : Disjoint J K)
    {β : ℝ} (hβ : 0 < Int.fract β) {a x : n → ℝ}
    (hxJ0 : ∀ j ∈ J, 0 ≤ x j) (hxK0 : ∀ j ∈ K, 0 ≤ x j)
    (hxJInt : ∀ j ∈ J, ∃ z : ℤ, (z : ℝ) = x j)
    (hax : β ≤ ∑ j ∈ J ∪ K, a j * x j) :
    (⌈β⌉ : ℝ) ≤
      (∑ j ∈ K.filter (fun j ↦ 0 < a j), (a j / Int.fract β) * x j) +
        ∑ j ∈ J, mirCoeff β (a j) * x j := by
  let S : Finset n := J ∪ K
  let I' : Set S := {s : S | s.val ∈ J}
  let a' : S → ℝ := fun s ↦ a s.val
  let x' : S → ℝ := fun s ↦ x s.val
  have hx'0 : ∀ s : S, 0 ≤ x' s := by
    rintro ⟨j, hj⟩
    rcases Finset.mem_union.mp hj with hjJ | hjK
    · exact hxJ0 j hjJ
    · exact hxK0 j hjK
  have hx'I : x' ∈ mixedIntPoints I' := by
    rintro ⟨j, hj⟩ hjI
    exact hxJInt j hjI
  have hax' : β ≤ a' ⬝ᵥ x' := by
    have hsum : a' ⬝ᵥ x' = ∑ j ∈ J ∪ K, a j * x j := by
      simp only [dotProduct, a', x', S, Finset.univ_eq_attach]
      exact Finset.sum_attach (J ∪ K) (fun j ↦ a j * x j)
    linarith
  have hmir := ceil_le_sum_mirMixedCoeff_mul (I := I') hβ hx'0 hx'I hax'
  have hsplit : ∑ s : S, mirMixedCoeff I' β a' s * x' s =
      ∑ j ∈ J, mirCoeff β (a j) * x j + ∑ j ∈ K, mirContCoeff β (a j) * x j := by
    have h1 : ∑ s : S, mirMixedCoeff I' β a' s * x' s =
        ∑ j ∈ J ∪ K, (if j ∈ J then mirCoeff β (a j) else mirContCoeff β (a j)) * x j := by
      rw [← Finset.sum_coe_sort (J ∪ K)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s.val ∈ J
      · have hsI : s ∈ I' := hs
        simp [hs, hsI, a', x']
      · have hsI : s ∉ I' := hs
        simp [hs, hsI, a', x']
    rw [h1, Finset.sum_union hJK]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjJ : j ∉ J := Finset.disjoint_right.mp hJK hj
      simp [hjJ]
  have hK : ∑ j ∈ K, mirContCoeff β (a j) * x j =
      ∑ j ∈ K.filter (fun j ↦ 0 < a j), (a j / Int.fract β) * x j := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun j ↦ 0 < a j)]
    have hzero : ∑ j ∈ K.filter (fun j ↦ ¬ 0 < a j), mirContCoeff β (a j) * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle : a j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
      simp [mirContCoeff_of_nonpos β hle]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mirContCoeff_of_pos β (Finset.mem_filter.mp hj).2]
  linarith

/-- The Marchand–Wolsey MIR half-space contains the entire `mixedIntegerHull I` of the nonnegative
single-row relaxation `{x : n → ℝ | (∀ j, 0 ≤ x j) ∧ β ≤ a ⬝ᵥ x}` whenever `0 < Int.fract β`. -/
theorem mixedIntegerHull_subset_mirHalfspace {n : Type*} [Fintype n] (I : Set n) {β : ℝ}
    (hβ : 0 < Int.fract β) (a : n → ℝ) :
    mixedIntegerHull I {x : n → ℝ | (∀ j, 0 ≤ x j) ∧ β ≤ a ⬝ᵥ x} ⊆
      {x : n → ℝ | (⌈β⌉ : ℝ) ≤ mirMixedCoeff I β a ⬝ᵥ x} := by
  rw [mixedIntegerHull_def]
  refine convexHull_min ?_ ?_
  · rintro x ⟨⟨hx0, hax⟩, hxI⟩
    simpa [dotProduct] using ceil_le_sum_mirMixedCoeff_mul hβ hx0 hxI hax
  · intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hux : u * (⌈β⌉ : ℝ) ≤ u * (mirMixedCoeff I β a ⬝ᵥ x) := mul_le_mul_of_nonneg_left hx hu
    have hvy : v * (⌈β⌉ : ℝ) ≤ v * (mirMixedCoeff I β a ⬝ᵥ y) := mul_le_mul_of_nonneg_left hy hv
    have hlin : mirMixedCoeff I β a ⬝ᵥ (u • x + v • y) =
        u * (mirMixedCoeff I β a ⬝ᵥ x) + v * (mirMixedCoeff I β a ⬝ᵥ y) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc
      (⌈β⌉ : ℝ) = (u + v) * (⌈β⌉ : ℝ) := by rw [huv, one_mul]
      _ = u * (⌈β⌉ : ℝ) + v * (⌈β⌉ : ℝ) := by ring
      _ ≤ u * (mirMixedCoeff I β a ⬝ᵥ x) + v * (mirMixedCoeff I β a ⬝ᵥ y) := add_le_add hux hvy
      _ = mirMixedCoeff I β a ⬝ᵥ (u • x + v • y) := hlin.symm

/-- For nonnegative variable vectors `x ≥ 0` on `J`, the pure-integer MIR left-hand side is bounded
above by the Chvátal–Gomory rounded left-hand side `∑ j ∈ J, ⌈a j⌉ * x j`. -/
theorem sum_mirCoeff_mul_le_sum_ceil {n : Type*} (J : Finset n) (β : ℝ) (a : n → ℝ)
    {x : n → ℝ} (hx : ∀ j ∈ J, 0 ≤ x j) :
    ∑ j ∈ J, mirCoeff β (a j) * x j ≤ ∑ j ∈ J, (⌈a j⌉ : ℝ) * x j :=
  Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (mirCoeff_le_ceil β (a j)) (hx j hj)

/-! ### Strict separation and hypothesis-sharpness witnesses -/

private lemma fract_one_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [Int.fract, hfl]
  norm_num

private lemma ceil_one_half : ⌈(1 / 2 : ℝ)⌉ = 1 :=
  Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Nontrivial `Fin 2 → ℝ` separation witness: with integer coordinate `0` and continuous
coordinate `1`, `a = ![1, 1]`, and `β = 1 / 2`, the MIR half-space contains all mixed-integer
feasible points while strictly cutting off the fractional LP feasible point `![1 / 2, 0]`. -/
theorem exists_mir_strict_separation_fin_two :
    ∃ (I : Set (Fin 2)) (β : ℝ) (a xFrac xInt : Fin 2 → ℝ),
      0 < Int.fract β ∧
      (∀ j, 0 ≤ xFrac j) ∧ β ≤ a ⬝ᵥ xFrac ∧
      (⌈β⌉ : ℝ) > mirMixedCoeff I β a ⬝ᵥ xFrac ∧
      xInt ∈ mixedIntegerHull I {x : Fin 2 → ℝ | (∀ j, 0 ≤ x j) ∧ β ≤ a ⬝ᵥ x} ∧
      (⌈β⌉ : ℝ) ≤ mirMixedCoeff I β a ⬝ᵥ xInt := by
  refine ⟨{(0 : Fin 2)}, 1 / 2, ![1, 1], ![1 / 2, 0], ![1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fract_one_half]; norm_num
  · intro j; fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two, dotProduct]
  · rw [ceil_one_half]
    simp [Fin.sum_univ_two, dotProduct]
    norm_num
  · refine subset_convexHull ℝ _ ⟨⟨?_, ?_⟩, ?_⟩
    · intro j; fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two, dotProduct]
      norm_num
    · intro j hj
      rw [Set.mem_singleton_iff.mp hj]
      exact ⟨1, by norm_num⟩
  · rw [ceil_one_half]
    simp [Fin.sum_univ_two, dotProduct]

/-- Sharpness of `0 < Int.fract β`: when `β = 1` (`Int.fract β = 0`), a purely continuous feasible
point `x = ![1]` for `a = ![1]` violates `(⌈β⌉ : ℝ) ≤ ∑ j, mirMixedCoeff ∅ β a j * x j`. -/
theorem exists_mir_invalid_of_fract_eq_zero :
    ∃ (β : ℝ) (a x : Fin 1 → ℝ),
      Int.fract β = 0 ∧ (∀ j, 0 ≤ x j) ∧ x ∈ mixedIntPoints (∅ : Set (Fin 1)) ∧
      β ≤ a ⬝ᵥ x ∧ ¬ ((⌈β⌉ : ℝ) ≤ ∑ j, mirMixedCoeff (∅ : Set (Fin 1)) β a j * x j) := by
  refine ⟨1, ![1], ![1], by simp, ?_, by simp, ?_, ?_⟩
  · intro j; fin_cases j; norm_num
  · simp [dotProduct]
  · simp [mirContCoeff]

/-- Sharpness of `x ∈ mixedIntPoints I`: when `x` violates integrality on `I`, the MIR inequality
can fail even when `0 < Int.fract β`, `x ≥ 0`, and `β ≤ a ⬝ᵥ x`. -/
theorem exists_mir_invalid_of_not_mixedIntPoints :
    ∃ (I : Set (Fin 1)) (β : ℝ) (a x : Fin 1 → ℝ),
      0 < Int.fract β ∧ (∀ j, 0 ≤ x j) ∧ β ≤ a ⬝ᵥ x ∧
      ¬ ((⌈β⌉ : ℝ) ≤ ∑ j, mirMixedCoeff I β a j * x j) := by
  refine ⟨Set.univ, 1 / 2, ![1], ![1 / 2], ?_, ?_, ?_, ?_⟩
  · rw [fract_one_half]; norm_num
  · intro j; fin_cases j; norm_num
  · simp [dotProduct]
  · rw [ceil_one_half]
    simp
    norm_num

end Optimization
