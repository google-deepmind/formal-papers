module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Generalised Gauss Maps, Möbius Branches, and Continued-Fraction Dynamics

This file develops the algebraic and order-theoretic foundations of the one-parameter family of
generalised Gauss transformations `T_α(x) = Int.fract (α / x)` and their inverse Möbius branches
`ψ_{α, b}(x) = α / (b + x)` over linear ordered floor division rings and fields, specializing at
`α = 1` to the classical Gauss continued-fraction map `T(x) = Int.fract x⁻¹`.

## Main declarations

- `GenContFract.genGaussMap`, `GenContFract.gaussMap`: the generalised Gauss map
  `x ↦ Int.fract (α / x)` and classical specialization `x ↦ Int.fract x⁻¹`.
- `GenContFract.genGaussDigit`, `GenContFract.gaussDigit`: the digit map `x ↦ ⌊α / x⌋` and
  classical continued-fraction digit `x ↦ ⌊x⁻¹⌋`.
- `GenContFract.genGaussBranch`, `GenContFract.gaussBranch`: the inverse Möbius branches
  `x ↦ α / (b + x)` and `x ↦ (b + x)⁻¹`.
- `GenContFract.genGaussMap_genGaussBranch_of_commute`,
  `GenContFract.genGaussDigit_genGaussBranch_of_commute`,
  `GenContFract.genGaussBranch_genGaussDigit_genGaussMap_of_commute`,
  `GenContFract.genGaussMap_genGaussBranch`, `GenContFract.genGaussDigit_genGaussBranch`,
  `GenContFract.genGaussBranch_genGaussDigit_genGaussMap`: exact right- and left-inverse identities
  between `genGaussMap`, `genGaussDigit`, and `genGaussBranch` over floor division rings (under
  `Commute α x`) and floor fields.
- `GenContFract.strictAntiOn_genGaussBranch`, `GenContFract.image_genGaussBranch_Icc`,
  `GenContFract.image_genGaussBranch_Ioo`: strict antitonicity and exact interval images of the
  Möbius branches over any strict ordered field.
- `GenContFract.genGaussDigit_eq_iff_mem_Ioc`, `GenContFract.iUnion_Ioc_genGauss_eq_Ioc`,
  `GenContFract.pairwiseDisjoint_Ioc_genGauss`,
  `GenContFract.preimage_genGaussMap_Iic_inter_Icc`: cylinder partition of `(0, 1]` and exact
  disjoint decomposition of sublevel preimages `(T_N ⁻¹' (-∞, x]) ∩ [0, 1]`.
- `GenContFract.IntFractPair.stream_fr_eq_iterate_gaussMap`,
  `GenContFract.IntFractPair.stream_succ_b_eq_gaussDigit_iterate`,
  `GenContFract.of_partDens_get?_eq_gaussDigit_iterate`, `GenContFract.Irrational.gaussMap`,
  `GenContFract.Irrational.iterate_gaussMap_fract`,
  `GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate`: exact dynamical bridge between
  iterates of `gaussMap`, irrationality preservation, and the continued-fraction expansion
  `GenContFract.of`.

## References

* A. Bakhtawar, C. Carminati, S. Marmi, *Global and local minima of $\alpha$-Brjuno functions*,
  arXiv:2401.17679 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function Set

namespace GenContFract

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The inverse Möbius branch `x ↦ α / (b + x)` associated with scale parameter `α` and digit
shift `b`, extended to `0` at the pole `b + x = 0` via totalized division. -/
def genGaussBranch (α b x : K) : K :=
  α / (b + x)

/-- Definitional unfolding of `GenContFract.genGaussBranch`. -/
theorem genGaussBranch_def (α b x : K) : genGaussBranch α b x = α / (b + x) := by
  rfl

/-- At scale parameter `0`, the inverse Möbius branch `genGaussBranch 0 b x` vanishes. -/
@[simp, grind =]
theorem zero_genGaussBranch (b x : K) : genGaussBranch (0 : K) b x = 0 :=
  zero_div _

/-- Evaluating `genGaussBranch α b` at `0` gives `α / b`. -/
@[simp, grind =]
theorem genGaussBranch_zero_right (α b : K) : genGaussBranch α b 0 = α / b := by
  simp [genGaussBranch]

/-- The classical Gauss inverse branch `x ↦ 1 / (b + x) = (b + x)⁻¹`. -/
def gaussBranch (b x : K) : K :=
  genGaussBranch 1 b x

/-- Definitional unfolding of `GenContFract.gaussBranch`. -/
theorem gaussBranch_def (b x : K) : gaussBranch b x = genGaussBranch 1 b x := by
  rfl

/-- Inverse representation `gaussBranch b x = (b + x)⁻¹`. -/
theorem gaussBranch_eq_inv (b x : K) : gaussBranch b x = (b + x)⁻¹ :=
  one_div _

/-- Evaluating `gaussBranch b` at `0` gives `b⁻¹`. -/
@[simp, grind =]
theorem gaussBranch_zero_right (b : K) : gaussBranch b (0 : K) = b⁻¹ := by
  simp [gaussBranch, one_div]

private lemma div_div_self_cancel_of_commute {α y : K} (hα : α ≠ 0) (hc : Commute α y) :
    α / (α / y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, hc.eq, mul_assoc,
      mul_inv_cancel₀ hα, mul_one]

end DivisionRing

section FloorDivisionRing

variable {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K]

/-- The generalised Gauss map `T_α(x) = Int.fract (α / x)` with scale parameter `α`, sending `0` to
`0` by `α / 0 = 0`. -/
def genGaussMap (α x : K) : K :=
  Int.fract (α / x)

/-- Definitional unfolding of `GenContFract.genGaussMap`. -/
theorem genGaussMap_def (α x : K) : genGaussMap α x = Int.fract (α / x) := by
  rfl

/-- The generalised Gauss map sends `0` to `0`. -/
@[simp, grind =]
theorem genGaussMap_zero (α : K) : genGaussMap α 0 = 0 := by
  simp [genGaussMap]

/-- At scale parameter `0`, the generalised Gauss map vanishes identically. -/
@[simp, grind =]
theorem zero_genGaussMap (x : K) : genGaussMap 0 x = 0 := by
  simp [genGaussMap]

/-- The classical Gauss continued-fraction map `T(x) = Int.fract (1 / x) = Int.fract x⁻¹`, with
`T(0) = 0`. -/
def gaussMap (x : K) : K :=
  genGaussMap 1 x

/-- Definitional unfolding of `GenContFract.gaussMap`. -/
theorem gaussMap_def (x : K) : gaussMap x = genGaussMap 1 x := by
  rfl

/-- Fractional-part representation `gaussMap x = Int.fract x⁻¹`. -/
theorem gaussMap_eq_fract_inv (x : K) : gaussMap x = Int.fract x⁻¹ := by
  simp [gaussMap, genGaussMap, one_div]

/-- The classical Gauss map sends `0` to `0`. -/
@[simp, grind =]
theorem gaussMap_zero : gaussMap (0 : K) = 0 := by
  simp [gaussMap]

/-- The classical Gauss map sends `1` to `0`. -/
@[simp, grind =]
theorem gaussMap_one : gaussMap (1 : K) = 0 := by
  simp [gaussMap, genGaussMap]

/-- The classical Gauss map vanishes at every inverse integer `(n : K)⁻¹`. -/
@[simp, grind =]
theorem gaussMap_inv_intCast (n : ℤ) : gaussMap (n : K)⁻¹ = 0 := by
  simp [gaussMap_eq_fract_inv]

/-- The classical Gauss map vanishes at every inverse natural number `(n : K)⁻¹`. -/
@[simp, grind =]
theorem gaussMap_inv_natCast (n : ℕ) : gaussMap (n : K)⁻¹ = 0 := by
  simp [gaussMap_eq_fract_inv]

/-- The generalised Gauss digit `k_α(x) = ⌊α / x⌋`, equal to `0` at `x = 0`. -/
def genGaussDigit (α x : K) : ℤ :=
  ⌊α / x⌋

/-- Definitional unfolding of `GenContFract.genGaussDigit`. -/
theorem genGaussDigit_def (α x : K) : genGaussDigit α x = ⌊α / x⌋ := by
  rfl

/-- The generalised Gauss digit at `x = 0` is `0`. -/
@[simp, grind =]
theorem genGaussDigit_zero (α : K) : genGaussDigit α 0 = 0 := by
  simp [genGaussDigit]

/-- At scale parameter `0`, the generalised Gauss digit vanishes identically. -/
@[simp, grind =]
theorem zero_genGaussDigit (x : K) : genGaussDigit 0 x = 0 := by
  simp [genGaussDigit]

/-- The classical Gauss continued-fraction digit `a_1(x) = ⌊1 / x⌋ = ⌊x⁻¹⌋`, equal to `0` at
`x = 0`. -/
def gaussDigit (x : K) : ℤ :=
  genGaussDigit 1 x

/-- Definitional unfolding of `GenContFract.gaussDigit`. -/
theorem gaussDigit_def (x : K) : gaussDigit x = genGaussDigit 1 x := by
  rfl

/-- Floor representation `gaussDigit x = ⌊x⁻¹⌋`. -/
theorem gaussDigit_eq_floor_inv (x : K) : gaussDigit x = ⌊x⁻¹⌋ := by
  simp [gaussDigit, genGaussDigit, one_div]

/-- The classical Gauss digit at `x = 0` is `0`. -/
@[simp, grind =]
theorem gaussDigit_zero : gaussDigit (0 : K) = 0 := by
  simp [gaussDigit]

/-- The classical Gauss digit at `x = 1` is `1`. -/
@[simp, grind =]
theorem gaussDigit_one : gaussDigit (1 : K) = 1 := by
  simp [gaussDigit, genGaussDigit]

/-- Unconditional Euclidean division decomposition `α / x = ⌊α / x⌋ + Int.fract (α / x)` into the
generalised Gauss digit and remainder, valid even at `x = 0`. -/
@[simp, grind =]
theorem genGaussDigit_add_genGaussMap (α x : K) :
    (genGaussDigit α x : K) + genGaussMap α x = α / x :=
  Int.floor_add_fract (α / x)

/-- Division decomposition `α / x = genGaussDigit α x + genGaussMap α x`. -/
theorem div_eq_genGaussDigit_add_genGaussMap (α x : K) :
    α / x = (genGaussDigit α x : K) + genGaussMap α x :=
  (genGaussDigit_add_genGaussMap α x).symm

/-- Unconditional decomposition `(gaussDigit x : K) + gaussMap x = x⁻¹`, valid even at `x = 0`. -/
@[simp, grind =]
theorem gaussDigit_add_gaussMap (x : K) :
    (gaussDigit x : K) + gaussMap x = x⁻¹ := by
  simpa only [gaussDigit, gaussMap, one_div] using genGaussDigit_add_genGaussMap (1 : K) x

/-- Reciprocal decomposition `x⁻¹ = gaussDigit x + gaussMap x`. -/
theorem inv_eq_gaussDigit_add_gaussMap (x : K) :
    x⁻¹ = (gaussDigit x : K) + gaussMap x :=
  (gaussDigit_add_gaussMap x).symm

/-- Left-inverse reconstruction over a floor division ring: when `α ≠ 0` commutes with `x`, `x` is
recovered from its digit and remainder via
`genGaussBranch α (genGaussDigit α x) (genGaussMap α x) = x`. -/
theorem genGaussBranch_genGaussDigit_genGaussMap_of_commute {α x : K} (hα : α ≠ 0)
    (hc : Commute α x) :
    genGaussBranch α (genGaussDigit α x : K) (genGaussMap α x) = x := by
  rw [genGaussBranch_def, genGaussDigit_add_genGaussMap, div_div_self_cancel_of_commute hα hc]

/-- Classical left-inverse reconstruction over any floor division ring:
`gaussBranch (gaussDigit x) (gaussMap x) = x`. -/
theorem gaussBranch_gaussDigit_gaussMap (x : K) :
    gaussBranch (gaussDigit x : K) (gaussMap x) = x :=
  genGaussBranch_genGaussDigit_genGaussMap_of_commute one_ne_zero (Commute.one_left x)

/-- Non-vacuity witness over `ℚ`: `gaussMap` attains both zero and nonzero values. -/
theorem exists_gaussMap_eq_zero_and_ne_zero :
    (∃ x : ℚ, gaussMap x = 0) ∧ ∃ x : ℚ, gaussMap x ≠ 0 := by
  refine ⟨⟨1, gaussMap_one⟩, ⟨2 / 3, ?_⟩⟩
  rw [gaussMap_def, genGaussMap_def]
  norm_num

end FloorDivisionRing

section OrderedAddFloorDivisionRing

variable {K : Type*} [DivisionRing K] [LinearOrder K] [IsOrderedAddMonoid K] [FloorRing K]

/-- Every value of `genGaussMap α` is nonnegative. -/
theorem genGaussMap_nonneg (α x : K) : 0 ≤ genGaussMap α x :=
  Int.fract_nonneg _

/-- Every value of `genGaussMap α` is strictly less than `1`. -/
theorem genGaussMap_lt_one (α x : K) : genGaussMap α x < 1 :=
  Int.fract_lt_one _

/-- `genGaussMap α` maps into the half-open unit interval `[0, 1)`. -/
theorem genGaussMap_mem_Ico (α x : K) : genGaussMap α x ∈ Ico (0 : K) 1 :=
  ⟨genGaussMap_nonneg α x, genGaussMap_lt_one α x⟩

/-- `genGaussMap α` maps into the closed unit interval `[0, 1]`. -/
theorem genGaussMap_mem_Icc (α x : K) : genGaussMap α x ∈ Icc (0 : K) 1 :=
  ⟨genGaussMap_nonneg α x, (genGaussMap_lt_one α x).le⟩

/-- Every value of `gaussMap` is nonnegative. -/
theorem gaussMap_nonneg (x : K) : 0 ≤ gaussMap x :=
  genGaussMap_nonneg 1 x

/-- Every value of `gaussMap` is strictly less than `1`. -/
theorem gaussMap_lt_one (x : K) : gaussMap x < 1 :=
  genGaussMap_lt_one 1 x

/-- `gaussMap` maps into `[0, 1)`. -/
theorem gaussMap_mem_Ico (x : K) : gaussMap x ∈ Ico (0 : K) 1 :=
  genGaussMap_mem_Ico 1 x

/-- `gaussMap` maps into `[0, 1]`. -/
theorem gaussMap_mem_Icc (x : K) : gaussMap x ∈ Icc (0 : K) 1 :=
  genGaussMap_mem_Icc 1 x

/-- For `x ≥ 1`, the sublevel preimage `genGaussMap α ⁻¹' Iic x` is the whole space. -/
theorem preimage_genGaussMap_Iic_of_one_le {α x : K} (hx : 1 ≤ x) :
    genGaussMap α ⁻¹' Iic x = univ :=
  eq_univ_of_forall fun y ↦ (genGaussMap_lt_one α y).le.trans hx

/-- For `x ≥ 1`, intersecting `genGaussMap α ⁻¹' Iic x` with `[0, 1]` yields `[0, 1]`. -/
theorem preimage_genGaussMap_Iic_inter_Icc_of_one_le {α x : K} (hx : 1 ≤ x) :
    (genGaussMap α ⁻¹' Iic x) ∩ Icc 0 1 = Icc 0 1 := by
  rw [preimage_genGaussMap_Iic_of_one_le hx, univ_inter]

/-- For `x < 0`, the sublevel preimage `genGaussMap α ⁻¹' Iic x` is empty. -/
theorem preimage_genGaussMap_Iic_of_neg {α x : K} (hx : x < 0) :
    genGaussMap α ⁻¹' Iic x = ∅ :=
  eq_empty_of_forall_notMem fun y hy ↦ (genGaussMap_nonneg α y).not_gt (lt_of_le_of_lt hy hx)

/-- For `x < 0`, intersecting `genGaussMap α ⁻¹' Iic x` with `[0, 1]` is empty. -/
theorem preimage_genGaussMap_Iic_inter_Icc_of_neg {α x : K} (hx : x < 0) :
    (genGaussMap α ⁻¹' Iic x) ∩ Icc 0 1 = ∅ := by
  rw [preimage_genGaussMap_Iic_of_neg hx, empty_inter]

/-- Right-inverse law for `genGaussMap` along the `k`-th Möbius branch over an ordered floor
division ring: when `α ≠ 0` commutes with `x` and `x ∈ [0, 1)`,
`genGaussMap α (genGaussBranch α k x) = x`. -/
theorem genGaussMap_genGaussBranch_of_commute {α x : K} (hα : α ≠ 0) (k : ℤ) (hc : Commute α x)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    genGaussMap α (genGaussBranch α (k : K) x) = x := by
  rw [genGaussMap_def, genGaussBranch_def,
    div_div_self_cancel_of_commute hα (Commute.intCast_right.add_right hc), Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨hx0, hx1⟩

/-- Digit extraction along the `k`-th Möbius branch over an ordered floor division ring: when
`α ≠ 0` commutes with `x` and `x ∈ [0, 1)`, `genGaussDigit α (genGaussBranch α k x) = k`. -/
theorem genGaussDigit_genGaussBranch_of_commute {α x : K} (hα : α ≠ 0) (k : ℤ) (hc : Commute α x)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    genGaussDigit α (genGaussBranch α (k : K) x) = k := by
  rw [genGaussDigit_def, genGaussBranch_def,
    div_div_self_cancel_of_commute hα (Commute.intCast_right.add_right hc), Int.floor_intCast_add,
    Int.floor_eq_zero_iff.mpr ⟨hx0, hx1⟩, add_zero]

/-- At the right endpoint `x = 1`, `genGaussMap α (genGaussBranch α k 1) = 0` for any `α ≠ 0` in an
ordered floor division ring. -/
theorem genGaussMap_genGaussBranch_one {α : K} (hα : α ≠ 0) (k : ℤ) :
    genGaussMap α (genGaussBranch α (k : K) 1) = 0 := by
  rw [genGaussMap_def, genGaussBranch_def,
    div_div_self_cancel_of_commute hα (Commute.intCast_right.add_right (Commute.one_right α)),
    Int.fract_add_one, Int.fract_intCast]

/-- At the right endpoint `x = 1`, the digit jumps to `k + 1`:
`genGaussDigit α (genGaussBranch α k 1) = k + 1` for any `α ≠ 0` in an ordered floor division
ring. -/
theorem genGaussDigit_genGaussBranch_one {α : K} (hα : α ≠ 0) (k : ℤ) :
    genGaussDigit α (genGaussBranch α (k : K) 1) = k + 1 := by
  rw [genGaussDigit_def, genGaussBranch_def,
    div_div_self_cancel_of_commute hα (Commute.intCast_right.add_right (Commute.one_right α)),
    Int.floor_add_one, Int.floor_intCast]

/-- Classical specialization over an ordered floor division ring:
`gaussMap (gaussBranch k x) = x` for `x ∈ [0, 1)`. -/
theorem gaussMap_gaussBranch (k : ℤ) {x : K} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    gaussMap (gaussBranch (k : K) x) = x :=
  genGaussMap_genGaussBranch_of_commute one_ne_zero k (Commute.one_left x) hx0 hx1

/-- Classical specialization over an ordered floor division ring:
`gaussDigit (gaussBranch k x) = k` for `x ∈ [0, 1)`. -/
theorem gaussDigit_gaussBranch (k : ℤ) {x : K} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    gaussDigit (gaussBranch (k : K) x) = k :=
  genGaussDigit_genGaussBranch_of_commute one_ne_zero k (Commute.one_left x) hx0 hx1

end OrderedAddFloorDivisionRing

section FieldReconstruction

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- Left-inverse reconstruction law over a floor field: for `α ≠ 0`, every `x : K` is recovered
from its digit and remainder via `genGaussBranch α (genGaussDigit α x) (genGaussMap α x) = x`. -/
theorem genGaussBranch_genGaussDigit_genGaussMap {α : K} (hα : α ≠ 0) (x : K) :
    genGaussBranch α (genGaussDigit α x : K) (genGaussMap α x) = x :=
  genGaussBranch_genGaussDigit_genGaussMap_of_commute hα (Commute.all α x)

end FieldReconstruction

section FieldFloor

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedAddMonoid K] [FloorRing K]

/-- Right-inverse law for `genGaussMap` along the `k`-th Möbius branch on `[0, 1)`: whenever
`α ≠ 0` and `x ∈ [0, 1)`, `genGaussMap α (genGaussBranch α k x) = x`. -/
theorem genGaussMap_genGaussBranch {α x : K} (hα : α ≠ 0) (k : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    genGaussMap α (genGaussBranch α (k : K) x) = x :=
  genGaussMap_genGaussBranch_of_commute hα k (Commute.all α x) hx0 hx1

/-- Digit extraction along the `k`-th Möbius branch on `[0, 1)`: whenever `α ≠ 0` and `x ∈ [0, 1)`,
`genGaussDigit α (genGaussBranch α k x) = k`. -/
theorem genGaussDigit_genGaussBranch {α x : K} (hα : α ≠ 0) (k : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    genGaussDigit α (genGaussBranch α (k : K) x) = k :=
  genGaussDigit_genGaussBranch_of_commute hα k (Commute.all α x) hx0 hx1

end FieldFloor

section StrictOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For `0 < α` and `0 < b`, the Möbius branch `genGaussBranch α b` is strictly antitone on
`[0, ∞)`. -/
theorem strictAntiOn_genGaussBranch_Ici {α b : K} (hα : 0 < α) (hb : 0 < b) :
    StrictAntiOn (genGaussBranch α b) (Ici 0) := by
  intro x hx y _ hxy
  rw [genGaussBranch_def, genGaussBranch_def]
  have hbx : 0 < b + x := add_pos_of_pos_of_nonneg hb hx
  exact div_lt_div_of_pos_left hα hbx (by linarith)

/-- For `0 < α` and `0 < b`, `genGaussBranch α b` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_genGaussBranch {α b : K} (hα : 0 < α) (hb : 0 < b) :
    StrictAntiOn (genGaussBranch α b) (Icc 0 1) :=
  (strictAntiOn_genGaussBranch_Ici hα hb).mono fun _ hx ↦ hx.1

/-- For `0 < α`, `0 < b`, and `x ∈ [0, 1]`, `genGaussBranch α b x` lies in
`[α / (b + 1), α / b]`. -/
theorem genGaussBranch_mem_Icc {α b x : K} (hα : 0 < α) (hb : 0 < b) (hx : x ∈ Icc (0 : K) 1) :
    genGaussBranch α b x ∈ Icc (α / (b + 1)) (α / b) := by
  have hbx : 0 < b + x := add_pos_of_pos_of_nonneg hb hx.1
  refine ⟨?_, ?_⟩
  · rw [genGaussBranch_def]
    exact div_le_div_of_nonneg_left hα.le hbx (by linarith [hx.2])
  · rw [genGaussBranch_def]
    exact div_le_div_of_nonneg_left hα.le hb (le_add_of_nonneg_right hx.1)

/-- When `0 < α ≤ b` and `x ∈ [0, 1]`, `genGaussBranch α b x` maps `[0, 1]` into `[0, 1]`. -/
theorem genGaussBranch_mem_unit_Icc {α b x : K} (hα : 0 < α) (hαb : α ≤ b)
    (hx : x ∈ Icc (0 : K) 1) : genGaussBranch α b x ∈ Icc (0 : K) 1 := by
  have hb : 0 < b := hα.trans_le hαb
  have hmem := genGaussBranch_mem_Icc hα hb hx
  refine ⟨le_trans (by positivity) hmem.1, hmem.2.trans ?_⟩
  exact (div_le_one hb).mpr hαb

/-- Over any strict ordered field, the image of `[0, 1]` under `genGaussBranch α b` (`0 < α`,
`0 < b`) is `[α / (b + 1), α / b]`, witnessed algebraically by the inverse `y ↦ α / y - b`. -/
theorem image_genGaussBranch_Icc {α b : K} (hα : 0 < α) (hb : 0 < b) :
    genGaussBranch α b '' Icc 0 1 = Icc (α / (b + 1)) (α / b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact genGaussBranch_mem_Icc hα hb hx
  · rintro ⟨hy1, hy2⟩
    have hb1 : 0 < b + 1 := by linarith
    have hypos : 0 < y := lt_of_lt_of_le (div_pos hα hb1) hy1
    refine ⟨α / y - b, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, le_div_iff₀ hypos]
      exact (le_div_iff₀ hb).mp hy2 |>.trans_eq' (mul_comm _ _)
    · rw [sub_le_iff_le_add', div_le_iff₀ hypos]
      have h1 := (div_le_iff₀ hb1).mp hy1
      linarith
    · rw [genGaussBranch_def, add_sub_cancel]
      have hy0 : y ≠ 0 := hypos.ne'
      field_simp

/-- Over any strict ordered field, the image of `(0, 1)` under `genGaussBranch α b` (`0 < α`,
`0 < b`) is `(α / (b + 1), α / b)`. -/
theorem image_genGaussBranch_Ioo {α b : K} (hα : 0 < α) (hb : 0 < b) :
    genGaussBranch α b '' Ioo 0 1 = Ioo (α / (b + 1)) (α / b) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hbx : 0 < b + x := by linarith
    refine ⟨?_, ?_⟩
    · rw [genGaussBranch_def]
      exact div_lt_div_of_pos_left hα hbx (by linarith)
    · rw [genGaussBranch_def]
      exact div_lt_div_of_pos_left hα hb (by linarith)
  · rintro ⟨hy1, hy2⟩
    have hb1 : 0 < b + 1 := by linarith
    have hypos : 0 < y := lt_trans (div_pos hα hb1) hy1
    refine ⟨α / y - b, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_pos, lt_div_iff₀ hypos]
      have h2 := (lt_div_iff₀ hb).mp hy2
      linarith
    · rw [sub_lt_iff_lt_add', div_lt_iff₀ hypos]
      have h1 := (div_lt_iff₀ hb1).mp hy1
      linarith
    · rw [genGaussBranch_def, add_sub_cancel]
      have hy0 : y ≠ 0 := hypos.ne'
      field_simp

end StrictOrderedField

section CylinderPartition

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Positive-parameter specialization of `genGaussMap_genGaussBranch` for `0 < α` and
`x ∈ [0, 1)`. -/
theorem genGaussMap_genGaussBranch_of_pos {α x : K} (hα : 0 < α) (k : ℤ) (hx : x ∈ Ico (0 : K) 1) :
    genGaussMap α (genGaussBranch α (k : K) x) = x :=
  genGaussMap_genGaussBranch hα.ne' k hx.1 hx.2

/-- Positive-parameter specialization of `genGaussDigit_genGaussBranch` for `0 < α` and
`x ∈ [0, 1)`. -/
theorem genGaussDigit_genGaussBranch_of_pos {α x : K} (hα : 0 < α) (k : ℤ)
    (hx : x ∈ Ico (0 : K) 1) : genGaussDigit α (genGaussBranch α (k : K) x) = k :=
  genGaussDigit_genGaussBranch hα.ne' k hx.1 hx.2

/-- Fundamental digit cylinder characterization: for any `α : K`, `0 < y`, and an integer `k ≥ 1`,
`genGaussDigit α y = k` if and only if `y ∈ (α / (k + 1), α / k]`. -/
theorem genGaussDigit_eq_iff_mem_Ioc {α y : K} (hy : 0 < y) {k : ℤ} (hk : 1 ≤ k) :
    genGaussDigit α y = k ↔ y ∈ Ioc (α / ((k : K) + 1)) (α / (k : K)) := by
  have hk0 : (0 : K) < k := by
    have : (1 : K) ≤ k := by exact_mod_cast hk
    linarith
  have hk1 : (0 : K) < (k : K) + 1 := by linarith
  rw [genGaussDigit_def, Int.floor_eq_iff, mem_Ioc, le_div_iff₀ hy, div_lt_iff₀ hy,
    div_lt_iff₀ hk1, le_div_iff₀ hk0, mul_comm ((k : K) + 1) y, mul_comm (k : K) y, and_comm]

/-- On the half-open cylinder `(α / (k + 1), α / k]`, `genGaussMap α y = α / y - k`. -/
theorem genGaussMap_eq_sub_on_Ioc {α y : K} (hα : 0 < α) {k : ℤ} (hk : 1 ≤ k)
    (hy : y ∈ Ioc (α / ((k : K) + 1)) (α / (k : K))) :
    genGaussMap α y = α / y - (k : K) := by
  have hk1 : (0 : K) < (k : K) + 1 := by
    have : (1 : K) ≤ k := by exact_mod_cast hk
    linarith
  have hypos : 0 < y := lt_trans (div_pos hα hk1) hy.1
  have hdig : genGaussDigit α y = k := (genGaussDigit_eq_iff_mem_Ioc hypos hk).mpr hy
  rw [genGaussMap_def, Int.fract, ← genGaussDigit_def, hdig]

/-- On the open cylinder `(α / (k + 1), α / k)`, `genGaussDigit α y = k` and
`genGaussMap α y = α / y - k`. -/
theorem genGaussMap_eq_on_Ioo {α y : K} (hα : 0 < α) {k : ℤ} (hk : 1 ≤ k)
    (hy : y ∈ Ioo (α / ((k : K) + 1)) (α / (k : K))) :
    genGaussDigit α y = k ∧ genGaussMap α y = α / y - (k : K) := by
  have hyIoc : y ∈ Ioc (α / ((k : K) + 1)) (α / (k : K)) := ⟨hy.1, hy.2.le⟩
  have hk1 : (0 : K) < (k : K) + 1 := by
    have : (1 : K) ≤ k := by exact_mod_cast hk
    linarith
  have hypos : 0 < y := lt_trans (div_pos hα hk1) hy.1
  exact ⟨(genGaussDigit_eq_iff_mem_Ioc hypos hk).mpr hyIoc,
    genGaussMap_eq_sub_on_Ioc hα hk hyIoc⟩

/-- For `y ∈ (0, 1]` and `N : ℕ`, `(N : ℤ) ≤ genGaussDigit (N : K) y`. -/
theorem natCast_le_genGaussDigit (N : ℕ) {y : K} (hy : y ∈ Ioc (0 : K) 1) :
    (N : ℤ) ≤ genGaussDigit (N : K) y := by
  rw [genGaussDigit_def, Int.le_floor, Int.cast_natCast, le_div_iff₀ hy.1]
  calc
    (N : K) * y ≤ (N : K) * 1 := by gcongr; exact hy.2
    _ = (N : K) := mul_one _

/-- For `N ≥ 1`, the countable family of half-open digit cylinders
`(N / (N + j + 1), N / (N + j)]` (`j : ℕ`) partitions `(0, 1]`: their union equals `(0, 1]`. -/
theorem iUnion_Ioc_genGauss_eq_Ioc {N : ℕ} (hN : 1 ≤ N) :
    (⋃ j : ℕ, Ioc ((N : K) / ((N : K) + j + 1)) ((N : K) / ((N : K) + j))) = Ioc 0 1 := by
  have hNpos : (0 : K) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  ext y
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    have hden : (0 : K) < (N : K) + j + 1 := by positivity
    have hden' : (0 : K) < (N : K) + j := by positivity
    refine ⟨lt_trans (div_pos hNpos hden) hj1, hj2.trans ?_⟩
    rw [div_le_one hden']
    linarith [Nat.cast_nonneg (α := K) j]
  · rintro ⟨hy0, hy1⟩
    set k := genGaussDigit (N : K) y
    have hkN : (N : ℤ) ≤ k := natCast_le_genGaussDigit N ⟨hy0, hy1⟩
    have hk1 : 1 ≤ k := le_trans (by exact_mod_cast hN) hkN
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (N : ℤ) + j := ⟨(k - N).toNat, by omega⟩
    refine ⟨j, ?_⟩
    have hmem := (genGaussDigit_eq_iff_mem_Ioc hy0 hk1).mp rfl
    rwa [hj, Int.cast_add, Int.cast_natCast, Int.cast_natCast] at hmem

/-- The digit cylinders `(N / (N + j + 1), N / (N + j)]` (`j : ℕ`) are pairwise disjoint. -/
theorem pairwiseDisjoint_Ioc_genGauss (N : ℕ) :
    Pairwise (Disjoint on fun j : ℕ ↦
      Ioc ((N : K) / ((N : K) + j + 1)) ((N : K) / ((N : K) + j))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_iff]
  rintro y ⟨⟨hyi, _⟩, ⟨_, hyj⟩⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · simp at hyi hyj
    linarith
  · have hNpos : (0 : K) < N := by positivity
    have hij' : (i : K) + 1 ≤ (j : K) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdi : (0 : K) < (N : K) + i + 1 := by positivity
    have hle : (N : K) / ((N : K) + j) ≤ (N : K) / ((N : K) + i + 1) :=
      div_le_div_of_nonneg_left hNpos.le hdi (by linarith)
    linarith

/-- Sublevel set of `genGaussMap (N : K)` on the `j`-th digit cylinder (`1 ≤ N`, `x ∈ [0, 1)`):
`{y ∈ (N / (N + j + 1), N / (N + j)] | genGaussMap N y ≤ x}` equals the closed interval
`[N / (N + j + x), N / (N + j)]`. -/
theorem sep_Ioc_genGaussMap_le {N : ℕ} (hN : 1 ≤ N) {x : K} (hx0 : 0 ≤ x) (hx1 : x < 1) (j : ℕ) :
    {y : K | y ∈ Ioc ((N : K) / ((N : K) + j + 1)) ((N : K) / ((N : K) + j)) ∧
      genGaussMap (N : K) y ≤ x} =
      Icc ((N : K) / ((N : K) + j + x)) ((N : K) / ((N : K) + j)) := by
  have hNpos : (0 : K) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hdjx : (0 : K) < (N : K) + j + x := by positivity
  have hdj1 : (0 : K) < (N : K) + j + 1 := by positivity
  set k : ℤ := (N : ℤ) + j
  have hk1 : 1 ≤ k := by omega
  have hk_cast : (k : K) = (N : K) + j := by simp [k]
  ext y
  simp only [mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hy1, hy2⟩, hyx⟩
    have hyIoc : y ∈ Ioc ((N : K) / ((k : K) + 1)) ((N : K) / (k : K)) := by
      rw [hk_cast]
      exact ⟨hy1, hy2⟩
    rw [genGaussMap_eq_sub_on_Ioc hNpos hk1 hyIoc, hk_cast] at hyx
    have hypos : 0 < y := lt_trans (div_pos hNpos hdj1) hy1
    refine ⟨?_, hy2⟩
    rw [div_le_iff₀ hdjx]
    have hdiv : (N : K) / y ≤ (N : K) + j + x := by linarith
    have hmul := (div_le_iff₀ hypos).mp hdiv
    linarith
  · rintro ⟨hy1, hy2⟩
    have hstrict : (N : K) / ((N : K) + j + 1) < (N : K) / ((N : K) + j + x) :=
      div_lt_div_of_pos_left hNpos hdjx (by linarith)
    have hy1' : (N : K) / ((N : K) + j + 1) < y := lt_of_lt_of_le hstrict hy1
    refine ⟨⟨hy1', hy2⟩, ?_⟩
    have hyIoc : y ∈ Ioc ((N : K) / ((k : K) + 1)) ((N : K) / (k : K)) := by
      rw [hk_cast]
      exact ⟨hy1', hy2⟩
    rw [genGaussMap_eq_sub_on_Ioc hNpos hk1 hyIoc, hk_cast]
    have hypos : 0 < y := lt_trans (div_pos hNpos hdj1) hy1'
    have hmul := (div_le_iff₀ hdjx).mp hy1
    have hdiv : (N : K) / y ≤ (N : K) + j + x :=
      (div_le_iff₀ hypos).mpr (by linarith)
    linarith

/-- Exact sublevel preimage decomposition: for `1 ≤ N` and `x ∈ [0, 1)`, the preimage
`(genGaussMap N ⁻¹' Iic x) ∩ [0, 1]` decomposes into `{0}` together with the countable union of
closed intervals `[N / (N + j + x), N / (N + j)]`. -/
theorem preimage_genGaussMap_Iic_inter_Icc {N : ℕ} (hN : 1 ≤ N) {x : K} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    (genGaussMap (N : K) ⁻¹' Iic x) ∩ Icc 0 1 =
      {0} ∪ ⋃ j : ℕ, Icc ((N : K) / ((N : K) + j + x)) ((N : K) / ((N : K) + j)) := by
  have hIcc : Icc (0 : K) 1 = {0} ∪ Ioc (0 : K) 1 := by
    ext y
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ h0.eq_or_lt.imp Eq.symm (fun hpos ↦ ⟨hpos, h1⟩),
      by rintro (rfl | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩⟩
  rw [hIcc, inter_union_distrib_left, ← iUnion_Ioc_genGauss_eq_Ioc hN, inter_iUnion]
  congr 1
  · ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨by simpa [hy] using hx0, hy⟩⟩
  · refine iUnion_congr fun j ↦ ?_
    rw [inter_comm]
    exact sep_Ioc_genGaussMap_le hN hx0 hx1 j

/-- For `1 ≤ N` and `x ∈ [0, 1)`, the sublevel intervals `[N / (N + j + x), N / (N + j)]` are
pairwise disjoint. -/
theorem pairwiseDisjoint_Icc_genGauss_sublevel {N : ℕ} (hN : 1 ≤ N) {x : K} (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    Pairwise (Disjoint on fun j : ℕ ↦
      Icc ((N : K) / ((N : K) + j + x)) ((N : K) / ((N : K) + j))) := by
  have hNpos : (0 : K) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  refine (pairwiseDisjoint_Ioc_genGauss (K := K) N).mono fun i j hd ↦ hd.mono ?_ ?_
  · intro y hy
    have hdx : (0 : K) < (N : K) + i + x := by positivity
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_left hNpos hdx (by linarith)) hy.1, hy.2⟩
  · intro y hy
    have hdx : (0 : K) < (N : K) + j + x := by positivity
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_left hNpos hdx (by linarith)) hy.1, hy.2⟩

/-- For `1 ≤ N` and `0 ≤ x`, `0` never belongs to any sublevel interval
`[N / (N + j + x), N / (N + j)]`. -/
theorem zero_notMem_Icc_genGauss_sublevel {N : ℕ} (hN : 1 ≤ N) {x : K} (hx0 : 0 ≤ x) (j : ℕ) :
    (0 : K) ∉ Icc ((N : K) / ((N : K) + j + x)) ((N : K) / ((N : K) + j)) := by
  have hNpos : (0 : K) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hdx : (0 : K) < (N : K) + j + x := by positivity
  intro h0
  exact (div_pos hNpos hdx).not_ge h0.1

end CylinderPartition

section ContFractBridge

section DivisionRingBridge

variable {K : Type*} [DivisionRing K] [LinearOrder K] [FloorRing K]

/-- Dynamical bridge for fractional parts: whenever `IntFractPair.stream v n = some p`, the
fractional component `p.fr` equals the `n`-th iterate of `gaussMap` at `Int.fract v`. -/
theorem IntFractPair.stream_fr_eq_iterate_gaussMap {v : K} {n : ℕ} {p : IntFractPair K}
    (h : IntFractPair.stream v n = some p) :
    p.fr = gaussMap^[n] (Int.fract v) := by
  induction n generalizing p with
  | zero =>
    rw [IntFractPair.stream_zero, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    obtain ⟨q, hq, _, rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp h
    rw [Function.iterate_succ_apply', ← ih hq, gaussMap_eq_fract_inv]
    rfl

/-- Dynamical bridge for integer parts: whenever `IntFractPair.stream v (n + 1) = some p`, the
integer component `p.b` equals `gaussDigit` evaluated at `gaussMap^[n] (Int.fract v)`. -/
theorem IntFractPair.stream_succ_b_eq_gaussDigit_iterate {v : K} {n : ℕ} {p : IntFractPair K}
    (h : IntFractPair.stream v (n + 1) = some p) :
    p.b = gaussDigit (gaussMap^[n] (Int.fract v)) := by
  obtain ⟨q, hq, _, rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp h
  rw [← IntFractPair.stream_fr_eq_iterate_gaussMap hq, gaussDigit_eq_floor_inv]
  rfl

/-- Before termination at index `n`, the `n`-th partial denominator of `GenContFract.of v` is the
iterated Gauss digit `gaussDigit (gaussMap^[n] (Int.fract v))`. -/
theorem of_partDens_get?_eq_gaussDigit_iterate {v : K} {n : ℕ}
    (h : ¬ (GenContFract.of v).TerminatedAt n) :
    (GenContFract.of v).partDens.get? n =
      some ((gaussDigit (gaussMap^[n] (Int.fract v)) : ℤ) : K) := by
  rw [of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none] at h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  have hs := get?_of_eq_some_of_succ_get?_intFractPair_stream hp
  rw [partDen_eq_s_b hs, IntFractPair.stream_succ_b_eq_gaussDigit_iterate hp]

end DivisionRingBridge

section IrrationalBridge

/-- The classical Gauss map preserves irrationality on `ℝ`. -/
theorem Irrational.gaussMap {x : ℝ} (hx : Irrational x) : Irrational (GenContFract.gaussMap x) := by
  rw [gaussMap_eq_fract_inv, Int.fract]
  exact hx.inv.sub_intCast ⌊x⁻¹⌋

/-- For irrational `v : ℝ`, every Gauss-map iterate `gaussMap^[n] (Int.fract v)` is irrational. -/
theorem Irrational.iterate_gaussMap_fract {v : ℝ} (hv : Irrational v) (n : ℕ) :
    Irrational (GenContFract.gaussMap^[n] (Int.fract v)) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Int.fract]
    exact hv.sub_intCast ⌊v⌋
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Irrational.gaussMap ih

/-- For irrational `v : ℝ`, no iterate `gaussMap^[n] (Int.fract v)` ever vanishes. -/
theorem Irrational.iterate_gaussMap_fract_ne_zero {v : ℝ} (hv : Irrational v) (n : ℕ) :
    GenContFract.gaussMap^[n] (Int.fract v) ≠ 0 :=
  (Irrational.iterate_gaussMap_fract hv n).ne_zero

/-- For irrational `v : ℝ` and every `n : ℕ`, the `n`-th partial denominator of
`GenContFract.of v` equals `gaussDigit (gaussMap^[n] (Int.fract v))`. -/
theorem Irrational.of_partDens_get?_eq_gaussDigit_iterate {v : ℝ} (hv : Irrational v) (n : ℕ) :
    (GenContFract.of v).partDens.get? n =
      some (gaussDigit (GenContFract.gaussMap^[n] (Int.fract v)) : ℝ) :=
  GenContFract.of_partDens_get?_eq_gaussDigit_iterate (hv.not_of_terminatedAt n)

end IrrationalBridge

end ContFractBridge

end GenContFract
