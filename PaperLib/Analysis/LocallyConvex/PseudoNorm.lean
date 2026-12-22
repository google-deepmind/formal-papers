module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Real.Sqrt

/-!
# Pseudo-Norms on Vector Spaces over Normed Fields

This module defines real-valued pseudo-norms (`PseudoNorm`) on vector spaces over a normed field
`𝕜` (in the sense of Schaefer–Wolff, *Topological Vector Spaces*, Chapter I, also called
F-norms), develops their basic triangle, symmetry, and unit-ball scalar-contraction API, and
constructs standard examples:

1. **Core structure and API** (`PseudoNorm`): a function `p : X → ℝ` satisfying nonnegativity,
   definiteness `p x = 0 ↔ x = 0`, balanced contraction `‖c‖ ≤ 1 → p (c • x) ≤ p x`, and
   subadditivity `p (x + y) ≤ p x + p y`.
2. **Standard constructions**:
   - `PseudoNorm.ofNorm`: the canonical pseudo-norm induced by a normed vector space structure.
   - `PseudoNorm.sqrt`: concavity transformation `x ↦ √(p x)`, turning any pseudo-norm (and in
     particular any norm) into a non-homogeneous pseudo-norm.
   - `PseudoNorm.divOneAdd`: bounded Fréchet transformation `x ↦ p x / (1 + p x)`.

## Main declarations

- `PseudoNorm`, `PseudoNorm.instFunLike`, `PseudoNorm.coe_mk`, `PseudoNorm.toFun_eq_coe`,
  `PseudoNorm.ext`, `PseudoNorm.nonneg`, `PseudoNorm.eq_zero_iff`, `PseudoNorm.map_zero`,
  `PseudoNorm.pos_of_ne_zero`, `PseudoNorm.smul_le`, `PseudoNorm.map_neg`,
  `PseudoNorm.add_le`, `PseudoNorm.sub_le_add`, `PseudoNorm.abs_sub_le`.
- `PseudoNorm.ofNorm`, `PseudoNorm.ofNorm_apply`, `PseudoNorm.sqrt`, `PseudoNorm.sqrt_apply`,
  `PseudoNorm.divOneAdd`, `PseudoNorm.divOneAdd_apply`, `PseudoNorm.divOneAdd_lt_one`.

## References

* Bivas Dinda, Santanu Kumar Ghosh, T. K. Samanta, *Relations on continuities and boundedness in
  intuitionistic fuzzy pseudo normed linear spaces*, arXiv:2102.06519 (2021) (source licensed
  under CC BY 4.0).
-/

public section

/-- A real-valued pseudo-norm (definite F-seminorm) on a vector space `X` over a normed field `𝕜`:
nonnegative, definite (`p x = 0 ↔ x = 0`), non-expansive under scalars in the closed unit disk
`‖c‖ ≤ 1`, and subadditive. -/
@[ext]
structure PseudoNorm (𝕜 : Type*) (X : Type*) [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The underlying real-valued function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Nonnegativity: `0 ≤ toFun x` for every `x : X`. -/
  nonneg' : ∀ x : X, 0 ≤ toFun x
  /-- Definiteness: `toFun x = 0 ↔ x = 0`. -/
  eq_zero_iff' : ∀ x : X, toFun x = 0 ↔ x = 0
  /-- Balanced contraction: `‖c‖ ≤ 1 → toFun (c • x) ≤ toFun x`. -/
  smul_le' : ∀ (c : 𝕜) (x : X), ‖c‖ ≤ 1 → toFun (c • x) ≤ toFun x
  /-- Triangle inequality: `toFun (x + y) ≤ toFun x + toFun y`. -/
  add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y

namespace PseudoNorm

section Basic

variable {𝕜 : Type*} {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Coercion of a `PseudoNorm` to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (PseudoNorm 𝕜 X) X ℝ where
  coe := PseudoNorm.toFun
  coe_injective p q h := by cases p; cases q; congr

@[simp]
lemma coe_mk (f : X → ℝ) (h₁ : ∀ x, 0 ≤ f x) (h₂ : ∀ x, f x = 0 ↔ x = 0)
    (h₃ : ∀ (c : 𝕜) (x : X), ‖c‖ ≤ 1 → f (c • x) ≤ f x)
    (h₄ : ∀ x y, f (x + y) ≤ f x + f y) :
    ⇑(mk f h₁ h₂ h₃ h₄) = f := rfl

@[simp]
lemma toFun_eq_coe (p : PseudoNorm 𝕜 X) : p.toFun = (p : X → ℝ) := rfl

/-- A pseudo-norm takes nonnegative values everywhere. -/
lemma nonneg (p : PseudoNorm 𝕜 X) (x : X) : 0 ≤ p x := p.nonneg' x

/-- A pseudo-norm vanishes at `x` if and only if `x = 0`. -/
@[simp, grind =]
lemma eq_zero_iff (p : PseudoNorm 𝕜 X) (x : X) : p x = 0 ↔ x = 0 := p.eq_zero_iff' x

/-- A pseudo-norm vanishes at `0`. -/
@[simp, grind =]
lemma map_zero (p : PseudoNorm 𝕜 X) : p 0 = 0 := (p.eq_zero_iff 0).mpr rfl

/-- A pseudo-norm is strictly positive on every nonzero vector. -/
lemma pos_of_ne_zero (p : PseudoNorm 𝕜 X) {x : X} (hx : x ≠ 0) : 0 < p x :=
  lt_of_le_of_ne (p.nonneg x) (Ne.symm ((p.eq_zero_iff x).not.mpr hx))

/-- Scalar multiplication by `c` with `‖c‖ ≤ 1` does not increase a pseudo-norm. -/
lemma smul_le (p : PseudoNorm 𝕜 X) {c : 𝕜} (hc : ‖c‖ ≤ 1) (x : X) : p (c • x) ≤ p x :=
  p.smul_le' c x hc

/-- Every pseudo-norm is symmetric under negation: `p (-x) = p x`. -/
@[simp, grind =]
lemma map_neg (p : PseudoNorm 𝕜 X) (x : X) : p (-x) = p x := by
  have h1 : p (-x) ≤ p x := by
    simpa [neg_one_smul] using p.smul_le (c := (-1 : 𝕜)) (by simp) x
  have h2 : p x ≤ p (-x) := by
    simpa [neg_one_smul] using p.smul_le (c := (-1 : 𝕜)) (by simp) (-x)
  exact le_antisymm h1 h2

/-- Subadditivity (triangle inequality) of a pseudo-norm. -/
lemma add_le (p : PseudoNorm 𝕜 X) (x y : X) : p (x + y) ≤ p x + p y := p.add_le' x y

/-- Triangle inequality for differences: `p (x - y) ≤ p x + p y`. -/
lemma sub_le_add (p : PseudoNorm 𝕜 X) (x y : X) : p (x - y) ≤ p x + p y := by
  rw [sub_eq_add_neg]
  exact (p.add_le x (-y)).trans_eq (by rw [p.map_neg])

/-- Reverse triangle inequality for a pseudo-norm: `|p x - p y| ≤ p (x - y)`. -/
lemma abs_sub_le (p : PseudoNorm 𝕜 X) (x y : X) : |p x - p y| ≤ p (x - y) := by
  rw [abs_le]
  constructor
  · have h : p y ≤ p (x - y) + p x := by
      have hy : y = x + -(x - y) := by abel
      calc
        p y = p (x + -(x - y)) := congrArg p hy
        _ ≤ p x + p (-(x - y)) := p.add_le x (-(x - y))
        _ = p (x - y) + p x := by rw [p.map_neg, add_comm]
    linarith
  · have h : p x ≤ p (x - y) + p y := by
      have hx : x = (x - y) + y := by abel
      calc
        p x = p ((x - y) + y) := congrArg p hx
        _ ≤ p (x - y) + p y := p.add_le (x - y) y
    linarith

end Basic

section Constructions

/-- The canonical pseudo-norm induced by a normed space structure `‖·‖`. -/
def ofNorm (𝕜 : Type*) (X : Type*) [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    PseudoNorm 𝕜 X where
  toFun x := ‖x‖
  nonneg' := norm_nonneg
  eq_zero_iff' _ := norm_eq_zero
  smul_le' c x hc := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg x) hc
  add_le' := norm_add_le

@[simp]
lemma ofNorm_apply (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) :
    ofNorm 𝕜 X x = ‖x‖ := by rfl

variable {𝕜 : Type*} {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Concavity transformation `x ↦ √(p x)` of a pseudo-norm `p`. -/
noncomputable def sqrt (p : PseudoNorm 𝕜 X) : PseudoNorm 𝕜 X where
  toFun x := Real.sqrt (p x)
  nonneg' x := Real.sqrt_nonneg (p x)
  eq_zero_iff' x := by
    rw [Real.sqrt_eq_zero (p.nonneg x), p.eq_zero_iff]
  smul_le' c x hc := Real.sqrt_le_sqrt (p.smul_le hc x)
  add_le' x y :=
    (Real.sqrt_le_sqrt (p.add_le x y)).trans (Real.sqrt_add_le_add_sqrt (p x) (p y))

@[simp]
lemma sqrt_apply (p : PseudoNorm 𝕜 X) (x : X) : p.sqrt x = Real.sqrt (p x) := by rfl

/-- Bounded Fréchet transformation `x ↦ p x / (1 + p x)` of a pseudo-norm `p`. -/
noncomputable def divOneAdd (p : PseudoNorm 𝕜 X) : PseudoNorm 𝕜 X where
  toFun x := p x / (1 + p x)
  nonneg' x := div_nonneg (p.nonneg x) (by linarith [p.nonneg x])
  eq_zero_iff' x := by
    have hden : 0 < 1 + p x := by linarith [p.nonneg x]
    rw [div_eq_zero_iff, p.eq_zero_iff]
    exact or_iff_left (ne_of_gt hden)
  smul_le' c x hc := by
    have ha : 0 ≤ p (c • x) := p.nonneg (c • x)
    have hb : 0 ≤ p x := p.nonneg x
    have hle : p (c • x) ≤ p x := p.smul_le hc x
    have hda : 0 < 1 + p (c • x) := by linarith
    have hdb : 0 < 1 + p x := by linarith
    rw [div_le_div_iff₀ hda hdb]
    nlinarith
  add_le' x y := by
    have hx : 0 ≤ p x := p.nonneg x
    have hy : 0 ≤ p y := p.nonneg y
    have hxy : 0 ≤ p (x + y) := p.nonneg (x + y)
    have htri : p (x + y) ≤ p x + p y := p.add_le x y
    have h1 : p (x + y) / (1 + p (x + y)) ≤ (p x + p y) / (1 + (p x + p y)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h2 : (p x + p y) / (1 + (p x + p y)) ≤
        p x / (1 + p x) + p y / (1 + p y) := by
      have hdx : 0 < 1 + p x := by linarith
      have hdy : 0 < 1 + p y := by linarith
      have hdxy : 0 < 1 + (p x + p y) := by linarith
      have hprod : 0 ≤ p x * p y := mul_nonneg hx hy
      rw [div_add_div _ _ (ne_of_gt hdx) (ne_of_gt hdy), div_le_div_iff₀ hdxy (mul_pos hdx hdy)]
      nlinarith
    exact h1.trans h2

@[simp]
lemma divOneAdd_apply (p : PseudoNorm 𝕜 X) (x : X) :
    p.divOneAdd x = p x / (1 + p x) := by rfl

/-- The Fréchet transform `p.divOneAdd x` is strictly bounded above by `1`. -/
lemma divOneAdd_lt_one (p : PseudoNorm 𝕜 X) (x : X) : p.divOneAdd x < 1 := by
  rw [divOneAdd_apply, div_lt_one (by linarith [p.nonneg x])]
  linarith

end Constructions

end PseudoNorm
