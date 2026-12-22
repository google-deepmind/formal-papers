module

public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.LeftRightNhds

import Mathlib.Order.Filter.Cofinite

/-!
# Ultrafilter Hyperreals, Idempotent Ultrafilters, and Entire Real Functions: Definitions

Core definitions and foundational evaluation API for ultrafilter-based nonstandard real extensions
`Filter.Germ.HyperrealOn p`, standard parts `Filter.Germ.stdPart`, free-ultrafilter singleton
characterizations (`Ultrafilter.isFree_iff_singleton_notMem`, `Ultrafilter.isFree_iff_ne_pure`),
right-zero-limit ultrafilters (`Ultrafilter.IsRightZeroLimit`), and entire real-analytic functions
(`Real.IsEntire`).

## Main declarations

- `Filter.Germ.HyperrealOn`: the ultraproduct `Filter.Germ (p : Filter α) ℝ` of real-valued
  functions along an ultrafilter `p`.
- `Filter.Germ.HyperrealOn.ofFun`, `Filter.Germ.ofReal`, `Filter.Germ.coeOrderRingHom`,
  `Filter.Germ.nonstandardMap`: canonical embeddings of functions and reals, the ordered ring
  homomorphism `ℝ →+*o HyperrealOn p`, and internal extensions `HyperrealOn p → HyperrealOn p` of
  real functions.
- `Filter.Germ.IsFinite`, `Filter.Germ.IsInfinitesimal`, `Filter.Germ.IsInfinitePos`,
  `Filter.Germ.IsInfiniteNeg`, `Filter.Germ.stdPart`: Archimedean size predicates and the standard
  part map on `HyperrealOn p`.
- `Ultrafilter.isFree_iff_singleton_notMem`, `Ultrafilter.isFree_iff_ne_pure`,
  `Ultrafilter.IsRightZeroLimit`, `Ultrafilter.isRightZeroLimit_iff`: singleton and principal
  characterizations of free ultrafilters on `α` and ultrafilters on `ℝ` concentrating on
  arbitrarily small right neighborhoods `(0, ε)`.
- `Real.IsEntire`, `Real.isEntire_def`: real-valued functions smooth at `0` whose Maclaurin
  series converges to the function on all of `ℝ`.

## References

* Samuel Allen Alexander, Bryan Dawson, *Hyperreal differentiation with an idempotent
  ultrafilter*, arXiv:2411.14689 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter ArchimedeanClass
open scoped Nat Topology

namespace Filter.Germ

/-- The hyperreal field induced by an ultrafilter `p` on an index type `α`, realized as the
ultraproduct `Filter.Germ (p : Filter α) ℝ`. -/
abbrev HyperrealOn {α : Type*} (p : Ultrafilter α) : Type _ :=
  Filter.Germ (p : Filter α) ℝ

/-- Embeds a function `f : α → ℝ` as an element of `HyperrealOn p`. -/
def HyperrealOn.ofFun {α : Type*} (p : Ultrafilter α) (f : α → ℝ) : HyperrealOn p :=
  (f : Filter.Germ (p : Filter α) ℝ)

/-- Embeds a real number `r : ℝ` as a constant germ in `HyperrealOn p`. -/
def ofReal {α : Type*} (p : Ultrafilter α) (r : ℝ) : HyperrealOn p :=
  Filter.Germ.const r

/-- The canonical ordered ring embedding `ℝ →+*o HyperrealOn p`. -/
def coeOrderRingHom {α : Type*} (p : Ultrafilter α) : ℝ →+*o HyperrealOn p where
  toFun := ofReal p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  monotone' _ _ := Filter.Germ.const_le_iff.mpr

/-- Lifts a real function `f : ℝ → ℝ` to an internal map `HyperrealOn p → HyperrealOn p`. -/
def nonstandardMap {α : Type*} (p : Ultrafilter α) (f : ℝ → ℝ) :
    HyperrealOn p → HyperrealOn p :=
  Filter.Germ.map f

/-- An element `x : HyperrealOn p` is finite if its Archimedean class is nonnegative. -/
def IsFinite {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) : Prop :=
  0 ≤ ArchimedeanClass.mk x

/-- An element `x : HyperrealOn p` is infinitesimal if its Archimedean class is strictly
positive. -/
def IsInfinitesimal {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) : Prop :=
  0 < ArchimedeanClass.mk x

/-- An element `x : HyperrealOn p` is positive infinite if it exceeds every embedded real number. -/
def IsInfinitePos {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) : Prop :=
  ∀ r : ℝ, ofReal p r < x

/-- An element `x : HyperrealOn p` is negative infinite if it lies below every embedded real
number. -/
def IsInfiniteNeg {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) : Prop :=
  ∀ r : ℝ, x < ofReal p r

/-- The standard part of `x : HyperrealOn p`, returning the nearest real number when `x` is finite
and `0` otherwise. -/
noncomputable def stdPart {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) : ℝ :=
  ArchimedeanClass.stdPart x

section API

variable {α : Type*} (p : Ultrafilter α) (f g : α → ℝ) (ψ : ℝ → ℝ) (r s : ℝ) (x : HyperrealOn p)

/-- Definitional unfolding of `Filter.Germ.HyperrealOn.ofFun`. -/
theorem ofFun_def : HyperrealOn.ofFun p f = (f : Filter.Germ (p : Filter α) ℝ) :=
  rfl

/-- Definitional unfolding of `Filter.Germ.ofReal`. -/
theorem ofReal_def : ofReal p r = Filter.Germ.const r :=
  rfl

/-- Definitional unfolding of `Filter.Germ.nonstandardMap`. -/
theorem nonstandardMap_def : nonstandardMap p ψ = Filter.Germ.map ψ :=
  rfl

/-- Definitional unfolding of `Filter.Germ.IsFinite`. -/
theorem isFinite_def {p : Ultrafilter α} (x : HyperrealOn p) :
    IsFinite x ↔ 0 ≤ ArchimedeanClass.mk x :=
  Iff.rfl

/-- Definitional unfolding of `Filter.Germ.IsInfinitesimal`. -/
theorem isInfinitesimal_def {p : Ultrafilter α} (x : HyperrealOn p) :
    IsInfinitesimal x ↔ 0 < ArchimedeanClass.mk x :=
  Iff.rfl

/-- Definitional unfolding of `Filter.Germ.IsInfinitePos`. -/
theorem isInfinitePos_def {p : Ultrafilter α} (x : HyperrealOn p) :
    IsInfinitePos x ↔ ∀ r : ℝ, ofReal p r < x :=
  Iff.rfl

/-- Definitional unfolding of `Filter.Germ.IsInfiniteNeg`. -/
theorem isInfiniteNeg_def {p : Ultrafilter α} (x : HyperrealOn p) :
    IsInfiniteNeg x ↔ ∀ r : ℝ, x < ofReal p r :=
  Iff.rfl

/-- Definitional unfolding of `Filter.Germ.stdPart`. -/
theorem stdPart_def {p : Ultrafilter α} (x : HyperrealOn p) :
    stdPart x = ArchimedeanClass.stdPart x :=
  rfl

/-- Evaluation of `coeOrderRingHom p` at a real number. -/
@[simp, grind =]
theorem coeOrderRingHom_apply : coeOrderRingHom p r = ofReal p r :=
  rfl

/-- Embedding `0 : ℝ` yields `0 : HyperrealOn p`. -/
@[simp, grind =]
theorem ofReal_zero : ofReal p 0 = 0 :=
  rfl

/-- Embedding `1 : ℝ` yields `1 : HyperrealOn p`. -/
@[simp, grind =]
theorem ofReal_one : ofReal p 1 = 1 :=
  rfl

/-- Embedding reals commutes with addition. -/
@[simp, grind =]
theorem ofReal_add : ofReal p (r + s) = ofReal p r + ofReal p s :=
  rfl

/-- Embedding reals commutes with subtraction. -/
@[simp, grind =]
theorem ofReal_sub : ofReal p (r - s) = ofReal p r - ofReal p s :=
  rfl

/-- Embedding reals commutes with multiplication. -/
@[simp, grind =]
theorem ofReal_mul : ofReal p (r * s) = ofReal p r * ofReal p s :=
  rfl

/-- Embedding reals commutes with division. -/
@[simp, grind =]
theorem ofReal_div : ofReal p (r / s) = ofReal p r / ofReal p s :=
  rfl

/-- Embedding reals commutes with negation. -/
@[simp, grind =]
theorem ofReal_neg : ofReal p (-r) = -ofReal p r :=
  rfl

/-- Embedding reals commutes with absolute value. -/
@[simp, grind =]
theorem ofReal_abs : ofReal p |r| = |ofReal p r| :=
  Filter.Germ.const_abs r

/-- Embedding reals into `HyperrealOn p` is injective. -/
@[simp, grind =]
theorem ofReal_inj : ofReal p r = ofReal p s ↔ r = s :=
  Filter.Germ.const_inj

/-- Embedding reals into `HyperrealOn p` reflects and preserves `≤`. -/
@[simp, grind =]
theorem ofReal_le_iff : ofReal p r ≤ ofReal p s ↔ r ≤ s :=
  Filter.Germ.const_le_iff

/-- Embedding reals into `HyperrealOn p` reflects and preserves `<`. -/
@[simp, grind =]
theorem ofReal_lt_iff : ofReal p r < ofReal p s ↔ r < s :=
  Filter.Germ.const_lt_iff

/-- Action of `nonstandardMap p ψ` on an embedded function `HyperrealOn.ofFun p g`. -/
@[simp, grind =]
theorem nonstandardMap_ofFun :
    nonstandardMap p ψ (HyperrealOn.ofFun p g) = HyperrealOn.ofFun p (ψ ∘ g) :=
  rfl

/-- Action of `nonstandardMap p ψ` on an embedded real number `ofReal p r`. -/
@[simp, grind =]
theorem nonstandardMap_ofReal : nonstandardMap p ψ (ofReal p r) = ofReal p (ψ r) :=
  rfl

/-- `HyperrealOn.ofFun p` commutes with pointwise addition. -/
@[simp, grind =]
theorem ofFun_add : HyperrealOn.ofFun p (f + g) = HyperrealOn.ofFun p f + HyperrealOn.ofFun p g :=
  rfl

/-- `HyperrealOn.ofFun p` commutes with pointwise subtraction. -/
@[simp, grind =]
theorem ofFun_sub : HyperrealOn.ofFun p (f - g) = HyperrealOn.ofFun p f - HyperrealOn.ofFun p g :=
  rfl

/-- `HyperrealOn.ofFun p` commutes with pointwise multiplication. -/
@[simp, grind =]
theorem ofFun_mul : HyperrealOn.ofFun p (f * g) = HyperrealOn.ofFun p f * HyperrealOn.ofFun p g :=
  rfl

/-- `HyperrealOn.ofFun p` commutes with pointwise division. -/
@[simp, grind =]
theorem ofFun_div : HyperrealOn.ofFun p (f / g) = HyperrealOn.ofFun p f / HyperrealOn.ofFun p g :=
  rfl

/-- `HyperrealOn.ofFun p` commutes with pointwise negation. -/
@[simp, grind =]
theorem ofFun_neg : HyperrealOn.ofFun p (-f) = -HyperrealOn.ofFun p f :=
  rfl

/-- `HyperrealOn.ofFun p` commutes with pointwise absolute value. -/
@[simp, grind =]
theorem ofFun_abs : HyperrealOn.ofFun p |f| = |HyperrealOn.ofFun p f| :=
  (Filter.Germ.abs_def (HyperrealOn.ofFun p f)).symm

/-- Equality of embedded functions in `HyperrealOn p` is eventual equality along `p`. -/
@[simp, grind =]
theorem ofFun_eq_iff :
    HyperrealOn.ofFun p f = HyperrealOn.ofFun p g ↔ ∀ᶠ a in p, f a = g a :=
  Filter.Germ.coe_eq

/-- Strict inequality of embedded functions in `HyperrealOn p` is eventual strict inequality
along `p`. -/
@[simp, grind =]
theorem ofFun_lt_iff :
    HyperrealOn.ofFun p f < HyperrealOn.ofFun p g ↔ ∀ᶠ a in p, f a < g a :=
  Filter.Germ.coe_lt

/-- Non-strict inequality of embedded functions in `HyperrealOn p` is eventual inequality
along `p`. -/
@[simp, grind =]
theorem ofFun_le_iff :
    HyperrealOn.ofFun p f ≤ HyperrealOn.ofFun p g ↔ ∀ᶠ a in p, f a ≤ g a :=
  Filter.Germ.coe_le

/-- The standard part of an embedded real number is itself. -/
@[simp, grind =]
theorem stdPart_ofReal : stdPart (ofReal p r) = r :=
  ArchimedeanClass.stdPart_map_real (coeOrderRingHom p) r

/-- Every embedded real number is finite in `HyperrealOn p`. -/
@[simp]
theorem isFinite_ofReal : IsFinite (ofReal p r) :=
  ArchimedeanClass.mk_map_nonneg_of_archimedean (coeOrderRingHom p) r

end API

end Filter.Germ

namespace Ultrafilter

/-- An ultrafilter `p` on `ℝ` is a right-zero limit if every open interval `(0, ε)` with `ε > 0`
belongs to `p`. -/
def IsRightZeroLimit (p : Ultrafilter ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Set.Ioo 0 ε ∈ p

section API

variable {α : Type*} (p : Ultrafilter α)

/-- An ultrafilter is free if and only if no singleton belongs to it. -/
theorem isFree_iff_singleton_notMem : IsFree p ↔ ∀ a : α, ({a} : Set α) ∉ p := by
  rw [isFree_iff, Filter.le_cofinite_iff_compl_singleton_mem]
  refine forall_congr' fun a ↦ ?_
  rw [← p.compl_mem_iff_notMem, Ultrafilter.mem_coe]

/-- An ultrafilter `p` on `α` is free if and only if it differs from every principal ultrafilter
`pure a`. -/
theorem isFree_iff_ne_pure : IsFree p ↔ ∀ a : α, p ≠ pure a := by
  rw [isFree_iff_singleton_notMem]
  refine forall_congr' fun a ↦ not_congr ?_
  rw [← Ultrafilter.coe_inj, Ultrafilter.coe_pure, p.neBot.eq_pure_iff, Ultrafilter.mem_coe]

/-- Definitional unfolding of `Ultrafilter.IsRightZeroLimit`. -/
theorem isRightZeroLimit_def (q : Ultrafilter ℝ) :
    IsRightZeroLimit q ↔ ∀ ε : ℝ, 0 < ε → Set.Ioo 0 ε ∈ q :=
  Iff.rfl

/-- An ultrafilter on `ℝ` is a right-zero limit if and only if it is finer than `𝓝[>] 0`. -/
@[simp, grind =]
theorem isRightZeroLimit_iff (q : Ultrafilter ℝ) :
    IsRightZeroLimit q ↔ (q : Filter ℝ) ≤ 𝓝[>] 0 := by
  rw [isRightZeroLimit_def, (nhdsGT_basis (0 : ℝ)).ge_iff]
  rfl

end API

end Ultrafilter

namespace Real

/-- A real function `f : ℝ → ℝ` is entire if it is smooth at `0` and equals the sum of its
Maclaurin series at every real point `x`. -/
def IsEntire (f : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ ⊤ f 0 ∧
    ∀ x : ℝ, HasSum (fun k : ℕ ↦ iteratedDeriv k f 0 * x ^ k / ((k !) : ℝ)) (f x)

/-- Definitional unfolding of `Real.IsEntire`. -/
theorem isEntire_def (f : ℝ → ℝ) :
    IsEntire f ↔ ContDiffAt ℝ ⊤ f 0 ∧
      ∀ x : ℝ, HasSum (fun k : ℕ ↦ iteratedDeriv k f 0 * x ^ k / ((k !) : ℝ)) (f x) :=
  Iff.rfl

end Real

end
