module

public import PaperLib.Algebra.Order.DimensionGroup
public import PaperLib.Analysis.FunctionalSpaces.ContDiffInterval
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Order and Cone Normality on $C^n([a, b], \mathbb{R})$

This module specializes the canonical Banach space `_root_.ContDiffIcc n a b ℝ` (from
`PaperLib.Analysis.FunctionalSpaces.ContDiffInterval`, equipped with the maximum-jet $C^n$-norm
and canonical clamping extension) as `NormedSpace.ContDiffIcc a b n`, and equips it with its
commutative real algebra structure and pointwise partial order.

We establish closedness and the generating property of the positive cone, the order-unit property
of `1`, and the sharp dichotomy between `n = 0` and `1 ≤ n ∧ a < b` (all proved under standard
Lean axioms):
- For `n = 0`, `ContDiffIcc a b 0` is a Banach lattice with solid norm (`IsNormalCone`) linearly
  isometric and order-isomorphic to `C(Set.Icc a b, ℝ)`, and satisfies `ru`-completeness.
- For `1 ≤ n` and `a < b`, the positive cone fails normality (`¬ IsNormalCone`), order-bounded
  sequences can be norm-unbounded (disproving norm-vs-relative-uniform equivalence without
  normality), and `t ↦ √((t - (a + b) / 2)² + (m + 1)⁻²)` is sup-norm and `1`-ru-Cauchy yet
  admits no limit in `ContDiffIcc a b n` under either the sup-norm or any relative-uniform
  regulator `w`.

## Main declarations

* `NormedSpace.ContDiffIcc`: real-valued specialization `_root_.ContDiffIcc n a b ℝ`.
* `NormedSpace.ContDiffIcc.extend`, `NormedSpace.ContDiffIcc.toContinuousMap`,
  `NormedSpace.ContDiffIcc.ofContDiffOn`, `NormedSpace.ContDiffIcc.ofContDiff`,
  `NormedSpace.ContDiffIcc.const`: canonical extension and constructors.
* `NormedSpace.ContDiffIcc.derivBound`, `NormedSpace.ContDiffIcc.instCommRing`,
  `NormedSpace.ContDiffIcc.instAlgebra`, `NormedSpace.ContDiffIcc.norm_const`,
  `NormedSpace.ContDiffIcc.norm_of_le_zero`, `NormedSpace.ContDiffIcc.equivRealOfEq`:
  derivative supremum bounds, real algebra structure, and norm identities.
* `NormedSpace.ContDiffIcc.instPartialOrder`, `NormedSpace.ContDiffIcc.instIsOrderedAddMonoid`,
  `NormedSpace.ContDiffIcc.instPosSMulMono`, `NormedSpace.ContDiffIcc.instOrderClosedTopology`,
  `NormedSpace.ContDiffIcc.isGeneratingCone`, `NormedSpace.ContDiffIcc.isOrderUnit_one`:
  pointwise order, closed generating cone, and order unit `1`.
* `NormedSpace.ContDiffIcc.instLatticeZero`, `NormedSpace.ContDiffIcc.instHasSolidNormZero`,
  `NormedSpace.ContDiffIcc.equivContinuousMapZero`, `NormedSpace.ContDiffIcc.isNormalCone_zero`,
  `NormedSpace.ContDiffIcc.completeSpace_zero`,
  `NormedSpace.ContDiffIcc.exists_limit_of_ruCauchy_zero`: `n = 0` Banach-lattice identification
  and `ru`-completeness.
* `NormedSpace.ContDiffIcc.not_isNormalCone`, `NormedSpace.ContDiffIcc.not_normtoru_witness`,
  `NormedSpace.ContDiffIcc.absApprox`, `NormedSpace.ContDiffIcc.absApprox_sub_bound`,
  `NormedSpace.ContDiffIcc.absApprox_ruCauchy`,
  `NormedSpace.ContDiffIcc.not_exists_ruLimit_absApprox`,
  `NormedSpace.ContDiffIcc.not_exists_supLimit_absApprox`:
  `1 ≤ n ∧ a < b` non-normality and incompleteness results.

## References

* H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974,
  DOI `10.1007/978-3-642-65970-6`.
* T. Bühler and D. A. Salamon, *Functional Analysis*, Graduate Studies in Mathematics 191,
  AMS, 2018, DOI `10.1090/gsm/191`.
* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Relatively uniformly continuous
  semigroups on ordered vector spaces*, arXiv:2412.21074 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

namespace NormedSpace

/-- Real-valued $C^n$ functions on the compact interval `Set.Icc a b`, realized via the canonical
vector-valued Banach space `_root_.ContDiffIcc n a b ℝ`. -/
abbrev ContDiffIcc (a b : ℝ) (n : ℕ) : Type :=
  _root_.ContDiffIcc n a b ℝ

namespace ContDiffIcc

section Basic

variable {a b : ℝ} {n : ℕ}

/-- Two elements of `ContDiffIcc a b n` coincide if they agree at every point of `Set.Icc a b`. -/
theorem ext {f g : ContDiffIcc a b n} (h : ∀ t : Set.Icc a b, f t = g t) : f = g :=
  _root_.ContDiffIcc.ext h

/-- The canonical clamping extension of `f : ContDiffIcc a b n` to `ℝ`, delegating to
`_root_.ContDiffIcc.extend`. -/
abbrev extend (f : ContDiffIcc a b n) : ℝ → ℝ :=
  _root_.ContDiffIcc.extend f

@[simp, grind =]
theorem extend_apply_of_mem (f : ContDiffIcc a b n) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f.extend t = f ⟨t, ht⟩ :=
  _root_.ContDiffIcc.extend_of_mem f ht

theorem extend_coe (f : ContDiffIcc a b n) (t : Set.Icc a b) : f.extend t.val = f t :=
  _root_.ContDiffIcc.extend_coe f t

/-- The canonical extension `f.extend` is `C^n` within `Set.Icc a b`. -/
theorem contDiffOn_extend (f : ContDiffIcc a b n) : ContDiffOn ℝ n f.extend (Set.Icc a b) :=
  _root_.ContDiffIcc.contDiffOn_extend f

/-- Every `f : ContDiffIcc a b n` is continuous on `Set.Icc a b`. -/
@[continuity, fun_prop]
protected theorem continuous (f : ContDiffIcc a b n) : Continuous f :=
  map_continuous f

/-- View `f : ContDiffIcc a b n` as a bundled continuous map on `Set.Icc a b`. -/
@[expose]
def toContinuousMap (f : ContDiffIcc a b n) : C(Set.Icc a b, ℝ) :=
  ⟨f, map_continuous f⟩

@[simp, grind =]
theorem toContinuousMap_apply (f : ContDiffIcc a b n) (t : Set.Icc a b) :
    f.toContinuousMap t = f t :=
  rfl

/-- If `g : ℝ → ℝ` agrees with `f : ContDiffIcc a b n` on `Set.Icc a b`, then their iterated
derivatives within `Set.Icc a b` coincide on `Set.Icc a b`. -/
theorem iteratedDerivWithin_extend_eq_of_eqOn (f : ContDiffIcc a b n) {g : ℝ → ℝ}
    (hg : ∀ t : Set.Icc a b, g t.val = f t) (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin j f.extend (Set.Icc a b) t = iteratedDerivWithin j g (Set.Icc a b) t :=
  iteratedDerivWithin_congr (fun y hy ↦ by rw [f.extend_apply_of_mem hy, hg ⟨y, hy⟩]) ht

/-! ### Constructors -/

/-- Construct a `ContDiffIcc a b n` from a function `g : ℝ → ℝ` satisfying
`ContDiffOn ℝ n g (Set.Icc a b)`. -/
abbrev ofContDiffOn (g : ℝ → ℝ) (hg : ContDiffOn ℝ n g (Set.Icc a b)) : ContDiffIcc a b n :=
  _root_.ContDiffIcc.ofContDiffOn g hg

theorem ofContDiffOn_apply (g : ℝ → ℝ) (hg : ContDiffOn ℝ n g (Set.Icc a b)) (t : Set.Icc a b) :
    ofContDiffOn g hg t = g t.val :=
  rfl

/-- The canonical extension of `ofContDiffOn g hg` agrees with `g` on `Set.Icc a b`. -/
theorem extend_ofContDiffOn_eqOn (g : ℝ → ℝ) (hg : ContDiffOn ℝ n g (Set.Icc a b)) :
    Set.EqOn (ofContDiffOn g hg).extend g (Set.Icc a b) :=
  _root_.ContDiffIcc.eqOn_extend_ofContDiffOn g hg

/-- Construct a `ContDiffIcc a b n` by restricting a globally `C^n` function `g : ℝ → ℝ`. -/
@[expose]
def ofContDiff (g : ℝ → ℝ) (hg : ContDiff ℝ n g) : ContDiffIcc a b n :=
  ofContDiffOn g hg.contDiffOn

@[simp, grind =]
theorem ofContDiff_apply (g : ℝ → ℝ) (hg : ContDiff ℝ n g) (t : Set.Icc a b) :
    ofContDiff g hg t = g t.val :=
  rfl

/-- The constant function on `Set.Icc a b` with value `c : ℝ`. -/
@[expose]
def const (c : ℝ) : ContDiffIcc a b n :=
  ofContDiff (fun _ ↦ c) contDiff_const

@[simp, grind =]
theorem const_apply (c : ℝ) (t : Set.Icc a b) : (const c : ContDiffIcc a b n) t = c :=
  rfl

/-! ### Algebraic structure -/

/-- `ContDiffIcc a b n` is inhabited by `0`. -/
instance instInhabited : Inhabited (ContDiffIcc a b n) :=
  ⟨0⟩

/-- Pointwise evaluation of `0 : ContDiffIcc a b n`. -/
instance instIsZeroApply : IsZeroApply (ContDiffIcc a b n) where

/-- Pointwise evaluation of `f + g`. -/
instance instIsAddApply : IsAddApply (ContDiffIcc a b n) where

/-- Pointwise evaluation of `-f`. -/
instance instIsNegApply : IsNegApply (ContDiffIcc a b n) where

/-- Pointwise evaluation of `f - g`. -/
instance instIsSubApply : IsSubApply (ContDiffIcc a b n) where

/-- Pointwise evaluation of `k • f` for `k : ℕ`. -/
instance instIsNSMulApply : IsSMulApply ℕ (ContDiffIcc a b n) where

/-- Pointwise evaluation of `k • f` for `k : ℤ`. -/
instance instIsZSMulApply : IsSMulApply ℤ (ContDiffIcc a b n) where

/-- Pointwise evaluation of `c • f` for `c : ℝ`. -/
instance instIsSMulApply : IsSMulApply ℝ (ContDiffIcc a b n) where

theorem extend_zero : (0 : ContDiffIcc a b n).extend = 0 := by
  ext t
  by_cases hab : a ≤ b <;> simp [_root_.ContDiffIcc.extend_apply, hab]

theorem extend_add (f g : ContDiffIcc a b n) : (f + g).extend = f.extend + g.extend := by
  ext t
  by_cases hab : a ≤ b <;> simp [_root_.ContDiffIcc.extend_apply, hab]

theorem extend_neg (f : ContDiffIcc a b n) : (-f).extend = -f.extend := by
  ext t
  by_cases hab : a ≤ b <;> simp [_root_.ContDiffIcc.extend_apply, hab]

theorem extend_sub (f g : ContDiffIcc a b n) : (f - g).extend = f.extend - g.extend := by
  ext t
  by_cases hab : a ≤ b <;> simp [_root_.ContDiffIcc.extend_apply, hab]

theorem extend_smul (c : ℝ) (f : ContDiffIcc a b n) : (c • f).extend = c • f.extend := by
  ext t
  by_cases hab : a ≤ b <;> simp [_root_.ContDiffIcc.extend_apply, hab]

/-- Constant function `1 : ContDiffIcc a b n`. -/
instance instOne : One (ContDiffIcc a b n) where
  one := const 1

/-- Pointwise evaluation of `1 : ContDiffIcc a b n`. -/
instance instIsOneApply : IsOneApply (ContDiffIcc a b n) where

/-- Pointwise multiplication on `ContDiffIcc a b n`. -/
instance instMul : Mul (ContDiffIcc a b n) where
  mul f g :=
    { toFun := ⇑f * ⇑g
      contDiffOn' := ⟨f.extend * g.extend, f.contDiffOn_extend.mul g.contDiffOn_extend,
        fun t ↦ by simp⟩ }

/-- Pointwise evaluation of `f * g`. -/
instance instIsMulApply : IsMulApply (ContDiffIcc a b n) where

/-- Pointwise natural powers on `ContDiffIcc a b n`. -/
instance instNPow : Pow (ContDiffIcc a b n) ℕ where
  pow f k :=
    { toFun := fun t ↦ f t ^ k
      contDiffOn' := ⟨fun t ↦ f.extend t ^ k, f.contDiffOn_extend.pow k,
        fun t ↦ by simp⟩ }

/-- Pointwise evaluation of `f ^ k`. -/
@[simp, grind =]
theorem pow_apply (f : ContDiffIcc a b n) (k : ℕ) (t : Set.Icc a b) : (f ^ k) t = f t ^ k :=
  rfl

/-- Natural number cast into `ContDiffIcc a b n` via constant functions. -/
instance instNatCast : NatCast (ContDiffIcc a b n) where
  natCast k := const (k : ℝ)

/-- Integer cast into `ContDiffIcc a b n` via constant functions. -/
instance instIntCast : IntCast (ContDiffIcc a b n) where
  intCast k := const (k : ℝ)

/-! ### Pointwise order structure -/

/-- Pointwise partial order on `ContDiffIcc a b n`. -/
instance instPartialOrder : PartialOrder (ContDiffIcc a b n) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise characterization of `≤` on `ContDiffIcc a b n`. -/
theorem le_def {f g : ContDiffIcc a b n} : f ≤ g ↔ ∀ t : Set.Icc a b, f t ≤ g t :=
  Pi.le_def

/-- Pointwise characterization of `<` on `ContDiffIcc a b n`. -/
theorem lt_def {f g : ContDiffIcc a b n} :
    f < g ↔ (∀ t : Set.Icc a b, f t ≤ g t) ∧ ∃ t, f t < g t :=
  Pi.lt_def

/-- Translation-invariant ordered additive monoid structure on `ContDiffIcc a b n`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ContDiffIcc a b n) where
  add_le_add_left _ _ hfg c t := add_le_add_left (hfg t) (c t)

/-- Pointwise `PosSMulMono` instance on `ContDiffIcc a b n`. -/
instance instPosSMulMono : PosSMulMono ℝ (ContDiffIcc a b n) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg t := mul_le_mul_of_nonneg_left (hfg t) hc

/-- Pointwise `SMulPosMono` instance on `ContDiffIcc a b n`. -/
instance instSMulPosMono : SMulPosMono ℝ (ContDiffIcc a b n) where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd t := mul_le_mul_of_nonneg_right hcd (hf t)

/-- Nonnegativity of `1 : ContDiffIcc a b n`. -/
instance instZeroLEOneClass : ZeroLEOneClass (ContDiffIcc a b n) where
  zero_le_one _ := zero_le_one

end Basic

/-! ### Derivative bounds, real algebra structure, and norm identities -/

section NormedSpace

variable {a b : ℝ} {n : ℕ}

/-- The supremum norm of the `j`-th within-interval derivative of `f : ContDiffIcc a b n` on
`Set.Icc a b` for `j ≤ n` (returning `0` when `n < j`), defined via
`_root_.ContDiffIcc.derivMap`. -/
@[expose]
def derivBound (j : ℕ) (f : ContDiffIcc a b n) : ℝ :=
  if hj : j ≤ n then ‖f.derivMap ⟨j, Nat.lt_succ_of_le hj⟩‖ else 0

theorem derivBound_def (j : ℕ) (f : ContDiffIcc a b n) :
    derivBound j f =
      if hj : j ≤ n then ‖f.derivMap ⟨j, Nat.lt_succ_of_le hj⟩‖ else 0 :=
  rfl

/-- For `j ≤ n`, `derivBound j f` equals the uniform norm of `f.derivMap ⟨j, _⟩`. -/
theorem derivBound_eq_norm_derivMap {j : ℕ} (hj : j ≤ n) (f : ContDiffIcc a b n) :
    derivBound j f = ‖f.derivMap ⟨j, Nat.lt_succ_of_le hj⟩‖ := by
  simp [derivBound, hj]

/-- Nonnegativity of `ContDiffIcc.derivBound j f` for every `j : ℕ`. -/
theorem derivBound_nonneg (j : ℕ) (f : ContDiffIcc a b n) : 0 ≤ derivBound j f := by
  rw [derivBound_def]
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- On a nondegenerate interval `a < b`, `derivBound j f` bounds
`‖iteratedDerivWithin j f.extend (Set.Icc a b) t‖` at every point `t ∈ Set.Icc a b` for
`j ≤ n`. -/
theorem norm_iteratedDerivWithin_le_derivBound (hab : a < b) {j : ℕ} (hj : j ≤ n)
    (f : ContDiffIcc a b n) (t : Set.Icc a b) :
    ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.val‖ ≤ derivBound j f := by
  rw [derivBound_eq_norm_derivMap hj,
    _root_.ContDiffIcc.norm_derivMap_eq_sSup hab.le f ⟨j, Nat.lt_succ_of_le hj⟩]
  refine le_csSup ⟨‖f.derivMap ⟨j, Nat.lt_succ_of_le hj⟩‖, ?_⟩ ⟨t.val, t.property, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (f.derivMap ⟨j, Nat.lt_succ_of_le hj⟩).norm_coe_le_norm ⟨s, hs⟩

/-- The zero-order bound `derivBound 0 f` controls `‖f t‖` at every `t : Set.Icc a b`. -/
theorem norm_apply_le_derivBound (f : ContDiffIcc a b n) (t : Set.Icc a b) :
    ‖f t‖ ≤ derivBound 0 f := by
  rw [derivBound_eq_norm_derivMap (Nat.zero_le n)]
  simpa using (f.derivMap 0).norm_coe_le_norm t

/-- Upper bound criterion for `derivBound j f` when `a < b`. -/
theorem derivBound_le_of_forall_iteratedDerivWithin_le (hab : a < b) (j : ℕ)
    (f : ContDiffIcc a b n) {M : ℝ} (hM : ∀ t : Set.Icc a b,
      ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.val‖ ≤ M) :
    derivBound j f ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨a, Set.left_mem_Icc.mpr hab.le⟩)
  rw [derivBound_def]
  split_ifs with hj
  · exact (ContinuousMap.norm_le _ hM0).mpr hM
  · exact hM0

/-- Upper bound criterion for `derivBound 0 f` valid for all `a, b : ℝ`. -/
theorem derivBound_zero_le_of_forall_le (f : ContDiffIcc a b n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t : Set.Icc a b, ‖f t‖ ≤ M) : derivBound 0 f ≤ M := by
  rw [derivBound_eq_norm_derivMap (Nat.zero_le n)]
  exact (ContinuousMap.norm_le _ hM0).mpr fun t ↦ by simpa using hM t

/-- Commutative ring structure on `ContDiffIcc a b n`, sharing
`_root_.ContDiffIcc.instAddCommGroup`. -/
instance instCommRing : CommRing (ContDiffIcc a b n) :=
  { DFunLike.coe_injective.commRing DFunLike.coe rfl rfl (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) with
    toAddCommGroup := _root_.ContDiffIcc.instAddCommGroup }

/-- Real algebra structure on `ContDiffIcc a b n` via constant functions, sharing
`_root_.ContDiffIcc.instSMul`. -/
instance instAlgebra : Algebra ℝ (ContDiffIcc a b n) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext t; rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext t; rfl }
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext t; rfl

@[simp, grind =]
theorem algebraMap_apply (c : ℝ) (t : Set.Icc a b) :
    (algebraMap ℝ (ContDiffIcc a b n) c) t = c :=
  rfl

/-- Each derivative bound `derivBound j f` (`j ≤ n`) is controlled by `‖f‖`. -/
theorem derivBound_le_norm (f : ContDiffIcc a b n) {j : ℕ} (hj : j ≤ n) :
    derivBound j f ≤ ‖f‖ := by
  rw [derivBound_eq_norm_derivMap hj]
  exact f.norm_derivMap_le ⟨j, Nat.lt_succ_of_le hj⟩

/-- Pointwise evaluation is bounded by the $C^n$-norm: `‖f t‖ ≤ ‖f‖` for every
`t : Set.Icc a b`. -/
theorem norm_apply_le_norm (f : ContDiffIcc a b n) (t : Set.Icc a b) : ‖f t‖ ≤ ‖f‖ :=
  f.norm_apply_le t

/-- On `a < b`, the $C^n$-norm bounds every derivative order `j ≤ n` at every
`t : Set.Icc a b`. -/
theorem norm_iteratedDerivWithin_le_norm (hab : a < b) (f : ContDiffIcc a b n) {j : ℕ}
    (hj : j ≤ n) (t : Set.Icc a b) :
    ‖iteratedDerivWithin j f.extend (Set.Icc a b) t.val‖ ≤ ‖f‖ :=
  (norm_iteratedDerivWithin_le_derivBound hab hj f t).trans (derivBound_le_norm f hj)

/-- Norm of a constant function in `ContDiffIcc a b n`: `‖c‖` when `a ≤ b` and `0` when
`b < a`. -/
theorem norm_const (c : ℝ) :
    ‖(const c : ContDiffIcc a b n)‖ = if a ≤ b then ‖c‖ else 0 := by
  split_ifs with hle
  · refine le_antisymm ?_ ?_
    · rw [_root_.ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (norm_nonneg c)]
      intro j
      refine (ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun t ↦ ?_
      by_cases hj : j = 0
      · subst hj
        simp
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.mpr hj)
        have hval : (const c : ContDiffIcc a b n).derivMap j t = 0 := by
          rw [_root_.ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin,
            iteratedDerivWithin_extend_eq_of_eqOn (g :=
                fun _ ↦ c) _ (fun _ ↦ rfl) j.val t.property, hk,
            iteratedDerivWithin_eq_iteratedFDerivWithin]
          change (iteratedFDerivWithin ℝ (k + 1) (fun _ : ℝ ↦ c) (Set.Icc a b) t.val)
            (fun _ ↦ 1) = 0
          rw [iteratedFDerivWithin_succ_const]
          rfl
        rw [hval, norm_zero]
        exact norm_nonneg c
    · simpa using (const c : ContDiffIcc a b n).norm_apply_le ⟨a, Set.left_mem_Icc.mpr hle⟩
  · refine le_antisymm ?_ (norm_nonneg _)
    rw [_root_.ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg le_rfl]
    intro j
    refine (ContinuousMap.norm_le _ le_rfl).mpr fun t ↦ ?_
    exact False.elim (hle (t.property.1.trans t.property.2))

/-- When `n = 0` or `b ≤ a`, the $C^n$-norm reduces to the sup-norm `derivBound 0 f`. -/
theorem norm_of_le_zero (h : n = 0 ∨ b ≤ a) (f : ContDiffIcc a b n) :
    ‖f‖ = derivBound 0 f := by
  refine le_antisymm ?_ (derivBound_le_norm f (Nat.zero_le n))
  rw [_root_.ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (derivBound_nonneg 0 f)]
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [derivBound_eq_norm_derivMap (Nat.zero_le n)]
    exact le_rfl
  · rcases h with rfl | hba
    · exact False.elim (hj (Fin.eq_zero j))
    · rcases eq_or_lt_of_le hba with rfl | hlt
      · rw [_root_.ContDiffIcc.derivMap_eq_zero_of_eq rfl hj f, norm_zero]
        exact derivBound_nonneg 0 f
      · refine ((ContinuousMap.norm_le _ le_rfl).mpr fun t ↦ ?_).trans (derivBound_nonneg 0 f)
        exact False.elim (hlt.not_ge (t.property.1.trans t.property.2))

/-! ### Lattice and solid-norm structure for `n = 0` -/

/-- Pointwise binary supremum on `ContDiffIcc a b 0`. -/
instance instSupZero : Max (ContDiffIcc a b 0) where
  max f g :=
    { toFun := ⇑f ⊔ ⇑g
      contDiffOn' := by
        refine ⟨f.extend ⊔ g.extend, ?_, fun t ↦ by simp⟩
        rw [Nat.cast_zero, contDiffOn_zero]
        exact f.contDiffOn_extend.continuousOn.sup g.contDiffOn_extend.continuousOn }

@[simp, grind =]
theorem sup_apply_zero (f g : ContDiffIcc a b 0) (t : Set.Icc a b) : (f ⊔ g) t = f t ⊔ g t :=
  rfl

/-- Pointwise binary infimum on `ContDiffIcc a b 0`. -/
instance instInfZero : Min (ContDiffIcc a b 0) where
  min f g :=
    { toFun := ⇑f ⊓ ⇑g
      contDiffOn' := by
        refine ⟨f.extend ⊓ g.extend, ?_, fun t ↦ by simp⟩
        rw [Nat.cast_zero, contDiffOn_zero]
        exact f.contDiffOn_extend.continuousOn.inf g.contDiffOn_extend.continuousOn }

@[simp, grind =]
theorem inf_apply_zero (f g : ContDiffIcc a b 0) (t : Set.Icc a b) : (f ⊓ g) t = f t ⊓ g t :=
  rfl

/-- Pointwise lattice structure on `ContDiffIcc a b 0`. -/
instance instLatticeZero : Lattice (ContDiffIcc a b 0) :=
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise distributive lattice structure on `ContDiffIcc a b 0`. -/
instance instDistribLatticeZero : DistribLattice (ContDiffIcc a b 0) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem abs_apply_zero (f : ContDiffIcc a b 0) (t : Set.Icc a b) : |f| t = |f t| := by
  change (f ⊔ -f) t = |f t|
  simp [abs_eq_max_neg]

/-- Solid-norm instance on `ContDiffIcc a b 0`: `|f| ≤ |g|` implies `‖f‖ ≤ ‖g‖`. -/
instance instHasSolidNormZero : HasSolidNorm (ContDiffIcc a b 0) where
  solid {f g} hfg := by
    rw [norm_of_le_zero (Or.inl rfl) f]
    refine derivBound_zero_le_of_forall_le f (norm_nonneg g) fun t ↦ ?_
    have ht : |f t| ≤ |g t| := by
      simpa only [abs_apply_zero] using le_def.mp hfg t
    exact ht.trans (by simpa only [Real.norm_eq_abs] using norm_apply_le_norm g t)

/-! ### Degenerate-interval equivalence -/

/-- When `a = b`, evaluation at `a` gives a linear isometric equivalence
`ContDiffIcc a b n ≃ₗᵢ[ℝ] ℝ`. -/
@[expose]
def equivRealOfEq (hab : a = b) : ContDiffIcc a b n ≃ₗᵢ[ℝ] ℝ where
  toFun f := f ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  invFun r := const r
  left_inv f := by
    ext t
    have ht : t = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
      Subtype.ext (le_antisymm (t.property.2.trans_eq hab.symm) t.property.1)
    rw [ht, const_apply]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖f ⟨a, Set.left_mem_Icc.mpr hab.le⟩‖ = ‖f‖
    refine le_antisymm (f.norm_apply_le _) ?_
    rw [norm_of_le_zero (Or.inr hab.ge) f]
    refine derivBound_zero_le_of_forall_le f (norm_nonneg _) fun t ↦ ?_
    have ht : t = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
      Subtype.ext (le_antisymm (t.property.2.trans_eq hab.symm) t.property.1)
    rw [ht]

@[simp, grind =]
theorem equivRealOfEq_apply (hab : a = b) (f : ContDiffIcc a b n) :
    equivRealOfEq hab f = f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
  rfl

@[simp, grind =]
theorem equivRealOfEq_symm_apply (hab : a = b) (n : ℕ) (r : ℝ) :
    ((equivRealOfEq (n := n) hab).symm r) = const r :=
  rfl

end NormedSpace

/-! ### Order closedness, generating cone, order unit, and `n = 0` vs `1 ≤ n` -/

section OrderAndCones

variable {a b : ℝ} {n : ℕ}

/-- Point evaluation `f ↦ f t` is continuous on `ContDiffIcc a b n`. -/
@[continuity, fun_prop]
theorem continuous_eval (t : Set.Icc a b) : Continuous (fun f : ContDiffIcc a b n ↦ f t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using norm_apply_le_norm (f - g) t).continuous

/-- `ContDiffIcc a b n` has an order-closed topology (`0 ≤ f` is closed). -/
instance instOrderClosedTopology : OrderClosedTopology (ContDiffIcc a b n) := by
  refine orderClosedTopology_iff_isClosed_nonneg.mpr ?_
  have heq : {f : ContDiffIcc a b n | 0 ≤ f} =
      ⋂ t : Set.Icc a b, (fun f : ContDiffIcc a b n ↦ f t) ⁻¹' Set.Ici 0 := by
    ext f
    simp [le_def]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_Ici.preimage (continuous_eval t)

/-- The positive cone of `ContDiffIcc a b n` is generating via `f = (1 + f²) - (1 + f² - f)`. -/
theorem isGeneratingCone : IsGeneratingCone (ContDiffIcc a b n) := fun f ↦ by
  refine ⟨1 + f ^ 2, 1 + f ^ 2 - f, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · change 0 ≤ 1 + f t ^ 2
    positivity
  · change 0 ≤ 1 + f t ^ 2 - f t
    nlinarith [sq_nonneg (f t - 1 / 2)]
  · ring

/-- The constant function `1` is an order unit on `ContDiffIcc a b n`. -/
theorem isOrderUnit_one : Order.IsOrderUnit (1 : ContDiffIcc a b n) := by
  refine ⟨zero_le_one, fun g ↦ ⟨Nat.ceil ‖g‖, fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have h1 : |g t| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using norm_apply_le_norm g t
    have hle : |g t| ≤ (Nat.ceil ‖g‖ : ℝ) := h1.trans (Nat.le_ceil ‖g‖)
    change -(Nat.ceil ‖g‖ • (1 : ℝ)) ≤ g t
    rw [nsmul_one]
    exact (abs_le.mp hle).1
  · have h1 : |g t| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using norm_apply_le_norm g t
    have hle : |g t| ≤ (Nat.ceil ‖g‖ : ℝ) := h1.trans (Nat.le_ceil ‖g‖)
    change g t ≤ Nat.ceil ‖g‖ • (1 : ℝ)
    rw [nsmul_one]
    exact (abs_le.mp hle).2

/-! #### The `n = 0` case: Banach lattice identification and `ru`-completeness -/

/-- Canonical linear isometric equivalence `ContDiffIcc a b 0 ≃ₗᵢ[ℝ] C(Set.Icc a b, ℝ)`. -/
@[expose]
def equivContinuousMapZero : ContDiffIcc a b 0 ≃ₗᵢ[ℝ] C(Set.Icc a b, ℝ) where
  toFun := toContinuousMap
  invFun f :=
    { toFun := f
      contDiffOn' := by
        by_cases hab : a ≤ b
        · refine ⟨fun t ↦ f (Set.projIcc a b hab t), ?_, fun t ↦ by simp⟩
          rw [Nat.cast_zero, contDiffOn_zero]
          exact (f.continuous.comp continuous_projIcc).continuousOn
        · refine ⟨0, contDiffOn_const, fun t ↦ ?_⟩
          exact False.elim (hab (t.property.1.trans t.property.2)) }
  left_inv f := by ext t; rfl
  right_inv f := by ext t; rfl
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  norm_map' f := by
    change ‖f.toContinuousMap‖ = ‖f‖
    rw [norm_of_le_zero (Or.inl rfl) f, derivBound_eq_norm_derivMap (Nat.zero_le 0)]
    congr 1
    ext t
    simp

@[simp, grind =]
theorem equivContinuousMapZero_apply (f : ContDiffIcc a b 0) :
    equivContinuousMapZero f = f.toContinuousMap :=
  rfl

@[simp, grind =]
theorem equivContinuousMapZero_symm_apply (f : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    equivContinuousMapZero.symm f t = f t :=
  rfl

/-- `ContDiffIcc.equivContinuousMapZero` preserves and reflects the pointwise order. -/
theorem equivContinuousMapZero_le_iff {f g : ContDiffIcc a b 0} :
    equivContinuousMapZero f ≤ equivContinuousMapZero g ↔ f ≤ g :=
  Iff.rfl

/-- When `n = 0`, the positive cone of `ContDiffIcc a b 0` is normal. -/
theorem isNormalCone_zero : IsNormalCone (ContDiffIcc a b 0) :=
  IsNormalCone.of_hasSolidNorm (ContDiffIcc a b 0)

/-- When `n = 0`, `ContDiffIcc a b 0` is a complete normed space. -/
theorem completeSpace_zero : CompleteSpace (ContDiffIcc a b 0) :=
  inferInstance

/-- When `n = 0`, every `u`-relatively-uniformly Cauchy sequence in `ContDiffIcc a b 0` converges
relatively uniformly (with regulator `w = u`). -/
theorem exists_limit_of_ruCauchy_zero (f : ℕ → ContDiffIcc a b 0) (u : ContDiffIcc a b 0)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • u) ≤ f m - f l ∧ f m - f l ≤ ε • u) :
    ∃ g w : ContDiffIcc a b 0, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      -(ε • w) ≤ f m - g ∧ f m - g ≤ ε • w := by
  have hca : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_
    let ε : ℝ := δ / (2 * (‖u‖ + 1))
    obtain ⟨N, hN⟩ := hf ε (by positivity)
    refine ⟨N, fun m hm l hl ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN m hm l hl
    rw [dist_eq_norm, norm_of_le_zero (Or.inl rfl)]
    have hle : derivBound 0 (f m - f l) ≤ ε * ‖u‖ := by
      refine derivBound_zero_le_of_forall_le (f m - f l)
        (mul_nonneg (by positivity) (norm_nonneg u)) fun t ↦ ?_
      have hlo_t : -(ε * u t) ≤ (f m - f l) t := by simpa using hlo t
      have hhi_t : (f m - f l) t ≤ ε * u t := by simpa using hhi t
      have hu0 : 0 ≤ u t := by
        have h2 : -(ε * u t) ≤ ε * u t := hlo_t.trans hhi_t
        have hε : 0 < ε := by positivity
        nlinarith
      have habs : |(f m - f l) t| ≤ ε * u t := abs_le.mpr ⟨hlo_t, hhi_t⟩
      have hu_norm : u t ≤ ‖u‖ :=
        (le_abs_self (u t)).trans (by simpa only [Real.norm_eq_abs] using norm_apply_le_norm u t)
      calc ‖(f m - f l) t‖ = |(f m - f l) t| := Real.norm_eq_abs _
        _ ≤ ε * u t := habs
        _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left hu_norm (by positivity)
    have hlt : ε * ‖u‖ < δ := by
      have h1 : ‖u‖ / (‖u‖ + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg u])
      have hmul : ε * ‖u‖ = (δ / 2) * (‖u‖ / (‖u‖ + 1)) := by
        dsimp [ε]
        field_simp
      rw [hmul]
      calc (δ / 2) * (‖u‖ / (‖u‖ + 1)) < (δ / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hδ)
        _ < δ := by linarith
    exact hle.trans_lt hlt
  obtain ⟨g, hg⟩ := CompleteSpace.complete hca
  refine ⟨g, u, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlim : Tendsto (fun l ↦ f m - f l) atTop (𝓝 (f m - g)) :=
    tendsto_const_nhds.sub hg
  refine ⟨(isClosed_Ici (a := -(ε • u))).mem_of_tendsto hlim ?_,
    (isClosed_Iic (a := ε • u)).mem_of_tendsto hlim ?_⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ (hN m hm l hl).1⟩
  · exact Filter.eventually_atTop.mpr ⟨N, fun l hl ↦ (hN m hm l hl).2⟩

/-! #### The `1 ≤ n ∧ a < b` counterexamples -/

private lemma abs_sqrt_sq_add_sq_sub_le (A r s : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |√(A + r ^ 2) - √(A + s ^ 2)| ≤ max r s := by
  have hle_r : √(A + r ^ 2) ≤ √A + r := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hr)]
    nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hge_r : √A ≤ √(A + r ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hle_s : √(A + s ^ 2) ≤ √A + s := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hs)]
    nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hge_s : √A ≤ √(A + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  rw [abs_le]
  exact ⟨by linarith [le_max_right r s], by linarith [le_max_left r s]⟩

private lemma iteratedDerivWithin_one_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ}
    (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b) (hg : HasDerivAt g g' t) :
    iteratedDerivWithin 1 g (Set.Icc a b) t = g' := by
  rw [iteratedDerivWithin_one]
  exact hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- For `1 ≤ n` and `a < b`, the positive cone of `ContDiffIcc a b n` is not normal. -/
theorem not_isNormalCone (hn : 1 ≤ n) (hab : a < b) : ¬ IsNormalCone (ContDiffIcc a b n) := by
  rintro ⟨C, _, hnorm⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  let gFun : ℝ → ℝ := fun t ↦ 1 + Real.sin ((m : ℝ) * (t - a))
  have hg_cd : ContDiff ℝ n gFun := contDiff_const.add
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let h : ContDiffIcc a b n := ofContDiff gFun hg_cd
  have h0 : 0 ≤ h := fun t ↦ by
    change 0 ≤ 1 + Real.sin ((m : ℝ) * (t.val - a))
    linarith [Real.neg_one_le_sin ((m : ℝ) * (t.val - a))]
  have h2 : h ≤ const 2 := fun t ↦ by
    change 1 + Real.sin ((m : ℝ) * (t.val - a)) ≤ 2
    linarith [Real.sin_le_one ((m : ℝ) * (t.val - a))]
  have hbound := hnorm h (const 2) h0 h2
  have hconst2 : ‖(const 2 : ContDiffIcc a b n)‖ = 2 := by
    simp [norm_const, hab.le]
  rw [hconst2] at hbound
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hderiv : HasDerivAt gFun (m : ℝ) a := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * (t - a)) (m : ℝ) a := by
      simpa using ((hasDerivAt_id a).sub_const a).const_mul (m : ℝ)
    have hsin := (Real.hasDerivAt_sin ((m : ℝ) * (a - a))).comp a hlin
    simpa [gFun] using hsin.const_add 1
  have hidw : iteratedDerivWithin 1 h.extend (Set.Icc a b) a = (m : ℝ) := by
    rw [iteratedDerivWithin_extend_eq_of_eqOn h
      (fun t ↦ (ofContDiff_apply gFun hg_cd t).symm) 1 ha]
    exact iteratedDerivWithin_one_of_hasDerivAt hab ha hderiv
  have hm_le : (m : ℝ) ≤ ‖h‖ := by
    have h1 := norm_iteratedDerivWithin_le_norm hab h hn ⟨a, ha⟩
    rw [hidw, Real.norm_of_nonneg (Nat.cast_nonneg m)] at h1
    exact h1
  linarith

/-- For `1 ≤ n` and `a < b`, the sequence `x_m(t) = (m + 1)⁻¹ sin((m + 1)² (t - a))` satisfies
`-(m + 1)⁻¹ • 1 ≤ x_m ≤ (m + 1)⁻¹ • 1` yet `m + 1 ≤ ‖x_m‖`, witnessing that order convergence /
`ru`-boundedness does not imply norm boundedness without cone normality. -/
theorem not_normtoru_witness (hn : 1 ≤ n) (hab : a < b) :
    ∃ x : ℕ → ContDiffIcc a b n,
      (∀ m : ℕ, -(((m + 1 : ℕ) : ℝ)⁻¹ • (1 : ContDiffIcc a b n)) ≤ x m ∧
        x m ≤ (((m + 1 : ℕ) : ℝ)⁻¹ • (1 : ContDiffIcc a b n))) ∧
      ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ ‖x m‖ := by
  let gFun : ℕ → ℝ → ℝ := fun m t ↦
    ((m + 1 : ℕ) : ℝ)⁻¹ * Real.sin (((m + 1 : ℕ) : ℝ) ^ 2 * (t - a))
  have hg_cd : ∀ m : ℕ, ContDiff ℝ n (gFun m) := fun m ↦
    contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let x : ℕ → ContDiffIcc a b n := fun m ↦ ofContDiff (gFun m) (hg_cd m)
  refine ⟨x, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hm_pos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change -(((m + 1 : ℕ) : ℝ)⁻¹ * 1) ≤ gFun m t.val
      rw [mul_one]
      have hsin : -1 ≤ Real.sin (((m + 1 : ℕ) : ℝ) ^ 2 * (t.val - a)) := Real.neg_one_le_sin _
      nlinarith
    · change gFun m t.val ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * 1
      rw [mul_one]
      have hsin : Real.sin (((m + 1 : ℕ) : ℝ) ^ 2 * (t.val - a)) ≤ 1 := Real.sin_le_one _
      nlinarith
  · have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
    have hderiv : HasDerivAt (gFun m) ((m + 1 : ℕ) : ℝ) a := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (t - a))
          (((m + 1 : ℕ) : ℝ) ^ 2) a := by
        simpa using ((hasDerivAt_id a).sub_const a).const_mul (((m + 1 : ℕ) : ℝ) ^ 2)
      have hsin := ((Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) ^ 2 * (a - a))).comp a hlin).const_mul
        ((m + 1 : ℕ) : ℝ)⁻¹
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hval : ((m + 1 : ℕ) : ℝ)⁻¹ * (Real.cos (((m + 1 : ℕ) : ℝ) ^ 2 * (a - a)) *
          ((m + 1 : ℕ) : ℝ) ^ 2) = ((m + 1 : ℕ) : ℝ) := by
        rw [sub_self, mul_zero, Real.cos_zero, one_mul, sq]
        field_simp
      rw [hval] at hsin
      exact hsin
    have hidw : iteratedDerivWithin 1 (x m).extend (Set.Icc a b) a = ((m + 1 : ℕ) : ℝ) := by
      rw [iteratedDerivWithin_extend_eq_of_eqOn (x m)
        (fun t ↦ (ofContDiff_apply (gFun m) (hg_cd m) t).symm) 1 ha]
      exact iteratedDerivWithin_one_of_hasDerivAt hab ha hderiv
    have h1 := norm_iteratedDerivWithin_le_norm hab (x m) hn ⟨a, ha⟩
    rw [hidw, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
    exact h1

/-- Smooth approximation `t ↦ √((t - (a + b) / 2)² + (m + 1)⁻²)` to `|t - (a + b) / 2|` in
`ContDiffIcc a b n`. -/
@[expose]
def absApprox (a b : ℝ) (n m : ℕ) : ContDiffIcc a b n :=
  ofContDiff (fun t : ℝ ↦ √((t - (a + b) / 2) ^ 2 + (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2))
    (by
      exact ContDiff.sqrt (n := n)
        (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const) fun t ↦ by positivity)

@[simp, grind =]
theorem absApprox_apply (a b : ℝ) (n m : ℕ) (t : Set.Icc a b) :
    absApprox a b n m t = √((t.val - (a + b) / 2) ^ 2 + (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2) :=
  rfl

/-- Quantitative order-unit bound on differences of `ContDiffIcc.absApprox`. -/
theorem absApprox_sub_bound (a b : ℝ) (n m l : ℕ) :
    -(max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) • (1 : ContDiffIcc a b n)) ≤
        absApprox a b n m - absApprox a b n l ∧
      absApprox a b n m - absApprox a b n l ≤
        max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) • (1 : ContDiffIcc a b n) := by
  have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hl0 : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hle : ∀ t : Set.Icc a b,
      |absApprox a b n m t - absApprox a b n l t| ≤
        max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) := fun t ↦
    abs_sqrt_sq_add_sq_sub_le _ _ _ (sq_nonneg _) hm0 hl0
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using (abs_le.mp (hle t)).1
  · simpa using (abs_le.mp (hle t)).2

/-- `ContDiffIcc.absApprox` is `1`-relatively-uniformly Cauchy in `ContDiffIcc a b n`. -/
theorem absApprox_ruCauchy (a b : ℝ) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
      -(ε • (1 : ContDiffIcc a b n)) ≤ absApprox a b n m - absApprox a b n l ∧
        absApprox a b n m - absApprox a b n l ≤ ε • (1 : ContDiffIcc a b n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm l hl ↦ ?_⟩
  have hmax : max (((m + 1 : ℕ) : ℝ)⁻¹) (((l + 1 : ℕ) : ℝ)⁻¹) ≤ ε := by
    refine max_le ?_ ?_
    · have hm1 : (N : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      exact (inv_anti₀ (by positivity) hm1).trans (by simpa [one_div] using hN.le)
    · have hl1 : (N : ℝ) + 1 ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hl
      exact (inv_anti₀ (by positivity) hl1).trans (by simpa [one_div] using hN.le)
  obtain ⟨hlo, hhi⟩ := absApprox_sub_bound a b n m l
  refine ⟨?_, ?_⟩
  · exact (neg_le_neg (smul_le_smul_of_nonneg_right hmax zero_le_one)).trans hlo
  · exact hhi.trans (smul_le_smul_of_nonneg_right hmax zero_le_one)

/-- For `1 ≤ n` and `a < b`, `ContDiffIcc.absApprox` has no relative-uniform limit in
`ContDiffIcc a b n` with respect to any regulator `w`. -/
theorem not_exists_ruLimit_absApprox (hn : 1 ≤ n) (hab : a < b) :
    ¬ ∃ g w : ContDiffIcc a b n, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      -(ε • w) ≤ absApprox a b n m - g ∧ absApprox a b n m - g ≤ ε • w := by
  rintro ⟨g, w, hlim⟩
  let c : ℝ := (a + b) / 2
  have hc_ioo : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hpt : ∀ t : Set.Icc a b, g t = |t.val - c| := fun t ↦ by
    have h1 : Tendsto (fun m ↦ absApprox a b n m t) atTop (𝓝 (g t)) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      let ε : ℝ := δ / (2 * (|w t| + 1))
      obtain ⟨N, hN⟩ := hlim ε (by positivity)
      refine ⟨N, fun m hm ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hN m hm
      have hlo_t : -(ε * w t) ≤ absApprox a b n m t - g t := by simpa using hlo t
      have hhi_t : absApprox a b n m t - g t ≤ ε * w t := by simpa using hhi t
      have hw0 : 0 ≤ w t := by
        have h2 : -(ε * w t) ≤ ε * w t := hlo_t.trans hhi_t
        have hε : 0 < ε := by positivity
        nlinarith
      have habs : |absApprox a b n m t - g t| ≤ ε * |w t| := by
        rw [abs_of_nonneg hw0]
        exact abs_le.mpr ⟨hlo_t, hhi_t⟩
      have hlt : ε * |w t| < δ := by
        have hdiv : |w t| / (|w t| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hmul : ε * |w t| = (δ / 2) * (|w t| / (|w t| + 1)) := by
          dsimp [ε]
          field_simp
        rw [hmul]
        calc (δ / 2) * (|w t| / (|w t| + 1)) < (δ / 2) * 1 :=
              mul_lt_mul_of_pos_left hdiv (half_pos hδ)
          _ < δ := by linarith
      simpa [Real.dist_eq] using habs.trans_lt hlt
    have h2 : Tendsto (fun m ↦ absApprox a b n m t) atTop (𝓝 |t.val - c|) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun m hm ↦ ?_⟩
      have hdiff : |absApprox a b n m t - (|t.val - c|)| ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have hle := abs_sqrt_sq_add_sq_sub_le ((t.val - c) ^ 2) (((m + 1 : ℕ) : ℝ)⁻¹) 0
          (sq_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)) le_rfl
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          max_eq_left (inv_nonneg.mpr (Nat.cast_nonneg _))] at hle
        simpa [absApprox_apply, c] using hle
      have hm1 : (N : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
      have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < δ :=
        (inv_anti₀ (by positivity) hm1).trans_lt (by simpa [one_div] using hN)
      simpa [Real.dist_eq] using hdiff.trans_lt hlt
    exact tendsto_nhds_unique h1 h2
  have hdiff_g : DifferentiableAt ℝ g.extend (0 + c) := by
    rw [zero_add]
    exact (g.contDiffOn_extend.contDiffAt (Icc_mem_nhds hc_ioo.1 hc_ioo.2)).differentiableAt
      (by exact_mod_cast (Nat.succ_le_iff.mp hn).ne')
  have hev : (fun t : ℝ ↦ g.extend (t + c)) =ᶠ[𝓝 0] abs := by
    have hnhds : (fun t : ℝ ↦ t + c) ⁻¹' Set.Icc a b ∈ 𝓝 (0 : ℝ) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using Icc_mem_nhds hc_ioo.1 hc_ioo.2)
    filter_upwards [hnhds] with t ht
    rw [g.extend_apply_of_mem ht, hpt ⟨t + c, ht⟩]
    simp [c]
  have hdiff_comp : DifferentiableAt ℝ (fun t : ℝ ↦ g.extend (t + c)) 0 :=
    hdiff_g.comp (0 : ℝ) (differentiableAt_id.add_const c)
  have hdiff_abs : DifferentiableAt ℝ abs (0 : ℝ) :=
    hdiff_comp.congr_of_eventuallyEq hev.symm
  exact not_differentiableAt_abs_zero hdiff_abs

/-- For `1 ≤ n` and `a < b`, `ContDiffIcc.absApprox` is sup-norm Cauchy (`derivBound 0`) yet has
no sup-norm limit in `ContDiffIcc a b n`. -/
theorem not_exists_supLimit_absApprox (hn : 1 ≤ n) (hab : a < b) :
    ¬ ∃ g : ContDiffIcc a b n,
      Tendsto (fun m ↦ derivBound 0 (absApprox a b n m - g)) atTop (𝓝 0) := by
  rintro ⟨g, hlim⟩
  refine not_exists_ruLimit_absApprox hn hab ⟨g, 1, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  have hm_lt : derivBound 0 (absApprox a b n m - g) < ε := by
    have h1 := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (derivBound_nonneg 0 _)] at h1
  have hbound : ∀ t : Set.Icc a b, |absApprox a b n m t - g t| ≤ ε := fun t ↦ by
    have h1 : |absApprox a b n m t - g t| ≤ derivBound 0 (absApprox a b n m - g) := by
      simpa only [Real.norm_eq_abs, _root_.ContDiffIcc.sub_apply] using
        norm_apply_le_derivBound (absApprox a b n m - g) t
    exact h1.trans hm_lt.le
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using (abs_le.mp (hbound t)).1
  · simpa using (abs_le.mp (hbound t)).2

end OrderAndCones

end ContDiffIcc

end NormedSpace
