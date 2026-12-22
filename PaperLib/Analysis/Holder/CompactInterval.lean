module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Higher-Order Smooth and Hölder Spaces on Compact Intervals

Canonical Banach spaces $C^k([a, b]; F)$ (`Analysis.IntervalCkSpace`) and
$C^{k,\kappa}([a, b]; F)$ (`Analysis.IntervalCkHolderSpace`) on compact intervals $[a, b] \subseteq
\mathbb{R}$ valued in a real normed vector space $F$, together with Arzelà–Ascoli compactness for
bounded subsets of $C^{k,\kappa}([a, b]; F)$ in $C^k([a, b]; F)$ when $0 < \kappa$ and $F$ is
proper. Arbitrary endpoints $a, b \in \mathbb{R}$ are supported uniformly without `[Fact (a < b)]`
by extending functions outside $[a, b]$ by zero (`Analysis.extendIcc`) and setting higher
derivative fields ($j > 0$) to `iteratedDerivWithin j (extendIcc a b f) (Set.Icc a b)` for
$a < b$ and $0$ for $b \le a$.

## Main declarations

* `Analysis.extendIcc`: zero-extension of a function on `Set.Icc a b` to `ℝ`.
* `Analysis.IntervalCkSpace`: Banach space $C^k([a, b]; F)$ normed by
  $\sum_{j=0}^k \|f^{(j)}\|_{\infty}$ via linear isometric embedding into `PiLp 1`.
* `Analysis.IntervalCkSpace.derivContinuousMap`, `Analysis.IntervalCkSpace.toJetLIE`,
  `Analysis.IntervalCkSpace.instCompleteSpace`, `Analysis.IntervalCkSpace.ofContDiffOn`,
  `Analysis.IntervalCkSpace.derivContinuousMapL`, `Analysis.IntervalCkSpace.evalCLM`,
  `Analysis.IntervalCkSpace.toLowerOrderL`, `Analysis.IntervalCkSpace.isClosed_eval_mem`,
  `Analysis.IntervalCkSpace.isClosed_eval_add_mem`: derivative fields, completeness, constructors,
  continuous linear maps, and closed evaluation constraints.
* `Analysis.IntervalCkHolderSpace`: Banach space $C^{k,\kappa}([a, b]; F)$ normed by
  $\sum_{j=0}^k \|f^{(j)}\|_{\infty} + [f^{(k)}]_{\kappa}$.
* `Analysis.IntervalCkHolderSpace.topDerivHolder`, `Analysis.IntervalCkHolderSpace.toIntervalCkL`,
  `Analysis.IntervalCkHolderSpace.evalCLM`, `Analysis.IntervalCkHolderSpace.ofContDiffOnSucc`:
  canonical operators and $C^{k+1} \hookrightarrow C^{k,\kappa}$ inclusion for $\kappa \le 1$.
* `Analysis.IntervalCkHolderSpace.isCompact_image_closedBall`: Arzelà–Ascoli compactness of closed
  balls of $C^{k,\kappa}([a, b]; F)$ in $C^k([a, b]; F)$ for $0 < \kappa$ and `[ProperSpace F]`.
* `Analysis.IntervalCkHolderSpace.quarticC3Half_witness`,
  `Analysis.IntervalCkHolderSpace.not_isCompact_closedBall_zero`: quartic non-vacuity witness on
  $[0, 1]$ and sharpness counterexample at $\kappa = 0$.

## References

* Siddhartha Ganguly, Vaibhav Upadhyay, Kenji Kashima, Debasish Chatterjee, *Constrained minmax
  density transportation for linear parabolic PDEs: a numerical optimal control perspective*,
  arXiv:2608.19170 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace Analysis

open TauCeti

/-! ### 1. Zero Extension from a Closed Interval -/

section ExtendIcc
/-- Zero-extension of a function defined on `Set.Icc a b` to all of `ℝ`. -/
def extendIcc {F : Type*} [Zero F] (a b : ℝ) (f : Set.Icc a b → F) (t : ℝ) : F :=
  if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0

/-- Definitional formula for `Analysis.extendIcc`. -/
theorem extendIcc_def {F : Type*} [Zero F] (a b : ℝ) (f : Set.Icc a b → F) (t : ℝ) :
    extendIcc a b f t = if ht : t ∈ Set.Icc a b then f ⟨t, ht⟩ else 0 := rfl

@[simp, grind =] theorem extendIcc_of_mem {F : Type*} [Zero F] {a b : ℝ} (f : Set.Icc a b → F)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : extendIcc a b f t = f ⟨t, ht⟩ := by simp [extendIcc, ht]

@[simp, grind =] theorem extendIcc_of_notMem {F : Type*} [Zero F] {a b : ℝ} (f : Set.Icc a b → F)
    {t : ℝ} (ht : t ∉ Set.Icc a b) : extendIcc a b f t = 0 := by simp [extendIcc, ht]

@[simp] theorem extendIcc_zero {F : Type*} [Zero F] (a b : ℝ) :
    extendIcc a b (0 : Set.Icc a b → F) = 0 := by
  funext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

@[simp] theorem extendIcc_add {F : Type*} [AddZeroClass F] (a b : ℝ) (f g : Set.Icc a b → F) :
    extendIcc a b (f + g) = extendIcc a b f + extendIcc a b g := by
  funext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

@[simp] theorem extendIcc_neg {F : Type*} [AddGroup F] (a b : ℝ) (f : Set.Icc a b → F) :
    extendIcc a b (-f) = -extendIcc a b f := by
  funext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

@[simp] theorem extendIcc_sub {F : Type*} [AddGroup F] (a b : ℝ) (f g : Set.Icc a b → F) :
    extendIcc a b (f - g) = extendIcc a b f - extendIcc a b g := by
  funext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

@[simp] theorem extendIcc_smul {F : Type*} [Zero F] [SMulZeroClass ℝ F] (a b : ℝ) (c : ℝ)
    (f : Set.Icc a b → F) : extendIcc a b (c • f) = c • extendIcc a b f := by
  funext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
end ExtendIcc

private theorem continuous_eval_continuousMap {a b : ℝ} {F : Type*} [NormedAddCommGroup F]
    (x : Set.Icc a b) : Continuous (fun c : C(Set.Icc a b, F) ↦ c x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by
    simpa using ContinuousMap.dist_apply_le_dist x).continuous

private theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C κ : ℝ≥0} {f : X → Y} (h : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y ^ (κ : ℝ)) :
    HolderWith C κ f := fun x y ↦ by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg κ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-! ### 2. The Banach Space `C^k([a, b]; F)` (`IntervalCkSpace`) -/

/-- The space `C^k([a, b]; F)` of `k`-times continuously differentiable functions on `[a, b]`
valued in a real normed vector space `F`, equipped with the `ℓ¹` jet norm
`∑ j : Fin (k + 1), ‖f.derivContinuousMap j‖`. -/
@[ext]
structure IntervalCkSpace (k : ℕ) (a b : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying continuous map on `[a, b]`. -/
  toContinuousMap : C(Set.Icc a b, F)
  /-- `k`-fold continuous differentiability on `[a, b]` of the zero-extension. -/
  contDiffOn : ContDiffOn ℝ k (extendIcc a b toContinuousMap) (Set.Icc a b)

namespace IntervalCkSpace

section Algebra
variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coercion of `IntervalCkSpace` elements to functions `[a, b] → F`. -/
instance : FunLike (IntervalCkSpace k a b F) (Set.Icc a b) F where
  coe f := f.toContinuousMap
  coe_injective _ _ h := IntervalCkSpace.ext (DFunLike.coe_injective h)

@[simp] theorem toContinuousMap_eq (f : IntervalCkSpace k a b F) :
    (f.toContinuousMap : Set.Icc a b → F) = f := rfl

/-- `IntervalCkSpace` is determined by its underlying continuous map. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : IntervalCkSpace k a b F → C(Set.Icc a b, F)) :=
  fun _ _ h ↦ IntervalCkSpace.ext h

/-- Pointwise zero element of `IntervalCkSpace`. -/
instance : Zero (IntervalCkSpace k a b F) :=
  ⟨0, by rw [FunLike.coe_zero, extendIcc_zero]; exact contDiffOn_const⟩

/-- Pointwise addition on `IntervalCkSpace`. -/
instance : Add (IntervalCkSpace k a b F) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap + g.toContinuousMap, by
    rw [FunLike.coe_add, extendIcc_add]; exact f.contDiffOn.add g.contDiffOn⟩⟩

/-- Pointwise negation on `IntervalCkSpace`. -/
instance : Neg (IntervalCkSpace k a b F) :=
  ⟨fun f ↦ ⟨-f.toContinuousMap, by
    rw [FunLike.coe_neg, extendIcc_neg]; exact f.contDiffOn.neg⟩⟩

/-- Pointwise subtraction on `IntervalCkSpace`. -/
instance : Sub (IntervalCkSpace k a b F) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap - g.toContinuousMap, by
    rw [FunLike.coe_sub, extendIcc_sub]; exact f.contDiffOn.sub g.contDiffOn⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `IntervalCkSpace`. -/
instance : SMul ℝ (IntervalCkSpace k a b F) :=
  ⟨fun c f ↦ ⟨c • f.toContinuousMap, by
    rw [FunLike.coe_smul, extendIcc_smul]; exact f.contDiffOn.const_smul c⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `IntervalCkSpace`. -/
instance : SMul ℕ (IntervalCkSpace k a b F) :=
  ⟨fun n f ↦ ⟨n • f.toContinuousMap, by
    have h : (⇑(n • f.toContinuousMap) : Set.Icc a b → F) = (n : ℝ) • ⇑f.toContinuousMap := by
      ext x; simp [Nat.cast_smul_eq_nsmul]
    rw [h, extendIcc_smul]; exact f.contDiffOn.const_smul (n : ℝ)⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `IntervalCkSpace`. -/
instance : SMul ℤ (IntervalCkSpace k a b F) :=
  ⟨fun z f ↦ ⟨z • f.toContinuousMap, by
    have h : (⇑(z • f.toContinuousMap) : Set.Icc a b → F) = (z : ℝ) • ⇑f.toContinuousMap := by
      ext x; simp [Int.cast_smul_eq_zsmul]
    rw [h, extendIcc_smul]; exact f.contDiffOn.const_smul (z : ℝ)⟩⟩

@[simp] theorem toContinuousMap_zero : (0 : IntervalCkSpace k a b F).toContinuousMap = 0 := rfl

@[simp] theorem toContinuousMap_add (f g : IntervalCkSpace k a b F) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_neg (f : IntervalCkSpace k a b F) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

@[simp] theorem toContinuousMap_sub (f g : IntervalCkSpace k a b F) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_smul (c : ℝ) (f : IntervalCkSpace k a b F) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

@[simp] theorem coe_zero : ⇑(0 : IntervalCkSpace k a b F) = 0 := rfl

@[simp] theorem coe_add (f g : IntervalCkSpace k a b F) : ⇑(f + g) = f + g := rfl

@[simp] theorem coe_neg (f : IntervalCkSpace k a b F) : ⇑(-f) = -f := rfl

@[simp] theorem coe_sub (f g : IntervalCkSpace k a b F) : ⇑(f - g) = f - g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : IntervalCkSpace k a b F) : ⇑(c • f) = c • ⇑f := rfl

@[simp] theorem zero_apply (x : Set.Icc a b) : (0 : IntervalCkSpace k a b F) x = 0 := rfl

@[simp] theorem add_apply (f g : IntervalCkSpace k a b F) (x : Set.Icc a b) :
    (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : IntervalCkSpace k a b F) (x : Set.Icc a b) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : IntervalCkSpace k a b F) (x : Set.Icc a b) :
    (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : IntervalCkSpace k a b F) (x : Set.Icc a b) :
    (c • f) x = c • f x := rfl

/-- Additive commutative group structure on `IntervalCkSpace k a b F`. -/
instance : AddCommGroup (IntervalCkSpace k a b F) :=
  Function.Injective.addCommGroup toContinuousMap toContinuousMap_injective
    toContinuousMap_zero toContinuousMap_add toContinuousMap_neg toContinuousMap_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `IntervalCkSpace k a b F`. -/
instance : Module ℝ (IntervalCkSpace k a b F) :=
  Function.Injective.module ℝ
    ({ toFun := toContinuousMap, map_zero' := toContinuousMap_zero,
       map_add' := toContinuousMap_add } : IntervalCkSpace k a b F →+ C(Set.Icc a b, F))
    toContinuousMap_injective toContinuousMap_smul
end Algebra

section Deriv
variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `j`-th derivative function of `f : IntervalCkSpace k a b F` on `[a, b]`.
Guarding `j.1 ≠ 0` by `a < b` ensures continuity and linearity for all `a, b : ℝ`. -/
def derivFun (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) (x : Set.Icc a b) : F :=
  if j.val = 0 then f x
  else if a < b then iteratedDerivWithin j.val (extendIcc a b f.toContinuousMap) (Set.Icc a b) x
  else 0

/-- The `j`-th derivative function `f.derivFun j` is continuous on `[a, b]`. -/
theorem continuous_derivFun (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    Continuous (f.derivFun j) := by
  by_cases hj : j.val = 0
  · exact f.toContinuousMap.continuous.congr fun x ↦ by simp [derivFun, hj]
  · by_cases hab : a < b
    · have hcont : ContinuousOn
          (iteratedDerivWithin j.val (extendIcc a b f.toContinuousMap) (Set.Icc a b))
          (Set.Icc a b) :=
        f.contDiffOn.continuousOn_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) (uniqueDiffOn_Icc hab)
      exact (continuousOn_iff_continuous_domRestrict.mp hcont).congr fun x ↦ by
        simp only [derivFun, hj, hab, ↓reduceIte]; rfl
    · exact (continuous_const (y := (0 : F))).congr fun x ↦ by simp [derivFun, hj, hab]

/-- The `j`-th derivative of `f : IntervalCkSpace k a b F`, bundled as a continuous map on
`[a, b]`. -/
def derivContinuousMap (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) : C(Set.Icc a b, F) :=
  ⟨f.derivFun j, f.continuous_derivFun j⟩

@[simp, grind =] theorem derivContinuousMap_apply (f : IntervalCkSpace k a b F)
    (j : Fin (k + 1)) (x : Set.Icc a b) : f.derivContinuousMap j x = f.derivFun j x := rfl

@[simp] theorem derivContinuousMap_zero (f : IntervalCkSpace k a b F) :
    f.derivContinuousMap 0 = f.toContinuousMap := by ext x; simp [derivFun]

private theorem derivFun_eq_iteratedDerivWithin {f : IntervalCkSpace k a b F} (hab : a < b)
    (j : Fin (k + 1)) (x : Set.Icc a b) :
    f.derivFun j x =
      iteratedDerivWithin j.val (extendIcc a b f.toContinuousMap) (Set.Icc a b) x := by
  by_cases hj : j.val = 0 <;> simp [derivFun, hj, hab, iteratedDerivWithin_zero]

@[simp] theorem zero_derivContinuousMap (j : Fin (k + 1)) :
    (0 : IntervalCkSpace k a b F).derivContinuousMap j = 0 := by
  ext x; by_cases hj : j.val = 0; · simp [derivFun, hj]
  · by_cases hab : a < b <;> simp [derivFun, hj, hab]

@[simp] theorem derivContinuousMap_add (f g : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    (f + g).derivContinuousMap j = f.derivContinuousMap j + g.derivContinuousMap j := by
  ext x; by_cases hj : j.val = 0; · simp [derivFun, hj]
  · by_cases hab : a < b
    · simp only [derivContinuousMap_apply, derivFun, hj, ↓reduceIte, hab,
        toContinuousMap_add, FunLike.coe_add, extendIcc_add, _root_.add_apply]
      exact iteratedDerivWithin_add x.property (uniqueDiffOn_Icc hab)
        (f.contDiffOn.of_le (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) x.val x.property)
        (g.contDiffOn.of_le (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) x.val x.property)
    · simp [derivFun, hj, hab]

@[simp] theorem derivContinuousMap_neg (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    (-f).derivContinuousMap j = -f.derivContinuousMap j := by
  ext x; by_cases hj : j.val = 0; · simp [derivFun, hj]
  · by_cases hab : a < b <;> simp [derivFun, hj, hab]

@[simp] theorem derivContinuousMap_sub (f g : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    (f - g).derivContinuousMap j = f.derivContinuousMap j - g.derivContinuousMap j := by
  rw [sub_eq_add_neg, sub_eq_add_neg, derivContinuousMap_add, derivContinuousMap_neg]

@[simp] theorem derivContinuousMap_smul (c : ℝ) (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    (c • f).derivContinuousMap j = c • f.derivContinuousMap j := by
  ext x; by_cases hj : j.val = 0; · simp [derivFun, hj]
  · by_cases hab : a < b <;> simp [derivFun, hj, hab]
end Deriv

section Normed
variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `ℓ¹` jet norm on `IntervalCkSpace k a b F`. -/
instance instNorm : Norm (IntervalCkSpace k a b F) where
  norm f := ∑ j : Fin (k + 1), ‖f.derivContinuousMap j‖

/-- The `C^k([a, b]; F)` norm equals `∑ j : Fin (k + 1), ‖f.derivContinuousMap j‖`. -/
theorem norm_eq (f : IntervalCkSpace k a b F) :
    ‖f‖ = ∑ j : Fin (k + 1), ‖f.derivContinuousMap j‖ := rfl

/-- Normed additive commutative group structure on `IntervalCkSpace k a b F`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (IntervalCkSpace k a b F) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      norm_smul := fun (c : ℝ) f ↦ by
        simp only [norm_eq, derivContinuousMap_smul, norm_smul, Finset.mul_sum]
      norm_triangle := fun f g ↦
        (Finset.sum_le_sum fun j _ ↦ by
          rw [derivContinuousMap_add]; exact norm_add_le _ _).trans_eq Finset.sum_add_distrib
      norm_eq_zero_iff := fun f ↦ by
        simp only [norm_eq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _,
          Finset.mem_univ, forall_const, norm_eq_zero]
        exact ⟨fun h ↦ IntervalCkSpace.ext (by simpa using h 0), fun h j ↦ by simp [h]⟩ }

/-- Real normed vector space structure on `IntervalCkSpace k a b F`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (IntervalCkSpace k a b F) where
  norm_smul_le c f := by
    simp only [norm_eq, derivContinuousMap_smul, norm_smul, Finset.mul_sum, le_refl]

/-- The `ℓ¹` jet embedding `IntervalCkSpace k a b F →ₗᵢ[ℝ] PiLp 1 fun _ ↦ C(Set.Icc a b, F)`. -/
def toJetLIE :
    IntervalCkSpace k a b F →ₗᵢ[ℝ] PiLp 1 fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F) where
  toFun f := WithLp.toLp 1 f.derivContinuousMap
  map_add' f g := by ext j x; simp
  map_smul' c f := by ext j x; simp
  norm_map' f := by rw [PiLp.norm_eq_of_L1, norm_eq]; simp

@[simp] theorem toJetLIE_apply (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    toJetLIE f j = f.derivContinuousMap j := rfl

/-- Each derivative field is bounded in uniform norm by the `C^k([a, b]; F)` norm. -/
theorem norm_derivContinuousMap_le (f : IntervalCkSpace k a b F) (j : Fin (k + 1)) :
    ‖f.derivContinuousMap j‖ ≤ ‖f‖ :=
  Finset.single_le_sum (fun i _ ↦ norm_nonneg (f.derivContinuousMap i)) (Finset.mem_univ j)

/-- The underlying continuous map is bounded in uniform norm by the `C^k([a, b]; F)` norm. -/
theorem norm_toContinuousMap_le (f : IntervalCkSpace k a b F) : ‖f.toContinuousMap‖ ≤ ‖f‖ := by
  simpa only [derivContinuousMap_zero] using f.norm_derivContinuousMap_le 0

/-- Every pointwise value on `[a, b]` is bounded in norm by the `C^k([a, b]; F)` norm. -/
theorem norm_apply_le (f : IntervalCkSpace k a b F) (x : Set.Icc a b) : ‖f x‖ ≤ ‖f‖ :=
  (f.toContinuousMap.norm_coe_le_norm x).trans f.norm_toContinuousMap_le

/-- Every derivative field of order `j < k` is globally Lipschitz on `[a, b]` with Lipschitz
constant `‖f.derivContinuousMap ⟨j.1 + 1, _⟩‖₊`. -/
theorem lipschitzWith_derivContinuousMap (f : IntervalCkSpace k a b F) {j : Fin (k + 1)}
    (hj : j.val < k) :
    LipschitzWith ‖f.derivContinuousMap ⟨j.val + 1, Nat.succ_lt_succ hj⟩‖₊
      (f.derivContinuousMap j) := by
  let j' : Fin (k + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj⟩
  rcases lt_or_ge a b with hab | hba
  · let G : ℝ → F := extendIcc a b f.toContinuousMap
    have hcont_j : ContinuousOn (iteratedDerivWithin j.val G (Set.Icc a b)) (Set.Icc a b) :=
      f.contDiffOn.continuousOn_iteratedDerivWithin (by exact_mod_cast hj.le) (uniqueDiffOn_Icc hab)
    have hcont_j' : ContinuousOn (iteratedDerivWithin (j.val + 1) G (Set.Icc a b)) (Set.Icc a b) :=
      f.contDiffOn.continuousOn_iteratedDerivWithin
        (by exact_mod_cast Nat.succ_le_of_lt hj) (uniqueDiffOn_Icc hab)
    have hd_within : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (iteratedDerivWithin j.val G (Set.Icc a b))
          (iteratedDerivWithin (j.val + 1) G (Set.Icc a b) t) (Set.Icc a b) t := fun t ht ↦
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn hcont_j hcont_j'
        (fun y hy ↦ f.contDiffOn.hasDerivAt_iteratedDerivWithin
          (by exact_mod_cast hj) (Icc_mem_nhds hy.1 hy.2)) ht
    have hbound : ∀ t ∈ Set.Icc a b,
        ‖iteratedDerivWithin (j.val + 1) G (Set.Icc a b) t‖₊ ≤ ‖f.derivContinuousMap j'‖₊ := by
      intro t ht
      have heq : iteratedDerivWithin (j.val + 1) G (Set.Icc a b) t =
          f.derivContinuousMap j' ⟨t, ht⟩ := by
        symm; simpa [derivContinuousMap_apply, j', G] using
          derivFun_eq_iteratedDerivWithin hab j' ⟨t, ht⟩
      rw [heq]; exact (f.derivContinuousMap j').norm_coe_le_norm ⟨t, ht⟩
    have hlipOn := (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd_within hbound
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [derivContinuousMap_apply, derivFun_eq_iteratedDerivWithin hab j x,
      derivContinuousMap_apply, derivFun_eq_iteratedDerivWithin hab j y]
    exact hlipOn.dist_le_mul x.val x.property y.val y.property
  · exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [Subtype.ext (subsingleton_Icc_of_ge hba x.property y.property)]
end Normed

section Complete
variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of `IntervalCkSpace k a b F` under `toJetLIE` is closed in
`PiLp 1 fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F)`. -/
theorem isClosed_range_toJet :
    IsClosed (Set.range (toJetLIE (k := k) (a := a) (b := b) (F := F))) := by
  rw [← isSeqClosed_iff_isClosed]; rintro u L hu hlim; choose f_seq hf_eq using hu
  have hf_lim : ∀ j : Fin (k + 1),
      Tendsto (fun n ↦ (f_seq n).derivContinuousMap j) atTop (𝓝 (L j)) := fun j ↦
    (((PiLp.continuous_apply 1 (fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F)) j).tendsto L).comp
      hlim).congr fun n ↦ (congrArg (fun x : PiLp 1 _ ↦ x j) (hf_eq n)).symm
  rcases lt_or_ge a b with hab | hba
  · let J : ℕ → ℝ → F := fun j t ↦
      if hj : j < k + 1 then extendIcc a b (L ⟨j, hj⟩) t else 0
    have hJ_cont : ∀ j ≤ k, ContinuousOn (J j) (Set.Icc a b) := fun j hj ↦ by
      rw [continuousOn_iff_continuous_domRestrict]; have hj_lt : j < k + 1 := Nat.lt_succ_of_le hj
      refine (L ⟨j, hj_lt⟩).continuous.congr fun x ↦ ?_
      dsimp [Set.domRestrict, J]; rw [dite_eq_left hj_lt, extendIcc_of_mem _ x.property]
    have hunif : ∀ i (hi : i < k + 1),
        TendstoUniformlyOn (fun n t ↦ extendIcc a b ((f_seq n).derivContinuousMap ⟨i, hi⟩) t)
          (J i) atTop (Set.Ioo a b) := by
      intro i hi; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp (hf_lim ⟨i, hi⟩)) ε hε] with n hn t ht
      have hmem : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
      dsimp [J]; rw [dite_eq_left hi, extendIcc_of_mem _ hmem, extendIcc_of_mem _ hmem]
      exact (ContinuousMap.dist_apply_le_dist (f := L _)
        (g := (f_seq n).derivContinuousMap _) ⟨t, hmem⟩).trans_lt (by simpa [dist_comm] using hn)
    have hJ_deriv : ∀ j < k, ∀ x ∈ Set.Ioo a b, HasDerivAt (J j) (J (j + 1) x) x := by
      intro j hj x hx
      have hderiv_n : ∀ n, ∀ y ∈ Set.Ioo a b,
          HasDerivAt (fun t ↦ extendIcc a b ((f_seq n).derivContinuousMap ⟨j, by omega⟩) t)
            (extendIcc a b ((f_seq n).derivContinuousMap ⟨j + 1, by omega⟩) y) y := by
        intro n y hy; let gn := extendIcc a b (f_seq n).toContinuousMap
        have hgn : HasDerivAt (iteratedDerivWithin j gn (Set.Icc a b))
            (iteratedDerivWithin (j + 1) gn (Set.Icc a b) y) y :=
          (f_seq n).contDiffOn.hasDerivAt_iteratedDerivWithin
            (by exact_mod_cast hj) (Icc_mem_nhds hy.1 hy.2)
        have hev : (fun t ↦ extendIcc a b ((f_seq n).derivContinuousMap ⟨j, by omega⟩) t)
            =ᶠ[𝓝 y] iteratedDerivWithin j gn (Set.Icc a b) := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
          have hmem : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
          simp only [extendIcc_of_mem _ hmem, derivContinuousMap_apply]
          exact derivFun_eq_iteratedDerivWithin hab ⟨j, by omega⟩ ⟨t, hmem⟩
        have hy_val : extendIcc a b ((f_seq n).derivContinuousMap ⟨j + 1, by omega⟩) y =
            iteratedDerivWithin (j + 1) gn (Set.Icc a b) y := by
          have hmem : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
          simp only [extendIcc_of_mem _ hmem, derivContinuousMap_apply]
          exact derivFun_eq_iteratedDerivWithin hab ⟨j + 1, by omega⟩ ⟨y, hmem⟩
        rw [hy_val]; exact hgn.congr_of_eventuallyEq hev
      exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo
        (hunif (j + 1) (Nat.succ_lt_succ hj)).tendstoLocallyUniformlyOn
        (Eventually.of_forall hderiv_n)
        (fun y hy ↦ (hunif j (Nat.lt_succ_of_lt hj)).tendsto_at hy) hx
    have hzero : Set.EqOn (J 0) (extendIcc a b (L 0)) (Set.Icc a b) := fun t _ ↦ by simp [J]
    refine ⟨⟨L 0, TauCeti.contDiffOn_Icc_of_continuous_jet hzero hJ_cont hJ_deriv⟩, ?_⟩
    ext j x; rw [toJetLIE_apply, derivContinuousMap_apply]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq; simp [derivFun]; rfl
    · simp only [derivFun, hj0, ↓reduceIte, hab]
      have heq := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet
        hab hzero hJ_cont hJ_deriv (Nat.lt_succ_iff.mp j.isLt) x.property
      dsimp [J] at heq; simp only [j.isLt, ↓reduceIte,
        extendIcc_of_mem _ x.property] at heq; exact heq
  · have hcontDiff : ContDiffOn ℝ k (extendIcc a b (L 0)) (Set.Icc a b) := fun x hx ↦ by
      let g : ℝ → F := extendIcc a b (L 0); change ContDiffWithinAt ℝ k g (Set.Icc a b) x
      rw [(subsingleton_Icc_of_ge hba).eq_singleton_of_mem hx]; exact contDiffWithinAt_singleton
    refine ⟨⟨L 0, hcontDiff⟩, ?_⟩; ext j x; rw [toJetLIE_apply, derivContinuousMap_apply]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq; simp [derivFun]; rfl
    · have hzero_seq : ∀ n, (f_seq n).derivContinuousMap j = 0 := fun n ↦ by
        ext y; simp [derivFun, hj0, hba]
      have hLj : L j = 0 := tendsto_nhds_unique (hf_lim j)
        (by simpa only [hzero_seq] using tendsto_const_nhds)
      simp [derivFun, hj0, hba, hLj]

/-- `IntervalCkSpace k a b F` is a Banach space whenever `F` is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (IntervalCkSpace k a b F) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
      (toJetLIE.isometry.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨f, hf⟩ := isClosed_range_toJet.mem_of_tendsto hL
      (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
    refine ⟨f, ?_⟩; rw [tendsto_iff_dist_tendsto_zero] at hL ⊢; rw [← hf] at hL
    exact hL.congr fun n ↦ toJetLIE.isometry.dist_eq (u n) f
end Complete

section ConstructorsAndMaps
variable {k : ℕ} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct an element of `IntervalCkSpace k a b F` from a function `g : ℝ → F` satisfying
`ContDiffOn ℝ k g (Set.Icc a b)`. -/
def ofContDiffOn (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b)) :
    IntervalCkSpace k a b F where
  toContinuousMap :=
    ⟨fun x ↦ g x.val, hg.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  contDiffOn := hg.congr fun _ ht ↦ extendIcc_of_mem _ ht

@[simp] theorem ofContDiffOn_apply (g : ℝ → F) (hg : ContDiffOn ℝ k g (Set.Icc a b))
    (x : Set.Icc a b) : ofContDiffOn g hg x = g x.val := rfl

/-- On a nondegenerate interval `a < b`, the `j`-th derivative field of `ofContDiffOn g hg`
agrees with `iteratedDerivWithin j.1 g (Set.Icc a b)`. -/
theorem derivContinuousMap_ofContDiffOn_apply (hab : a < b) (g : ℝ → F)
    (hg : ContDiffOn ℝ k g (Set.Icc a b)) (j : Fin (k + 1)) (x : Set.Icc a b) :
    (ofContDiffOn g hg).derivContinuousMap j x =
      iteratedDerivWithin j.val g (Set.Icc a b) x.val := by
  rw [derivContinuousMap_apply, derivFun_eq_iteratedDerivWithin hab j x]
  exact iteratedDerivWithin_congr (fun _ ht ↦ extendIcc_of_mem _ ht) x.property

/-- The `j`-th derivative field as a continuous `ℝ`-linear map
`IntervalCkSpace k a b F →L[ℝ] C(Set.Icc a b, F)` of norm at most `1`. -/
def derivContinuousMapL (j : Fin (k + 1)) : IntervalCkSpace k a b F →L[ℝ] C(Set.Icc a b, F) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.derivContinuousMap j, map_add' := fun f g ↦ derivContinuousMap_add f g j,
      map_smul' := fun c f ↦ derivContinuousMap_smul c f j }
    1 fun f ↦ by rw [one_mul]; exact f.norm_derivContinuousMap_le j

@[simp] theorem derivContinuousMapL_apply (j : Fin (k + 1)) (f : IntervalCkSpace k a b F) :
    derivContinuousMapL j f = f.derivContinuousMap j := rfl

/-- Point evaluation `f ↦ f x` as a continuous `ℝ`-linear map on `IntervalCkSpace k a b F`. -/
def evalCLM (x : Set.Icc a b) : IntervalCkSpace k a b F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x, map_add' := fun f g ↦ add_apply f g x,
      map_smul' := fun c f ↦ smul_apply c f x }
    1 fun f ↦ by rw [one_mul]; exact f.norm_apply_le x

@[simp] theorem evalCLM_apply (x : Set.Icc a b) (f : IntervalCkSpace k a b F) :
    evalCLM x f = f x := rfl

/-- Point evaluation has operator norm at most `1`. -/
theorem norm_evalCLM_le_one (x : Set.Icc a b) :
    ‖evalCLM (k := k) (a := a) (b := b) (F := F) x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem derivContinuousMap_mk_castLE {m k : ℕ} (hmk : m ≤ k) (f : IntervalCkSpace k a b F)
    (hm : ContDiffOn ℝ m (extendIcc a b f.toContinuousMap) (Set.Icc a b)) (j : Fin (m + 1)) :
    (⟨f.toContinuousMap, hm⟩ : IntervalCkSpace m a b F).derivContinuousMap j =
      f.derivContinuousMap (j.castLE (Nat.succ_le_succ hmk)) := by
  ext x; by_cases hj : j.val = 0
  · have hj' : (j.castLE (Nat.succ_le_succ hmk)).val = 0 := by simpa using hj
    simp only [derivContinuousMap_apply, derivFun, hj, hj', ↓reduceIte]; rfl
  · by_cases hab : a < b <;>
      simp only [derivContinuousMap_apply, derivFun, hj, ↓reduceIte, hab, Fin.val_castLE]

/-- Continuous `ℝ`-linear order-lowering inclusion
`IntervalCkSpace k a b F →L[ℝ] IntervalCkSpace m a b F` for `m ≤ k`, of operator norm at most
`1`. -/
def toLowerOrderL {m k : ℕ} (hmk : m ≤ k) :
    IntervalCkSpace k a b F →L[ℝ] IntervalCkSpace m a b F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.toContinuousMap, f.contDiffOn.of_le (by exact_mod_cast hmk)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, norm_eq, norm_eq]
      change ∑ j : Fin (m + 1), ‖(⟨f.toContinuousMap,
        f.contDiffOn.of_le (by exact_mod_cast hmk)⟩ : IntervalCkSpace m a b F).derivContinuousMap
          j‖ ≤ ∑ i : Fin (k + 1), ‖f.derivContinuousMap i‖
      let ι : Fin (m + 1) → Fin (k + 1) := fun j ↦ j.castLE (Nat.succ_le_succ hmk)
      simp_rw [derivContinuousMap_mk_castLE hmk f (f.contDiffOn.of_le (by exact_mod_cast hmk))]
      have hinj : Function.Injective ι :=
        fun i j h ↦ Fin.ext (by simpa [ι] using congrArg Fin.val h)
      rw [← Finset.sum_image (f := fun i ↦ ‖f.derivContinuousMap i‖)
        (fun x _ y _ hxy ↦ hinj hxy)]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg _

@[simp] theorem toContinuousMap_toLowerOrderL {m k : ℕ} (hmk : m ≤ k)
    (f : IntervalCkSpace k a b F) : (toLowerOrderL hmk f).toContinuousMap = f.toContinuousMap := rfl

@[simp] theorem toLowerOrderL_apply {m k : ℕ} (hmk : m ≤ k) (f : IntervalCkSpace k a b F)
    (x : Set.Icc a b) : toLowerOrderL hmk f x = f x := rfl

/-- Compatibility of derivative fields with `toLowerOrderL`. -/
theorem derivContinuousMap_toLowerOrderL {m k : ℕ} (hmk : m ≤ k)
    (f : IntervalCkSpace k a b F) (j : Fin (m + 1)) :
    (toLowerOrderL hmk f).derivContinuousMap j =
      f.derivContinuousMap (j.castLE (Nat.succ_le_succ hmk)) := by
  have hmem : ContDiffOn ℝ m (extendIcc a b f.toContinuousMap) (Set.Icc a b) :=
    f.contDiffOn.of_le (by exact_mod_cast hmk)
  rw [show toLowerOrderL hmk f = ⟨f.toContinuousMap, hmem⟩ from
    IntervalCkSpace.ext (toContinuousMap_toLowerOrderL hmk f)]
  exact derivContinuousMap_mk_castLE hmk f hmem j

/-- `toLowerOrderL` has operator norm at most `1`. -/
theorem norm_toLowerOrderL_le_one {m k : ℕ} (hmk : m ≤ k) :
    ‖toLowerOrderL (a := a) (b := b) (F := F) hmk‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- A closed set constraint on pointwise evaluation `f x ∈ S` defines a closed subset of
`IntervalCkSpace k a b F`. -/
theorem isClosed_eval_mem {S : Set F} (hS : IsClosed S) (x : Set.Icc a b) :
    IsClosed {f : IntervalCkSpace k a b F | f x ∈ S} :=
  hS.preimage (evalCLM (k := k) (a := a) (b := b) (F := F) x).continuous

/-- A closed set constraint on two-point sum evaluation `f x + f y ∈ S` defines a closed subset
of `IntervalCkSpace k a b F`. -/
theorem isClosed_eval_add_mem {S : Set F} (hS : IsClosed S) (x y : Set.Icc a b) :
    IsClosed {f : IntervalCkSpace k a b F | f x + f y ∈ S} :=
  hS.preimage
    (evalCLM (k := k) (a := a) (b := b) (F := F) x +
      evalCLM (k := k) (a := a) (b := b) (F := F) y).continuous

/-- A closed set constraint on two-point difference evaluation `f x - f y ∈ S` defines a closed
subset of `IntervalCkSpace k a b F`. -/
theorem isClosed_eval_sub_mem {S : Set F} (hS : IsClosed S) (x y : Set.Icc a b) :
    IsClosed {f : IntervalCkSpace k a b F | f x - f y ∈ S} :=
  hS.preimage
    (evalCLM (k := k) (a := a) (b := b) (F := F) x -
      evalCLM (k := k) (a := a) (b := b) (F := F) y).continuous
end ConstructorsAndMaps

end IntervalCkSpace

/-! ### 3. The Higher-Order Hölder Space `C^{k,κ}([a, b]; F)` (`IntervalCkHolderSpace`) -/

/-- The space `C^{k,κ}([a, b]; F)` of `k`-times continuously differentiable functions on `[a, b]`
whose `k`-th derivative is `κ`-Hölder on `[a, b]`, normed by
`∑ j : Fin (k + 1), ‖f.toIntervalCk.derivContinuousMap j‖ + nnHolderNorm κ (f^{(k)})`. -/
@[ext]
structure IntervalCkHolderSpace (k : ℕ) (κ : ℝ≥0) (a b : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying `C^k([a, b]; F)` function. -/
  toIntervalCk : IntervalCkSpace k a b F
  /-- Global `κ`-Hölder regularity of the top derivative field on `[a, b]`. -/
  memHolder_top : MemHolder κ (toIntervalCk.derivContinuousMap (Fin.last k))

namespace IntervalCkHolderSpace

private abbrev HolderJet (k : ℕ) (κ : ℝ≥0) (a b : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  WithLp 1 ((PiLp 1 fun _ : Fin k ↦ C(Set.Icc a b, F)) × HolderSpace κ (Set.Icc a b) F)

section Algebra
variable {k : ℕ} {κ : ℝ≥0} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coercion of `IntervalCkHolderSpace` elements to functions `[a, b] → F`. -/
instance : FunLike (IntervalCkHolderSpace k κ a b F) (Set.Icc a b) F where
  coe f := f.toIntervalCk
  coe_injective _ _ h := IntervalCkHolderSpace.ext (DFunLike.coe_injective h)

@[simp] theorem toIntervalCk_eq (f : IntervalCkHolderSpace k κ a b F) :
    (f.toIntervalCk : Set.Icc a b → F) = f := rfl

/-- `IntervalCkHolderSpace` is determined by its underlying `IntervalCkSpace` element. -/
theorem toIntervalCk_injective :
    Function.Injective (toIntervalCk : IntervalCkHolderSpace k κ a b F → IntervalCkSpace k a b F) :=
  fun _ _ h ↦ IntervalCkHolderSpace.ext h

/-- Pointwise zero element of `IntervalCkHolderSpace`. -/
instance : Zero (IntervalCkHolderSpace k κ a b F) :=
  ⟨0, by simpa only [IntervalCkSpace.zero_derivContinuousMap, FunLike.coe_zero] using
    memHolder_zero⟩

/-- Pointwise addition on `IntervalCkHolderSpace`. -/
instance : Add (IntervalCkHolderSpace k κ a b F) :=
  ⟨fun f g ↦ ⟨f.toIntervalCk + g.toIntervalCk, by
    simpa only [IntervalCkSpace.derivContinuousMap_add, FunLike.coe_add] using
      f.memHolder_top.add g.memHolder_top⟩⟩

/-- Pointwise negation on `IntervalCkHolderSpace`. -/
instance : Neg (IntervalCkHolderSpace k κ a b F) :=
  ⟨fun f ↦ ⟨-f.toIntervalCk, by
    have hneg : ((-f.toIntervalCk).derivContinuousMap (Fin.last k) : Set.Icc a b → F) =
        (-1 : ℝ) • ⇑(f.toIntervalCk.derivContinuousMap (Fin.last k)) := by ext x; simp
    rw [hneg]; exact f.memHolder_top.smul⟩⟩

/-- Pointwise subtraction on `IntervalCkHolderSpace`. -/
instance : Sub (IntervalCkHolderSpace k κ a b F) :=
  ⟨fun f g ↦ ⟨f.toIntervalCk - g.toIntervalCk, by
    have hsub : ((f.toIntervalCk - g.toIntervalCk).derivContinuousMap (Fin.last k) :
        Set.Icc a b → F) = ⇑(f.toIntervalCk.derivContinuousMap (Fin.last k)) +
          (-1 : ℝ) • ⇑(g.toIntervalCk.derivContinuousMap (Fin.last k)) := by
      ext x; simp [sub_eq_add_neg]
    rw [hsub]; exact f.memHolder_top.add g.memHolder_top.smul⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `IntervalCkHolderSpace`. -/
instance : SMul ℝ (IntervalCkHolderSpace k κ a b F) :=
  ⟨fun c f ↦ ⟨c • f.toIntervalCk, by
    simpa only [IntervalCkSpace.derivContinuousMap_smul, FunLike.coe_smul] using
      f.memHolder_top.smul⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `IntervalCkHolderSpace`. -/
instance : SMul ℕ (IntervalCkHolderSpace k κ a b F) :=
  ⟨fun n f ↦ ⟨n • f.toIntervalCk, by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simpa only [IntervalCkSpace.derivContinuousMap_smul, FunLike.coe_smul] using
      f.memHolder_top.smul⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `IntervalCkHolderSpace`. -/
instance : SMul ℤ (IntervalCkHolderSpace k κ a b F) :=
  ⟨fun z f ↦ ⟨z • f.toIntervalCk, by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    simpa only [IntervalCkSpace.derivContinuousMap_smul, FunLike.coe_smul] using
      f.memHolder_top.smul⟩⟩

@[simp] theorem toIntervalCk_zero : (0 : IntervalCkHolderSpace k κ a b F).toIntervalCk = 0 := rfl

@[simp] theorem toIntervalCk_add (f g : IntervalCkHolderSpace k κ a b F) :
    (f + g).toIntervalCk = f.toIntervalCk + g.toIntervalCk := rfl

@[simp] theorem toIntervalCk_neg (f : IntervalCkHolderSpace k κ a b F) :
    (-f).toIntervalCk = -f.toIntervalCk := rfl

@[simp] theorem toIntervalCk_sub (f g : IntervalCkHolderSpace k κ a b F) :
    (f - g).toIntervalCk = f.toIntervalCk - g.toIntervalCk := rfl

@[simp] theorem toIntervalCk_smul (c : ℝ) (f : IntervalCkHolderSpace k κ a b F) :
    (c • f).toIntervalCk = c • f.toIntervalCk := rfl

@[simp] theorem coe_zero : ⇑(0 : IntervalCkHolderSpace k κ a b F) = 0 := rfl

@[simp] theorem coe_add (f g : IntervalCkHolderSpace k κ a b F) : ⇑(f + g) = f + g := rfl

@[simp] theorem coe_neg (f : IntervalCkHolderSpace k κ a b F) : ⇑(-f) = -f := rfl

@[simp] theorem coe_sub (f g : IntervalCkHolderSpace k κ a b F) : ⇑(f - g) = f - g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : IntervalCkHolderSpace k κ a b F) : ⇑(c • f) = c • ⇑f := rfl

@[simp] theorem zero_apply (x : Set.Icc a b) : (0 : IntervalCkHolderSpace k κ a b F) x = 0 := rfl

@[simp] theorem add_apply (f g : IntervalCkHolderSpace k κ a b F) (x : Set.Icc a b) :
    (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : IntervalCkHolderSpace k κ a b F) (x : Set.Icc a b) :
    (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : IntervalCkHolderSpace k κ a b F) (x : Set.Icc a b) :
    (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : IntervalCkHolderSpace k κ a b F) (x : Set.Icc a b) :
    (c • f) x = c • f x := rfl

/-- Additive commutative group structure on `IntervalCkHolderSpace k κ a b F`. -/
instance : AddCommGroup (IntervalCkHolderSpace k κ a b F) :=
  Function.Injective.addCommGroup toIntervalCk toIntervalCk_injective
    toIntervalCk_zero toIntervalCk_add toIntervalCk_neg toIntervalCk_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `IntervalCkHolderSpace k κ a b F`. -/
instance : Module ℝ (IntervalCkHolderSpace k κ a b F) :=
  Function.Injective.module ℝ
    ({ toFun := toIntervalCk, map_zero' := toIntervalCk_zero,
       map_add' := toIntervalCk_add } :
      IntervalCkHolderSpace k κ a b F →+ IntervalCkSpace k a b F)
    toIntervalCk_injective toIntervalCk_smul
end Algebra

section Normed
variable {k : ℕ} {κ : ℝ≥0} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `k`-th derivative field of `f : IntervalCkHolderSpace k κ a b F`, bundled as an element
of `TauCeti.HolderSpace κ (Set.Icc a b) F`. -/
def topDerivHolder (f : IntervalCkHolderSpace k κ a b F) : HolderSpace κ (Set.Icc a b) F :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact (f.toIntervalCk.derivContinuousMap (Fin.last k)))
    f.memHolder_top

@[simp] theorem topDerivHolder_apply (f : IntervalCkHolderSpace k κ a b F) (x : Set.Icc a b) :
    f.topDerivHolder x = f.toIntervalCk.derivContinuousMap (Fin.last k) x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

@[simp] theorem toBoundedContinuousFunction_topDerivHolder (f : IntervalCkHolderSpace k κ a b F) :
    f.topDerivHolder.toBoundedContinuousFunction =
      BoundedContinuousFunction.mkOfCompact (f.toIntervalCk.derivContinuousMap (Fin.last k)) :=
  HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _

@[simp] theorem topDerivHolder_zero : (0 : IntervalCkHolderSpace k κ a b F).topDerivHolder = 0 := by
  ext x; simp

@[simp] theorem topDerivHolder_add (f g : IntervalCkHolderSpace k κ a b F) :
    (f + g).topDerivHolder = f.topDerivHolder + g.topDerivHolder := by ext x; simp

@[simp] theorem topDerivHolder_neg (f : IntervalCkHolderSpace k κ a b F) :
    (-f).topDerivHolder = -f.topDerivHolder := by ext x; simp

@[simp] theorem topDerivHolder_sub (f g : IntervalCkHolderSpace k κ a b F) :
    (f - g).topDerivHolder = f.topDerivHolder - g.topDerivHolder := by ext x; simp

@[simp] theorem topDerivHolder_smul (c : ℝ) (f : IntervalCkHolderSpace k κ a b F) :
    (c • f).topDerivHolder = c • f.topDerivHolder := by ext x; simp

/-- The `ℓ¹`-plus-seminorm norm on `IntervalCkHolderSpace k κ a b F`. -/
instance instNorm : Norm (IntervalCkHolderSpace k κ a b F) where
  norm f := ∑ j : Fin (k + 1), ‖f.toIntervalCk.derivContinuousMap j‖ +
    (nnHolderNorm κ (f.toIntervalCk.derivContinuousMap (Fin.last k)) : ℝ)

/-- The `C^{k,κ}([a, b]; F)` norm equals
`∑ j : Fin (k + 1), ‖f.toIntervalCk.derivContinuousMap j‖ + nnHolderNorm κ (f^{(k)})`. -/
theorem norm_eq (f : IntervalCkHolderSpace k κ a b F) :
    ‖f‖ = ∑ j : Fin (k + 1), ‖f.toIntervalCk.derivContinuousMap j‖ +
      (nnHolderNorm κ (f.toIntervalCk.derivContinuousMap (Fin.last k)) : ℝ) := rfl

private def toHolderJetLinear : IntervalCkHolderSpace k κ a b F →ₗ[ℝ] HolderJet k κ a b F where
  toFun f := WithLp.toLp 1
    (WithLp.toLp 1 fun j : Fin k ↦ f.toIntervalCk.derivContinuousMap j.castSucc, f.topDerivHolder)
  map_add' f g := by
    apply WithLp.ofLp_injective 1; apply Prod.ext
    · apply WithLp.ofLp_injective 1; funext j; simp
    · simp
  map_smul' c f := by
    apply WithLp.ofLp_injective 1; apply Prod.ext
    · apply WithLp.ofLp_injective 1; funext j; simp
    · simp

private theorem toHolderJetLinear_injective :
    Function.Injective (toHolderJetLinear (k := k) (κ := κ) (a := a) (b := b) (F := F)) := by
  intro f g h
  have h1 := congrArg (fun x : HolderJet k κ a b F ↦ (WithLp.ofLp x).1) h
  have h2 : f.topDerivHolder = g.topDerivHolder :=
    congrArg (fun x : HolderJet k κ a b F ↦ (WithLp.ofLp x).2) h
  have h0 : f.toIntervalCk.derivContinuousMap 0 = g.toIntervalCk.derivContinuousMap 0 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) (0 : Fin (k + 1))
    · ext x
      simpa only [topDerivHolder_apply] using
        congrArg (fun u : HolderSpace κ (Set.Icc a b) F ↦ u x) h2
    · exact congrArg (fun y : PiLp 1 fun _ : Fin k ↦ C(Set.Icc a b, F) ↦ y j) h1
  rw [IntervalCkSpace.derivContinuousMap_zero, IntervalCkSpace.derivContinuousMap_zero] at h0
  exact IntervalCkHolderSpace.ext (IntervalCkSpace.ext h0)

private theorem norm_toHolderJetLinear (f : IntervalCkHolderSpace k κ a b F) :
    ‖toHolderJetLinear f‖ = ‖f‖ := by
  rw [WithLp.prod_norm_eq_of_L1]
  have hfst : (toHolderJetLinear f).fst =
      WithLp.toLp 1 fun j : Fin k ↦ f.toIntervalCk.derivContinuousMap j.castSucc := rfl
  have hsnd : (toHolderJetLinear f).snd = f.topDerivHolder := rfl
  rw [hfst, hsnd, PiLp.norm_eq_of_L1, HolderSpace.norm_def, norm_eq, Fin.sum_univ_castSucc,
    add_assoc, toBoundedContinuousFunction_topDerivHolder,
    BoundedContinuousFunction.norm_mkOfCompact]
  congr 2

/-- Normed additive commutative group structure on `IntervalCkHolderSpace k κ a b F`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (IntervalCkHolderSpace k κ a b F) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ by rw [← norm_toHolderJetLinear]; exact norm_nonneg _
      norm_smul := fun (c : ℝ) f ↦ by simp_rw [← norm_toHolderJetLinear, map_smul, norm_smul]
      norm_triangle := fun f g ↦ by
        simp_rw [← norm_toHolderJetLinear, map_add]; exact norm_add_le _ _
      norm_eq_zero_iff := fun f ↦ by
        rw [← norm_toHolderJetLinear, norm_eq_zero]
        exact ⟨fun h ↦ by
            rw [← map_zero toHolderJetLinear] at h; exact toHolderJetLinear_injective h,
          fun h ↦ by rw [h, map_zero]⟩ }

/-- Real normed vector space structure on `IntervalCkHolderSpace k κ a b F`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (IntervalCkHolderSpace k κ a b F) where
  norm_smul_le c f := by simp_rw [← norm_toHolderJetLinear, map_smul, norm_smul, le_refl]

/-- The `C^k([a, b]; F)` norm of `f.toIntervalCk` is bounded by the `C^{k,κ}([a, b]; F)` norm. -/
theorem norm_toIntervalCk_le (f : IntervalCkHolderSpace k κ a b F) : ‖f.toIntervalCk‖ ≤ ‖f‖ := by
  rw [norm_eq, IntervalCkSpace.norm_eq]; exact le_add_of_nonneg_right NNReal.zero_le_coe

/-- The `HolderSpace` norm of `f.topDerivHolder` is bounded by `‖f‖`. -/
theorem norm_topDerivHolder_le (f : IntervalCkHolderSpace k κ a b F) :
    ‖f.topDerivHolder‖ ≤ ‖f‖ := by
  rw [← norm_toHolderJetLinear, WithLp.prod_norm_eq_of_L1]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- Every pointwise value on `[a, b]` is bounded in norm by `‖f‖`. -/
theorem norm_apply_le (f : IntervalCkHolderSpace k κ a b F) (x : Set.Icc a b) : ‖f x‖ ≤ ‖f‖ :=
  (f.toIntervalCk.norm_apply_le x).trans f.norm_toIntervalCk_le

/-- The forgetful inclusion `IntervalCkHolderSpace k κ a b F →L[ℝ] IntervalCkSpace k a b F` of
operator norm at most `1`. -/
def toIntervalCkL : IntervalCkHolderSpace k κ a b F →L[ℝ] IntervalCkSpace k a b F :=
  LinearMap.mkContinuous
    { toFun := toIntervalCk, map_add' := toIntervalCk_add, map_smul' := toIntervalCk_smul }
    1 fun f ↦ by rw [one_mul]; exact f.norm_toIntervalCk_le

@[simp] theorem toIntervalCkL_apply (f : IntervalCkHolderSpace k κ a b F) :
    toIntervalCkL f = f.toIntervalCk := rfl

/-- `toIntervalCkL` has operator norm at most `1`. -/
theorem norm_toIntervalCkL_le_one :
    ‖toIntervalCkL (k := k) (κ := κ) (a := a) (b := b) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The top derivative field as a continuous `ℝ`-linear map into `HolderSpace κ (Set.Icc a b) F`. -/
def topDerivHolderL : IntervalCkHolderSpace k κ a b F →L[ℝ] HolderSpace κ (Set.Icc a b) F :=
  LinearMap.mkContinuous
    { toFun := topDerivHolder, map_add' := topDerivHolder_add, map_smul' := topDerivHolder_smul }
    1 fun f ↦ by rw [one_mul]; exact f.norm_topDerivHolder_le

@[simp] theorem topDerivHolderL_apply (f : IntervalCkHolderSpace k κ a b F) :
    topDerivHolderL f = f.topDerivHolder := rfl

/-- Point evaluation `f ↦ f x` as a continuous `ℝ`-linear map on
`IntervalCkHolderSpace k κ a b F`. -/
def evalCLM (x : Set.Icc a b) : IntervalCkHolderSpace k κ a b F →L[ℝ] F :=
  (IntervalCkSpace.evalCLM x).comp toIntervalCkL

@[simp] theorem evalCLM_apply (x : Set.Icc a b) (f : IntervalCkHolderSpace k κ a b F) :
    evalCLM x f = f x := rfl

/-- Point evaluation on `IntervalCkHolderSpace` has operator norm at most `1`. -/
theorem norm_evalCLM_le_one (x : Set.Icc a b) :
    ‖evalCLM (k := k) (κ := κ) (a := a) (b := b) (F := F) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul, evalCLM_apply] using f.norm_apply_le x
end Normed

section CompleteAndConstructors
variable {k : ℕ} {κ : ℝ≥0} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `IntervalCkHolderSpace k κ a b F` is a Banach space whenever `F` is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (IntervalCkHolderSpace k κ a b F) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
      ((toIntervalCkL (k := k) (κ := κ) (a := a) (b := b)
        (F := F)).uniformContinuous.comp_cauchySeq hu)
    obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete
      ((topDerivHolderL (k := k) (κ := κ) (a := a) (b := b)
        (F := F)).uniformContinuous.comp_cauchySeq hu)
    have h_deriv_lim : Tendsto (fun n ↦ (u n).toIntervalCk.derivContinuousMap (Fin.last k))
        atTop (𝓝 (g.derivContinuousMap (Fin.last k))) :=
      ((IntervalCkSpace.derivContinuousMapL (k := k) (a := a) (b := b) (F := F)
        (Fin.last k)).continuous.tendsto g).comp hg
    have h_bcf_lim : Tendsto (fun n ↦ (u n).topDerivHolder.toBoundedContinuousFunction)
        atTop (𝓝 h.toBoundedContinuousFunction) := by
      simpa only [Function.comp_def, topDerivHolderL_apply,
        HolderSpace.toBoundedContinuousFunctionCLM_apply] using
        (HolderSpace.toBoundedContinuousFunctionCLM.continuous.tendsto h).comp hh
    have h_eq : ⇑(g.derivContinuousMap (Fin.last k)) = ⇑h := by
      funext x
      have hx₁ : Tendsto (fun n ↦ (u n).topDerivHolder x) atTop
          (𝓝 (g.derivContinuousMap (Fin.last k) x)) :=
        (((continuous_eval_continuousMap x).tendsto _).comp h_deriv_lim).congr fun n ↦
          (topDerivHolder_apply (u n) x).symm
      have hx₂ : Tendsto (fun n ↦ (u n).topDerivHolder x) atTop (𝓝 (h x)) := by
        simpa only [Function.comp_def, HolderSpace.toBoundedContinuousFunction_apply,
          BoundedContinuousFunction.evalCLM_apply] using
          ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto
            h.toBoundedContinuousFunction).comp h_bcf_lim
      exact tendsto_nhds_unique hx₁ hx₂
    have hmem : MemHolder κ (g.derivContinuousMap (Fin.last k)) := by
      rw [h_eq, ← HolderSpace.coe_toBoundedContinuousFunction]; exact h.memHolder
    let f : IntervalCkHolderSpace k κ a b F := ⟨g, hmem⟩
    have hf_ck : f.toIntervalCk = g := rfl
    have hf_top : f.topDerivHolder = h := HolderSpace.ext fun x ↦ by
      rw [topDerivHolder_apply]; exact congrFun h_eq x
    refine ⟨f, ?_⟩; rw [tendsto_iff_dist_tendsto_zero] at hg hh ⊢
    have hle : ∀ n, dist (u n) f ≤
        dist (u n).toIntervalCk g + dist (u n).topDerivHolder h := fun n ↦ by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← hf_ck, ← hf_top, ← toIntervalCk_sub,
        ← topDerivHolder_sub, norm_eq (u n - f), IntervalCkSpace.norm_eq _, HolderSpace.norm_def _,
        toBoundedContinuousFunction_topDerivHolder, BoundedContinuousFunction.norm_mkOfCompact]
      have hcoe : ⇑(BoundedContinuousFunction.mkOfCompact
          ((u n - f).toIntervalCk.derivContinuousMap (Fin.last k))) =
          ⇑((u n - f).toIntervalCk.derivContinuousMap (Fin.last k)) := rfl
      rw [hcoe]; linarith [norm_nonneg ((u n - f).toIntervalCk.derivContinuousMap (Fin.last k))]
    exact squeeze_zero (fun _ ↦ dist_nonneg) hle (by simpa using hg.add hh)

/-- Construct an element of `IntervalCkHolderSpace k κ a b F` from a `C^{k+1}` function on
`[a, b]` when `κ ≤ 1`, using the mean-value Lipschitz bound on the `k`-th derivative and the
bounded diameter of `[a, b]`. -/
def ofContDiffOnSucc (g : ℝ → F) (hg : ContDiffOn ℝ (k + 1) g (Set.Icc a b))
    (hκ : κ ≤ 1) : IntervalCkHolderSpace k κ a b F :=
  let f₀ : IntervalCkSpace k a b F :=
    IntervalCkSpace.ofContDiffOn g (hg.of_le (by exact_mod_cast Nat.le_succ k))
  let f₁ : IntervalCkSpace (k + 1) a b F := IntervalCkSpace.ofContDiffOn g hg
  have hlow : f₀ = IntervalCkSpace.toLowerOrderL (Nat.le_succ k) f₁ :=
    IntervalCkSpace.ext (IntervalCkSpace.toContinuousMap_toLowerOrderL (Nat.le_succ k) f₁).symm
  have htop_eq : f₀.derivContinuousMap (Fin.last k) = f₁.derivContinuousMap ⟨k, by omega⟩ := by
    rw [hlow, IntervalCkSpace.derivContinuousMap_toLowerOrderL]; rfl
  have hlip : LipschitzWith ‖f₁.derivContinuousMap (Fin.last (k + 1))‖₊
      (f₀.derivContinuousMap (Fin.last k)) := by
    rw [htop_eq]; exact f₁.lipschitzWith_derivContinuousMap (j := ⟨k, by omega⟩) (by simp)
  have hdiam : ∀ x y : Set.Icc a b, edist x y ≤ ((b - a).toNNReal : ℝ≥0∞) := fun x y ↦ by
    rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist, Subtype.dist_eq,
      Real.dist_eq, Real.coe_toNNReal']
    exact le_trans (abs_sub_le_iff.mpr ⟨by linarith [x.property.2, y.property.1],
      by linarith [x.property.1, y.property.2]⟩) (le_max_left (b - a) 0)
  ⟨f₀, ((holderWith_one.2 hlip).of_le hdiam hκ).memHolder⟩

@[simp] theorem ofContDiffOnSucc_apply (g : ℝ → F) (hg : ContDiffOn ℝ (k + 1) g (Set.Icc a b))
    (hκ : κ ≤ 1) (x : Set.Icc a b) : ofContDiffOnSucc g hg hκ x = g x.val := rfl

@[simp] theorem toIntervalCk_ofContDiffOnSucc (g : ℝ → F)
    (hg : ContDiffOn ℝ (k + 1) g (Set.Icc a b)) (hκ : κ ≤ 1) :
    (ofContDiffOnSucc g hg hκ).toIntervalCk =
      IntervalCkSpace.ofContDiffOn g (hg.of_le (by exact_mod_cast Nat.le_succ k)) := rfl
end CompleteAndConstructors

section Compactness
variable {k : ℕ} {κ : ℝ≥0} {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem isClosed_toJet_image_closedBall (B : ℝ) :
    IsClosed (IntervalCkSpace.toJetLIE ''
      ((fun f : IntervalCkHolderSpace k κ a b F ↦ f.toIntervalCk) '' Metric.closedBall 0 B)) := by
  rw [← isSeqClosed_iff_isClosed]; rintro u L hu hlim
  choose g_seq hg_ball hg_eq using hu; choose f_seq hf_ball hf_eq using hg_ball; dsimp only at hf_eq
  have hf_norm : ∀ n, ‖f_seq n‖ ≤ B := fun n ↦ by simpa using mem_closedBall_zero_iff.1 (hf_ball n)
  obtain ⟨g, hg⟩ := IntervalCkSpace.isClosed_range_toJet.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ ⟨g_seq n, hg_eq n⟩)
  have hg_lim : Tendsto g_seq atTop (𝓝 g) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    exact hlim.congr fun n ↦ by rw [← hg, ← hg_eq n, IntervalCkSpace.toJetLIE.isometry.dist_eq]
  have hderiv_lim : Tendsto (fun n ↦ (g_seq n).derivContinuousMap (Fin.last k))
      atTop (𝓝 (g.derivContinuousMap (Fin.last k))) :=
    ((IntervalCkSpace.derivContinuousMapL (k := k) (a := a) (b := b) (F := F)
      (Fin.last k)).continuous.tendsto g).comp hg_lim
  have hnorm_lim : Tendsto (fun n ↦ ‖g_seq n‖) atTop (𝓝 ‖g‖) :=
    (continuous_norm.tendsto g).comp hg_lim
  have hB_nonneg : 0 ≤ B - ‖g‖ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_const_nhds (x := B)).sub hnorm_lim)
      (Eventually.of_forall fun n ↦ by
        have hle : ‖g_seq n‖ ≤ ‖f_seq n‖ := by rw [← hf_eq n]; exact (f_seq n).norm_toIntervalCk_le
        linarith [hf_norm n])
  let C : ℝ≥0 := ⟨B - ‖g‖, hB_nonneg⟩
  have hholder : HolderWith C κ (g.derivContinuousMap (Fin.last k)) := by
    refine holderWith_of_dist_le fun x y ↦ ?_
    have hlhs : Tendsto (fun n ↦ dist ((g_seq n).derivContinuousMap (Fin.last k) x)
        ((g_seq n).derivContinuousMap (Fin.last k) y)) atTop
        (𝓝 (dist (g.derivContinuousMap (Fin.last k) x) (g.derivContinuousMap (Fin.last k) y))) :=
      (((continuous_eval_continuousMap x).tendsto _).comp hderiv_lim).dist
        (((continuous_eval_continuousMap y).tendsto _).comp hderiv_lim)
    have hrhs : Tendsto (fun n ↦ (B - ‖g_seq n‖) * dist x y ^ (κ : ℝ)) atTop
        (𝓝 ((C : ℝ) * dist x y ^ (κ : ℝ))) :=
      ((tendsto_const_nhds.sub hnorm_lim).mul tendsto_const_nhds)
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ ?_)
    have hfn := (f_seq n).memHolder_top.holderWith.dist_le x y
    have hnn_le : (nnHolderNorm κ ((g_seq n).derivContinuousMap (Fin.last k)) : ℝ) ≤
        B - ‖g_seq n‖ := by
      have h1 := norm_eq (f_seq n); have h2 := IntervalCkSpace.norm_eq (g_seq n)
      rw [hf_eq n] at h1; linarith [hf_norm n]
    rw [hf_eq n] at hfn
    exact hfn.trans (mul_le_mul_of_nonneg_right hnn_le (Real.rpow_nonneg dist_nonneg _))
  let f : IntervalCkHolderSpace k κ a b F := ⟨g, hholder.memHolder⟩
  have hf_le : ‖f‖ ≤ B := by
    rw [norm_eq f, ← IntervalCkSpace.norm_eq g]
    have hnn : (nnHolderNorm κ (g.derivContinuousMap (Fin.last k)) : ℝ) ≤ C :=
      hholder.nnholderNorm_le
    linarith [show (C : ℝ) = B - ‖g‖ from rfl]
  exact ⟨g, ⟨f, mem_closedBall_zero_iff.2 (by simpa using hf_le), rfl⟩, hg⟩

section Proper
variable [ProperSpace F]

private theorem isCompact_closure_proj_closedBall (hκ : 0 < κ) (B : ℝ) (j : Fin (k + 1)) :
    IsCompact (closure
      ((fun L : PiLp 1 fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F) ↦ L j) ''
        (IntervalCkSpace.toJetLIE ''
          ((fun f : IntervalCkHolderSpace k κ a b F ↦ f.toIntervalCk) ''
            Metric.closedBall 0 B)))) := by
  let S : Set C(Set.Icc a b, F) :=
    (fun L : PiLp 1 fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F) ↦ L j) ''
      (IntervalCkSpace.toJetLIE ''
        ((fun f : IntervalCkHolderSpace k κ a b F ↦ f.toIntervalCk) '' Metric.closedBall 0 B))
  let E : C(Set.Icc a b, F) ≃ᵢ (Set.Icc a b →ᵇ F) :=
    ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) F
  let A : Set (Set.Icc a b →ᵇ F) := E '' S
  have hmemA : ∀ h ∈ A, ∃ f : IntervalCkHolderSpace k κ a b F,
      ‖f‖ ≤ B ∧ h = E (f.toIntervalCk.derivContinuousMap j) := by
    rintro h ⟨c, ⟨L, ⟨g, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨f, by simpa using mem_closedBall_zero_iff.1 hf, rfl⟩
  have hAA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F) B)
      (isCompact_closedBall 0 B) A ?_ ?_
    · rintro h x hh; obtain ⟨f, hfB, rfl⟩ := hmemA h hh; rw [mem_closedBall_zero_iff]
      exact (((f.toIntervalCk.derivContinuousMap j).norm_coe_le_norm x).trans
        (f.toIntervalCk.norm_derivContinuousMap_le j)).trans (f.norm_toIntervalCk_le.trans hfB)
    · by_cases hj : j.val < k
      · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ max B 0 * t) ?_ _ ?_
        · simpa using Continuous.tendsto (f := fun t : ℝ ↦ max B 0 * t) (by fun_prop) 0
        · rintro x y ⟨h, hh⟩; obtain ⟨f, hfB, rfl⟩ := hmemA h hh
          have hnorm : (‖f.toIntervalCk.derivContinuousMap ⟨j.val + 1, Nat.succ_lt_succ hj⟩‖₊ :
              ℝ) ≤ max B 0 :=
            ((f.toIntervalCk.norm_derivContinuousMap_le ⟨j.val + 1, Nat.succ_lt_succ hj⟩).trans
              (f.norm_toIntervalCk_le.trans hfB)).trans (le_max_left B 0)
          calc dist (E (f.toIntervalCk.derivContinuousMap j) x)
                (E (f.toIntervalCk.derivContinuousMap j) y)
              = dist (f.toIntervalCk.derivContinuousMap j x)
                  (f.toIntervalCk.derivContinuousMap j y) := rfl
            _ ≤ ‖f.toIntervalCk.derivContinuousMap ⟨j.val + 1, Nat.succ_lt_succ hj⟩‖₊ * dist x y :=
                (f.toIntervalCk.lipschitzWith_derivContinuousMap hj).dist_le_mul x y
            _ ≤ max B 0 * dist x y := mul_le_mul_of_nonneg_right hnorm dist_nonneg
      · have hj_last : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hj_last
        refine Metric.equicontinuous_of_continuity_modulus
          (fun t ↦ max B 0 * t ^ (κ : ℝ)) ?_ _ ?_
        · have h0 : max B 0 * (0 : ℝ) ^ (κ : ℝ) = 0 := by
            simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hκ.ne')]
          have htend : Tendsto (fun t : ℝ ↦ max B 0 * t ^ (κ : ℝ))
              (𝓝 0) (𝓝 (max B 0 * (0 : ℝ) ^ (κ : ℝ))) :=
            tendsto_const_nhds.mul (Real.continuousAt_rpow_const 0 (κ : ℝ) (Or.inr hκ.le)).tendsto
          rwa [h0] at htend
        · rintro x y ⟨h, hh⟩; obtain ⟨f, hfB, rfl⟩ := hmemA h hh
          have hnn_le : (nnHolderNorm κ (f.toIntervalCk.derivContinuousMap (Fin.last k)) : ℝ) ≤
              max B 0 := by
            have h1 := norm_eq f
            have hsum_nonneg : 0 ≤ ∑ i : Fin (k + 1), ‖f.toIntervalCk.derivContinuousMap i‖ :=
              Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            exact (by linarith : (nnHolderNorm κ _ : ℝ) ≤ B).trans (le_max_left B 0)
          calc dist (E (f.toIntervalCk.derivContinuousMap (Fin.last k)) x)
                (E (f.toIntervalCk.derivContinuousMap (Fin.last k)) y)
              = dist (f.toIntervalCk.derivContinuousMap (Fin.last k) x)
                  (f.toIntervalCk.derivContinuousMap (Fin.last k) y) := rfl
            _ ≤ nnHolderNorm κ (f.toIntervalCk.derivContinuousMap (Fin.last k)) *
                  dist x y ^ (κ : ℝ) := f.memHolder_top.holderWith.dist_le x y
            _ ≤ max B 0 * dist x y ^ (κ : ℝ) :=
                mul_le_mul_of_nonneg_right hnn_le (Real.rpow_nonneg dist_nonneg _)
  have hS : S = E.symm '' A := by ext c; simp [A, E.symm_apply_apply]
  have hclos : E.symm '' closure A = closure (E.symm '' A) := E.symm.toHomeomorph.image_closure A
  change IsCompact (closure S); rw [hS, ← hclos]; exact hAA.image E.symm.continuous

/-- **Compactness of bounded subsets of `C^{k,κ}([a, b]; F)` in `C^k([a, b]; F)`** (`0 < κ`,
proper `F`). For every `B : ℝ`, the image of `Metric.closedBall 0 B` in `IntervalCkSpace k a b F`
is compact. -/
theorem isCompact_image_closedBall (hκ : 0 < κ) (B : ℝ) :
    IsCompact ((fun f : IntervalCkHolderSpace k κ a b F ↦ f.toIntervalCk) ''
      Metric.closedBall 0 B) := by
  let S_ck : Set (IntervalCkSpace k a b F) :=
    (fun f : IntervalCkHolderSpace k κ a b F ↦ f.toIntervalCk) '' Metric.closedBall 0 B
  let S_jet : Set (PiLp 1 fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F)) :=
    IntervalCkSpace.toJetLIE '' S_ck
  let K : Fin (k + 1) → Set C(Set.Icc a b, F) := fun j ↦
    closure ((fun L : PiLp 1 fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F) ↦ L j) '' S_jet)
  have hK_lp : IsCompact (WithLp.toLp 1 '' Set.pi Set.univ K) :=
    (isCompact_univ_pi fun j ↦ isCompact_closure_proj_closedBall hκ B j).image
      (PiLp.continuous_toLp 1 (fun _ : Fin (k + 1) ↦ C(Set.Icc a b, F)))
  have hsub : S_jet ⊆ WithLp.toLp 1 '' Set.pi Set.univ K := fun L hL ↦
    ⟨WithLp.ofLp L, fun j _ ↦ subset_closure ⟨L, hL, rfl⟩, rfl⟩
  have hS_jet : IsCompact S_jet :=
    hK_lp.of_isClosed_subset (isClosed_toJet_image_closedBall B) hsub
  exact IntervalCkSpace.toJetLIE.isometry.isEmbedding.isInducing.isCompact_iff.mpr hS_jet

end Proper
end Compactness

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `[0, 1]` at `k = 3`, `κ = 1/2`: `t ↦ t ^ 4` belongs to
`IntervalCkHolderSpace 3 (1 / 2) 0 1 ℝ`, has positive norm, and has third derivative `24` at `1`. -/
theorem quarticC3Half_witness :
    ∃ f : IntervalCkHolderSpace 3 (1 / 2 : ℝ≥0) 0 1 ℝ,
      (∀ x : Set.Icc (0 : ℝ) 1, f x = (x : ℝ) ^ 4) ∧ 0 < ‖f‖ ∧
      f.toIntervalCk.derivContinuousMap (Fin.last 3) ⟨1, by norm_num⟩ = 24 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 4
  have hg : ContDiffOn ℝ ((3 : ℕ) + 1) g (Set.Icc 0 1) := by fun_prop
  refine ⟨ofContDiffOnSucc g hg (by norm_num), fun _ ↦ rfl, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ ‖(ofContDiffOnSucc g hg (by norm_num) :
        IntervalCkHolderSpace 3 (1 / 2 : ℝ≥0) 0 1 ℝ)‖ := by
      calc (1 : ℝ) = ‖(ofContDiffOnSucc g hg (by norm_num) :
            IntervalCkHolderSpace 3 (1 / 2 : ℝ≥0) 0 1 ℝ) ⟨1, by norm_num⟩‖ := by
            rw [ofContDiffOnSucc_apply]; norm_num
        _ ≤ ‖(ofContDiffOnSucc g hg (by norm_num) :
            IntervalCkHolderSpace 3 (1 / 2 : ℝ≥0) 0 1 ℝ)‖ :=
            (ofContDiffOnSucc g hg (by norm_num)).norm_apply_le ⟨1, by norm_num⟩
    linarith
  · have hab : (0 : ℝ) < 1 := by norm_num
    rw [toIntervalCk_ofContDiffOnSucc,
      IntervalCkSpace.derivContinuousMap_ofContDiffOn_apply hab g _ (Fin.last 3) ⟨1, by norm_num⟩]
    change iteratedDerivWithin 3 g (Set.Icc 0 1) 1 = 24
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (by fun_prop)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)]
    have hd1 : deriv g = fun t : ℝ ↦ 4 * t ^ 3 := by ext t; simp [g]
    have hd2 : deriv (fun t : ℝ ↦ 4 * t ^ 3) = fun t : ℝ ↦ 12 * t ^ 2 := by ext t; simp; ring
    have hd3 : deriv (fun t : ℝ ↦ 12 * t ^ 2) = fun t : ℝ ↦ 24 * t := by ext t; simp; ring
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2, hd3]; norm_num

private noncomputable def oscCMap (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ (1 / 4 : ℝ) * Real.cos ((2 : ℝ) ^ (n + 1) * Real.pi * t.val), by fun_prop⟩

private theorem oscCMap_norm_le (n : ℕ) : ‖oscCMap n‖ ≤ (1 / 4 : ℝ) := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x; change |(1 / 4 : ℝ) * Real.cos ((2 : ℝ) ^ (n + 1) * Real.pi * x.val)| ≤ 1 / 4
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  nlinarith [Real.abs_cos_le_one ((2 : ℝ) ^ (n + 1) * Real.pi * x.val)]

private theorem holderWith_half_zero_of_norm_le {c : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hc : ‖c‖ ≤ (1 / 4 : ℝ)) : HolderWith (1 / 2 : ℝ≥0) 0 c := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  rw [NNReal.coe_zero, Real.rpow_zero, mul_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    dist_eq_norm]
  linarith [norm_sub_le (c x) (c y), c.norm_coe_le_norm x, c.norm_coe_le_norm y]

private noncomputable def oscSeq (n : ℕ) : IntervalCkHolderSpace 0 0 0 1 ℝ :=
  have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞ω) (extendIcc 0 1 (oscCMap n)) (Set.Icc 0 1) := by
    rw [Nat.cast_zero, contDiffOn_zero]
    have hc : ContinuousOn (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos ((2 : ℝ) ^ (n + 1) * Real.pi * t))
        (Set.Icc 0 1) := by fun_prop
    exact hc.congr fun t ht ↦ by simp [oscCMap, ht]
  let f₀ : IntervalCkSpace 0 0 1 ℝ := ⟨oscCMap n, hcont⟩
  ⟨f₀, (holderWith_half_zero_of_norm_le (by
    simpa only [Fin.last_zero, IntervalCkSpace.derivContinuousMap_zero, f₀] using
      oscCMap_norm_le n)).memHolder⟩

private theorem oscSeq_mem_closedBall (n : ℕ) : oscSeq n ∈ Metric.closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, IntervalCkHolderSpace.norm_eq, Fin.sum_univ_one]
  have hsup : ‖(oscSeq n).toIntervalCk.derivContinuousMap 0‖ ≤ (1 / 4 : ℝ) := by
    rw [IntervalCkSpace.derivContinuousMap_zero]
    change ‖oscCMap n‖ ≤ 1 / 4; exact oscCMap_norm_le n
  have hnn : (nnHolderNorm 0 ((oscSeq n).toIntervalCk.derivContinuousMap (Fin.last 0)) : ℝ) ≤
      1 / 2 := by
    exact_mod_cast (holderWith_half_zero_of_norm_le (by
      simpa only [Fin.last_zero] using hsup)).nnholderNorm_le
  linarith

private theorem dist_oscSeq_ge_of_lt {m n : ℕ} (hmn : m < n) :
    (1 / 4 : ℝ) ≤ dist (oscSeq m).toIntervalCk (oscSeq n).toIntervalCk := by
  let t : ℝ := 1 / (2 : ℝ) ^ (n + 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  let x : Set.Icc (0 : ℝ) 1 := ⟨t, by positivity,
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hpow_pos.le⟩
  have hn_val : (oscSeq n).toIntervalCk x = -(1 / 4 : ℝ) := by
    change (1 / 4 : ℝ) * Real.cos ((2 : ℝ) ^ (n + 1) * Real.pi * (1 / (2 : ℝ) ^ (n + 1))) = _
    have harg : (2 : ℝ) ^ (n + 1) * Real.pi * (1 / (2 : ℝ) ^ (n + 1)) = Real.pi := by
      field_simp [hpow_pos.ne']
    rw [harg, Real.cos_pi]; ring
  have hm_nonneg : 0 ≤ (oscSeq m).toIntervalCk x := by
    change 0 ≤ (1 / 4 : ℝ) * Real.cos ((2 : ℝ) ^ (m + 1) * Real.pi * (1 / (2 : ℝ) ^ (n + 1)))
    have hsplit : n + 1 = (m + 1) + (n - m) := by omega
    have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (n - m) := by rw [hsplit, pow_add]
    have harg : (2 : ℝ) ^ (m + 1) * Real.pi * (1 / (2 : ℝ) ^ (n + 1)) =
        Real.pi / (2 : ℝ) ^ (n - m) := by
      have hm_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      rw [hpow]; field_simp [hm_pos.ne']
    have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - m) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (n - m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmem : Real.pi / (2 : ℝ) ^ (n - m) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / (2 : ℝ) ^ (n - m) by positivity],
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hge2⟩
    rw [harg]; exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc hmem)
  calc (1 / 4 : ℝ) ≤ (oscSeq m).toIntervalCk x - (oscSeq n).toIntervalCk x := by linarith
    _ ≤ |(oscSeq m).toIntervalCk x - (oscSeq n).toIntervalCk x| := le_abs_self _
    _ = ‖((oscSeq m).toIntervalCk - (oscSeq n).toIntervalCk) x‖ := rfl
    _ ≤ ‖(oscSeq m).toIntervalCk - (oscSeq n).toIntervalCk‖ :=
        ((oscSeq m).toIntervalCk - (oscSeq n).toIntervalCk).norm_apply_le x
    _ = dist (oscSeq m).toIntervalCk (oscSeq n).toIntervalCk := (dist_eq_norm _ _).symm

/-- **Sharpness at `κ = 0`**: the image of the closed unit ball of
`IntervalCkHolderSpace 0 0 0 1 ℝ` in `IntervalCkSpace 0 0 1 ℝ` is not totally bounded (hence
neither relatively compact nor compact). -/
theorem not_totallyBounded_image_closedBall_zero :
    ¬ TotallyBounded ((fun f : IntervalCkHolderSpace 0 0 0 1 ℝ ↦ f.toIntervalCk) ''
      Metric.closedBall 0 1) := by
  intro htb
  obtain ⟨t, ht_fin, hcover⟩ := Metric.totallyBounded_iff.mp htb (1 / 8) (by norm_num)
  have hmem : ∀ n : ℕ, ∃ y ∈ t, (oscSeq n).toIntervalCk ∈ Metric.ball y (1 / 8) := fun n ↦ by
    have hin : (oscSeq n).toIntervalCk ∈
        (fun f : IntervalCkHolderSpace 0 0 0 1 ℝ ↦ f.toIntervalCk) '' Metric.closedBall 0 1 :=
      ⟨oscSeq n, oscSeq_mem_closedBall n, rfl⟩
    rcases mem_iUnion₂.1 (hcover hin) with ⟨y, hy_mem, hy_ball⟩; exact ⟨y, hy_mem, hy_ball⟩
  choose g hg_mem hg_ball using hmem
  let g_sub : ℕ → t := fun n ↦ ⟨g n, hg_mem n⟩
  have : Finite t := ht_fin
  obtain ⟨m, n, hne, hgm_eq⟩ := Finite.exists_ne_map_eq_of_infinite g_sub
  have hg_eq : g m = g n := congrArg Subtype.val hgm_eq
  have hdist_lt : dist (oscSeq m).toIntervalCk (oscSeq n).toIntervalCk < 1 / 4 := by
    calc dist (oscSeq m).toIntervalCk (oscSeq n).toIntervalCk
        ≤ dist (oscSeq m).toIntervalCk (g m) + dist (g n) (oscSeq n).toIntervalCk := by
          rw [← hg_eq]; exact dist_triangle _ _ _
      _ < 1 / 8 + 1 / 8 :=
          add_lt_add (mem_ball.1 (hg_ball m)) (by rw [dist_comm]; exact mem_ball.1 (hg_ball n))
      _ = 1 / 4 := by norm_num
  rcases hne.lt_or_gt with hlt | hgt
  · linarith [dist_oscSeq_ge_of_lt hlt]
  · rw [dist_comm] at hdist_lt; linarith [dist_oscSeq_ge_of_lt hgt]

/-- **Sharpness at `κ = 0`**: the image of the closed unit ball of
`IntervalCkHolderSpace 0 0 0 1 ℝ` in `IntervalCkSpace 0 0 1 ℝ` is not compact. -/
theorem not_isCompact_closedBall_zero :
    ¬ IsCompact ((fun f : IntervalCkHolderSpace 0 0 0 1 ℝ ↦ f.toIntervalCk) ''
      Metric.closedBall 0 1) :=
  fun hcomp ↦ not_totallyBounded_image_closedBall_zero hcomp.totallyBounded

end Witnesses
end IntervalCkHolderSpace
end Analysis
