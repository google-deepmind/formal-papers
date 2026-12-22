/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge

/-!
# Spaces of Positively Homogeneous Functions and Closed-Ball Normed Structure

This module constructs the real vector space `Convex.posHomSubmodule E` of positively homogeneous
real-valued functions on a real module `E`, together with the real Banach space
`Convex.BoundedPosHomFun E` of positively homogeneous functions on a real seminormed space `E` that
are bounded in absolute value on the closed unit ball `Metric.closedBall 0 1`:

1. **Subspace of positively homogeneous functions**: algebraic closure of
   `Convex.IsPositivelyHomogeneous` under zero, negation, subtraction, and pointwise minimum, and
   the `ℝ`-submodule `Convex.posHomSubmodule E ≤ (E → ℝ)`.
2. **Normed and Banach space `Convex.BoundedPosHomFun E`**: bundled carrier, `FunLike` coercion,
   pointwise `AddCommGroup` and `Module ℝ` instances, explicit constructor
   `Convex.BoundedPosHomFun.ofBound`, closed-unit-ball supremum norm
   `‖f‖ = sSup ((fun x ↦ |f x|) '' Metric.closedBall 0 1)`, global linear bound
   `|f x| ≤ ‖f‖ * ‖x‖`, `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` instances.
3. **Subspace inclusion and dual isometric embedding**: injective `ℝ`-linear map
   `Convex.BoundedPosHomFun.toPosHomSubmodule` and isometric embedding
   `StrongDual.toBoundedPosHomFun` / `StrongDual.toBoundedPosHomFunLI` from `StrongDual ℝ E`.
4. **Separating and sharpness witnesses**: the nonlinear element
   `Convex.minRealPosHom : BoundedPosHomFun ℝ` (`α ↦ min α (2 * α)`, `‖minRealPosHom‖ = 2`),
   non-homogeneity of `x ↦ x ^ 2`, and the planar positively homogeneous function
   `Convex.unboundedPlanarPosHom` unbounded on the closed unit ball of `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Convex.isPositivelyHomogeneous_zero`, `Convex.IsPositivelyHomogeneous.neg`,
  `Convex.IsPositivelyHomogeneous.sub`, `Convex.IsPositivelyHomogeneous.inf`,
  `Convex.posHomSubmodule`, `Convex.coe_posHomSubmodule`, `Convex.mem_posHomSubmodule_iff`.
* `Convex.BoundedPosHomFun`, `Convex.BoundedPosHomFun.coe_mk`, `Convex.BoundedPosHomFun.ext`,
  `Convex.BoundedPosHomFun.posHom`, `Convex.BoundedPosHomFun.map_zero`,
  `Convex.BoundedPosHomFun.map_smul_of_nonneg`, `Convex.BoundedPosHomFun.bddAbove_abs_closedBall`,
  `Convex.BoundedPosHomFun.ofBound`, `Convex.BoundedPosHomFun.ofBound_apply`.
* `Convex.BoundedPosHomFun.norm_def`, `Convex.BoundedPosHomFun.abs_apply_le_norm_of_mem_closedBall`,
  `Convex.BoundedPosHomFun.norm_nonneg`, `Convex.BoundedPosHomFun.apply_eq_zero_of_norm_eq_zero`,
  `Convex.BoundedPosHomFun.abs_apply_le_norm_mul_norm`,
  `Convex.BoundedPosHomFun.apply_le_norm_mul_norm`,
  `Convex.BoundedPosHomFun.norm_le_of_forall_closedBall`, `Convex.BoundedPosHomFun.norm_le_iff`,
  `Convex.BoundedPosHomFun.norm_ofBound_le`, `Convex.BoundedPosHomFun.norm_eq_zero_iff`.
* `Convex.BoundedPosHomFun.toPosHomSubmodule`, `Convex.BoundedPosHomFun.coe_toPosHomSubmodule`,
  `Convex.BoundedPosHomFun.injective_toPosHomSubmodule`.
* `StrongDual.toBoundedPosHomFun`, `StrongDual.toBoundedPosHomFun_apply`,
  `StrongDual.norm_toBoundedPosHomFun`, `StrongDual.toBoundedPosHomFunLI`.
* `Convex.minRealPosHom`, `Convex.minRealPosHom_apply`, `Convex.norm_minRealPosHom`,
  `Convex.minRealPosHom_not_additive`, `Convex.forall_toBoundedPosHomFun_ne_minRealPosHom`,
  `Convex.not_isPositivelyHomogeneous_sq`, `Convex.sq_notMem_posHomSubmodule`,
  `Convex.unboundedPlanarPosHom`, `Convex.unboundedPlanarPosHom_apply`,
  `Convex.isPositivelyHomogeneous_unboundedPlanarPosHom`,
  `Convex.not_bddAbove_abs_unboundedPlanarPosHom_closedBall`.

## References

* Youcef Askoura, *The Dunford-Choquet integral*, arXiv:2606.15170 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Convex

open Filter Topology
open scoped NNReal

/-! ### 1. Real Subspace of Positively Homogeneous Functions -/

section Submodule

/-- The zero function `0 : E → ℝ` is positively homogeneous. -/
theorem isPositivelyHomogeneous_zero {E : Type*} [SMul ℝ E] :
    IsPositivelyHomogeneous (0 : E → ℝ) :=
  isPositivelyHomogeneous_iff.mpr fun _ _ _ ↦ by simp

/-- Pointwise negation preserves `IsPositivelyHomogeneous`. -/
theorem IsPositivelyHomogeneous.neg {E : Type*} [SMul ℝ E] {f : E → ℝ}
    (hf : IsPositivelyHomogeneous f) : IsPositivelyHomogeneous (fun x ↦ -f x) :=
  isPositivelyHomogeneous_iff.mpr fun x _ ht ↦ by
    rw [isPositivelyHomogeneous_iff.mp hf x ht, mul_neg]

/-- Pointwise subtraction preserves `IsPositivelyHomogeneous`. -/
theorem IsPositivelyHomogeneous.sub {E : Type*} [SMul ℝ E] {f g : E → ℝ}
    (hf : IsPositivelyHomogeneous f) (hg : IsPositivelyHomogeneous g) :
    IsPositivelyHomogeneous (fun x ↦ f x - g x) :=
  isPositivelyHomogeneous_iff.mpr fun x _ ht ↦ by
    rw [isPositivelyHomogeneous_iff.mp hf x ht, isPositivelyHomogeneous_iff.mp hg x ht, mul_sub]

/-- Pointwise minimum preserves `IsPositivelyHomogeneous`. -/
theorem IsPositivelyHomogeneous.inf {E : Type*} [SMul ℝ E] {f g : E → ℝ}
    (hf : IsPositivelyHomogeneous f) (hg : IsPositivelyHomogeneous g) :
    IsPositivelyHomogeneous (fun x ↦ min (f x) (g x)) :=
  isPositivelyHomogeneous_iff.mpr fun x _ ht ↦ by
    rw [isPositivelyHomogeneous_iff.mp hf x ht, isPositivelyHomogeneous_iff.mp hg x ht,
      mul_min_of_nonneg _ _ ht]

/-- The `ℝ`-submodule of positively homogeneous functions `f : E → ℝ` on a real module `E`. -/
def posHomSubmodule (E : Type*) [AddCommMonoid E] [Module ℝ E] : Submodule ℝ (E → ℝ) where
  carrier := {f | IsPositivelyHomogeneous f}
  zero_mem' := isPositivelyHomogeneous_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Carrier set of `Convex.posHomSubmodule`. -/
@[simp]
theorem coe_posHomSubmodule (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    (posHomSubmodule E : Set (E → ℝ)) = {f | IsPositivelyHomogeneous f} := rfl

@[simp, grind =]
theorem mem_posHomSubmodule_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    f ∈ posHomSubmodule E ↔ IsPositivelyHomogeneous f := Iff.rfl

end Submodule

/-! ### 2. Positively Homogeneous Functions Bounded on the Closed Unit Ball -/

/-- The type of positively homogeneous functions `f : E → ℝ` on a real seminormed space `E` whose
absolute value is bounded above on the closed unit ball `Metric.closedBall 0 1`. -/
structure BoundedPosHomFun (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying function `E → ℝ`. -/
  toFun : E → ℝ
  /-- Positive homogeneity of `toFun`. -/
  posHom' : IsPositivelyHomogeneous toFun
  /-- Boundedness above of `x ↦ |toFun x|` on the closed unit ball `Metric.closedBall 0 1`. -/
  bddAbove_abs_closedBall' : BddAbove ((fun x ↦ |toFun x|) '' Metric.closedBall 0 1)

namespace BoundedPosHomFun

section Basic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` coercion of a `BoundedPosHomFun E` to a function `E → ℝ`. -/
instance instFunLike : FunLike (BoundedPosHomFun E) E ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem toFun_eq_coe (f : BoundedPosHomFun E) : f.toFun = f := rfl

@[simp, grind =]
theorem coe_mk (f : E → ℝ) (hf : IsPositivelyHomogeneous f)
    (hb : BddAbove ((fun x ↦ |f x|) '' Metric.closedBall 0 1)) :
    ⇑(mk f hf hb) = f := rfl

/-- Pointwise extensionality for `BoundedPosHomFun E`. -/
@[ext]
theorem ext {f g : BoundedPosHomFun E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `f : BoundedPosHomFun E` is positively homogeneous. -/
theorem posHom (f : BoundedPosHomFun E) : IsPositivelyHomogeneous f := f.posHom'

/-- Every `f : BoundedPosHomFun E` maps `0` to `0`. -/
@[simp, grind =]
theorem map_zero (f : BoundedPosHomFun E) : f 0 = 0 := f.posHom.map_zero

/-- Nonnegative scalar homogeneity `f (t • x) = t * f x` for `f : BoundedPosHomFun E` and
`0 ≤ t`. -/
theorem map_smul_of_nonneg (f : BoundedPosHomFun E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    f (t • x) = t * f x :=
  isPositivelyHomogeneous_iff.mp f.posHom x ht

/-- For `f : BoundedPosHomFun E`, `x ↦ |f x|` is bounded above on `Metric.closedBall 0 1`. -/
theorem bddAbove_abs_closedBall (f : BoundedPosHomFun E) :
    BddAbove ((fun x ↦ |f x|) '' Metric.closedBall 0 1) :=
  f.bddAbove_abs_closedBall'

/-- Construct an element of `BoundedPosHomFun E` from a positively homogeneous function `f : E → ℝ`
and a uniform bound `|f x| ≤ C` on `Metric.closedBall 0 1`. -/
def ofBound (f : E → ℝ) (hf : IsPositivelyHomogeneous f) {C : ℝ}
    (hC : ∀ x ∈ Metric.closedBall 0 1, |f x| ≤ C) : BoundedPosHomFun E where
  toFun := f
  posHom' := hf
  bddAbove_abs_closedBall' := ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

@[simp, grind =]
theorem ofBound_apply (f : E → ℝ) (hf : IsPositivelyHomogeneous f) {C : ℝ}
    (hC : ∀ x ∈ Metric.closedBall 0 1, |f x| ≤ C) (x : E) :
    ofBound f hf hC x = f x := rfl

/-! #### Pointwise Algebraic Structure -/

/-- The zero bounded positively homogeneous function. -/
instance instZero : Zero (BoundedPosHomFun E) where
  zero := ofBound 0 isPositivelyHomogeneous_zero (C := 0) fun _ _ ↦ by simp

/-- Pointwise addition on `BoundedPosHomFun E`. -/
instance instAdd : Add (BoundedPosHomFun E) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      posHom' := f.posHom.add g.posHom
      bddAbove_abs_closedBall' := by
        obtain ⟨Cf, hCf⟩ := f.bddAbove_abs_closedBall
        obtain ⟨Cg, hCg⟩ := g.bddAbove_abs_closedBall
        refine ⟨Cf + Cg, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (abs_add_le _ _).trans (add_le_add (hCf ⟨x, hx, rfl⟩) (hCg ⟨x, hx, rfl⟩)) }

/-- Pointwise negation on `BoundedPosHomFun E`. -/
instance instNeg : Neg (BoundedPosHomFun E) where
  neg f :=
    { toFun := fun x ↦ -f x
      posHom' := f.posHom.neg
      bddAbove_abs_closedBall' := by
        obtain ⟨Cf, hCf⟩ := f.bddAbove_abs_closedBall
        refine ⟨Cf, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simpa only [abs_neg] using hCf ⟨x, hx, rfl⟩ }

/-- Pointwise subtraction on `BoundedPosHomFun E`. -/
instance instSub : Sub (BoundedPosHomFun E) where
  sub f g :=
    { toFun := fun x ↦ f x - g x
      posHom' := f.posHom.sub g.posHom
      bddAbove_abs_closedBall' := by
        obtain ⟨Cf, hCf⟩ := f.bddAbove_abs_closedBall
        obtain ⟨Cg, hCg⟩ := g.bddAbove_abs_closedBall
        refine ⟨Cf + Cg, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (abs_sub _ _).trans (add_le_add (hCf ⟨x, hx, rfl⟩) (hCg ⟨x, hx, rfl⟩)) }

/-- Pointwise real scalar multiplication on `BoundedPosHomFun E`. -/
instance instSMulReal : SMul ℝ (BoundedPosHomFun E) where
  smul c f :=
    { toFun := fun x ↦ c * f x
      posHom' := f.posHom.smul c
      bddAbove_abs_closedBall' := by
        obtain ⟨Cf, hCf⟩ := f.bddAbove_abs_closedBall
        refine ⟨|c| * Cf, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hCf ⟨x, hx, rfl⟩) (abs_nonneg c) }

@[simp, grind =]
theorem zero_apply (x : E) : (0 : BoundedPosHomFun E) x = 0 := rfl

@[simp, grind =]
theorem add_apply (f g : BoundedPosHomFun E) (x : E) : (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem neg_apply (f : BoundedPosHomFun E) (x : E) : (-f) x = -f x := rfl

@[simp, grind =]
theorem sub_apply (f g : BoundedPosHomFun E) (x : E) : (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (f : BoundedPosHomFun E) (x : E) : (c • f) x = c * f x := rfl

/-- `BoundedPosHomFun E` is an additive commutative group under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (BoundedPosHomFun E) where
  add_assoc f g h := by ext x; exact add_assoc (f x) (g x) (h x)
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext x; exact neg_add_cancel (f x)
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg (f x) (g x)
  add_comm f g := by ext x; exact add_comm (f x) (g x)

/-- `BoundedPosHomFun E` is a module over `ℝ` under pointwise scalar multiplication. -/
instance instModuleReal : Module ℝ (BoundedPosHomFun E) where
  one_smul f := by ext x; exact one_mul (f x)
  mul_smul a b f := by ext x; exact mul_assoc a b (f x)
  smul_zero a := by ext x; exact mul_zero a
  smul_add a f g := by ext x; exact mul_add a (f x) (g x)
  add_smul a b f := by ext x; exact add_mul a b (f x)
  zero_smul f := by ext x; exact zero_mul (f x)

/-! #### Closed-Ball Supremum Norm, Normed Space, and Completeness -/

/-- Closed-unit-ball supremum norm `‖f‖ = sSup ((fun x ↦ |f x|) '' Metric.closedBall 0 1)` on
`BoundedPosHomFun E`. -/
noncomputable instance instNorm : Norm (BoundedPosHomFun E) where
  norm f := sSup ((fun x ↦ |f x|) '' Metric.closedBall 0 1)

/-- Definitional expansion of the norm on `BoundedPosHomFun E`. -/
theorem norm_def (f : BoundedPosHomFun E) :
    ‖f‖ = sSup ((fun x ↦ |f x|) '' Metric.closedBall 0 1) := rfl

/-- Pointwise bound `|f x| ≤ ‖f‖` for every `x` in the closed unit ball `Metric.closedBall 0 1`. -/
theorem abs_apply_le_norm_of_mem_closedBall (f : BoundedPosHomFun E) {x : E}
    (hx : x ∈ Metric.closedBall 0 1) : |f x| ≤ ‖f‖ :=
  le_csSup f.bddAbove_abs_closedBall ⟨x, hx, rfl⟩

/-- Nonnegativity of the closed-unit-ball supremum norm on `BoundedPosHomFun E`. -/
theorem norm_nonneg (f : BoundedPosHomFun E) : 0 ≤ ‖f‖ :=
  (abs_nonneg (f 0)).trans
    (f.abs_apply_le_norm_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one))

/-- Every `f : BoundedPosHomFun E` vanishes at vectors `x : E` of seminorm zero. -/
theorem apply_eq_zero_of_norm_eq_zero (f : BoundedPosHomFun E) {x : E} (hx : ‖x‖ = 0) :
    f x = 0 := by
  by_contra hfx
  have hpos : 0 < |f x| := abs_pos.mpr hfx
  set t : ℝ := (‖f‖ + 1) / |f x|
  have ht : 0 ≤ t := div_nonneg (by linarith [f.norm_nonneg]) hpos.le
  have ht_mem : t • x ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hx, mul_zero]
    exact zero_le_one
  have hle : |f (t • x)| ≤ ‖f‖ := f.abs_apply_le_norm_of_mem_closedBall ht_mem
  rw [f.map_smul_of_nonneg ht, abs_mul, abs_of_nonneg ht, div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

/-- Global linear bound `|f x| ≤ ‖f‖ * ‖x‖` valid for all `f : BoundedPosHomFun E` and `x : E`. -/
theorem abs_apply_le_norm_mul_norm (f : BoundedPosHomFun E) (x : E) :
    |f x| ≤ ‖f‖ * ‖x‖ := by
  rcases eq_or_lt_of_le (_root_.norm_nonneg x) with hnx | hnx
  · rw [f.apply_eq_zero_of_norm_eq_zero hnx.symm, abs_zero, ← hnx, mul_zero]
  · have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    calc
      |f x| = |f (‖x‖ • (‖x‖⁻¹ • x))| := by rw [← hx_eq]
      _ = ‖x‖ * |f (‖x‖⁻¹ • x)| := by
        rw [f.map_smul_of_nonneg hnx.le, abs_mul, abs_of_nonneg hnx.le]
      _ ≤ ‖x‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_left (f.abs_apply_le_norm_of_mem_closedBall hu) hnx.le
      _ = ‖f‖ * ‖x‖ := mul_comm _ _

/-- Signed global linear bound `f x ≤ ‖f‖ * ‖x‖` for all `f : BoundedPosHomFun E` and `x : E`. -/
theorem apply_le_norm_mul_norm (f : BoundedPosHomFun E) (x : E) :
    f x ≤ ‖f‖ * ‖x‖ :=
  (le_abs_self (f x)).trans (f.abs_apply_le_norm_mul_norm x)

/-- Upper bound criterion for `‖f‖`: if `0 ≤ C` and `|f x| ≤ C` on `Metric.closedBall 0 1`, then
`‖f‖ ≤ C`. -/
theorem norm_le_of_forall_closedBall (f : BoundedPosHomFun E) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ Metric.closedBall 0 1, |f x| ≤ C) : ‖f‖ ≤ C := by
  rw [norm_def]
  exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hC x hx) hC₀

/-- Characterization `‖f‖ ≤ C ↔ ∀ x ∈ Metric.closedBall 0 1, |f x| ≤ C` for `0 ≤ C`. -/
theorem norm_le_iff {f : BoundedPosHomFun E} {C : ℝ} (hC₀ : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x ∈ Metric.closedBall 0 1, |f x| ≤ C :=
  ⟨fun h _ hx ↦ (f.abs_apply_le_norm_of_mem_closedBall hx).trans h,
    f.norm_le_of_forall_closedBall hC₀⟩

/-- Norm bound for `BoundedPosHomFun.ofBound` when `0 ≤ C`. -/
theorem norm_ofBound_le (f : E → ℝ) (hf : IsPositivelyHomogeneous f) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ Metric.closedBall 0 1, |f x| ≤ C) :
    ‖ofBound f hf hC‖ ≤ C :=
  (ofBound f hf hC).norm_le_of_forall_closedBall hC₀ hC

/-- Definite separation of the norm on `BoundedPosHomFun E`: `‖f‖ = 0 ↔ f = 0`. -/
theorem norm_eq_zero_iff {f : BoundedPosHomFun E} : ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext x
    rw [zero_apply]
    refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
    simpa [h] using f.abs_apply_le_norm_mul_norm x
  · rintro rfl
    exact le_antisymm (norm_le_of_forall_closedBall 0 le_rfl fun _ _ ↦ by simp) (norm_nonneg 0)

private lemma norm_add_le_aux (f g : BoundedPosHomFun E) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (f + g).norm_le_of_forall_closedBall (add_nonneg f.norm_nonneg g.norm_nonneg) fun x hx ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (f.abs_apply_le_norm_of_mem_closedBall hx)
      (g.abs_apply_le_norm_of_mem_closedBall hx))

private lemma norm_smul_le_aux (c : ℝ) (f : BoundedPosHomFun E) : ‖c • f‖ ≤ ‖c‖ * ‖f‖ :=
  (c • f).norm_le_of_forall_closedBall (mul_nonneg (_root_.norm_nonneg c) f.norm_nonneg)
    fun x hx ↦ by
      rw [smul_apply, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (f.abs_apply_le_norm_of_mem_closedBall hx)
        (_root_.norm_nonneg c)

private lemma norm_smul_aux (c : ℝ) (f : BoundedPosHomFun E) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  refine le_antisymm (norm_smul_le_aux c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [norm_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv : ‖f‖ ≤ ‖c‖⁻¹ * ‖c • f‖ := by
      simpa [inv_smul_smul₀ hc f] using norm_smul_le_aux c⁻¹ (c • f)
    have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- `BoundedPosHomFun E` is a real normed additive commutative group under the closed-unit-ball
supremum norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedPosHomFun E) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := by exact norm_nonneg
      norm_smul := by exact norm_smul_aux
      norm_triangle := by exact norm_add_le_aux
      norm_eq_zero_iff := by intro f; exact norm_eq_zero_iff }

/-- `BoundedPosHomFun E` is a real normed vector space. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedPosHomFun E) :=
  NormedSpace.ofCore
    { norm_nonneg := by exact norm_nonneg
      norm_smul := by exact norm_smul_aux
      norm_triangle := by exact norm_add_le_aux
      norm_eq_zero_iff := by intro f; exact norm_eq_zero_iff }

/-- `BoundedPosHomFun E` is a complete metric space (Banach space). -/
noncomputable instance instCompleteSpace : CompleteSpace (BoundedPosHomFun E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_pt : ∀ x : E, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    have hlip : LipschitzWith ⟨‖x‖, _root_.norm_nonneg x⟩ (fun f : BoundedPosHomFun E ↦ f x) :=
      LipschitzWith.of_dist_le_mul fun f g ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← sub_apply, mul_comm]
        exact (f - g).abs_apply_le_norm_mul_norm x
    exact hlip.uniformContinuous.comp_cauchySeq hu
  classical
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hu_pt x)
  have hg_posHom : IsPositivelyHomogeneous g :=
    isPositivelyHomogeneous_iff.mpr fun x t ht ↦ by
      have h1 : Tendsto (fun n ↦ u n (t • x)) atTop (𝓝 (g (t • x))) := hg (t • x)
      have h2 : Tendsto (fun n ↦ u n (t • x)) atTop (𝓝 (t * g x)) := by
        simpa only [(u _).map_smul_of_nonneg ht x] using (hg x).const_mul t
      exact tendsto_nhds_unique h1 h2
  have hbound_tail : ∀ {N : ℕ} {δ : ℝ}, (∀ m ≥ N, ∀ n ≥ N, dist (u n) (u m) < δ) →
      ∀ m ≥ N, ∀ x ∈ Metric.closedBall (0 : E) 1, |g x - u m x| ≤ δ := by
    intro N δ hN m hm x hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    have hlim : Tendsto (fun n ↦ |u n x - u m x|) atTop (𝓝 |g x - u m x|) :=
      ((hg x).sub_const (u m x)).abs
    refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    calc
      |u n x - u m x| = |(u n - u m) x| := rfl
      _ ≤ ‖u n - u m‖ * ‖x‖ := (u n - u m).abs_apply_le_norm_mul_norm x
      _ ≤ ‖u n - u m‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (_root_.norm_nonneg _)
      _ = dist (u n) (u m) := by rw [mul_one, dist_eq_norm]
      _ ≤ δ := (hN m hm n hn).le
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hg_ball : ∀ x ∈ Metric.closedBall (0 : E) 1, |g x| ≤ 1 + ‖u N₀‖ := fun x hx ↦ by
    have hdiff := hbound_tail (fun m hm n hn ↦ hN₀ n hn m hm) N₀ le_rfl x hx
    have hN₀_le := (u N₀).abs_apply_le_norm_of_mem_closedBall hx
    linarith [abs_sub_abs_le_abs_sub (g x) (u N₀ x)]
  let G : BoundedPosHomFun E := ofBound g hg_posHom hg_ball
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hle : ‖G - u m‖ ≤ ε / 2 :=
    (G - u m).norm_le_of_forall_closedBall (half_pos hε).le fun x hx ↦
      hbound_tail (fun m' hm' n' hn' ↦ hN n' hn' m' hm') m hm x hx
  linarith

/-! ### 3. Linear Inclusion into `posHomSubmodule` -/

/-- Canonical `ℝ`-linear inclusion of `BoundedPosHomFun E` into `posHomSubmodule E`. -/
def toPosHomSubmodule : BoundedPosHomFun E →ₗ[ℝ] posHomSubmodule E where
  toFun f := ⟨f, f.posHom⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem coe_toPosHomSubmodule (f : BoundedPosHomFun E) :
    ((toPosHomSubmodule f : posHomSubmodule E) : E → ℝ) = f := rfl

/-- The canonical linear inclusion `BoundedPosHomFun.toPosHomSubmodule` is injective. -/
theorem injective_toPosHomSubmodule :
    Function.Injective (toPosHomSubmodule (E := E)) := by
  intro f g h
  ext x
  exact congrFun (congrArg Subtype.val h) x

end Basic

end BoundedPosHomFun

end Convex

/-! ### 4. Isometric Embedding of the Continuous Dual `StrongDual ℝ E` -/

namespace StrongDual

section BoundedPosHom

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- View a continuous real linear functional `l : StrongDual ℝ E` as an element of
`Convex.BoundedPosHomFun E`. -/
noncomputable def toBoundedPosHomFun (l : StrongDual ℝ E) : Convex.BoundedPosHomFun E :=
  Convex.BoundedPosHomFun.ofBound l
    (Convex.isPositivelyHomogeneous_iff.mpr fun x t _ ↦ by rw [map_smul, smul_eq_mul])
    (C := ‖l‖) fun x hx ↦ by
      have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
      calc
        |l x| = ‖l x‖ := (Real.norm_eq_abs (l x)).symm
        _ ≤ ‖l‖ * ‖x‖ := l.le_opNorm x
        _ ≤ ‖l‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg l)
        _ = ‖l‖ := mul_one ‖l‖

@[simp, grind =]
theorem toBoundedPosHomFun_apply (l : StrongDual ℝ E) (x : E) :
    l.toBoundedPosHomFun x = l x := rfl

/-- The closed-unit-ball supremum norm of `l.toBoundedPosHomFun` equals the operator norm `‖l‖`. -/
@[simp]
theorem norm_toBoundedPosHomFun (l : StrongDual ℝ E) :
    ‖l.toBoundedPosHomFun‖ = ‖l‖ := by
  refine le_antisymm ?_ ?_
  · exact Convex.BoundedPosHomFun.norm_ofBound_le _ _ (norm_nonneg l) _
  · refine l.opNorm_le_bound (norm_nonneg l.toBoundedPosHomFun) fun x ↦ ?_
    rw [Real.norm_eq_abs, ← toBoundedPosHomFun_apply]
    exact l.toBoundedPosHomFun.abs_apply_le_norm_mul_norm x

/-- Canonical `ℝ`-linear isometric embedding of `StrongDual ℝ E` into
`Convex.BoundedPosHomFun E`. -/
noncomputable def toBoundedPosHomFunLI : StrongDual ℝ E →ₗᵢ[ℝ] Convex.BoundedPosHomFun E where
  toFun := toBoundedPosHomFun
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' := norm_toBoundedPosHomFun

@[simp, grind =]
theorem toBoundedPosHomFunLI_apply (l : StrongDual ℝ E) :
    toBoundedPosHomFunLI l = l.toBoundedPosHomFun := rfl

end BoundedPosHom

end StrongDual

/-! ### 5. Concrete Positive and Negative Witnesses -/

namespace Convex

section Witnesses

/-- The piecewise linear positively homogeneous function `α ↦ min α (2 * α)` on `ℝ`, bundled as
an element of `BoundedPosHomFun ℝ`. -/
noncomputable def minRealPosHom : BoundedPosHomFun ℝ :=
  BoundedPosHomFun.ofBound (fun α : ℝ ↦ min α (2 * α))
    ((isPositivelyHomogeneous_iff.mpr fun _ _ _ ↦ rfl).inf
      ((isPositivelyHomogeneous_iff.mpr fun _ _ _ ↦ rfl).smul 2))
    (C := 2) fun α hα ↦ by
      have hα_abs : |α| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hα
      rcases le_total 0 α with h0 | h0
      · have hmin : min α (2 * α) = α := min_eq_left (by linarith)
        rw [hmin]
        linarith
      · have hmin : min α (2 * α) = 2 * α := min_eq_right (by linarith)
        rw [hmin, abs_mul, abs_of_pos zero_lt_two]
        linarith

@[simp, grind =]
theorem minRealPosHom_apply (α : ℝ) : minRealPosHom α = min α (2 * α) := rfl

/-- The norm of `Convex.minRealPosHom` in `BoundedPosHomFun ℝ` equals `2`. -/
@[simp]
theorem norm_minRealPosHom : ‖minRealPosHom‖ = 2 := by
  refine le_antisymm (BoundedPosHomFun.norm_ofBound_le _ _ zero_le_two _) ?_
  have hmem : (-1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by
    simp [Metric.mem_closedBall]
  have hle := minRealPosHom.abs_apply_le_norm_of_mem_closedBall hmem
  have hval : |minRealPosHom (-1)| = 2 := by
    rw [minRealPosHom_apply]
    norm_num
  linarith

/-- `Convex.minRealPosHom` is not additive: `minRealPosHom (1 + (-1)) ≠ minRealPosHom 1 +
minRealPosHom (-1)`. -/
theorem minRealPosHom_not_additive :
    minRealPosHom (1 + (-1)) ≠ minRealPosHom 1 + minRealPosHom (-1) := by
  rw [minRealPosHom_apply, minRealPosHom_apply, minRealPosHom_apply]
  norm_num

/-- `Convex.minRealPosHom` does not lie in the image of `StrongDual.toBoundedPosHomFun`, showing
that `StrongDual ℝ ℝ →ₗᵢ[ℝ] BoundedPosHomFun ℝ` is not surjective. -/
theorem forall_toBoundedPosHomFun_ne_minRealPosHom (l : StrongDual ℝ ℝ) :
    l.toBoundedPosHomFun ≠ minRealPosHom := by
  intro h
  have h0 : minRealPosHom (1 + (-1)) = minRealPosHom 1 + minRealPosHom (-1) := by
    rw [← h, StrongDual.toBoundedPosHomFun_apply, StrongDual.toBoundedPosHomFun_apply,
      StrongDual.toBoundedPosHomFun_apply, map_add]
  exact minRealPosHom_not_additive h0

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is not positively homogeneous (of degree `1`). -/
theorem not_isPositivelyHomogeneous_sq : ¬ IsPositivelyHomogeneous (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have h2 := isPositivelyHomogeneous_iff.mp h 1 zero_le_two
  norm_num at h2

/-- The quadratic function `x ↦ x ^ 2` does not belong to `posHomSubmodule ℝ`. -/
theorem sq_notMem_posHomSubmodule : (fun x : ℝ ↦ x ^ 2) ∉ posHomSubmodule ℝ := by
  rw [mem_posHomSubmodule_iff]
  exact not_isPositivelyHomogeneous_sq

/-- Planar function `(x₀, x₁) ↦ x₀² / x₁` (extended by `0` on `x₁ = 0`) on
`EuclideanSpace ℝ (Fin 2)`, which is positively homogeneous of degree `1` yet unbounded on the
closed unit ball. -/
noncomputable def unboundedPlanarPosHom (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 1 = 0 then 0 else (x 0) ^ 2 / x 1

theorem unboundedPlanarPosHom_def :
    unboundedPlanarPosHom = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if x 1 = 0 then 0 else (x 0) ^ 2 / x 1 := rfl

@[simp, grind =]
theorem unboundedPlanarPosHom_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unboundedPlanarPosHom x = if x 1 = 0 then 0 else (x 0) ^ 2 / x 1 := rfl

/-- `Convex.unboundedPlanarPosHom` is positively homogeneous of degree `1`. -/
theorem isPositivelyHomogeneous_unboundedPlanarPosHom :
    IsPositivelyHomogeneous unboundedPlanarPosHom := by
  refine isPositivelyHomogeneous_iff.mpr fun x t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [unboundedPlanarPosHom_apply]
  · simp only [unboundedPlanarPosHom_apply, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
      ht_pos.ne', false_or]
    split_ifs with hx1
    · simp
    · field_simp [ht_pos.ne', hx1]

/-- `Convex.unboundedPlanarPosHom` is unbounded in absolute value on the closed unit ball of
`EuclideanSpace ℝ (Fin 2)`, showing that `BoundedPosHomFun.toPosHomSubmodule` is not surjective
even in dimension `2`. -/
theorem not_bddAbove_abs_unboundedPlanarPosHom_closedBall :
    ¬ BddAbove ((fun x ↦ |unboundedPlanarPosHom x|) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro ⟨C, hC⟩
  set M : ℝ := max C 1
  have hM_one : 1 ≤ M := le_max_right C 1
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_one
  set ε : ℝ := 1 / (8 * M)
  have hε_pos : 0 < ε := div_pos zero_lt_one (by positivity)
  have hε_le : ε ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, ε]
  have hv_ball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hv_val : |unboundedPlanarPosHom v| = 2 * M := by
    have hv1 : v 1 = ε := rfl
    have hv0 : v 0 = 1 / 2 := rfl
    have hval : unboundedPlanarPosHom v = 2 * M := by
      simp only [unboundedPlanarPosHom, hv1, hv0, hε_pos.ne', ↓reduceIte, ε]
      field_simp [hM_pos.ne']
      ring
    rw [hval, abs_of_pos (by positivity)]
  have hle : |unboundedPlanarPosHom v| ≤ C := hC ⟨v, hv_ball, rfl⟩
  have hCM : C ≤ M := le_max_left C 1
  linarith

end Witnesses

end Convex
