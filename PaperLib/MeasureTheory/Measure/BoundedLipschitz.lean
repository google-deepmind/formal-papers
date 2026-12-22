module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bounded Lipschitz Maps

Develops the Banach space `MeasureTheory.BoundedLipschitzMap X F` of bounded Lipschitz maps from
a pseudometric space `X` into a normed additive commutative group `F`, equipped with the
Fortet–Mourier test norm `‖f‖ = max ‖f‖_∞ |f|_Lip`, together with pullback along Lipschitz maps,
real algebra multiplication bounds, thickened-indicator and cutoff test functions, and Dudley's
uniform inf-convolution density theorem in the space of bounded uniformly continuous functions.

## Main declarations

- `MeasureTheory.BoundedLipschitzMap`: bundled bounded Lipschitz maps `X → F`.
- `MeasureTheory.BoundedLipschitzMap.lipConst`: optimal nonnegative Lipschitz seminorm.
- `MeasureTheory.BoundedLipschitzMap.instNormedAddCommGroup`,
  `MeasureTheory.BoundedLipschitzMap.instNormedSpace`,
  `MeasureTheory.BoundedLipschitzMap.instCompleteSpace`: Banach space structure.
- `MeasureTheory.BoundedLipschitzMap.const`, `MeasureTheory.BoundedLipschitzMap.compLipschitz`,
  `MeasureTheory.BoundedLipschitzMap.norm_compLipschitz_le`,
  `MeasureTheory.BoundedLipschitzMap.norm_mul_le_two_mul`.
- `MeasureTheory.BoundedLipschitzMap.cutoffBall`,
  `MeasureTheory.BoundedLipschitzMap.thickenedIndicator`: canonical cutoff and thickened indicator
  bounded Lipschitz test functions.
- `MeasureTheory.BoundedLipschitzMap.uniformContinuous_zeroAtInfty`,
  `MeasureTheory.BoundedLipschitzMap.exists_norm_sub_lt_of_uniformContinuous`: uniform continuity
  of functions vanishing at infinity and Dudley's inf-convolution density of `BL(X, ℝ)` in
  `U_b(X, ℝ)`.

Following R. M.
Dudley, *Convergence of Baire measures*, Studia Math. 27 (1966, 251–268; V. I. Bogachev,
*Measure Theory*, Vol. II, Chapter 8; C. Düll, P. Gwiazda, A. Marciniak-Czochra, and J.
Skrzeczkowski, *Spaces of Measures and their Applications to Structured Population Models*,
Cambridge University Press, 2021).

- `def:mt-bl-bounded-lipschitz-map` — `MeasureTheory.BoundedLipschitzMap`,
  `MeasureTheory.BoundedLipschitzMap.lipConst`, `MeasureTheory.BoundedLipschitzMap.const`,
  `MeasureTheory.BoundedLipschitzMap.compLipschitz`.
- `thm:mt-bl-bounded-lipschitz-banach` —
  `MeasureTheory.BoundedLipschitzMap.instNormedAddCommGroup`,
  `MeasureTheory.BoundedLipschitzMap.instNormedSpace`,
  `MeasureTheory.BoundedLipschitzMap.instCompleteSpace`,
  `MeasureTheory.BoundedLipschitzMap.norm_mul_le_two_mul`,
  `MeasureTheory.BoundedLipschitzMap.norm_compLipschitz_le`.
- `thm:mt-bl-dudley-density` —
  `MeasureTheory.BoundedLipschitzMap.cutoffBall`,
  `MeasureTheory.BoundedLipschitzMap.uniformContinuous_zeroAtInfty`,
  `MeasureTheory.BoundedLipschitzMap.exists_norm_sub_lt_of_uniformContinuous`.

## References

* Sander C. Hille, Rainey Lyons, Adrian Muntean, *Invariance properties of the solution operator
  for measure-valued semilinear transport equations*, arXiv:2501.18026 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal ZeroAtInfty

universe u v w

namespace MeasureTheory

/-- Bundled bounded Lipschitz maps from a pseudometric space `X` into a normed group `F`,
equipped with the Fortet–Mourier test norm `max ‖f‖_∞ |f|_Lip`. -/
structure BoundedLipschitzMap (X : Type u) (F : Type v)
    [PseudoMetricSpace X] [NormedAddCommGroup F] where
  /-- Underlying bounded continuous map. -/
  toBoundedContinuousFunction : X →ᵇ F
  /-- Existence of a finite Lipschitz constant for the underlying map. -/
  lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toBoundedContinuousFunction

namespace BoundedLipschitzMap

section Basic

variable {X : Type u} {F : Type v} {Y : Type w}
  [PseudoMetricSpace X] [NormedAddCommGroup F] [PseudoMetricSpace Y]

/-- `BoundedLipschitzMap X F` coerces to functions `X → F`. -/
instance instFunLike : FunLike (BoundedLipschitzMap X F) X F where
  coe f := ⇑f.toBoundedContinuousFunction
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Coercion from `BoundedLipschitzMap X F` to `X →ᵇ F`. -/
instance instCoeOutBCF : CoeOut (BoundedLipschitzMap X F) (X →ᵇ F) where
  coe := toBoundedContinuousFunction

@[ext]
theorem ext {f g : BoundedLipschitzMap X F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toBoundedContinuousFunction (f : BoundedLipschitzMap X F) :
    ⇑f.toBoundedContinuousFunction = ⇑f := rfl

@[simp, grind =]
theorem toBoundedContinuousFunction_apply (f : BoundedLipschitzMap X F) (x : X) :
    f.toBoundedContinuousFunction x = f x := rfl

/-- Every bounded Lipschitz map is continuous. -/
protected theorem continuous (f : BoundedLipschitzMap X F) : Continuous f :=
  f.toBoundedContinuousFunction.continuous

/-- Every bounded Lipschitz map is uniformly continuous. -/
protected theorem uniformContinuous (f : BoundedLipschitzMap X F) : UniformContinuous f :=
  f.lipschitz'.choose_spec.uniformContinuous

/-- Construct a `BoundedLipschitzMap X F` from a `K`-Lipschitz map and a uniform norm bound. -/
@[expose] def ofLipschitzBound (f : X → F) {K : ℝ≥0} (hf : LipschitzWith K f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : BoundedLipschitzMap X F where
  toBoundedContinuousFunction :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C hC
  lipschitz' := ⟨K, hf⟩

theorem ofLipschitzBound_def (f : X → F) {K : ℝ≥0} (hf : LipschitzWith K f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ofLipschitzBound f hf C hC =
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C hC, ⟨K, hf⟩⟩ := rfl

@[simp, grind =]
theorem ofLipschitzBound_apply (f : X → F) {K : ℝ≥0} (hf : LipschitzWith K f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (x : X) :
    ofLipschitzBound f hf C hC x = f x := rfl

/-- Optimal nonnegative Lipschitz seminorm of a bounded Lipschitz map. -/
@[expose] def lipConst (f : BoundedLipschitzMap X F) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ x y : X, dist (f x) (f y) ≤ K * dist x y}

theorem lipConst_def (f : BoundedLipschitzMap X F) :
    f.lipConst = sInf {K : ℝ | 0 ≤ K ∧ ∀ x y : X, dist (f x) (f y) ≤ K * dist x y} := rfl

private theorem lipSet_bddBelow (f : BoundedLipschitzMap X F) :
    BddBelow {K : ℝ | 0 ≤ K ∧ ∀ x y : X, dist (f x) (f y) ≤ K * dist x y} :=
  ⟨0, fun _ hK ↦ hK.1⟩

private theorem lipSet_nonempty (f : BoundedLipschitzMap X F) :
    {K : ℝ | 0 ≤ K ∧ ∀ x y : X, dist (f x) (f y) ≤ K * dist x y}.Nonempty := by
  obtain ⟨K, hK⟩ := f.lipschitz'
  exact ⟨K, K.coe_nonneg, fun x y ↦ hK.dist_le_mul x y⟩

/-- The optimal Lipschitz seminorm is nonnegative. -/
theorem lipConst_nonneg (f : BoundedLipschitzMap X F) : 0 ≤ f.lipConst :=
  le_csInf (lipSet_nonempty f) fun _ hK ↦ hK.1

/-- Pointwise Lipschitz bound with the optimal constant `f.lipConst`. -/
theorem dist_apply_le_lipConst_mul_dist (f : BoundedLipschitzMap X F) (x y : X) :
    dist (f x) (f y) ≤ f.lipConst * dist x y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hxy | hxy
  · obtain ⟨K, -, hK⟩ := lipSet_nonempty f
    have h0 : dist (f x) (f y) ≤ 0 := by simpa [← hxy] using hK x y
    simpa [← hxy] using h0
  · rw [← div_le_iff₀ hxy]
    exact le_csInf (lipSet_nonempty f) fun K hK ↦ (div_le_iff₀ hxy).mpr (hK.2 x y)

/-- Characterization of upper bounds on `f.lipConst` for nonnegative `K`. -/
@[simp, grind =]
theorem lipConst_le_iff {f : BoundedLipschitzMap X F} {K : ℝ} (hK : 0 ≤ K) :
    f.lipConst ≤ K ↔ ∀ x y : X, dist (f x) (f y) ≤ K * dist x y :=
  ⟨fun h x y ↦ (f.dist_apply_le_lipConst_mul_dist x y).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg),
   fun h ↦ csInf_le (lipSet_bddBelow f) ⟨hK, h⟩⟩

/-- Every `f : BoundedLipschitzMap X F` is `f.lipConst.toNNReal`-Lipschitz. -/
theorem lipschitzWith_lipConst (f : BoundedLipschitzMap X F) :
    LipschitzWith f.lipConst.toNNReal f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ f.lipConst_nonneg]; exact f.dist_apply_le_lipConst_mul_dist x y

/-- Pointwise additive commutative group structure on `BoundedLipschitzMap X F`. -/
instance instAddCommGroup : AddCommGroup (BoundedLipschitzMap X F) where
  zero := ⟨0, 0, by intro x y; simp⟩
  add f g := ⟨f.toBoundedContinuousFunction + g.toBoundedContinuousFunction, by
    obtain ⟨K₁, h₁⟩ := f.lipschitz'; obtain ⟨K₂, h₂⟩ := g.lipschitz'
    exact ⟨K₁ + K₂, h₁.add h₂⟩⟩
  neg f := ⟨-f.toBoundedContinuousFunction, by
    obtain ⟨K, h⟩ := f.lipschitz'; exact ⟨K, by intro x y; simpa using h x y⟩⟩
  sub f g := ⟨f.toBoundedContinuousFunction - g.toBoundedContinuousFunction, by
    obtain ⟨K₁, h₁⟩ := f.lipschitz'; obtain ⟨K₂, h₂⟩ := g.lipschitz'
    exact ⟨K₁ + K₂, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [sub_eq_add_neg, add_mul] using
        (dist_add_add_le (f x) (-g x) (f y) (-g y)).trans
          (add_le_add (h₁.dist_le_mul x y) (by simpa using h₂.dist_le_mul x y))⟩⟩
  nsmul n f := ⟨n • f.toBoundedContinuousFunction, by
    obtain ⟨K, h⟩ := f.lipschitz'
    exact ⟨n • K, LipschitzWith.of_dist_le_mul fun x y ↦ by
      calc dist (n • f x) (n • f y) = ‖n • (f x - f y)‖ := by rw [dist_eq_norm, ← nsmul_sub]
        _ ≤ n * ‖f x - f y‖ := norm_nsmul_le
        _ ≤ n * (K * dist x y) := mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using h.dist_le_mul x y) (Nat.cast_nonneg n)
        _ = ↑(n • K) * dist x y := by push_cast; ring⟩⟩
  zsmul z f := ⟨z • f.toBoundedContinuousFunction, by
    obtain ⟨K, h⟩ := f.lipschitz'
    exact ⟨‖z‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
      calc dist (z • f x) (z • f y) = ‖z • (f x - f y)‖ := by rw [dist_eq_norm, ← zsmul_sub]
        _ ≤ ‖z‖ * ‖f x - f y‖ := norm_zsmul_le _ _
        _ ≤ ‖z‖ * (K * dist x y) := mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using h.dist_le_mul x y) (norm_nonneg z)
        _ = ↑(‖z‖₊ * K) * dist x y := by simp [mul_assoc]⟩⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

@[simp, grind =] theorem toBoundedContinuousFunction_zero :
    (0 : BoundedLipschitzMap X F).toBoundedContinuousFunction = 0 := rfl

@[simp, grind =] theorem toBoundedContinuousFunction_add (f g : BoundedLipschitzMap X F) :
    (f + g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction + g.toBoundedContinuousFunction := rfl

@[simp, grind =] theorem toBoundedContinuousFunction_neg (f : BoundedLipschitzMap X F) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := rfl

@[simp, grind =] theorem toBoundedContinuousFunction_sub (f g : BoundedLipschitzMap X F) :
    (f - g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction - g.toBoundedContinuousFunction := rfl

@[simp, grind =] theorem zero_apply (x : X) : (0 : BoundedLipschitzMap X F) x = 0 := rfl

@[simp, grind =] theorem add_apply (f g : BoundedLipschitzMap X F) (x : X) :
    (f + g) x = f x + g x := rfl

@[simp, grind =] theorem neg_apply (f : BoundedLipschitzMap X F) (x : X) : (-f) x = -f x := rfl

@[simp, grind =] theorem sub_apply (f g : BoundedLipschitzMap X F) (x : X) :
    (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem lipConst_zero : (0 : BoundedLipschitzMap X F).lipConst = 0 :=
  le_antisymm ((lipConst_le_iff le_rfl).mpr fun _ _ ↦ by simp) (lipConst_nonneg 0)

@[simp, grind =]
theorem lipConst_neg (f : BoundedLipschitzMap X F) : (-f).lipConst = f.lipConst :=
  le_antisymm
    ((lipConst_le_iff f.lipConst_nonneg).mpr fun x y ↦ by
      simpa using f.dist_apply_le_lipConst_mul_dist x y)
    ((lipConst_le_iff (-f).lipConst_nonneg).mpr fun x y ↦ by
      simpa using (-f).dist_apply_le_lipConst_mul_dist x y)

theorem lipConst_add_le (f g : BoundedLipschitzMap X F) :
    (f + g).lipConst ≤ f.lipConst + g.lipConst :=
  (lipConst_le_iff (add_nonneg f.lipConst_nonneg g.lipConst_nonneg)).mpr fun x y ↦ by
    simpa [add_mul] using (dist_add_add_le (f x) (g x) (f y) (g y)).trans
      (add_le_add (f.dist_apply_le_lipConst_mul_dist x y) (g.dist_apply_le_lipConst_mul_dist x y))

/-- `BoundedLipschitzMap X F` is a normed additive commutative group under
`‖f‖ = max ‖f.toBoundedContinuousFunction‖ f.lipConst`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BoundedLipschitzMap X F) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ max ‖f.toBoundedContinuousFunction‖ f.lipConst
      map_zero' := by simp
      add_le' := fun f g ↦ max_le
        ((norm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((lipConst_add_le f g).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      neg' := fun f ↦ by simp
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        have hbcf : f.toBoundedContinuousFunction = 0 :=
          norm_le_zero_iff.mp ((le_max_left _ _).trans hf.le)
        ext x; exact congrArg (fun g : X →ᵇ F ↦ g x) hbcf }

theorem norm_def (f : BoundedLipschitzMap X F) :
    ‖f‖ = max ‖f.toBoundedContinuousFunction‖ f.lipConst := rfl

theorem dist_def (f g : BoundedLipschitzMap X F) :
    dist f g = max ‖(f - g).toBoundedContinuousFunction‖ (f - g).lipConst := by
  rw [dist_eq_norm, norm_def]

/-- The supremum norm is bounded by the bounded-Lipschitz norm. -/
theorem norm_toBoundedContinuousFunction_le (f : BoundedLipschitzMap X F) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ := le_max_left _ _

/-- Pointwise evaluation is bounded in norm by `‖f‖`. -/
theorem norm_apply_le (f : BoundedLipschitzMap X F) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans f.norm_toBoundedContinuousFunction_le

/-- The Lipschitz seminorm is bounded by the bounded-Lipschitz norm. -/
theorem lipConst_le_norm (f : BoundedLipschitzMap X F) : f.lipConst ≤ ‖f‖ := le_max_right _ _

/-- Upper bound characterization of the bounded-Lipschitz norm. -/
@[simp, grind =]
theorem norm_le_iff {f : BoundedLipschitzMap X F} {M : ℝ} :
    ‖f‖ ≤ M ↔ ‖f.toBoundedContinuousFunction‖ ≤ M ∧ f.lipConst ≤ M := max_le_iff

variable (X) in
/-- Constant map as an element of `BoundedLipschitzMap X F`. -/
@[expose] def const (c : F) : BoundedLipschitzMap X F where
  toBoundedContinuousFunction := BoundedContinuousFunction.const X c
  lipschitz' := ⟨0, LipschitzWith.const c⟩

theorem const_def (c : F) :
    const X c = ⟨BoundedContinuousFunction.const X c, ⟨0, LipschitzWith.const c⟩⟩ := rfl

@[simp, grind =]
theorem const_apply (c : F) (x : X) : const X c x = c := rfl

@[simp, grind =]
theorem toBoundedContinuousFunction_const (c : F) :
    (const X c).toBoundedContinuousFunction = BoundedContinuousFunction.const X c := rfl

@[simp, grind =]
theorem lipConst_const (c : F) : (const X c).lipConst = 0 :=
  le_antisymm ((lipConst_le_iff le_rfl).mpr fun _ _ ↦ by simp) (lipConst_nonneg _)

theorem norm_const_le (c : F) : ‖const X c‖ ≤ ‖c‖ :=
  norm_le_iff.mpr ⟨BoundedContinuousFunction.norm_const_le c, by simp⟩

@[simp]
theorem norm_const [Nonempty X] (c : F) : ‖const X c‖ = ‖c‖ := by
  rw [norm_def, toBoundedContinuousFunction_const, lipConst_const,
    BoundedContinuousFunction.norm_const_eq c, max_eq_left (norm_nonneg c)]

/-- Pullback of a bounded Lipschitz map along a `K`-Lipschitz map `Φ : Y → X`. -/
@[expose] def compLipschitz (f : BoundedLipschitzMap X F) {Φ : Y → X} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) : BoundedLipschitzMap Y F where
  toBoundedContinuousFunction :=
    f.toBoundedContinuousFunction.compContinuous ⟨Φ, hΦ.continuous⟩
  lipschitz' := ⟨f.lipschitz'.choose * K, f.lipschitz'.choose_spec.comp hΦ⟩

theorem compLipschitz_def (f : BoundedLipschitzMap X F) {Φ : Y → X} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) :
    f.compLipschitz hΦ =
      ⟨f.toBoundedContinuousFunction.compContinuous ⟨Φ, hΦ.continuous⟩,
        ⟨f.lipschitz'.choose * K, f.lipschitz'.choose_spec.comp hΦ⟩⟩ := rfl

@[simp, grind =]
theorem compLipschitz_apply (f : BoundedLipschitzMap X F) {Φ : Y → X} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) (y : Y) :
    f.compLipschitz hΦ y = f (Φ y) := rfl

/-- Lipschitz seminorm bound under composition with a `K`-Lipschitz map. -/
theorem lipConst_compLipschitz_le (f : BoundedLipschitzMap X F) {Φ : Y → X} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) :
    (f.compLipschitz hΦ).lipConst ≤ f.lipConst * (K : ℝ) :=
  (lipConst_le_iff (mul_nonneg f.lipConst_nonneg K.coe_nonneg)).mpr fun y₁ y₂ ↦ by
    calc dist (f (Φ y₁)) (f (Φ y₂))
        ≤ f.lipConst * dist (Φ y₁) (Φ y₂) := f.dist_apply_le_lipConst_mul_dist _ _
      _ ≤ f.lipConst * ((K : ℝ) * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left (hΦ.dist_le_mul y₁ y₂) f.lipConst_nonneg
      _ = f.lipConst * (K : ℝ) * dist y₁ y₂ := (mul_assoc _ _ _).symm

/-- Bounded-Lipschitz norm bound `‖f ∘ Φ‖ ≤ max 1 K * ‖f‖` under a `K`-Lipschitz map `Φ`. -/
theorem norm_compLipschitz_le (f : BoundedLipschitzMap X F) {Φ : Y → X} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) :
    ‖f.compLipschitz hΦ‖ ≤ max 1 (K : ℝ) * ‖f‖ := by
  refine norm_le_iff.mpr ⟨?_, ?_⟩
  · refine (BoundedContinuousFunction.norm_compContinuous_le _ _).trans ?_
    calc ‖f.toBoundedContinuousFunction‖ ≤ 1 * ‖f‖ := by
          simp [f.norm_toBoundedContinuousFunction_le]
      _ ≤ max 1 (K : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)
  · calc (f.compLipschitz hΦ).lipConst ≤ f.lipConst * (K : ℝ) := f.lipConst_compLipschitz_le hΦ
      _ ≤ ‖f‖ * max 1 (K : ℝ) :=
          mul_le_mul f.lipConst_le_norm (le_max_right _ _) K.coe_nonneg (norm_nonneg f)
      _ = max 1 (K : ℝ) * ‖f‖ := mul_comm _ _

/-- `BoundedLipschitzMap X F` is complete whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (BoundedLipschitzMap X F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_bcf : CauchySeq fun n ↦ (u n).toBoundedContinuousFunction := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ lt_of_le_of_lt
      (by simpa [dist_eq_norm] using
        (u m - u n).norm_toBoundedContinuousFunction_le)
      (hN m hm n hn)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_bcf
  have hpt : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := fun x ↦
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg).tendsto_at x
  obtain ⟨C, hC₀, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (u n).lipConst ≤ C := by
    obtain ⟨M, hM⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : BoundedLipschitzMap X F)).mp
        hu.isBounded_range
    refine ⟨max M 0, le_max_right _ _, fun n ↦ ?_⟩
    have hn : ‖u n‖ ≤ M := by simpa using hM (mem_range_self n)
    exact (u n).lipConst_le_norm.trans (hn.trans (le_max_left _ _))
  have hg_lip : ∀ x y : X, dist (g x) (g y) ≤ C * dist x y := fun x y ↦
    le_of_tendsto (Tendsto.dist (hpt x) (hpt y))
      (Eventually.of_forall fun n ↦ ((u n).dist_apply_le_lipConst_mul_dist x y).trans
        (mul_le_mul_of_nonneg_right (hC n) dist_nonneg))
  let G : BoundedLipschitzMap X F :=
    ⟨g, C.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ hC₀]; exact hg_lip x y⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hsup : ‖(u n - G).toBoundedContinuousFunction‖ ≤ ε / 2 := by
    simpa [dist_eq_norm] using (hN₂ n hn₂).le
  have hlip : (u n - G).lipConst ≤ ε / 2 := by
    refine (lipConst_le_iff (half_pos hε).le).mpr fun x y ↦ ?_
    have htx : Tendsto (fun m ↦ u n x - u m x) atTop (𝓝 ((u n - G) x)) := by
      rw [sub_apply]; exact tendsto_const_nhds.sub (hpt x)
    have hty : Tendsto (fun m ↦ u n y - u m y) atTop (𝓝 ((u n - G) y)) := by
      rw [sub_apply]; exact tendsto_const_nhds.sub (hpt y)
    refine le_of_tendsto (Tendsto.dist htx hty) (eventually_atTop.mpr ⟨N₁, fun m hm ↦ ?_⟩)
    have hnm : (u n - u m).lipConst ≤ ε / 2 :=
      (u n - u m).lipConst_le_norm.trans
        (by simpa [dist_eq_norm] using (hN₁ n hn₁ m hm).le)
    simpa only [sub_apply] using
      ((u n - u m).dist_apply_le_lipConst_mul_dist x y).trans
        (mul_le_mul_of_nonneg_right hnm dist_nonneg)
  rw [dist_def]
  exact (max_le hsup hlip).trans_lt (half_lt_self hε)

end Basic

section NormedSpace

variable {X : Type u} {F : Type v} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real normed space structure on `BoundedLipschitzMap X F`. -/
instance instNormedSpace : NormedSpace ℝ (BoundedLipschitzMap X F) where
  smul c f := ⟨c • f.toBoundedContinuousFunction, by
    obtain ⟨K, h⟩ := f.lipschitz'
    exact ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
      calc dist (c • f x) (c • f y) = ‖c • (f x - f y)‖ := by rw [dist_eq_norm, ← smul_sub]
        _ = ‖c‖ * ‖f x - f y‖ := norm_smul _ _
        _ ≤ ‖c‖ * (K * dist x y) := mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using h.dist_le_mul x y) (norm_nonneg c)
        _ = ↑(‖c‖₊ * K) * dist x y := by simp [mul_assoc]⟩⟩
  one_smul _ := ext fun _ ↦ one_smul ℝ _
  mul_smul a b _ := ext fun _ ↦ mul_smul a b _
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a _ _ := ext fun _ ↦ smul_add a _ _
  add_smul a b _ := ext fun _ ↦ add_smul a b _
  zero_smul f := ext fun x ↦ zero_smul ℝ (f x)
  norm_smul_le c f := norm_le_iff.mpr
    ⟨(norm_smul_le c f.toBoundedContinuousFunction).trans
      (mul_le_mul_of_nonneg_left f.norm_toBoundedContinuousFunction_le (norm_nonneg c)),
     (lipConst_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun x y ↦ by
      calc dist (c • f x) (c • f y) = ‖c‖ * dist (f x) (f y) := by
            rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
        _ ≤ ‖c‖ * (f.lipConst * dist x y) :=
            mul_le_mul_of_nonneg_left (f.dist_apply_le_lipConst_mul_dist x y) (norm_nonneg c)
        _ ≤ ‖c‖ * (‖f‖ * dist x y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right f.lipConst_le_norm dist_nonneg) (norm_nonneg c)
        _ = ‖c‖ * ‖f‖ * dist x y := (mul_assoc _ _ _).symm⟩

@[simp, grind =]
theorem toBoundedContinuousFunction_smul (c : ℝ) (f : BoundedLipschitzMap X F) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (f : BoundedLipschitzMap X F) (x : X) : (c • f) x = c • f x := rfl

@[simp, grind =]
theorem lipConst_smul (c : ℝ) (f : BoundedLipschitzMap X F) :
    (c • f).lipConst = |c| * f.lipConst := by
  have hle : ∀ (a : ℝ) (g : BoundedLipschitzMap X F), (a • g).lipConst ≤ |a| * g.lipConst :=
    fun a g ↦ (lipConst_le_iff (mul_nonneg (abs_nonneg a) g.lipConst_nonneg)).mpr fun x y ↦ by
      calc dist ((a • g) x) ((a • g) y) = |a| * dist (g x) (g y) := by
            simp only [smul_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
        _ ≤ |a| * (g.lipConst * dist x y) :=
            mul_le_mul_of_nonneg_left (g.dist_apply_le_lipConst_mul_dist x y) (abs_nonneg a)
        _ = |a| * g.lipConst * dist x y := (mul_assoc _ _ _).symm
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, lipConst_zero, abs_zero, zero_mul]
  · refine le_antisymm (hle c f) ?_
    have hinv : f = c⁻¹ • (c • f) := by ext x; simp [inv_smul_smul₀ hc]
    calc |c| * f.lipConst = |c| * (c⁻¹ • (c • f)).lipConst := by rw [← hinv]
      _ ≤ |c| * (|c⁻¹| * (c • f).lipConst) :=
          mul_le_mul_of_nonneg_left (hle c⁻¹ (c • f)) (abs_nonneg c)
      _ = (c • f).lipConst := by
          rw [abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

end NormedSpace

section RealMul

variable {X : Type u} [PseudoMetricSpace X]

private theorem dist_mul_le_two_mul (f g : BoundedLipschitzMap X ℝ) (x y : X) :
    dist (f x * g x) (f y * g y) ≤ (2 * ‖f‖ * ‖g‖) * dist x y := by
  calc dist (f x * g x) (f y * g y)
      = |(f x - f y) * g x + f y * (g x - g y)| := by rw [Real.dist_eq]; ring_nf
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le _ _
    _ = dist (f x) (f y) * |g x| + |f y| * dist (g x) (g y) := by simp [Real.dist_eq, abs_mul]
    _ ≤ (‖f‖ * dist x y) * ‖g‖ + ‖f‖ * (‖g‖ * dist x y) :=
        add_le_add
          (mul_le_mul ((f.dist_apply_le_lipConst_mul_dist x y).trans
            (mul_le_mul_of_nonneg_right f.lipConst_le_norm dist_nonneg))
            (by simpa using g.norm_apply_le x) (abs_nonneg _)
            (mul_nonneg (norm_nonneg f) dist_nonneg))
          (mul_le_mul (by simpa using f.norm_apply_le y)
            ((g.dist_apply_le_lipConst_mul_dist x y).trans
              (mul_le_mul_of_nonneg_right g.lipConst_le_norm dist_nonneg))
            dist_nonneg (norm_nonneg f))
    _ = (2 * ‖f‖ * ‖g‖) * dist x y := by ring

/-- Pointwise multiplication on real-valued bounded Lipschitz maps. -/
instance instMul : Mul (BoundedLipschitzMap X ℝ) where
  mul f g :=
    ⟨f.toBoundedContinuousFunction * g.toBoundedContinuousFunction,
      (2 * ‖f‖ * ‖g‖).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]; exact dist_mul_le_two_mul f g x y⟩

/-- Unit constant map `1` in `BoundedLipschitzMap X ℝ`. -/
instance instOne : One (BoundedLipschitzMap X ℝ) where
  one := const X 1

@[simp, grind =]
theorem toBoundedContinuousFunction_mul (f g : BoundedLipschitzMap X ℝ) :
    (f * g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction * g.toBoundedContinuousFunction := rfl

@[simp, grind =]
theorem mul_apply (f g : BoundedLipschitzMap X ℝ) (x : X) : (f * g) x = f x * g x := rfl

@[simp, grind =]
theorem one_apply (x : X) : (1 : BoundedLipschitzMap X ℝ) x = 1 := rfl

/-- Submultiplicative product estimate `‖f * g‖ ≤ 2 * ‖f‖ * ‖g‖` on `BoundedLipschitzMap X ℝ`. -/
theorem norm_mul_le_two_mul (f g : BoundedLipschitzMap X ℝ) :
    ‖f * g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  refine norm_le_iff.mpr ⟨?_, (lipConst_le_iff (by positivity)).mpr (dist_mul_le_two_mul f g)⟩
  calc ‖(f * g).toBoundedContinuousFunction‖
      ≤ ‖f.toBoundedContinuousFunction‖ * ‖g.toBoundedContinuousFunction‖ := norm_mul_le _ _
    _ ≤ ‖f‖ * ‖g‖ := mul_le_mul f.norm_toBoundedContinuousFunction_le
        g.norm_toBoundedContinuousFunction_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ 2 * ‖f‖ * ‖g‖ := by
        have : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg f) (norm_nonneg g)
        linarith

/-- Thickened indicator of a set `F` with radius `δ > 0`, as a `BoundedLipschitzMap X ℝ`. -/
@[expose] def thickenedIndicator {δ : ℝ} (hδ : 0 < δ) (F : Set X) : BoundedLipschitzMap X ℝ :=
  ofLipschitzBound
    (fun x ↦ (_root_.thickenedIndicator hδ F x : ℝ))
    (NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ F))
    1 (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mod_cast thickenedIndicator_le_one hδ F x)

theorem thickenedIndicator_def {δ : ℝ} (hδ : 0 < δ) (F : Set X) :
    thickenedIndicator hδ F =
      ofLipschitzBound
        (fun x ↦ (_root_.thickenedIndicator hδ F x : ℝ))
        (NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ F))
        1 (fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
          exact mod_cast thickenedIndicator_le_one hδ F x) := rfl

@[simp, grind =]
theorem thickenedIndicator_apply {δ : ℝ} (hδ : 0 < δ) (F : Set X) (x : X) :
    thickenedIndicator hδ F x = (_root_.thickenedIndicator hδ F x : ℝ) := rfl

private theorem abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with hca | hca <;> rcases le_total c b with hcb | hcb
  · simp [min_eq_left hca, min_eq_left hcb]
  · rw [min_eq_left hca, min_eq_right hcb, abs_le]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · rw [min_eq_right hca, min_eq_left hcb, abs_le]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · simp [min_eq_right hca, min_eq_right hcb]

private theorem abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with hca | hca <;> rcases le_total c b with hcb | hcb
  · simp [max_eq_right hca, max_eq_right hcb]
  · rw [max_eq_right hca, max_eq_left hcb, abs_le]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · rw [max_eq_left hca, max_eq_right hcb, abs_le]
    constructor <;> linarith [neg_le_abs (a - b), le_abs_self (a - b)]
  · simp [max_eq_left hca, max_eq_left hcb]

/-- `1`-Lipschitz radial cutoff `x ↦ max 0 (min 1 (r + 1 - dist x x₀))` equal to `1` on
`closedBall x₀ r` and vanishing outside `ball x₀ (r + 1)`. -/
@[expose] def cutoffBall (x₀ : X) (r : ℝ) : BoundedLipschitzMap X ℝ :=
  ofLipschitzBound
    (fun x ↦ max 0 (min 1 (r + 1 - dist x x₀)))
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      have hmin :
          |min (1 : ℝ) (r + 1 - dist x x₀) - min 1 (r + 1 - dist y x₀)| ≤ dist x y := by
        calc |min (1 : ℝ) (r + 1 - dist x x₀) - min 1 (r + 1 - dist y x₀)|
            ≤ |(r + 1 - dist x x₀) - (r + 1 - dist y x₀)| := abs_min_sub_min_le 1 _ _
          _ = |dist y x₀ - dist x x₀| := by ring_nf
          _ ≤ dist y x := abs_dist_sub_le y x x₀
          _ = dist x y := dist_comm y x
      calc dist (max (0 : ℝ) (min 1 (r + 1 - dist x x₀)))
            (max 0 (min 1 (r + 1 - dist y x₀)))
          = |max (0 : ℝ) (min 1 (r + 1 - dist x x₀)) -
              max 0 (min 1 (r + 1 - dist y x₀))| := Real.dist_eq _ _
        _ ≤ |min (1 : ℝ) (r + 1 - dist x x₀) - min 1 (r + 1 - dist y x₀)| :=
              abs_max_sub_max_le 0 _ _
        _ ≤ ↑(1 : ℝ≥0) * dist x y := by simpa using hmin)
    1 (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_max_left (0 : ℝ) (min 1 (r + 1 - dist x x₀))],
        max_le zero_le_one (min_le_left 1 _)⟩)

theorem cutoffBall_def (x₀ : X) (r : ℝ) :
    (cutoffBall x₀ r).toBoundedContinuousFunction =
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ max 0 (min 1 (r + 1 - dist x x₀)))
        ((cutoffBall x₀ r).continuous) 1 (fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [le_max_left (0 : ℝ) (min 1 (r + 1 - dist x x₀))],
            max_le zero_le_one (min_le_left 1 _)⟩) := rfl

@[simp, grind =]
theorem cutoffBall_apply (x₀ : X) (r : ℝ) (x : X) :
    cutoffBall x₀ r x = max 0 (min 1 (r + 1 - dist x x₀)) := rfl

theorem cutoffBall_nonneg (x₀ : X) (r : ℝ) (x : X) : 0 ≤ cutoffBall x₀ r x :=
  le_max_left _ _

theorem cutoffBall_le_one (x₀ : X) (r : ℝ) (x : X) : cutoffBall x₀ r x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

theorem norm_cutoffBall_le_one (x₀ : X) (r : ℝ) : ‖cutoffBall x₀ r‖ ≤ 1 := by
  refine norm_le_iff.mpr ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr ?_, ?_⟩
  · intro x
    rw [toBoundedContinuousFunction_apply, cutoffBall_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (0 : ℝ) (min 1 (r + 1 - dist x x₀))],
      max_le zero_le_one (min_le_left 1 _)⟩
  · refine (lipConst_le_iff zero_le_one).mpr fun x y ↦ ?_
    have hmin :
        |min (1 : ℝ) (r + 1 - dist x x₀) - min 1 (r + 1 - dist y x₀)| ≤ dist x y := by
      calc |min (1 : ℝ) (r + 1 - dist x x₀) - min 1 (r + 1 - dist y x₀)|
          ≤ |(r + 1 - dist x x₀) - (r + 1 - dist y x₀)| := abs_min_sub_min_le 1 _ _
        _ = |dist y x₀ - dist x x₀| := by ring_nf
        _ ≤ dist y x := abs_dist_sub_le y x x₀
        _ = dist x y := dist_comm y x
    calc dist (cutoffBall x₀ r x) (cutoffBall x₀ r y)
        = |max (0 : ℝ) (min 1 (r + 1 - dist x x₀)) -
            max 0 (min 1 (r + 1 - dist y x₀))| := Real.dist_eq _ _
      _ ≤ |min (1 : ℝ) (r + 1 - dist x x₀) - min 1 (r + 1 - dist y x₀)| :=
            abs_max_sub_max_le 0 _ _
      _ ≤ 1 * dist x y := by simpa using hmin

theorem cutoffBall_eq_one_of_mem_closedBall (x₀ : X) (r : ℝ) {x : X}
    (hx : x ∈ Metric.closedBall x₀ r) : cutoffBall x₀ r x = 1 := by
  have hle : 1 ≤ r + 1 - dist x x₀ := by linarith [Metric.mem_closedBall.mp hx]
  simp [cutoffBall_apply, min_eq_left hle]

theorem cutoffBall_eq_zero_of_notMem_ball (x₀ : X) (r : ℝ) {x : X}
    (hx : x ∉ Metric.ball x₀ (r + 1)) : cutoffBall x₀ r x = 0 := by
  have hle : r + 1 - dist x x₀ ≤ 0 := by linarith [not_lt.mp (mt Metric.mem_ball.mpr hx)]
  have hmin : min (1 : ℝ) (r + 1 - dist x x₀) ≤ 0 := (min_le_right 1 _).trans hle
  simp [cutoffBall_apply, max_eq_left hmin]

end RealMul

section Density

/-- Every continuous function vanishing at infinity on a metric space is uniformly continuous. -/
theorem uniformContinuous_zeroAtInfty {X : Type u} {F : Type v}
    [MetricSpace X] [MetricSpace F] [Zero F] (g : C₀(X, F)) :
    UniformContinuous g := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨K, hK_comp, hK_out⟩ :=
    Filter.mem_cocompact.mp (g.zero_at_infty' (Metric.ball_mem_nhds (0 : F) hε4))
  have hloc :
      ∀ x : X, ∃ r : ℝ, 0 < r ∧ ∀ y : X, dist y x < 2 * r → dist (g y) (g x) < ε / 2 := by
    intro x
    obtain ⟨η, hη, hη_ball⟩ :=
      Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 2) (half_pos hε)
    exact ⟨η / 2, half_pos hη, fun y hy ↦ hη_ball (by linarith)⟩
  choose r hr_pos hr_bound using hloc
  obtain ⟨t, hcov⟩ := hK_comp.elim_finite_subcover (fun x : X ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  by_cases ht : t.Nonempty
  · refine ⟨min 1 (t.inf' ht r),
      lt_min zero_lt_one ((Finset.lt_inf'_iff ht).mpr fun x _ ↦ hr_pos x),
      fun {x y} hxy ↦ ?_⟩
    by_cases hx : x ∈ K
    · obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (hcov hx)
      have hδc : min 1 (t.inf' ht r) ≤ r c := (min_le_right _ _).trans (Finset.inf'_le r hct)
      have hyc : dist y c < 2 * r c := calc
        dist y c ≤ dist y x + dist x c := dist_triangle y x c
        _ < min 1 (t.inf' ht r) + r c := add_lt_add (by rwa [dist_comm]) hxc
        _ ≤ r c + r c := add_le_add_left hδc (r c)
        _ = 2 * r c := by ring
      have hxc2 : dist x c < 2 * r c := hxc.trans (by linarith [hr_pos c])
      calc dist (g x) (g y) ≤ dist (g x) (g c) + dist (g c) (g y) := dist_triangle _ _ _
        _ = dist (g x) (g c) + dist (g y) (g c) := by rw [dist_comm (g c) (g y)]
        _ < ε / 2 + ε / 2 := add_lt_add (hr_bound c x hxc2) (hr_bound c y hyc)
        _ = ε := add_halves ε
    · by_cases hy : y ∈ K
      · obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.mp (hcov hy)
        have hδc : min 1 (t.inf' ht r) ≤ r c := (min_le_right _ _).trans (Finset.inf'_le r hct)
        have hxc : dist x c < 2 * r c := calc
          dist x c ≤ dist x y + dist y c := dist_triangle x y c
          _ < min 1 (t.inf' ht r) + r c := add_lt_add hxy hyc
          _ ≤ r c + r c := add_le_add_left hδc (r c)
          _ = 2 * r c := by ring
        have hyc2 : dist y c < 2 * r c := hyc.trans (by linarith [hr_pos c])
        calc dist (g x) (g y) ≤ dist (g x) (g c) + dist (g c) (g y) := dist_triangle _ _ _
          _ = dist (g x) (g c) + dist (g y) (g c) := by rw [dist_comm (g c) (g y)]
          _ < ε / 2 + ε / 2 := add_lt_add (hr_bound c x hxc) (hr_bound c y hyc2)
          _ = ε := add_halves ε
      · have gx0 : dist (g x) 0 < ε / 4 := Metric.mem_ball.mp (hK_out hx)
        have gy0 : dist (g y) 0 < ε / 4 := Metric.mem_ball.mp (hK_out hy)
        calc dist (g x) (g y) ≤ dist (g x) 0 + dist 0 (g y) := dist_triangle _ _ _
          _ = dist (g x) 0 + dist (g y) 0 := by rw [dist_comm 0 (g y)]
          _ < ε / 4 + ε / 4 := add_lt_add gx0 gy0
          _ < ε := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    subst ht
    have hK_empty : K = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      have := hcov hx
      simp at this
    subst hK_empty
    refine ⟨1, zero_lt_one, fun {x y} _ ↦ ?_⟩
    have gx0 : dist (g x) 0 < ε / 4 := Metric.mem_ball.mp (hK_out (notMem_empty x))
    have gy0 : dist (g y) 0 < ε / 4 := Metric.mem_ball.mp (hK_out (notMem_empty y))
    calc dist (g x) (g y) ≤ dist (g x) 0 + dist 0 (g y) := dist_triangle _ _ _
      _ = dist (g x) 0 + dist (g y) 0 := by rw [dist_comm 0 (g y)]
      _ < ε / 4 + ε / 4 := add_lt_add gx0 gy0
      _ < ε := by linarith

/-- Dudley's inf-convolution approximation theorem: `BoundedLipschitzMap X ℝ` is uniformly dense
in the space of bounded uniformly continuous functions `X →ᵇ ℝ`. -/
theorem exists_norm_sub_lt_of_uniformContinuous {X : Type u} [PseudoMetricSpace X]
    (g : X →ᵇ ℝ) (hg : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : BoundedLipschitzMap X ℝ, (∀ x, |g x - f x| < ε) ∧ (∀ x, |f x| ≤ ‖g‖) := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨0, isEmptyElim, isEmptyElim⟩
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hg (ε / 2) (half_pos hε)
  let K : ℝ := (2 * ‖g‖ + 1) / δ
  have hK : 0 < K := div_pos (by positivity) hδ
  let fFun : X → ℝ := fun x ↦ ⨅ y : X, g y + K * dist x y
  have hbdd : ∀ x : X, BddBelow (range fun y : X ↦ g y + K * dist x y) := fun x ↦ by
    refine ⟨-‖g‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : -‖g‖ ≤ g y :=
      neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y)
    linarith [mul_nonneg hK.le (dist_nonneg (x := x) (y := y))]
  have hf_le : ∀ x : X, fFun x ≤ g x := fun x ↦
    (ciInf_le (hbdd x) x).trans_eq (by simp)
  have hle_f : ∀ x : X, g x - ε / 2 ≤ fFun x := fun x ↦ by
    refine le_ciInf fun y ↦ ?_
    by_cases hxy : dist x y < δ
    · have hdiff : |g x - g y| < ε / 2 := by simpa [Real.dist_eq] using hδ_uc hxy
      have hgy : g x - ε / 2 ≤ g y := by linarith [(abs_sub_lt_iff.mp hdiff).1]
      linarith [mul_nonneg hK.le (dist_nonneg (x := x) (y := y))]
    · have hge : δ ≤ dist x y := not_lt.mp hxy
      have hKdist : 2 * ‖g‖ + 1 ≤ K * dist x y := by
        calc 2 * ‖g‖ + 1 = K * δ := by simp [K, hδ.ne']
          _ ≤ K * dist x y := mul_le_mul_of_nonneg_left hge hK.le
      have hy : -‖g‖ ≤ g y :=
        neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y)
      have hx : g x ≤ ‖g‖ := le_trans (le_abs_self _) (by simpa using g.norm_coe_le_norm x)
      linarith
  have hbd : ∀ x : X, ‖fFun x‖ ≤ ‖g‖ := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_ciInf fun y ↦ ?_, (hf_le x).trans ?_⟩
    · have hy : -‖g‖ ≤ g y :=
        neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y)
      linarith [mul_nonneg hK.le (dist_nonneg (x := x) (y := y))]
    · exact le_trans (le_abs_self _) (by simpa using g.norm_coe_le_norm x)
  have hlip_le : ∀ x₁ x₂ : X, fFun x₁ - fFun x₂ ≤ K * dist x₁ x₂ := fun x₁ x₂ ↦ by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_ciInf fun y ↦ ?_
    rw [sub_le_iff_le_add]
    calc fFun x₁ ≤ g y + K * dist x₁ y := ciInf_le (hbdd x₁) y
      _ ≤ g y + K * (dist x₂ y + dist x₁ x₂) := by
          gcongr
          simpa [add_comm] using dist_triangle x₁ x₂ y
      _ = (g y + K * dist x₂ y) + K * dist x₁ x₂ := by ring
  have hlip : LipschitzWith K.toNNReal fFun := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ hK.le, Real.dist_eq, abs_le]
    have h21 := hlip_le x₂ x₁
    rw [dist_comm x₂ x₁] at h21
    exact ⟨by linarith, hlip_le x₁ x₂⟩
  refine ⟨ofLipschitzBound fFun hlip ‖g‖ hbd, fun x ↦ ?_, fun x ↦ by simpa using hbd x⟩
  rw [ofLipschitzBound_apply, abs_of_nonneg (sub_nonneg.mpr (hf_le x))]
  linarith [hle_f x]

end Density

end BoundedLipschitzMap

end MeasureTheory
