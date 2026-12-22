module

public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.TietzeExtension

/-!
# Positive Continuous Functions and Topological Shadowing

This module develops positive continuous functions
$C^+(X) = \{f \in C(X, \mathbb{R}) \mid \forall x, f(x) > 0\}$, bounded positive Tietze
extensions on normal topological spaces, two-sided and positive topological shadowing for
dynamical systems on metric and pseudometric spaces, Lipeomorphism conjugacy invariance, inverse
symmetry, and the equivalence between topological shadowing and topological positive shadowing on
locally compact metric spaces:

1. **Positive continuous maps (`Dynamics.PositiveContinuousMap`)**:
   bundled continuous functions $X \to \mathbb{R}$ taking strictly positive values everywhere,
   equipped with `FunLike`, `ContinuousMapClass`, `@[ext]`, constants, pointwise `min`/`max`,
   scalar division, precomposition with continuous maps, subspace restriction, and bounded Tietze
   extension from closed subsets of normal spaces.
2. **Topological shadowing and positive topological shadowing
   (`Dynamics.HasTopologicalShadowing`, `Dynamics.HasTopologicalPositiveShadowing`)**:
   $\delta$-pseudo-orbits, $\delta$-shadowing, positive $\delta$-pseudo-orbits, positive
   $\delta$-shadowing, and Lipeomorphism conjugacies (`Dynamics.IsLipeomorphism`).
3. **Rescaling, inverse symmetry, and local-compactness equivalence**:
   continuous rescaling `Dynamics.exists_posContinuousMap_dist_map_lt`,
   `Dynamics.exists_posContinuousMap_lt_sInf_ball`, and `Dynamics.exists_posContinuousMap_dist_lt`,
   inverse symmetry `Dynamics.hasTopologicalShadowing_symm_iff`, Lipeomorphism conjugacy invariance
   `Dynamics.hasTopologicalShadowing_conj_iff_of_isLipeomorphism`, and the equivalence
   `Dynamics.hasTopologicalShadowing_iff_hasTopologicalPositiveShadowing` on locally compact metric
   spaces.

## Main declarations

- `Dynamics.PositiveContinuousMap`: continuous strictly positive real-valued functions on a
  topological space `X`, with `exists_bounded_extension_of_isClosed`.
- `Dynamics.IsTopologicalPseudoOrbit`, `Dynamics.TopologicalShadows`,
  `Dynamics.HasTopologicalShadowing`: two-sided $\delta$-pseudo-orbits, $\delta$-shadowing, and
  the topological shadowing property for bijective maps `X ≃ X`.
- `Dynamics.IsPositiveTopologicalPseudoOrbit`, `Dynamics.PositiveTopologicalShadows`,
  `Dynamics.HasTopologicalPositiveShadowing`: positive $\delta$-pseudo-orbits, positive
  $\delta$-shadowing, and the topological positive shadowing property for self-maps `X → X`.
- `Dynamics.IsLipeomorphism`: bijective maps with Lipschitz forward and inverse maps.
- `Dynamics.exists_posContinuousMap_lt_sInf_ball`, `Dynamics.exists_posContinuousMap_dist_lt`:
  continuous rescaling tolerances in $C^+(X)$.
- `Dynamics.hasTopologicalShadowing_iff_hasTopologicalPositiveShadowing`: equivalence of
  topological shadowing and topological positive shadowing on locally compact metric spaces.
- `Dynamics.hasTopologicalShadowing_symm_iff`,
  `Dynamics.hasTopologicalShadowing_conj_iff_of_isLipeomorphism`: inverse symmetry and
  Lipeomorphism conjugacy invariance of topological shadowing.

## References

* Y. Yang, C. A. Morales, *Topological shadowing for linear operators*, arXiv:2608.12862 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Dynamics

/-! ### 1. Positive continuous real-valued maps -/

/-- A continuous function `f : X → ℝ` taking strictly positive values `0 < f x` everywhere. -/
@[ext]
structure PositiveContinuousMap (X : Type*) [TopologicalSpace X] extends C(X, ℝ) where
  /-- Strict positivity of every value of a `Dynamics.PositiveContinuousMap`. -/
  pos' : ∀ x : X, 0 < toFun x

namespace PositiveContinuousMap

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Function coercion for `Dynamics.PositiveContinuousMap`. -/
instance instFunLike : FunLike (PositiveContinuousMap X) X ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    ext x
    exact congrFun h x

/-- Continuity class instance for `Dynamics.PositiveContinuousMap`. -/
instance instContinuousMapClass : ContinuousMapClass (PositiveContinuousMap X) X ℝ where
  map_continuous f := f.toContinuousMap.continuous

/-- Coercion of `PositiveContinuousMap.mk` evaluates as the underlying continuous map. -/
@[simp, grind =]
theorem coe_mk (f : C(X, ℝ)) (hf : ∀ x : X, 0 < f x) :
    ((⟨f, hf⟩ : PositiveContinuousMap X) : X → ℝ) = f := by
  rfl

/-- Coercion of `toContinuousMap` agrees with function coercion. -/
@[simp]
theorem coe_toContinuousMap (f : PositiveContinuousMap X) :
    (f.toContinuousMap : X → ℝ) = f := by
  rfl

/-- Every value `f x` of `f : PositiveContinuousMap X` is strictly positive. -/
theorem pos (f : PositiveContinuousMap X) (x : X) : 0 < f x :=
  f.pos' x

/-- Constant positive continuous function with value `c > 0`. -/
def const (c : ℝ) (hc : 0 < c) : PositiveContinuousMap X where
  toContinuousMap := ContinuousMap.const X c
  pos' _ := hc

@[simp, grind =]
theorem const_apply (c : ℝ) (hc : 0 < c) (x : X) :
    (const c hc : PositiveContinuousMap X) x = c := by
  rfl

/-- Pointwise minimum of two positive continuous functions. -/
def min (f g : PositiveContinuousMap X) : PositiveContinuousMap X where
  toContinuousMap := ⟨fun x ↦ Min.min (f x) (g x), f.continuous.min g.continuous⟩
  pos' x := lt_min (f.pos x) (g.pos x)

@[simp, grind =]
theorem min_apply (f g : PositiveContinuousMap X) (x : X) :
    (f.min g) x = Min.min (f x) (g x) := by
  rfl

/-- Pointwise maximum of two positive continuous functions. -/
def max (f g : PositiveContinuousMap X) : PositiveContinuousMap X where
  toContinuousMap := ⟨fun x ↦ Max.max (f x) (g x), f.continuous.max g.continuous⟩
  pos' x := lt_max_of_lt_left (f.pos x)

@[simp, grind =]
theorem max_apply (f g : PositiveContinuousMap X) (x : X) :
    (f.max g) x = Max.max (f x) (g x) := by
  rfl

/-- Division of a positive continuous function by a positive real constant `c > 0`. -/
noncomputable def divConst (f : PositiveContinuousMap X) (c : ℝ) (hc : 0 < c) :
    PositiveContinuousMap X where
  toContinuousMap := ⟨fun x ↦ f x / c, f.continuous.div_const c⟩
  pos' x := div_pos (f.pos x) hc

@[simp, grind =]
theorem divConst_apply (f : PositiveContinuousMap X) (c : ℝ) (hc : 0 < c) (x : X) :
    (f.divConst c hc) x = f x / c := by
  rfl

/-- Precomposition of `f : PositiveContinuousMap Y` with a continuous map `g : C(X, Y)`. -/
def comp {Y : Type*} [TopologicalSpace Y] (f : PositiveContinuousMap Y) (g : C(X, Y)) :
    PositiveContinuousMap X where
  toContinuousMap := f.toContinuousMap.comp g
  pos' x := f.pos (g x)

@[simp, grind =]
theorem comp_apply {Y : Type*} [TopologicalSpace Y] (f : PositiveContinuousMap Y) (g : C(X, Y))
    (x : X) :
    (f.comp g) x = f (g x) := by
  rfl

/-- Restriction of `f : PositiveContinuousMap X` to a subset `s : Set X`. -/
def restrict (s : Set X) (f : PositiveContinuousMap X) : PositiveContinuousMap s :=
  f.comp ⟨Subtype.val, continuous_subtypeVal⟩

@[simp, grind =]
theorem restrict_apply (s : Set X) (f : PositiveContinuousMap X) (x : s) :
    (f.restrict s) x = f x := by
  rfl

/-- Every bounded positive continuous function `h` on a closed subset `s` of a normal
topological space `Y` extends to a bounded positive continuous function `H` on `Y`. -/
theorem exists_bounded_extension_of_isClosed {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {s : Set Y} (hs : IsClosed s) (h : PositiveContinuousMap s)
    (hbdd : Bornology.IsBounded (Set.range h)) :
    ∃ H : PositiveContinuousMap Y,
      Bornology.IsBounded (Set.range H) ∧ ∀ y : s, H y = h y := by
  let hb : BoundedContinuousFunction s ℝ :=
    { toFun := h
      continuous_toFun := h.continuous
      map_bounded' := Metric.isBounded_range_iff.mp hbdd }
  obtain ⟨G, hG_pos, hG_ext⟩ :=
    BoundedContinuousFunction.exists_forall_mem_domRestrict_eq_of_closed hb hs
      (t := Set.Ioi (0 : ℝ)) h.pos ⟨1, zero_lt_one⟩
  refine ⟨⟨G.toContinuousMap, hG_pos⟩, Metric.isBounded_range_iff.mpr G.map_bounded',
    fun y ↦ DFunLike.congr_fun hG_ext y⟩

end Basic

end PositiveContinuousMap

/-! ### 2. Topological shadowing, positive topological shadowing, and Lipeomorphisms -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A bi-infinite sequence `x : ℤ → X` is a `δ`-pseudo-orbit of `f : X ≃ X` for
`δ : PositiveContinuousMap X` if `dist (f (x n)) (x (n + 1)) < δ (f (x n))` for all `n : ℤ`. -/
def IsTopologicalPseudoOrbit (f : X ≃ X) (δ : PositiveContinuousMap X) (x : ℤ → X) : Prop :=
  ∀ n : ℤ, dist (f (x n)) (x (n + 1)) < δ (f (x n))

/-- Definitional unfolding of `Dynamics.IsTopologicalPseudoOrbit`. -/
theorem isTopologicalPseudoOrbit_def (f : X ≃ X) (δ : PositiveContinuousMap X) (x : ℤ → X) :
    IsTopologicalPseudoOrbit f δ x = (∀ n : ℤ, dist (f (x n)) (x (n + 1)) < δ (f (x n))) := by
  rfl

/-- Characterization of `Dynamics.IsTopologicalPseudoOrbit`. -/
@[simp, grind =]
theorem isTopologicalPseudoOrbit_iff {f : X ≃ X} {δ : PositiveContinuousMap X} {x : ℤ → X} :
    IsTopologicalPseudoOrbit f δ x ↔ ∀ n : ℤ, dist (f (x n)) (x (n + 1)) < δ (f (x n)) := by
  rfl

/-- A point `z : X` `ε`-shadows `x : ℤ → X` under `f : X ≃ X` for `ε : PositiveContinuousMap X`
if `dist ((f ^ n) z) (x n) < ε ((f ^ n) z)` for all `n : ℤ`. -/
def TopologicalShadows (f : X ≃ X) (ε : PositiveContinuousMap X) (z : X) (x : ℤ → X) : Prop :=
  ∀ n : ℤ, dist ((f ^ n) z) (x n) < ε ((f ^ n) z)

/-- Definitional unfolding of `Dynamics.TopologicalShadows`. -/
theorem topologicalShadows_def (f : X ≃ X) (ε : PositiveContinuousMap X) (z : X) (x : ℤ → X) :
    TopologicalShadows f ε z x = (∀ n : ℤ, dist ((f ^ n) z) (x n) < ε ((f ^ n) z)) := by
  rfl

/-- Characterization of `Dynamics.TopologicalShadows`. -/
@[simp, grind =]
theorem topologicalShadows_iff {f : X ≃ X} {ε : PositiveContinuousMap X} {z : X} {x : ℤ → X} :
    TopologicalShadows f ε z x ↔ ∀ n : ℤ, dist ((f ^ n) z) (x n) < ε ((f ^ n) z) := by
  rfl

/-- A bijective map `f : X ≃ X` has the topological shadowing property if for every
`ε : PositiveContinuousMap X` there exists `δ : PositiveContinuousMap X` such that every
`δ`-pseudo-orbit of `f` can be `ε`-shadowed by some point of `X`. -/
def HasTopologicalShadowing (f : X ≃ X) : Prop :=
  ∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
    ∀ x : ℤ → X, IsTopologicalPseudoOrbit f δ x → ∃ z : X, TopologicalShadows f ε z x

/-- Definitional unfolding of `Dynamics.HasTopologicalShadowing`. -/
theorem hasTopologicalShadowing_def (f : X ≃ X) :
    HasTopologicalShadowing f =
      (∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
        ∀ x : ℤ → X, IsTopologicalPseudoOrbit f δ x → ∃ z : X, TopologicalShadows f ε z x) := by
  rfl

/-- Characterization of `Dynamics.HasTopologicalShadowing`. -/
@[simp, grind =]
theorem hasTopologicalShadowing_iff {f : X ≃ X} :
    HasTopologicalShadowing f ↔
      ∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
        ∀ x : ℤ → X, IsTopologicalPseudoOrbit f δ x → ∃ z : X, TopologicalShadows f ε z x := by
  rfl

/-- A forward sequence `x : ℕ → X` is a positive `δ`-pseudo-orbit of `f : X → X` for
`δ : PositiveContinuousMap X` if `dist (f (x n)) (x (n + 1)) < δ (f (x n))` for all `n : ℕ`. -/
def IsPositiveTopologicalPseudoOrbit (f : X → X) (δ : PositiveContinuousMap X) (x : ℕ → X) :
    Prop :=
  ∀ n : ℕ, dist (f (x n)) (x (n + 1)) < δ (f (x n))

/-- Definitional unfolding of `Dynamics.IsPositiveTopologicalPseudoOrbit`. -/
theorem isPositiveTopologicalPseudoOrbit_def (f : X → X) (δ : PositiveContinuousMap X)
    (x : ℕ → X) :
    IsPositiveTopologicalPseudoOrbit f δ x =
      (∀ n : ℕ, dist (f (x n)) (x (n + 1)) < δ (f (x n))) := by
  rfl

/-- Characterization of `Dynamics.IsPositiveTopologicalPseudoOrbit`. -/
@[simp, grind =]
theorem isPositiveTopologicalPseudoOrbit_iff {f : X → X} {δ : PositiveContinuousMap X}
    {x : ℕ → X} :
    IsPositiveTopologicalPseudoOrbit f δ x ↔
      ∀ n : ℕ, dist (f (x n)) (x (n + 1)) < δ (f (x n)) := by
  rfl

/-- A point `z : X` positively `ε`-shadows `x : ℕ → X` under `f : X → X` for
`ε : PositiveContinuousMap X` if `dist (f^[n] z) (x n) < ε (f^[n] z)` for all `n : ℕ`. -/
def PositiveTopologicalShadows (f : X → X) (ε : PositiveContinuousMap X) (z : X) (x : ℕ → X) :
    Prop :=
  ∀ n : ℕ, dist (f^[n] z) (x n) < ε (f^[n] z)

/-- Definitional unfolding of `Dynamics.PositiveTopologicalShadows`. -/
theorem positiveTopologicalShadows_def (f : X → X) (ε : PositiveContinuousMap X) (z : X)
    (x : ℕ → X) :
    PositiveTopologicalShadows f ε z x = (∀ n : ℕ, dist (f^[n] z) (x n) < ε (f^[n] z)) := by
  rfl

/-- Characterization of `Dynamics.PositiveTopologicalShadows`. -/
@[simp, grind =]
theorem positiveTopologicalShadows_iff {f : X → X} {ε : PositiveContinuousMap X} {z : X}
    {x : ℕ → X} :
    PositiveTopologicalShadows f ε z x ↔ ∀ n : ℕ, dist (f^[n] z) (x n) < ε (f^[n] z) := by
  rfl

/-- A map `f : X → X` has the topological positive shadowing property if for every
`ε : PositiveContinuousMap X` there exists `δ : PositiveContinuousMap X` such that every
positive `δ`-pseudo-orbit of `f` can be positively `ε`-shadowed by some point of `X`. -/
def HasTopologicalPositiveShadowing (f : X → X) : Prop :=
  ∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
    ∀ x : ℕ → X, IsPositiveTopologicalPseudoOrbit f δ x →
      ∃ z : X, PositiveTopologicalShadows f ε z x

/-- Definitional unfolding of `Dynamics.HasTopologicalPositiveShadowing`. -/
theorem hasTopologicalPositiveShadowing_def (f : X → X) :
    HasTopologicalPositiveShadowing f =
      (∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
        ∀ x : ℕ → X, IsPositiveTopologicalPseudoOrbit f δ x →
          ∃ z : X, PositiveTopologicalShadows f ε z x) := by
  rfl

/-- Characterization of `Dynamics.HasTopologicalPositiveShadowing`. -/
@[simp, grind =]
theorem hasTopologicalPositiveShadowing_iff {f : X → X} :
    HasTopologicalPositiveShadowing f ↔
      ∀ ε : PositiveContinuousMap X, ∃ δ : PositiveContinuousMap X,
        ∀ x : ℕ → X, IsPositiveTopologicalPseudoOrbit f δ x →
          ∃ z : X, PositiveTopologicalShadows f ε z x := by
  rfl

/-- A bijection `H : Z ≃ Y` between pseudometric spaces is a Lipeomorphism if both `H` and
`H.symm` are Lipschitz continuous. -/
def IsLipeomorphism {Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y] (H : Z ≃ Y) :
    Prop :=
  (∃ K : ℝ≥0, LipschitzWith K H) ∧ (∃ K : ℝ≥0, LipschitzWith K H.symm)

/-- Definitional unfolding of `Dynamics.IsLipeomorphism`. -/
theorem isLipeomorphism_def {Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y]
    (H : Z ≃ Y) :
    IsLipeomorphism H =
      ((∃ K : ℝ≥0, LipschitzWith K H) ∧ (∃ K : ℝ≥0, LipschitzWith K H.symm)) := by
  rfl

/-- Characterization of `Dynamics.IsLipeomorphism`. -/
@[simp, grind =]
theorem isLipeomorphism_iff {Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y]
    {H : Z ≃ Y} :
    IsLipeomorphism H ↔ (∃ K : ℝ≥0, LipschitzWith K H) ∧ (∃ K : ℝ≥0, LipschitzWith K H.symm) := by
  rfl

/-- A Lipeomorphism `H : Z ≃ Y` induces a homeomorphism `Z ≃ₜ Y`. -/
def IsLipeomorphism.toHomeomorph {Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y]
    {H : Z ≃ Y} (hH : IsLipeomorphism H) : Z ≃ₜ Y where
  toEquiv := H
  continuous_toFun := (isLipeomorphism_iff.mp hH).1.choose_spec.continuous
  continuous_invFun := (isLipeomorphism_iff.mp hH).2.choose_spec.continuous

/-- The inverse of a Lipeomorphism is a Lipeomorphism. -/
theorem IsLipeomorphism.symm {Z Y : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Y]
    {H : Z ≃ Y} (hH : IsLipeomorphism H) : IsLipeomorphism H.symm := by
  exact ⟨hH.2, hH.1⟩

end Definitions

/-! ### 3. Continuous rescaling and conjugacy/inverse invariances -/

section RescalingAndConjugacy

/-- For any continuous map `f : C(X, Y)` between pseudometric spaces and
`α : PositiveContinuousMap X`, there exists `β : PositiveContinuousMap X` such that
`dist x y < β x` implies `dist (f x) (f y) < α x`. -/
theorem exists_posContinuousMap_dist_map_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : C(X, Y)) (α : PositiveContinuousMap X) :
    ∃ β : PositiveContinuousMap X,
      ∀ x y : X, dist x y < β x → dist (f x) (f y) < α x := by
  classical
  have hr_ex : ∀ z : X, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ w : X, dist w z < r → dist (f w) (f z) < α z / 4) ∧
      (∀ w : X, dist w z < r → α z / 2 < α w) := by
    intro z
    have hα_pos : 0 < α z := α.pos z
    obtain ⟨r₀, hr₀, hfr₀⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := z))
      (α z / 4) (by positivity)
    obtain ⟨r₁, hr₁, hαr₁⟩ := Metric.continuousAt_iff.mp (α.continuous.continuousAt (x := z))
      (α z / 2) (by positivity)
    refine ⟨min (min (r₀ / 2) (r₁ / 2)) 1, lt_min (lt_min (half_pos hr₀) (half_pos hr₁))
      zero_lt_one, min_le_right _ _, fun w hw ↦ hfr₀ (lt_of_lt_of_le hw
        ((min_le_left _ _).trans (le_trans (min_le_left _ _) (half_lt_self hr₀).le))),
      fun w hw ↦ ?_⟩
    have hdist : dist (α w) (α z) < α z / 2 := hαr₁ (lt_of_lt_of_le hw
      ((min_le_left _ _).trans (le_trans (min_le_right _ _) (half_lt_self hr₁).le)))
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  choose r hr_pos hr_le1 hrf hrα using hr_ex
  let βfun : X → ℝ := fun x ↦ ⨆ z : X, max 0 (r z - dist x z)
  have hbdd : ∀ x : X, BddAbove (Set.range fun z : X ↦ max 0 (r z - dist x z)) := by
    intro x
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact max_le zero_le_one (sub_le_self _ dist_nonneg |>.trans (hr_le1 z))
  have hβ_pos : ∀ x : X, 0 < βfun x := by
    intro x
    have hle : r x ≤ βfun x := by
      have h0 : r x = max 0 (r x - dist x x) := by simp [(hr_pos x).le]
      rw [h0]
      exact le_ciSup (hbdd x) x
    exact lt_of_lt_of_le (hr_pos x) hle
  have hβ_lip : LipschitzWith 1 βfun := by
    refine LipschitzWith.of_le_add fun x y ↦ ?_
    have : Nonempty X := ⟨x⟩
    refine ciSup_le fun z ↦ max_le (add_nonneg (hβ_pos y).le dist_nonneg) ?_
    have htri : dist y z ≤ dist x y + dist x z := by
      simpa only [dist_comm y x] using dist_triangle y x z
    have hle_sup : max 0 (r z - dist y z) ≤ βfun y := le_ciSup (hbdd y) z
    linarith [le_max_right (0 : ℝ) (r z - dist y z)]
  refine ⟨⟨⟨βfun, hβ_lip.continuous⟩, hβ_pos⟩, fun x y hxy ↦ ?_⟩
  have : Nonempty X := ⟨x⟩
  obtain ⟨z, hz⟩ := (lt_ciSup_iff (hbdd x)).mp hxy
  have hlt_sub : dist x y < r z - dist x z := by
    rcases lt_max_iff.mp hz with h0 | hlt
    · exact absurd h0 dist_nonneg.not_gt
    · exact hlt
  have hxz : dist x z < r z := by linarith [dist_nonneg (x := x) (y := y)]
  have hyz : dist y z < r z := by
    have htri : dist y z ≤ dist x y + dist x z := by
      simpa only [dist_comm y x] using dist_triangle y x z
    linarith
  have htri_f : dist (f x) (f y) ≤ dist (f x) (f z) + dist (f y) (f z) := by
    simpa only [dist_comm (f y) (f z)] using dist_triangle (f x) (f z) (f y)
  linarith [hrf z x hxz, hrf z y hyz, hrα z x hxz]

/-- For every pseudometric space `X` and `α : PositiveContinuousMap X`, there exists
`β : PositiveContinuousMap X` such that for every `x : X`, the ball `Metric.ball x (β x)` is
nonempty, `α '' Metric.ball x (β x)` is bounded below, and
`β x < sInf (α '' Metric.ball x (β x))` (Lee–Nguyen–Yang Lemma 2.8). -/
theorem exists_posContinuousMap_lt_sInf_ball {X : Type*} [PseudoMetricSpace X]
    (α : PositiveContinuousMap X) :
    ∃ β : PositiveContinuousMap X, ∀ x : X,
      (α '' Metric.ball x (β x)).Nonempty ∧
        BddBelow (α '' Metric.ball x (β x)) ∧
        β x < sInf (α '' Metric.ball x (β x)) := by
  obtain ⟨β₀, hβ₀⟩ :=
    exists_posContinuousMap_dist_map_lt α.toContinuousMap (α.divConst 2 zero_lt_two)
  let β : PositiveContinuousMap X := β₀.min (α.divConst 4 (by positivity))
  refine ⟨β, fun x ↦ ?_⟩
  have hx_mem : x ∈ Metric.ball x (β x) := Metric.mem_ball_self (β.pos x)
  refine ⟨⟨α x, x, hx_mem, rfl⟩, ⟨0, ?_⟩, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact (α.pos y).le
  · have hβ_le : β x ≤ α x / 4 := by
      dsimp [β]
      rw [PositiveContinuousMap.min_apply, PositiveContinuousMap.divConst_apply]
      exact min_le_right _ _
    have hlt_half : β x < α x / 2 := by linarith [α.pos x]
    refine lt_of_lt_of_le hlt_half (le_csInf ⟨α x, x, hx_mem, rfl⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_comm] at hy
    have hy0 : dist x y < β₀ x := by
      refine lt_of_lt_of_le hy ?_
      dsimp [β]
      rw [PositiveContinuousMap.min_apply]
      exact min_le_left _ _
    have hdist : dist (α x) (α y) < α x / 2 := by
      simpa only [PositiveContinuousMap.coe_toContinuousMap,
        PositiveContinuousMap.divConst_apply] using hβ₀ x y hy0
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith

/-- For every pseudometric space `X` and `α : PositiveContinuousMap X`, there exists
`β : PositiveContinuousMap X` such that `dist x y < β x` implies `dist x y < α y`. -/
theorem exists_posContinuousMap_dist_lt {X : Type*} [PseudoMetricSpace X]
    (α : PositiveContinuousMap X) :
    ∃ β : PositiveContinuousMap X, ∀ x y : X, dist x y < β x → dist x y < α y := by
  obtain ⟨β, hβ⟩ := exists_posContinuousMap_lt_sInf_ball α
  refine ⟨β, fun x y hxy ↦ ?_⟩
  obtain ⟨_, hbdd, hlt⟩ := hβ x
  have hy_ball : y ∈ Metric.ball x (β x) := by
    rwa [Metric.mem_ball, dist_comm]
  have hle : sInf (α '' Metric.ball x (β x)) ≤ α y :=
    csInf_le hbdd ⟨y, hy_ball, rfl⟩
  exact hxy.trans (hlt.trans_le hle)

private lemma posContinuousMap_rescale_lip_const {Z Y : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace Y] {H : Z → Y} (hH : ∃ K : ℝ≥0, LipschitzWith K H) :
    ∃ K : ℝ, 0 < K ∧ ∀ z₁ z₂ : Z, dist (H z₁) (H z₂) ≤ K * dist z₁ z₂ := by
  obtain ⟨K₀, hK₀⟩ := hH
  refine ⟨Max.max (K₀ : ℝ) 1, lt_max_of_lt_right zero_lt_one, fun z₁ z₂ ↦ ?_⟩
  exact (hK₀.dist_le_mul z₁ z₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

private lemma equiv_conj_zpow_apply {Z Y : Type*} (H : Z ≃ Y) (P : Z ≃ Z) (n : ℤ) (y : Y) :
    (((H.symm.trans P).trans H) ^ n) y = H ((P ^ n) (H.symm y)) := by
  let φ : (Z ≃ Z) →* (Y ≃ Y) :=
    { toFun := fun Q ↦ (H.symm.trans Q).trans H
      map_one' := by ext z; simp
      map_mul' := fun Q₁ Q₂ ↦ by ext z; simp }
  change ((φ P) ^ n) y = H ((P ^ n) (H.symm y))
  rw [← map_zpow φ P n]
  rfl

private lemma homeomorph_toEquiv_zpow_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℤ) (x : X) :
    (f.toEquiv ^ n) x = (f ^ n) x := by
  let φ : (X ≃ₜ X) →* (X ≃ X) :=
    { toFun := Homeomorph.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact DFunLike.congr_fun (map_zpow φ f n).symm x

/-- If `H : Z ≃ Y` is a Lipeomorphism and `P : Z ≃ Z` has the topological shadowing property,
then `H ∘ P ∘ H⁻¹` also has the topological shadowing property. -/
theorem HasTopologicalShadowing.conj_of_isLipeomorphism {Z Y : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace Y] {H : Z ≃ Y} (hH : IsLipeomorphism H) {P : Z ≃ Z}
    (hP : HasTopologicalShadowing P) :
    HasTopologicalShadowing ((H.symm.trans P).trans H) := by
  rw [hasTopologicalShadowing_iff] at hP ⊢
  intro ε
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := posContinuousMap_rescale_lip_const hH.1
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := posContinuousMap_rescale_lip_const hH.2
  let Hcont : C(Z, Y) := ⟨H, hH.1.choose_spec.continuous⟩
  let HinvCont : C(Y, Z) := ⟨H.symm, hH.2.choose_spec.continuous⟩
  obtain ⟨δZ, hδZ⟩ := hP ((ε.comp Hcont).divConst K₁ hK₁_pos)
  refine ⟨(δZ.comp HinvCont).divConst K₂ hK₂_pos, fun y hy ↦ ?_⟩
  rw [isTopologicalPseudoOrbit_iff] at hy
  have hy' : IsTopologicalPseudoOrbit P δZ (fun n ↦ H.symm (y n)) := by
    rw [isTopologicalPseudoOrbit_iff]
    intro n
    have hstep : H.symm (((H.symm.trans P).trans H) (y n)) = P (H.symm (y n)) := by simp
    calc dist (P (H.symm (y n))) (H.symm (y (n + 1)))
        = dist (H.symm (((H.symm.trans P).trans H) (y n))) (H.symm (y (n + 1))) := by rw [hstep]
      _ ≤ K₂ * dist (((H.symm.trans P).trans H) (y n)) (y (n + 1)) := hK₂ _ _
      _ < K₂ * ((δZ.comp HinvCont).divConst K₂ hK₂_pos) (((H.symm.trans P).trans H) (y n)) :=
          mul_lt_mul_of_pos_left (hy n) hK₂_pos
      _ = δZ (P (H.symm (y n))) := by
          simp [HinvCont, mul_div_cancel₀ _ hK₂_pos.ne']
  obtain ⟨z₀, hz₀⟩ := hδZ (fun n ↦ H.symm (y n)) hy'
  rw [topologicalShadows_iff] at hz₀
  refine ⟨H z₀, ?_⟩
  rw [topologicalShadows_iff]
  intro n
  rw [equiv_conj_zpow_apply H P n (H z₀), H.symm_apply_apply]
  calc dist (H ((P ^ n) z₀)) (y n)
      = dist (H ((P ^ n) z₀)) (H (H.symm (y n))) := by rw [H.apply_symm_apply]
    _ ≤ K₁ * dist ((P ^ n) z₀) (H.symm (y n)) := hK₁ _ _
    _ < K₁ * ((ε.comp Hcont).divConst K₁ hK₁_pos) ((P ^ n) z₀) :=
        mul_lt_mul_of_pos_left (hz₀ n) hK₁_pos
    _ = ε (H ((P ^ n) z₀)) := by
        simp [Hcont, mul_div_cancel₀ _ hK₁_pos.ne']

/-- Lipeomorphism conjugacy invariance of `Dynamics.HasTopologicalShadowing`. -/
theorem hasTopologicalShadowing_conj_iff_of_isLipeomorphism {Z Y : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace Y] {H : Z ≃ Y} (hH : IsLipeomorphism H) (P : Z ≃ Z) :
    HasTopologicalShadowing ((H.symm.trans P).trans H) ↔ HasTopologicalShadowing P := by
  refine ⟨fun hQ ↦ ?_, fun hP ↦ hP.conj_of_isLipeomorphism hH⟩
  have heq : (H.symm.symm.trans ((H.symm.trans P).trans H)).trans H.symm = P := by
    ext z
    simp
  rw [← heq]
  exact hQ.conj_of_isLipeomorphism hH.symm

/-- If a self-homeomorphism `f : X ≃ₜ X` of a pseudometric space has the topological shadowing
property, then `f.symm` also has the topological shadowing property. -/
theorem HasTopologicalShadowing.symm {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hf : HasTopologicalShadowing f.toEquiv) :
    HasTopologicalShadowing f.symm.toEquiv := by
  rw [hasTopologicalShadowing_iff] at hf ⊢
  intro ε
  obtain ⟨δ₁, hδ₁⟩ := hf ε
  obtain ⟨δ₂, hδ₂⟩ := exists_posContinuousMap_dist_lt δ₁
  let fCont : C(X, X) := ⟨f, f.continuous⟩
  obtain ⟨δ, hδ⟩ := exists_posContinuousMap_dist_map_lt fCont (δ₂.comp fCont)
  refine ⟨δ, fun y hy ↦ ?_⟩
  rw [isTopologicalPseudoOrbit_iff] at hy
  have hx : IsTopologicalPseudoOrbit f.toEquiv δ₁ (fun m ↦ y (-m)) := by
    rw [isTopologicalPseudoOrbit_iff]
    intro m
    let u : X := f.symm (y (-(m + 1)))
    let v : X := y (-m)
    have huv : dist u v < δ u := by
      have hm := hy (-(m + 1))
      have hidx : -(m + 1) + 1 = -m := by omega
      rwa [hidx] at hm
    have hfu : f u = y (-(m + 1)) := f.apply_symm_apply _
    have hfv : f v = f (y (-m)) := rfl
    have h2 : dist (f u) (f v) < δ₂ (f u) := hδ u v huv
    have h1 : dist (f u) (f v) < δ₁ (f v) := hδ₂ (f u) (f v) h2
    simpa only [hfu, hfv, dist_comm, Homeomorph.coe_toEquiv] using h1
  obtain ⟨w, hw⟩ := hδ₁ (fun m ↦ y (-m)) hx
  rw [topologicalShadows_iff] at hw
  refine ⟨w, ?_⟩
  rw [topologicalShadows_iff]
  intro n
  have hpow : (f.symm.toEquiv ^ n) w = (f.toEquiv ^ (-n)) w := by
    rw [homeomorph_toEquiv_zpow_apply, homeomorph_toEquiv_zpow_apply]
    exact homeomorph_symm_zpow_apply f n w
  rw [hpow]
  simpa only [neg_neg] using hw (-n)

/-- Inverse symmetry of `Dynamics.HasTopologicalShadowing` for self-homeomorphisms. -/
theorem hasTopologicalShadowing_symm_iff {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    HasTopologicalShadowing f.symm.toEquiv ↔ HasTopologicalShadowing f.toEquiv :=
  ⟨fun h ↦ h.symm, HasTopologicalShadowing.symm⟩

end RescalingAndConjugacy

/-! ### 4. Equivalence with topological positive shadowing on locally compact spaces -/

section LocallyCompactEquivalence

private noncomputable def compactRadius {X : Type*} [MetricSpace X] (y : X) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall y r)}

private lemma compactRadius_spec {X : Type*} [MetricSpace X] [LocallyCompactSpace X] (y : X) :
    0 < compactRadius y ∧ compactRadius y ≤ 1 ∧
      IsCompact (Metric.closedBall y (compactRadius y / 2)) := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall y r)}
  have hS_ne : S.Nonempty := by
    obtain ⟨K, hK_cpt, hK_nhds⟩ := exists_compact_mem_nhds y
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hK_nhds
    refine ⟨min (r₀ / 2) 1, lt_min (half_pos hr₀) zero_lt_one, min_le_right _ _, ?_⟩
    exact hK_cpt.of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_ball
        ((min_le_left _ _).trans_lt (half_lt_self hr₀))).trans hball)
  have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ hr.2.1⟩
  obtain ⟨r₀, hr₀S⟩ := hS_ne
  have hR_pos : 0 < compactRadius y := lt_of_lt_of_le hr₀S.1 (le_csSup hS_bdd hr₀S)
  have hR_le1 : compactRadius y ≤ 1 := csSup_le ⟨r₀, hr₀S⟩ fun _ hr ↦ hr.2.1
  obtain ⟨r₁, hr₁S, hr₁_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ (half_lt_self hR_pos)
  have hcpt : IsCompact (Metric.closedBall y (compactRadius y / 2)) :=
    hr₁S.2.2.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall hr₁_gt.le)
  exact ⟨hR_pos, hR_le1, hcpt⟩

private lemma compactRadius_le_add_dist {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (x y : X) :
    compactRadius x ≤ compactRadius y + dist x y := by
  let Sx : Set ℝ := {r : ℝ | 0 < r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall x r)}
  let Sy : Set ℝ := {r : ℝ | 0 < r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall y r)}
  have hSx_ne : Sx.Nonempty := by
    obtain ⟨K, hK_cpt, hK_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hK_nhds
    exact ⟨min (r₀ / 2) 1, lt_min (half_pos hr₀) zero_lt_one, min_le_right _ _,
      hK_cpt.of_isClosed_subset Metric.isClosed_closedBall
        ((Metric.closedBall_subset_ball
          ((min_le_left _ _).trans_lt (half_lt_self hr₀))).trans hball)⟩
  have hSy_bdd : BddAbove Sy := ⟨1, fun _ hr ↦ hr.2.1⟩
  refine csSup_le hSx_ne fun r hr ↦ ?_
  by_cases hrd : r ≤ dist x y
  · linarith [(compactRadius_spec y).1]
  · push Not at hrd
    have hr' : r - dist x y ∈ Sy := by
      refine ⟨sub_pos.mpr hrd, (sub_le_self r dist_nonneg).trans hr.2.1, ?_⟩
      refine hr.2.2.of_isClosed_subset Metric.isClosed_closedBall ?_
      intro z hz
      rw [Metric.mem_closedBall] at hz ⊢
      linarith [dist_triangle z y x, dist_comm y x]
    have hle : r - dist x y ≤ compactRadius y := le_csSup hSy_bdd hr'
    linarith

private noncomputable def compactRadiusMap (X : Type*) [MetricSpace X] [LocallyCompactSpace X] :
    PositiveContinuousMap X where
  toContinuousMap :=
    { toFun := fun y ↦ compactRadius y / 2
      continuous_toFun := by
        refine (LipschitzWith.of_le_add fun x y ↦ ?_).continuous
        have h1 : compactRadius x ≤ compactRadius y + dist x y := compactRadius_le_add_dist x y
        linarith [dist_nonneg (x := x) (y := y)] }
  pos' y := half_pos (compactRadius_spec y).1

private lemma hasTopologicalPositiveShadowing_of_hasTopologicalShadowing
    {X : Type*} [PseudoMetricSpace X] (g : X ≃ₜ X)
    (hg : HasTopologicalShadowing g.toEquiv) :
    HasTopologicalPositiveShadowing g := by
  rw [hasTopologicalShadowing_iff] at hg
  rw [hasTopologicalPositiveShadowing_iff]
  intro ε
  obtain ⟨δ, hδ⟩ := hg ε
  refine ⟨δ, fun x hx ↦ ?_⟩
  rw [isPositiveTopologicalPseudoOrbit_iff] at hx
  let y : ℤ → X := fun n ↦ if 0 ≤ n then x n.toNat else (g.toEquiv ^ n) (x 0)
  have hy : IsTopologicalPseudoOrbit g.toEquiv δ y := by
    rw [isTopologicalPseudoOrbit_iff]
    intro n
    by_cases hn0 : 0 ≤ n
    · have hn1 : 0 ≤ n + 1 := by omega
      have htoNat : (n + 1).toNat = n.toNat + 1 := by omega
      simp only [y, hn0, hn1, ite_true, htoNat]
      exact hx n.toNat
    · by_cases hn1 : 0 ≤ n + 1
      · obtain rfl : n = -1 := by omega
        have hstep : g ((g.toEquiv ^ (-1 : ℤ)) (x 0)) = x 0 := by
          change (g.toEquiv ^ (1 : ℤ)) ((g.toEquiv ^ (-1 : ℤ)) (x 0)) = x 0
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
        simp only [y, show ¬ (0 : ℤ) ≤ -1 by omega, hn1, ite_false, ite_true]
        change dist (g ((g.toEquiv ^ (-1 : ℤ)) (x 0))) (x (0 : ℤ).toNat) <
          δ (g ((g.toEquiv ^ (-1 : ℤ)) (x 0)))
        rw [Int.toNat_zero, hstep, dist_self]
        exact δ.pos (x 0)
      · have hstep : g ((g.toEquiv ^ n) (x 0)) = (g.toEquiv ^ (n + 1)) (x 0) := by
          change (g.toEquiv ^ (1 : ℤ)) ((g.toEquiv ^ n) (x 0)) = (g.toEquiv ^ (n + 1)) (x 0)
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm 1 n]
        simp only [y, hn0, hn1, ite_false]
        change dist (g ((g.toEquiv ^ n) (x 0))) ((g.toEquiv ^ (n + 1)) (x 0)) <
          δ (g ((g.toEquiv ^ n) (x 0)))
        rw [hstep, dist_self]
        exact δ.pos ((g.toEquiv ^ (n + 1)) (x 0))
  obtain ⟨z, hz⟩ := hδ y hy
  rw [topologicalShadows_iff] at hz
  refine ⟨z, ?_⟩
  rw [positiveTopologicalShadows_iff]
  intro n
  have hzn := hz (n : ℤ)
  have hpow : (g.toEquiv ^ (n : ℤ)) z = g^[n] z := by
    rw [homeomorph_toEquiv_zpow_apply]
    exact homeomorph_zpow_natCast_eq_iterate g n z
  have hyn : y (n : ℤ) = x n := by simp [y]
  rwa [hpow, hyn] at hzn

private lemma hasTopologicalShadowing_of_hasTopologicalPositiveShadowing
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] (g : X ≃ₜ X)
    (hg : HasTopologicalPositiveShadowing g) :
    HasTopologicalShadowing g.toEquiv := by
  rw [hasTopologicalPositiveShadowing_iff] at hg
  rw [hasTopologicalShadowing_iff]
  intro ε
  obtain ⟨ε₀, hε₀⟩ := exists_posContinuousMap_dist_lt ε
  let ρ : PositiveContinuousMap X := compactRadiusMap X
  let ε₁ : PositiveContinuousMap X := (ε₀.divConst 2 zero_lt_two).min ρ
  obtain ⟨ε₂, hε₂⟩ := exists_posContinuousMap_dist_lt ε₁
  obtain ⟨δ, hδ⟩ := hg ε₂
  refine ⟨δ, fun x hx ↦ ?_⟩
  rw [isTopologicalPseudoOrbit_iff] at hx
  have hshift : ∀ k : ℕ, ∃ z : X,
      ∀ n : ℕ, dist (g^[n] z) (x ((n : ℤ) - (k : ℤ))) <
        ε₁ (x ((n : ℤ) - (k : ℤ))) := by
    intro k
    have hyk : IsPositiveTopologicalPseudoOrbit g δ (fun n : ℕ ↦ x ((n : ℤ) - (k : ℤ))) := by
      rw [isPositiveTopologicalPseudoOrbit_iff]
      intro n
      have hidx : ((n + 1 : ℕ) : ℤ) - (k : ℤ) = ((n : ℤ) - (k : ℤ)) + 1 := by omega
      simpa only [hidx, Homeomorph.coe_toEquiv] using hx ((n : ℤ) - (k : ℤ))
    obtain ⟨z, hz⟩ := hδ (fun n : ℕ ↦ x ((n : ℤ) - (k : ℤ))) hyk
    rw [positiveTopologicalShadows_iff] at hz
    exact ⟨z, fun n ↦ hε₂ (g^[n] z) (x ((n : ℤ) - (k : ℤ))) (hz n)⟩
  choose z hz using hshift
  let w : ℕ → X := fun k ↦ g^[k] (z k)
  have hw_mem : ∀ k : ℕ, w k ∈ Metric.closedBall (x 0) (ρ (x 0)) := by
    intro k
    have hk := hz k k
    rw [sub_self] at hk
    rw [Metric.mem_closedBall]
    have hmin : ε₁ (x 0) ≤ ρ (x 0) := by
      dsimp only [ε₁]
      rw [PositiveContinuousMap.min_apply]
      exact min_le_right _ _
    exact hk.le.trans hmin
  have hcpt : IsCompact (Metric.closedBall (x 0) (ρ (x 0))) := (compactRadius_spec (x 0)).2.2
  obtain ⟨w₀, _, φ, hφ_mono, hφ_tend⟩ := hcpt.tendsto_subseq hw_mem
  refine ⟨w₀, ?_⟩
  rw [topologicalShadows_iff]
  intro m
  have hm_bound : ∀ k : ℕ, -m ≤ (k : ℤ) →
      dist ((g.toEquiv ^ m) (w k)) (x m) ≤ ε₁ (x m) := by
    intro k hk
    let n : ℕ := (m + (k : ℤ)).toNat
    have hn_eq : (n : ℤ) = m + (k : ℤ) := by omega
    have hnk : (n : ℤ) - (k : ℤ) = m := by omega
    have hpow : (g.toEquiv ^ m) (w k) = g^[n] (z k) := by
      dsimp only [w]
      rw [homeomorph_toEquiv_zpow_apply, ← homeomorph_zpow_natCast_eq_iterate g k (z k),
        ← homeomorph_zpow_natCast_eq_iterate g n (z k),
        ← homeomorph_zpow_add_apply g m (k : ℤ) (z k), hn_eq]
    rw [hpow]
    have hzn := hz k n
    rw [hnk] at hzn
    exact hzn.le
  have htend_m : Tendsto (fun j : ℕ ↦ dist ((g.toEquiv ^ m) (w (φ j))) (x m)) atTop
      (𝓝 (dist ((g.toEquiv ^ m) w₀) (x m))) := by
    have hg_cont : Continuous (fun y : X ↦ (g.toEquiv ^ m) y) := by
      simpa only [homeomorph_toEquiv_zpow_apply] using (g ^ m).continuous
    exact (hg_cont.tendsto w₀ |>.comp hφ_tend).dist tendsto_const_nhds
  have hev_le : ∀ᶠ j : ℕ in atTop, dist ((g.toEquiv ^ m) (w (φ j))) (x m) ≤ ε₁ (x m) := by
    refine Filter.eventually_atTop.mpr ⟨(-m).toNat, fun j hj ↦ ?_⟩
    have hjφ : (-m).toNat ≤ φ j := hj.trans (hφ_mono.id_le j)
    exact hm_bound (φ j) (by omega)
  have hle_eps1 : dist ((g.toEquiv ^ m) w₀) (x m) ≤ ε₁ (x m) :=
    le_of_tendsto htend_m hev_le
  have hmin_left : ε₁ (x m) ≤ ε₀ (x m) / 2 := by
    dsimp only [ε₁]
    rw [PositiveContinuousMap.min_apply, PositiveContinuousMap.divConst_apply]
    exact min_le_left _ _
  have hlt_eps0 : dist (x m) ((g.toEquiv ^ m) w₀) < ε₀ (x m) := by
    rw [dist_comm]
    calc dist ((g.toEquiv ^ m) w₀) (x m)
        ≤ ε₁ (x m) := hle_eps1
      _ ≤ ε₀ (x m) / 2 := hmin_left
      _ < ε₀ (x m) := half_lt_self (ε₀.pos (x m))
  have hlt_eps := hε₀ (x m) ((g.toEquiv ^ m) w₀) hlt_eps0
  rwa [dist_comm] at hlt_eps

/-- A homeomorphism of a locally compact metric space has the topological shadowing property if
and only if it has the topological positive shadowing property. -/
theorem hasTopologicalShadowing_iff_hasTopologicalPositiveShadowing
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] (g : X ≃ₜ X) :
    HasTopologicalShadowing g.toEquiv ↔ HasTopologicalPositiveShadowing g :=
  ⟨hasTopologicalPositiveShadowing_of_hasTopologicalShadowing g,
    hasTopologicalShadowing_of_hasTopologicalPositiveShadowing g⟩

end LocallyCompactEquivalence

end Dynamics
