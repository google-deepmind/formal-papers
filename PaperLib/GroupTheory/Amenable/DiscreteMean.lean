module

public import PaperLib.GroupTheory.Amenable.Coamenable
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.GroupTheory.Amenable.Content

import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Discrete Means, Subset Correspondence, Weak-`*` Compactness, and Diffuse Means

This module develops discrete means (`lp.DiscreteMean X`) on an arbitrary type `X` as normalized
positive `ℝ`-linear functionals on `ℓ^∞(X, ℝ)`, requiring no topology or algebraic structure on
`X`. We establish `1`-Lipschitz continuity and unit operator norm, finitely additive subset
evaluation (`lp.DiscreteMean.setMeasure`), pushforward along arbitrary maps
(`lp.DiscreteMean.map`), the canonical bijection between means on a subset `S : Set X` and means
`m` on `X` satisfying `m.setMeasure S = 1` (`lp.DiscreteMean.subtypeEquiv`), Banach–Alaoglu
weak-`*` compactness and asymptotic cluster-point invariance, diffuse means
(`lp.DiscreteMean.IsDiffuse`), and the canonical identification on discrete groups with
`TauCeti.Mean G` and finitely additive probability contents (`lp.DiscreteMean.tauCetiMeanEquiv`,
`lp.DiscreteMean.probContentEquiv`). All results are proved unconditionally under standard Lean
axioms.

## Main declarations

* `lp.DiscreteMean`, `lp.DiscreteMean.mk₀`, `lp.DiscreteMean.eval`, `lp.DiscreteMean.ofFinsupp`,
  `lp.DiscreteMean.finsetUniform`, `lp.DiscreteMean.combo`, `lp.DiscreteMean.midpoint`,
  `lp.DiscreteMean.finsetAvg`, `lp.DiscreteMean.isEmpty`, `lp.DiscreteMean.nonempty_iff`:
  normalized positive linear functionals on `ℓ^∞(X, ℝ)`, Dirac point masses, finitely supported
  probability distributions, finite uniform averages, and convex combinations.
* `lp.DiscreteMean.abs_apply_le_norm`, `lp.DiscreteMean.abs_apply_sub_apply_le`,
  `lp.DiscreteMean.lipschitzWith`, `lp.DiscreteMean.toContinuousLinearMap`,
  `lp.DiscreteMean.norm_toContinuousLinearMap`,
  `lp.DiscreteMean.mem_range_toContinuousLinearMap_iff`,
  `lp.DiscreteMean.convex_range_toContinuousLinearMap`:
  `1`-Lipschitz continuity, operator norm `1`, and dual convexity.
* `lp.DiscreteMean.indicatorInfty`, `lp.DiscreteMean.setMeasure`,
  `lp.DiscreteMean.setMeasure_univ`, `lp.DiscreteMean.setMeasure_empty`,
  `lp.DiscreteMean.setMeasure_mono`, `lp.DiscreteMean.setMeasure_union_disjoint`,
  `lp.DiscreteMean.setMeasure_compl`, `lp.DiscreteMean.setMeasure_biUnion_finset_disjoint`:
  bounded indicator functions and finitely additive subset measures.
* `lp.DiscreteMean.map`, `lp.DiscreteMean.map_apply`, `lp.DiscreteMean.map_id`,
  `lp.DiscreteMean.map_comp`, `lp.DiscreteMean.setMeasure_map`, `lp.DiscreteMean.map_eval`,
  `lp.DiscreteMean.extendZeroInfty`, `lp.DiscreteMean.subtypeEquiv`:
  pushforward along arbitrary maps and the canonical equivalence
  `{m : lp.DiscreteMean X // m.setMeasure S = 1} ≃ lp.DiscreteMean S`.
* `lp.DiscreteMean.toWeakDual`, `lp.DiscreteMean.instTopologicalSpace`,
  `lp.DiscreteMean.isEmbedding_toWeakDual`, `lp.DiscreteMean.instT2Space`,
  `lp.DiscreteMean.instCompactSpace`, `lp.DiscreteMean.tendsto_iff_forall_apply_tendsto`,
  `lp.DiscreteMean.continuous_map`, `lp.DiscreteMean.map_eq_of_mapClusterPt`,
  `lp.DiscreteMean.exists_mapClusterPt_map_eq`:
  weak-`*` topology, Banach–Alaoglu compactness (for both empty and nonempty `X`), continuity of
  pushforward, and asymptotic cluster-point invariance.
* `lp.DiscreteMean.IsDiffuse`, `lp.DiscreteMean.isDiffuse_iff_forall_singleton`,
  `lp.DiscreteMean.isClosed_setOf_isDiffuse`, `lp.DiscreteMean.isCompact_setOf_isDiffuse`,
  `lp.DiscreteMean.IsDiffuse.map_of_finite_preimage`, `lp.DiscreteMean.not_isDiffuse_eval`:
  diffuse means, weak-`*` closedness and compactness, finite-fiber pushforward preservation, and
  non-diffuseness of Dirac evaluations.
* `lp.DiscreteMean.ofTauCetiMean`, `lp.DiscreteMean.toTauCetiMean`,
  `lp.DiscreteMean.tauCetiMeanEquiv`, `lp.DiscreteMean.probContentEquiv`,
  `lp.DiscreteMean.isLeftInvariant_tauCetiMean_iff_forall_map_mul`,
  `lp.DiscreteMean.tauCetiAmenable_iff_exists_forall_map_mul`:
  canonical identification between `TauCeti.Mean G`, `lp.DiscreteMean G`, and finitely additive
  probability contents on any discrete group `G`, preserving left invariance and Dirac evaluations.

## References

* Tom Hutchcroft, Nicolas Monod, Omer Tamuz, *A fixed-point theorem for face maps, or
  deletion-tolerant random finite sets*, arXiv:2505.21484 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Function Set Topology Finset
open scoped lp ENNReal NNReal BoundedContinuousFunction

universe u v w

namespace lp

/-! ### 1. Discrete means on `ℓ^∞(X, ℝ)` and basic constructors -/

/-- A **discrete mean** on a type `X` is a positive `ℝ`-linear functional on `ℓ^∞(X, ℝ)` taking
the value `1` at the constant function `1`. -/
structure DiscreteMean (X : Type u) extends ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ where
  /-- A discrete mean takes the value `1` at the constant function `1`. -/
  map_one' : toFun 1 = 1

namespace DiscreteMean

section Core

variable {X : Type u}

/-- Function-like coercion evaluating a discrete mean on `ℓ^∞(X, ℝ)`. -/
instance instFunLike : FunLike (DiscreteMean X) ℓ^∞(X, ℝ) ℝ where
  coe m := m.toFun
  coe_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    congr
    exact DFunLike.coe_injective h

/-- Discrete means are `ℝ`-linear functionals on `ℓ^∞(X, ℝ)`. -/
instance instLinearMapClass : LinearMapClass (DiscreteMean X) ℝ ℓ^∞(X, ℝ) ℝ where
  map_add m := map_add m.toPositiveLinearMap
  map_smulₛₗ m := map_smul m.toPositiveLinearMap

/-- Discrete means are order-preserving functionals on `ℓ^∞(X, ℝ)`. -/
instance instOrderHomClass : OrderHomClass (DiscreteMean X) ℓ^∞(X, ℝ) ℝ where
  map_rel m _ _ h := OrderHomClass.mono m.toPositiveLinearMap h

/-- Two discrete means are equal if and only if they agree on every bounded function. -/
@[ext] theorem ext {m n : DiscreteMean X} (h : ∀ f : ℓ^∞(X, ℝ), m f = n f) : m = n :=
  DFunLike.ext m n h

/-- Coercing `m.toPositiveLinearMap` to a function agrees with coercing `m`. -/
@[simp, grind =] theorem coe_toPositiveLinearMap (m : DiscreteMean X) :
    ⇑m.toPositiveLinearMap = ⇑m := (rfl)

/-- Pointwise evaluation of `m.toPositiveLinearMap` agrees with `m`. -/
theorem toPositiveLinearMap_apply (m : DiscreteMean X) (f : ℓ^∞(X, ℝ)) :
    m.toPositiveLinearMap f = m f := (rfl)

/-- Coercion to `ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ` is injective. -/
theorem toPositiveLinearMap_injective :
    Injective (toPositiveLinearMap : DiscreteMean X → ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ) :=
  fun _ _ h ↦ ext fun f ↦ DFunLike.congr_fun h f

/-- A discrete mean takes the value `1` at `1`. -/
@[simp, grind =] theorem map_one (m : DiscreteMean X) : m 1 = 1 := m.map_one'

/-- Build a discrete mean from an `ℝ`-linear map `φ : ℓ^∞(X, ℝ) →ₗ[ℝ] ℝ` that is nonnegative on
nonnegative bounded functions and normalized by `φ 1 = 1`. -/
def mk₀ (φ : ℓ^∞(X, ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ f, 0 ≤ f → 0 ≤ φ f) (h₁ : φ 1 = 1) :
    DiscreteMean X where
  toLinearMap := φ
  monotone' := fun f g hfg ↦ by
    change φ f ≤ φ g
    have h0 : 0 ≤ g - f := lp.nonneg_def.2 fun x ↦ sub_nonneg.2 (lp.le_def.1 hfg x)
    linarith [hφ (g - f) h0, map_sub φ g f]
  map_one' := h₁

/-- Definitional unfolding of `lp.DiscreteMean.mk₀`. -/
theorem mk₀_def (φ : ℓ^∞(X, ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ f, 0 ≤ f → 0 ≤ φ f) (h₁ : φ 1 = 1) :
    ⇑(mk₀ φ hφ h₁) = ⇑φ := (rfl)

/-- Pointwise evaluation of `lp.DiscreteMean.mk₀`. -/
@[simp, grind =] theorem mk₀_apply (φ : ℓ^∞(X, ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ f, 0 ≤ f → 0 ≤ φ f)
    (h₁ : φ 1 = 1) (f : ℓ^∞(X, ℝ)) : mk₀ φ hφ h₁ f = φ f := (rfl)

/-- A discrete mean takes the value `c` on the constant function `c • 1`. -/
@[grind =] theorem map_const (m : DiscreteMean X) (c : ℝ) :
    m (c • (1 : ℓ^∞(X, ℝ))) = c := by
  rw [map_smul, map_one, smul_eq_mul, mul_one]

/-- A discrete mean is nonnegative on nonnegative bounded functions. -/
theorem apply_nonneg (m : DiscreteMean X) {f : ℓ^∞(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ m f :=
  map_nonneg m hf

/-- Upper bound on `m f` from a uniform pointwise upper bound `f x ≤ c`. -/
theorem apply_le_of_forall_le (m : DiscreteMean X) {f : ℓ^∞(X, ℝ)} {c : ℝ}
    (h : ∀ x, f x ≤ c) : m f ≤ c := by
  have hm := OrderHomClass.mono m (lp.le_def.2 fun x ↦ by simpa using h x : f ≤ c • 1)
  rwa [map_const] at hm

/-- Lower bound on `m f` from a uniform pointwise lower bound `c ≤ f x`. -/
theorem le_apply_of_forall_le (m : DiscreteMean X) {f : ℓ^∞(X, ℝ)} {c : ℝ}
    (h : ∀ x, c ≤ f x) : c ≤ m f := by
  have hm := OrderHomClass.mono m (lp.le_def.2 fun x ↦ by simpa using h x : c • 1 ≤ f)
  rwa [map_const] at hm

/-- An empty carrier admits no discrete mean, since `1 = 0` in `ℓ^∞(X, ℝ)`. -/
instance isEmpty [IsEmpty X] : IsEmpty (DiscreteMean X) :=
  ⟨fun m ↦ by
    have h10 : (1 : ℓ^∞(X, ℝ)) = 0 := lp.ext <| funext fun x ↦ isEmptyElim x
    have hm1 := m.map_one
    rw [h10, map_zero] at hm1
    exact zero_ne_one hm1⟩

/-- Point evaluation (Dirac mean) `δ_x` at `x : X`. -/
def eval (x : X) : DiscreteMean X :=
  mk₀ ⟨⟨fun f ↦ f x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (fun _ hf ↦ lp.nonneg_def.1 hf x) rfl

/-- Definitional unfolding of `lp.DiscreteMean.eval`. -/
theorem eval_def (x : X) : ⇑(eval x) = fun f : ℓ^∞(X, ℝ) ↦ f x := (rfl)

/-- Pointwise evaluation of the Dirac mean `lp.DiscreteMean.eval`. -/
@[simp, grind =] theorem eval_apply (x : X) (f : ℓ^∞(X, ℝ)) : eval x f = f x := (rfl)

/-- When `X` is nonempty, `lp.DiscreteMean X` is nonempty via Dirac point evaluation. -/
instance instNonempty [Nonempty X] : Nonempty (DiscreteMean X) := ‹Nonempty X›.map eval

/-- `lp.DiscreteMean X` is nonempty if and only if `X` is nonempty. -/
theorem nonempty_iff : Nonempty (DiscreteMean X) ↔ Nonempty X :=
  ⟨fun ⟨m⟩ ↦ by
    by_contra hX
    have : IsEmpty X := not_nonempty_iff.1 hX
    exact isEmptyElim m, fun _ ↦ inferInstance⟩

/-- The discrete mean associated to a finitely supported probability distribution `p : X →₀ ℝ`
satisfying `0 ≤ p` and `p.sum (fun _ w ↦ w) = 1`. -/
def ofFinsupp (p : X →₀ ℝ) (hp0 : 0 ≤ p) (hp1 : p.sum (fun _ w ↦ w) = 1) : DiscreteMean X :=
  mk₀
    { toFun := fun f ↦ p.sum fun x w ↦ w * f x
      map_add' := fun f g ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, mul_add]
        exact Finset.sum_add_distrib
      map_smul' := fun c f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring }
    (fun f hf ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp0 x) (lp.nonneg_def.1 hf x))
    (by simpa [Finsupp.sum] using hp1)

/-- Definitional unfolding of `lp.DiscreteMean.ofFinsupp`. -/
theorem ofFinsupp_def (p : X →₀ ℝ) (hp0 : 0 ≤ p) (hp1 : p.sum (fun _ w ↦ w) = 1) :
    ⇑(ofFinsupp p hp0 hp1) = fun f : ℓ^∞(X, ℝ) ↦ p.sum fun x w ↦ w * f x := (rfl)

/-- Pointwise evaluation of `lp.DiscreteMean.ofFinsupp`. -/
@[simp, grind =] theorem ofFinsupp_apply (p : X →₀ ℝ) (hp0 : 0 ≤ p)
    (hp1 : p.sum (fun _ w ↦ w) = 1) (f : ℓ^∞(X, ℝ)) :
    ofFinsupp p hp0 hp1 f = p.sum fun x w ↦ w * f x := (rfl)

/-- The uniform discrete mean on a nonempty finite subset `s : Finset X`. -/
def finsetUniform {s : Finset X} (hs : s.Nonempty) : DiscreteMean X :=
  mk₀
    { toFun := fun f ↦ (#s : ℝ)⁻¹ * ∑ x ∈ s, f x
      map_add' := fun f g ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
    (fun f hf ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ ↦ lp.nonneg_def.1 hf x))
    (by simp [Nat.cast_ne_zero.2 hs.card_ne_zero])

/-- Definitional unfolding of `lp.DiscreteMean.finsetUniform`. -/
theorem finsetUniform_def {s : Finset X} (hs : s.Nonempty) :
    ⇑(finsetUniform hs) = fun f : ℓ^∞(X, ℝ) ↦ (#s : ℝ)⁻¹ * ∑ x ∈ s, f x := (rfl)

/-- Pointwise evaluation of `lp.DiscreteMean.finsetUniform`. -/
@[simp, grind =] theorem finsetUniform_apply {s : Finset X} (hs : s.Nonempty) (f : ℓ^∞(X, ℝ)) :
    finsetUniform hs f = (#s : ℝ)⁻¹ * ∑ x ∈ s, f x := (rfl)

/-- Binary convex combination `a • m₁ + b • m₂` of two discrete means for `0 ≤ a`, `0 ≤ b`, and
`a + b = 1`. -/
def combo (m₁ m₂ : DiscreteMean X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    DiscreteMean X :=
  mk₀
    { toFun := fun f ↦ a * m₁ f + b * m₂ f
      map_add' := fun f g ↦ by simp only [map_add]; ring
      map_smul' := fun c f ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    (fun f hf ↦ add_nonneg (mul_nonneg ha (m₁.apply_nonneg hf))
      (mul_nonneg hb (m₂.apply_nonneg hf)))
    (by simp [hab])

/-- Definitional unfolding of `lp.DiscreteMean.combo`. -/
theorem combo_def (m₁ m₂ : DiscreteMean X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ⇑(combo m₁ m₂ ha hb hab) = fun f : ℓ^∞(X, ℝ) ↦ a * m₁ f + b * m₂ f := (rfl)

/-- Pointwise evaluation of `lp.DiscreteMean.combo`. -/
@[simp, grind =] theorem combo_apply (m₁ m₂ : DiscreteMean X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (f : ℓ^∞(X, ℝ)) :
    combo m₁ m₂ ha hb hab f = a * m₁ f + b * m₂ f := (rfl)

/-- Midpoint `(m₁ + m₂) / 2` of two discrete means. -/
def midpoint (m₁ m₂ : DiscreteMean X) : DiscreteMean X :=
  combo m₁ m₂ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `lp.DiscreteMean.midpoint`. -/
theorem midpoint_def (m₁ m₂ : DiscreteMean X) :
    midpoint m₁ m₂ =
      combo m₁ m₂ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num) := (rfl)

/-- Pointwise evaluation of `lp.DiscreteMean.midpoint`. -/
@[simp, grind =] theorem midpoint_apply (m₁ m₂ : DiscreteMean X) (f : ℓ^∞(X, ℝ)) :
    midpoint m₁ m₂ f = 2⁻¹ * m₁ f + 2⁻¹ * m₂ f := (rfl)

/-- Uniform average of a family of discrete means indexed by a nonempty `Finset`. -/
def finsetAvg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (ms : ι → DiscreteMean X) :
    DiscreteMean X :=
  mk₀
    { toFun := fun f ↦ (#s : ℝ)⁻¹ * ∑ i ∈ s, ms i f
      map_add' := fun f g ↦ by simp only [map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
    (fun f hf ↦ mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ (ms i).apply_nonneg hf))
    (by simp [Nat.cast_ne_zero.2 hs.card_ne_zero])

/-- Definitional unfolding of `lp.DiscreteMean.finsetAvg`. -/
theorem finsetAvg_def {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (ms : ι → DiscreteMean X) :
    ⇑(finsetAvg hs ms) = fun f : ℓ^∞(X, ℝ) ↦ (#s : ℝ)⁻¹ * ∑ i ∈ s, ms i f := (rfl)

/-- Pointwise evaluation of `lp.DiscreteMean.finsetAvg`. -/
@[simp, grind =] theorem finsetAvg_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ms : ι → DiscreteMean X) (f : ℓ^∞(X, ℝ)) :
    finsetAvg hs ms f = (#s : ℝ)⁻¹ * ∑ i ∈ s, ms i f := (rfl)

/-! ### 2. Boundedness, Lipschitz continuity, and continuous linear functional -/

private theorem lp_le_norm_smul_one (f : ℓ^∞(X, ℝ)) : f ≤ ‖f‖ • (1 : ℓ^∞(X, ℝ)) :=
  lp.le_def.2 fun x ↦ by
    simpa using (le_abs_self (f x)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)

private theorem lp_norm_one_le_one : ‖(1 : ℓ^∞(X, ℝ))‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun x ↦ by simp

/-- Every discrete mean is bounded in absolute value by the supremum norm. -/
theorem abs_apply_le_norm (m : DiscreteMean X) (f : ℓ^∞(X, ℝ)) : |m f| ≤ ‖f‖ := by
  simpa using PositiveLinearMap.abs_apply_le_mul_norm m (OrderHomClass.mono m)
    lp_le_norm_smul_one f

/-- Every discrete mean changes by at most the supremum norm of the difference of its inputs. -/
theorem abs_apply_sub_apply_le (m : DiscreteMean X) (f g : ℓ^∞(X, ℝ)) :
    |m f - m g| ≤ ‖f - g‖ := by
  simpa using PositiveLinearMap.abs_apply_sub_apply_le_mul_norm m lp_le_norm_smul_one f g

/-- Every discrete mean is `1`-Lipschitz for the supremum norm on `ℓ^∞(X, ℝ)`. -/
theorem lipschitzWith (m : DiscreteMean X) : LipschitzWith 1 m := by
  simpa using PositiveLinearMap.lipschitzWith_of_forall_le_norm_smul m lp_le_norm_smul_one

/-- Discrete means are continuous `ℝ`-linear functionals on `ℓ^∞(X, ℝ)`. -/
instance instContinuousLinearMapClass : ContinuousLinearMapClass (DiscreteMean X) ℝ ℓ^∞(X, ℝ) ℝ
    where
  map_continuous m := m.lipschitzWith.continuous

/-- The continuous `ℝ`-linear functional on `ℓ^∞(X, ℝ)` underlying a discrete mean. -/
def toContinuousLinearMap (m : DiscreteMean X) : ℓ^∞(X, ℝ) →L[ℝ] ℝ where
  toLinearMap := m.toPositiveLinearMap.toLinearMap
  cont := map_continuous m

/-- Definitional unfolding of `lp.DiscreteMean.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_def (m : DiscreteMean X) :
    m.toContinuousLinearMap = ⟨m.toPositiveLinearMap.toLinearMap, map_continuous m⟩ := (rfl)

/-- Coercing `m.toContinuousLinearMap` to a function agrees with coercing `m`. -/
@[simp, grind =] theorem coe_toContinuousLinearMap (m : DiscreteMean X) :
    ⇑m.toContinuousLinearMap = ⇑m := (rfl)

/-- Pointwise evaluation of `m.toContinuousLinearMap` agrees with `m`. -/
theorem toContinuousLinearMap_apply (m : DiscreteMean X) (f : ℓ^∞(X, ℝ)) :
    m.toContinuousLinearMap f = m f := (rfl)

/-- Coercion to `ℓ^∞(X, ℝ) →L[ℝ] ℝ` is injective. -/
theorem toContinuousLinearMap_injective :
    Injective (toContinuousLinearMap : DiscreteMean X → ℓ^∞(X, ℝ) →L[ℝ] ℝ) :=
  fun _ _ h ↦ ext fun f ↦ DFunLike.congr_fun h f

/-- Every discrete mean has operator norm `1`. -/
@[simp, grind =] theorem norm_toContinuousLinearMap (m : DiscreteMean X) :
    ‖m.toContinuousLinearMap‖ = 1 := by
  rw [m.toContinuousLinearMap.opNorm_eq_apply_of_monotone (OrderHomClass.mono m)
    lp_le_norm_smul_one lp_norm_one_le_one]
  exact m.map_one

/-- Operator-norm bound `‖m.toContinuousLinearMap‖ ≤ 1`. -/
theorem norm_toContinuousLinearMap_le_one (m : DiscreteMean X) : ‖m.toContinuousLinearMap‖ ≤ 1 :=
  m.norm_toContinuousLinearMap.le

/-- A continuous linear functional on `ℓ^∞(X, ℝ)` arises from a discrete mean if and only if it is
nonnegative on nonnegative functions and takes the value `1` at `1`. -/
theorem mem_range_toContinuousLinearMap_iff {φ : ℓ^∞(X, ℝ) →L[ℝ] ℝ} :
    φ ∈ Set.range (toContinuousLinearMap : DiscreteMean X → ℓ^∞(X, ℝ) →L[ℝ] ℝ) ↔
      (∀ f, 0 ≤ f → 0 ≤ φ f) ∧ φ 1 = 1 := by
  refine ⟨?_, fun ⟨hφ, h₁⟩ ↦ ⟨mk₀ φ.toLinearMap hφ h₁, ContinuousLinearMap.ext fun _ ↦ rfl⟩⟩
  rintro ⟨m, rfl⟩
  exact ⟨fun f hf ↦ m.apply_nonneg hf, m.map_one⟩

/-- The image of `lp.DiscreteMean X` in `ℓ^∞(X, ℝ) →L[ℝ] ℝ` is convex. -/
theorem convex_range_toContinuousLinearMap :
    Convex ℝ (Set.range (toContinuousLinearMap : DiscreteMean X → ℓ^∞(X, ℝ) →L[ℝ] ℝ)) := by
  intro φ hφ ψ hψ a b ha hb hab
  rw [mem_range_toContinuousLinearMap_iff] at hφ hψ ⊢
  refine ⟨fun f hf ↦ ?_, by simp [hφ.2, hψ.2, hab]⟩
  change 0 ≤ a * φ f + b * ψ f
  exact add_nonneg (mul_nonneg ha (hφ.1 f hf)) (mul_nonneg hb (hψ.1 f hf))

/-! ### 3. Bounded indicator functions and subset evaluation -/

/-- The indicator function `A.indicator 1` of a subset `A : Set X` inside `ℓ^∞(X, ℝ)`. -/
def indicatorInfty (A : Set X) : ℓ^∞(X, ℝ) :=
  lp.ofForallNormLe (A.indicator 1) 1 fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- Definitional unfolding of `lp.DiscreteMean.indicatorInfty`. -/
theorem indicatorInfty_def (A : Set X) : (indicatorInfty A : X → ℝ) = A.indicator 1 :=
  lp.ofForallNormLe_def _ _ _

/-- Pointwise evaluation of `lp.DiscreteMean.indicatorInfty`. -/
@[simp, grind =] theorem indicatorInfty_apply (A : Set X) (x : X) :
    indicatorInfty A x = A.indicator (1 : X → ℝ) x :=
  lp.ofForallNormLe_apply _ _ _ x

/-- The bounded indicator of `Set.univ` is the constant unit function `1`. -/
@[simp, grind =] theorem indicatorInfty_univ : indicatorInfty (Set.univ : Set X) = 1 :=
  lp.ext <| funext fun x ↦ by simp

/-- The bounded indicator of `∅` is `0`. -/
@[simp, grind =] theorem indicatorInfty_empty : indicatorInfty (∅ : Set X) = 0 :=
  lp.ext <| funext fun x ↦ by simp

/-- Bounded indicator functions are nonnegative in `ℓ^∞(X, ℝ)`. -/
theorem indicatorInfty_nonneg (A : Set X) : 0 ≤ indicatorInfty A :=
  lp.nonneg_def.2 fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- Bounded indicator functions are bounded above by `1` in `ℓ^∞(X, ℝ)`. -/
theorem indicatorInfty_le_one (A : Set X) : indicatorInfty A ≤ 1 :=
  lp.le_def.2 fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

/-- Monotonicity of `lp.DiscreteMean.indicatorInfty` with respect to subset inclusion. -/
theorem indicatorInfty_mono {A B : Set X} (h : A ⊆ B) : indicatorInfty A ≤ indicatorInfty B :=
  lp.le_def.2 fun x ↦ by
    rw [indicatorInfty_apply, indicatorInfty_apply]
    exact Set.indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) x

/-- Disjoint additivity of `lp.DiscreteMean.indicatorInfty` in `ℓ^∞(X, ℝ)`. -/
theorem indicatorInfty_union_disjoint {A B : Set X} (h : Disjoint A B) :
    indicatorInfty (A ∪ B) = indicatorInfty A + indicatorInfty B :=
  lp.ext <| funext fun x ↦ by
    simp only [indicatorInfty_apply, FunLike.coe_add, Pi.add_apply]
    exact congrFun (Set.indicator_union_of_disjoint h 1) x

/-- Complement identity `indicatorInfty Aᶜ = 1 - indicatorInfty A` in `ℓ^∞(X, ℝ)`. -/
theorem indicatorInfty_compl (A : Set X) : indicatorInfty Aᶜ = 1 - indicatorInfty A :=
  lp.ext <| funext fun x ↦ by
    rw [indicatorInfty_apply, FunLike.coe_sub, FunLike.coe_one, Pi.sub_apply, Pi.one_apply,
      indicatorInfty_apply]
    by_cases hx : x ∈ A <;> simp [hx]

/-- Finitely additive probability measure assigned by a discrete mean `m` to a subset `A ⊆ X`. -/
def setMeasure (m : DiscreteMean X) (A : Set X) : ℝ := m (indicatorInfty A)

/-- Definitional unfolding of `lp.DiscreteMean.setMeasure`. -/
theorem setMeasure_def (m : DiscreteMean X) (A : Set X) :
    m.setMeasure A = m (indicatorInfty A) := (rfl)

/-- Every discrete mean assigns subset measure `1` to `Set.univ`. -/
@[simp, grind =] theorem setMeasure_univ (m : DiscreteMean X) : m.setMeasure Set.univ = 1 := by
  rw [setMeasure_def, indicatorInfty_univ, map_one]

/-- Every discrete mean assigns subset measure `0` to `∅`. -/
@[simp, grind =] theorem setMeasure_empty (m : DiscreteMean X) : m.setMeasure ∅ = 0 := by
  rw [setMeasure_def, indicatorInfty_empty, map_zero]

/-- Subset measures under a discrete mean are nonnegative. -/
@[simp] theorem setMeasure_nonneg (m : DiscreteMean X) (A : Set X) : 0 ≤ m.setMeasure A :=
  m.apply_nonneg (indicatorInfty_nonneg A)

/-- Subset measures under a discrete mean are at most `1`. -/
@[simp] theorem setMeasure_le_one (m : DiscreteMean X) (A : Set X) : m.setMeasure A ≤ 1 := by
  have hm := OrderHomClass.mono m (indicatorInfty_le_one A)
  rwa [map_one] at hm

/-- Monotonicity of `lp.DiscreteMean.setMeasure` with respect to subset inclusion. -/
theorem setMeasure_mono (m : DiscreteMean X) {A B : Set X} (h : A ⊆ B) :
    m.setMeasure A ≤ m.setMeasure B :=
  OrderHomClass.mono m (indicatorInfty_mono h)

/-- Binary disjoint additivity of `lp.DiscreteMean.setMeasure`. -/
theorem setMeasure_union_disjoint (m : DiscreteMean X) {A B : Set X} (h : Disjoint A B) :
    m.setMeasure (A ∪ B) = m.setMeasure A + m.setMeasure B := by
  rw [setMeasure_def, indicatorInfty_union_disjoint h, map_add, ← setMeasure_def,
    ← setMeasure_def]

/-- Subset measure of a complement equals `1 - m.setMeasure A`. -/
@[simp, grind =] theorem setMeasure_compl (m : DiscreteMean X) (A : Set X) :
    m.setMeasure Aᶜ = 1 - m.setMeasure A := by
  rw [setMeasure_def, indicatorInfty_compl, map_sub, map_one, ← setMeasure_def]

/-- Finite pairwise disjoint union additivity of `lp.DiscreteMean.setMeasure`. -/
theorem setMeasure_biUnion_finset_disjoint (m : DiscreteMean X) {ι : Type*} (s : Finset ι)
    (A : ι → Set X) (h : (s : Set ι).PairwiseDisjoint A) :
    m.setMeasure (⋃ i ∈ s, A i) = ∑ i ∈ s, m.setMeasure (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at h
    have hdisj : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ h.2 i hi (ne_of_mem_of_not_mem hi ha).symm
    rw [Finset.set_biUnion_insert, m.setMeasure_union_disjoint hdisj, ih h.1,
      Finset.sum_insert ha]

/-- The measure of a `Finset` equals the sum of the measures of its singletons. -/
theorem setMeasure_finset_eq_sum_singleton (m : DiscreteMean X) (E : Finset X) :
    m.setMeasure (E : Set X) = ∑ x ∈ E, m.setMeasure {x} := by
  have hdisj : (E : Set X).PairwiseDisjoint (fun x : X ↦ ({x} : Set X)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne
  have hunion : (⋃ x ∈ E, ({x} : Set X)) = (E : Set X) := by ext x; simp
  rw [← hunion, m.setMeasure_biUnion_finset_disjoint E _ hdisj]

/-- Subset measure of `A` under `eval x` equals `A.indicator 1 x`. -/
@[simp, grind =] theorem setMeasure_eval (x : X) (A : Set X) :
    (eval x).setMeasure A = A.indicator (1 : X → ℝ) x := by
  rw [setMeasure_def, eval_apply, indicatorInfty_apply]

end Core

/-! ### 4. Pushforward along arbitrary maps and subset correspondence -/

section MapAndSubset

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Precomposing a bounded indicator function along `g` gives the indicator of the preimage. -/
@[simp, grind =] theorem compRightInfty_indicatorInfty (g : X → Y) (B : Set Y) :
    lp.compRightInfty g (indicatorInfty B) = indicatorInfty (g ⁻¹' B) :=
  lp.ext <| funext fun x ↦ by
    simp only [lp.compRightInfty_apply, indicatorInfty_apply]
    rfl

/-- Pushforward `g_* m` of a discrete mean `m` along an arbitrary map `g : X → Y`. -/
def map (g : X → Y) (m : DiscreteMean X) : DiscreteMean Y :=
  mk₀
    { toFun := fun f ↦ m (lp.compRightInfty g f)
      map_add' := fun f₁ f₂ ↦ by rw [lp.compRightInfty_add, map_add]
      map_smul' := fun c f ↦ by rw [lp.compRightInfty_smul, map_smul]; rfl }
    (fun f hf ↦ by
      have h0 := lp.compRightInfty_mono g hf
      rw [lp.compRightInfty_zero] at h0
      exact m.apply_nonneg h0)
    (by
      change m (lp.compRightInfty g 1) = 1
      rw [lp.compRightInfty_one, map_one])

/-- Definitional unfolding of `lp.DiscreteMean.map`. -/
theorem map_def (g : X → Y) (m : DiscreteMean X) :
    ⇑(m.map g) = fun f : ℓ^∞(Y, ℝ) ↦ m (lp.compRightInfty g f) := (rfl)

/-- Pointwise evaluation of the pushforward mean `m.map g`. -/
@[simp, grind =] theorem map_apply (g : X → Y) (m : DiscreteMean X) (f : ℓ^∞(Y, ℝ)) :
    m.map g f = m (lp.compRightInfty g f) := (rfl)

/-- Pushforward of a discrete mean along `id` is the identity. -/
@[simp, grind =] theorem map_id (m : DiscreteMean X) : m.map id = m := ext fun f ↦ by simp

/-- Pushforward of a discrete mean along the lambda identity `fun x ↦ x`. -/
theorem map_id' (m : DiscreteMean X) : m.map (fun x ↦ x) = m := m.map_id

/-- Functoriality `(m.map g).map h = m.map (h ∘ g)` of discrete-mean pushforward. -/
theorem map_comp (h : Y → Z) (g : X → Y) (m : DiscreteMean X) :
    (m.map g).map h = m.map (h ∘ g) :=
  ext fun f ↦ by simp

/-- Subset measure under a pushforward mean equals the subset measure of the preimage. -/
@[simp, grind =] theorem setMeasure_map (g : X → Y) (m : DiscreteMean X) (B : Set Y) :
    (m.map g).setMeasure B = m.setMeasure (g ⁻¹' B) := by
  rw [setMeasure_def, map_apply, compRightInfty_indicatorInfty, ← setMeasure_def]

/-- Pushforward of a Dirac evaluation mean `eval x` along `g` is `eval (g x)`. -/
@[simp, grind =] theorem map_eval (g : X → Y) (x : X) : (eval x).map g = eval (g x) :=
  ext fun _ ↦ by simp

/-- Zero-extension of a bounded function `f : ℓ^∞(S, ℝ)` on a subset `S : Set X` to
`ℓ^∞(X, ℝ)`. -/
def extendZeroInfty (S : Set X) (f : ℓ^∞(S, ℝ)) : ℓ^∞(X, ℝ) :=
  lp.ofForallNormLe
    (fun x ↦ @dite ℝ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0))
    ‖f‖
    (fun x ↦ by
      classical
      by_cases hx : x ∈ S
      · simpa [Subsingleton.elim (Classical.propDecidable (x ∈ S)) _, hx] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero f ⟨x, hx⟩
      · simp [hx])

/-- Definitional unfolding of `lp.DiscreteMean.extendZeroInfty`. -/
theorem extendZeroInfty_def (S : Set X) (f : ℓ^∞(S, ℝ)) :
    (extendZeroInfty S f : X → ℝ) =
      fun x ↦ @dite ℝ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ f ⟨x, hx⟩) (fun _ ↦ 0) :=
  lp.ofForallNormLe_def _ _ _

/-- Pointwise value of `extendZeroInfty S f` inside `S`. -/
theorem extendZeroInfty_apply_of_mem {S : Set X} (f : ℓ^∞(S, ℝ)) {x : X} (hx : x ∈ S) :
    extendZeroInfty S f x = f ⟨x, hx⟩ := by
  classical
  have h := congrFun (extendZeroInfty_def S f) x
  simpa [Subsingleton.elim (Classical.propDecidable (x ∈ S)) _, hx] using h

/-- Pointwise value of `extendZeroInfty S f` outside `S`. -/
theorem extendZeroInfty_apply_of_notMem {S : Set X} (f : ℓ^∞(S, ℝ)) {x : X} (hx : x ∉ S) :
    extendZeroInfty S f x = 0 := by
  classical
  have h := congrFun (extendZeroInfty_def S f) x
  simpa [Subsingleton.elim (Classical.propDecidable (x ∈ S)) _, hx] using h

/-- Restricting `extendZeroInfty S f` back to `S` recovers `f`. -/
@[simp, grind =] theorem compRightInfty_val_extendZeroInfty (S : Set X) (f : ℓ^∞(S, ℝ)) :
    lp.compRightInfty (Subtype.val : S → X) (extendZeroInfty S f) = f :=
  lp.ext <| funext fun ⟨x, hx⟩ ↦ by
    rw [lp.compRightInfty_apply]
    exact extendZeroInfty_apply_of_mem f hx

/-- Zero-extending `1 : ℓ^∞(S, ℝ)` yields `indicatorInfty S`. -/
@[simp, grind =] theorem extendZeroInfty_one (S : Set X) :
    extendZeroInfty S 1 = indicatorInfty S :=
  lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ S
    · rw [extendZeroInfty_apply_of_mem 1 hx]; simp [hx]
    · rw [extendZeroInfty_apply_of_notMem 1 hx]; simp [hx]

private theorem extendZeroInfty_add (S : Set X) (f g : ℓ^∞(S, ℝ)) :
    extendZeroInfty S (f + g) = extendZeroInfty S f + extendZeroInfty S g :=
  lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ S
    · simp [extendZeroInfty_apply_of_mem _ hx]
    · simp [extendZeroInfty_apply_of_notMem _ hx]

private theorem extendZeroInfty_smul (S : Set X) (c : ℝ) (f : ℓ^∞(S, ℝ)) :
    extendZeroInfty S (c • f) = c • extendZeroInfty S f :=
  lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ S
    · simp [extendZeroInfty_apply_of_mem _ hx]
    · simp [extendZeroInfty_apply_of_notMem _ hx]

private theorem extendZeroInfty_nonneg (S : Set X) {f : ℓ^∞(S, ℝ)} (hf : 0 ≤ f) :
    0 ≤ extendZeroInfty S f :=
  lp.nonneg_def.2 fun x ↦ by
    by_cases hx : x ∈ S
    · rw [extendZeroInfty_apply_of_mem f hx]
      exact lp.nonneg_def.1 hf ⟨x, hx⟩
    · rw [extendZeroInfty_apply_of_notMem f hx]

/-- Zero-extending `indicatorInfty B` from `S` yields `indicatorInfty (Subtype.val '' B)`. -/
@[simp, grind =] theorem extendZeroInfty_indicatorInfty (S : Set X) (B : Set S) :
    extendZeroInfty S (indicatorInfty B) = indicatorInfty (Subtype.val '' B) :=
  lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ S
    · rw [extendZeroInfty_apply_of_mem _ hx]
      by_cases hb : (⟨x, hx⟩ : S) ∈ B <;> simp [hx, hb]
    · rw [extendZeroInfty_apply_of_notMem _ hx]
      have hnot : x ∉ Subtype.val '' B := by rintro ⟨⟨_, hy⟩, _, rfl⟩; exact hx hy
      simp [hnot]

/-- Canonical bijection between discrete means `m` on `X` satisfying `m.setMeasure S = 1` and
discrete means on the subtype `S : Set X` (handling both `S = ∅` and `S.Nonempty`). -/
def subtypeEquiv (S : Set X) : {m : DiscreteMean X // m.setMeasure S = 1} ≃ DiscreteMean S where
  toFun := fun ⟨m, hm⟩ ↦ mk₀
    { toFun := fun f ↦ m (extendZeroInfty S f)
      map_add' := fun f g ↦ by rw [extendZeroInfty_add, map_add]
      map_smul' := fun c f ↦ by rw [extendZeroInfty_smul, map_smul]; rfl }
    (fun f hf ↦ m.apply_nonneg (extendZeroInfty_nonneg S hf))
    (by
      change m (extendZeroInfty S 1) = 1
      rw [extendZeroInfty_one, ← setMeasure_def, hm])
  invFun n := ⟨n.map Subtype.val, by simp⟩
  left_inv := fun ⟨m, hm⟩ ↦ by
    ext f
    change m (extendZeroInfty S (lp.compRightInfty Subtype.val f)) = m f
    have hmc : m (indicatorInfty Sᶜ) = 0 := by
      rw [← setMeasure_def, setMeasure_compl, hm, sub_self]
    have hle1 : f - extendZeroInfty S (lp.compRightInfty Subtype.val f) ≤
        ‖f‖ • indicatorInfty Sᶜ :=
      lp.le_def.2 fun x ↦ by
        by_cases hx : x ∈ S
        · simp [extendZeroInfty_apply_of_mem _ hx, hx]
        · simpa [extendZeroInfty_apply_of_notMem _ hx, hx] using
            (le_abs_self (f x)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
    have hle2 : -(‖f‖ • indicatorInfty Sᶜ) ≤
        f - extendZeroInfty S (lp.compRightInfty Subtype.val f) :=
      lp.le_def.2 fun x ↦ by
        rw [FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_sub, Pi.neg_apply, Pi.smul_apply,
          Pi.sub_apply, indicatorInfty_apply, smul_eq_mul]
        by_cases hx : x ∈ S
        · rw [extendZeroInfty_apply_of_mem _ hx, lp.compRightInfty_apply]; simp [hx]
        · rw [extendZeroInfty_apply_of_notMem _ hx]
          simpa [hx] using neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
    have hub : m (f - extendZeroInfty S (lp.compRightInfty Subtype.val f)) ≤ 0 := by
      simpa [hmc] using OrderHomClass.mono m hle1
    have hlb : 0 ≤ m (f - extendZeroInfty S (lp.compRightInfty Subtype.val f)) := by
      simpa [hmc] using OrderHomClass.mono m hle2
    linarith [map_sub m f (extendZeroInfty S (lp.compRightInfty Subtype.val f))]
  right_inv n := ext fun f ↦ by
    change (n.map Subtype.val) (extendZeroInfty S f) = n f
    rw [map_apply, compRightInfty_val_extendZeroInfty]

/-- Definitional evaluation of `lp.DiscreteMean.subtypeEquiv`. -/
theorem subtypeEquiv_apply (S : Set X) (m : {m : DiscreteMean X // m.setMeasure S = 1})
    (f : ℓ^∞(S, ℝ)) : subtypeEquiv S m f = m.val (extendZeroInfty S f) := (rfl)

/-- Inverse of `lp.DiscreteMean.subtypeEquiv` via pushforward along `Subtype.val`. -/
@[simp, grind =] theorem subtypeEquiv_symm_coe (S : Set X) (n : DiscreteMean S) :
    ((subtypeEquiv S).symm n : DiscreteMean X) = n.map Subtype.val := (rfl)

/-- Evaluating `subtypeEquiv S m` on the restriction of `f : ℓ^∞(X, ℝ)` to `S` equals `m.1 f`. -/
@[simp, grind =] theorem subtypeEquiv_apply_compRightInfty (S : Set X)
    (m : {m : DiscreteMean X // m.setMeasure S = 1}) (f : ℓ^∞(X, ℝ)) :
    subtypeEquiv S m (lp.compRightInfty Subtype.val f) = m.val f := by
  have h := DFunLike.congr_fun (congrArg Subtype.val ((subtypeEquiv S).symm_apply_apply m)) f
  simpa only [subtypeEquiv_symm_coe, map_apply] using h

/-- Subset measure on `S` under `subtypeEquiv S m` agrees with `m.1.setMeasure` of the image. -/
@[simp, grind =] theorem setMeasure_subtypeEquiv (S : Set X)
    (m : {m : DiscreteMean X // m.setMeasure S = 1}) (B : Set S) :
    (subtypeEquiv S m).setMeasure B = m.val.setMeasure (Subtype.val '' B) := by
  rw [setMeasure_def, subtypeEquiv_apply, extendZeroInfty_indicatorInfty, ← setMeasure_def]

/-- Subset measure of `Subtype.val ⁻¹' A` under `subtypeEquiv S m` equals `m.1.setMeasure A`. -/
@[grind =] theorem setMeasure_preimage_subtypeEquiv (S : Set X)
    (m : {m : DiscreteMean X // m.setMeasure S = 1}) (A : Set X) :
    (subtypeEquiv S m).setMeasure (Subtype.val ⁻¹' A) = m.val.setMeasure A := by
  rw [setMeasure_def, ← compRightInfty_indicatorInfty, subtypeEquiv_apply_compRightInfty,
    ← setMeasure_def]

end MapAndSubset

/-! ### 5. Weak-`*` topology, Banach–Alaoglu compactness, and cluster-point invariance -/

section WeakStar

variable {X : Type u} {Y : Type v}

/-- Embedding of a discrete mean into the weak-`*` dual `WeakDual ℝ ℓ^∞(X, ℝ)`. -/
def toWeakDual (m : DiscreteMean X) : WeakDual ℝ ℓ^∞(X, ℝ) :=
  StrongDual.toWeakDual m.toContinuousLinearMap

/-- Definitional unfolding of `lp.DiscreteMean.toWeakDual`. -/
theorem toWeakDual_def (m : DiscreteMean X) :
    m.toWeakDual = StrongDual.toWeakDual m.toContinuousLinearMap := (rfl)

/-- Pointwise evaluation of `m.toWeakDual` agrees with `m`. -/
@[simp, grind =] theorem toWeakDual_apply (m : DiscreteMean X) (f : ℓ^∞(X, ℝ)) :
    m.toWeakDual f = m f := by
  simp [toWeakDual_def, StrongDual.toWeakDual_apply]

/-- Mapping `m.toWeakDual` back to the strong dual recovers `m.toContinuousLinearMap`. -/
@[simp, grind =] theorem toStrongDual_toWeakDual (m : DiscreteMean X) :
    WeakDual.toStrongDual m.toWeakDual = m.toContinuousLinearMap :=
  StrongDual.toStrongDual_toWeakDual _

/-- `lp.DiscreteMean.toWeakDual` is injective. -/
theorem toWeakDual_injective : Injective (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) :=
  StrongDual.toWeakDual.injective.comp toContinuousLinearMap_injective

/-- Characterization of the weak-`*` functionals arising from discrete means. -/
theorem mem_range_toWeakDual_iff {φ : WeakDual ℝ ℓ^∞(X, ℝ)} :
    φ ∈ Set.range (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) ↔
      (∀ f, 0 ≤ f → 0 ≤ φ f) ∧ φ 1 = 1 := by
  have h : φ ∈ Set.range (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) ↔
      WeakDual.toStrongDual φ ∈
        Set.range (toContinuousLinearMap : DiscreteMean X → ℓ^∞(X, ℝ) →L[ℝ] ℝ) := by
    refine exists_congr fun m ↦ ?_
    rw [← toStrongDual_toWeakDual, WeakDual.toStrongDual_inj]
  rw [h, mem_range_toContinuousLinearMap_iff]
  simp [WeakDual.toStrongDual_apply]

/-- Every discrete mean lies in the closed unit ball of the dual of `ℓ^∞(X, ℝ)`. -/
theorem range_toWeakDual_subset_closedBall :
    Set.range (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  rintro _ ⟨m, rfl⟩
  simp

/-- The image of `lp.DiscreteMean X` in `WeakDual ℝ ℓ^∞(X, ℝ)` is weak-`*` closed. -/
theorem isClosed_range_toWeakDual :
    IsClosed (Set.range (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ))) := by
  have h : Set.range (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) =
      (⋂ (f : ℓ^∞(X, ℝ)) (_ : 0 ≤ f), {φ | 0 ≤ φ f}) ∩ {φ | φ 1 = 1} := by
    ext φ
    rw [mem_range_toWeakDual_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (WeakDual.continuous_eval (𝕜 := ℝ) continuous_id f)).inter
      (isClosed_eq (WeakDual.continuous_eval (𝕜 := ℝ) continuous_id (1 : ℓ^∞(X, ℝ)))
        continuous_const)

/-- The image of `lp.DiscreteMean X` in `WeakDual ℝ ℓ^∞(X, ℝ)` is weak-`*` compact by the
Banach–Alaoglu theorem. -/
theorem isCompact_range_toWeakDual :
    IsCompact (Set.range (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ))) :=
  (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset isClosed_range_toWeakDual
    range_toWeakDual_subset_closedBall

/-- Weak-`*` topology on `lp.DiscreteMean X`, induced from `WeakDual ℝ ℓ^∞(X, ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace (DiscreteMean X) :=
  .induced toWeakDual inferInstance

/-- `lp.DiscreteMean.toWeakDual` is a topological embedding. -/
theorem isEmbedding_toWeakDual :
    IsEmbedding (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) :=
  ⟨⟨rfl⟩, toWeakDual_injective⟩

/-- Continuity of `lp.DiscreteMean.toWeakDual`. -/
@[fun_prop] theorem continuous_toWeakDual :
    Continuous (toWeakDual : DiscreteMean X → WeakDual ℝ ℓ^∞(X, ℝ)) :=
  isEmbedding_toWeakDual.continuous

/-- Evaluation of discrete means at any fixed `f : ℓ^∞(X, ℝ)` is weak-`*` continuous. -/
instance instContinuousEvalConst : ContinuousEvalConst (DiscreteMean X) ℓ^∞(X, ℝ) ℝ where
  continuous_eval_const f := by
    simpa only [toWeakDual_apply] using WeakDual.continuous_eval continuous_toWeakDual f

/-- The space of discrete means is Hausdorff. -/
instance instT2Space : T2Space (DiscreteMean X) :=
  isEmbedding_toWeakDual.t2Space

/-- The space of discrete means is weak-`*` compact (for both empty and nonempty `X`). -/
instance instCompactSpace : CompactSpace (DiscreteMean X) :=
  isCompact_univ_iff.1 <| isEmbedding_toWeakDual.isCompact_iff.2 <| by
    simpa [Set.image_univ] using isCompact_range_toWeakDual

/-- Weak-`*` convergence of discrete means is equivalent to pointwise convergence on
`ℓ^∞(X, ℝ)`. -/
theorem tendsto_iff_forall_apply_tendsto {α : Type*} {l : Filter α} {ms : α → DiscreteMean X}
    {m : DiscreteMean X} :
    Tendsto ms l (𝓝 m) ↔ ∀ f : ℓ^∞(X, ℝ), Tendsto (fun a ↦ ms a f) l (𝓝 (m f)) := by
  rw [isEmbedding_toWeakDual.isInducing.tendsto_nhds_iff,
    WeakDual.tendsto_iff_forall_eval_tendsto]
  exact forall_congr' fun f ↦ by simp only [← toWeakDual_apply]; rfl

/-- Pushforward `lp.DiscreteMean.map g` along any map `g : X → Y` is weak-`*` continuous. -/
@[fun_prop] theorem continuous_map (g : X → Y) : Continuous (DiscreteMean.map g) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_iff_forall_apply_tendsto.2 fun f ↦
      (continuous_eval_const (lp.compRightInfty g f)).continuousAt

/-- Any weak-`*` cluster point `m` of a family `ms` satisfying `(ms a).map (g i) f - (ms a).map
(h i) f → 0` along `l` satisfies `m.map (g i) = m.map (h i)` for all `i`. -/
theorem map_eq_of_mapClusterPt {α ι : Type*} {Z : ι → Type*} {l : Filter α}
    {ms : α → DiscreteMean X} {m : DiscreteMean X} {g h : ∀ i, X → Z i}
    (hm : MapClusterPt m l ms)
    (htend : ∀ (i : ι) (f : ℓ^∞(Z i, ℝ)),
      Tendsto (fun a ↦ (ms a).map (g i) f - (ms a).map (h i) f) l (𝓝 0)) :
    ∀ i : ι, m.map (g i) = m.map (h i) := by
  intro i
  ext f
  have hc : Continuous fun n : DiscreteMean X ↦ n.map (g i) f - n.map (h i) f :=
    ((continuous_eval_const f).comp (continuous_map (g i))).sub
      ((continuous_eval_const f).comp (continuous_map (h i)))
  have hcl := MapClusterPt.continuousAt_comp hc.continuousAt hm
  exact sub_eq_zero.1 (eq_of_nhds_neBot (ClusterPt.mono hcl (htend i f)).neBot)

/-- Asymptotic cluster-point invariance theorem: if `[l.NeBot]` and `ms : α → DiscreteMean X`
satisfies `(ms a).map (g i) f - (ms a).map (h i) f → 0` along `l` for all `i` and `f`, then `ms`
admits a weak-`*` cluster point `m` satisfying `m.map (g i) = m.map (h i)` for all `i`. -/
theorem exists_mapClusterPt_map_eq {α ι : Type*} {Z : ι → Type*} {l : Filter α} [l.NeBot]
    {ms : α → DiscreteMean X} {g h : ∀ i, X → Z i}
    (htend : ∀ (i : ι) (f : ℓ^∞(Z i, ℝ)),
      Tendsto (fun a ↦ (ms a).map (g i) f - (ms a).map (h i) f) l (𝓝 0)) :
    ∃ m : DiscreteMean X, MapClusterPt m l ms ∧ ∀ i : ι, m.map (g i) = m.map (h i) := by
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_mapClusterPt (f := l) (u := ms) (by simp)
  exact ⟨m, hm, map_eq_of_mapClusterPt hm htend⟩

end WeakStar

/-! ### 6. Diffuse discrete means -/

section Diffuse

variable {X : Type u} {Y : Type v}

/-- A discrete mean `m` on `X` is **diffuse** if `m.setMeasure E = 0` for every finite subset
`E : Finset X`. -/
def IsDiffuse (m : DiscreteMean X) : Prop :=
  ∀ E : Finset X, m.setMeasure (E : Set X) = 0

/-- Definitional unfolding of `lp.DiscreteMean.IsDiffuse`. -/
theorem isDiffuse_def (m : DiscreteMean X) :
    m.IsDiffuse = ∀ E : Finset X, m.setMeasure (E : Set X) = 0 := (rfl)

/-- Logical characterization of `lp.DiscreteMean.IsDiffuse`. -/
@[simp, grind =] theorem isDiffuse_iff (m : DiscreteMean X) :
    m.IsDiffuse ↔ ∀ E : Finset X, m.setMeasure (E : Set X) = 0 := Iff.rfl

/-- A diffuse mean assigns measure `0` to every finite `Set X`. -/
theorem IsDiffuse.setMeasure_of_finite {m : DiscreteMean X} (hm : m.IsDiffuse) {A : Set X}
    (hA : A.Finite) : m.setMeasure A = 0 := by
  simpa using hm hA.toFinset

/-- A diffuse mean assigns measure `0` to every singleton `{x}`. -/
theorem IsDiffuse.setMeasure_singleton {m : DiscreteMean X} (hm : m.IsDiffuse) (x : X) :
    m.setMeasure {x} = 0 :=
  hm.setMeasure_of_finite (Set.finite_singleton x)

/-- A discrete mean is diffuse if and only if every singleton has measure `0`. -/
theorem isDiffuse_iff_forall_singleton {m : DiscreteMean X} :
    m.IsDiffuse ↔ ∀ x : X, m.setMeasure {x} = 0 := by
  refine ⟨fun hm x ↦ hm.setMeasure_singleton x, fun h E ↦ ?_⟩
  rw [m.setMeasure_finset_eq_sum_singleton]
  simp [h]

/-- The set of diffuse discrete means on `X` is weak-`*` closed. -/
theorem isClosed_setOf_isDiffuse : IsClosed {m : DiscreteMean X | m.IsDiffuse} := by
  have h : {m : DiscreteMean X | m.IsDiffuse} =
      ⋂ E : Finset X, {m : DiscreteMean X | m (indicatorInfty (E : Set X)) = 0} := by
    ext m
    simp [isDiffuse_iff, setMeasure_def]
  rw [h]
  exact isClosed_iInter fun E ↦
    isClosed_eq (continuous_eval_const (F := DiscreteMean X) (indicatorInfty (E : Set X)))
      continuous_const

/-- The set of diffuse discrete means on `X` is weak-`*` compact. -/
theorem isCompact_setOf_isDiffuse : IsCompact {m : DiscreteMean X | m.IsDiffuse} :=
  isClosed_setOf_isDiffuse.isCompact

/-- Pushforward of a diffuse mean along a map with finite singleton preimages is diffuse. -/
theorem IsDiffuse.map_of_finite_preimage {m : DiscreteMean X} (hm : m.IsDiffuse) {g : X → Y}
    (hg : ∀ y : Y, (g ⁻¹' {y}).Finite) : (m.map g).IsDiffuse :=
  isDiffuse_iff_forall_singleton.2 fun y ↦ by
    rw [setMeasure_map]
    exact hm.setMeasure_of_finite (hg y)

/-- No Dirac evaluation mean `eval x` is diffuse. -/
theorem not_isDiffuse_eval (x : X) : ¬ (eval x).IsDiffuse := by
  intro h
  have h0 := h.setMeasure_singleton x
  simp at h0

end Diffuse

/-! ### 7. Canonical identification with `TauCeti.Mean` on discrete groups -/

section DiscreteGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Convert a topological mean `m : TauCeti.Mean G` on a discrete group `G` into the canonical
discrete mean `lp.DiscreteMean G` on `ℓ^∞(G, ℝ)`. -/
def ofTauCetiMean (m : TauCeti.Mean G) : DiscreteMean G :=
  mk₀
    ((TauCeti.Mean.boundedContinuousFunctionEquiv G m).val.toLinearMap.comp
      (AlgEquiv.lpBCF G ℝ).toLinearMap)
    (fun f hf ↦ map_nonneg (TauCeti.Mean.boundedContinuousFunctionEquiv G m).val
      fun x ↦ by simpa [coe_algEquiv_lpBCF] using lp.nonneg_def.1 hf x)
    (by
      have h1 : (AlgEquiv.lpBCF G ℝ) (1 : ℓ^∞(G, ℝ)) = (1 : G →ᵇ ℝ) := by ext x; simp
      change (TauCeti.Mean.boundedContinuousFunctionEquiv G m).val (AlgEquiv.lpBCF G ℝ 1) = 1
      rw [h1]
      exact (TauCeti.Mean.boundedContinuousFunctionEquiv G m).property)

/-- Convert a discrete mean `μ : lp.DiscreteMean G` on a discrete group `G` into a topological
mean `TauCeti.Mean G` on `TauCeti.UCB G`. -/
def toTauCetiMean (μ : DiscreteMean G) : TauCeti.Mean G :=
  (TauCeti.Mean.boundedContinuousFunctionEquiv G).symm
    ⟨{ toLinearMap := μ.toPositiveLinearMap.toLinearMap.comp (AlgEquiv.lpBCF G ℝ).symm.toLinearMap
       monotone' := fun _ _ hfg ↦ OrderHomClass.mono μ (lp.le_def.2 fun x ↦ by
         simpa [coe_algEquiv_lpBCF_symm] using hfg x) },
     by
       have h1 : (AlgEquiv.lpBCF G ℝ).symm (1 : G →ᵇ ℝ) = (1 : ℓ^∞(G, ℝ)) := by ext x; simp
       change μ ((AlgEquiv.lpBCF G ℝ).symm 1) = 1
       rw [h1, μ.map_one]⟩

/-- Evaluation formula for `lp.DiscreteMean.ofTauCetiMean`. -/
@[simp, grind =]
theorem ofTauCetiMean_apply (m : TauCeti.Mean G) (f : ℓ^∞(G, ℝ)) :
    ofTauCetiMean m f =
      m ((TauCeti.UCB.discreteAlgEquiv G).symm
        (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x ↦ f x) ‖f‖
          fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f x)) := by
  change (TauCeti.Mean.boundedContinuousFunctionEquiv G m).val ((AlgEquiv.lpBCF G ℝ) f) = _
  rw [TauCeti.Mean.boundedContinuousFunctionEquiv_apply]
  congr 2

/-- Evaluation formula for `lp.DiscreteMean.toTauCetiMean`. -/
@[simp, grind =]
theorem toTauCetiMean_apply (μ : DiscreteMean G) (f : TauCeti.UCB G) :
    toTauCetiMean μ f =
      μ (lp.ofForallNormLe (fun x ↦ (f : G →ᵇ ℝ) x) ‖(f : G →ᵇ ℝ)‖
        (BoundedContinuousFunction.norm_coe_le_norm _)) := by
  rw [toTauCetiMean, TauCeti.Mean.boundedContinuousFunctionEquiv_symm_apply]
  change μ ((AlgEquiv.lpBCF G ℝ).symm (f : G →ᵇ ℝ)) = _
  congr 1
  ext x
  simp [coe_algEquiv_lpBCF_symm]

variable (G) in
/-- Canonical equivalence between `TauCeti.Mean G` and `lp.DiscreteMean G` on any discrete group
`G`. -/
def tauCetiMeanEquiv : TauCeti.Mean G ≃ DiscreteMean G where
  toFun := ofTauCetiMean
  invFun := toTauCetiMean
  left_inv m := by
    ext f
    rw [toTauCetiMean_apply, ofTauCetiMean_apply]
    have hcoe : BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun x ↦ (lp.ofForallNormLe (fun x ↦ (f : G →ᵇ ℝ) x) ‖(f : G →ᵇ ℝ)‖
            (BoundedContinuousFunction.norm_coe_le_norm _)) x)
          ‖lp.ofForallNormLe (fun x ↦ (f : G →ᵇ ℝ) x) ‖(f : G →ᵇ ℝ)‖
            (BoundedContinuousFunction.norm_coe_le_norm _)‖
          (fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ x) =
        TauCeti.UCB.discreteAlgEquiv G f := by
      ext x
      simp [TauCeti.UCB.discreteAlgEquiv_apply]
    rw [hcoe, (TauCeti.UCB.discreteAlgEquiv G).symm_apply_apply]
  right_inv μ := by
    ext f
    rw [ofTauCetiMean_apply, toTauCetiMean_apply]
    congr 1
    ext x
    simp [TauCeti.UCB.coe_discreteAlgEquiv_symm]

/-- Forward evaluation of `lp.DiscreteMean.tauCetiMeanEquiv`. -/
@[simp]
theorem tauCetiMeanEquiv_apply (m : TauCeti.Mean G) :
    tauCetiMeanEquiv G m = ofTauCetiMean m := (rfl)

/-- Backward evaluation of `lp.DiscreteMean.tauCetiMeanEquiv`. -/
@[simp]
theorem tauCetiMeanEquiv_symm_apply (μ : DiscreteMean G) :
    (tauCetiMeanEquiv G).symm μ = toTauCetiMean μ := (rfl)

variable (G) in
/-- Canonical equivalence between `lp.DiscreteMean G` and finitely additive probability contents
`{ν : MeasureTheory.AddContent ℝ≥0∞ Set.univ // ν Set.univ = 1}` via
`TauCeti.Mean.contentEquiv`. -/
def probContentEquiv :
    DiscreteMean G ≃
      {ν : MeasureTheory.AddContent ℝ≥0∞ (Set.univ : Set (Set G)) // ν Set.univ = 1} :=
  (tauCetiMeanEquiv G).symm.trans (TauCeti.Mean.contentEquiv G)

/-- Forward evaluation of `lp.DiscreteMean.probContentEquiv`. -/
@[simp]
theorem probContentEquiv_apply (μ : DiscreteMean G) :
    (probContentEquiv G μ : MeasureTheory.AddContent ℝ≥0∞ (Set.univ : Set (Set G))) =
      (toTauCetiMean μ).toContent :=
  TauCeti.Mean.coe_contentEquiv_apply (toTauCetiMean μ)

/-- Backward evaluation of `lp.DiscreteMean.probContentEquiv`. -/
@[simp]
theorem probContentEquiv_symm_apply
    (ν : {ν : MeasureTheory.AddContent ℝ≥0∞ (Set.univ : Set (Set G)) // ν Set.univ = 1}) :
    (probContentEquiv G).symm ν = ofTauCetiMean ((TauCeti.Mean.contentEquiv G).symm ν) := (rfl)

/-- Converting a Dirac evaluation `TauCeti.Mean.eval G x` yields `lp.DiscreteMean.eval x`. -/
@[simp, grind =]
theorem ofTauCetiMean_eval (x : G) :
    ofTauCetiMean (TauCeti.Mean.eval G x) = eval x := by
  ext f
  rw [ofTauCetiMean_apply, TauCeti.Mean.eval_apply, TauCeti.UCB.coe_discreteAlgEquiv_symm,
    eval_apply]
  rfl

/-- Converting a Dirac evaluation `lp.DiscreteMean.eval x` yields `TauCeti.Mean.eval G x`. -/
@[simp, grind =]
theorem toTauCetiMean_eval (x : G) :
    toTauCetiMean (eval x) = TauCeti.Mean.eval G x := by
  ext f
  rw [toTauCetiMean_apply, eval_apply, lp.ofForallNormLe_apply, TauCeti.Mean.eval_apply]

/-- The finitely additive probability `setMeasure` of `ofTauCetiMean m` agrees with
`(m.toContent A).toReal` on every subset `A ⊆ G`. -/
theorem setMeasure_ofTauCetiMean_eq_toReal_toContent (m : TauCeti.Mean G) (A : Set G) :
    (ofTauCetiMean m).setMeasure A = (m.toContent A).toReal := by
  rw [setMeasure_def, ofTauCetiMean_apply, TauCeti.Mean.toReal_toContent]
  congr 2
  ext x
  simp [indicatorInfty_apply, BoundedContinuousFunction.indicator_apply]

/-- Evaluating the probability content associated to a discrete mean `μ` via `probContentEquiv`
recovers `μ.setMeasure` on every subset `A ⊆ G`. -/
theorem toReal_probContentEquiv_apply (μ : DiscreteMean G) (A : Set G) :
    ((probContentEquiv G μ).val A).toReal = μ.setMeasure A := by
  rw [probContentEquiv_apply, ← setMeasure_ofTauCetiMean_eq_toReal_toContent]
  have h : ofTauCetiMean (toTauCetiMean μ) = μ := (tauCetiMeanEquiv G).apply_symm_apply μ
  rw [h]

/-- A `TauCeti.Mean G` on a discrete group `G` is left-invariant if and only if
`ofTauCetiMean m` is invariant under pushforward along left multiplication `(g * ·)`. -/
theorem isLeftInvariant_tauCetiMean_iff_forall_map_mul (m : TauCeti.Mean G) :
    m.IsLeftInvariant ↔ ∀ g : G, (ofTauCetiMean m).map (g * ·) = ofTauCetiMean m := by
  rw [TauCeti.Mean.isLeftInvariant_iff_boundedContinuousFunction]
  constructor
  · intro hm g
    ext f
    rw [map_apply, ofTauCetiMean_apply, ofTauCetiMean_apply]
    have hcomp : BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun x ↦ (lp.compRightInfty (g * ·) f) x) ‖lp.compRightInfty (g * ·) f‖
          (fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ x) =
        (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x ↦ f x) ‖f‖
          fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f x).compContinuous
            (ContinuousMap.mulLeft g⁻¹⁻¹) := by
      ext x
      simp
    have hmg := hm g⁻¹ (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x ↦ f x) ‖f‖
      fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
    simpa only [TauCeti.Mean.boundedContinuousFunctionEquiv_apply, hcomp] using hmg
  · intro hm g f
    let F : ℓ^∞(G, ℝ) := lp.ofForallNormLe (fun x ↦ f x) ‖f‖ fun x ↦ f.norm_coe_le_norm x
    have hmg := congrArg (fun μ : DiscreteMean G ↦ μ F) (hm g⁻¹)
    rw [map_apply, ofTauCetiMean_apply, ofTauCetiMean_apply] at hmg
    have h1 : BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun x ↦ (lp.compRightInfty (g⁻¹ * ·) F) x) ‖lp.compRightInfty (g⁻¹ * ·) F‖
          (fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ x) =
        f.compContinuous (ContinuousMap.mulLeft g⁻¹) := by
      ext x
      simp [F]
    have h2 : BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x ↦ F x) ‖F‖
        (fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero F x) = f := by
      ext x
      simp [F]
    rw [h1, h2] at hmg
    simpa only [TauCeti.Mean.boundedContinuousFunctionEquiv_apply] using hmg

/-- A discrete group `G` is `TauCeti.Amenable G` if and only if it admits a discrete mean
`μ : lp.DiscreteMean G` invariant under pushforward along left multiplication `(g * ·)`. -/
theorem tauCetiAmenable_iff_exists_forall_map_mul :
    TauCeti.Amenable G ↔ ∃ μ : DiscreteMean G, ∀ g : G, μ.map (g * ·) = μ := by
  rw [TauCeti.amenable_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨ofTauCetiMean m,
      (isLeftInvariant_tauCetiMean_iff_forall_map_mul m).mp hm⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨toTauCetiMean μ, ?_⟩⟩
  rw [isLeftInvariant_tauCetiMean_iff_forall_map_mul]
  have h : ofTauCetiMean (toTauCetiMean μ) = μ := (tauCetiMeanEquiv G).apply_symm_apply μ
  rwa [h]

end DiscreteGroup

end DiscreteMean

end lp
