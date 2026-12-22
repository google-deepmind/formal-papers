/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Conjugate Skew Gain Graphs: Switching, Walk Gains, and Balance

This module develops the foundational theory of conjugate skew gain functions on arbitrary simple
graphs `G : SimpleGraph V`. A conjugate skew gain is a dart function `φ : G.Dart → ℂ` taking
nonzero complex values and satisfying the Hermitian reversal symmetry `φ d.symm = star (φ d)`.
We establish the basic operations on gains (modulus gain `SimpleGraph.conjSkewAbs`, unit-phase
normalization `SimpleGraph.conjSkewUnit`, trivial gain `SimpleGraph.conjSkewOne`, homomorphism
pullback `SimpleGraph.conjSkewPullback`, and circle-valued vertex switching
`SimpleGraph.conjSkewSwitch`), walk gains (`SimpleGraph.walkGain`) and their reversal and
switching-invariance laws, equivalent characterizations of balance
(`SimpleGraph.IsConjSkewBalanced`) across cycles, arguments, unit phases, and arbitrary closed
walks, the full switching-equivalence characterization of balance without connectedness or
finiteness assumptions, and concrete witnesses on `K₂` and `K₃`.

## Main declarations

* `SimpleGraph.IsConjSkewGain`, `SimpleGraph.isConjSkewGain_def`,
  `SimpleGraph.isConjSkewGain_iff`, and `SimpleGraph.IsConjSkewGain.*` (`ne_zero`, `map_symm`,
  `norm_pos`, `norm_ne_zero`, `norm_symm`, `mul_symm_eq_norm_sq`):
  conjugate skew gain predicate and dart-level API.
* `SimpleGraph.conjSkewAbs`, `SimpleGraph.conjSkewUnit`, `SimpleGraph.conjSkewOne`,
  `SimpleGraph.conjSkewPullback`, `SimpleGraph.conjSkewSwitch`, and
  `SimpleGraph.IsConjSkewSwitchingEquiv`:
  modulus, unit-phase, trivial, pullback, and switching operations on dart functions, together with
  switching equivalence and its `Equivalence` instance.
* `SimpleGraph.walkGain`, `SimpleGraph.walkGain_def`, `SimpleGraph.walkGain_nil`,
  `SimpleGraph.walkGain_cons`, `SimpleGraph.walkGain_toWalk`, `SimpleGraph.walkGain_append`,
  `SimpleGraph.walkGain_concat`, `SimpleGraph.walkGain_copy`, `SimpleGraph.walkGain_map`,
  `SimpleGraph.walkGain_induce`, `SimpleGraph.IsConjSkewGain.walkGain_reverse`,
  `SimpleGraph.IsConjSkewGain.walkGain_ne_zero`, `SimpleGraph.IsConjSkewGain.norm_walkGain`,
  `SimpleGraph.IsConjSkewGain.walkGain_conjSkewAbs`,
  `SimpleGraph.IsConjSkewGain.walkGain_conjSkewUnit`, `SimpleGraph.walkGain_conjSkewSwitch`, and
  `SimpleGraph.walkGain_conjSkewSwitch_closed`:
  walk gains, reversal conjugation, modulus and unit-phase formulas, and switching laws.
* `SimpleGraph.IsConjSkewBalanced`, `SimpleGraph.isConjSkewBalanced_def`,
  `SimpleGraph.isConjSkewBalanced_iff`,
  `SimpleGraph.IsConjSkewGain.isConjSkewBalanced_iff_arg_eq_zero`,
  `SimpleGraph.IsConjSkewGain.isConjSkewBalanced_iff_exists_int_arg`,
  `SimpleGraph.IsConjSkewGain.isConjSkewBalanced_iff_unit_eq_one`,
  `SimpleGraph.IsConjSkewGain.isConjSkewBalanced_iff_forall_closed_walk`,
  `SimpleGraph.IsConjSkewGain.isConjSkewBalanced_conjSkewAbs`,
  `SimpleGraph.isConjSkewBalanced_conjSkewOne`,
  `SimpleGraph.isConjSkewBalanced_conjSkewSwitch_iff`,
  `SimpleGraph.IsConjSkewBalanced.pullback`, `SimpleGraph.IsConjSkewBalanced.induce`,
  `SimpleGraph.IsConjSkewBalanced.of_isAcyclic`, and
  `SimpleGraph.IsConjSkewGain.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs`:
  balance characterizations, functoriality, and equivalence with switching to `conjSkewAbs φ`.
* Concrete witnesses on `completeGraph (Fin 2)` and `completeGraph (Fin 3)`:
  `SimpleGraph.witnessGainFinTwo`, `SimpleGraph.witnessBalancedFinThree`, and
  `SimpleGraph.witnessUnbalancedFinThree`.

## References

* Shahul Hameed K, Ramakrishnan K O, Biju K, *Distance Matrices for Conjugate Skew Gain Graphs*,
  arXiv:2307.05718 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

private lemma circle_star_mul_coe (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]

private lemma circle_coe_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_coe]

private lemma complex_eq_norm_iff_arg_eq_zero {z : ℂ} (hz : z ≠ 0) :
    z = (‖z‖ : ℂ) ↔ z.arg = 0 := by
  have hnormR : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormR
  have hiff := Complex.arg_eq_arg_iff hz hnorm
  rw [Complex.arg_ofReal_of_nonneg (norm_nonneg z), Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self hnorm, one_mul] at hiff
  exact hiff.symm

/-! ### Conjugate Skew Gain Functions -/

section IsConjSkewGain

variable {V : Type*}

/-- A dart function `φ : G.Dart → ℂ` is a *conjugate skew gain* on `G` if every dart takes a
nonzero complex value and reversing a dart conjugates its gain: `φ d.symm = star (φ d)`. -/
def IsConjSkewGain (G : SimpleGraph V) (φ : G.Dart → ℂ) : Prop :=
  (∀ d : G.Dart, φ d ≠ 0) ∧ ∀ d : G.Dart, φ d.symm = star (φ d)

/-- Definitional unfolding of `SimpleGraph.IsConjSkewGain`. -/
theorem isConjSkewGain_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.IsConjSkewGain φ =
      ((∀ d : G.Dart, φ d ≠ 0) ∧ ∀ d : G.Dart, φ d.symm = star (φ d)) :=
  rfl

/-- Characterization of `SimpleGraph.IsConjSkewGain`. -/
@[simp, grind =]
theorem isConjSkewGain_iff {G : SimpleGraph V} {φ : G.Dart → ℂ} :
    G.IsConjSkewGain φ ↔
      (∀ d : G.Dart, φ d ≠ 0) ∧ ∀ d : G.Dart, φ d.symm = star (φ d) :=
  Iff.rfl

namespace IsConjSkewGain

variable {G : SimpleGraph V} {φ : G.Dart → ℂ}

/-- Every dart value of a conjugate skew gain is nonzero. -/
theorem ne_zero (hφ : G.IsConjSkewGain φ) (d : G.Dart) : φ d ≠ 0 :=
  hφ.1 d

/-- Reversing a dart conjugates its conjugate skew gain value. -/
theorem map_symm (hφ : G.IsConjSkewGain φ) (d : G.Dart) : φ d.symm = star (φ d) :=
  hφ.2 d

/-- The norm of every dart value of a conjugate skew gain is strictly positive. -/
theorem norm_pos (hφ : G.IsConjSkewGain φ) (d : G.Dart) : 0 < ‖φ d‖ :=
  norm_pos_iff.mpr (hφ.ne_zero d)

/-- The norm of every dart value of a conjugate skew gain is nonzero. -/
theorem norm_ne_zero (hφ : G.IsConjSkewGain φ) (d : G.Dart) : ‖φ d‖ ≠ 0 :=
  (hφ.norm_pos d).ne'

/-- Reversing a dart preserves the norm of a conjugate skew gain value. -/
theorem norm_symm (hφ : G.IsConjSkewGain φ) (d : G.Dart) : ‖φ d.symm‖ = ‖φ d‖ := by
  rw [hφ.map_symm d, norm_star]

/-- The product of a conjugate skew gain on a dart and its reverse equals the squared norm. -/
theorem mul_symm_eq_norm_sq (hφ : G.IsConjSkewGain φ) (d : G.Dart) :
    φ d * φ d.symm = (‖φ d‖ : ℂ) ^ 2 := by
  rw [hφ.map_symm d]
  exact Complex.mul_conj' (φ d)

end IsConjSkewGain

end IsConjSkewGain

/-! ### Modulus, Unit-Phase, Pullback, and Switching Operations -/

section Operations

variable {V : Type*}

/-- The *modulus gain* associated to `φ : G.Dart → ℂ`, sending each dart `d` to `(‖φ d‖ : ℂ)`. -/
noncomputable def conjSkewAbs {G : SimpleGraph V} (φ : G.Dart → ℂ) : G.Dart → ℂ :=
  fun d ↦ (‖φ d‖ : ℂ)

/-- Definitional unfolding of `SimpleGraph.conjSkewAbs`. -/
theorem conjSkewAbs_def {G : SimpleGraph V} (φ : G.Dart → ℂ) :
    conjSkewAbs φ = fun d ↦ (‖φ d‖ : ℂ) :=
  rfl

/-- Evaluation of `SimpleGraph.conjSkewAbs` on a dart. -/
@[simp, grind =]
theorem conjSkewAbs_apply {G : SimpleGraph V} (φ : G.Dart → ℂ) (d : G.Dart) :
    conjSkewAbs φ d = (‖φ d‖ : ℂ) :=
  rfl

/-- The modulus gain of a conjugate skew gain is a conjugate skew gain. -/
theorem IsConjSkewGain.conjSkewAbs {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) : G.IsConjSkewGain (SimpleGraph.conjSkewAbs φ) :=
  ⟨fun d ↦ Complex.ofReal_ne_zero.mpr (hφ.norm_ne_zero d),
   fun d ↦ by simp [hφ.norm_symm d]⟩

/-- The *unit-phase gain* associated to `φ : G.Dart → ℂ`, normalizing each dart value by its norm:
`φ d / (‖φ d‖ : ℂ)`. -/
noncomputable def conjSkewUnit {G : SimpleGraph V} (φ : G.Dart → ℂ) : G.Dart → ℂ :=
  fun d ↦ φ d / (‖φ d‖ : ℂ)

/-- Definitional unfolding of `SimpleGraph.conjSkewUnit`. -/
theorem conjSkewUnit_def {G : SimpleGraph V} (φ : G.Dart → ℂ) :
    conjSkewUnit φ = fun d ↦ φ d / (‖φ d‖ : ℂ) :=
  rfl

/-- Evaluation of `SimpleGraph.conjSkewUnit` on a dart. -/
@[simp, grind =]
theorem conjSkewUnit_apply {G : SimpleGraph V} (φ : G.Dart → ℂ) (d : G.Dart) :
    conjSkewUnit φ d = φ d / (‖φ d‖ : ℂ) :=
  rfl

/-- The unit-phase gain of a conjugate skew gain is a conjugate skew gain. -/
theorem IsConjSkewGain.conjSkewUnit {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) : G.IsConjSkewGain (SimpleGraph.conjSkewUnit φ) := by
  refine ⟨fun d ↦ div_ne_zero (hφ.ne_zero d) (Complex.ofReal_ne_zero.mpr (hφ.norm_ne_zero d)),
    fun d ↦ ?_⟩
  simp [hφ.map_symm d]

/-- Every dart value of the unit-phase gain of a conjugate skew gain has norm `1`. -/
theorem IsConjSkewGain.norm_conjSkewUnit {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (d : G.Dart) : ‖SimpleGraph.conjSkewUnit φ d‖ = 1 := by
  simp [hφ.norm_ne_zero d]

/-- The trivial conjugate skew gain on `G`, assigning `1` to every dart. -/
def conjSkewOne (G : SimpleGraph V) : G.Dart → ℂ :=
  fun _ ↦ 1

/-- Definitional unfolding of `SimpleGraph.conjSkewOne`. -/
theorem conjSkewOne_def (G : SimpleGraph V) :
    G.conjSkewOne = fun _ ↦ (1 : ℂ) :=
  rfl

/-- Evaluation of `SimpleGraph.conjSkewOne` on a dart. -/
@[simp, grind =]
theorem conjSkewOne_apply (G : SimpleGraph V) (d : G.Dart) :
    G.conjSkewOne d = 1 :=
  rfl

/-- The trivial gain `SimpleGraph.conjSkewOne` is a conjugate skew gain. -/
theorem isConjSkewGain_conjSkewOne (G : SimpleGraph V) :
    G.IsConjSkewGain G.conjSkewOne :=
  ⟨fun _ ↦ one_ne_zero, fun _ ↦ by simp⟩

/-- Pullback of a dart function `φ : H.Dart → ℂ` along a graph homomorphism `f : G →g H`. -/
def conjSkewPullback {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (φ : H.Dart → ℂ) : G.Dart → ℂ :=
  fun d ↦ φ ⟨(f d.fst, f d.snd), f.map_rel d.adj⟩

/-- Definitional unfolding of `SimpleGraph.conjSkewPullback`. -/
theorem conjSkewPullback_def {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (φ : H.Dart → ℂ) :
    conjSkewPullback f φ = fun d ↦ φ ⟨(f d.fst, f d.snd), f.map_rel d.adj⟩ :=
  rfl

/-- Evaluation of `SimpleGraph.conjSkewPullback` on a dart. -/
@[simp, grind =]
theorem conjSkewPullback_apply {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (φ : H.Dart → ℂ) (d : G.Dart) :
    conjSkewPullback f φ d = φ ⟨(f d.fst, f d.snd), f.map_rel d.adj⟩ :=
  rfl

/-- Pulling back a conjugate skew gain along a graph homomorphism yields a conjugate skew gain. -/
theorem IsConjSkewGain.conjSkewPullback {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : H.Dart → ℂ} (hφ : H.IsConjSkewGain φ) (f : G →g H) :
    G.IsConjSkewGain (SimpleGraph.conjSkewPullback f φ) :=
  ⟨fun _ ↦ hφ.ne_zero _, fun d ↦ hφ.map_symm ⟨(f d.fst, f d.snd), f.map_rel d.adj⟩⟩

/-- Vertex-potential switching of a dart function `φ : G.Dart → ℂ` by `ζ : V → Circle`, sending
a dart `d` from `u` to `v` to `star (ζ u : ℂ) * φ d * (ζ v : ℂ)`. -/
def conjSkewSwitch {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ : V → Circle) : G.Dart → ℂ :=
  fun d ↦ star (ζ d.fst : ℂ) * φ d * (ζ d.snd : ℂ)

/-- Definitional unfolding of `SimpleGraph.conjSkewSwitch`. -/
theorem conjSkewSwitch_def {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ : V → Circle) :
    conjSkewSwitch φ ζ = fun d ↦ star (ζ d.fst : ℂ) * φ d * (ζ d.snd : ℂ) :=
  rfl

/-- Evaluation of `SimpleGraph.conjSkewSwitch` on a dart. -/
@[simp, grind =]
theorem conjSkewSwitch_apply {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ : V → Circle) (d : G.Dart) :
    conjSkewSwitch φ ζ d = star (ζ d.fst : ℂ) * φ d * (ζ d.snd : ℂ) :=
  rfl

/-- Switching by the trivial potential `1 : V → Circle` leaves `φ` unchanged. -/
@[simp]
theorem conjSkewSwitch_one {G : SimpleGraph V} (φ : G.Dart → ℂ) :
    conjSkewSwitch φ 1 = φ := by
  ext d
  simp

/-- Successive switchings by `ζ₁` and `ζ₂` compose as switching by `ζ₁ * ζ₂`. -/
@[simp]
theorem conjSkewSwitch_mul {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ₁ ζ₂ : V → Circle) :
    conjSkewSwitch (conjSkewSwitch φ ζ₁) ζ₂ = conjSkewSwitch φ (ζ₁ * ζ₂) := by
  ext d
  simp only [conjSkewSwitch_apply, Pi.mul_apply, Circle.coe_mul, star_mul]
  ring

/-- Switching preserves the conjugate skew gain property. -/
theorem IsConjSkewGain.conjSkewSwitch {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) (ζ : V → Circle) :
    G.IsConjSkewGain (SimpleGraph.conjSkewSwitch φ ζ) := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (Circle.coe_ne_zero _)) (hφ.ne_zero d))
      (Circle.coe_ne_zero _)
  · rcases d with ⟨⟨u, v⟩, h⟩
    have hsymm : (⟨(v, u), h.symm⟩ : G.Dart) = (⟨(u, v), h⟩ : G.Dart).symm := rfl
    simp only [conjSkewSwitch_apply]
    change star (ζ v : ℂ) * φ ⟨(v, u), h.symm⟩ * (ζ u : ℂ) =
      star (star (ζ u : ℂ) * φ ⟨(u, v), h⟩ * (ζ v : ℂ))
    rw [hsymm, hφ.map_symm ⟨(u, v), h⟩]
    simp only [star_mul, star_star]
    ring

/-- Switching preserves the norm of every dart value. -/
theorem norm_conjSkewSwitch {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ : V → Circle) (d : G.Dart) :
    ‖conjSkewSwitch φ ζ d‖ = ‖φ d‖ := by
  simp

/-- Two dart functions `φ, ψ : G.Dart → ℂ` are *switching-equivalent* on `G` if `ψ` is obtained
from `φ` by switching with some vertex potential `ζ : V → Circle`. -/
def IsConjSkewSwitchingEquiv (G : SimpleGraph V) (φ ψ : G.Dart → ℂ) : Prop :=
  ∃ ζ : V → Circle, ψ = conjSkewSwitch φ ζ

/-- Definitional unfolding of `SimpleGraph.IsConjSkewSwitchingEquiv`. -/
theorem isConjSkewSwitchingEquiv_def (G : SimpleGraph V) (φ ψ : G.Dart → ℂ) :
    G.IsConjSkewSwitchingEquiv φ ψ = ∃ ζ : V → Circle, ψ = conjSkewSwitch φ ζ :=
  rfl

/-- Characterization of `SimpleGraph.IsConjSkewSwitchingEquiv`. -/
theorem isConjSkewSwitchingEquiv_iff {G : SimpleGraph V} {φ ψ : G.Dart → ℂ} :
    G.IsConjSkewSwitchingEquiv φ ψ ↔ ∃ ζ : V → Circle, ψ = conjSkewSwitch φ ζ :=
  Iff.rfl

namespace IsConjSkewSwitchingEquiv

variable {G : SimpleGraph V}

/-- Switching equivalence is reflexive. -/
@[refl]
theorem refl (φ : G.Dart → ℂ) : G.IsConjSkewSwitchingEquiv φ φ :=
  ⟨1, (conjSkewSwitch_one φ).symm⟩

/-- Switching equivalence is symmetric. -/
@[symm]
theorem symm {φ ψ : G.Dart → ℂ} (h : G.IsConjSkewSwitchingEquiv φ ψ) :
    G.IsConjSkewSwitchingEquiv ψ φ := by
  obtain ⟨ζ, rfl⟩ := h
  refine ⟨ζ⁻¹, ?_⟩
  rw [conjSkewSwitch_mul, mul_inv_cancel, conjSkewSwitch_one]

/-- Switching equivalence is transitive. -/
@[trans]
theorem trans {φ ψ χ : G.Dart → ℂ}
    (h₁ : G.IsConjSkewSwitchingEquiv φ ψ) (h₂ : G.IsConjSkewSwitchingEquiv ψ χ) :
    G.IsConjSkewSwitchingEquiv φ χ := by
  obtain ⟨ζ₁, rfl⟩ := h₁
  obtain ⟨ζ₂, rfl⟩ := h₂
  exact ⟨ζ₁ * ζ₂, conjSkewSwitch_mul φ ζ₁ ζ₂⟩

/-- Switching equivalence preserves the conjugate skew gain property. -/
theorem isConjSkewGain {φ ψ : G.Dart → ℂ}
    (h : G.IsConjSkewSwitchingEquiv φ ψ) (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewGain ψ := by
  obtain ⟨ζ, rfl⟩ := h
  exact hφ.conjSkewSwitch ζ

end IsConjSkewSwitchingEquiv

/-- Switching equivalence is an equivalence relation on `G.Dart → ℂ`. -/
theorem isConjSkewSwitchingEquiv_equivalence (G : SimpleGraph V) :
    Equivalence G.IsConjSkewSwitchingEquiv :=
  ⟨IsConjSkewSwitchingEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end Operations

/-! ### Walk Gains -/

section WalkGain

variable {V : Type*}

/-- The *walk gain* of a walk `p : G.Walk u v` under a dart function `φ : G.Dart → ℂ`, defined as
the product of `φ` over the darts traversed by `p`. -/
def walkGain {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V} (p : G.Walk u v) : ℂ :=
  (p.darts.map φ).prod

/-- Definitional unfolding of `SimpleGraph.walkGain`. -/
theorem walkGain_def {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V} (p : G.Walk u v) :
    walkGain φ p = (p.darts.map φ).prod :=
  rfl

/-- The walk gain of the trivial walk `Walk.nil` is `1`. -/
@[simp, grind =]
theorem walkGain_nil {G : SimpleGraph V} (φ : G.Dart → ℂ) (u : V) :
    walkGain φ (Walk.nil : G.Walk u u) = 1 :=
  rfl

/-- The walk gain of `Walk.cons h p` multiplies the head dart gain by `walkGain φ p`. -/
@[simp, grind =]
theorem walkGain_cons {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkGain φ (Walk.cons h p) = φ ⟨(u, v), h⟩ * walkGain φ p :=
  rfl

/-- The walk gain of a single-edge walk `h.toWalk` equals `φ ⟨(u, v), h⟩`. -/
theorem walkGain_toWalk {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v : V} (h : G.Adj u v) :
    walkGain φ h.toWalk = φ ⟨(u, v), h⟩ :=
  mul_one _

/-- Walk gain is multiplicative under walk concatenation `Walk.append`. -/
@[simp]
theorem walkGain_append {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkGain φ (p.append q) = walkGain φ p * walkGain φ q := by
  simp [walkGain]

/-- Walk gain of `Walk.concat p h` multiplies `walkGain φ p` by `φ ⟨(v, w), h⟩`. -/
@[simp]
theorem walkGain_concat {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    walkGain φ (p.concat h) = walkGain φ p * φ ⟨(v, w), h⟩ := by
  rw [Walk.concat_eq_append, walkGain_append, walkGain_cons, walkGain_nil, mul_one]

/-- Copying endpoints of a walk preserves its walk gain. -/
@[simp]
theorem walkGain_copy {G : SimpleGraph V} (φ : G.Dart → ℂ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkGain φ (p.copy hu hv) = walkGain φ p := by
  subst_vars
  rfl

/-- Walk gain of a mapped walk `p.map f` equals `walkGain (conjSkewPullback f φ) p`. -/
@[simp]
theorem walkGain_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (φ : H.Dart → ℂ) {u v : V} (p : G.Walk u v) :
    walkGain φ (p.map f) = walkGain (conjSkewPullback f φ) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

/-- Restricting a walk contained in `s : Set V` to `G.induce s` preserves walk gains under the
pulled-back gain function. -/
@[simp]
theorem walkGain_induce {G : SimpleGraph V} (s : Set V) (φ : G.Dart → ℂ) {u v : V}
    (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s) :
    walkGain (conjSkewPullback (Embedding.induce s).toHom φ) (w.induce s hw) = walkGain φ w := by
  rw [← walkGain_map, Walk.map_induce]
  rfl

namespace IsConjSkewGain

variable {G : SimpleGraph V} {φ : G.Dart → ℂ}

/-- Reversing a walk conjugates its walk gain under a conjugate skew gain. -/
theorem walkGain_reverse (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    walkGain φ p.reverse = star (walkGain φ p) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hsymm : (⟨(_, _), h.symm⟩ : G.Dart) = (⟨(_, _), h⟩ : G.Dart).symm := rfl
    calc
      walkGain φ (Walk.cons h p).reverse
        = walkGain φ p.reverse * φ ⟨(_, _), h.symm⟩ := by
            rw [Walk.reverse_cons, walkGain_append, walkGain_toWalk]
      _ = star (walkGain φ p) * star (φ ⟨(_, _), h⟩) := by rw [ih, hsymm, hφ.map_symm]
      _ = star (walkGain φ (Walk.cons h p)) := by rw [walkGain_cons, star_mul, mul_comm]

/-- The walk gain of any walk under a conjugate skew gain is nonzero. -/
theorem walkGain_ne_zero (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    walkGain φ p ≠ 0 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkGain_cons]
    exact mul_ne_zero (hφ.ne_zero _) ih

/-- The norm of a walk gain equals the product of the norms of its dart gains. -/
theorem norm_walkGain (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    ‖walkGain φ p‖ = (p.darts.map fun d ↦ ‖φ d‖).prod := by
  have hsq : ((‖walkGain φ p‖ : ℝ) : ℂ) ^ 2 =
      (((p.darts.map fun d ↦ ‖φ d‖).prod : ℝ) : ℂ) ^ 2 := by
    calc
      ((‖walkGain φ p‖ : ℝ) : ℂ) ^ 2
        = walkGain φ p * star (walkGain φ p) := (Complex.mul_conj' (walkGain φ p)).symm
      _ = walkGain φ p * walkGain φ p.reverse := by rw [hφ.walkGain_reverse p]
      _ = (((p.darts.map fun d ↦ ‖φ d‖).prod : ℝ) : ℂ) ^ 2 := by
            induction p with
            | nil => simp
            | @cons a b c h q ih =>
              let d : G.Dart := ⟨(a, b), h⟩
              rw [walkGain_cons, Walk.reverse_cons, walkGain_append, walkGain_toWalk,
                Walk.darts_cons, List.map_cons, List.prod_cons, Complex.ofReal_mul, mul_pow]
              calc
                (φ d * walkGain φ q) * (walkGain φ q.reverse * φ d.symm)
                  = (φ d * φ d.symm) * (walkGain φ q * walkGain φ q.reverse) := by ring
                _ = (‖φ d‖ : ℂ) ^ 2 * ((q.darts.map fun e ↦ ‖φ e‖).prod : ℂ) ^ 2 := by
                      rw [hφ.mul_symm_eq_norm_sq d, ih]
  have hsq_real : ‖walkGain φ p‖ ^ 2 = (p.darts.map fun d ↦ ‖φ d‖).prod ^ 2 := by
    exact_mod_cast hsq
  have hnonneg : 0 ≤ (p.darts.map fun d ↦ ‖φ d‖).prod :=
    List.prod_nonneg fun r hr ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
      exact norm_nonneg _
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp hsq_real

/-- The norm of a walk gain under a conjugate skew gain is strictly positive. -/
theorem norm_walkGain_pos (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    0 < ‖walkGain φ p‖ :=
  norm_pos_iff.mpr (hφ.walkGain_ne_zero p)

/-- The walk gain under the modulus gain `conjSkewAbs φ` equals `(‖walkGain φ p‖ : ℂ)`. -/
theorem walkGain_conjSkewAbs (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    walkGain (SimpleGraph.conjSkewAbs φ) p = (‖walkGain φ p‖ : ℂ) := by
  rw [hφ.norm_walkGain p]
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- The walk gain under the unit-phase gain `conjSkewUnit φ` equals
`walkGain φ p / (‖walkGain φ p‖ : ℂ)`. -/
theorem walkGain_conjSkewUnit (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    walkGain (SimpleGraph.conjSkewUnit φ) p = walkGain φ p / (‖walkGain φ p‖ : ℂ) := by
  refine (eq_div_iff
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ.walkGain_ne_zero p)))).mpr ?_
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [walkGain_cons, conjSkewUnit_apply, walkGain_cons, norm_mul, Complex.ofReal_mul]
    calc
      φ ⟨(_, _), h⟩ / (‖φ ⟨(_, _), h⟩‖ : ℂ) * walkGain (SimpleGraph.conjSkewUnit φ) q *
          ((‖φ ⟨(_, _), h⟩‖ : ℂ) * (‖walkGain φ q‖ : ℂ))
        = (φ ⟨(_, _), h⟩ / (‖φ ⟨(_, _), h⟩‖ : ℂ) * (‖φ ⟨(_, _), h⟩‖ : ℂ)) *
            (walkGain (SimpleGraph.conjSkewUnit φ) q * (‖walkGain φ q‖ : ℂ)) := by ring
      _ = φ ⟨(_, _), h⟩ * walkGain φ q := by
            rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hφ.norm_ne_zero _)), ih]

/-- The walk gain under the unit-phase gain `conjSkewUnit φ` has norm `1`. -/
theorem norm_walkGain_conjSkewUnit (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    ‖walkGain (SimpleGraph.conjSkewUnit φ) p‖ = 1 := by
  rw [hφ.walkGain_conjSkewUnit p, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hφ.walkGain_ne_zero p))]

end IsConjSkewGain

/-- Switching `φ` by `ζ : V → Circle` conjugates the walk gain of any `p : G.Walk u v` by
`star (ζ u : ℂ)` on the left and `(ζ v : ℂ)` on the right. -/
theorem walkGain_conjSkewSwitch {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ : V → Circle)
    {u v : V} (p : G.Walk u v) :
    walkGain (conjSkewSwitch φ ζ) p = star (ζ u : ℂ) * walkGain φ p * (ζ v : ℂ) := by
  induction p with
  | nil =>
    simp only [walkGain_nil, mul_one]
    exact (circle_star_mul_coe (ζ _)).symm
  | @cons a b c h q ih =>
    rw [walkGain_cons, conjSkewSwitch_apply, ih, walkGain_cons]
    calc
      star (ζ a : ℂ) * φ ⟨(a, b), h⟩ * (ζ b : ℂ) *
          (star (ζ b : ℂ) * walkGain φ q * (ζ c : ℂ))
        = star (ζ a : ℂ) * (φ ⟨(a, b), h⟩ * walkGain φ q) *
            ((ζ b : ℂ) * star (ζ b : ℂ)) * (ζ c : ℂ) := by ring
      _ = star (ζ a : ℂ) * (φ ⟨(a, b), h⟩ * walkGain φ q) * (ζ c : ℂ) := by
            rw [circle_coe_mul_star, mul_one]

/-- Switching preserves the walk gain of every closed walk. -/
@[simp]
theorem walkGain_conjSkewSwitch_closed {G : SimpleGraph V} (φ : G.Dart → ℂ) (ζ : V → Circle)
    {u : V} (c : G.Walk u u) :
    walkGain (conjSkewSwitch φ ζ) c = walkGain φ c := by
  rw [walkGain_conjSkewSwitch]
  calc
    star (ζ u : ℂ) * walkGain φ c * (ζ u : ℂ)
      = walkGain φ c * (star (ζ u : ℂ) * (ζ u : ℂ)) := by ring
    _ = walkGain φ c := by rw [circle_star_mul_coe, mul_one]

end WalkGain

/-! ### Balance and Switching Equivalence Characterization -/

section Balance

variable {V : Type*}

/-- A dart function `φ : G.Dart → ℂ` is *balanced* on `G` if every cycle `c` in `G` has
nonnegative real walk gain: `walkGain φ c = (‖walkGain φ c‖ : ℂ)`. -/
def IsConjSkewBalanced (G : SimpleGraph V) (φ : G.Dart → ℂ) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain φ c = (‖walkGain φ c‖ : ℂ)

/-- Definitional unfolding of `SimpleGraph.IsConjSkewBalanced`. -/
theorem isConjSkewBalanced_def (G : SimpleGraph V) (φ : G.Dart → ℂ) :
    G.IsConjSkewBalanced φ =
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain φ c = (‖walkGain φ c‖ : ℂ) :=
  rfl

/-- Characterization of `SimpleGraph.IsConjSkewBalanced`. -/
@[simp, grind =]
theorem isConjSkewBalanced_iff {G : SimpleGraph V} {φ : G.Dart → ℂ} :
    G.IsConjSkewBalanced φ ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain φ c = (‖walkGain φ c‖ : ℂ) :=
  Iff.rfl

private lemma arg_walkGain_coe_angle {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ) {u v : V} (p : G.Walk u v) :
    ((walkGain φ p).arg : Real.Angle) = ((p.darts.map fun d ↦ (φ d).arg).sum : Real.Angle) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkGain_cons, Complex.arg_mul_coe_angle (hφ.ne_zero _) (hφ.walkGain_ne_zero p), ih]
    simp

private lemma walkGain_eq_one_of_forall_isCycle {G : SimpleGraph V} {ψ : G.Dart → ℂ}
    (hback : ∀ d : G.Dart, ψ d * ψ d.symm = 1)
    (hcyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain ψ c = 1) :
    ∀ (n : ℕ) (u : V) (w : G.Walk u u), w.length ≤ n → walkGain ψ w = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hlen
    cases w with
    | nil => simp
    | @cons _ v _ hadj p =>
      cases p with
      | nil => exact (hadj.ne rfl).elim
      | @cons _ x _ hadj2 q =>
        cases q with
        | nil =>
          simpa [walkGain_cons] using hback ⟨(u, v), hadj⟩
        | @cons _ y _ hadj3 q' =>
          by_cases hc : (Walk.cons hadj (Walk.cons hadj2 (Walk.cons hadj3 q'))).IsCycle
          · exact hcyc u _ hc
          · rw [Walk.cons_isCycle_iff] at hc
            let p' := Walk.cons hadj2 (Walk.cons hadj3 q')
            by_cases hp' : p'.IsPath
            · have hedge : s(v, u) ∈ p'.edges := by
                rw [Sym2.eq_swap]
                exact Classical.not_not.mp (not_and.mp hc hp')
              have hux : u = x := hp'.eq_snd_of_mem_edges hedge
              have hqnil : (Walk.cons hadj3 q').Nil := by
                subst hux
                exact Walk.isPath_iff_nil.mp hp'.of_cons
              exact absurd hqnil Walk.not_nil_cons
            · rw [Walk.isPath_iff_isSubwalk_imp_nil] at hp'
              push Not at hp'
              obtain ⟨z, c, hcsub, hcnil⟩ := hp'
              obtain ⟨ru, rv, hpeq⟩ := hcsub
              let w' : G.Walk u u := Walk.cons hadj (ru.append rv)
              have hclen : 0 < c.length := Walk.not_nil_iff_lt_length.mp hcnil
              have hwl : ru.length + c.length + rv.length + 1 ≤ n := by
                have hlen' : (Walk.cons hadj p').length ≤ n := hlen
                rwa [Walk.length_cons, hpeq, Walk.length_append, Walk.length_append] at hlen'
              have hw'l : w'.length = ru.length + rv.length + 1 := by
                dsimp [w']
                rw [Walk.length_append]
              have hc1 : walkGain ψ c = 1 := ih c.length (by omega) z c le_rfl
              have hw'1 : walkGain ψ w' = 1 := ih w'.length (by omega) u w' le_rfl
              calc
                walkGain ψ (Walk.cons hadj (Walk.cons hadj2 (Walk.cons hadj3 q')))
                  = walkGain ψ (Walk.cons hadj p') := rfl
                _ = ψ ⟨(u, v), hadj⟩ * walkGain ψ ((ru.append c).append rv) := by
                      rw [walkGain_cons, hpeq]
                _ = (ψ ⟨(u, v), hadj⟩ * (walkGain ψ ru * walkGain ψ rv)) * walkGain ψ c := by
                      simp only [walkGain_append]
                      ring
                _ = walkGain ψ w' * walkGain ψ c := by simp [w', walkGain_cons, walkGain_append]
                _ = 1 := by rw [hw'1, hc1, mul_one]

namespace IsConjSkewGain

variable {G : SimpleGraph V} {φ : G.Dart → ℂ}

/-- A conjugate skew gain is balanced iff every cycle walk gain has principal argument `0`. -/
theorem isConjSkewBalanced_iff_arg_eq_zero (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → (walkGain φ c).arg = 0 := by
  refine forall₃_congr fun u c _ ↦ ?_
  exact complex_eq_norm_iff_arg_eq_zero (hφ.walkGain_ne_zero c)

/-- A conjugate skew gain is balanced iff the sum of dart arguments along every cycle is an
integer multiple of `2 * Real.pi`. -/
theorem isConjSkewBalanced_iff_exists_int_arg (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle →
        ∃ k : ℤ, (c.darts.map fun d ↦ (φ d).arg).sum = 2 * Real.pi * k := by
  rw [hφ.isConjSkewBalanced_iff_arg_eq_zero]
  refine forall₃_congr fun u c _ ↦ ?_
  have h1 : (walkGain φ c).arg = 0 ↔ ((walkGain φ c).arg : Real.Angle) = (0 : ℝ) := by
    rw [← Complex.arg_one, Complex.arg_coe_angle_eq_iff]
  rw [h1, arg_walkGain_coe_angle hφ, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  simp only [sub_zero]

/-- A conjugate skew gain is balanced iff its unit-phase gain `conjSkewUnit φ` assigns walk gain
`1` to every cycle. -/
theorem isConjSkewBalanced_iff_unit_eq_one (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain (SimpleGraph.conjSkewUnit φ) c = 1 := by
  refine ⟨fun h u c hc ↦ ?_, fun h u c hc ↦ ?_⟩
  · rw [hφ.walkGain_conjSkewUnit c]
    nth_rw 1 [h u c hc]
    exact div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ.walkGain_ne_zero c)))
  · have hunit := h u c hc
    rw [hφ.walkGain_conjSkewUnit c] at hunit
    exact (div_eq_one_iff_eq
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ.walkGain_ne_zero c)))).mp hunit

/-- A conjugate skew gain is balanced iff every closed walk in `G` has nonnegative real walk gain
`walkGain φ w = (‖walkGain φ w‖ : ℂ)`. -/
theorem isConjSkewBalanced_iff_forall_closed_walk (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔
      ∀ (u : V) (w : G.Walk u u), walkGain φ w = (‖walkGain φ w‖ : ℂ) := by
  refine ⟨fun hbal u w ↦ ?_, fun h u c _ ↦ h u c⟩
  have hcyc : ∀ (x : V) (c : G.Walk x x), c.IsCycle →
      walkGain (SimpleGraph.conjSkewUnit φ) c = 1 :=
    hφ.isConjSkewBalanced_iff_unit_eq_one.mp hbal
  have hback : ∀ d : G.Dart,
      SimpleGraph.conjSkewUnit φ d * SimpleGraph.conjSkewUnit φ d.symm = 1 := by
    intro d
    rw [hφ.conjSkewUnit.mul_symm_eq_norm_sq d, hφ.norm_conjSkewUnit d]
    simp
  have hw1 : walkGain (SimpleGraph.conjSkewUnit φ) w = 1 :=
    walkGain_eq_one_of_forall_isCycle hback hcyc w.length u w le_rfl
  rw [hφ.walkGain_conjSkewUnit w] at hw1
  exact (div_eq_one_iff_eq
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ.walkGain_ne_zero w)))).mp hw1

/-- The modulus gain `conjSkewAbs φ` of a conjugate skew gain is always balanced. -/
theorem isConjSkewBalanced_conjSkewAbs (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced (SimpleGraph.conjSkewAbs φ) := by
  intro u c _
  rw [hφ.walkGain_conjSkewAbs c, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

end IsConjSkewGain

private lemma walkGain_conjSkewOne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : walkGain G.conjSkewOne p = 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The trivial gain `SimpleGraph.conjSkewOne` is balanced on every graph. -/
theorem isConjSkewBalanced_conjSkewOne (G : SimpleGraph V) :
    G.IsConjSkewBalanced G.conjSkewOne := by
  intro u c _
  simp [walkGain_conjSkewOne c]

/-- Vertex-potential switching preserves balance. -/
theorem isConjSkewBalanced_conjSkewSwitch_iff {G : SimpleGraph V}
    (φ : G.Dart → ℂ) (ζ : V → Circle) :
    G.IsConjSkewBalanced (conjSkewSwitch φ ζ) ↔ G.IsConjSkewBalanced φ := by
  simp only [isConjSkewBalanced_iff, walkGain_conjSkewSwitch_closed]

/-- Pulling back a balanced conjugate skew gain along an arbitrary graph homomorphism preserves
balance. -/
theorem IsConjSkewBalanced.pullback {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : H.Dart → ℂ} (hbal : H.IsConjSkewBalanced φ) (hφ : H.IsConjSkewGain φ) (f : G →g H) :
    G.IsConjSkewBalanced (conjSkewPullback f φ) := by
  intro u c _
  rw [← walkGain_map]
  exact (hφ.isConjSkewBalanced_iff_forall_closed_walk.mp hbal) (f u) (c.map f)

/-- Pulling back any balanced dart function along an injective graph homomorphism preserves
balance. -/
theorem IsConjSkewBalanced.pullback_of_injective {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {φ : H.Dart → ℂ} (hbal : H.IsConjSkewBalanced φ)
    (f : G →g H) (hf : Function.Injective f) :
    G.IsConjSkewBalanced (conjSkewPullback f φ) := by
  intro u c hc
  rw [← walkGain_map]
  exact hbal (f u) (c.map f) (hc.map hf)

/-- Restricting a balanced dart function to an induced subgraph preserves balance. -/
theorem IsConjSkewBalanced.induce {G : SimpleGraph V} {φ : G.Dart → ℂ}
    (hbal : G.IsConjSkewBalanced φ) (s : Set V) :
    (G.induce s).IsConjSkewBalanced (conjSkewPullback (Embedding.induce s).toHom φ) :=
  hbal.pullback_of_injective (Embedding.induce s).toHom Subtype.val_injective

/-- Every dart function on an acyclic graph is balanced. -/
theorem IsConjSkewBalanced.of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    (φ : G.Dart → ℂ) : G.IsConjSkewBalanced φ :=
  fun _ c hc ↦ (hG c hc).elim

/-- A conjugate skew gain `φ` on an arbitrary simple graph `G` (without connectedness or finiteness
assumptions) is balanced if and only if `φ` is switching-equivalent to its modulus gain
`conjSkewAbs φ`. -/
theorem IsConjSkewGain.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs
    {G : SimpleGraph V} {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    G.IsConjSkewBalanced φ ↔ G.IsConjSkewSwitchingEquiv φ (SimpleGraph.conjSkewAbs φ) := by
  refine ⟨fun hbal ↦ ?_, fun ⟨ζ, hζ⟩ ↦ ?_⟩
  · let ψ := SimpleGraph.conjSkewUnit φ
    have hψ : G.IsConjSkewGain ψ := hφ.conjSkewUnit
    have hclosed : ∀ (x : V) (w : G.Walk x x), walkGain ψ w = 1 := by
      intro x w
      have hw := (hφ.isConjSkewBalanced_iff_forall_closed_walk.mp hbal) x w
      rw [hφ.walkGain_conjSkewUnit w]
      nth_rw 1 [hw]
      exact div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ.walkGain_ne_zero w)))
    let rep : V → V := fun v ↦
      @Quotient.out V G.reachableSetoid (G.connectedComponentMk v)
    have hreach : ∀ v : V, G.Reachable (rep v) v := fun v ↦
      ConnectedComponent.exact (@Quotient.out_eq V G.reachableSetoid (G.connectedComponentMk v))
    let p : ∀ v : V, G.Walk (rep v) v := fun v ↦ Classical.choice (hreach v)
    let ζ : V → Circle := fun v ↦ show Submonoid.unitSphere ℂ from
      ⟨star (walkGain ψ (p v)), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_star]
        exact hφ.norm_walkGain_conjSkewUnit (p v))⟩
    refine ⟨ζ, ?_⟩
    ext d
    have hrep : rep d.fst = rep d.snd := by
      dsimp [rep]
      rw [ConnectedComponent.connectedComponentMk_eq_of_adj d.adj]
    let w : G.Walk (rep d.fst) (rep d.fst) :=
      ((p d.fst).concat d.adj).append ((p d.snd).copy hrep.symm rfl).reverse
    have hw : walkGain ψ w = 1 := hclosed (rep d.fst) w
    rw [walkGain_append, walkGain_concat, hψ.walkGain_reverse, walkGain_copy] at hw
    rw [conjSkewSwitch_apply, conjSkewAbs_apply]
    have hζ1 : star (ζ d.fst : ℂ) = walkGain ψ (p d.fst) := by
      dsimp [ζ]
      exact star_star _
    have hζ2 : (ζ d.snd : ℂ) = star (walkGain ψ (p d.snd)) := rfl
    calc
      (‖φ d‖ : ℂ) = 1 * (‖φ d‖ : ℂ) := (one_mul _).symm
      _ = (walkGain ψ (p d.fst) * ψ d * star (walkGain ψ (p d.snd))) * (‖φ d‖ : ℂ) := by
            rw [hw]
      _ = star (ζ d.fst : ℂ) * (ψ d * (‖φ d‖ : ℂ)) * (ζ d.snd : ℂ) := by
            rw [hζ1, hζ2]
            ring
      _ = star (ζ d.fst : ℂ) * φ d * (ζ d.snd : ℂ) := by
            dsimp [ψ]
            rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hφ.norm_ne_zero d))]
  · rw [← isConjSkewBalanced_conjSkewSwitch_iff φ ζ, ← hζ]
    exact hφ.isConjSkewBalanced_conjSkewAbs

end Balance

/-! ### Concrete `[Nontrivial]` Witnesses on `K₂` and `K₃` -/

section Witnesses

private lemma isConjSkewGain_two_I_lt {n : ℕ} :
    (completeGraph (Fin n)).IsConjSkewGain
      (fun d ↦ if d.fst < d.snd then 2 * Complex.I else -2 * Complex.I) := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · dsimp only
    split_ifs <;> simp [Complex.I_ne_zero]
  · rcases d with ⟨⟨i, j⟩, hij⟩
    have hij_ne : i ≠ j := hij.ne
    dsimp only
    by_cases h : i < j
    · have hrev : ¬ j < i := not_lt.mpr h.le
      simp only [Dart.symm_mk, Prod.swap_prod_mk, h, hrev, ↓reduceIte, star_mul, Complex.star_def,
        Complex.conj_I, Complex.conj_ofNat]
      ring
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp h) hij_ne.symm
      simp only [Dart.symm_mk, Prod.swap_prod_mk, h, hgt, ↓reduceIte, star_mul, star_neg,
        Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
      ring

/-- A concrete non-unit conjugate skew gain on `K₂ = completeGraph (Fin 2)` sending `(0, 1)` to
`2 * i` and `(1, 0)` to `-2 * i`. -/
def witnessGainFinTwo : (completeGraph (Fin 2)).Dart → ℂ :=
  fun d ↦ if d.fst < d.snd then 2 * Complex.I else -2 * Complex.I

/-- `SimpleGraph.witnessGainFinTwo` is a conjugate skew gain on `K₂`. -/
theorem isConjSkewGain_witnessGainFinTwo :
    (completeGraph (Fin 2)).IsConjSkewGain witnessGainFinTwo :=
  isConjSkewGain_two_I_lt

/-- Every dart value of `SimpleGraph.witnessGainFinTwo` has norm `2` (in particular, it is
non-unit). -/
theorem norm_witnessGainFinTwo (d : (completeGraph (Fin 2)).Dart) :
    ‖witnessGainFinTwo d‖ = 2 := by
  dsimp [witnessGainFinTwo]
  split_ifs <;> simp

/-- `SimpleGraph.witnessGainFinTwo` is balanced because `K₂` is acyclic, and hence is
switching-equivalent to its modulus gain. -/
theorem isConjSkewBalanced_witnessGainFinTwo :
    (completeGraph (Fin 2)).IsConjSkewBalanced witnessGainFinTwo :=
  IsConjSkewBalanced.of_isAcyclic (IsAcyclic.of_card_le_two (by simp)) witnessGainFinTwo

/-- `SimpleGraph.witnessGainFinTwo` is switching-equivalent to `conjSkewAbs witnessGainFinTwo`. -/
theorem isConjSkewSwitchingEquiv_witnessGainFinTwo_abs :
    (completeGraph (Fin 2)).IsConjSkewSwitchingEquiv
      witnessGainFinTwo (conjSkewAbs witnessGainFinTwo) :=
  isConjSkewGain_witnessGainFinTwo.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs.mp
    isConjSkewBalanced_witnessGainFinTwo

/-- The imaginary unit `i` viewed on the unit circle `Circle`. -/
noncomputable def witnessICircle : Circle :=
  show Submonoid.unitSphere ℂ from ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma coe_witnessICircle : (witnessICircle : ℂ) = Complex.I := rfl

/-- The vertex potential `0 ↦ 1`, `1 ↦ i`, `2 ↦ -1` on `Fin 3`. -/
noncomputable def witnessPotFinThree : Fin 3 → Circle
  | 0 => 1
  | 1 => witnessICircle
  | 2 => -1

@[simp]
theorem witnessPotFinThree_zero : witnessPotFinThree 0 = 1 := rfl

@[simp]
theorem witnessPotFinThree_one : witnessPotFinThree 1 = witnessICircle := rfl

@[simp]
theorem witnessPotFinThree_two : witnessPotFinThree 2 = -1 := rfl

/-- A balanced non-unit, non-real conjugate skew gain on `K₃ = completeGraph (Fin 3)` obtained by
switching the constant gain `2` by `SimpleGraph.witnessPotFinThree`. -/
noncomputable def witnessBalancedFinThree : (completeGraph (Fin 3)).Dart → ℂ :=
  conjSkewSwitch (fun _ ↦ (2 : ℂ)) witnessPotFinThree

/-- Definitional unfolding of `SimpleGraph.witnessBalancedFinThree`. -/
theorem witnessBalancedFinThree_def :
    witnessBalancedFinThree = conjSkewSwitch (fun _ ↦ (2 : ℂ)) witnessPotFinThree :=
  rfl

/-- `SimpleGraph.witnessBalancedFinThree` is a conjugate skew gain on `K₃`. -/
theorem isConjSkewGain_witnessBalancedFinThree :
    (completeGraph (Fin 3)).IsConjSkewGain witnessBalancedFinThree :=
  IsConjSkewGain.conjSkewSwitch ⟨fun _ ↦ by norm_num, fun _ ↦ by simp⟩ witnessPotFinThree

/-- Every dart value of `SimpleGraph.witnessBalancedFinThree` has norm `2`. -/
theorem norm_witnessBalancedFinThree (d : (completeGraph (Fin 3)).Dart) :
    ‖witnessBalancedFinThree d‖ = 2 := by
  simp [witnessBalancedFinThree]

/-- On the dart `(0, 1)`, `SimpleGraph.witnessBalancedFinThree` takes the non-real value `2 * i`. -/
theorem witnessBalancedFinThree_zero_one :
    witnessBalancedFinThree ⟨(0, 1), by decide⟩ = 2 * Complex.I := by
  simp [witnessBalancedFinThree, witnessPotFinThree, coe_witnessICircle]

/-- On the dart `(0, 2)`, `SimpleGraph.witnessBalancedFinThree` equals `-2`. -/
theorem witnessBalancedFinThree_zero_two :
    witnessBalancedFinThree ⟨(0, 2), by decide⟩ = -2 := by
  simp [witnessBalancedFinThree, witnessPotFinThree]

/-- On the dart `(1, 2)`, `SimpleGraph.witnessBalancedFinThree` equals `2 * i`. -/
theorem witnessBalancedFinThree_one_two :
    witnessBalancedFinThree ⟨(1, 2), by decide⟩ = 2 * Complex.I := by
  simp only [witnessBalancedFinThree, conjSkewSwitch_apply, witnessPotFinThree]
  rw [coe_witnessICircle]
  simp
  ring

private lemma walkGain_const_two {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkGain (fun _ ↦ (2 : ℂ)) p = (2 : ℂ) ^ p.length := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, pow_succ']

/-- `SimpleGraph.witnessBalancedFinThree` is balanced on `K₃` and switching-equivalent to its
modulus gain. -/
theorem isConjSkewBalanced_witnessBalancedFinThree :
    (completeGraph (Fin 3)).IsConjSkewBalanced witnessBalancedFinThree := by
  rw [witnessBalancedFinThree, isConjSkewBalanced_conjSkewSwitch_iff]
  intro u c _
  rw [walkGain_const_two c]
  norm_num

/-- An unbalanced non-unit conjugate skew gain on `K₃ = completeGraph (Fin 3)` assigning `2 * i`
to increasing darts and `-2 * i` to decreasing darts. -/
def witnessUnbalancedFinThree : (completeGraph (Fin 3)).Dart → ℂ :=
  fun d ↦ if d.fst < d.snd then 2 * Complex.I else -2 * Complex.I

/-- Definitional unfolding of `SimpleGraph.witnessUnbalancedFinThree`. -/
theorem witnessUnbalancedFinThree_def (d : (completeGraph (Fin 3)).Dart) :
    witnessUnbalancedFinThree d = if d.fst < d.snd then 2 * Complex.I else -2 * Complex.I :=
  rfl

/-- Evaluation of `SimpleGraph.witnessUnbalancedFinThree` on a dart with `d.fst < d.snd`. -/
@[simp]
theorem witnessUnbalancedFinThree_of_lt {d : (completeGraph (Fin 3)).Dart} (h : d.fst < d.snd) :
    witnessUnbalancedFinThree d = 2 * Complex.I := by
  simp [witnessUnbalancedFinThree_def, h]

/-- Evaluation of `SimpleGraph.witnessUnbalancedFinThree` on a dart with `¬ d.fst < d.snd`. -/
@[simp]
theorem witnessUnbalancedFinThree_of_not_lt {d : (completeGraph (Fin 3)).Dart}
    (h : ¬ d.fst < d.snd) :
    witnessUnbalancedFinThree d = -2 * Complex.I := by
  simp [witnessUnbalancedFinThree_def, h]

/-- `SimpleGraph.witnessUnbalancedFinThree` is a conjugate skew gain on `K₃`. -/
theorem isConjSkewGain_witnessUnbalancedFinThree :
    (completeGraph (Fin 3)).IsConjSkewGain witnessUnbalancedFinThree :=
  isConjSkewGain_two_I_lt

/-- The canonical 3-cycle `(0, 1, 2, 0)` in `completeGraph (Fin 3)`. -/
def cycleFinThree : (completeGraph (Fin 3)).Walk 0 0 :=
  Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil))

/-- `SimpleGraph.cycleFinThree` is a cycle in `completeGraph (Fin 3)`. -/
theorem isCycle_cycleFinThree : cycleFinThree.IsCycle := by
  simp [cycleFinThree, Walk.isCycle_def, Walk.isTrail_def]

/-- The walk gain of `SimpleGraph.witnessUnbalancedFinThree` around `cycleFinThree` is `8 * i`. -/
theorem walkGain_witnessUnbalancedFinThree_cycleFinThree :
    walkGain witnessUnbalancedFinThree cycleFinThree = 8 * Complex.I := by
  have h01 : (⟨(0, 1), by decide⟩ : (completeGraph (Fin 3)).Dart).fst <
      (⟨(0, 1), by decide⟩ : (completeGraph (Fin 3)).Dart).snd := by decide
  have h12 : (⟨(1, 2), by decide⟩ : (completeGraph (Fin 3)).Dart).fst <
      (⟨(1, 2), by decide⟩ : (completeGraph (Fin 3)).Dart).snd := by decide
  have h20 : ¬ (⟨(2, 0), by decide⟩ : (completeGraph (Fin 3)).Dart).fst <
      (⟨(2, 0), by decide⟩ : (completeGraph (Fin 3)).Dart).snd := by decide
  simp only [cycleFinThree, walkGain_cons, walkGain_nil, witnessUnbalancedFinThree_of_lt h01,
    witnessUnbalancedFinThree_of_lt h12, witnessUnbalancedFinThree_of_not_lt h20, mul_one]
  calc
    2 * Complex.I * (2 * Complex.I * (-2 * Complex.I))
      = (-8 : ℂ) * (Complex.I * Complex.I) * Complex.I := by ring
    _ = 8 * Complex.I := by rw [Complex.I_mul_I]; ring

/-- `SimpleGraph.witnessUnbalancedFinThree` is not balanced on `K₃`. -/
theorem not_isConjSkewBalanced_witnessUnbalancedFinThree :
    ¬ (completeGraph (Fin 3)).IsConjSkewBalanced witnessUnbalancedFinThree := by
  intro hbal
  have h := hbal 0 cycleFinThree isCycle_cycleFinThree
  rw [walkGain_witnessUnbalancedFinThree_cycleFinThree] at h
  have him := congrArg Complex.im h
  simp at him

/-- `SimpleGraph.witnessUnbalancedFinThree` is not switching-equivalent to its modulus gain on
`K₃`. -/
theorem not_isConjSkewSwitchingEquiv_witnessUnbalancedFinThree_abs :
    ¬ (completeGraph (Fin 3)).IsConjSkewSwitchingEquiv
      witnessUnbalancedFinThree (conjSkewAbs witnessUnbalancedFinThree) :=
  mt
    isConjSkewGain_witnessUnbalancedFinThree.isConjSkewBalanced_iff_isConjSkewSwitchingEquiv_abs.mpr
    not_isConjSkewBalanced_witnessUnbalancedFinThree

end Witnesses

end SimpleGraph
