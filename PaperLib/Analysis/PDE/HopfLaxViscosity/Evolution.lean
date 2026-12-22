/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.Superlinear

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Evolutionary Hopf–Lax Semigroup and Viscosity Solutions

Develops the time-guarded evolutionary Hopf–Lax semigroup `TauCeti.PDE.hopfLaxEvo` and its
viscosity solution theory for first-order Hamilton–Jacobi equations
$\partial_t u + H(\nabla_x u) = 0$ under standard Lean axioms:
1. Time-guarded Hopf–Lax evolution `TauCeti.PDE.hopfLaxEvo` and semigroup dynamic programming.
2. Spatial Lipschitz preservation (`lipschitzWith_hopfLax`, `lipschitzWith_hopfLaxEvo`).
3. Uniform coercive minimizer attainment (`exists_isMinOn_hopfLax`), temporal Lipschitz regularity,
   and joint Lipschitz continuity (`lipschitzOnWith_hopfLaxEvo`, `continuousOn_hopfLaxEvo`).
4. Fenchel–Moreau biconjugate duality (`fenchelMoreau_eq_iSup_sub`) and viscosity solution theorem
   (`isEvolutiveHJSolutionOn_hopfLaxEvo`) over `TauCeti.legendreTransformToReal`.

## Main declarations

* `TauCeti.PDE.hopfLaxEvo`, `hopfLaxEvo_def`, `hopfLaxEvo_zero`, `hopfLaxEvo_of_pos`,
  `hopfLaxEvo_of_nonpos`, `hopfLaxEvo_le_of_pos`, `hopfLaxEvo_le_add_mul`,
  `add_mul_le_hopfLaxEvo`, `bddBelow_range_hopfLax`, `bddBelow_range_hopfLaxEvo`,
  `hopfLaxEvo_mono`, `hopfLaxEvo_add_add_smul_le`, `hopfLax_dynamicProgramming`,
  `hopfLaxEvo_dynamicProgramming`, `lipschitzWith_hopfLax`, `lipschitzWith_hopfLaxEvo`.
* `TauCeti.PDE.exists_isMinOn_hopfLax`, `hopfLaxEvo_dynamicProgramming_of_lipschitz`,
  `hopfLaxEvo_add_add_smul_le_of_lipschitz`, `abs_hopfLax_sub_le`,
  `abs_hopfLaxEvo_sub_hopfLaxEvo_le`, `lipschitzOnWith_hopfLaxEvo`, `continuousOn_hopfLaxEvo`.
* `TauCeti.PDE.convexOn_fenchelConjugate_toReal`, `continuous_fenchelConjugate_toReal`,
  `superlinear_fenchelConjugate_toReal`, `fenchelMoreau_eq_iSup_sub`,
  `isEvolutiveHJSubsolutionOn_hopfLaxEvo`, `isEvolutiveHJSupersolutionOn_hopfLaxEvo`,
  `isEvolutiveHJSolutionOn_hopfLaxEvo`.

## References

* Wei Kang, Lucas C. Wilcox, *Solving 1D Conservation Laws Using Pontryagin's Minimum
  Principle*, arXiv:1605.04473 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Time-Guarded Hopf–Lax Evolution and Dynamic Programming -/

section DynamicProgramming

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Time-guarded Hopf–Lax evolution `hopfLaxEvo L φ t x`, returning `TauCeti.hopfLax L φ t x` for
`0 < t` and `φ x` for `t ≤ 0` so that the initial value `φ` is attained at `t = 0`. -/
def hopfLaxEvo (L φ : E → ℝ) (t : ℝ) (x : E) : ℝ := if 0 < t then TauCeti.hopfLax L φ t x else φ x

/-- Definitional unfolding of `hopfLaxEvo`. -/
theorem hopfLaxEvo_def (L φ : E → ℝ) (t : ℝ) (x : E) :
    hopfLaxEvo L φ t x = if 0 < t then TauCeti.hopfLax L φ t x else φ x := by
  rw [hopfLaxEvo]

@[simp]
theorem hopfLaxEvo_zero (L φ : E → ℝ) (x : E) : hopfLaxEvo L φ 0 x = φ x := by simp [hopfLaxEvo_def]

@[simp]
theorem hopfLaxEvo_of_pos {L φ : E → ℝ} {t : ℝ} (ht : 0 < t) (x : E) :
    hopfLaxEvo L φ t x = TauCeti.hopfLax L φ t x := ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- For `t ≤ 0`, `hopfLaxEvo L φ t x` reduces to `φ x`. -/
theorem hopfLaxEvo_of_nonpos {L φ : E → ℝ} {t : ℝ} (ht : t ≤ 0) (x : E) :
    hopfLaxEvo L φ t x = φ x := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- For `0 < t`, `hopfLaxEvo L φ t x` lies below every penalized value `φ y + t * L (t⁻¹ • (x - y))`
when `φ` and `L` are bounded below. -/
theorem hopfLaxEvo_le_of_pos {L φ : E → ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) {t : ℝ} (ht : 0 < t) (x y : E) :
    hopfLaxEvo L φ t x ≤ φ y + t * L (t⁻¹ • (x - y)) :=
  (hopfLaxEvo_of_pos ht x).trans_le
    (TauCeti.hopfLax_le (TauCeti.bddBelow_range_hopfLax_penalty hφ hL ht.le x) y)

/-- For `0 ≤ t`, `hopfLaxEvo L φ t x` lies below `φ x + t * L 0`. -/
theorem hopfLaxEvo_le_add_mul {L φ : E → ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    hopfLaxEvo L φ t x ≤ φ x + t * L 0 :=
  ht.eq_or_lt.elim (fun h ↦ by subst h; simp) fun ht_pos ↦
    (hopfLaxEvo_of_pos ht_pos x).trans_le
      (TauCeti.hopfLax_le_add_mul (TauCeti.bddBelow_range_hopfLax_penalty hφ hL ht_pos.le x))

/-- Lower bound for `hopfLaxEvo L φ t x` from lower bounds `m` of `φ` and `l` of `L`. -/
theorem add_mul_le_hopfLaxEvo {L φ : E → ℝ} {m l : ℝ} (hm : ∀ y, m ≤ φ y)
    (hl : ∀ w, l ≤ L w) {t : ℝ} (ht : 0 ≤ t) (x : E) : m + t * l ≤ hopfLaxEvo L φ t x :=
  ht.eq_or_lt.elim (fun h ↦ by subst h; simpa using hm x) fun ht_pos ↦
    (TauCeti.add_mul_le_hopfLax hm hl ht_pos.le x).trans_eq (hopfLaxEvo_of_pos ht_pos x).symm

/-- For `0 ≤ t`, if `φ` and `L` are bounded below, then `TauCeti.hopfLax L φ t` is bounded below.
-/
theorem bddBelow_range_hopfLax {L φ : E → ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range (TauCeti.hopfLax L φ t)) :=
  let ⟨m, hm⟩ := hφ; let ⟨l, hl⟩ := hL
  ⟨m + t * l, Set.forall_mem_range.2 fun x ↦ TauCeti.add_mul_le_hopfLax
    (fun y ↦ hm (Set.mem_range_self y)) (fun w ↦ hl (Set.mem_range_self w)) ht x⟩

/-- If `φ` and `L` are bounded below, then `hopfLaxEvo L φ t` is bounded below for every `t : ℝ`.
-/
theorem bddBelow_range_hopfLaxEvo {L φ : E → ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) (t : ℝ) : BddBelow (Set.range (hopfLaxEvo L φ t)) :=
  let ⟨m, hm⟩ := hφ; let ⟨l, hl⟩ := hL
  (le_or_gt t 0).elim (fun ht ↦ ⟨m, Set.forall_mem_range.2 fun x ↦
      (hopfLaxEvo_of_nonpos ht x).symm ▸ hm (Set.mem_range_self x)⟩)
    fun ht ↦ ⟨m + t * l, Set.forall_mem_range.2 fun x ↦ add_mul_le_hopfLaxEvo
      (fun y ↦ hm (Set.mem_range_self y)) (fun w ↦ hl (Set.mem_range_self w)) ht.le x⟩

/-- Monotonicity of `hopfLaxEvo` in the Lagrangian and initial datum for `0 ≤ t`. -/
theorem hopfLaxEvo_mono {L K φ ψ : E → ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) {t : ℝ} (ht : 0 ≤ t) (hLK : L ≤ K) (hφψ : φ ≤ ψ) (x : E) :
    hopfLaxEvo L φ t x ≤ hopfLaxEvo K ψ t x :=
  ht.eq_or_lt.elim (fun h ↦ by subst h; simpa using hφψ x) fun ht_pos ↦
    (hopfLaxEvo_of_pos ht_pos x).trans_le
      ((TauCeti.hopfLax_mono (TauCeti.bddBelow_range_hopfLax_penalty hφ hL ht_pos.le x)
        ht_pos.le hLK hφψ).trans_eq (hopfLaxEvo_of_pos ht_pos x).symm)

/-- Subsolution inequality for `hopfLaxEvo` at all `t ≥ 0` and `h ≥ 0`: moving at velocity `w`
for time `h` increases `hopfLaxEvo` by at most `h * L w`. -/
theorem hopfLaxEvo_add_add_smul_le {L φ : E → ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) (hLc : ConvexOn ℝ Set.univ L) {t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 ≤ h) (x w : E) :
    hopfLaxEvo L φ (t + h) (x + h • w) ≤ hopfLaxEvo L φ t x + h * L w := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos; · simp
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_add, hopfLaxEvo_zero]
      have hle := hopfLaxEvo_le_of_pos hφ hL hh_pos (x + h • w) x
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul] at hle
    · rw [hopfLaxEvo_of_pos (add_pos ht_pos hh_pos), hopfLaxEvo_of_pos ht_pos]
      exact TauCeti.hopfLax_add_add_smul_le
        (TauCeti.bddBelow_range_hopfLax_penalty hφ hL (add_pos ht_pos hh_pos).le (x + h • w))
        hLc ht_pos hh_pos.le

private lemma hopfLax_dynamicProgramming_of_bddBelow {L φ : E → ℝ}
    (hLc : ConvexOn ℝ Set.univ L) {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hbdd₁ : ∀ (t : ℝ) (z : E), 0 < t → BddBelow (Set.range fun y ↦ φ y + t * L (t⁻¹ • (z - y))))
    (hbdd₂ : ∀ (z : E),
      BddBelow (Set.range fun y ↦ TauCeti.hopfLax L φ s y + h * L (h⁻¹ • (z - y))))
    (x : E) : TauCeti.hopfLax L φ (s + h) x = TauCeti.hopfLax L (TauCeti.hopfLax L φ s) h x := by
  have hsh : 0 < s + h := add_pos hs hh; refine le_antisymm ?_ ?_
  · refine TauCeti.le_hopfLax fun z ↦ ?_
    have hzx : z + h • (h⁻¹ • (x - z)) = x := by
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel]
    simpa [hzx] using TauCeti.hopfLax_add_add_smul_le (L := L) (φ := φ) (x := z)
      (w := h⁻¹ • (x - z)) (by convert hbdd₁ (s + h) x hsh using 2; ext y; rw [hzx]) hLc hs hh.le
  · refine TauCeti.le_hopfLax fun y ↦ ?_; let w : E := (s + h)⁻¹ • (x - y); let z : E := y + s • w
    have hzy : s⁻¹ • (z - y) = w := by
      simp only [z, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hxz : h⁻¹ • (x - z) = w := by dsimp only [z, w]; match_scalars <;> (field_simp; ring)
    have h1 : TauCeti.hopfLax L (TauCeti.hopfLax L φ s) h x ≤
        TauCeti.hopfLax L φ s z + h * L w := by
      rw [TauCeti.hopfLax_def, ← hxz]; exact ciInf_le (hbdd₂ x) z
    have h2 : TauCeti.hopfLax L φ s z ≤ φ y + s * L w := by
      rw [TauCeti.hopfLax_def, ← hzy]; exact ciInf_le (hbdd₁ s z hs) y
    linarith [show s * L w + h * L w = (s + h) * L w by ring]

private lemma hopfLaxEvo_dynamicProgramming_of_hopfLax {L φ : E → ℝ}
    (hdp : ∀ {s h : ℝ}, 0 < s → 0 < h → ∀ x : E,
      TauCeti.hopfLax L φ (s + h) x = TauCeti.hopfLax L (TauCeti.hopfLax L φ s) h x)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (x : E) :
    hopfLaxEvo L φ (s + h) x = hopfLaxEvo L (hopfLaxEvo L φ s) h x :=
  hs.eq_or_lt.elim (fun h0 ↦ by
    subst h0; rw [zero_add]; congr 1; exact funext fun y ↦ (hopfLaxEvo_zero L φ y).symm)
    fun hs_pos ↦ hh.eq_or_lt.elim (fun h0 ↦ by subst h0; simp only [add_zero, hopfLaxEvo_zero])
      fun hh_pos ↦ by
        rw [hopfLaxEvo_of_pos (add_pos hs_pos hh_pos), hopfLaxEvo_of_pos hh_pos,
          funext (hopfLaxEvo_of_pos hs_pos)]
        exact hdp hs_pos hh_pos x

/-- **Dynamic programming principle for `TauCeti.hopfLax`**: for `φ` and `L` bounded below, `L`
convex, and `s, h > 0`,
`TauCeti.hopfLax L φ (s + h) x = TauCeti.hopfLax L (TauCeti.hopfLax L φ s) h x`. -/
theorem hopfLax_dynamicProgramming {L φ : E → ℝ} {s h : ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) (hLc : ConvexOn ℝ Set.univ L) (hs : 0 < s) (hh : 0 < h)
    (x : E) : TauCeti.hopfLax L φ (s + h) x = TauCeti.hopfLax L (TauCeti.hopfLax L φ s) h x :=
  let ⟨m, hm⟩ := hφ; let ⟨l, hl⟩ := hL
  let ⟨ms, hms⟩ := bddBelow_range_hopfLax ⟨m, hm⟩ ⟨l, hl⟩ hs.le
  hopfLax_dynamicProgramming_of_bddBelow hLc hs hh
    (fun t z ht ↦ ⟨m + t * l, Set.forall_mem_range.2 fun y ↦ add_le_add (hm (Set.mem_range_self y))
      (mul_le_mul_of_nonneg_left (hl (Set.mem_range_self (t⁻¹ • (z - y)))) ht.le)⟩)
    (fun z ↦ ⟨ms + h * l, Set.forall_mem_range.2 fun y ↦ add_le_add (hms (Set.mem_range_self y))
      (mul_le_mul_of_nonneg_left (hl (Set.mem_range_self (h⁻¹ • (z - y)))) hh.le)⟩) x

/-- **Semigroup dynamic programming principle for `hopfLaxEvo`**: for `φ` and `L` bounded below,
`L` convex, and `s, h ≥ 0`, `hopfLaxEvo L φ (s + h) x = hopfLaxEvo L (hopfLaxEvo L φ s) h x`. -/
theorem hopfLaxEvo_dynamicProgramming {L φ : E → ℝ} {s h : ℝ} (hφ : BddBelow (Set.range φ))
    (hL : BddBelow (Set.range L)) (hLc : ConvexOn ℝ Set.univ L) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (x : E) : hopfLaxEvo L φ (s + h) x = hopfLaxEvo L (hopfLaxEvo L φ s) h x :=
  hopfLaxEvo_dynamicProgramming_of_hopfLax
    (fun hs' hh' y ↦ hopfLax_dynamicProgramming hφ hL hLc hs' hh' y) hs hh x

end DynamicProgramming

/-! ### Section 2: Spatial Lipschitz Preservation -/

section SpatialLipschitz

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Spatial Lipschitz preservation for `TauCeti.hopfLax`**: if `φ` is `M`-Lipschitz, `L` is
bounded below, and `t > 0`, then `TauCeti.hopfLax L φ t` is `M`-Lipschitz.

Note: genuine finite infima hold when `φ` is additionally bounded below or `L` is superlinear; if
the penalized infimum is unbounded below at some point, it is unbounded below everywhere and
evaluates to `0` by Lean's `Real.sInf` convention, which is trivially `M`-Lipschitz. -/
theorem lipschitzWith_hopfLax {L φ : E → ℝ} {M : NNReal} {t : ℝ}
    (hφ : LipschitzWith M φ) (_hL : BddBelow (Set.range L)) (ht : 0 < t) :
    LipschitzWith M (TauCeti.hopfLax L φ t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hshift : ∀ a b : E, TauCeti.hopfLax L φ t a ≤ TauCeti.hopfLax L φ t b + M * dist a b := by
    intro a b; let g : E → E → ℝ := fun x w ↦ φ (x - t • w) + t * L w
    have hrew : ∀ x : E, TauCeti.hopfLax L φ t x = ⨅ w : E, g x w := fun x ↦ by
      rw [TauCeti.hopfLax_def]
      refine (Equiv.iInf_congr ⟨fun w ↦ x - t • w, fun y ↦ t⁻¹ • (x - y),
        fun w ↦ by dsimp only; rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul],
        fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]⟩
        fun w ↦ ?_).symm
      change φ (x - t • w) + t * L (t⁻¹ • (x - (x - t • w))) = φ (x - t • w) + t * L w
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hrew a, hrew b]
    have hpt : ∀ p q w : E, g p w ≤ g q w + (M : ℝ) * dist p q := fun p q w ↦ by
      have hdist : dist (φ (p - t • w)) (φ (q - t • w)) ≤ (M : ℝ) * dist p q :=
        (hφ.dist_le_mul (p - t • w) (q - t • w)).trans_eq
          (by rw [dist_eq_norm, dist_eq_norm, show (p - t • w) - (q - t • w) = p - q by abel])
      dsimp only [g]; linarith [(abs_le.mp (Real.dist_eq _ _ ▸ hdist)).2]
    by_cases hbdd : BddBelow (Set.range (g b))
    · obtain ⟨m, hm⟩ := hbdd
      have hbdd_a : BddBelow (Set.range (g a)) :=
        ⟨m - (M : ℝ) * dist a b, Set.forall_mem_range.2 fun w ↦ by
          have h1 := hm (Set.mem_range_self w); have h2 := hpt b a w
          rw [dist_comm] at h2; linarith⟩
      exact sub_le_iff_le_add.mp (le_ciInf fun w ↦ by linarith [ciInf_le hbdd_a w, hpt a b w])
    · have hbdd_a : ¬ BddBelow (Set.range (g a)) := fun ⟨m, hm⟩ ↦ hbdd
        ⟨m - (M : ℝ) * dist a b, Set.forall_mem_range.2 fun w ↦ by
          have h1 := hm (Set.mem_range_self w); have h2 := hpt a b w; linarith⟩
      rw [iInf, iInf, Real.sInf_of_not_bddBelow hbdd_a, Real.sInf_of_not_bddBelow hbdd, zero_add]
      exact mul_nonneg M.coe_nonneg dist_nonneg
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (hshift x₁ x₂),
    by rw [dist_comm]; exact sub_le_iff_le_add'.mpr (hshift x₂ x₁)⟩

/-- **Spatial Lipschitz preservation for `hopfLaxEvo`**: if `φ` is `M`-Lipschitz and `L` is bounded
below, then `hopfLaxEvo L φ t` is `M`-Lipschitz for every `t ≥ 0`.

As in `lipschitzWith_hopfLax`, genuine finite infima for `t > 0` hold when `φ` is additionally
bounded below or `L` is superlinear; otherwise Lean's `Real.sInf` convention yields `0`. -/
theorem lipschitzWith_hopfLaxEvo {L φ : E → ℝ} {M : NNReal} {t : ℝ}
    (hφ : LipschitzWith M φ) (hL : BddBelow (Set.range L)) (ht : 0 ≤ t) :
    LipschitzWith M (hopfLaxEvo L φ t) :=
  ht.eq_or_lt.elim (fun h ↦ by subst h; simpa [funext (hopfLaxEvo_zero L φ)] using hφ)
    fun ht_pos ↦ by
      rw [funext (hopfLaxEvo_of_pos ht_pos)]; exact lipschitzWith_hopfLax hφ hL ht_pos

end SpatialLipschitz

/-! ### Section 3: Coercive Minimizer Attainment and Temporal Lipschitz Estimates -/

section CoerciveMinimizerAndTemporal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [ProperSpace E] in
private lemma coercive_penalty_lower_bound {L φ : E → ℝ} {M : NNReal} {C t : ℝ}
    (hφ : LipschitzWith M φ) (hL : ∀ w : E, ((M : ℝ) + 1) * ‖w‖ - C ≤ L w)
    (ht : 0 < t) (x y : E) : φ x + ‖x - y‖ - C * t ≤ φ y + t * L (t⁻¹ • (x - y)) := by
  have hlip := hφ.dist_le_mul y x; rw [Real.dist_eq, dist_eq_norm, norm_sub_rev y x] at hlip
  have hLy := hL (t⁻¹ • (x - y)); rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hLy
  have hmul : ((M : ℝ) + 1) * ‖x - y‖ - C * t ≤ t * L (t⁻¹ • (x - y)) :=
    (mul_le_mul_of_nonneg_left hLy ht.le).trans_eq' (by field_simp [ht.ne'])
  linarith [(abs_le.mp hlip).1]

/-- **Uniform coercive minimizer attainment**: on a proper real normed space, for continuous
superlinear `L` and `M`-Lipschitz `φ`, there is a constant `R₀ ≥ 0` depending only on `M` and `L`
such that for every `t > 0` and `x : E`, the Hopf–Lax infimum at `(t, x)` is attained at some `y`
with `‖x - y‖ ≤ R₀ * t`. -/
theorem exists_isMinOn_hopfLax {L : E → ℝ} (hLc : Continuous L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop) (M : NNReal) :
    ∃ R₀ ≥ 0, ∀ {φ : E → ℝ}, LipschitzWith M φ → ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ∃ y : E, IsMinOn (fun z ↦ φ z + t * L (t⁻¹ • (x - z))) Set.univ y ∧
        TauCeti.hopfLax L φ t x = φ y + t * L (t⁻¹ • (x - y)) ∧ ‖x - y‖ ≤ R₀ * t := by
  obtain ⟨C, hC⟩ :=
    hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup ((M : ℝ) + 1)
  refine ⟨max (L 0 + C) 0, le_max_right _ _, fun {φ} hφ {t} ht x ↦ ?_⟩
  let R₀ : ℝ := max (L 0 + C) 0; let G : E → ℝ := fun z ↦ φ z + t * L (t⁻¹ • (x - z))
  have hG_cont : Continuous G := hφ.continuous.add
    (continuous_const.mul (hLc.comp (continuous_const.smul (continuous_const.sub continuous_id))))
  have hR₀t : 0 ≤ R₀ * t := mul_nonneg (le_max_right _ _) ht.le
  obtain ⟨y, hy_mem, hy_min⟩ := (isCompact_closedBall x (R₀ * t)).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hR₀t⟩ hG_cont.continuousOn
  have hcoerc : ∀ z : E, φ x + ‖x - z‖ - C * t ≤ G z :=
    fun z ↦ coercive_penalty_lower_bound hφ hC ht x z
  have hy_glob : IsMinOn G Set.univ y := fun z _ ↦
    (em (z ∈ Metric.closedBall x (R₀ * t))).elim (fun hz ↦ hy_min hz) fun hz ↦ by
      rw [Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hz
      have hGx : G y ≤ φ x + t * L 0 := by simpa [G] using hy_min (Metric.mem_closedBall_self hR₀t)
      have hfar : t * L 0 + C * t < ‖x - z‖ := ((mul_le_mul_of_nonneg_right
        (le_max_left (L 0 + C) 0) ht.le).trans_lt hz).trans_eq' (by ring)
      exact hGx.trans
        ((by linarith only [hfar] : φ x + t * L 0 ≤ φ x + ‖x - z‖ - C * t).trans (hcoerc z))
  refine ⟨y, hy_glob, ?_, by rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy_mem⟩
  rw [TauCeti.hopfLax_def]; exact le_antisymm (ciInf_le ⟨φ x - C * t, Set.forall_mem_range.2 fun z ↦
    by have hcz := hcoerc z; dsimp only [G] at hcz; linarith [norm_nonneg (x - z)]⟩ y)
    (le_ciInf fun z ↦ hy_glob (Set.mem_univ z))

/-- Semigroup dynamic programming principle for `hopfLaxEvo` when `φ` is `M`-Lipschitz and `L`
is continuous, convex, and superlinear. -/
theorem hopfLaxEvo_dynamicProgramming_of_lipschitz {L φ : E → ℝ} {M : NNReal} {s h : ℝ}
    (hφ : LipschitzWith M φ) (hLc : Continuous L) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (x : E) :
    hopfLaxEvo L φ (s + h) x = hopfLaxEvo L (hopfLaxEvo L φ s) h x := by
  obtain ⟨C, hC⟩ :=
    hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup ((M : ℝ) + 1)
  obtain ⟨C₀, hC₀⟩ := hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup 0
  have hL_bdd : BddBelow (Set.range L) :=
    ⟨-C₀, Set.forall_mem_range.2 fun w ↦ by simpa using hC₀ w⟩
  refine hopfLaxEvo_dynamicProgramming_of_hopfLax (fun {s' h'} hs' hh' y ↦ ?_) hs hh x
  have hUs_lip := lipschitzWith_hopfLax hφ hL_bdd hs'
  exact hopfLax_dynamicProgramming_of_bddBelow hL_conv hs' hh'
    (fun t z ht ↦ ⟨φ z - C * t, Set.forall_mem_range.2 fun w ↦ by
      linarith [coercive_penalty_lower_bound hφ hC ht z w, norm_nonneg (z - w)]⟩)
    (fun z ↦ ⟨TauCeti.hopfLax L φ s' z - C * h', Set.forall_mem_range.2 fun w ↦ by
      linarith [coercive_penalty_lower_bound hUs_lip hC hh' z w, norm_nonneg (z - w)]⟩) y

/-- Subsolution inequality for `hopfLaxEvo` when `φ` is `M`-Lipschitz and `L` is continuous,
convex, and superlinear. -/
theorem hopfLaxEvo_add_add_smul_le_of_lipschitz {L φ : E → ℝ} {M : NNReal}
    (hφ : LipschitzWith M φ) (hLc : Continuous L) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (x w : E) :
    hopfLaxEvo L φ (t + h) (x + h • w) ≤ hopfLaxEvo L φ t x + h * L w := by
  obtain ⟨C, hC⟩ :=
    hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup ((M : ℝ) + 1)
  have hbdd : ∀ (τ : ℝ) (z : E), 0 < τ → BddBelow (Set.range fun y ↦
      φ y + τ * L (τ⁻¹ • (z - y))) := fun τ z hτ ↦ ⟨φ z - C * τ, Set.forall_mem_range.2 fun y ↦
    by linarith [coercive_penalty_lower_bound hφ hC hτ z y, norm_nonneg (z - y)]⟩
  rcases eq_or_lt_of_le hh with rfl | hh_pos; · simp
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_add, hopfLaxEvo_zero, hopfLaxEvo_of_pos hh_pos]
      have hle := TauCeti.hopfLax_le (hbdd h (x + h • w) hh_pos) x
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul] at hle
    · rw [hopfLaxEvo_of_pos (add_pos ht_pos hh_pos), hopfLaxEvo_of_pos ht_pos]
      exact TauCeti.hopfLax_add_add_smul_le
        (hbdd (t + h) (x + h • w) (add_pos ht_pos hh_pos)) hL_conv ht_pos hh_pos.le

/-- **Initial-time deviation estimate**: there exists `C₀ ≥ 0` depending only on `M` and `L` such
that `|hopfLaxEvo L φ t x - φ x| ≤ C₀ * t` for all `M`-Lipschitz `φ`, `t ≥ 0`, and `x : E`. -/
theorem abs_hopfLax_sub_le {L : E → ℝ} (hLc : Continuous L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop) (M : NNReal) :
    ∃ C₀ ≥ 0, ∀ {φ : E → ℝ}, LipschitzWith M φ → ∀ {t : ℝ}, 0 ≤ t → ∀ x : E,
      |hopfLaxEvo L φ t x - φ x| ≤ C₀ * t := by
  obtain ⟨C, hC⟩ :=
    hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup ((M : ℝ) + 1)
  have hC0 : 0 ≤ max C (L 0) := by
    have h0 := hC 0; rw [norm_zero, mul_zero, zero_sub] at h0
    linarith [le_max_left C (L 0), le_max_right C (L 0)]
  refine ⟨max C (L 0), hC0, fun {φ} hφ {t} ht x ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
  · rw [hopfLaxEvo_of_pos ht_pos]
    have hbdd : BddBelow (Set.range fun y ↦ φ y + t * L (t⁻¹ • (x - y))) :=
      ⟨φ x - C * t, Set.forall_mem_range.2 fun y ↦
        by linarith [coercive_penalty_lower_bound hφ hC ht_pos x y, norm_nonneg (x - y)]⟩
    have hup := TauCeti.hopfLax_le_add_mul hbdd
    have hlo : φ x - C * t ≤ TauCeti.hopfLax L φ t x := TauCeti.le_hopfLax fun y ↦
      by linarith [coercive_penalty_lower_bound hφ hC ht_pos x y, norm_nonneg (x - y)]
    rw [abs_sub_le_iff]
    exact ⟨by nlinarith [le_max_right C (L 0)], by nlinarith [le_max_left C (L 0)]⟩

/-- **Uniform temporal Lipschitz estimate**: there exists `C₀ ≥ 0` depending only on `M` and `L`
such that `|hopfLaxEvo L φ (t + h) x - hopfLaxEvo L φ t x| ≤ C₀ * h` for all `M`-Lipschitz `φ`,
`t ≥ 0`, `h ≥ 0`, and `x : E`. -/
theorem abs_hopfLaxEvo_sub_hopfLaxEvo_le {L : E → ℝ} (hLc : Continuous L)
    (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop) (M : NNReal) :
    ∃ C₀ ≥ 0, ∀ {φ : E → ℝ}, LipschitzWith M φ → ∀ {t h : ℝ}, 0 ≤ t → 0 ≤ h → ∀ x : E,
      |hopfLaxEvo L φ (t + h) x - hopfLaxEvo L φ t x| ≤ C₀ * h :=
  let ⟨C₀, hC₀_nonneg, hbound⟩ := abs_hopfLax_sub_le hLc hL_sup M
  let ⟨C, hC⟩ := hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup 0
  let hL_bdd : BddBelow (Set.range L) := ⟨-C, Set.forall_mem_range.2 fun w ↦ by simpa using hC w⟩
  ⟨C₀, hC₀_nonneg, fun {φ} hφ {t h} ht hh x ↦ by
    rw [hopfLaxEvo_dynamicProgramming_of_lipschitz hφ hLc hL_conv hL_sup ht hh x]
    exact hbound (lipschitzWith_hopfLaxEvo hφ hL_bdd ht) hh x⟩

/-- Joint Lipschitz continuity of `Function.uncurry (hopfLaxEvo L φ)` on `Set.Ici 0 ×ˢ Set.univ`.
-/
theorem lipschitzOnWith_hopfLaxEvo {L φ : E → ℝ} {M : NNReal} (hφ : LipschitzWith M φ)
    (hLc : Continuous L) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop) :
    ∃ K : NNReal, LipschitzOnWith K (Function.uncurry (hopfLaxEvo L φ))
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  obtain ⟨C₀, hC₀_nonneg, htime⟩ := abs_hopfLaxEvo_sub_hopfLaxEvo_le hLc hL_conv hL_sup M
  obtain ⟨C, hC⟩ := hLc.lowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear hL_sup 0
  have hL_bdd : BddBelow (Set.range L) := ⟨-C, Set.forall_mem_range.2 fun w ↦ by simpa using hC w⟩
  refine ⟨⟨C₀, hC₀_nonneg⟩ + M, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  have htime_pq : |hopfLaxEvo L φ p.1 p.2 - hopfLaxEvo L φ q.1 p.2| ≤ C₀ * |p.1 - q.1| :=
    (le_total p.1 q.1).elim (fun hpq ↦ by
      have h1 := htime hφ hp.1 (sub_nonneg.mpr hpq) p.2; rw [add_sub_cancel] at h1
      rw [abs_sub_comm p.1 q.1, abs_of_nonneg (sub_nonneg.mpr hpq), abs_sub_comm]; exact h1)
      fun hqp ↦ by
        have h1 := htime hφ hq.1 (sub_nonneg.mpr hqp) p.2; rw [add_sub_cancel] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr hqp)]; exact h1
  have hspace_pq : |hopfLaxEvo L φ q.1 p.2 - hopfLaxEvo L φ q.1 q.2| ≤ (M : ℝ) * ‖p.2 - q.2‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_hopfLaxEvo hφ hL_bdd hq.1).dist_le_mul p.2 q.2
  have htri : |hopfLaxEvo L φ p.1 p.2 - hopfLaxEvo L φ q.1 q.2| ≤
      C₀ * |p.1 - q.1| + (M : ℝ) * ‖p.2 - q.2‖ := by
    have h := abs_add_le (hopfLaxEvo L φ p.1 p.2 - hopfLaxEvo L φ q.1 p.2)
      (hopfLaxEvo L φ q.1 p.2 - hopfLaxEvo L φ q.1 q.2)
    rw [sub_add_sub_cancel] at h; linarith
  rw [Real.dist_eq, show ((⟨C₀, hC₀_nonneg⟩ + M : NNReal) : ℝ) = C₀ + M by rfl]
  exact htri.trans ((add_le_add (mul_le_mul_of_nonneg_left
    ((Real.dist_eq p.1 q.1).symm.trans_le (le_max_left _ _)) hC₀_nonneg) (mul_le_mul_of_nonneg_left
    ((dist_eq_norm p.2 q.2).symm.trans_le (le_max_right _ _)) M.coe_nonneg)).trans_eq
    (by rw [Prod.dist_eq]; ring))

/-- Joint continuity of `Function.uncurry (hopfLaxEvo L φ)` on `Set.Ici 0 ×ˢ Set.univ`. -/
theorem continuousOn_hopfLaxEvo {L φ : E → ℝ} {M : NNReal} (hφ : LipschitzWith M φ)
    (hLc : Continuous L) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_sup : Tendsto (fun w : E ↦ L w / ‖w‖) (cocompact E) atTop) :
    ContinuousOn (Function.uncurry (hopfLaxEvo L φ)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
  (lipschitzOnWith_hopfLaxEvo hφ hLc hL_conv hL_sup).choose_spec.continuousOn

end CoerciveMinimizerAndTemporal

/-! ### Section 4: Legendre–Fenchel Duality and Evolutionary Hamilton–Jacobi Solutions -/

section ViscositySolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convexity of the real-valued Legendre–Fenchel conjugate of a continuous superlinear Hamiltonian.
-/
theorem convexOn_fenchelConjugate_toReal {H : E → ℝ} (hHc : Continuous H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop) :
    ConvexOn ℝ Set.univ (TauCeti.legendreTransformToReal H) := by
  have hconv := TauCeti.convexOn_toReal
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)))
    (fun w ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (H 0)) w)
  have huniv : {w : E | TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) w ≠ ⊤} =
      Set.univ :=
    Set.eq_univ_of_forall
      (hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hH_sup)
  rw [show TauCeti.legendreTransformToReal H =
      fun x ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) x).toReal from
    funext (TauCeti.legendreTransformToReal_apply H)]
  rwa [huniv] at hconv

/-- Continuity of the real-valued Legendre–Fenchel conjugate of a continuous superlinear
Hamiltonian on a finite-dimensional real inner product space. -/
theorem continuous_fenchelConjugate_toReal {H : E → ℝ} (hHc : Continuous H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop) :
    Continuous (TauCeti.legendreTransformToReal H) :=
  continuousOn_univ.mp ((convexOn_fenchelConjugate_toReal hHc hH_sup).continuousOn isOpen_univ)

/-- Superlinearity of the real-valued Legendre–Fenchel conjugate of a continuous superlinear
Hamiltonian. -/
theorem superlinear_fenchelConjugate_toReal {H : E → ℝ} (hHc : Continuous H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop) :
    Tendsto (fun w : E ↦ TauCeti.legendreTransformToReal H w / ‖w‖) (cocompact E) atTop := by
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hH_sup
  rw [Filter.tendsto_atTop]; intro M_bound
  let R : ℝ := max M_bound 0 + 1; have hR_pos : 0 < R := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image hHc.continuousOn
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max 1 (|B| + 1))] with
    w hw_norm
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hw_norm)
  let p : E := (R / ‖w‖) • w
  have hp_mem : p ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw_pos.ne']
  have hfy := TauCeti.inner_le_add_legendreTransformToReal (hfin w) p
  have hinner : ⟪p, w⟫_ℝ = R * ‖w‖ := by
    dsimp only [p]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hw_pos.ne']
  have hLw : R * ‖w‖ - B ≤ TauCeti.legendreTransformToReal H w := by
    linarith [hB (Set.mem_image_of_mem H hp_mem)]
  have hBdiv : B / ‖w‖ ≤ 1 :=
    (div_le_one hw_pos).mpr
      (by linarith [le_abs_self B, (le_max_right 1 (|B| + 1)).trans hw_norm])
  have hdiv : R - B / ‖w‖ ≤ TauCeti.legendreTransformToReal H w / ‖w‖ :=
    (by rw [sub_div, mul_div_cancel_right₀ _ hw_pos.ne'] :
      R - B / ‖w‖ = (R * ‖w‖ - B) / ‖w‖).trans_le (div_le_div_of_nonneg_right hLw hw_pos.le)
  linarith [show M_bound ≤ R - 1 by dsimp only [R]; linarith [le_max_left M_bound 0]]

/-- **Fenchel–Moreau biconjugate identity**: for a continuous, convex, superlinear Hamiltonian
`H : E → ℝ` on a finite-dimensional real inner product space,
`H p = ⨆ w : E, ⟪p, w⟫_ℝ - (fenchelConjugate (innerₗ E) (fun q ↦ (H q : EReal)) w).toReal`. -/
theorem fenchelMoreau_eq_iSup_sub {H : E → ℝ} (hHc : Continuous H)
    (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop) (p : E) :
    H p = ⨆ w : E, ⟪p, w⟫_ℝ -
      (TauCeti.fenchelConjugate (innerₗ E) (fun q ↦ (H q : EReal)) w).toReal := by
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hH_sup
  have hL_cont := continuous_fenchelConjugate_toReal hHc hH_sup
  have hL_sup := superlinear_fenchelConjugate_toReal hHc hH_sup
  have hgreatest := hL_cont.lowerSemicontinuous.isGreatest_legendreTransformToReal hL_sup p
  have hbiconj := congrFun (hH_conv.legendreTransformToReal_legendreTransformToReal
    hHc.lowerSemicontinuous hfin) p
  rw [← hbiconj, ← hgreatest.csSup_eq]
  exact iSup_congr fun w ↦ by rw [real_inner_comm, TauCeti.legendreTransformToReal_apply]

omit [FiniteDimensional ℝ E] in
private lemma fderiv_uncurry_pair [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) (a : ℝ) (w : E) :
    fderiv ℝ (Function.uncurry φ) (t₀, x₀) (a, w) =
      a * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ := by
  let Φ : ℝ × E → ℝ := Function.uncurry φ
  have hΦ_diff : DifferentiableAt ℝ Φ (t₀, x₀) := hφ.differentiableAt one_ne_zero
  have hd_t : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ Φ (t₀, x₀) (1, 0) := by
    have h := (hΦ_diff.hasFDerivAt.comp t₀
      ((hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x₀ t₀))).hasDerivAt.deriv
    exact h
  have hg_x : ⟪gradient (φ t₀) x₀, w⟫_ℝ = fderiv ℝ Φ (t₀, x₀) (0, w) := by
    have hslice : HasFDerivAt (φ t₀)
        (fderiv ℝ Φ (t₀, x₀) ∘SL ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E)) x₀ :=
      hΦ_diff.hasFDerivAt.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))
    rw [gradient, hslice.fderiv, InnerProductSpace.toDual_symm_apply]
    simp
  rw [show (a, w) = a • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) by ext <;> simp, map_add, map_smul,
    smul_eq_mul, hd_t, hg_x]

omit [FiniteDimensional ℝ E] in
private lemma deriv_spaceTime_ray [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) (w : E) :
    HasDerivAt (fun s : ℝ ↦ φ (t₀ + s) (x₀ + s • w))
      (deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ) 0 := by
  let Φ : ℝ × E → ℝ := Function.uncurry φ
  have hcomp := ((by simpa only [add_zero, zero_smul] using
    (hφ.differentiableAt one_ne_zero).hasFDerivAt :
      HasFDerivAt Φ (fderiv ℝ Φ (t₀, x₀)) (t₀ + (0 : ℝ), x₀ + (0 : ℝ) • w)).comp 0
    ((by simpa using (hasFDerivAt_id (0 : ℝ)).const_add t₀ :
      HasFDerivAt (fun s : ℝ ↦ t₀ + s) (ContinuousLinearMap.id ℝ ℝ) 0).prodMk
      (((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add x₀))).hasDerivAt
  have hpt : ((ContinuousLinearMap.id ℝ ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) 1 =
      ((1 : ℝ), w) := by ext <;> simp
  change HasDerivAt (fun s : ℝ ↦ φ (t₀ + s) (x₀ + s • w)) _ 0 at hcomp
  rwa [ContinuousLinearMap.comp_apply, hpt, fderiv_uncurry_pair hφ 1 w, one_mul] at hcomp

/-- **Viscosity subsolution property of `hopfLaxEvo`**: for a continuous, convex, superlinear
Hamiltonian `H` and its Legendre–Fenchel conjugate `L`, and any `M`-Lipschitz initial datum `G`,
`hopfLaxEvo L G` is an evolutionary Hamilton–Jacobi viscosity subsolution on `(0, ∞) × E`. -/
theorem isEvolutiveHJSubsolutionOn_hopfLaxEvo {H G : E → ℝ} {M : NNReal}
    (hHc : Continuous H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop) (hG : LipschitzWith M G) :
    IsEvolutiveHJSubsolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ
      (hopfLaxEvo (TauCeti.legendreTransformToReal H) G) := by
  let L : E → ℝ := TauCeti.legendreTransformToReal H
  let u : ℝ → E → ℝ := hopfLaxEvo L G
  have hLc := continuous_fenchelConjugate_toReal hHc hH_sup
  have hL_conv := convexOn_fenchelConjugate_toReal hHc hH_sup
  have hL_sup := superlinear_fenchelConjugate_toReal hHc hH_sup
  rw [isEvolutiveHJSubsolutionOn_iff]; intro t₀ x₀ φ hφ htouch
  rw [touchesEvoFromAboveOn_iff] at htouch; rcases htouch with ⟨ht₀, _, heq, hle⟩
  have ht₀_pos : 0 < t₀ := ht₀
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
  have h_le_L : ∀ w : E, deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ ≤ L w := by
    intro w; let g : ℝ → ℝ := fun s ↦ φ (t₀ + s) (x₀ + s • w)
    have hray_tend : Tendsto (fun h : ℝ ↦ (t₀ - h, x₀ - h • w)) (𝓝[>] 0) (𝓝 (t₀, x₀)) :=
      ((by fun_prop : Continuous (fun h : ℝ ↦ (t₀ - h, x₀ - h • w))).tendsto' 0 (t₀, x₀)
        (by simp)).mono_left nhdsWithin_le_nhds
    have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ * (g 0 - g (-h)) ≤ L w := by
      filter_upwards [self_mem_nhdsWithin, ((continuous_id.tendsto' 0 0 rfl).mono_left
        nhdsWithin_le_nhds).eventually (Iio_mem_nhds ht₀_pos), hray_tend.eventually hle]
        with h (hh : 0 < h) hht hth
      have hdyn := hopfLaxEvo_add_add_smul_le_of_lipschitz hG hLc hL_conv hL_sup
        (sub_pos.mpr hht).le hh.le (x₀ - h • w) w
      change hopfLaxEvo L G (t₀ - h + h) (x₀ - h • w + h • w) ≤
        hopfLaxEvo L G (t₀ - h) (x₀ - h • w) + h * L w at hdyn
      rw [sub_add_cancel t₀ h, sub_add_cancel x₀ (h • w)] at hdyn
      have hg0 : g 0 = u t₀ x₀ := by simpa [g] using heq.symm
      have hgh : u (t₀ - h) (x₀ - h • w) ≤ g (-h) := by
        simpa [g, sub_eq_add_neg, neg_smul] using hth
      rw [inv_mul_le_iff₀ hh]; linarith
    have hslope_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * (g 0 - g (-h))) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ)) := by
      have hneg_tend : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
          Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ neg_ne_zero.mpr hh.ne'⟩
      refine ((hasDerivAt_iff_tendsto_slope.mp (deriv_spaceTime_ray hφ w)).comp hneg_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [Function.comp_apply, slope_def_field, sub_zero, inv_eq_one_div]
      field_simp [hh.ne']; ring
    exact le_of_tendsto hslope_lim hbound
  rw [fenchelMoreau_eq_iSup_sub hHc hH_conv hH_sup]
  simp_rw [← TauCeti.legendreTransformToReal_apply]
  have hsup_le : (⨆ w : E, ⟪gradient (φ t₀) x₀, w⟫_ℝ - L w) ≤ -deriv (fun t ↦ φ t x₀) t₀ :=
    ciSup_le fun w ↦ by linarith [h_le_L w]
  linarith

/-- **Viscosity supersolution property of `hopfLaxEvo`**: for a continuous, superlinear
Hamiltonian `H` and its Legendre–Fenchel conjugate `L`, and any `M`-Lipschitz initial datum `G`,
`hopfLaxEvo L G` is an evolutionary Hamilton–Jacobi viscosity supersolution on `(0, ∞) × E`. -/
theorem isEvolutiveHJSupersolutionOn_hopfLaxEvo {H G : E → ℝ} {M : NNReal}
    (hHc : Continuous H) (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop)
    (hG : LipschitzWith M G) :
    IsEvolutiveHJSupersolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ
      (hopfLaxEvo (TauCeti.legendreTransformToReal H) G) := by
  let L : E → ℝ := TauCeti.legendreTransformToReal H
  let u : ℝ → E → ℝ := hopfLaxEvo L G
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hH_sup
  have hLc := continuous_fenchelConjugate_toReal hHc hH_sup
  have hL_conv := convexOn_fenchelConjugate_toReal hHc hH_sup
  have hL_sup := superlinear_fenchelConjugate_toReal hHc hH_sup
  have hL_bdd : BddBelow (Set.range L) :=
    ⟨-H 0, Set.forall_mem_range.2 fun w ↦
      TauCeti.neg_apply_zero_le_legendreTransformToReal (hfin w)⟩
  obtain ⟨R₀, _, hmin⟩ := exists_isMinOn_hopfLax hLc hL_sup M
  rw [isEvolutiveHJSupersolutionOn_iff]; intro t₀ x₀ φ hφ htouch
  rw [touchesEvoFromBelowOn_iff] at htouch; rcases htouch with ⟨ht₀, _, heq, hle⟩
  have ht₀_pos : 0 < t₀ := ht₀
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hle
  let Φ : ℝ × E → ℝ := Function.uncurry φ
  have hΦ_diff : DifferentiableAt ℝ Φ (t₀, x₀) := hφ.differentiableAt one_ne_zero
  by_contra hneg; push Not at hneg
  set gap : ℝ := -(deriv (fun t ↦ φ t x₀) t₀ + H (gradient (φ t₀) x₀))
  have hgap : 0 < gap := neg_pos.mpr hneg
  let K₀ : ℝ := max 1 R₀; have hK₀ : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  set ε : ℝ := gap / (2 * K₀); have hε : 0 < ε := div_pos hgap (mul_pos two_pos hK₀)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hΦ_diff.hasFDerivAt.isLittleO hε)
  set r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁_pos hr₂_pos
  set h : ℝ := min (t₀ / 2) (r / (2 * K₀))
  have hh : 0 < h := lt_min (half_pos ht₀_pos) (div_pos hr (mul_pos two_pos hK₀))
  set s : ℝ := t₀ - h
  have hs : 0 < s := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self ht₀_pos))
  obtain ⟨y, _, hy_val, hy_dist⟩ := hmin (lipschitzWith_hopfLaxEvo hG hL_bdd hs.le) hh x₀
  have hdyn : u t₀ x₀ = u s y + h * L (h⁻¹ • (x₀ - y)) := by
    have h1 : hopfLaxEvo L G t₀ x₀ = hopfLaxEvo L (u s) h x₀ := by
      have hdp := hopfLaxEvo_dynamicProgramming_of_lipschitz hG hLc hL_conv hL_sup
        hs.le hh.le x₀
      rw [sub_add_cancel t₀ h] at hdp
      exact hdp
    rw [hopfLaxEvo_of_pos hh] at h1; exact h1.trans hy_val
  let w : E := h⁻¹ • (x₀ - y); have hdx : ‖y - x₀‖ ≤ R₀ * h := by rwa [norm_sub_rev]
  have hdt : |s - t₀| = h := by rw [show s - t₀ = -h by simp [s], abs_neg, abs_of_pos hh]
  have hnorm_vec : ‖(s, y) - (t₀, x₀)‖ ≤ h * K₀ := by
    rw [← dist_eq_norm, Prod.dist_eq, Real.dist_eq, dist_eq_norm, hdt]
    exact max_le (((one_mul h).symm.trans_le (mul_le_mul_of_nonneg_right
      (le_max_left 1 R₀) hh.le)).trans_eq (mul_comm K₀ h))
      ((hdx.trans (mul_le_mul_of_nonneg_right (le_max_right 1 R₀) hh.le)).trans_eq (mul_comm K₀ h))
  have hq_dist : dist (s, y) (t₀, x₀) < r := by
    rw [dist_eq_norm]
    linarith [(mul_le_mul_of_nonneg_right (min_le_right (t₀ / 2) (r / (2 * K₀))) hK₀.le).trans_eq
      (by field_simp [hK₀.ne'] : (r / (2 * K₀)) * K₀ = r / 2), half_lt_self hr]
  have hφ_le_u : φ s y ≤ u s y := hr₁ (hq_dist.trans_le (min_le_left r₁ r₂))
  have htay := hr₂ (hq_dist.trans_le (min_le_right r₁ r₂))
  have hdiff_vec : (s, y) - (t₀, x₀) = (-h) • ((1 : ℝ), w) := by
    ext; · simp [s]
    · simp only [Prod.snd_sub, Prod.smul_snd, w, smul_smul]
      rw [show (-h) * h⁻¹ = -1 by field_simp [hh.ne'], neg_one_smul, neg_sub]
  have hfderiv_eval : -fderiv ℝ Φ (t₀, x₀) ((s, y) - (t₀, x₀)) =
      h * (deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ) := by
    rw [hdiff_vec, map_smul, smul_eq_mul, fderiv_uncurry_pair hφ 1 w]; ring
  have hφ_sub_le : φ t₀ x₀ - φ s y ≤
      h * (deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ) + ε * (h * K₀) := by
    rw [Real.norm_eq_abs, abs_le] at htay
    have h2 := mul_le_mul_of_nonneg_left hnorm_vec hε.le
    change Φ (t₀, x₀) - Φ (s, y) ≤ _; linarith [htay.1]
  have hdiv_h : L w ≤ deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, w⟫_ℝ + ε * K₀ :=
    le_of_mul_le_mul_left (by change h * L (h⁻¹ • (x₀ - y)) ≤ _; linarith) hh
  have hfy : ⟪gradient (φ t₀) x₀, w⟫_ℝ ≤ H (gradient (φ t₀) x₀) + L w :=
    TauCeti.inner_le_add_legendreTransformToReal (hfin w) (gradient (φ t₀) x₀)
  linarith [show ε * K₀ = gap / 2 by dsimp only [ε]; field_simp [hK₀.ne']]

/-- **Evolutionary Hamilton–Jacobi viscosity solution theorem**: for a continuous, convex,
superlinear Hamiltonian `H : E → ℝ` on a finite-dimensional real inner product space, its
Legendre–Fenchel conjugate `L`, and any `M`-Lipschitz initial datum `G`, `hopfLaxEvo L G` is an
evolutionary Hamilton–Jacobi viscosity solution of `∂ₜ u + H (∇ u) = 0` on `(0, ∞) × E`. -/
theorem isEvolutiveHJSolutionOn_hopfLaxEvo {H G : E → ℝ} {M : NNReal}
    (hHc : Continuous H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop) (hG : LipschitzWith M G) :
    IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ
      (hopfLaxEvo (TauCeti.legendreTransformToReal H) G) :=
  isEvolutiveHJSolutionOn_iff.mpr ⟨isEvolutiveHJSubsolutionOn_hopfLaxEvo hHc hH_conv hH_sup hG,
    isEvolutiveHJSupersolutionOn_hopfLaxEvo hHc hH_sup hG⟩

end ViscositySolution

end TauCeti.PDE
