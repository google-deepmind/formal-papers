/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Topology.FixedPoint.Kakutani
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Pseudomonotone Operators, Clarke Composition Operators, and Browder–Hess Surjectivity

This module develops single-valued and set-valued pseudomonotone operators from a real normed
space `E` into its continuous dual `StrongDual ℝ E`, proves pseudomonotonicity and Hahn–Banach
duality of Clarke generalized gradient composition operators `ψ^* ∘ ∂_C φ ∘ ψ`, derives the
proximal subgradient inequality under relaxed monotonicity, shows non-surjectivity of compact
linear operators onto infinite-dimensional Banach spaces, and establishes the Browder–Hess
surjectivity theorem for sums of strongly monotone pseudomonotone operators and linearly growing
set-valued pseudomonotone operators in separable reflexive real Banach spaces.

## Main declarations

* Single-valued operators: `TauCeti.IsMonotoneDual`, `TauCeti.IsStronglyMonotoneDual`,
  `TauCeti.IsBoundedOperator`, `TauCeti.IsDemicontinuous`, `TauCeti.IsPseudomonotoneDual`,
  `TauCeti.IsMonotoneDual.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous`,
  `TauCeti.IsStronglyMonotoneDual.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous`,
  and equivalence lemmas with `Filter.limsup` and `Filter.liminf` on bounded sequences.
* Set-valued operators: `TauCeti.IsSetPseudomonotoneDual` and weak upper-semicontinuity /
  closed-graph bridge lemmas on finite-dimensional subspaces.
* Compact operators, Clarke composition, and relaxed monotonicity:
  `TauCeti.IsCompactOperator.tendsto_of_tendsto_toWeakSpace`,
  `TauCeti.not_surjective_of_isCompactOperator_of_infiniteDimensional`,
  `TauCeti.exists_mem_precomp_clarkeSubdiff_eq_iff`,
  `TauCeti.le_sub_add_sq_of_mem_clarkeSubdiff_of_relaxedMonotone`,
  `TauCeti.isSetPseudomonotoneDual_comp_clarkeSubdiff`, and
  `TauCeti.norm_le_of_mem_comp_clarkeSubdiff`.
* Surjectivity: `TauCeti.exists_mem_add_of_isPseudomonotoneDual`.
* Non-vacuity and sharpness witnesses: concrete surjectivity witness on `ℝ` for `T(x) = x` and
  `G(x) = ∂_C |·|(x)`, and a counterexample showing `c_G < c_T` cannot be relaxed to `c_G = c_T`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set TauCeti Topology TopologicalSpace
open scoped NNReal

namespace VariationalAnalysis

/-! ### Auxiliary real `limsup` / `liminf` characterizations -/

section FilterBounds

/-- For a real sequence `a` bounded above and below, `Filter.limsup a atTop ≤ c` is equivalent to
`∀ ε > 0, ∀ᶠ n in atTop, a n ≤ c + ε`. -/
theorem limsup_le_iff_forall_pos_eventually_le {a : ℕ → ℝ} {c : ℝ}
    (ha_ge : atTop.IsBoundedUnder (· ≥ ·) a) (ha_le : atTop.IsBoundedUnder (· ≤ ·) a) :
    Filter.limsup a atTop ≤ c ↔ ∀ ε > 0, ∀ᶠ n in atTop, a n ≤ c + ε := by
  constructor
  · intro h ε hε
    have hlt : Filter.limsup a atTop < c + ε := h.trans_lt (lt_add_of_pos_right c hε)
    exact (Filter.eventually_lt_of_limsup_lt hlt ha_le).mono fun _ hn ↦ hn.le
  · intro h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact Filter.limsup_le_of_le ha_ge.isCoboundedUnder_le (h ε hε)

/-- For a real sequence `a` bounded above and below, `c ≤ Filter.liminf a atTop` is equivalent to
`∀ ε > 0, ∀ᶠ n in atTop, c - ε ≤ a n`. -/
theorem le_liminf_iff_forall_pos_eventually_le {a : ℕ → ℝ} {c : ℝ}
    (ha_ge : atTop.IsBoundedUnder (· ≥ ·) a) (ha_le : atTop.IsBoundedUnder (· ≤ ·) a) :
    c ≤ Filter.liminf a atTop ↔ ∀ ε > 0, ∀ᶠ n in atTop, c - ε ≤ a n := by
  constructor
  · intro h ε hε
    have hlt : c - ε < Filter.liminf a atTop := (sub_lt_self c hε).trans_le h
    exact (Filter.eventually_lt_of_lt_liminf hlt ha_ge).mono fun _ hn ↦ hn.le
  · intro h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle : c - ε ≤ Filter.liminf a atTop :=
      Filter.le_liminf_of_le ha_le.isCoboundedUnder_ge (h ε hε)
    linarith

end FilterBounds

/-! ### Single-valued monotone, bounded, demicontinuous, and pseudomonotone operators -/

section SingleValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dual-valued operator `B : E → StrongDual ℝ E` is monotone if
`0 ≤ (B x - B y) (x - y)` for all `x, y : E`. -/
def IsMonotoneDual (B : E → StrongDual ℝ E) : Prop :=
  ∀ x y : E, 0 ≤ (B x - B y) (x - y)

/-- Definitional characterization of `TauCeti.IsMonotoneDual`. -/
theorem isMonotoneDual_def (B : E → StrongDual ℝ E) :
    IsMonotoneDual B ↔ ∀ x y : E, 0 ≤ (B x - B y) (x - y) := Iff.rfl

@[simp, grind =]
theorem isMonotoneDual_iff {B : E → StrongDual ℝ E} :
    IsMonotoneDual B ↔ ∀ x y : E, 0 ≤ (B x - B y) (x - y) := Iff.rfl

/-- A dual-valued operator `B : E → StrongDual ℝ E` is strongly monotone with modulus `m` if
`0 < m` and `m * ‖x - y‖ ^ 2 ≤ (B x - B y) (x - y)` for all `x, y : E`. -/
def IsStronglyMonotoneDual (B : E → StrongDual ℝ E) (m : ℝ) : Prop :=
  0 < m ∧ ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ (B x - B y) (x - y)

/-- Definitional characterization of `TauCeti.IsStronglyMonotoneDual`. -/
theorem isStronglyMonotoneDual_def (B : E → StrongDual ℝ E) (m : ℝ) :
    IsStronglyMonotoneDual B m ↔ 0 < m ∧ ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ (B x - B y) (x - y) :=
  Iff.rfl

@[simp, grind =]
theorem isStronglyMonotoneDual_iff {B : E → StrongDual ℝ E} {m : ℝ} :
    IsStronglyMonotoneDual B m ↔ 0 < m ∧ ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ (B x - B y) (x - y) :=
  Iff.rfl

/-- Every strongly monotone dual-valued operator is monotone. -/
theorem IsStronglyMonotoneDual.isMonotoneDual {B : E → StrongDual ℝ E} {m : ℝ}
    (hB : IsStronglyMonotoneDual B m) : IsMonotoneDual B := fun x y ↦
  le_trans (mul_nonneg hB.1.le (sq_nonneg _)) (hB.2 x y)

/-- A dual-valued operator `B : E → StrongDual ℝ E` is bounded if it maps bounded subsets of `E`
to bounded subsets of `StrongDual ℝ E`. -/
def IsBoundedOperator (B : E → StrongDual ℝ E) : Prop :=
  ∀ s : Set E, IsBounded s → IsBounded (B '' s)

/-- Definitional characterization of `TauCeti.IsBoundedOperator`. -/
theorem isBoundedOperator_def (B : E → StrongDual ℝ E) :
    IsBoundedOperator B ↔ ∀ s : Set E, IsBounded s → IsBounded (B '' s) := Iff.rfl

@[simp, grind =]
theorem isBoundedOperator_iff {B : E → StrongDual ℝ E} :
    IsBoundedOperator B ↔ ∀ s : Set E, IsBounded s → IsBounded (B '' s) := Iff.rfl

/-- A dual-valued operator `B : E → StrongDual ℝ E` is demicontinuous if norm convergence
`u n → x` in `E` implies weak-* convergence `B (u n) v → B x v` for every `v : E`. -/
def IsDemicontinuous (B : E → StrongDual ℝ E) : Prop :=
  ∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
    ∀ v : E, Tendsto (fun n ↦ B (u n) v) atTop (𝓝 (B x v))

/-- Definitional characterization of `TauCeti.IsDemicontinuous`. -/
theorem isDemicontinuous_def (B : E → StrongDual ℝ E) :
    IsDemicontinuous B ↔ ∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
      ∀ v : E, Tendsto (fun n ↦ B (u n) v) atTop (𝓝 (B x v)) := Iff.rfl

@[simp, grind =]
theorem isDemicontinuous_iff {B : E → StrongDual ℝ E} :
    IsDemicontinuous B ↔ ∀ (u : ℕ → E) (x : E), Tendsto u atTop (𝓝 x) →
      ∀ v : E, Tendsto (fun n ↦ B (u n) v) atTop (𝓝 (B x v)) := Iff.rfl

/-- Every continuous dual-valued operator is demicontinuous. -/
theorem isDemicontinuous_of_continuous {B : E → StrongDual ℝ E} (hB : Continuous B) :
    IsDemicontinuous B := fun _ x hu v ↦
  ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (B x)).comp ((hB.tendsto x).comp hu)

/-- A single-valued operator `B : E → StrongDual ℝ E` is pseudomonotone if it is bounded and
whenever `u n ⇀ x` weakly in `E` with `limsup B (u n) (u n - x) ≤ 0` (expressed without
totalization as `∀ ε > 0, ∀ᶠ n, B (u n) (u n - x) ≤ ε`), one has
`B x (x - y) ≤ liminf B (u n) (u n - y)` (expressed as
`∀ ε > 0, ∀ᶠ n, B x (x - y) - ε ≤ B (u n) (u n - y)`) for every `y : E`. -/
def IsPseudomonotoneDual (B : E → StrongDual ℝ E) : Prop :=
  IsBoundedOperator B ∧
    ∀ (u : ℕ → E) (x : E),
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      (∀ ε > 0, ∀ᶠ n in atTop, B (u n) (u n - x) ≤ ε) →
      ∀ y : E, ∀ ε > 0, ∀ᶠ n in atTop, B x (x - y) - ε ≤ B (u n) (u n - y)

/-- Definitional characterization of `TauCeti.IsPseudomonotoneDual`. -/
theorem isPseudomonotoneDual_def (B : E → StrongDual ℝ E) :
    IsPseudomonotoneDual B ↔
      IsBoundedOperator B ∧
        ∀ (u : ℕ → E) (x : E),
          Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
          (∀ ε > 0, ∀ᶠ n in atTop, B (u n) (u n - x) ≤ ε) →
          ∀ y : E, ∀ ε > 0, ∀ᶠ n in atTop, B x (x - y) - ε ≤ B (u n) (u n - y) := Iff.rfl

@[simp, grind =]
theorem isPseudomonotoneDual_iff {B : E → StrongDual ℝ E} :
    IsPseudomonotoneDual B ↔
      IsBoundedOperator B ∧
        ∀ (u : ℕ → E) (x : E),
          Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
          (∀ ε > 0, ∀ᶠ n in atTop, B (u n) (u n - x) ≤ ε) →
          ∀ y : E, ∀ ε > 0, ∀ᶠ n in atTop, B x (x - y) - ε ≤ B (u n) (u n - y) := Iff.rfl

/-- For a bounded operator `B` and a weakly convergent sequence `u n ⇀ x`, the pairing sequence
`n ↦ B (u n) (u n - y)` is bounded both above and below for every `y : E`. -/
theorem IsBoundedOperator.isBoundedUnder_pairing_of_tendsto_toWeakSpace
    {B : E → StrongDual ℝ E} (hB : IsBoundedOperator B) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) (y : E) :
    atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ B (u n) (u n - y)) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ B (u n) (u n - y)) := by
  have hu_bdd : IsBounded (range u) := hu.isBounded_range_of_toWeakSpace
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hB _ hu_bdd)
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM _ (mem_range_self 0))
  have hC0 : 0 ≤ C := (norm_nonneg (B (u 0))).trans (hC _ (mem_image_of_mem B (mem_range_self 0)))
  have hbound : ∀ n, |B (u n) (u n - y)| ≤ C * (M + ‖y‖) := fun n ↦ by
    calc |B (u n) (u n - y)| = ‖B (u n) (u n - y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B (u n)‖ * ‖u n - y‖ := (B (u n)).le_opNorm _
      _ ≤ C * (‖u n‖ + ‖y‖) := by
          gcongr
          · exact hC _ (mem_image_of_mem B (mem_range_self n))
          · exact norm_sub_le _ _
      _ ≤ C * (M + ‖y‖) := by
          gcongr
          exact hM _ (mem_range_self n)
  refine ⟨⟨-(C * (M + ‖y‖)), ?_⟩, ⟨C * (M + ‖y‖), ?_⟩⟩
  · rw [eventually_map]
    exact Eventually.of_forall fun n ↦ (abs_le.mp (hbound n)).1
  · rw [eventually_map]
    exact Eventually.of_forall fun n ↦ (abs_le.mp (hbound n)).2

/-- Classical `limsup`/`liminf` characterization of `TauCeti.IsPseudomonotoneDual`. -/
theorem isPseudomonotoneDual_iff_limsup_liminf {B : E → StrongDual ℝ E} :
    IsPseudomonotoneDual B ↔
      IsBoundedOperator B ∧
        ∀ (u : ℕ → E) (x : E),
          Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
          Filter.limsup (fun n ↦ B (u n) (u n - x)) atTop ≤ 0 →
          ∀ y : E, B x (x - y) ≤ Filter.liminf (fun n ↦ B (u n) (u n - y)) atTop := by
  refine and_congr_right fun hB ↦ ⟨fun h u x hu hlim y ↦ ?_, fun h u x hu hlim y ↦ ?_⟩
  · have ⟨hx_ge, hx_le⟩ := hB.isBoundedUnder_pairing_of_tendsto_toWeakSpace hu x
    have ⟨hy_ge, hy_le⟩ := hB.isBoundedUnder_pairing_of_tendsto_toWeakSpace hu y
    rw [le_liminf_iff_forall_pos_eventually_le hy_ge hy_le]
    have hlim' : ∀ ε > 0, ∀ᶠ n in atTop, B (u n) (u n - x) ≤ ε := by
      simpa using (limsup_le_iff_forall_pos_eventually_le hx_ge hx_le).mp hlim
    exact h u x hu hlim' y
  · have ⟨hx_ge, hx_le⟩ := hB.isBoundedUnder_pairing_of_tendsto_toWeakSpace hu x
    have ⟨hy_ge, hy_le⟩ := hB.isBoundedUnder_pairing_of_tendsto_toWeakSpace hu y
    have hlim' : Filter.limsup (fun n ↦ B (u n) (u n - x)) atTop ≤ 0 :=
      (limsup_le_iff_forall_pos_eventually_le hx_ge hx_le).mpr (by simpa using hlim)
    exact (le_liminf_iff_forall_pos_eventually_le hy_ge hy_le).mp (h u x hu hlim' y)

/-- **Minty's theorem for single-valued pseudomonotonicity**: every bounded, demicontinuous,
monotone operator `B : E → StrongDual ℝ E` is pseudomonotone. -/
theorem IsMonotoneDual.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous
    {B : E → StrongDual ℝ E} (hmono : IsMonotoneDual B) (hbdd : IsBoundedOperator B)
    (hdemi : IsDemicontinuous B) : IsPseudomonotoneDual B := by
  refine ⟨hbdd, fun u x hu hlimsup y ε hε ↦ ?_⟩
  have hu_eval : ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
  have hBux_lim : Tendsto (fun n ↦ B (u n) (u n - x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlow : ∀ᶠ n in atTop, -(δ / 2) ≤ B x (u n - x) := by
      have h0 : Tendsto (fun n ↦ B x (u n - x)) atTop (𝓝 0) := by
        simpa [map_sub, sub_self] using (hu_eval (B x)).sub_const (B x x)
      exact (h0.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hδ)))).mono fun _ hn ↦ hn.le
    filter_upwards [hlow, hlimsup (δ / 2) (half_pos hδ)] with n hn_low hn_hi
    have hmon : B x (u n - x) ≤ B (u n) (u n - x) := by
      have h0 := hmono (u n) x
      simp only [sub_apply] at h0
      linarith
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have hdemi_ray : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      B x (x - y) - ε / 4 ≤ B (x + t • (y - x)) (x - y) := by
    let w : ℕ → E := fun k ↦ x + (1 / ((k : ℝ) + 2)) • (y - x)
    have hcoef : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((↑(k + 1) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun k ↦ ?_
      simp only [Nat.cast_add, Nat.cast_one]
      ring_nf
    have hw_lim : Tendsto w atTop (𝓝 x) := by
      have hsmul : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 2)) • (y - x)) atTop
          (𝓝 ((0 : ℝ) • (y - x))) := hcoef.smul tendsto_const_nhds
      simpa [w] using (tendsto_const_nhds (x := x)).add hsmul
    have hval := hdemi w x hw_lim (x - y)
    obtain ⟨k, hk⟩ := (hval.eventually (lt_mem_nhds (sub_lt_self (B x (x - y))
      (by positivity : 0 < ε / 4)))).exists
    refine ⟨1 / ((k : ℝ) + 2), by positivity, ?_, hk.le⟩
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨t, ht0, _, ht_est⟩ := hdemi_ray
  set z : E := x + t • (y - x)
  have hBz_lim : Tendsto (fun n ↦ B z (u n - z)) atTop (𝓝 (t * B z (x - y))) := by
    have h1 : Tendsto (fun n ↦ B z (u n - z)) atTop (𝓝 (B z (x - z))) := by
      simpa [map_sub] using (hu_eval (B z)).sub_const (B z z)
    have hxz : x - z = t • (x - y) := by
      dsimp only [z]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
    simpa [hxz, map_smul, smul_eq_mul] using h1
  have hterm1 : ∀ᶠ n in atTop, t * B z (x - y) - t * (ε / 4) ≤ B z (u n - z) :=
    (hBz_lim.eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))).mono fun _ hn ↦ hn.le
  have hterm2 : ∀ᶠ n in atTop, (1 - t) * B (u n) (u n - x) ≤ t * (ε / 4) := by
    have hlim : Tendsto (fun n ↦ (1 - t) * B (u n) (u n - x)) atTop (𝓝 0) := by
      simpa using hBux_lim.const_mul (1 - t)
    exact (hlim.eventually (gt_mem_nhds (by positivity : 0 < t * (ε / 4)))).mono fun _ hn ↦ hn.le
  filter_upwards [hterm1, hterm2] with n hn1 hn2
  have hmon : B z (u n - z) ≤ B (u n) (u n - z) := by
    have h0 := hmono (u n) z
    simp only [sub_apply] at h0
    linarith
  have hdecomp : u n - z = (1 - t) • (u n - x) + t • (u n - y) := by
    dsimp only [z]
    rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  have hBun_z : B (u n) (u n - z) =
      (1 - t) * B (u n) (u n - x) + t * B (u n) (u n - y) := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hmul : t * (B x (x - y) - ε) ≤ t * B (u n) (u n - y) := by
    have hscale : t * (B x (x - y) - ε / 4) ≤ t * B z (x - y) :=
      mul_le_mul_of_nonneg_left ht_est ht0.le
    nlinarith
  exact le_of_mul_le_mul_left hmul ht0

/-- Every bounded, demicontinuous, strongly monotone operator `B : E → StrongDual ℝ E` is
pseudomonotone. -/
theorem IsStronglyMonotoneDual.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous
    {B : E → StrongDual ℝ E} {m : ℝ} (hB : IsStronglyMonotoneDual B m)
    (hbdd : IsBoundedOperator B) (hdemi : IsDemicontinuous B) : IsPseudomonotoneDual B :=
  hB.isMonotoneDual.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous hbdd hdemi

end SingleValued

/-! ### Set-valued pseudomonotone operators -/

section SetValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set-valued operator `G : E → Set (StrongDual ℝ E)` is pseudomonotone if:
1. For every `x : E`, `G x` is nonempty, norm-closed, bounded, and convex;
2. On every finite-dimensional subspace `F : Submodule ℝ E`, `G` has weak-* sequentially closed
   graph: whenever `u n → x` in `F`, `ξ n ∈ G (u n)`, and `ξ n v → η v` for every `v : E`,
   one has `η ∈ G x`;
3. Whenever `u n ⇀ x` weakly in `E`, `ξ n ∈ G (u n)`, and `∀ ε > 0, ∀ᶠ n, ξ n (u n - x) ≤ ε`,
   for every `y : E` there exists `η ∈ G x` such that
   `∀ ε > 0, ∀ᶠ n, η (x - y) - ε ≤ ξ n (u n - y)`. -/
def IsSetPseudomonotoneDual (G : E → Set (StrongDual ℝ E)) : Prop :=
  (∀ x : E, (G x).Nonempty ∧ IsClosed (G x) ∧ IsBounded (G x) ∧ Convex ℝ (G x)) ∧
  (∀ (F : Submodule ℝ E), FiniteDimensional ℝ F →
    ∀ (u : ℕ → F) (x : F) (ξ : ℕ → StrongDual ℝ E) (η : StrongDual ℝ E),
      Tendsto u atTop (𝓝 x) → (∀ n, ξ n ∈ G (u n)) →
      (∀ v : E, Tendsto (fun n ↦ ξ n v) atTop (𝓝 (η v))) → η ∈ G x) ∧
  (∀ (u : ℕ → E) (x : E) (ξ : ℕ → StrongDual ℝ E),
    (∀ n, ξ n ∈ G (u n)) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    (∀ ε > 0, ∀ᶠ n in atTop, ξ n (u n - x) ≤ ε) →
    ∀ y : E, ∃ η ∈ G x, ∀ ε > 0, ∀ᶠ n in atTop, η (x - y) - ε ≤ ξ n (u n - y))

/-- Definitional characterization of `TauCeti.IsSetPseudomonotoneDual`. -/
theorem isSetPseudomonotoneDual_def (G : E → Set (StrongDual ℝ E)) :
    IsSetPseudomonotoneDual G ↔
      (∀ x : E, (G x).Nonempty ∧ IsClosed (G x) ∧ IsBounded (G x) ∧ Convex ℝ (G x)) ∧
      (∀ (F : Submodule ℝ E), FiniteDimensional ℝ F →
        ∀ (u : ℕ → F) (x : F) (ξ : ℕ → StrongDual ℝ E) (η : StrongDual ℝ E),
          Tendsto u atTop (𝓝 x) → (∀ n, ξ n ∈ G (u n)) →
          (∀ v : E, Tendsto (fun n ↦ ξ n v) atTop (𝓝 (η v))) → η ∈ G x) ∧
      (∀ (u : ℕ → E) (x : E) (ξ : ℕ → StrongDual ℝ E),
        (∀ n, ξ n ∈ G (u n)) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        (∀ ε > 0, ∀ᶠ n in atTop, ξ n (u n - x) ≤ ε) →
        ∀ y : E, ∃ η ∈ G x, ∀ ε > 0, ∀ᶠ n in atTop, η (x - y) - ε ≤ ξ n (u n - y)) := Iff.rfl

/-- Every value `G x` of a set-valued pseudomonotone operator is nonempty. -/
theorem IsSetPseudomonotoneDual.nonempty {G : E → Set (StrongDual ℝ E)}
    (hG : IsSetPseudomonotoneDual G) (x : E) : (G x).Nonempty := (hG.1 x).1

/-- Every value `G x` of a set-valued pseudomonotone operator is norm-closed. -/
theorem IsSetPseudomonotoneDual.isClosed {G : E → Set (StrongDual ℝ E)}
    (hG : IsSetPseudomonotoneDual G) (x : E) : IsClosed (G x) := (hG.1 x).2.1

/-- Every value `G x` of a set-valued pseudomonotone operator is bounded. -/
theorem IsSetPseudomonotoneDual.isBounded {G : E → Set (StrongDual ℝ E)}
    (hG : IsSetPseudomonotoneDual G) (x : E) : IsBounded (G x) := (hG.1 x).2.2.1

/-- Every value `G x` of a set-valued pseudomonotone operator is convex. -/
theorem IsSetPseudomonotoneDual.convex {G : E → Set (StrongDual ℝ E)}
    (hG : IsSetPseudomonotoneDual G) (x : E) : Convex ℝ (G x) := (hG.1 x).2.2.2

/-- In a reflexive real normed space `E`, every norm-bounded sequence in `StrongDual ℝ E` admits
a subsequence converging weakly in `StrongDual ℝ E` (and in particular weak-* pointwise on `E`)
to a functional `η : StrongDual ℝ E` obeying the same norm bound. -/
theorem exists_subseq_weak_dual_of_bounded
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ξ : ℕ → StrongDual ℝ E} {C : ℝ} (hξ : ∀ n, ‖ξ n‖ ≤ C) :
    ∃ η : StrongDual ℝ E, ‖η‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (ξ (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) η)) := by
  have hRefl_dual : Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
    surjective_inclusionInDoubleDual_strongDual hRefl
  have hseq : IsSeqCompact (toWeakSpace ℝ (StrongDual ℝ E) '' closedBall (0 : StrongDual ℝ E) C) :=
    isSeqCompact_toWeakSpace_of_isCompact (isCompact_toWeakSpace_closedBall hRefl_dual 0 C)
  obtain ⟨-, ⟨η, hη_mem, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hξ n)))
  exact ⟨η, mem_closedBall_zero_iff.mp hη_mem, φ, hφ, hlim⟩

/-- Weak convergence in `StrongDual ℝ E` implies pointwise (weak-*) convergence on `E`. -/
theorem tendsto_eval_of_tendsto_toWeakSpace_dual {ξ : ℕ → StrongDual ℝ E} {η : StrongDual ℝ E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (ξ n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) η))) (v : E) :
    Tendsto (fun n ↦ ξ n v) atTop (𝓝 (η v)) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (NormedSpace.inclusionInDoubleDual ℝ E v)

/-- On a reflexive space `E`, if `G` is set-valued pseudomonotone and uniformly bounded on balls,
then for every finite-dimensional subspace `F` and every weakly open neighborhood `U` of `G x` in
`WeakSpace ℝ (StrongDual ℝ E)`, `G u ⊆ U` holds for `u ∈ F` sufficiently close to `x`. -/
theorem IsSetPseudomonotoneDual.eventually_image_subset_weak_open_on_finiteDimensional
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {G : E → Set (StrongDual ℝ E)} (hG : IsSetPseudomonotoneDual G)
    (hG_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ u : E, ‖u‖ ≤ R → ∀ η ∈ G u, ‖η‖ ≤ M)
    (F : Submodule ℝ E) [FiniteDimensional ℝ F] (x : F)
    {U : Set (WeakSpace ℝ (StrongDual ℝ E))} (hU_open : IsOpen U)
    (hGx_sub : toWeakSpace ℝ (StrongDual ℝ E) '' G x ⊆ U) :
    ∀ᶠ u : F in 𝓝 x, toWeakSpace ℝ (StrongDual ℝ E) '' G u ⊆ U := by
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ u : F, dist u x < 1 / ((n : ℝ) + 1) ∧
      ∃ ξ ∈ G u, toWeakSpace ℝ (StrongDual ℝ E) ξ ∉ U := by
    intro n
    by_contra hnone
    push Not at hnone
    apply hnot
    filter_upwards [Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      with u hu
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hnone u (Metric.mem_ball.mp hu) ξ hξ
  choose u hu_dist ξ hξ_mem hξ_notU using hseq
  have hu_lim : Tendsto u atTop (𝓝 x) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (hu_dist n).trans (hle.trans_lt hN)
  obtain ⟨M, hM⟩ := hG_bdd (‖(x : E)‖ + 1)
  have hξ_bdd : ∀ n, ‖ξ n‖ ≤ M := fun n ↦ hM (u n) (by
    have h1 : ‖(u n : E) - (x : E)‖ < 1 := by
      have hd : dist (u n) x < 1 :=
        (hu_dist n).trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
      simpa [dist_eq_norm] using hd
    linarith [norm_sub_norm_le (u n : E) (x : E)]) (ξ n) (hξ_mem n)
  obtain ⟨η, -, φ, hφ, hη_lim⟩ := exists_subseq_weak_dual_of_bounded hRefl hξ_bdd
  have hη_mem : η ∈ G x := hG.2.1 F inferInstance (u ∘ φ) x (ξ ∘ φ) η
    (hu_lim.comp hφ.tendsto_atTop) (fun k ↦ hξ_mem (φ k))
    (fun v ↦ tendsto_eval_of_tendsto_toWeakSpace_dual hη_lim v)
  have hη_notU : toWeakSpace ℝ (StrongDual ℝ E) η ∈ Uᶜ :=
    hU_open.isClosed_compl.mem_of_tendsto hη_lim (Eventually.of_forall fun k ↦ hξ_notU (φ k))
  exact hη_notU (hGx_sub (mem_image_of_mem _ hη_mem))

/-- On a reflexive space `E`, if `G` is set-valued pseudomonotone and uniformly bounded on balls,
then for every finite-dimensional subspace `F`, the restricted correspondence
`u ↦ (fun η ↦ η.comp F.subtypeL) '' G u` has sequentially closed graph in `F × StrongDual ℝ F`. -/
theorem IsSetPseudomonotoneDual.isSeqClosed_restrict_graph
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {G : E → Set (StrongDual ℝ E)} (hG : IsSetPseudomonotoneDual G)
    (hG_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ u : E, ‖u‖ ≤ R → ∀ η ∈ G u, ‖η‖ ≤ M)
    (F : Submodule ℝ E) [FiniteDimensional ℝ F]
    {u : ℕ → F} {x : F} {ζ : ℕ → StrongDual ℝ F} {ζ₀ : StrongDual ℝ F}
    (hu : Tendsto u atTop (𝓝 x)) (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (hmem : ∀ n, ζ n ∈ (fun η : StrongDual ℝ E ↦ η.comp F.subtypeL) '' G (u n)) :
    ζ₀ ∈ (fun η : StrongDual ℝ E ↦ η.comp F.subtypeL) '' G x := by
  choose ξ hξ_mem hξ_eq using hmem
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto u hu)
  obtain ⟨M, hM⟩ := hG_bdd R
  have hξ_bdd : ∀ n, ‖ξ n‖ ≤ M := fun n ↦
    hM (u n) (by simpa using hR _ (mem_range_self n)) (ξ n) (hξ_mem n)
  obtain ⟨η, -, φ, hφ, hη_lim⟩ := exists_subseq_weak_dual_of_bounded hRefl hξ_bdd
  have hη_mem : η ∈ G x := hG.2.1 F inferInstance (u ∘ φ) x (ξ ∘ φ) η
    (hu.comp hφ.tendsto_atTop) (fun k ↦ hξ_mem (φ k))
    (fun v ↦ tendsto_eval_of_tendsto_toWeakSpace_dual hη_lim v)
  refine ⟨η, hη_mem, ContinuousLinearMap.ext fun y ↦ ?_⟩
  have h1 : Tendsto (fun k ↦ ξ (φ k) (y : E)) atTop (𝓝 (η (y : E))) :=
    tendsto_eval_of_tendsto_toWeakSpace_dual hη_lim (y : E)
  have h2 : Tendsto (fun k ↦ ζ (φ k) y) atTop (𝓝 (ζ₀ y)) :=
    ((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto ζ₀).comp (hζ.comp hφ.tendsto_atTop)
  have heq : (fun k ↦ ξ (φ k) (y : E)) = (fun k ↦ ζ (φ k) y) := by
    ext k
    simpa using (DFunLike.congr_fun (hξ_eq (φ k)) y)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end SetValued

/-! ### Compact linear operators and Clarke generalized gradient composition -/

section ClarkeRelaxedMonotone

variable {U₂ : Type*} [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]

/-- Weak-* sequential closedness of `clarkeSubdiff φ` under norm convergence of base points:
if `φ : U₂ → ℝ` is locally Lipschitz on `Set.univ`, `v n → v₀` in `U₂`,
`ζ n ∈ clarkeSubdiff φ (v n)`, and `ζ n w → ζ₀ w` for all `w : U₂`, then
`ζ₀ ∈ clarkeSubdiff φ v₀`. -/
theorem mem_clarkeSubdiff_of_tendsto_of_tendsto_eval {φ : U₂ → ℝ}
    (hφ : LocallyLipschitzOn Set.univ φ) {v : ℕ → U₂} {v₀ : U₂} (hv : Tendsto v atTop (𝓝 v₀))
    {ζ : ℕ → StrongDual ℝ U₂} {ζ₀ : StrongDual ℝ U₂}
    (hζ_mem : ∀ n, ζ n ∈ clarkeSubdiff φ (v n))
    (hζ_eval : ∀ w : U₂, Tendsto (fun n ↦ ζ n w) atTop (𝓝 (ζ₀ w))) :
    ζ₀ ∈ clarkeSubdiff φ v₀ := by
  intro w
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : clarkeDirDeriv φ v₀ w < clarkeDirDeriv φ v₀ w + ε := lt_add_of_pos_right _ hε
  have husc := upperSemicontinuousOn_clarkeDirDeriv_left isOpen_univ hφ w v₀ (mem_univ v₀) _ hlt
  rw [nhdsWithin_univ] at husc
  have hev : ∀ᶠ n in atTop, ζ n w ≤ clarkeDirDeriv φ v₀ w + ε :=
    (hv.eventually husc).mono fun n hn ↦ (hζ_mem n w).trans hn.le
  exact le_of_tendsto (hζ_eval w) hev

/-- **Proximal subgradient inequality under relaxed monotonicity**: if `φ : U₂ → ℝ` is locally
Lipschitz on `Set.univ` and its Clarke generalized gradient satisfies the relaxed monotonicity
condition `-c_J * ‖v₁ - v₂‖ ^ 2 ≤ (θ₁ - θ₂) (v₁ - v₂)` with `0 ≤ c_J`, then every
`ζ ∈ clarkeSubdiff φ v` and `w : U₂` satisfy `ζ (w - v) ≤ φ w - φ v + c_J * ‖w - v‖ ^ 2`. -/
theorem le_sub_add_sq_of_mem_clarkeSubdiff_of_relaxedMonotone
    {φ : U₂ → ℝ} (hφ : LocallyLipschitzOn Set.univ φ) {c_J : ℝ} (hc_J : 0 ≤ c_J)
    (hrelax : ∀ v₁ v₂ : U₂, ∀ θ₁ ∈ clarkeSubdiff φ v₁, ∀ θ₂ ∈ clarkeSubdiff φ v₂,
      -c_J * ‖v₁ - v₂‖ ^ 2 ≤ (θ₁ - θ₂) (v₁ - v₂))
    {v : U₂} {ζ : StrongDual ℝ U₂} (hζ : ζ ∈ clarkeSubdiff φ v) (w : U₂) :
    ζ (w - v) ≤ φ w - φ v + c_J * ‖w - v‖ ^ 2 := by
  rcases eq_or_ne w v with rfl | hwv
  · simp
  · obtain ⟨τ, ⟨hτ0, hτ1⟩, θ, hθ_mem, hθ_eq⟩ :=
      lebourg_mvt isOpen_univ hφ (subset_univ (segment ℝ v w)) hwv.symm
    have hrel := hrelax (v + τ • (w - v)) v θ hθ_mem ζ hζ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0.le, mul_pow, map_smul,
      sub_apply, smul_eq_mul, ← hθ_eq] at hrel
    have hmul : τ * (ζ (w - v) - (φ w - φ v)) ≤ τ * (c_J * τ * ‖w - v‖ ^ 2) := by nlinarith
    have hdiv : ζ (w - v) - (φ w - φ v) ≤ c_J * τ * ‖w - v‖ ^ 2 :=
      le_of_mul_le_mul_left hmul hτ0
    have hle1 : c_J * τ * ‖w - v‖ ^ 2 ≤ c_J * ‖w - v‖ ^ 2 := by
      have : c_J * τ * ‖w - v‖ ^ 2 ≤ c_J * 1 * ‖w - v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ1.le hc_J) (sq_nonneg _)
      linarith
    linarith

end ClarkeRelaxedMonotone

section CompactClarke

variable {U₁ U₂ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]

/-- A compact linear operator `ψ : U₁ →L[ℝ] U₂` maps every weakly convergent sequence in `U₁` to
a norm-convergent sequence in `U₂`. -/
theorem IsCompactOperator.tendsto_of_tendsto_toWeakSpace {ψ : U₁ →L[ℝ] U₂}
    (hψ : IsCompactOperator ψ) {u : ℕ → U₁} {x : U₁}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ U₁ (u n)) atTop (𝓝 (toWeakSpace ℝ U₁ x))) :
    Tendsto (fun n ↦ ψ (u n)) atTop (𝓝 (ψ x)) := by
  have hu_bdd : IsBounded (range u) := hu.isBounded_range_of_toWeakSpace
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  obtain ⟨S, hS_compact, hS_sub⟩ := hψ.image_closedBall_subset_compact (σ₁₂ := RingHom.id ℝ) R
  have hmem : ∀ᶠ n in atTop, ψ (u n) ∈ S := Eventually.of_forall fun n ↦
    hS_sub ⟨u n, mem_closedBall_zero_iff.mpr (hR _ (mem_range_self n)), rfl⟩
  have hweak_img :
      Tendsto (fun n ↦ toWeakSpace ℝ U₂ (ψ (u n))) atTop (𝓝 (toWeakSpace ℝ U₂ (ψ x))) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    simpa [ContinuousLinearMap.comp_apply] using
      tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (f.comp ψ)
  exact tendsto_of_tendsto_toWeakSpace_of_isCompact hS_compact hmem hweak_img

/-- **Non-surjectivity of compact linear operators onto infinite-dimensional Banach spaces**:
if `U₁` and `U₂` are real Banach spaces with `U₂` infinite-dimensional, then no compact
continuous linear operator `ψ : U₁ →L[ℝ] U₂` is surjective. -/
theorem not_surjective_of_isCompactOperator_of_infiniteDimensional
    [CompleteSpace U₁] [CompleteSpace U₂]
    (hinf : ¬ FiniteDimensional ℝ U₂) {ψ : U₁ →L[ℝ] U₂} (hψ : IsCompactOperator ψ) :
    ¬ Function.Surjective ψ := by
  intro hsurj
  have hopen : IsOpen (ψ '' Metric.ball (0 : U₁) 1) :=
    (ψ.isOpenMap hsurj) _ Metric.isOpen_ball
  have h0 : (0 : U₂) ∈ ψ '' Metric.ball (0 : U₁) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero ψ⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hclosed_sub : Metric.closedBall (0 : U₂) (r / 2) ⊆ ψ '' Metric.ball (0 : U₁) 1 :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  obtain ⟨K, hK_compact, hK_sub⟩ :=
    hψ.image_subset_compact_of_bounded (σ₁₂ := RingHom.id ℝ) Metric.isBounded_ball
  have hcomp : IsCompact (Metric.closedBall (0 : U₂) (r / 2)) :=
    hK_compact.of_isClosed_subset Metric.isClosed_closedBall (hclosed_sub.trans hK_sub)
  exact hinf (FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr) hcomp)

/-- **Hahn–Banach equivalence between hemivariational inequalities and pullback Clarke
subdifferential inclusions**: for a continuous linear operator `ψ : U₁ →L[ℝ] U₂` (without any
surjectivity or dense-range hypothesis) and a functional `φ : U₂ → ℝ` locally Lipschitz on
`Set.univ`, there exists `η ∈ ψ^* (∂_C φ (ψ y))` with `A_y + η = g_z` if and only if
`g_z x ≤ A_y x + clarkeDirDeriv φ (ψ y) (ψ x)` for every `x : U₁`. -/
theorem exists_mem_precomp_clarkeSubdiff_eq_iff
    (ψ : U₁ →L[ℝ] U₂) {φ : U₂ → ℝ} (hφ : LocallyLipschitzOn Set.univ φ)
    (y : U₁) (A_y g_z : StrongDual ℝ U₁) :
    (∃ η ∈ (ContinuousLinearMap.precomp ℝ ψ) '' clarkeSubdiff φ (ψ y), A_y + η = g_z) ↔
      ∀ x : U₁, g_z x ≤ A_y x + clarkeDirDeriv φ (ψ y) (ψ x) := by
  constructor
  · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ x
    simp only [add_apply, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    linarith [hζ (ψ x)]
  · intro hineq
    let d : U₁ →ₗ[ℝ] ℝ := (g_z - A_y).toLinearMap
    have hd_le : ∀ x : U₁, d x ≤ clarkeDirDeriv φ (ψ y) (ψ x) := fun x ↦ by
      change g_z x - A_y x ≤ _
      linarith [hineq x]
    have hker : LinearMap.ker ψ.toLinearMap ≤ LinearMap.ker d := by
      intro x hx
      have hx0 : ψ x = 0 := hx
      have h1 : d x ≤ 0 := by simpa [hx0] using hd_le x
      have h2 : -d x ≤ 0 := by simpa [map_neg, hx0] using hd_le (-x)
      exact LinearMap.mem_ker.mpr (by linarith)
    let ℓ₀ : LinearMap.range ψ.toLinearMap →ₗ[ℝ] ℝ :=
      ((LinearMap.ker ψ.toLinearMap).liftQ d hker).comp
        ψ.toLinearMap.quotKerEquivRange.symm.toLinearMap
    have hℓ₀_apply : ∀ x : U₁,
        ℓ₀ ⟨ψ x, LinearMap.mem_range_self ψ.toLinearMap x⟩ = d x := fun x ↦ by
      have hsymm : ψ.toLinearMap.quotKerEquivRange.symm
          ⟨ψ x, LinearMap.mem_range_self ψ.toLinearMap x⟩ = Submodule.Quotient.mk x :=
        ψ.toLinearMap.quotKerEquivRange.symm_apply_eq.mpr
          (Subtype.ext (ψ.toLinearMap.quotKerEquivRange_apply_mk x)).symm
      simp [ℓ₀, hsymm]
    let f₀ : U₂ →ₗ.[ℝ] ℝ := ⟨LinearMap.range ψ.toLinearMap, ℓ₀⟩
    have hf₀ : ∀ w : f₀.domain, f₀ w ≤ clarkeDirDeriv φ (ψ y) w := by
      rintro ⟨_, ⟨x, rfl⟩⟩
      exact (hℓ₀_apply x).trans_le (hd_le x)
    obtain ⟨ζ_lin, hζ_ext, hζ_le⟩ := exists_extension_of_le_sublinear f₀
      (clarkeDirDeriv φ (ψ y))
      (fun c hc v ↦ clarkeDirDeriv_smul_of_pos isOpen_univ hφ (mem_univ (ψ y)) v hc)
      (clarkeDirDeriv_add_le isOpen_univ hφ (mem_univ (ψ y))) hf₀
    obtain ⟨K, _, hK_bd⟩ := exists_bound_abs_clarkeDirDeriv_le isOpen_univ hφ (mem_univ (ψ y))
    have hζ_bd : ∀ v : U₂, ‖ζ_lin v‖ ≤ K * ‖v‖ := fun v ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hpos := (hζ_le v).trans ((le_abs_self _).trans (hK_bd v))
      have hneg := (hζ_le (-v)).trans ((le_abs_self _).trans (hK_bd (-v)))
      rw [ζ_lin.map_neg, norm_neg] at hneg
      exact ⟨by linarith, hpos⟩
    let ζ : StrongDual ℝ U₂ := ζ_lin.mkContinuous K hζ_bd
    refine ⟨ContinuousLinearMap.precomp ℝ ψ ζ, ⟨ζ, fun v ↦ hζ_le v, rfl⟩, ?_⟩
    ext x
    have hzx : ζ (ψ x) = g_z x - A_y x :=
      (hζ_ext ⟨ψ x, LinearMap.mem_range_self ψ.toLinearMap x⟩).trans (hℓ₀_apply x)
    simp only [add_apply, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, hzx]
    ring

/-- Norm growth bound for the Clarke composition operator `W u = ψ^* (∂_C φ (ψ u))`:
if `∀ v, ∀ ζ ∈ clarkeSubdiff φ v, ‖ζ‖ ≤ c * (1 + ‖v‖)` with `0 ≤ c`, then every
`η ∈ (ContinuousLinearMap.precomp ℝ ψ) '' (clarkeSubdiff φ (ψ u))` satisfies
`‖η‖ ≤ c * ‖ψ‖ ^ 2 * ‖u‖ + c * ‖ψ‖`. -/
theorem norm_le_of_mem_comp_clarkeSubdiff (ψ : U₁ →L[ℝ] U₂) {φ : U₂ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ (v : U₂) (ζ : StrongDual ℝ U₂), ζ ∈ clarkeSubdiff φ v → ‖ζ‖ ≤ c * (1 + ‖v‖))
    (u : U₁) {η : StrongDual ℝ U₁}
    (hη : η ∈ (ContinuousLinearMap.precomp ℝ ψ) '' clarkeSubdiff φ (ψ u)) :
    ‖η‖ ≤ c * ‖ψ‖ ^ 2 * ‖u‖ + c * ‖ψ‖ := by
  rcases hη with ⟨ζ, hζ, rfl⟩
  have hζ_bd : ‖ζ‖ ≤ c * (1 + ‖ψ u‖) := hgrowth (ψ u) ζ hζ
  calc ‖ContinuousLinearMap.precomp ℝ ψ ζ‖
      = ‖ζ.comp ψ‖ := rfl
    _ ≤ ‖ζ‖ * ‖ψ‖ := ζ.opNorm_comp_le ψ
    _ ≤ (c * (1 + ‖ψ u‖)) * ‖ψ‖ := mul_le_mul_of_nonneg_right hζ_bd (norm_nonneg ψ)
    _ ≤ (c * (1 + ‖ψ‖ * ‖u‖)) * ‖ψ‖ := by gcongr; exact ψ.le_opNorm u
    _ = c * ‖ψ‖ ^ 2 * ‖u‖ + c * ‖ψ‖ := by ring

/-- **Pseudomonotonicity of compact Clarke subdifferential compositions**
(Migórski–Ochal–Sofonea, Proposition 5.6): let `U₁, U₂` be real normed spaces with `U₂` reflexive,
`ψ : U₁ →L[ℝ] U₂` a compact linear operator, and `φ : U₂ → ℝ` locally Lipschitz on `Set.univ`
with linear Clarke subgradient growth `‖ζ‖ ≤ c * (1 + ‖v‖)`. Then
`W u := (ContinuousLinearMap.precomp ℝ ψ) '' (clarkeSubdiff φ (ψ u))` is a set-valued
pseudomonotone operator `U₁ → Set (StrongDual ℝ U₁)`. -/
theorem isSetPseudomonotoneDual_comp_clarkeSubdiff
    (hRefl₂ : Surjective (NormedSpace.inclusionInDoubleDual ℝ U₂))
    {ψ : U₁ →L[ℝ] U₂} (hψ : IsCompactOperator ψ)
    {φ : U₂ → ℝ} (hφ : LocallyLipschitzOn Set.univ φ)
    {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ (v : U₂) (ζ : StrongDual ℝ U₂), ζ ∈ clarkeSubdiff φ v → ‖ζ‖ ≤ c * (1 + ‖v‖)) :
    IsSetPseudomonotoneDual
      (fun u : U₁ ↦ (ContinuousLinearMap.precomp ℝ ψ) '' clarkeSubdiff φ (ψ u)) := by
  let W : U₁ → Set (StrongDual ℝ U₁) :=
    fun u ↦ (ContinuousLinearMap.precomp ℝ ψ) '' clarkeSubdiff φ (ψ u)
  have hclosed_lift : ∀ {u : ℕ → U₁} {x : U₁} {ξ : ℕ → StrongDual ℝ U₁} {η : StrongDual ℝ U₁},
      Tendsto (fun n ↦ ψ (u n)) atTop (𝓝 (ψ x)) → (∀ n, ξ n ∈ W (u n)) →
      (∀ v : U₁, Tendsto (fun n ↦ ξ n v) atTop (𝓝 (η v))) → η ∈ W x := by
    intro u x ξ η hψu hξ hξ_eval
    choose ζ hζ_mem hζ_eq using hξ
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_range_of_tendsto (fun n ↦ ψ (u n)) hψu)
    have hζ_bdd : ∀ n, ‖ζ n‖ ≤ c * (1 + R) := fun n ↦
      (hgrowth (ψ (u n)) (ζ n) (hζ_mem n)).trans <|
        mul_le_mul_of_nonneg_left (add_le_add_right (hR _ (mem_range_self n)) 1) hc
    obtain ⟨ζ₀, -, σ, hσ, hζ₀_lim⟩ := exists_subseq_weak_dual_of_bounded hRefl₂ hζ_bdd
    have hζ₀_mem : ζ₀ ∈ clarkeSubdiff φ (ψ x) :=
      mem_clarkeSubdiff_of_tendsto_of_tendsto_eval hφ (hψu.comp hσ.tendsto_atTop)
        (fun k ↦ hζ_mem (σ k)) (fun w ↦ tendsto_eval_of_tendsto_toWeakSpace_dual hζ₀_lim w)
    refine ⟨ζ₀, hζ₀_mem, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have h1 : Tendsto (fun k ↦ ζ (σ k) (ψ v)) atTop (𝓝 (ζ₀ (ψ v))) :=
      tendsto_eval_of_tendsto_toWeakSpace_dual hζ₀_lim (ψ v)
    have h2 : Tendsto (fun k ↦ ξ (σ k) v) atTop (𝓝 (η v)) :=
      (hξ_eval v).comp hσ.tendsto_atTop
    have heq : (fun k ↦ ζ (σ k) (ψ v)) = (fun k ↦ ξ (σ k) v) := by
      ext k
      simpa [ContinuousLinearMap.precomp_apply] using DFunLike.congr_fun (hζ_eq (σ k)) v
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine ⟨(nonempty_clarkeSubdiff isOpen_univ hφ (mem_univ (ψ u))).image _, ?_,
      isBounded_iff_forall_norm_le.mpr ⟨c * ‖ψ‖ ^ 2 * ‖u‖ + c * ‖ψ‖, fun η hη ↦
        norm_le_of_mem_comp_clarkeSubdiff ψ hc hgrowth u hη⟩,
      (convex_clarkeSubdiff φ (ψ u)).linear_image (ContinuousLinearMap.precomp ℝ ψ).toLinearMap⟩
    rw [← isSeqClosed_iff_isClosed]
    exact fun ξ η hξ_mem hξ_lim ↦ hclosed_lift (u := fun _ ↦ u) (x := u) tendsto_const_nhds hξ_mem
      fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto η).comp hξ_lim
  · intro F _ u x ξ η hu hξ_mem hξ_eval
    exact hclosed_lift ((ψ.continuous.tendsto (x : U₁)).comp
      ((F.subtypeL.continuous.tendsto x).comp hu)) hξ_mem hξ_eval
  · intro u x ξ hξ_mem hu _ y
    have hψu : Tendsto (fun n ↦ ψ (u n)) atTop (𝓝 (ψ x)) :=
      IsCompactOperator.tendsto_of_tendsto_toWeakSpace hψ hu
    obtain ⟨ζ₀, hζ₀_mem, hζ₀_eq⟩ :=
      exists_mem_clarkeSubdiff_apply_eq isOpen_univ hφ (mem_univ (ψ x)) (ψ (y - x))
    refine ⟨ContinuousLinearMap.precomp ℝ ψ ζ₀, mem_image_of_mem _ hζ₀_mem, fun ε hε ↦ ?_⟩
    choose ζ hζ_mem hζ_eq using hξ_mem
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_range_of_tendsto (fun n ↦ ψ (u n)) hψu)
    have hζ_bdd : ∀ n, ‖ζ n‖ ≤ c * (1 + R) := fun n ↦
      (hgrowth (ψ (u n)) (ζ n) (hζ_mem n)).trans <|
        mul_le_mul_of_nonneg_left (add_le_add_right (hR _ (mem_range_self n)) 1) hc
    have hterm1 : ∀ᶠ n in atTop, -(ε / 2) ≤ ζ n (ψ (u n) - ψ x) := by
      have hdist : Tendsto (fun n ↦ ‖ψ (u n) - ψ x‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hψu
      have hprod : Tendsto (fun n ↦ (c * (1 + R)) * ‖ψ (u n) - ψ x‖) atTop (𝓝 0) := by
        simpa using hdist.const_mul (c * (1 + R))
      filter_upwards [hprod.eventually (gt_mem_nhds (half_pos hε))] with n hn
      have hle : |ζ n (ψ (u n) - ψ x)| ≤ (c * (1 + R)) * ‖ψ (u n) - ψ x‖ := by
        calc |ζ n (ψ (u n) - ψ x)| = ‖ζ n (ψ (u n) - ψ x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ζ n‖ * ‖ψ (u n) - ψ x‖ := (ζ n).le_opNorm _
          _ ≤ (c * (1 + R)) * ‖ψ (u n) - ψ x‖ :=
              mul_le_mul_of_nonneg_right (hζ_bdd n) (norm_nonneg _)
      linarith [(abs_le.mp hle).1]
    have hterm2 : ∀ᶠ n in atTop,
        clarkeDirDeriv φ (ψ (u n)) (ψ (y - x)) ≤ clarkeDirDeriv φ (ψ x) (ψ (y - x)) + ε / 2 := by
      have hlt : clarkeDirDeriv φ (ψ x) (ψ (y - x)) <
          clarkeDirDeriv φ (ψ x) (ψ (y - x)) + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
      have husc := upperSemicontinuousOn_clarkeDirDeriv_left isOpen_univ hφ (ψ (y - x))
        (ψ x) (mem_univ (ψ x)) _ hlt
      rw [nhdsWithin_univ] at husc
      exact (hψu.eventually husc).mono fun _ hn ↦ hn.le
    filter_upwards [hterm1, hterm2] with n hn1 hn2
    have hξn : ξ n (u n - y) = ζ n (ψ (u n) - ψ x) - ζ n (ψ (y - x)) := by
      have heq := DFunLike.congr_fun (hζ_eq n) (u n - y)
      rw [← heq, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        show u n - y = (u n - x) - (y - x) by abel, ψ.map_sub, (ζ n).map_sub, ψ.map_sub]
    have hη_val : ContinuousLinearMap.precomp ℝ ψ ζ₀ (x - y) =
        -clarkeDirDeriv φ (ψ x) (ψ (y - x)) := by
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        show x - y = -(y - x) by abel, map_neg, map_neg, hζ₀_eq]
    have hζn_le : ζ n (ψ (y - x)) ≤ clarkeDirDeriv φ (ψ (u n)) (ψ (y - x)) :=
      hζ_mem n (ψ (y - x))
    linarith

end CompactClarke

/-! ### Browder–Hess surjectivity theorem for strongly monotone + set-valued pseudomonotone sums -/

section BrowderHess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a finite-dimensional real normed space `F`, every single-valued pseudomonotone operator
`T : F → StrongDual ℝ F` is norm-continuous. -/
private lemma continuous_of_isPseudomonotoneDual_finiteDimensional {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : F → StrongDual ℝ F} (hT_pseudo : IsPseudomonotoneDual T) : Continuous T := by
  refine continuous_iff_seqContinuous.mpr fun u x hu ↦ ?_
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto u hu)
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (hT_pseudo.1 (closedBall 0 r) isBounded_closedBall)
  have hTu_mem : ∀ n, T (u n) ∈ closedBall (0 : StrongDual ℝ F) C := fun n ↦
    mem_closedBall_zero_iff.mpr (hC _ (mem_image_of_mem T
      (mem_closedBall_zero_iff.mpr (hr _ (mem_range_self n)))))
  have hcomp : IsCompact (closedBall (0 : StrongDual ℝ F) C) := isCompact_closedBall _ _
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hTu_mem)
    fun ξ _ hcl ↦ ?_
  obtain ⟨σ, hσ, hσ_lim⟩ := MapClusterPt.tendsto_subseq hcl
  have huσ : Tendsto (u ∘ σ) atTop (𝓝 x) := hu.comp hσ.tendsto_atTop
  have huσ_weak : Tendsto (fun k ↦ toWeakSpace ℝ F (u (σ k))) atTop (𝓝 (toWeakSpace ℝ F x)) :=
    ((toWeakSpaceCLM ℝ F).continuous.tendsto x).comp huσ
  have hpair_zero : Tendsto (fun k ↦ T (u (σ k)) (u (σ k) - x)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖u (σ k) - x‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp huσ
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hnorm.const_mul C)
    calc ‖T (u (σ k)) (u (σ k) - x)‖ ≤ ‖T (u (σ k))‖ * ‖u (σ k) - x‖ := (T (u (σ k))).le_opNorm _
      _ ≤ C * ‖u (σ k) - x‖ :=
          mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hTu_mem (σ k))) (norm_nonneg _)
  have hlimsup_le : ∀ ε > 0, ∀ᶠ k in atTop, T (u (σ k)) (u (σ k) - x) ≤ ε := fun ε hε ↦
    (hpair_zero.eventually (gt_mem_nhds hε)).mono fun _ hk ↦ hk.le
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hineq : ∀ w : F, T x w ≤ ξ w := fun w ↦ by
    have hlim_w : Tendsto (fun k ↦ T (u (σ k)) (u (σ k) - (x - w))) atTop (𝓝 (ξ w)) := by
      have h1 : Tendsto (fun k ↦ (T (u (σ k)), u (σ k) - (x - w))) atTop (𝓝 (ξ, w)) :=
        hσ_lim.prodMk_nhds (by simpa [sub_sub_cancel] using huσ.sub_const (x - w))
      exact (isBoundedBilinearMap_apply.continuous.tendsto (ξ, w)).comp h1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in atTop, T x w - ε ≤ T (u (σ k)) (u (σ k) - (x - w)) := by
      simpa [sub_sub_cancel] using hT_pseudo.2 (u ∘ σ) x huσ_weak hlimsup_le (x - w) ε hε
    linarith [ge_of_tendsto hlim_w hev]
  have hpos := hineq v
  have hneg := hineq (-v)
  rw [map_neg, map_neg] at hneg
  linarith

/-- On a finite-dimensional real normed space `F`, if `T : F → StrongDual ℝ F` is pseudomonotone,
`G : F → Set (StrongDual ℝ F)` is set-valued pseudomonotone and uniformly bounded on balls, and
`∀ u, ‖u‖ = R → ∀ η ∈ G u, 0 < (T u + η - g) u` with `R > 0`, then there exist
`u ∈ closedBall 0 R` and `η ∈ G u` such that `T u + η = g`. -/
private theorem exists_mem_add_finiteDimensional {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : F → StrongDual ℝ F} (hT_pseudo : IsPseudomonotoneDual T)
    {G : F → Set (StrongDual ℝ F)} (hG : IsSetPseudomonotoneDual G)
    (hG_bdd : ∀ r : ℝ, ∃ M : ℝ, ∀ u : F, ‖u‖ ≤ r → ∀ η ∈ G u, ‖η‖ ≤ M)
    (g : StrongDual ℝ F) {R : ℝ} (hR : 0 < R)
    (hcoerc : ∀ u : F, ‖u‖ = R → ∀ η ∈ G u, 0 < (T u + η - g) u) :
    ∃ u ∈ closedBall (0 : F) R, ∃ η ∈ G u, T u + η = g := by
  classical
  have hT_cont : Continuous T := continuous_of_isPseudomonotoneDual_finiteDimensional hT_pseudo
  obtain ⟨M_T, hM_T⟩ := isBounded_iff_forall_norm_le.mp
    (hT_pseudo.1 (closedBall 0 R) isBounded_closedBall)
  obtain ⟨M_G, hM_G⟩ := hG_bdd R
  set M_dual : ℝ := max (M_T + M_G + ‖g‖) 1
  have hM_dual_pos : 0 < M_dual := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmem_dual : ∀ u ∈ closedBall (0 : F) R, ∀ η ∈ G u,
      T u + η - g ∈ closedBall (0 : StrongDual ℝ F) M_dual := fun u hu η hη ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖T u‖ ≤ M_T := hM_T _ (mem_image_of_mem T hu)
    have h2 : ‖η‖ ≤ M_G := hM_G u (mem_closedBall_zero_iff.mp hu) η hη
    linarith [norm_sub_le (T u + η) g, norm_add_le (T u) η, le_max_left (M_T + M_G + ‖g‖) 1]
  let K : Set F := closedBall 0 R
  let B_dual : Set (StrongDual ℝ F) := closedBall 0 M_dual
  let KB : Set (F × StrongDual ℝ F) := K ×ˢ B_dual
  have hKB_ne : KB.Nonempty :=
    ⟨(0, 0), mem_closedBall_self hR.le, mem_closedBall_self hM_dual_pos.le⟩
  have hKB_compact : IsCompact KB := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 M_dual)
  have hKB_convex : Convex ℝ KB := (convex_closedBall 0 R).prod (convex_closedBall 0 M_dual)
  let argminK : StrongDual ℝ F → Set F := fun w ↦ {v ∈ K | ∀ z ∈ K, w v ≤ w z}
  let imageG : F → Set (StrongDual ℝ F) := fun u ↦ (fun η ↦ T u + η - g) '' G u
  let Φ : F × StrongDual ℝ F → Set (F × StrongDual ℝ F) := fun p ↦ argminK p.2 ×ˢ imageG p.1
  have hΦ_ne : ∀ p ∈ KB, (Φ p).Nonempty := by
    rintro ⟨u, w⟩ _
    obtain ⟨v, hvK, hv_min⟩ := (isCompact_closedBall (0 : F) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR.le⟩ w.continuous.continuousOn
    obtain ⟨η, hη⟩ := hG.nonempty u
    exact ⟨(v, T u + η - g), ⟨hvK, fun z hz ↦ hv_min hz⟩, ⟨η, hη, rfl⟩⟩
  have hΦ_convex : ∀ p ∈ KB, Convex ℝ (Φ p) := by
    rintro ⟨u, w⟩ _
    refine Convex.prod ?_ ?_
    · intro v₁ ⟨hv₁K, hv₁⟩ v₂ ⟨hv₂K, hv₂⟩ a b ha hb hab
      refine ⟨(convex_closedBall (0 : F) R) hv₁K hv₂K ha hb hab, fun z hz ↦ ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc a * w v₁ + b * w v₂
          ≤ a * w z + b * w z := add_le_add
            (mul_le_mul_of_nonneg_left (hv₁ z hz) ha) (mul_le_mul_of_nonneg_left (hv₂ z hz) hb)
        _ = (a + b) * w z := (add_mul _ _ _).symm
        _ = w z := by rw [hab, one_mul]
    · rintro _ ⟨η₁, hη₁, rfl⟩ _ ⟨η₂, hη₂, rfl⟩ a b ha hb hab
      refine ⟨a • η₁ + b • η₂, (hG.convex u) hη₁ hη₂ ha hb hab, ContinuousLinearMap.ext fun z ↦ ?_⟩
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      linear_combination (g z - T u z) * hab
  have hΦ_sub : ∀ p ∈ KB, Φ p ⊆ KB := by
    rintro ⟨u, w⟩ ⟨huK, _⟩ ⟨v, ξ⟩ ⟨⟨hvK, _⟩, ⟨η, hη, rfl⟩⟩
    exact ⟨hvK, hmem_dual u huK η hη⟩
  have hΦ_closed : HasClosedGraphOn KB Φ := hasClosedGraphOn_iff_seq.mpr
    fun pseq qseq p q _ _ _ _ hmem hp_lim hq_lim ↦ by
      have hu_lim : Tendsto (fun n ↦ (pseq n).1) atTop (𝓝 p.1) :=
        (continuous_fst.tendsto p).comp hp_lim
      have hw_lim : Tendsto (fun n ↦ (pseq n).2) atTop (𝓝 p.2) :=
        (continuous_snd.tendsto p).comp hp_lim
      have hv_lim : Tendsto (fun n ↦ (qseq n).1) atTop (𝓝 q.1) :=
        (continuous_fst.tendsto q).comp hq_lim
      have hξ_lim : Tendsto (fun n ↦ (qseq n).2) atTop (𝓝 q.2) :=
        (continuous_snd.tendsto q).comp hq_lim
      refine ⟨⟨isClosed_closedBall.mem_of_tendsto hv_lim
        (Eventually.of_forall fun n ↦ (hmem n).1.1), fun z hz ↦ ?_⟩, ?_⟩
      · exact le_of_tendsto_of_tendsto
          ((isBoundedBilinearMap_apply.continuous.tendsto (p.2, q.1)).comp
            (hw_lim.prodMk_nhds hv_lim))
          (((ContinuousLinearMap.apply ℝ ℝ z).continuous.tendsto p.2).comp hw_lim)
          (Eventually.of_forall fun n ↦ (hmem n).1.2 z hz)
      · have hη_exists : ∀ n, ∃ η ∈ G (pseq n).1, T (pseq n).1 + η - g = (qseq n).2 :=
          fun n ↦ (hmem n).2
        choose η hη_mem hη_eq using hη_exists
        have hrew : η = fun n ↦ (qseq n).2 - T (pseq n).1 + g := by
          ext n; rw [← hη_eq n]; abel_nf
        have hη_lim : Tendsto η atTop (𝓝 (q.2 - T p.1 + g)) := by
          rw [hrew]
          exact (hξ_lim.sub ((hT_cont.tendsto p.1).comp hu_lim)).add tendsto_const_nhds
        have hη_mem_top : q.2 - T p.1 + g ∈ G p.1 :=
          hG.2.1 (⊤ : Submodule ℝ F) inferInstance (fun n ↦ ⟨(pseq n).1, trivial⟩) ⟨p.1, trivial⟩
            η (q.2 - T p.1 + g) (tendsto_subtype_rng.mpr hu_lim) hη_mem fun v ↦
              ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hη_lim
        exact ⟨q.2 - T p.1 + g, hη_mem_top, by abel_nf⟩
  obtain ⟨⟨u, w⟩, ⟨⟨huK, _⟩, ⟨⟨_, hu_min⟩, ⟨η, hη_mem, hw_eq⟩⟩⟩⟩ :=
    exists_isKakutaniFixedPtOn_of_isCompact_of_convex hKB_ne hKB_compact hKB_convex
      hΦ_closed hΦ_ne hΦ_convex hΦ_sub
  dsimp only at huK hu_min hη_mem hw_eq
  refine ⟨u, huK, η, hη_mem, ?_⟩
  have hwu_le : w u ≤ 0 := by simpa using hu_min 0 (mem_closedBall_self hR.le)
  have hu_lt : ‖u‖ < R := lt_of_le_of_ne (mem_closedBall_zero_iff.mp huK) fun heq ↦ by
    have hpos := hcoerc u heq η hη_mem; rw [hw_eq] at hpos; linarith
  have hw_zero : w = 0 := by
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set t : ℝ := (R - ‖u‖) / (2 * ‖v‖) with ht_def
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hu_lt) (by positivity)
      have hball : ∀ s : ℝ, |s| ≤ t → u + s • v ∈ K := fun s hs ↦ by
        rw [mem_closedBall_zero_iff]
        calc ‖u + s • v‖ ≤ ‖u‖ + ‖s • v‖ := norm_add_le _ _
          _ = ‖u‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖u‖ + t * ‖v‖ := by gcongr
          _ = ‖u‖ + (R - ‖u‖) / 2 := by
              rw [ht_def]
              field_simp [hv_pos.ne']
          _ ≤ R := by linarith
      have hplus := hu_min (u + t • v) (hball t (by rw [abs_of_pos ht_pos]))
      have hminus := hu_min (u + (-t) • v) (hball (-t) (by rw [abs_neg, abs_of_pos ht_pos]))
      rw [map_add, map_smul, smul_eq_mul] at hplus hminus
      have h1 : 0 ≤ t * w v := by linarith
      have h2 : t * w v ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h2 ht_pos)
        (nonneg_of_mul_nonneg_right h1 ht_pos)
  rw [hw_zero] at hw_eq
  exact sub_eq_zero.mp hw_eq

/-- Galerkin restriction helper: on any finite-dimensional subspace `F : Submodule ℝ E` of a
reflexive space `E`, if `T` and `G` satisfy the Browder–Hess hypotheses and `hcoerc` holds on
sphere `‖u‖ = R`, then there exist `u ∈ F` with `‖u‖ ≤ R` and `η ∈ G u` satisfying the Galerkin
equation `(T u + η - g) w = 0` for all `w ∈ F`. -/
private lemma exists_galerkin_solution
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {T : E → StrongDual ℝ E} (hT_pseudo : IsPseudomonotoneDual T)
    {G : E → Set (StrongDual ℝ E)} {c_G c_star : ℝ}
    (hG_pseudo : IsSetPseudomonotoneDual G) (hc_G : 0 ≤ c_G)
    (hG_growth : ∀ u : E, ∀ η ∈ G u, ‖η‖ ≤ c_G * ‖u‖ + c_star)
    (g : StrongDual ℝ E) {R : ℝ} (hR : 0 < R)
    (hcoerc : ∀ u : E, ‖u‖ = R → ∀ η ∈ G u, 0 < (T u + η - g) u)
    (F : Submodule ℝ E) [FiniteDimensional ℝ F] :
    ∃ u ∈ F, ‖u‖ ≤ R ∧ ∃ η ∈ G u, ∀ w ∈ F, (T u + η - g) w = 0 := by
  let ι : F →L[ℝ] E := F.subtypeL
  let T_F : F → StrongDual ℝ F := fun x ↦ (T (ι x)).comp ι
  let G_F : F → Set (StrongDual ℝ F) :=
    fun x ↦ (fun η : StrongDual ℝ E ↦ η.comp ι) '' G (ι x)
  let g_F : StrongDual ℝ F := g.comp ι
  have hG_bdd : ∀ r : ℝ, ∃ M : ℝ, ∀ u : E, ‖u‖ ≤ r → ∀ η ∈ G u, ‖η‖ ≤ M := fun r ↦
    ⟨c_G * max r 0 + c_star, fun u hu η hη ↦
      (hG_growth u η hη).trans (by
        have hle : ‖u‖ ≤ max r 0 := hu.trans (le_max_left _ _)
        nlinarith)⟩
  have hT_F_pseudo : IsPseudomonotoneDual T_F := by
    refine ⟨?_, ?_⟩
    · intro s hs
      have hTs : IsBounded (T '' (ι '' s)) := hT_pseudo.1 _ (ι.lipschitzWith.isBounded_image hs)
      refine ((ContinuousLinearMap.precomp ℝ ι).lipschitzWith.isBounded_image hTs).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨T (ι x), ⟨ι x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · intro u x hu hlim y ε hε
      have huE : Tendsto (fun k ↦ toWeakSpace ℝ E (ι (u k))) atTop (𝓝 (toWeakSpace ℝ E (ι x))) := by
        rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro f
        exact tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (f.comp ι)
      have hlimE : ∀ δ > 0, ∀ᶠ k in atTop, T (ι (u k)) (ι (u k) - ι x) ≤ δ := fun δ hδ ↦ by
        simpa [T_F, map_sub] using hlim δ hδ
      simpa [T_F, map_sub] using hT_pseudo.2 (fun k ↦ ι (u k)) (ι x) huE hlimE (ι y) ε hε
  have hG_F_pseudo : IsSetPseudomonotoneDual G_F := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨(hG_pseudo.nonempty (ι x)).image _, ?_,
        (ContinuousLinearMap.precomp ℝ ι : StrongDual ℝ E →L[ℝ] StrongDual ℝ F)
          |>.lipschitzWith.isBounded_image (hG_pseudo.isBounded (ι x)),
        (hG_pseudo.convex (ι x)).linear_image (ContinuousLinearMap.precomp ℝ ι).toLinearMap⟩
      rw [← isSeqClosed_iff_isClosed]
      intro ζ ζ₀ hζ hζ_lim
      exact hG_pseudo.isSeqClosed_restrict_graph hRefl hG_bdd F tendsto_const_nhds hζ_lim hζ
    · intro S _ u x ζ ζ₀ hu hζ hζ_eval
      have hζ_norm : Tendsto ζ atTop (𝓝 ζ₀) := by
        let bF := Module.finBasis ℝ F
        let evalB : StrongDual ℝ F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
          (LinearMap.toContinuousLinearMap.symm.trans (bF.constr ℝ).symm).toContinuousLinearEquiv
        have hcoord : Tendsto (fun k ↦ evalB (ζ k)) atTop (𝓝 (evalB ζ₀)) := by
          rw [tendsto_pi_nhds]
          intro i
          simpa [evalB] using hζ_eval (bF i)
        have hback := (evalB.symm.continuous.tendsto (evalB ζ₀)).comp hcoord
        rw [evalB.symm_apply_apply] at hback
        exact hback.congr fun k ↦ evalB.symm_apply_apply (ζ k)
      have huF : Tendsto (fun k ↦ (u k : F)) atTop (𝓝 (x : F)) :=
        (S.subtypeL.continuous.tendsto x).comp hu
      exact hG_pseudo.isSeqClosed_restrict_graph hRefl hG_bdd F huF hζ_norm hζ
    · intro u x ζ hζ hu hlim y
      choose ξ hξ_mem hξ_eq using hζ
      have huE : Tendsto (fun k ↦ toWeakSpace ℝ E (ι (u k))) atTop (𝓝 (toWeakSpace ℝ E (ι x))) := by
        rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
        intro f
        exact tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (f.comp ι)
      have hlimE : ∀ δ > 0, ∀ᶠ k in atTop, ξ k (ι (u k) - ι x) ≤ δ := fun δ hδ ↦ by
        filter_upwards [hlim δ hδ] with k hk
        have heq : ξ k (ι (u k) - ι x) = ζ k (u k - x) := by
          simpa [map_sub] using DFunLike.congr_fun (hξ_eq k) (u k - x)
        rwa [heq]
      obtain ⟨η, hη_mem, hη_lim⟩ :=
        hG_pseudo.2.2 (fun k ↦ ι (u k)) (ι x) ξ hξ_mem huE hlimE (ι y)
      refine ⟨η.comp ι, ⟨η, hη_mem, rfl⟩, fun ε hε ↦ ?_⟩
      filter_upwards [hη_lim ε hε] with k hk
      have heq : ξ k (ι (u k) - ι y) = ζ k (u k - y) := by
        simpa [map_sub] using DFunLike.congr_fun (hξ_eq k) (u k - y)
      rwa [← heq]
  have hG_F_bdd : ∀ r : ℝ, ∃ M : ℝ, ∀ x : F, ‖x‖ ≤ r → ∀ ζ ∈ G_F x, ‖ζ‖ ≤ M := fun r ↦ by
    refine ⟨c_G * max r 0 + c_star, fun x hx ζ hζ ↦ ?_⟩
    rcases hζ with ⟨η, hη, rfl⟩
    calc ‖η.comp ι‖ ≤ ‖η‖ * ‖ι‖ := η.opNorm_comp_le ι
      _ ≤ ‖η‖ * 1 := mul_le_mul_of_nonneg_left F.norm_subtypeL_le (norm_nonneg η)
      _ = ‖η‖ := mul_one _
      _ ≤ c_G * ‖(x : E)‖ + c_star := hG_growth (x : E) η hη
      _ ≤ c_G * max r 0 + c_star := by
          have hx' : ‖(x : E)‖ ≤ max r 0 := (show ‖(x : E)‖ ≤ r from hx).trans (le_max_left _ _)
          nlinarith
  have hcoerc_F : ∀ x : F, ‖x‖ = R → ∀ ζ ∈ G_F x, 0 < (T_F x + ζ - g_F) x := by
    rintro x hx _ ⟨η, hη, rfl⟩
    simpa [T_F, g_F, ι] using hcoerc (x : E) hx η hη
  obtain ⟨x, hx_ball, _, ⟨η, hη_mem, rfl⟩, hxeq⟩ :=
    exists_mem_add_finiteDimensional hT_F_pseudo hG_F_pseudo hG_F_bdd g_F hR hcoerc_F
  refine ⟨(x : E), x.property, mem_closedBall_zero_iff.mp hx_ball, η, hη_mem, fun w hw ↦ ?_⟩
  have heq := DFunLike.congr_fun hxeq ⟨w, hw⟩
  simpa [T_F, g_F, ι] using sub_eq_zero.mpr heq

/-- **Browder–Hess surjectivity theorem** for sums of strongly monotone pseudomonotone single-valued
operators and linearly growing set-valued pseudomonotone operators in separable reflexive real
normed spaces: if `E` is a separable reflexive real normed space, `T : E → StrongDual ℝ E` is
pseudomonotone and strongly monotone with modulus `c_T > 0`, and `G : E → Set (StrongDual ℝ E)` is
set-valued pseudomonotone with linear growth `‖η‖ ≤ c_G * ‖u‖ + c_star` where `0 ≤ c_G`,
`0 ≤ c_star`, and `c_G < c_T`, then `T + G` is surjective onto `StrongDual ℝ E`. -/
theorem exists_mem_add_of_isPseudomonotoneDual [SeparableSpace E]
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {T : E → StrongDual ℝ E} {c_T : ℝ}
    (hT_pseudo : IsPseudomonotoneDual T) (hT_strong : IsStronglyMonotoneDual T c_T)
    {G : E → Set (StrongDual ℝ E)} {c_G c_star : ℝ}
    (hG_pseudo : IsSetPseudomonotoneDual G) (hc_G : 0 ≤ c_G) (hc_star : 0 ≤ c_star)
    (hG_growth : ∀ u : E, ∀ η ∈ G u, ‖η‖ ≤ c_G * ‖u‖ + c_star)
    (hdom : c_G < c_T) (g : StrongDual ℝ E) :
    ∃ v : E, ∃ η ∈ G v, T v + η = g := by
  classical
  have : Nonempty E := ⟨0⟩
  obtain ⟨e, he_dense⟩ := TopologicalSpace.exists_dense_seq E
  let F : ℕ → Submodule ℝ E := fun n ↦ Submodule.span ℝ (e '' Set.Iic n)
  have hF_fin : ∀ n, FiniteDimensional ℝ (F n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image e)
  have hF_mono : Monotone F := fun m n hmn ↦
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  have hF_dense : Dense (⋃ n : ℕ, (F n : Set E)) := by
    refine he_dense.mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, Submodule.subset_span ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩⟩
  have hgap : 0 < c_T - c_G := sub_pos.mpr hdom
  set R : ℝ := (‖T 0‖ + c_star + ‖g‖ + 1) / (c_T - c_G) with hR_def
  have hR_pos : 0 < R := div_pos (by positivity) hgap
  have hcoerc_global : ∀ u : E, ‖u‖ = R → ∀ η ∈ G u, 0 < (T u + η - g) u := fun u hu η hη ↦ by
    have hstrong := hT_strong.2 u 0
    simp only [sub_zero, sub_apply] at hstrong
    have hT0 : |T 0 u| ≤ ‖T 0‖ * ‖u‖ := by simpa [Real.norm_eq_abs] using (T 0).le_opNorm u
    have hηu : |η u| ≤ (c_G * ‖u‖ + c_star) * ‖u‖ := by
      simpa [Real.norm_eq_abs] using (η.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hG_growth u η hη) (norm_nonneg u))
    have hgu : |g u| ≤ ‖g‖ * ‖u‖ := by simpa [Real.norm_eq_abs] using g.le_opNorm u
    have h1 := (abs_le.mp hT0).1; have h2 := (abs_le.mp hηu).1; have h3 := (abs_le.mp hgu).2
    rw [hu] at hstrong h1 h2 h3
    have hmul : (c_T - c_G) * R = ‖T 0‖ + c_star + ‖g‖ + 1 := by rw [hR_def]; field_simp [hgap.ne']
    simp only [sub_apply, add_apply]; nlinarith
  have hgalerkin : ∀ n : ℕ, ∃ u ∈ F n, ‖u‖ ≤ R ∧ ∃ η ∈ G u,
      ∀ w ∈ F n, (T u + η - g) w = 0 := fun n ↦
    have : FiniteDimensional ℝ (F n) := hF_fin n
    exists_galerkin_solution hRefl hT_pseudo hG_pseudo hc_G hG_growth g hR_pos hcoerc_global (F n)
  choose u hu_mem hu_norm η hη_mem hgal_eq using hgalerkin
  obtain ⟨M_T, hM_T⟩ := isBounded_iff_forall_norm_le.mp
    (hT_pseudo.1 (closedBall 0 R) isBounded_closedBall)
  have hMT : ∀ n, ‖T (u n)‖ ≤ M_T := fun n ↦
    hM_T _ (mem_image_of_mem T (mem_closedBall_zero_iff.mpr (hu_norm n)))
  have hη_bdd : ∀ n, ‖η n‖ ≤ c_G * R + c_star := fun n ↦
    (hG_growth (u n) (η n) (hη_mem n)).trans (by nlinarith [hu_norm n])
  have hseq_u : IsSeqCompact (toWeakSpace ℝ E '' closedBall (0 : E) R) :=
    isSeqCompact_toWeakSpace_of_isCompact (isCompact_toWeakSpace_closedBall hRefl 0 R)
  obtain ⟨-, ⟨v, _, rfl⟩, φ₁, hφ₁, hu_weak₁⟩ :=
    hseq_u (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu_norm n)))
  obtain ⟨χ, -, φ₂, hφ₂, hT_weak₂⟩ :=
    exists_subseq_weak_dual_of_bounded hRefl (fun k ↦ hMT (φ₁ k))
  obtain ⟨ζ, -, φ₃, hφ₃, hη_weak₃⟩ :=
    exists_subseq_weak_dual_of_bounded hRefl (fun k ↦ hη_bdd (φ₁ (φ₂ k)))
  let σ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hσ_strict : StrictMono σ := hφ₁.comp (hφ₂.comp hφ₃)
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E v)) :=
    hu_weak₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hT_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (T (u (σ k)))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) χ)) := hT_weak₂.comp hφ₃.tendsto_atTop
  have hη_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ E) (η (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) ζ)) := hη_weak₃
  have hsum_eq : χ + ζ = g := by
    have hdense_eq : ∀ w ∈ ⋃ n : ℕ, (F n : Set E), (χ + ζ) w = g w := fun w hw ↦ by
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hw
      have hev : ∀ᶠ k in atTop, (T (u (σ k)) + η (σ k)) w = g w :=
        (eventually_ge_atTop N).mono fun k hk ↦ by
          simpa [sub_eq_zero] using hgal_eq (σ k) w (hF_mono (hk.trans (hσ_strict.id_le k)) hN)
      have hlim : Tendsto (fun k ↦ (T (u (σ k)) + η (σ k)) w) atTop (𝓝 ((χ + ζ) w)) := by
        simpa [add_apply] using (tendsto_eval_of_tendsto_toWeakSpace_dual hT_weak w).add
          (tendsto_eval_of_tendsto_toWeakSpace_dual hη_weak w)
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have huniv : {w : E | (χ + ζ) w = g w} = Set.univ := by
      rw [← (isClosed_eq (χ + ζ).continuous g.continuous).closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hdense_eq) hF_dense.closure_eq
    exact ContinuousLinearMap.ext fun w ↦
      (show w ∈ {w : E | (χ + ζ) w = g w} from huniv ▸ mem_univ w)
  have hsum_pair_lim : Tendsto (fun k ↦ (T (u (σ k)) + η (σ k)) (u (σ k) - v)) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      have hMT0 : 0 ≤ M_T := (norm_nonneg (T (u 0))).trans (hMT 0)
      have hη0 : 0 ≤ c_G * R + c_star := (norm_nonneg (η 0)).trans (hη_bdd 0)
      let δ : ℝ := ε / (2 * (M_T + (c_G * R + c_star) + ‖g‖ + 1))
      obtain ⟨w, hw_mem, hw_dist⟩ :=
        Metric.mem_closure_iff.mp (hF_dense v) δ (div_pos hε (by positivity))
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hw_mem
      have hg_lim : Tendsto (fun k ↦ g (u (σ k) - v)) atTop (𝓝 0) := by
        simpa [map_sub, sub_self] using
          (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak g).sub_const (g v)
      filter_upwards [eventually_ge_atTop N,
        Metric.tendsto_nhds.mp hg_lim (ε / 2) (half_pos hε)] with k hk hgk
      rw [Real.dist_eq, sub_zero] at hgk ⊢
      have hgal_uw : (T (u (σ k)) + η (σ k) - g) (u (σ k) - w) = 0 :=
        hgal_eq (σ k) _ (Submodule.sub_mem _ (hu_mem (σ k))
          (hF_mono (hk.trans (hσ_strict.id_le k)) hN))
      have hsplit : (T (u (σ k)) + η (σ k)) (u (σ k) - v) =
          g (u (σ k) - v) + (T (u (σ k)) + η (σ k) - g) (w - v) := by
        calc (T (u (σ k)) + η (σ k)) (u (σ k) - v)
            = (T (u (σ k)) + η (σ k) - g) ((u (σ k) - w) + (w - v)) + g (u (σ k) - v) := by
                rw [show (u (σ k) - w) + (w - v) = u (σ k) - v by abel]; simp [sub_apply]
          _ = g (u (σ k) - v) + (T (u (σ k)) + η (σ k) - g) (w - v) := by
                rw [map_add, hgal_uw, zero_add, add_comm]
      have hnorm_op : ‖T (u (σ k)) + η (σ k) - g‖ ≤ M_T + (c_G * R + c_star) + ‖g‖ := by
        linarith [norm_sub_le (T (u (σ k)) + η (σ k)) g, norm_add_le (T (u (σ k))) (η (σ k)),
          hMT (σ k), hη_bdd (σ k)]
      have hvw : ‖w - v‖ < δ := by rwa [dist_comm, dist_eq_norm] at hw_dist
      have hrem : |(T (u (σ k)) + η (σ k) - g) (w - v)| < ε / 2 := by
        calc |(T (u (σ k)) + η (σ k) - g) (w - v)|
            ≤ ‖T (u (σ k)) + η (σ k) - g‖ * ‖w - v‖ := by
                simpa [Real.norm_eq_abs] using (T (u (σ k)) + η (σ k) - g).le_opNorm (w - v)
          _ ≤ (M_T + (c_G * R + c_star) + ‖g‖ + 1) * ‖w - v‖ := by
                nlinarith [mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg (w - v)),
                  norm_nonneg (w - v)]
          _ < (M_T + (c_G * R + c_star) + ‖g‖ + 1) * δ :=
                mul_lt_mul_of_pos_left hvw (by positivity)
          _ = ε / 2 := by dsimp only [δ]; field_simp
      rw [hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith)
  have hT_low : ∀ ε > 0, ∀ᶠ k in atTop, -ε ≤ T (u (σ k)) (u (σ k) - v) := fun ε hε ↦ by
    have hTv_lim : Tendsto (fun k ↦ T v (u (σ k) - v)) atTop (𝓝 0) := by
      simpa [map_sub, sub_self] using
        (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (T v)).sub_const (T v v)
    filter_upwards [hTv_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with k hk
    have hmon := hT_strong.isMonotoneDual (u (σ k)) v
    simp only [sub_apply] at hmon; linarith
  have hη_hi : ∀ ε > 0, ∀ᶠ k in atTop, η (σ k) (u (σ k) - v) ≤ ε := fun ε hε ↦ by
    filter_upwards [(hsum_pair_lim.eventually (gt_mem_nhds (half_pos hε))).mono fun _ hk ↦ hk.le,
      hT_low (ε / 2) (half_pos hε)] with k h1 h2
    simp only [add_apply] at h1; linarith
  have hη_low : ∀ ε > 0, ∀ᶠ k in atTop, -ε ≤ η (σ k) (u (σ k) - v) := by
    obtain ⟨η₀, _, hη₀⟩ := hG_pseudo.2.2 (u ∘ σ) v (η ∘ σ) (fun k ↦ hη_mem (σ k)) hu_weak hη_hi v
    exact fun ε hε ↦ by simpa [sub_self, map_zero, zero_sub] using hη₀ ε hε
  have hη_pair_lim : Tendsto (fun k ↦ η (σ k) (u (σ k) - v)) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [hη_low (ε / 2) (half_pos hε), hη_hi (ε / 2) (half_pos hε)] with k h1 h2
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
  have hT_pair_lim : Tendsto (fun k ↦ T (u (σ k)) (u (σ k) - v)) atTop (𝓝 0) := by
    have hrew : (fun k ↦ T (u (σ k)) (u (σ k) - v)) =
        fun k ↦ (T (u (σ k)) + η (σ k)) (u (σ k) - v) - η (σ k) (u (σ k) - v) := by
      ext k; simp [add_apply]
    rw [hrew]; simpa using hsum_pair_lim.sub hη_pair_lim
  have hχ_eq : χ = T v := by
    have hT_hi : ∀ ε > 0, ∀ᶠ k in atTop, T (u (σ k)) (u (σ k) - v) ≤ ε := fun ε hε ↦
      (hT_pair_lim.eventually (gt_mem_nhds hε)).mono fun _ hk ↦ hk.le
    have hineq : ∀ w : E, T v w ≤ χ w := fun w ↦ by
      have hlim_w : Tendsto (fun k ↦ T (u (σ k)) (u (σ k) - (v - w))) atTop (𝓝 (χ w)) := by
        have hrew : (fun k ↦ T (u (σ k)) (u (σ k) - (v - w))) =
            fun k ↦ T (u (σ k)) (u (σ k) - v) + T (u (σ k)) w := by
          ext k; rw [show u (σ k) - (v - w) = (u (σ k) - v) + w by abel, map_add]
        rw [hrew]; simpa using hT_pair_lim.add (tendsto_eval_of_tendsto_toWeakSpace_dual hT_weak w)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ k in atTop, T v w - ε ≤ T (u (σ k)) (u (σ k) - (v - w)) := by
        simpa [sub_sub_cancel] using hT_pseudo.2 (u ∘ σ) v hu_weak hT_hi (v - w) ε hε
      linarith [ge_of_tendsto hlim_w hev]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 := hineq w; have h2 := hineq (-w)
    rw [map_neg, map_neg] at h2; linarith
  have hζ_mem : ζ ∈ G v := by
    by_contra hnot
    obtain ⟨Φ, α, hΦ_lt, hα_lt⟩ :=
      geometric_hahn_banach_closed_point (hG_pseudo.convex v) (hG_pseudo.isClosed v) hnot
    obtain ⟨w, hw⟩ := hRefl Φ
    have hΦ_eval : ∀ f : StrongDual ℝ E, Φ f = f w := fun f ↦ by rw [← hw]; rfl
    obtain ⟨η₁, hη₁_mem, hη₁_lim⟩ :=
      hG_pseudo.2.2 (u ∘ σ) v (η ∘ σ) (fun k ↦ hη_mem (σ k)) hu_weak hη_hi (v + w)
    have hlim_neg : Tendsto (fun k ↦ η (σ k) (u (σ k) - (v + w))) atTop (𝓝 (ζ (-w))) := by
      have hrew : (fun k ↦ η (σ k) (u (σ k) - (v + w))) =
          fun k ↦ η (σ k) (u (σ k) - v) + η (σ k) (-w) := by
        ext k; rw [show u (σ k) - (v + w) = (u (σ k) - v) + (-w) by abel, map_add]
      rw [hrew]; simpa using hη_pair_lim.add (tendsto_eval_of_tendsto_toWeakSpace_dual hη_weak (-w))
    have hle : η₁ (-w) ≤ ζ (-w) := le_of_forall_pos_le_add fun ε hε ↦ by
      have hev : ∀ᶠ k in atTop, η₁ (-w) - ε ≤ η (σ k) (u (σ k) - (v + w)) := by
        simpa [sub_add_cancel_left] using hη₁_lim ε hε
      linarith [ge_of_tendsto hlim_neg hev]
    rw [map_neg, map_neg] at hle
    have h1 : η₁ w < α := by simpa [hΦ_eval] using hΦ_lt η₁ hη₁_mem
    have h2 : α < ζ w := by simpa [hΦ_eval] using hα_lt
    linarith
  exact ⟨v, ζ, hζ_mem, by rw [← hχ_eq, hsum_eq]⟩

end BrowderHess

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isPseudomonotoneDual_and_strong_real_smul_id :
    IsPseudomonotoneDual (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ) ∧
      IsStronglyMonotoneDual (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ) 1 := by
  let T : ℝ → StrongDual ℝ ℝ := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ
  have hT_strong : IsStronglyMonotoneDual T 1 := ⟨zero_lt_one, fun x y ↦ by
    simp only [T, one_mul, Real.norm_eq_abs, sq_abs, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith⟩
  have hT_bdd : IsBoundedOperator T := fun s hs ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hs
    refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc ‖T x‖ = |x| * ‖ContinuousLinearMap.id ℝ ℝ‖ := by simp [T, norm_smul]
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg x)
      _ = ‖x‖ := by simp [Real.norm_eq_abs]
      _ ≤ max C 0 := (hC x hx).trans (le_max_left _ _)
  exact ⟨hT_strong.isPseudomonotoneDual_of_isBounded_of_isDemicontinuous hT_bdd
    (isDemicontinuous_of_continuous (continuous_id.smul continuous_const)), hT_strong⟩

/-- On `E = ℝ`, the operator `T x = x • id` is bounded, continuous (hence demicontinuous),
strongly monotone with modulus `1`, and pseudomonotone; `G x = clarkeSubdiff abs x` is set-valued
pseudomonotone with `c_G = 0`, `c_star = 1`; and `T + G` is surjective onto `StrongDual ℝ ℝ`. -/
theorem exists_surjective_real_id_clarkeSubdiff_abs :
    ∃ (T : ℝ → StrongDual ℝ ℝ) (G : ℝ → Set (StrongDual ℝ ℝ)),
      IsPseudomonotoneDual T ∧ IsStronglyMonotoneDual T 1 ∧
      IsSetPseudomonotoneDual G ∧
      (∀ u : ℝ, ∀ η ∈ G u, ‖η‖ ≤ 0 * ‖u‖ + 1) ∧
      (∀ g : StrongDual ℝ ℝ, ∃ v : ℝ, ∃ η ∈ G v, T v + η = g) := by
  let T : ℝ → StrongDual ℝ ℝ := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ
  let G : ℝ → Set (StrongDual ℝ ℝ) := clarkeSubdiff abs
  obtain ⟨hT_pseudo, hT_strong⟩ := isPseudomonotoneDual_and_strong_real_smul_id
  have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    surjective_inclusionInDoubleDual_of_finiteDimensional
  have hψ_compact : IsCompactOperator (ContinuousLinearMap.id ℝ ℝ) :=
    isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance
  have hlip_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub a b
  have hG_growth :
      ∀ (v : ℝ) (ζ : StrongDual ℝ ℝ), ζ ∈ clarkeSubdiff abs v → ‖ζ‖ ≤ 1 * (1 + ‖v‖) := by
    intro v ζ hζ
    have hle : ‖ζ‖ ≤ 1 := by
      simpa using norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (x := v) (U := Set.univ)
        univ_mem hlip_abs.lipschitzOnWith hζ
    linarith [norm_nonneg v]
  have hG_pseudo_comp := isSetPseudomonotoneDual_comp_clarkeSubdiff hRefl hψ_compact
    hlip_abs.locallyLipschitz.locallyLipschitzOn zero_le_one hG_growth
  have hG_eq : (fun u : ℝ ↦ (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.id ℝ ℝ)) ''
      clarkeSubdiff abs ((ContinuousLinearMap.id ℝ ℝ) u)) = G := by
    ext u ζ
    simp only [G, Set.mem_image, ContinuousLinearMap.id_apply]
    refine ⟨?_, fun h ↦ ⟨ζ, h, ContinuousLinearMap.ext fun x ↦ by simp⟩⟩
    rintro ⟨ξ, hξ, rfl⟩
    convert hξ using 1
    exact ContinuousLinearMap.ext fun x ↦ by simp
  have hG_pseudo : IsSetPseudomonotoneDual G := hG_eq ▸ hG_pseudo_comp
  have hG_bd0 : ∀ u : ℝ, ∀ η ∈ G u, ‖η‖ ≤ 0 * ‖u‖ + 1 := fun u η hη ↦ by
    have hle : ‖η‖ ≤ 1 := by
      simpa using norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (x := u) (U := Set.univ)
        univ_mem hlip_abs.lipschitzOnWith hη
    linarith
  refine ⟨T, G, hT_pseudo, hT_strong, hG_pseudo, hG_bd0, fun g ↦
    exists_mem_add_of_isPseudomonotoneDual hRefl hT_pseudo hT_strong hG_pseudo
      le_rfl zero_le_one hG_bd0 zero_lt_one g⟩

/-- **Sharpness of `c_G < c_T` in Browder–Hess surjectivity**: on `E = ℝ`, taking `T x = x • id`
(`c_T = 1`) and `G x = {-x • id}` (`c_G = 1 = c_T`, `c_star = 0`) satisfies all other hypotheses
of `exists_mem_add_of_isPseudomonotoneDual`, yet `T + G` is identically `{0}` and fails to be
surjective onto `ContinuousLinearMap.id ℝ ℝ`. -/
theorem not_surjective_real_id_neg_id_sharp :
    ∃ (T : ℝ → StrongDual ℝ ℝ) (G : ℝ → Set (StrongDual ℝ ℝ)) (g : StrongDual ℝ ℝ),
      IsPseudomonotoneDual T ∧ IsStronglyMonotoneDual T 1 ∧
      IsSetPseudomonotoneDual G ∧
      (∀ u : ℝ, ∀ η ∈ G u, ‖η‖ ≤ 1 * ‖u‖ + 0) ∧
      ¬ (∃ v : ℝ, ∃ η ∈ G v, T v + η = g) := by
  let T : ℝ → StrongDual ℝ ℝ := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ
  let G : ℝ → Set (StrongDual ℝ ℝ) := fun x ↦ {-T x}
  let g : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  obtain ⟨hT_pseudo, hT_strong⟩ := isPseudomonotoneDual_and_strong_real_smul_id
  have hT_cont : Continuous T := continuous_id.smul continuous_const
  have hG_pseudo : IsSetPseudomonotoneDual G := by
    refine ⟨fun x ↦ ⟨singleton_nonempty _, isClosed_singleton, isBounded_singleton,
      convex_singleton _⟩, ?_, ?_⟩
    · intro F _ u x ξ η hu hξ hξ_eval
      have huR : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (x : ℝ)) :=
        (F.subtypeL.continuous.tendsto x).comp hu
      have hξ_eq : ∀ n, ξ n = -T (u n) := fun n ↦ mem_singleton_iff.mp (hξ n)
      refine mem_singleton_iff.mpr (ContinuousLinearMap.ext fun v ↦ ?_)
      have h1 : Tendsto (fun n ↦ (-T (u n)) v) atTop (𝓝 ((-T x) v)) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (-T x)).comp
          ((hT_cont.neg.tendsto x).comp huR)
      have h2 : Tendsto (fun n ↦ (-T (u n)) v) atTop (𝓝 (η v)) := by
        simpa [hξ_eq] using hξ_eval v
      exact tendsto_nhds_unique h2 h1
    · intro u x ξ hξ hu _ y
      have huR : Tendsto u atTop (𝓝 x) := by
        simpa using tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (ContinuousLinearMap.id ℝ ℝ)
      have hξ_eq : ∀ n, ξ n = -T (u n) := fun n ↦ mem_singleton_iff.mp (hξ n)
      refine ⟨-T x, mem_singleton _, fun ε hε ↦ ?_⟩
      have hcont : Continuous (fun z : ℝ ↦ (-T z) (z - y)) := by
        have : (fun z : ℝ ↦ (-T z) (z - y)) = fun z ↦ -(z * (z - y)) := by ext z; simp [T]
        rw [this]; fun_prop
      have hlim := (hcont.tendsto x).comp huR
      filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self ((-T x) (x - y)) hε))] with n hn
      simpa [hξ_eq n] using hn.le
  have hG_bd : ∀ u : ℝ, ∀ η ∈ G u, ‖η‖ ≤ 1 * ‖u‖ + 0 := fun u η hη ↦ by
    rw [mem_singleton_iff.mp hη, norm_neg]
    calc ‖T u‖ = |u| * ‖ContinuousLinearMap.id ℝ ℝ‖ := by simp [T, norm_smul]
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg u)
      _ = 1 * ‖u‖ + 0 := by simp [Real.norm_eq_abs]
  refine ⟨T, G, g, hT_pseudo, hT_strong, hG_pseudo, hG_bd, ?_⟩
  rintro ⟨v, η, hη, heq⟩
  rw [mem_singleton_iff.mp hη, add_neg_cancel] at heq
  have h1 := DFunLike.congr_fun heq (1 : ℝ)
  simp [g] at h1

end Witnesses

end VariationalAnalysis
