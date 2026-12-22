/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Algebra.AsymptoticCone
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.DirectionalDerivative
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Topology.Instances.EReal

/-! # Asymptotic Functions, Horizon Kernels, and Robust Quasiconvexity
Extended-real asymptotic analysis under standard Lean axioms: effective domains, sublevel sets,
Auslender–Teboulle asymptotic function (with filter-`liminf` equivalence on first-countable
spaces), horizon kernel, calculus rules, bounded indicators, quadratic norms, proper-space growth
and minimizer attainment (global, constrained, Tikhonov), $q$-asymptotic function, $\alpha$-robust
quasiconvexity, Hahn–Banach kernel coincidence, and sharpness witnesses on $\mathbb{R}$.
## Main declarations
`VariationalAnalysis.effectiveDomain`, `VariationalAnalysis.sublevelSet`,
`VariationalAnalysis.asymptoticFunction`, `VariationalAnalysis.horizonKernel`,
`VariationalAnalysis.qAsymptoticFunction`, `VariationalAnalysis.qHorizonKernel`,
`VariationalAnalysis.IsRobustlyQuasiconvex`.

## References

* Tran Van Nghi, Le Ngoc Kien, Nguyen Van Tuyen, *On the existence and the stability of solutions
in nonconvex vector optimization*, arXiv:2502.17974 (2025) (source licensed under CC BY 4.0). -/

public section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace VariationalAnalysis

private lemma ereal_eq_bot_of_forall_le_neg_nat {z : EReal}
    (h : ∀ n : ℕ, z ≤ (-(n : ℝ) : EReal)) : z = ⊥ := by
  induction z with
  | bot => rfl
  | coe r => obtain ⟨n, hn⟩ := exists_nat_gt (-r); linarith [EReal.coe_le_coe_iff.mp (h n)]
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (-(0 : ℕ) : ℝ)) (h 0))

private lemma ereal_le_of_forall_le_coe {a b : EReal}
    (h : ∀ μ : ℝ, b ≤ (μ : EReal) → a ≤ (μ : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | coe μ => exact h μ le_rfl
  | bot => exact le_bot_iff.mpr (ereal_eq_bot_of_forall_le_neg_nat fun n ↦ h (-(n : ℝ)) bot_le)

private lemma ereal_eq_of_forall_le_coe_iff {a b : EReal}
    (h : ∀ μ : ℝ, a ≤ (μ : EReal) ↔ b ≤ (μ : EReal)) : a = b :=
  le_antisymm (ereal_le_of_forall_le_coe fun μ hμ ↦ (h μ).mpr hμ)
    (ereal_le_of_forall_le_coe fun μ hμ ↦ (h μ).mp hμ)

private lemma ereal_sub_coe_le_coe_iff (z : EReal) (r μ : ℝ) :
    z - (r : EReal) ≤ (μ : EReal) ↔ z ≤ ((μ + r : ℝ) : EReal) := by
  induction z with
  | bot | top => simp
  | coe x => rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sub_le_iff_le_add]

private lemma ereal_add_coe_le_coe_iff (z : EReal) (r μ : ℝ) :
    z + (r : EReal) ≤ (μ : EReal) ↔ z ≤ ((μ - r : ℝ) : EReal) := by
  have heq : z + (r : EReal) = z - ((-r : ℝ) : EReal) := by
    induction z with
    | bot => simp
    | coe x => rw [← EReal.coe_add, ← EReal.coe_sub, sub_neg_eq_add]
    | top => rw [EReal.top_add_coe, EReal.top_sub_coe]
  rw [heq, ereal_sub_coe_le_coe_iff, ← sub_eq_add_neg]

private lemma ereal_coe_mul_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : EReal) :
    (a : EReal) * ((b : EReal) * z) = ((a * b : ℝ) : EReal) * z := by
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos hb, EReal.coe_mul_bot_of_pos ha,
      EReal.coe_mul_bot_of_pos (mul_pos ha hb)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, mul_assoc]
  | top => rw [EReal.coe_mul_top_of_pos hb, EReal.coe_mul_top_of_pos ha,
      EReal.coe_mul_top_of_pos (mul_pos ha hb)]

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab ↦ mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hc.le)⟩
  have h1 := mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
  rwa [ereal_coe_mul_mul (inv_pos.mpr hc) hc, ereal_coe_mul_mul (inv_pos.mpr hc) hc,
    inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul, one_mul] at h1

private lemma ereal_div_pos_eq_mul_inv (z : EReal) {t : ℝ} (ht : 0 < t) :
    z / (t : EReal) = ((t⁻¹ : ℝ) : EReal) * z := by
  induction z with
  | bot => rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
      EReal.coe_mul_bot_of_pos (inv_pos.mpr ht)]
  | coe r => rw [← EReal.coe_div, ← EReal.coe_mul, div_eq_inv_mul]
  | top => rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
      EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]

private lemma ereal_div_le_coe_iff {z : EReal} {t : ℝ} (ht : 0 < t) {μ : ℝ} :
    z / (t : EReal) ≤ (μ : EReal) ↔ z ≤ ((t * μ : ℝ) : EReal) := by
  rw [ereal_div_pos_eq_mul_inv z ht, ← ereal_coe_mul_le_iff ht,
    ereal_coe_mul_mul ht (inv_pos.mpr ht), mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul]

private lemma lowerSemicontinuous_ereal_iff_isClosed_real_epigraph {α : Type*}
    [TopologicalSpace α] {φ : α → EReal} :
    LowerSemicontinuous φ ↔ IsClosed {p : α × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
  refine ⟨fun hφ ↦ hφ.isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)), fun hcl ↦ ?_⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  induction a with
  | top => exact (show φ ⁻¹' Iic ⊤ = univ by ext; simp) ▸ isClosed_univ
  | coe r => exact hcl.preimage (continuous_id.prodMk continuous_const)
  | bot =>
    have hbot : φ ⁻¹' Iic ⊥ = ⋂ n : ℕ, {x : α | φ x ≤ (-(n : ℝ) : EReal)} := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun hx n ↦ hx ▸ bot_le, ereal_eq_bot_of_forall_le_neg_nat⟩
    exact hbot ▸ isClosed_iInter fun _ ↦ hcl.preimage (continuous_id.prodMk continuous_const)

private lemma ereal_coe_finset_sum {κ : Type*} (S : Finset κ) (g : κ → ℝ) :
    ((∑ s ∈ S, g s : ℝ) : EReal) = ∑ s ∈ S, (g s : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, EReal.coe_add, ih, Finset.sum_insert has]

private lemma sum_liminf_le_liminf_sum_ereal {κ : Type*} (S : Finset κ) (u : κ → ℕ → EReal) :
    ∑ s ∈ S, liminf (u s) atTop ≤ liminf (fun k ↦ ∑ s ∈ S, u s k) atTop := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    simp only [Finset.sum_insert hs₀]; exact (add_le_add le_rfl ih).trans EReal.le_liminf_add

private lemma sum_ereal_pos_of_pos {κ : Type*} {S : Finset κ} (hne : S.Nonempty)
    {g : κ → EReal} (hpos : ∀ s ∈ S, 0 < g s) : 0 < ∑ s ∈ S, g s := by
  classical
  induction S using Finset.cons_induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | cons a s has ih =>
    rw [Finset.sum_cons]; have ha := hpos a (Finset.mem_cons_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using ha
    · exact EReal.add_pos ha (ih hs fun x hx ↦ hpos x (Finset.mem_cons_of_mem hx))

private lemma recessionCone_subset_asymptoticCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {P : Set V}
    (hne : P.Nonempty) : (Set.recessionCone ℝ P : Set V) ⊆ asymptoticCone ℝ P := by
  intro v hv; obtain ⟨p, hp⟩ := hne; rw [mem_asymptoticCone_iff]
  refine (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds v
    |>.asymptoticNhds_vadd_const p).frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [vadd_eq_add, add_comm] using (Set.mem_recessionCone.mp hv) p hp t ht

private lemma asymptoticCone_vadd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (u : V) (S : Set V) : asymptoticCone ℝ (u +ᵥ S) = asymptoticCone ℝ S := by
  ext v; simp only [mem_asymptoticCone_iff]
  conv_lhs => rw [← AffineSpace.vadd_asymptoticNhds u v, ← Filter.map_vadd, Filter.frequently_map]
  simp only [vadd_mem_vadd_set_iff]

private lemma mem_asymptoticCone_preimage_cle {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (e : V ≃L[ℝ] W) (S : Set W) (v : V) :
    v ∈ asymptoticCone ℝ (e ⁻¹' S) ↔ e v ∈ asymptoticCone ℝ S := by
  simp only [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul]
  rw [show 𝓝 (e v) = Filter.map e (𝓝 v) from (e.toHomeomorph.map_nhds_eq v).symm,
    ← Filter.map₂_smul, ← Filter.map₂_smul, Filter.map₂_map_right,
    show Filter.map₂ (fun (c : ℝ) (x : V) ↦ c • e x) (atTop (α := ℝ)) (𝓝 v) =
      Filter.map e (Filter.map₂ (· • ·) (atTop (α := ℝ)) (𝓝 v)) by
      rw [Filter.map_map₂]; congr 1 with c x; exact (e.map_smul c x).symm,
    Filter.frequently_map]; rfl

private lemma ereal_coe_mul_add_of_pos_of_nonneg {r : ℝ} (hr : 0 < r) {a b : EReal}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (r : EReal) * (a + b) = (r : EReal) * a + (r : EReal) * b := by
  induction a with
  | bot => exact absurd ha (by decide)
  | coe x =>
    induction b with
    | bot => exact absurd hb (by decide)
    | coe y => simp [← EReal.coe_add, ← EReal.coe_mul, mul_add]
    | top => rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hr, ← EReal.coe_mul, EReal.coe_add_top]
  | top =>
    induction b with
    | bot => exact absurd hb (by decide)
    | coe y =>
      rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hr, ← EReal.coe_mul, EReal.top_add_coe]
    | top => simp [EReal.coe_mul_top_of_pos hr]

private lemma ereal_add_eq_zero_iff_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨le_antisymm ((add_zero a).symm.trans_le ((add_le_add_right hb a).trans_eq h)) ha,
    le_antisymm ((zero_add b).symm.trans_le ((add_le_add_left ha b).trans_eq h)) hb⟩,
    fun ⟨ha0, hb0⟩ ↦ by simp [ha0, hb0]⟩

private lemma ereal_coe_mul_eq_zero_iff_of_pos {μ : ℝ} (hμ : 0 < μ) {a : EReal} :
    (μ : EReal) * a = 0 ↔ a = 0 := by
  induction a with
  | bot => simp [EReal.coe_mul_bot_of_pos hμ] | coe r => simp [← EReal.coe_mul, hμ.ne']
  | top => simp [EReal.coe_mul_top_of_pos hμ]

private lemma lsc_const_mul_of_pos {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) {μ : ℝ} (hμ : 0 < μ) :
    LowerSemicontinuous (fun x ↦ (μ : EReal) * f x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  have hy : (μ : EReal) * (((μ⁻¹ : ℝ) : EReal) * y) = y := by
    rw [ereal_coe_mul_mul hμ (inv_pos.mpr hμ), mul_inv_cancel₀ hμ.ne', EReal.coe_one, one_mul]
  exact (show (fun x ↦ (μ : EReal) * f x) ⁻¹' Iic y = f ⁻¹' Iic (((μ⁻¹ : ℝ) : EReal) * y) by
    ext x; simp only [mem_preimage, mem_Iic]; nth_rw 1 [← hy]; exact ereal_coe_mul_le_iff hμ) ▸
    hf.isClosed_preimage _

/-! ### Effective domain, sublevel sets, and extended-real convexity characterizations -/

/-- The *effective domain* $\{x \in E \mid \varphi(x) < +\infty\}$. -/
def effectiveDomain {E : Type*} (φ : E → EReal) : Set E := {x : E | φ x < ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def {E : Type*} (φ : E → EReal) :
    effectiveDomain φ = {x : E | φ x < ⊤} := by rfl

/-- A point belongs to `effectiveDomain φ` iff `φ x < ⊤`. -/
@[simp, grind =] theorem mem_effectiveDomain_iff {E : Type*} {φ : E → EReal} {x : E} :
    x ∈ effectiveDomain φ ↔ φ x < ⊤ := Iff.rfl

/-- The effective domain of `φ` equals the set of points where `φ` is not `⊤`. -/
theorem effectiveDomain_eq_setOf_ne_top {E : Type*} (φ : E → EReal) :
    effectiveDomain φ = {x : E | φ x ≠ ⊤} := by ext x; simp [lt_top_iff_ne_top]

/-- A coerced real-valued function has effective domain `Set.univ`. -/
@[simp] theorem effectiveDomain_coe {E : Type*} (f : E → ℝ) :
    effectiveDomain (fun x ↦ (f x : EReal)) = Set.univ := by ext x; simp

/-- Every proper potential has a nonempty effective domain. -/
theorem IsProperPotential.effectiveDomain_nonempty {E : Type*} {φ : E → EReal}
    (hφ : IsProperPotential φ) : (effectiveDomain φ).Nonempty :=
  let ⟨z₀, hz₀⟩ := hφ.exists_ne_top; ⟨z₀, lt_top_iff_ne_top.mpr hz₀⟩

/-- The real *sublevel set* $\{x \in E \mid \varphi(x) \le \alpha\}$ at height $\alpha$. -/
def sublevelSet {E : Type*} (φ : E → EReal) (α : ℝ) : Set E := {x : E | φ x ≤ (α : EReal)}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {E : Type*} (φ : E → EReal) (α : ℝ) :
    sublevelSet φ α = {x : E | φ x ≤ (α : EReal)} := by rfl

/-- A point belongs to `sublevelSet φ α` iff `φ x ≤ (α : EReal)`. -/
@[simp, grind =] theorem mem_sublevelSet_iff {E : Type*} {φ : E → EReal} {α : ℝ} {x : E} :
    x ∈ sublevelSet φ α ↔ φ x ≤ (α : EReal) := Iff.rfl

/-- Sublevel sets of a coerced real-valued function coincide with its real sublevel sets. -/
@[simp] theorem sublevelSet_coe {E : Type*} (f : E → ℝ) (α : ℝ) :
    sublevelSet (fun x ↦ (f x : EReal)) α = {x : E | f x ≤ α} := by ext x; simp

/-- Every finite-height sublevel set is contained in `effectiveDomain φ`. -/
theorem sublevelSet_subset_effectiveDomain {E : Type*} (φ : E → EReal) (α : ℝ) :
    sublevelSet φ α ⊆ effectiveDomain φ :=
  fun _ hx ↦ lt_of_le_of_lt (mem_sublevelSet_iff.mp hx) (EReal.coe_lt_top α)

/-- Lower semicontinuous extended-real functions have closed finite-height sublevel sets. -/
theorem isClosed_sublevelSet {E : Type*} [TopologicalSpace E] {φ : E → EReal}
    (hφ : LowerSemicontinuous φ) (α : ℝ) : IsClosed (sublevelSet φ α) :=
  hφ.isClosed_preimage (α : EReal)

section ConvexSublevels

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Epigraph convexity vs. domain convexity and Jensen's inequality for proper $\varphi$. -/
theorem convex_epigraph_iff_effectiveDomain_and_jensen {φ : E → EReal} (hφ : IsProperPotential φ) :
    Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} ↔
      Convex ℝ (effectiveDomain φ) ∧
        ∀ x ∈ effectiveDomain φ, ∀ y ∈ effectiveDomain φ, ∀ a b : ℝ,
          0 ≤ a → 0 ≤ b → a + b = 1 →
            φ (a • x + b • y) ≤ (a : EReal) * φ x + (b : EReal) * φ y := by
  refine ⟨fun hconv ↦ ⟨effectiveDomain_eq_setOf_ne_top φ ▸ TauCeti.convex_setOf_ne_top hconv,
    fun x hx y hy a b ha hb hab ↦ ?_⟩, fun ⟨_, hj⟩ ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab ↦ ?_⟩
  · have hx_t := (mem_effectiveDomain_iff.mp hx).ne; have hy_t := (mem_effectiveDomain_iff.mp hy).ne
    refine (TauCeti.le_coe_of_convex_epigraph hconv hx_t hy_t ha hb hab).trans ?_
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hx_t (hφ.ne_bot x),
      EReal.coe_toReal hy_t (hφ.ne_bot y)]
  · simp only [mem_ofPred_eq] at hxr hys ⊢
    calc φ (a • x + b • y)
        ≤ (a : EReal) * φ x + (b : EReal) * φ y :=
          hj x (lt_of_le_of_lt hxr (EReal.coe_lt_top r))
            y (lt_of_le_of_lt hys (EReal.coe_lt_top s)) a b ha hb hab
      _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (s : EReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hxr (EReal.coe_nonneg.mpr ha))
            (mul_le_mul_of_nonneg_left hys (EReal.coe_nonneg.mpr hb))
      _ = ((a * r + b * s : ℝ) : EReal) := by rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- Convex sublevels iff $\varphi(ax + by) \le \max(\varphi(x), \varphi(y))$ on $\mathrm{dom}$. -/
theorem forall_convex_sublevelSet_iff (φ : E → EReal) :
    (∀ α : ℝ, Convex ℝ (sublevelSet φ α)) ↔
      ∀ x ∈ effectiveDomain φ, ∀ y ∈ effectiveDomain φ, ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → φ (a • x + b • y) ≤ max (φ x) (φ y) := by
  refine ⟨fun hsub x hx y hy a b ha hb hab ↦ ?_, fun hqc α x hx y hy a b ha hb hab ↦
    mem_sublevelSet_iff.mpr ((hqc x (sublevelSet_subset_effectiveDomain φ α hx)
      y (sublevelSet_subset_effectiveDomain φ α hy) a b ha hb hab).trans
      (max_le (mem_sublevelSet_iff.mp hx) (mem_sublevelSet_iff.mp hy)))⟩
  have hmax_lt := max_lt (mem_effectiveDomain_iff.mp hx) (mem_effectiveDomain_iff.mp hy)
  induction hM : max (φ x) (φ y) with
  | top => exact False.elim (lt_irrefl ⊤ (hM ▸ hmax_lt))
  | coe r => exact mem_sublevelSet_iff.mp (hsub r (mem_sublevelSet_iff.mpr (hM ▸ le_max_left _ _))
      (mem_sublevelSet_iff.mpr (hM ▸ le_max_right _ _)) ha hb hab)
  | bot =>
    exact le_bot_iff.mpr <| ereal_eq_bot_of_forall_le_neg_nat fun n ↦
      mem_sublevelSet_iff.mp <| hsub (-(n : ℝ))
        (mem_sublevelSet_iff.mpr ((le_max_left _ _).trans (hM.le.trans bot_le)))
        (mem_sublevelSet_iff.mpr ((le_max_right _ _).trans (hM.le.trans bot_le))) ha hb hab

/-- Sublevel convexity of $x \mapsto (f(x) : EReal)$ iff `QuasiconvexOn ℝ Set.univ f`. -/
theorem forall_convex_sublevelSet_coe_iff_quasiconvexOn (f : E → ℝ) :
    (∀ α : ℝ, Convex ℝ (sublevelSet (fun x ↦ (f x : EReal)) α)) ↔
      QuasiconvexOn ℝ Set.univ f := by
  rw [forall_convex_sublevelSet_iff, quasiconvexOn_iff_le_max]
  simp only [effectiveDomain_coe, mem_univ, forall_const, convex_univ, true_and]
  have hmax (u v : ℝ) : max (u : EReal) (v : EReal) = ((max u v : ℝ) : EReal) := by
    rcases le_total u v with h | h <;> simp [h]
  exact ⟨fun h x y a b ha hb hab ↦ EReal.coe_le_coe_iff.mp (hmax _ _ ▸ h x y a b ha hb hab),
    fun h x y a b ha hb hab ↦ hmax _ _ ▸ EReal.coe_le_coe_iff.mpr (h ha hb hab)⟩

/-- Convexity of the real epigraph of `φ` implies convexity of every `sublevelSet φ α`. -/
theorem convex_sublevelSet_of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (α : ℝ) :
    Convex ℝ (sublevelSet φ α) := fun x hx y hy a b ha hb hab ↦ by
  simpa [smul_eq_mul, ← add_mul, hab] using hconv (x := (x, α)) (y := (y, α)) hx hy ha hb hab

end ConvexSublevels

/-! ### Auslender–Teboulle asymptotic function and horizon kernel -/

section AsymptoticDefs

variable {E : Type*} [TopologicalSpace E] [SMul ℝ E]

/-- Auslender–Teboulle asymptotic function $\varphi_\infty : E \to \overline{\mathbb{R}}$. -/
noncomputable def asymptoticFunction (φ : E → EReal) (d : E) : EReal :=
  sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E),
    (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ Tendsto dSeq atTop (𝓝 d) ∧
      liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v}

/-- Function-level definitional unfolding of `asymptoticFunction`. -/
theorem asymptoticFunction_def (φ : E → EReal) : asymptoticFunction φ = fun d ↦
    sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧
      Tendsto dSeq atTop (𝓝 d) ∧
      liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v} := by rfl

/-- Pointwise definitional unfolding of `asymptoticFunction φ d`. -/
theorem asymptoticFunction_apply (φ : E → EReal) (d : E) : asymptoticFunction φ d =
    sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧
      Tendsto dSeq atTop (𝓝 d) ∧
      liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v} := by rfl

/-- Omitting `0 < t k` on diverging scales leaves `asymptoticFunction φ d` unchanged. -/
theorem asymptoticFunction_eq_sInf_unguarded (φ : E → EReal) (d : E) :
    asymptoticFunction φ d =
      sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E),
        Tendsto t atTop atTop ∧ Tendsto dSeq atTop (𝓝 d) ∧
          liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v} := by
  rw [asymptoticFunction_apply]; congr 1; ext v
  refine ⟨fun ⟨t, dSeq, _, ht, hd, hv⟩ ↦ ⟨t, dSeq, ht, hd, hv⟩, fun ⟨t, dSeq, ht, hd, hv⟩ ↦ ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (0 : ℝ)))
  exact ⟨fun k ↦ t (k + K), fun k ↦ dSeq (k + K), fun k ↦ hK (k + K) (Nat.le_add_left K k),
    (tendsto_add_atTop_iff_nat K).mpr ht, (tendsto_add_atTop_iff_nat K).mpr hd,
    hv ▸ Filter.liminf_nat_add (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) K⟩

/-- Upper bound `asymptoticFunction φ d ≤ liminf (k ↦ φ (t k • dSeq k) / t k)`. -/
theorem asymptoticFunction_le_liminf (φ : E → EReal) {d : E} {t : ℕ → ℝ} {dSeq : ℕ → E}
    (ht : Tendsto t atTop atTop) (hd : Tendsto dSeq atTop (𝓝 d)) :
    asymptoticFunction φ d ≤ liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop := by
  rw [asymptoticFunction_eq_sInf_unguarded]; exact sInf_le ⟨t, dSeq, ht, hd, rfl⟩

/-- Filter-`liminf` lower bound for `asymptoticFunction`. -/
theorem liminf_le_asymptoticFunction (φ : E → EReal) (d : E) :
    Filter.liminf (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * φ (p.1 • p.2))
        (Filter.atTop ×ˢ 𝓝 d) ≤ asymptoticFunction φ d := by
  rw [asymptoticFunction_apply]; refine le_sInf fun _ ⟨t, dSeq, ht_pos, ht, hd, hlim⟩ ↦ hlim ▸ ?_
  have hle : Filter.liminf (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * φ (p.1 • p.2))
      (Filter.atTop ×ˢ 𝓝 d) ≤
      Filter.liminf (fun k ↦ (((t k)⁻¹ : ℝ) : EReal) * φ (t k • dSeq k)) atTop := by
    rw [Filter.liminf_eq, Filter.liminf_eq]
    exact sSup_le_sSup fun b hb ↦ (hb.comap _).filter_mono (tendsto_iff_comap.mp (ht.prodMk hd))
  exact hle.trans_eq (Filter.liminf_congr
    (Filter.Eventually.of_forall fun k ↦ (ereal_div_pos_eq_mul_inv _ (ht_pos k)).symm))

/-- On first-countable spaces, `asymptoticFunction` equals product-filter `liminf`. -/
theorem asymptoticFunction_eq_liminf [FirstCountableTopology E] (φ : E → EReal) (d : E) :
    asymptoticFunction φ d =
      Filter.liminf (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * φ (p.1 • p.2))
        (Filter.atTop ×ˢ 𝓝 d) := by
  refine le_antisymm (ereal_le_of_forall_le_coe fun μ hμ ↦ ?_) (liminf_le_asymptoticFunction φ d)
  obtain ⟨B, hB⟩ := (Filter.atTop (α := ℝ) ×ˢ 𝓝 d).exists_antitone_basis
  choose p hp using fun k : ℕ ↦ ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
    (hμ.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right μ
      (by positivity : 0 < ((k : ℝ) + 1)⁻¹))))).and_eventually (hB.mem k)).exists
  obtain ⟨ht, hd⟩ := Filter.tendsto_prod_iff'.mp (hB.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
    eventually_atTop.mpr ⟨k, fun _ hm ↦ hB.antitone hm (hp _).2⟩)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (0 : ℝ)))
  have hlim : Tendsto (fun k : ℕ ↦ μ + ((k + K : ℕ) + 1 : ℝ)⁻¹) atTop (𝓝 μ) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      ((tendsto_add_atTop_iff_nat K).mpr
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
  refine (asymptoticFunction_le_liminf φ ((tendsto_add_atTop_iff_nat K).mpr ht)
    ((tendsto_add_atTop_iff_nat K).mpr hd)).trans <| (liminf_le_liminf (Filter.Eventually.of_forall
    fun k ↦ (ereal_div_pos_eq_mul_inv _ (hK _ (Nat.le_add_left K k))).symm ▸
      (hp (k + K)).1.le)).trans (EReal.tendsto_coe.mpr hlim).liminf_eq.le

/-- Nonnegativity of `asymptoticFunction` for everywhere nonnegative functionals. -/
theorem asymptoticFunction_nonneg {φ : E → EReal} (hφ : ∀ x, 0 ≤ φ x) (d : E) :
    0 ≤ asymptoticFunction φ d := by
  rw [asymptoticFunction_apply]; refine le_sInf fun _ ⟨t, _, ht_pos, _, _, h⟩ ↦ h ▸ ?_
  refine le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [ereal_div_pos_eq_mul_inv _ (ht_pos k)]
  exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (ht_pos k).le)) (hφ _)

/-- The *horizon kernel* $\ker \varphi_\infty := \{d \in E \mid \varphi_\infty(d) \le 0\}$. -/
def horizonKernel (φ : E → EReal) : Set E := {d : E | asymptoticFunction φ d ≤ 0}

/-- Definitional unfolding of `horizonKernel`. -/
theorem horizonKernel_def (φ : E → EReal) :
    horizonKernel φ = {d : E | asymptoticFunction φ d ≤ 0} := by rfl

/-- A direction `d` belongs to `horizonKernel φ` iff `asymptoticFunction φ d ≤ 0`. -/
@[simp, grind =] theorem mem_horizonKernel_iff {φ : E → EReal} {d : E} :
    d ∈ horizonKernel φ ↔ asymptoticFunction φ d ≤ 0 := Iff.rfl

end AsymptoticDefs

section AsymptoticCalculus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real epigraph of $\varphi_\infty$ equals the asymptotic cone of the epigraph of $\varphi$. -/
theorem epigraph_asymptoticFunction_eq_asymptoticCone (φ : E → EReal) :
    {p : E × ℝ | asymptoticFunction φ p.1 ≤ (p.2 : EReal)} =
      asymptoticCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
  ext ⟨d, μ⟩; constructor
  · intro hle
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦ (d, μ + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (d, μ)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_const_nhds.add hinv)
    refine isClosed_asymptoticCone.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n : ℕ ↦ ?_)
    have hlt := lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr
      (lt_add_of_pos_right μ (by positivity : 0 < ((n : ℝ) + 1)⁻¹)))
    rw [asymptoticFunction_apply, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨t, dSeq, ht_pos, ht, hd, rfl⟩, hv⟩ := hlt
    exact mem_asymptoticCone_iff.mpr ((ht.atTop_smul_nhds_tendsto_asymptoticNhds
      (hd.prodMk_nhds tendsto_const_nhds)).frequently
      ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hv).mono fun k hk ↦
        (ereal_div_le_coe_iff (ht_pos k)).mp hk.le))
  · intro hmem
    rw [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul, ← Filter.map₂_smul,
      ← Filter.map_prod_eq_map₂, Filter.frequently_map] at hmem
    obtain ⟨ns, hns_tend, hns_mem⟩ := Filter.exists_seq_forall_of_frequently hmem
    obtain ⟨ht, hdμ⟩ := Filter.tendsto_prod_iff'.mp hns_tend
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (0 : ℝ)))
    exact (asymptoticFunction_le_liminf φ ((tendsto_add_atTop_iff_nat K).mpr ht)
      ((tendsto_add_atTop_iff_nat K).mpr ((continuous_fst.tendsto (d, μ)).comp hdμ))).trans <|
      (liminf_le_liminf (Filter.Eventually.of_forall fun k ↦
        (ereal_div_le_coe_iff (hK (k + K) (Nat.le_add_left K k))).mpr (hns_mem (k + K)))).trans
        (EReal.tendsto_coe.mpr ((tendsto_add_atTop_iff_nat K).mpr
          ((continuous_snd.tendsto (d, μ)).comp hdμ))).liminf_eq.le

/-- When `effectiveDomain φ` is nonempty, `asymptoticFunction φ 0 ≤ 0`. -/
theorem asymptoticFunction_zero_le_zero {φ : E → EReal} (hne : (effectiveDomain φ).Nonempty) :
    asymptoticFunction φ 0 ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (0, 0)).mpr
    (zero_mem_asymptoticCone.mpr
      ⟨(x₀, (φ x₀).toReal), EReal.le_coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne⟩)

/-- The origin belongs to `horizonKernel φ` whenever `effectiveDomain φ` is nonempty. -/
theorem zero_mem_horizonKernel {φ : E → EReal} (hne : (effectiveDomain φ).Nonempty) :
    (0 : E) ∈ horizonKernel φ := asymptoticFunction_zero_le_zero hne

/-- Positive homogeneity of `asymptoticFunction φ` for strictly positive scalars `c > 0`. -/
theorem asymptoticFunction_pos_homog (φ : E → EReal) {c : ℝ} (hc : 0 < c) (d : E) :
    asymptoticFunction φ (c • d) = (c : EReal) * asymptoticFunction φ d := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  have hepi := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ)
  have h1 : asymptoticFunction φ (c • d) ≤ (μ : EReal) ↔
      c • (d, c⁻¹ * μ) ∈ asymptoticCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    rw [show c • (d, c⁻¹ * μ) = (c • d, μ) by ext <;> simp [mul_inv_cancel_left₀ hc.ne']]
    exact hepi (c • d, μ)
  rw [h1, smul_mem_asymptoticCone_iff hc, ← hepi (d, c⁻¹ * μ), mem_ofPred_eq,
    ← ereal_coe_mul_le_iff hc, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']

/-- Positive scalar invariance of `horizonKernel φ` for `c > 0`. -/
theorem smul_mem_horizonKernel_iff {φ : E → EReal} {c : ℝ} (hc : 0 < c) {d : E} :
    c • d ∈ horizonKernel φ ↔ d ∈ horizonKernel φ := by
  simp only [mem_horizonKernel_iff, asymptoticFunction_pos_homog φ hc d]
  conv_lhs => rw [show (0 : EReal) = (c : EReal) * 0 by simp]
  exact ereal_coe_mul_le_iff hc

/-- The asymptotic function `asymptoticFunction φ` is globally lower semicontinuous. -/
theorem lowerSemicontinuous_asymptoticFunction (φ : E → EReal) :
    LowerSemicontinuous (asymptoticFunction φ) :=
  lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mpr
    ((epigraph_asymptoticFunction_eq_asymptoticCone φ).symm ▸ isClosed_asymptoticCone)

/-- The horizon kernel `horizonKernel φ` is always closed. -/
theorem isClosed_horizonKernel (φ : E → EReal) : IsClosed (horizonKernel φ) :=
  isClosed_sublevelSet (lowerSemicontinuous_asymptoticFunction φ) 0

/-- Pointwise monotonicity of `asymptoticFunction` with respect to the potential. -/
theorem asymptoticFunction_mono {φ ψ : E → EReal} (hle : ∀ x, φ x ≤ ψ x) (d : E) :
    asymptoticFunction φ d ≤ asymptoticFunction ψ d := by
  refine ereal_le_of_forall_le_coe fun μ hμ ↦ ?_
  have hφ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)
  have hψ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone ψ) (d, μ)
  exact hφ.mpr (asymptoticCone_mono (fun p hp ↦ (hle p.1).trans hp) (hψ.mp hμ))

/-- Subtracting a finite real constant leaves `asymptoticFunction φ` invariant. -/
theorem asymptoticFunction_sub_const (φ : E → EReal) (c : ℝ) (d : E) :
    asymptoticFunction (fun x ↦ φ x - (c : EReal)) d = asymptoticFunction φ d := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  have h₁ := Set.ext_iff.mp
    (epigraph_asymptoticFunction_eq_asymptoticCone (fun x ↦ φ x - (c : EReal))) (d, μ)
  have h₂ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)
  have hset : {p : E × ℝ | φ p.1 - (c : EReal) ≤ (p.2 : EReal)} =
      ((0 : E), -c) +ᵥ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    ext ⟨x, r⟩; simp [ereal_sub_coe_le_coe_iff, mem_vadd_set_iff_neg_vadd_mem, add_comm c r]
  rw [mem_ofPred_eq] at h₁ h₂; rw [h₁, hset, asymptoticCone_vadd, ← h₂]

/-- Linear shift: subtracting $\ell \in E^*$ shifts $\varphi_\infty(d)$ by $-\ell(d)$. -/
theorem asymptoticFunction_sub_linear (φ : E → EReal) (ℓ : E →L[ℝ] ℝ) (d : E) :
    asymptoticFunction (fun x ↦ φ x - (ℓ x : EReal)) d =
      asymptoticFunction φ d - (ℓ d : EReal) := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  let fst := ContinuousLinearMap.fst ℝ E ℝ; let snd := ContinuousLinearMap.snd ℝ E ℝ
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.ofContinuousLinearMap
    (fst.prod (snd + ℓ.comp fst)) (fst.prod (snd - ℓ.comp fst))
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [fst, snd])
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [fst, snd])
  have h₁ := Set.ext_iff.mp
    (epigraph_asymptoticFunction_eq_asymptoticCone (fun x ↦ φ x - (ℓ x : EReal))) (d, μ)
  have h₂ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ + ℓ d)
  rw [mem_ofPred_eq] at h₁ h₂
  rw [h₁, show {p : E × ℝ | φ p.1 - (ℓ p.1 : EReal) ≤ (p.2 : EReal)} =
      e ⁻¹' {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} by ext ⟨_, _⟩; simp [e, fst, snd,
        ereal_sub_coe_le_coe_iff], mem_asymptoticCone_preimage_cle e,
    show e (d, μ) = (d, μ + ℓ d) by ext <;> simp [e, fst, snd], ← h₂, ereal_sub_coe_le_coe_iff]

/-- Inner-product linear shift formula for `asymptoticFunction` on a real inner-product space. -/
theorem asymptoticFunction_sub_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (u d : H) :
    asymptoticFunction (fun x ↦ φ x - ((inner ℝ u x : ℝ) : EReal)) d =
      asymptoticFunction φ d - ((inner ℝ u d : ℝ) : EReal) :=
  asymptoticFunction_sub_linear φ (innerSL ℝ u) d

/-- **Nonnegative weighted-sum superadditivity of the asymptotic function.** -/
theorem sum_mul_asymptoticFunction_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : ι → E → ℝ) (d : E) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ w i ≠ 0),
        (w i : EReal) * asymptoticFunction (fun x ↦ (f i x : EReal)) d ≤
      asymptoticFunction (fun x ↦ ((∑ i, w i * f i x : ℝ) : EReal)) d := by
  classical
  let S := Finset.univ.filter (fun i ↦ w i ≠ 0)
  rw [asymptoticFunction_apply (fun x ↦ ((∑ i, w i * f i x : ℝ) : EReal)) d]
  refine le_sInf fun _ ⟨t, dSeq, _, ht, hd, hlim⟩ ↦ hlim ▸ ?_
  have hpt (k : ℕ) : (((∑ i, w i * f i (t k • dSeq k) : ℝ) : EReal) / (t k : EReal)) =
      ∑ i ∈ S, (w i : EReal) * ((f i (t k • dSeq k) : EReal) / (t k : EReal)) := by
    rw [show ∑ i, w i * f i (t k • dSeq k) = ∑ i ∈ S, w i * f i (t k • dSeq k) from
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]).symm,
      ← EReal.coe_div, Finset.sum_div, ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc, EReal.coe_mul, EReal.coe_div]
  simp_rw [hpt]; refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_liminf_le_liminf_sum_ereal S _)
  rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (hw i))
    (EReal.coe_ne_top (w i))]
  exact mul_le_mul_of_nonneg_left (asymptoticFunction_le_liminf _ ht hd)
    (EReal.coe_nonneg.mpr (hw i))

/-- Strict positivity of `asymptoticFunction` for nontrivial nonnegative weighted sums. -/
theorem asymptoticFunction_sum_mul_pos {ι : Type*} [Fintype ι] {w : ι → ℝ} {f : ι → E → ℝ} {d : E}
    (hw : ∀ i, 0 ≤ w i)
    (hpos : ∀ i, w i ≠ 0 → 0 < asymptoticFunction (fun x ↦ (f i x : EReal)) d)
    (hex : ∃ i, 0 < w i) :
    0 < asymptoticFunction (fun x ↦ ((∑ i, w i * f i x : ℝ) : EReal)) d := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  refine lt_of_lt_of_le (sum_ereal_pos_of_pos
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.ne'⟩⟩ fun i hi ↦ ?_)
    (sum_mul_asymptoticFunction_le hw f d)
  have hne : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact EReal.mul_pos (EReal.coe_pos.mpr (lt_of_le_of_ne (hw i) hne.symm)) (hpos i hne)

/-- Secant-supremum formula $(f)_\infty(d) = \sup_{t > 0} (f(x_0 + t d) - f(x_0)) / t$. -/
theorem asymptoticFunction_coe_eq_iSup_of_convexOn {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (x₀ d : E) :
    asymptoticFunction (fun x ↦ (f x : EReal)) d =
      ⨆ t : {t : ℝ // 0 < t}, (((f (x₀ + t.val • d) - f x₀) / t.val : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun t ↦ ereal_le_of_forall_le_coe fun μ hμ ↦ ?_)
  · have hdir : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + d) atTop (𝓝 d) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).smul_const x₀).add tendsto_const_nhds
    refine (asymptoticFunction_le_liminf (fun x ↦ (f x : EReal))
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))) hdir).trans
      (ereal_le_of_forall_le_coe fun μ hSμ ↦ ?_)
    have hbd (k : ℕ) : ((f (((k : ℝ) + 1) • (((k : ℝ) + 1)⁻¹ • x₀ + d)) : EReal) /
        (((k : ℝ) + 1 : ℝ) : EReal)) ≤ ((μ + f x₀ * ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [smul_add, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, ← EReal.coe_div,
        EReal.coe_le_coe_iff]
      have hsec := EReal.coe_le_coe_iff.mp ((le_iSup (fun t : {t : ℝ // 0 < t} ↦
        (((f (x₀ + t.val • d) - f x₀) / t.val : ℝ) : EReal)) ⟨(k : ℝ) + 1, hk⟩).trans hSμ)
      rw [show f (x₀ + ((k : ℝ) + 1) • d) / ((k : ℝ) + 1) =
        (f (x₀ + ((k : ℝ) + 1) • d) - f x₀) / ((k : ℝ) + 1) + f x₀ * ((k : ℝ) + 1)⁻¹ by
        field_simp [hk.ne']; ring]
      linarith
    exact (liminf_le_liminf (Filter.Eventually.of_forall hbd)).trans (EReal.tendsto_coe.mpr
      (by simpa using (tendsto_const_nhds (x := μ)).add ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul
        (f x₀)))).liminf_eq.le
  · have hcone := Convex.recessionCone_eq_asymptoticCone hf_conv.convex_epigraph_coe
      ((show {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} =
        {p : E × ℝ | f p.1 ≤ p.2} by ext; simp) ▸ hf_lsc.isClosed_epigraph)
      ⟨(x₀, f x₀), by simp⟩
    have hmem := (Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone _) (d, μ)).mp hμ
    rw [← hcone, SetLike.mem_coe, Set.mem_recessionCone] at hmem
    have hstep := hmem (x₀, f x₀) (by simp) t.val t.property.le
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_ofPred_eq,
      EReal.coe_le_coe_iff] at hstep
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ t.property).mpr (by linarith))

/-- Secant-limit formula $(f(x_0 + t d) - f(x_0)) / t \to (f)_\infty(d)$ as $t \to +\infty$. -/
theorem tendsto_secant_asymptoticFunction_coe_of_convexOn {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f) (x₀ d : E) :
    Tendsto (fun t : ℝ ↦ (((f (x₀ + t • d) - f x₀) / t : ℝ) : EReal)) atTop
      (𝓝 (asymptoticFunction (fun x ↦ (f x : EReal)) d)) := by
  rw [asymptoticFunction_coe_eq_iSup_of_convexOn hf_conv hf_lsc x₀ d]
  have hg : Monotone (fun t : {t : ℝ // 0 < t} ↦
      (((f (x₀ + t.val • d) - f x₀) / t.val : ℝ) : EReal)) := fun s t hst ↦ by
    simpa only [div_eq_inv_mul, EReal.coe_mul, EReal.coe_sub] using
      Convex.monotoneOn_ray_slope (f := fun x ↦ (f x : EReal))
        hf_conv.convex_epigraph_coe x₀ d s.property t.property hst
  let liftPos (t : ℝ) : {t : ℝ // 0 < t} := ⟨max t 1, lt_of_lt_of_le zero_lt_one (le_max_right t 1)⟩
  have hlift : Tendsto liftPos atTop atTop := Filter.tendsto_atTop.mpr fun ⟨b, _⟩ ↦
    (eventually_ge_atTop b).mono fun t ht ↦ Subtype.mk_le_mk.mpr (ht.trans (le_max_left t 1))
  refine ((tendsto_atTop_iSup hg).comp hlift).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; simp [liftPos, max_eq_left ht]

/-- Sequential lower bound along `‖x k‖ → ∞` and `‖x k‖⁻¹ • x k → d`. -/
theorem asymptoticFunction_le_liminf_norm {φ : E → EReal} {d : E} {x : ℕ → E}
    (hnorm : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hdir : Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 d)) :
    asymptoticFunction φ d ≤ Filter.liminf (fun k ↦ ((‖x k‖⁻¹ : ℝ) : EReal) * φ (x k)) atTop := by
  refine (asymptoticFunction_le_liminf φ hnorm hdir).trans_eq (Filter.liminf_congr ?_)
  filter_upwards [hnorm.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul, ereal_div_pos_eq_mul_inv _ hk]

/-- At `0`, `asymptoticFunction φ 0 = 0` for nonnegative `φ` with nonempty effective domain. -/
theorem asymptoticFunction_zero_of_nonneg {φ : E → EReal} (hφ : ∀ x, 0 ≤ φ x)
    (hdom : (effectiveDomain φ).Nonempty) : asymptoticFunction φ 0 = 0 :=
  le_antisymm (asymptoticFunction_zero_le_zero hdom) (asymptoticFunction_nonneg hφ 0)

/-- Positive scalar scaling commutes with `asymptoticFunction` on seminormed spaces. -/
theorem asymptoticFunction_smul_fun_of_pos (φ : E → EReal) (d : E) {μ : ℝ} (hμ : 0 < μ) :
    asymptoticFunction (fun x ↦ (μ : EReal) * φ x) d = (μ : EReal) * asymptoticFunction φ d := by
  simp only [asymptoticFunction_eq_liminf]
  have hcongr : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * ((μ : EReal) * φ (p.1 • p.2))) =ᶠ[
      Filter.atTop ×ˢ 𝓝 d] fun p : ℝ × E ↦
        (μ : EReal) * (((p.1⁻¹ : ℝ) : EReal) * φ (p.1 • p.2)) := by
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 d)] with p _
    rw [← mul_assoc, ← EReal.coe_mul, mul_comm p.1⁻¹ μ, EReal.coe_mul, mul_assoc]
  rw [Filter.liminf_congr hcongr,
    EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hμ.le) (EReal.coe_ne_top μ)]

/-- Superadditivity of `asymptoticFunction` for nonnegative extended-real functionals. -/
theorem asymptoticFunction_add_le {φ ψ : E → EReal} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x)
    (d : E) : asymptoticFunction φ d + asymptoticFunction ψ d ≤ asymptoticFunction (φ + ψ) d := by
  simp only [asymptoticFunction_eq_liminf]
  refine EReal.le_liminf_add.trans_eq (Filter.liminf_congr ?_)
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 d)] with p hp
  exact (ereal_coe_mul_add_of_pos_of_nonneg (inv_pos.mpr hp) (hφ _) (hψ _)).symm

/-- Continuous linear composition lower bound for `asymptoticFunction`. -/
theorem asymptoticFunction_comp_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → EReal) (Φ : E →L[ℝ] F) (d : E) :
    asymptoticFunction g (Φ d) ≤ asymptoticFunction (fun x ↦ g (Φ x)) d :=
  (asymptoticFunction_apply (fun x ↦ g (Φ x)) d).symm ▸ le_sInf fun _ ⟨t, dSeq, _, ht, hd, hv⟩ ↦
    hv ▸ (asymptoticFunction_le_liminf g ht ((Φ.continuous.tendsto d).comp hd)).trans_eq
      (by simp only [Function.comp_apply, Φ.map_smul])

end AsymptoticCalculus

/-! ### Finite-dimensional coercivity and compact minimizer attainment -/

section HorizonCoercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence `asymptoticCone ℝ X ∩ horizonKernel φ = {0} ↔ ⊆ {0}` for nonempty `X`, `dom φ`. -/
theorem asymptoticCone_inter_horizonKernel_eq_singleton_zero_iff {X : Set E} (hX : X.Nonempty)
    {φ : E → EReal} (hφ : (effectiveDomain φ).Nonempty) :
    asymptoticCone ℝ X ∩ horizonKernel φ = {0} ↔ asymptoticCone ℝ X ∩ horizonKernel φ ⊆ {0} :=
  ⟨Eq.subset, fun hsub ↦ Subset.antisymm hsub
    (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr hX, zero_mem_horizonKernel hφ⟩)⟩

private lemma exists_tendsto_sphere_of_forall_norm_gt [ProperSpace E] (x : ℕ → E)
    (hx : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x k‖) :
    ∃ (d : E) (sub : ℕ → ℕ), d ∈ Metric.sphere (0 : E) 1 ∧ StrictMono sub ∧
      Tendsto (fun k ↦ ‖x (sub k)‖) atTop atTop ∧
      Tendsto (fun k ↦ ‖x (sub k)‖⁻¹ • x (sub k)) atTop (𝓝 d) := by
  obtain ⟨d, hd, sub, hm, hl⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k ↦ ‖x k‖⁻¹ • x k) fun k ↦ by
      simp [norm_smul, inv_mul_cancel₀ (lt_of_lt_of_le (by positivity) (hx k)).ne']
  exact ⟨d, sub, hd, hm, (tendsto_atTop_mono hx
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hm.tendsto_atTop, hl⟩

variable [ProperSpace E]

/-- **Linear lower growth from trivial horizon-kernel intersection.** -/
theorem exists_pos_linear_lower_bound_of_horizonKernel_inter {X : Set E} {f : E → ℝ}
    (hinter : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x : EReal)) ⊆ {0}) :
    ∃ γ > 0, ∃ R > 0, ∀ x ∈ X, R ≤ ‖x‖ → γ * ‖x‖ ≤ f x := by
  by_contra hnot; push Not at hnot
  choose xSeq hx_mem hx_norm hx_lt using fun k : ℕ ↦
    hnot (((k : ℝ) + 1)⁻¹) (by positivity) ((k : ℝ) + 1) (by positivity)
  obtain ⟨d, sub, hd_sph, hsub_mono, ht_tend, hsub_tend⟩ :=
    exists_tendsto_sphere_of_forall_norm_gt xSeq hx_norm
  have hx_pos (k : ℕ) : 0 < ‖xSeq k‖ := lt_of_lt_of_le (by positivity) (hx_norm k)
  have hprod (k : ℕ) : ‖xSeq (sub k)‖ • (‖xSeq (sub k)‖⁻¹ • xSeq (sub k)) = xSeq (sub k) := by
    simp [smul_smul, mul_inv_cancel₀ (hx_pos (sub k)).ne']
  have hd_cone : d ∈ asymptoticCone ℝ X := mem_asymptoticCone_iff.mpr <|
    (ht_tend.atTop_smul_nhds_tendsto_asymptoticNhds hsub_tend).frequently <|
      Eventually.frequently <| Filter.Eventually.of_forall fun k ↦ by
        simpa only [hprod k] using hx_mem (sub k)
  have hd_kern : d ∈ horizonKernel (fun x ↦ (f x : EReal)) :=
    mem_horizonKernel_iff.mpr <| (asymptoticFunction_le_liminf _ ht_tend hsub_tend).trans <|
      (liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ by
        rw [hprod k, ← EReal.coe_div, EReal.coe_le_coe_iff, div_le_iff₀ (hx_pos (sub k))]
        exact (hx_lt (sub k)).le)).trans (EReal.tendsto_coe.mpr <| tendsto_inv_atTop_zero.comp <|
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
            hsub_mono.tendsto_atTop).liminf_eq.le
  rw [mem_singleton_iff.mp (hinter ⟨hd_cone, hd_kern⟩), Metric.mem_sphere, dist_self] at hd_sph
  exact zero_ne_one hd_sph

/-- **Norm coercivity along $X$ from trivial horizon-kernel intersection.** -/
theorem tendsto_atTop_on_of_horizonKernel_inter {X : Set E} {f : E → ℝ}
    (hinter : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x : EReal)) ⊆ {0}) :
    Tendsto f (Filter.comap norm atTop ⊓ 𝓟 X) atTop := by
  obtain ⟨γ, hγ, R, _, hbound⟩ := exists_pos_linear_lower_bound_of_horizonKernel_inter hinter
  refine Filter.tendsto_atTop.mpr fun b ↦ Filter.mem_inf_of_inter
    (Filter.preimage_mem_comap (Ici_mem_atTop (max R (b / γ)))) (mem_principal_self X) ?_
  rintro x ⟨hxM, hxX⟩; simp only [mem_preimage, mem_Ici] at hxM
  exact (mul_div_cancel₀ b hγ.ne' ▸ mul_le_mul_of_nonneg_left
    ((le_max_right R (b / γ)).trans hxM) hγ.le).trans
    (hbound x hxX ((le_max_left R (b / γ)).trans hxM))

/-- **Existence and compactness of global minimizers from trivial horizon-kernel intersection.** -/
theorem nonempty_and_isCompact_argmin_of_horizonKernel_inter {X : Set E} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hinter : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x : EReal)) ⊆ {0}) :
    {x ∈ X | IsMinOn f X x}.Nonempty ∧ IsCompact {x ∈ X | IsMinOn f X x} := by
  obtain ⟨γ, hγ, R, _, hbound⟩ := exists_pos_linear_lower_bound_of_horizonKernel_inter hinter
  obtain ⟨x₀, hx₀⟩ := hX_ne; let S : Set E := X ∩ {x : E | f x ≤ f x₀}
  have hS_cpct : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (hX_closed.inter (hf_lsc.isClosed_preimage (f x₀))) <|
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max R (|f x₀| / γ), fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact if hR : R ≤ ‖x‖ then ((le_div_iff₀' hγ).mpr
        ((hbound x hx.1 hR).trans (hx.2.trans (le_abs_self _)))).trans (le_max_right R _)
        else (le_of_not_ge hR).trans (le_max_left R _)⟩
  obtain ⟨xStar, hxStarS, hminS⟩ := LowerSemicontinuousOn.exists_isMinOn (s := S)
    ⟨x₀, hx₀, (le_rfl : f x₀ ≤ f x₀)⟩ hS_cpct (hf_lsc.lowerSemicontinuousOn S)
  have hminX : IsMinOn f X xStar := fun y hy ↦
    if hyf : f y ≤ f x₀ then hminS ⟨hy, hyf⟩ else hxStarS.2.trans (le_of_not_ge hyf)
  refine ⟨⟨xStar, hxStarS.1, hminX⟩, hS_cpct.of_isClosed_subset ?_ fun x ⟨hxX, h⟩ ↦ ⟨hxX, h hx₀⟩⟩
  exact (show {x ∈ X | IsMinOn f X x} = X ∩ {x : E | f x ≤ f xStar} by ext x; exact
    ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hxStarS.1⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ hy ↦ h.trans (hminX hy)⟩⟩) ▸
    hX_closed.inter (hf_lsc.isClosed_preimage (f xStar))

/-- Sublevel boundedness in proper normed spaces under trivial asymptotic zero-kernel. -/
theorem isBounded_sublevel_of_horizonKernel_eq_zero {φ : E → EReal} (hφ : ∀ x, 0 ≤ φ x)
    (hker : ∀ d, d ≠ 0 → asymptoticFunction φ d ≠ 0) (M : ℝ) :
    Bornology.IsBounded (sublevelSet φ M) := by
  by_contra h_unbdd; rw [isBounded_iff_forall_norm_le] at h_unbdd; push Not at h_unbdd
  choose x hx_le hx_norm using fun k : ℕ ↦ h_unbdd ((k : ℝ) + 1)
  obtain ⟨d, sub, hd_mem, _, hynorm, hsub_lim⟩ :=
    exists_tendsto_sphere_of_forall_norm_gt x fun k ↦ (hx_norm k).le
  have hle0 : asymptoticFunction φ d ≤ 0 :=
    (asymptoticFunction_le_liminf_norm hynorm hsub_lim).trans <|
      (Filter.liminf_le_liminf (Filter.Eventually.of_forall fun j ↦ by
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left (hx_le (sub j))
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr (norm_nonneg _))))).trans
        (EReal.tendsto_coe.mpr
          (by simpa using (tendsto_inv_atTop_zero.comp hynorm).mul_const M)).liminf_eq.le
  exact hker d (fun h0 ↦ by simp [h0] at hd_mem) (le_antisymm hle0 (asymptoticFunction_nonneg hφ d))

/-- Weierstrass minimizer existence and compactness under trivial asymptotic zero-kernel. -/
theorem exists_isMin_of_lsc_of_horizonKernel_eq_zero {φ : E → EReal}
    (hlsc : LowerSemicontinuous φ) (hφ : ∀ x, 0 ≤ φ x) (hdom : (effectiveDomain φ).Nonempty)
    (hker : ∀ d, d ≠ 0 → asymptoticFunction φ d ≠ 0) :
    IsCompact {x : E | φ x ≠ ⊤ ∧ ∀ z : E, φ x ≤ φ z} ∧
      {x : E | φ x ≠ ⊤ ∧ ∀ z : E, φ x ≤ φ z}.Nonempty := by
  classical
  obtain ⟨x₀, hx₀⟩ := hdom
  have hcpct (r : ℝ) : IsCompact (sublevelSet φ r) := Metric.isCompact_of_isClosed_isBounded
    (isClosed_sublevelSet hlsc r) (isBounded_sublevel_of_horizonKernel_eq_zero hφ hker r)
  have hM : φ x₀ = ((φ x₀).toReal : EReal) := (EReal.coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hφ x₀))).symm
  obtain ⟨xstar, hxstar_S, hxstar_min⟩ :=
    (hlsc.lowerSemicontinuousOn _).exists_isMinOn ⟨x₀, mem_sublevelSet_iff.mpr hM.le⟩ (hcpct _)
  have hxstar_top : φ xstar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hxstar_S
  have hxstar_glob (z : E) : φ xstar ≤ φ z :=
    if hz : z ∈ sublevelSet φ (φ x₀).toReal then hxstar_min hz else hxstar_S.trans (not_le.mp hz).le
  have hmstar : φ xstar = ((φ xstar).toReal : EReal) :=
    (EReal.coe_toReal hxstar_top (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hφ xstar))).symm
  refine ⟨(show {x : E | φ x ≠ ⊤ ∧ ∀ z : E, φ x ≤ φ z} = sublevelSet φ (φ xstar).toReal by
    ext x; simp only [Set.mem_ofPred_eq, mem_sublevelSet_iff]
    exact ⟨fun ⟨_, h⟩ ↦ hmstar ▸ h xstar, fun hle ↦ ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) hle,
      fun z ↦ (hle.trans_eq hmstar.symm).trans (hxstar_glob z)⟩⟩) ▸ hcpct _,
    ⟨xstar, hxstar_top, hxstar_glob⟩⟩

end HorizonCoercivity

section NormedAsymptoticExtras

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma norm_gt_half_of_mem_ball {u v : E} (hv : v ∈ Metric.ball u (‖u‖ / 2)) :
    ‖u‖ / 2 < ‖v‖ := by
  linarith [norm_sub_norm_le u v,
    show ‖u - v‖ < ‖u‖ / 2 by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hv]

/-- `asymptoticFunction (charIndicator B) = charIndicator {0}` for nonempty bounded `B`. -/
theorem asymptoticFunction_charIndicator_of_isBounded {B : Set E} (hB : Bornology.IsBounded B)
    (hne : B.Nonempty) (d : E) :
    asymptoticFunction (charIndicator B) d = charIndicator ({0} : Set E) d := by
  rcases eq_or_ne d 0 with rfl | hd
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [charIndicator_of_mem (mem_singleton 0)]
    exact asymptoticFunction_zero_of_nonneg (charIndicator_nonneg B) ⟨x₀, by simp [hx₀]⟩
  · rw [charIndicator_of_notMem (mem_singleton_iff.not.mpr hd), asymptoticFunction_eq_liminf]
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
    set R' : ℝ := max R 0 + 1; have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hev : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * charIndicator B (p.1 • p.2)) =ᶠ[
        Filter.atTop ×ˢ 𝓝 d] fun _ ↦ (⊤ : EReal) := by
      filter_upwards [Filter.prod_mem_prod (eventually_gt_atTop (2 * R' / ‖d‖))
        (Metric.ball_mem_nhds d (half_pos hdn))] with p ⟨ht, hu⟩
      have ht_pos : 0 < p.1 := (div_pos (mul_pos zero_lt_two (by positivity)) hdn).trans ht
      have hprod : R' < ‖p.1 • p.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
          show R' = (2 * R' / ‖d‖) * (‖d‖ / 2) by field_simp]
        nlinarith [mul_lt_mul'' ht (norm_gt_half_of_mem_ball hu) (by positivity) (by positivity)]
      rw [charIndicator_of_notMem fun hm ↦
        by linarith [hR _ hm, lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)],
        EReal.coe_mul_top_of_pos (inv_pos.mpr ht_pos)]
    rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Fixed-point property of `charIndicator {0}` under `asymptoticFunction`. -/
@[simp, grind =] theorem asymptoticFunction_charIndicator_singleton_zero (d : E) :
    asymptoticFunction (charIndicator ({0} : Set E)) d = charIndicator ({0} : Set E) d :=
  asymptoticFunction_charIndicator_of_isBounded
    Bornology.isBounded_singleton (singleton_nonempty 0) d

/-- The asymptotic function of `z ↦ (1 / 2) * ‖z - y‖ ^ 2` equals `charIndicator {0}`. -/
theorem asymptoticFunction_half_norm_sub_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y u : F) :
    asymptoticFunction (fun z : F ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) u =
      charIndicator ({0} : Set F) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [charIndicator_of_mem (mem_singleton 0)]
    exact asymptoticFunction_zero_of_nonneg (fun _ ↦ EReal.coe_nonneg.mpr (by positivity))
      ⟨y, by simp⟩
  · rw [charIndicator_of_notMem (mem_singleton_iff.not.mpr hu), asymptoticFunction_eq_liminf]
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hc_pos : 0 < ‖u‖ ^ 2 / 32 := by positivity
    refine (EReal.tendsto_nhds_top_iff_real.mpr fun M ↦ ?_).liminf_eq
    filter_upwards [Filter.prod_mem_prod (eventually_gt_atTop
        (max (4 * ‖y‖ / ‖u‖ + 1) ((max M 0 + 1) / (‖u‖ ^ 2 / 32))))
      (Metric.ball_mem_nhds u (half_pos hun))] with p ⟨ht, hp2⟩
    have ht_pos : 0 < p.1 :=
      (by positivity : 0 < 4 * ‖y‖ / ‖u‖ + 1).trans ((le_max_left _ _).trans_lt ht)
    have hdiff : p.1 * (‖u‖ / 4) ≤ ‖p.1 • p.2 - y‖ := by
      have htri := norm_sub_norm_le (p.1 • p.2) y
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
      linarith [(div_lt_iff₀ hun).mp
        (by linarith [(le_max_left _ _).trans_lt ht] : 4 * ‖y‖ / ‖u‖ < p.1),
        mul_lt_mul_of_pos_left (norm_gt_half_of_mem_ball hp2) ht_pos]
    have hlow : p.1 * (‖u‖ ^ 2 / 32) ≤ p.1⁻¹ * ((1 / 2 : ℝ) * ‖p.1 • p.2 - y‖ ^ 2) :=
      (show p.1 * (‖u‖ ^ 2 / 32) = p.1⁻¹ * ((1 / 2 : ℝ) * (p.1 * (‖u‖ / 4)) ^ 2) by
        field_simp [ht_pos.ne']; ring).trans_le (by gcongr)
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
    linarith [(div_lt_iff₀ hc_pos).mp ((le_max_right _ _).trans_lt ht), le_max_left M 0]

private lemma asymptoticFunction_add_comp_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ₁ : E → EReal} {g : F → EReal} {Φ : E →L[ℝ] F}
    (hφ₁ : ∀ x, 0 ≤ φ₁ x) (hg : ∀ y, 0 ≤ g y)
    (hker_g : ∀ w, asymptoticFunction g w = 0 → w = 0)
    (hker_φ : ∀ d, asymptoticFunction φ₁ d = 0 → Φ d = 0 → d = 0) :
    ∀ d, d ≠ 0 → asymptoticFunction (fun x ↦ φ₁ x + g (Φ x)) d ≠ 0 := fun d hd h0 ↦ by
  have hnn1 := asymptoticFunction_nonneg hφ₁ d
  have hnn2 := asymptoticFunction_nonneg (fun x ↦ hg (Φ x)) d
  obtain ⟨h1, h2⟩ := (ereal_add_eq_zero_iff_of_nonneg hnn1 hnn2).mp (le_antisymm
    ((asymptoticFunction_add_le hφ₁ (fun x ↦ hg (Φ x)) d).trans_eq h0) (add_nonneg hnn1 hnn2))
  exact hd (hker_φ d h1 (hker_g (Φ d) (le_antisymm
    ((asymptoticFunction_comp_le g Φ d).trans_eq h2) (asymptoticFunction_nonneg hg (Φ d)))))

/-- Constrained minimizer compactness and existence under `{d | φ_∞ d = 0} ∩ ker Φ = {0}`. -/
theorem exists_constrained_minimizer_of_horizonKernel_inter {F : Type*} [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → EReal} (hlsc : LowerSemicontinuous φ)
    (hφ : ∀ x, 0 ≤ φ x) (Φ : E →L[ℝ] F) (y : F) {δ : ℝ} {x₀ : E}
    (hfeas : ‖y - Φ x₀‖ ≤ δ) (hx₀_top : φ x₀ ≠ ⊤)
    (hker : ∀ d, asymptoticFunction φ d = 0 → Φ d = 0 → d = 0) :
    IsCompact {x : E | ‖y - Φ x‖ ≤ δ ∧ ∀ z, ‖y - Φ z‖ ≤ δ → φ x ≤ φ z} ∧
      {x : E | ‖y - Φ x‖ ≤ δ ∧ ∀ z, ‖y - Φ z‖ ≤ δ → φ x ≤ φ z}.Nonempty := by
  let B : Set F := Metric.closedBall y δ
  let Fobj : E → EReal := fun x ↦ φ x + charIndicator B (Φ x)
  have hmem (x : E) : ‖y - Φ x‖ ≤ δ ↔ Φ x ∈ B := by
    simp [B, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hbot (x : E) : φ x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (hφ x)
  have htop_out {x : E} (hx : Φ x ∉ B) : Fobj x = ⊤ := by
    simp [Fobj, charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hbot x)]
  have hset : {x : E | Fobj x ≠ ⊤ ∧ ∀ z : E, Fobj x ≤ Fobj z} =
      {x : E | ‖y - Φ x‖ ≤ δ ∧ ∀ z, ‖y - Φ z‖ ≤ δ → φ x ≤ φ z} := by
    ext x; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨ht, hm⟩ ↦ ?_, fun ⟨hf, hm⟩ ↦ ?_⟩
    · have hxB : Φ x ∈ B := by_contra fun h ↦ ht (htop_out h)
      exact ⟨(hmem x).mpr hxB, fun z hz ↦ by
        simpa [Fobj, charIndicator_of_mem hxB, charIndicator_of_mem ((hmem z).mp hz)] using hm z⟩
    · have hFx : Fobj x = φ x := by simp [Fobj, charIndicator_of_mem ((hmem x).mp hf)]
      refine ⟨hFx ▸ ne_top_of_le_ne_top hx₀_top (hm x₀ hfeas), fun z ↦ ?_⟩
      by_cases hz : Φ z ∈ B
      · simpa [Fobj, charIndicator_of_mem hz, hFx] using hm z ((hmem z).mpr hz)
      · exact (htop_out hz).symm ▸ le_top
  exact hset ▸ exists_isMin_of_lsc_of_horizonKernel_eq_zero (hlsc.ereal_add
    ((lowerSemicontinuous_charIndicator_iff.mpr Metric.isClosed_closedBall).comp Φ.continuous))
    (fun x ↦ add_nonneg (hφ x) (charIndicator_nonneg B _))
    ⟨x₀, mem_effectiveDomain_iff.mpr (lt_top_iff_ne_top.mpr
      (by simp [Fobj, charIndicator_of_mem ((hmem x₀).mp hfeas), hx₀_top]))⟩
    (asymptoticFunction_add_comp_ne_zero hφ (charIndicator_nonneg B)
      (fun w hw ↦ mem_singleton_iff.mp (charIndicator_eq_zero_iff.mp (by
        rwa [asymptoticFunction_charIndicator_of_isBounded Metric.isBounded_closedBall
          ⟨Φ x₀, (hmem x₀).mp hfeas⟩] at hw))) hker)

/-- Tikhonov minimizer compactness and existence under `{d | φ_∞ d = 0} ∩ ker Φ = {0}`. -/
theorem exists_tikhonov_minimizer_of_horizonKernel_inter {F : Type*} [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → EReal} (hlsc : LowerSemicontinuous φ)
    (hφ : ∀ x, 0 ≤ φ x) (hdom : (effectiveDomain φ).Nonempty) (Φ : E →L[ℝ] F) (y : F)
    {μ : ℝ} (hμ : 0 < μ) (hker : ∀ d, asymptoticFunction φ d = 0 → Φ d = 0 → d = 0) :
    IsCompact {x : E | ∀ z : E,
        (((1 / 2 : ℝ) * ‖Φ x - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * φ x ≤
          (((1 / 2 : ℝ) * ‖Φ z - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * φ z} ∧
      {x : E | ∀ z : E,
        (((1 / 2 : ℝ) * ‖Φ x - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * φ x ≤
          (((1 / 2 : ℝ) * ‖Φ z - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * φ z}.Nonempty := by
  let qF : F → EReal := fun v ↦ (((1 / 2 : ℝ) * ‖v - y‖ ^ 2 : ℝ) : EReal)
  let T : E → EReal := fun x ↦ (μ : EReal) * φ x + qF (Φ x)
  have hmJ_nn (x : E) : 0 ≤ (μ : EReal) * φ x := mul_nonneg (EReal.coe_nonneg.mpr hμ.le) (hφ x)
  obtain ⟨x₀, hx₀⟩ := hdom
  have hTx₀_top : T x₀ ≠ ⊤ := by
    change (μ : EReal) * φ x₀ + qF (Φ x₀) ≠ ⊤
    rw [← EReal.coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hφ x₀)), ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hset : {x : E | T x ≠ ⊤ ∧ ∀ z : E, T x ≤ T z} = {x : E | ∀ z : E,
      (((1 / 2 : ℝ) * ‖Φ x - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * φ x ≤
        (((1 / 2 : ℝ) * ‖Φ z - y‖ ^ 2 : ℝ) : EReal) + (μ : EReal) * φ z} := by
    ext x; simp only [Set.mem_ofPred_eq, T, qF, add_comm (qF (Φ _)), and_iff_right_iff_imp]
    exact fun hmin ↦ ne_top_of_le_ne_top hTx₀_top (hmin x₀)
  exact hset ▸ exists_isMin_of_lsc_of_horizonKernel_eq_zero
    ((lsc_const_mul_of_pos hlsc hμ).ereal_add
      (continuous_coe_real_ereal.comp (continuous_const.mul
        (((Φ.continuous.sub continuous_const).norm).pow 2))).lowerSemicontinuous)
    (fun x ↦ add_nonneg (hmJ_nn x) (EReal.coe_nonneg.mpr (by positivity)))
    ⟨x₀, mem_effectiveDomain_iff.mpr (lt_top_iff_ne_top.mpr hTx₀_top)⟩
    (asymptoticFunction_add_comp_ne_zero hmJ_nn (fun _ ↦ EReal.coe_nonneg.mpr (by positivity))
      (fun w hw ↦ mem_singleton_iff.mp (charIndicator_eq_zero_iff.mp
        (by rwa [asymptoticFunction_half_norm_sub_sq] at hw)))
      fun d hd hΦd ↦ hker d ((ereal_coe_mul_eq_zero_iff_of_pos hμ).mp
        ((asymptoticFunction_smul_fun_of_pos φ d hμ).symm.trans hd)) hΦd)

/-- Recession descent along directions with `asymptoticFunction φ d = 0` for convex lsc `φ`. -/
theorem apply_add_smul_le_of_asymptoticFunction_eq_zero {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    (hφ : ∀ x, 0 ≤ φ x) {x₀ d : E} (hx₀ : φ x₀ ≠ ⊤) (hd : asymptoticFunction φ d = 0)
    {s : ℝ} (hs : 0 ≤ s) : φ (x₀ + s • d) ≤ φ x₀ := by
  have hr₀ : φ x₀ = ((φ x₀).toReal : EReal) :=
    (EReal.coe_toReal hx₀ (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hφ x₀))).symm
  have hx₀_epi : (x₀, (φ x₀).toReal) ∈ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    EReal.le_coe_toReal hx₀
  have hrec : (d, (0 : ℝ)) ∈ Set.recessionCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    rw [← SetLike.mem_coe, Convex.recessionCone_eq_asymptoticCone hconv
      (lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mp hlsc) ⟨_, hx₀_epi⟩,
      ← epigraph_asymptoticFunction_eq_asymptoticCone]
    simp only [Set.mem_ofPred_eq, hd, EReal.coe_zero, le_rfl]
  have hstep := (Set.mem_recessionCone.mp hrec) (x₀, (φ x₀).toReal) hx₀_epi s hs
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero, mem_ofPred_eq] at hstep
  exact hstep.trans_eq hr₀.symm

/-- Strict uniqueness on `Φ x = Φ x₀` implies `{d | φ_∞ d = 0} ∩ ker Φ = {0}` for convex `φ`. -/
theorem horizonKernel_inter_ker_eq_zero_of_unique_min {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : E → EReal} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hφ : ∀ x, 0 ≤ φ x) {x₀ : E} (hx₀ : φ x₀ ≠ ⊤) (Φ : E →L[ℝ] F)
    (huniq : ∀ x, Φ x = Φ x₀ → x ≠ x₀ → φ x₀ < φ x) (d : E)
    (hd : asymptoticFunction φ d = 0) (hΦd : Φ d = 0) : d = 0 := by
  by_contra hd_ne
  exact not_le_of_gt (huniq (x₀ + d) (by rw [map_add, hΦd, add_zero]) (by simpa using hd_ne))
    (by simpa using
      apply_add_smul_le_of_asymptoticFunction_eq_zero hconv hlsc hφ hx₀ hd zero_le_one)

/-- The asymptotic function of the norm `x ↦ (‖x‖ : EReal)` is the norm itself. -/
@[simp, grind =] theorem asymptoticFunction_norm (d : E) :
    asymptoticFunction (fun x : E ↦ (‖x‖ : EReal)) d = (‖d‖ : EReal) := by
  rw [asymptoticFunction_eq_liminf]
  have hev : (fun p : ℝ × E ↦ ((p.1⁻¹ : ℝ) : EReal) * (‖p.1 • p.2‖ : EReal)) =ᶠ[
      Filter.atTop ×ˢ 𝓝 d] fun p : ℝ × E ↦ (‖p.2‖ : EReal) := by
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 d)] with p hp
    rw [norm_smul, Real.norm_of_nonneg hp.le, ← EReal.coe_mul, inv_mul_cancel_left₀ hp.ne']
  exact (Filter.liminf_congr hev).trans
    (EReal.tendsto_coe.mpr ((continuous_norm.tendsto d).comp tendsto_snd)).liminf_eq

/-- The norm functional `x ↦ (‖x‖ : EReal)` has trivial asymptotic zero-kernel. -/
theorem ker_asymptoticFunction_norm_eq_zero_iff (d : E) :
    asymptoticFunction (fun x : E ↦ (‖x‖ : EReal)) d = 0 ↔ d = 0 := by
  rw [asymptoticFunction_norm, EReal.coe_eq_zero, norm_eq_zero]

end NormedAsymptoticExtras

/-! ### $q$-Asymptotic function and $\alpha$-robust quasiconvexity -/

section QAsymptoticDefs

variable {E : Type*} [Add E] [SMul ℝ E]

/-- The *$q$-asymptotic function* of $\varphi$ at direction $d$. -/
noncomputable def qAsymptoticFunction (φ : E → EReal) (d : E) : EReal :=
  ⨆ x : effectiveDomain φ, ⨆ t : {t : ℝ // 0 < t}, (φ (x.val +
      t.val • d) - φ x.val) / (t.val : EReal)

/-- Function-level definitional unfolding of `qAsymptoticFunction`. -/
theorem qAsymptoticFunction_def (φ : E → EReal) :
    qAsymptoticFunction φ = fun d ↦ ⨆ x : effectiveDomain φ,
      ⨆ t : {t : ℝ // 0 < t}, (φ (x.val + t.val • d) - φ x.val) / (t.val : EReal) := by rfl

/-- Pointwise definitional unfolding of `qAsymptoticFunction φ d`. -/
theorem qAsymptoticFunction_apply (φ : E → EReal) (d : E) :
    qAsymptoticFunction φ d = ⨆ x : effectiveDomain φ,
      ⨆ t : {t : ℝ // 0 < t}, (φ (x.val + t.val • d) - φ x.val) / (t.val : EReal) := by rfl

/-- Difference-quotient supremum formula for `qAsymptoticFunction` on a coerced real function. -/
theorem qAsymptoticFunction_coe (f : E → ℝ) (d : E) :
    qAsymptoticFunction (fun x ↦ (f x : EReal)) d =
      ⨆ (x : E) (t : {t : ℝ // 0 < t}), (((f (x + t.val • d) - f x) / t.val : ℝ) : EReal) := by
  rw [qAsymptoticFunction_apply]
  refine le_antisymm (iSup_le fun x ↦ iSup_le fun t ↦ ?_) (iSup_le fun x ↦ iSup_le fun t ↦ ?_)
  · rw [← EReal.coe_sub, ← EReal.coe_div]; exact le_iSup₂_of_le x.val t le_rfl
  · refine le_iSup₂_of_le ⟨x, by simp⟩ t ?_; rw [← EReal.coe_sub, ← EReal.coe_div]

/-- The *$q$-horizon kernel* $\{d \in E \mid \varphi_q^\infty(d) \le 0\}$. -/
def qHorizonKernel (φ : E → EReal) : Set E := {d : E | qAsymptoticFunction φ d ≤ 0}

/-- Definitional unfolding of `qHorizonKernel`. -/
theorem qHorizonKernel_def (φ : E → EReal) :
    qHorizonKernel φ = {d : E | qAsymptoticFunction φ d ≤ 0} := by rfl

/-- A direction `d` belongs to `qHorizonKernel φ` iff `qAsymptoticFunction φ d ≤ 0`. -/
@[simp, grind =] theorem mem_qHorizonKernel_iff {φ : E → EReal} {d : E} :
    d ∈ qHorizonKernel φ ↔ qAsymptoticFunction φ d ≤ 0 := Iff.rfl

/-- `d ∈ qHorizonKernel (x ↦ (f x : EReal))` iff `f` is nonincreasing along every ray. -/
theorem mem_qHorizonKernel_coe_iff {f : E → ℝ} {d : E} :
    d ∈ qHorizonKernel (fun x ↦ (f x : EReal)) ↔ ∀ x : E, ∀ t : ℝ, 0 < t → f (x + t • d) ≤ f x := by
  rw [mem_qHorizonKernel_iff, qAsymptoticFunction_coe, iSup₂_le_iff]
  exact ⟨fun h x t ht ↦ by linarith [(div_le_iff₀ ht).mp (EReal.coe_le_coe_iff.mp (h x ⟨t, ht⟩))],
    fun h x t ↦ EReal.coe_le_coe_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x t.val t.property)) t.property.le)⟩

end QAsymptoticDefs

section QAsymptoticAlgebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma qAsymptoticFunction_pos_homog_le (φ : E → EReal) {c : ℝ} (hc : 0 < c) (d : E) :
    qAsymptoticFunction φ (c • d) ≤ (c : EReal) * qAsymptoticFunction φ d := by
  rw [qAsymptoticFunction_apply]; refine iSup_le fun x ↦ iSup_le fun t ↦ ?_
  have htc : 0 < t.val * c := mul_pos t.property hc
  rw [smul_smul, show ∀ z : EReal, z / (t.val : EReal) =
      (c : EReal) * (z / ((t.val * c : ℝ) : EReal))
    from fun z ↦ by rw [ereal_div_pos_eq_mul_inv z t.property, ereal_div_pos_eq_mul_inv z htc,
      ereal_coe_mul_mul hc (inv_pos.mpr htc), mul_inv_rev, mul_inv_cancel_left₀ hc.ne'],
    qAsymptoticFunction_apply]
  exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le x ⟨t.val * c, htc⟩ le_rfl)
    (EReal.coe_nonneg.mpr hc.le)

/-- Positive homogeneity of `qAsymptoticFunction φ` for strictly positive scalars `c > 0`. -/
theorem qAsymptoticFunction_pos_homog (φ : E → EReal) {c : ℝ} (hc : 0 < c) (d : E) :
    qAsymptoticFunction φ (c • d) = (c : EReal) * qAsymptoticFunction φ d := by
  refine le_antisymm (qAsymptoticFunction_pos_homog_le φ hc d) ?_
  have hinv := qAsymptoticFunction_pos_homog_le φ (inv_pos.mpr hc) (c • d)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  simpa [ereal_coe_mul_mul hc (inv_pos.mpr hc), hc.ne'] using
    mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)

/-- Positive scalar invariance of `qHorizonKernel φ` for `c > 0`. -/
theorem smul_mem_qHorizonKernel_iff {φ : E → EReal} {c : ℝ} (hc : 0 < c) {d : E} :
    c • d ∈ qHorizonKernel φ ↔ d ∈ qHorizonKernel φ := by
  simp only [mem_qHorizonKernel_iff, qAsymptoticFunction_pos_homog φ hc d]
  conv_lhs => rw [show (0 : EReal) = (c : EReal) * 0 by simp]
  exact ereal_coe_mul_le_iff hc

/-- Every proper potential satisfies `qAsymptoticFunction φ 0 = 0`. -/
theorem qAsymptoticFunction_zero {φ : E → EReal} (hφ : IsProperPotential φ) :
    qAsymptoticFunction φ 0 = 0 := by
  rw [qAsymptoticFunction_apply]
  have : Nonempty (effectiveDomain φ) := hφ.effectiveDomain_nonempty.to_subtype
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  simp_rw [smul_zero, add_zero, show ∀ (x : effectiveDomain φ) (t : {t : ℝ // 0 < t}),
    (φ x.val - φ x.val) / (t.val : EReal) = 0 from fun x _ ↦ by
      rw [EReal.sub_self (mem_effectiveDomain_iff.mp x.property).ne
          (hφ.ne_bot x.val), EReal.zero_div],
    iSup_const]

/-- The origin always belongs to `qHorizonKernel φ`. -/
theorem zero_mem_qHorizonKernel (φ : E → EReal) : (0 : E) ∈ qHorizonKernel φ :=
  (mem_qHorizonKernel_iff.mpr <| (qAsymptoticFunction_apply φ 0).symm ▸ iSup_le fun _ ↦
    iSup_le fun t ↦ (by rw [smul_zero, add_zero, ereal_div_pos_eq_mul_inv _ t.property]; exact
      (mul_le_mul_of_nonneg_left EReal.sub_self_le_zero
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr t.property.le))).trans_eq (mul_zero _)))

/-- **Epigraph recession-cone identity** for proper potentials $\varphi$. -/
theorem epigraph_qAsymptoticFunction_eq_recessionCone {φ : E → EReal} (hφ : IsProperPotential φ) :
    {p : E × ℝ | qAsymptoticFunction φ p.1 ≤ (p.2 : EReal)} =
      (Set.recessionCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} : Set (E × ℝ)) := by
  ext ⟨d, μ⟩; simp only [mem_ofPred_eq, qAsymptoticFunction_apply, iSup_le_iff, SetLike.mem_coe,
    Set.mem_recessionCone]
  refine ⟨fun h ⟨x, r⟩ hxr t ht ↦ ?_, fun hrec x t ↦ ?_⟩
  · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hxr ⊢
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hxr
    · have hx : x ∈ effectiveDomain φ := lt_of_le_of_lt hxr (EReal.coe_lt_top r)
      have hφx := (EReal.coe_toReal (mem_effectiveDomain_iff.mp hx).ne (hφ.ne_bot x)).symm
      have hstep := h ⟨x, hx⟩ ⟨t, ht_pos⟩
      rw [hφx, ereal_div_le_coe_iff ht_pos, ereal_sub_coe_le_coe_iff] at hstep
      exact hstep.trans (EReal.coe_le_coe_iff.mpr
        (by linarith [EReal.coe_le_coe_iff.mp (hφx ▸ hxr)]))
  · have hφx := (EReal.coe_toReal (mem_effectiveDomain_iff.mp x.property).ne (hφ.ne_bot x.val)).symm
    have hstep := hrec (x.val, (φ x.val).toReal) (by simp [← hφx]) t.val t.property.le
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hstep
    rwa [hφx, ereal_div_le_coe_iff t.property, ereal_sub_coe_le_coe_iff, add_comm (t.val * μ)]

/-- For a proper potential `φ`, the real epigraph of `qAsymptoticFunction φ` is convex. -/
theorem convex_epigraph_qAsymptoticFunction {φ : E → EReal} (hφ : IsProperPotential φ) :
    Convex ℝ {p : E × ℝ | qAsymptoticFunction φ p.1 ≤ (p.2 : EReal)} :=
  (epigraph_qAsymptoticFunction_eq_recessionCone hφ).symm ▸ fun _ hx _ hy _ _ ha hb _ ↦
    (Set.recessionCone ℝ _).add_mem ((Set.recessionCone ℝ _).smul_mem ha hx)
      ((Set.recessionCone ℝ _).smul_mem hb hy)

/-- For a proper potential `φ`, `qHorizonKernel φ` is convex. -/
theorem convex_qHorizonKernel {φ : E → EReal} (hφ : IsProperPotential φ) :
    Convex ℝ (qHorizonKernel φ) :=
  convex_sublevelSet_of_convex_epigraph (convex_epigraph_qAsymptoticFunction hφ) 0

end QAsymptoticAlgebraic

section QAsymptoticTopological

/-- For proper lsc `φ` on a topological module, `qAsymptoticFunction φ` is lsc. -/
theorem lowerSemicontinuous_qAsymptoticFunction {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ) :
    LowerSemicontinuous (qAsymptoticFunction φ) :=
  lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mpr
    ((epigraph_qAsymptoticFunction_eq_recessionCone hφ).symm ▸
      Set.isClosed_recessionCone (lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mp hlsc))

/-- For a proper lower semicontinuous potential `φ`, `qHorizonKernel φ` is closed. -/
theorem isClosed_qHorizonKernel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ) : IsClosed (qHorizonKernel φ) :=
  isClosed_sublevelSet (lowerSemicontinuous_qAsymptoticFunction hφ hlsc) 0

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Comparison:** `asymptoticFunction φ d ≤ qAsymptoticFunction φ d` for proper `φ`. -/
theorem asymptoticFunction_le_qAsymptoticFunction {φ : E → EReal} (hφ : IsProperPotential φ)
    (d : E) : asymptoticFunction φ d ≤ qAsymptoticFunction φ d :=
  ereal_le_of_forall_le_coe fun μ hμ ↦
    let ⟨x₀, hx₀⟩ := hφ.effectiveDomain_nonempty
    (Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)).mpr
      (recessionCone_subset_asymptoticCone ⟨(x₀, (φ x₀).toReal), EReal.le_coe_toReal
        (mem_effectiveDomain_iff.mp hx₀).ne⟩
        ((Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ) (d, μ)).mp hμ))

/-- For any proper potential `φ`, `qHorizonKernel φ ⊆ horizonKernel φ`. -/
theorem qHorizonKernel_subset_horizonKernel {φ : E → EReal} (hφ : IsProperPotential φ) :
    qHorizonKernel φ ⊆ horizonKernel φ :=
  fun d hd ↦ (asymptoticFunction_le_qAsymptoticFunction hφ d).trans hd

/-- For proper lsc `φ` with convex epigraph, `asymptoticFunction φ = qAsymptoticFunction φ`. -/
theorem asymptoticFunction_eq_qAsymptoticFunction_of_convex_epigraph {φ : E → EReal}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (d : E) :
    asymptoticFunction φ d = qAsymptoticFunction φ d := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hφ.effectiveDomain_nonempty
  have hcones := Convex.recessionCone_eq_asymptoticCone hconv
    (lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mp hlsc)
    ⟨(x₀, (φ x₀).toReal), EReal.le_coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne⟩
  have h1 := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)
  have h2 := Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ) (d, μ)
  rw [mem_ofPred_eq] at h1 h2; rw [h1, ← hcones, ← h2]

/-- For lsc convex `f : E → ℝ`, `asymptoticFunction` and `qAsymptoticFunction` coincide. -/
theorem asymptoticFunction_coe_eq_qAsymptoticFunction_of_convexOn {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f) (d : E) :
    asymptoticFunction (fun x ↦ (f x : EReal)) d = qAsymptoticFunction (fun x ↦ (f x : EReal)) d :=
  asymptoticFunction_eq_qAsymptoticFunction_of_convex_epigraph
    ⟨fun x ↦ EReal.coe_ne_bot (f x), 0, EReal.coe_ne_top (f 0)⟩ hf_conv.convex_epigraph_coe
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc
      fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h) d

/-- **Linear perturbation shift for the $q$-asymptotic function.** -/
theorem qAsymptoticFunction_sub_linear {φ : E → EReal} (hφ : IsProperPotential φ)
    (ℓ : E →L[ℝ] ℝ) (d : E) :
    qAsymptoticFunction (fun x ↦ φ x - (ℓ x : EReal)) d =
      qAsymptoticFunction φ d - (ℓ d : EReal) := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have hφ_sub : IsProperPotential (fun x ↦ φ x - (ℓ x : EReal)) :=
    isProperPotential_iff.mpr ⟨fun z ↦ by
      rcases eq_top_or_lt_top (φ z) with htop | hlt
      · simp [htop]
      · rw [← EReal.coe_toReal hlt.ne (hφ.ne_bot z), ← EReal.coe_sub]; exact EReal.coe_ne_bot _,
      z₀, by rw [← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_sub]; exact EReal.coe_ne_top _⟩
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  have h1 := Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ_sub) (d, μ)
  have h2 := Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ) (d, μ + ℓ d)
  rw [mem_ofPred_eq] at h1 h2; rw [h1, ereal_sub_coe_le_coe_iff, h2]
  simp only [SetLike.mem_coe, Set.mem_recessionCone, Prod.forall, mem_ofPred_eq,
    ereal_sub_coe_le_coe_iff, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  exact ⟨fun h x s hxs t ht ↦ by
      have := h x (s - ℓ x) (by simpa only [sub_add_cancel] using hxs) t ht
      rw [map_add, map_smul, smul_eq_mul] at this
      simpa only [show s - ℓ x + t * μ + (ℓ x + t * ℓ d) = s + t * (μ + ℓ d) by ring] using this,
    fun h x r hxr t ht ↦ by
      have := h x (r + ℓ x) hxr t ht
      rw [map_add, map_smul, smul_eq_mul]
      simpa only [show r + ℓ x + t * (μ + ℓ d) = r + t * μ + (ℓ x + t * ℓ d) by ring] using this⟩

/-- Inner-product linear shift formula for `qAsymptoticFunction` on a proper potential. -/
theorem qAsymptoticFunction_sub_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} (hφ : IsProperPotential φ) (u d : H) :
    qAsymptoticFunction (fun x ↦ φ x - ((inner ℝ u x : ℝ) : EReal)) d =
      qAsymptoticFunction φ d - ((inner ℝ u d : ℝ) : EReal) :=
  qAsymptoticFunction_sub_linear hφ (innerSL ℝ u) d

end QAsymptoticTopological

/-! ### $\alpha$-Robust quasiconvexity and horizon-kernel coincidence -/

section RobustQuasiconvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- $\varphi$ is *$\alpha$-robustly quasiconvex* under linear tilts $\|u\| < \alpha$. -/
def IsRobustlyQuasiconvex (α : ℝ) (φ : E → EReal) : Prop :=
  ∀ u ∈ Metric.ball (0 : E) α, ∀ r : ℝ,
    Convex ℝ (sublevelSet (fun x ↦ φ x + ((inner ℝ u x : ℝ) : EReal)) r)

/-- Definitional unfolding of `IsRobustlyQuasiconvex`. -/
theorem isRobustlyQuasiconvex_def (α : ℝ) (φ : E → EReal) :
    IsRobustlyQuasiconvex α φ = (∀ u ∈ Metric.ball (0 : E) α, ∀ r : ℝ,
      Convex ℝ (sublevelSet (fun x ↦ φ x + ((inner ℝ u x : ℝ) : EReal)) r)) := by rfl

/-- Logical equivalence unfolding `IsRobustlyQuasiconvex α φ`. -/
@[simp, grind =] theorem isRobustlyQuasiconvex_iff {α : ℝ} {φ : E → EReal} :
    IsRobustlyQuasiconvex α φ ↔
      ∀ u ∈ Metric.ball (0 : E) α, ∀ r : ℝ,
        Convex ℝ (sublevelSet (fun x ↦ φ x + ((inner ℝ u x : ℝ) : EReal)) r) := Iff.rfl

/-- Every potential with convex real epigraph is $\alpha$-robustly quasiconvex for all $\alpha$. -/
theorem IsRobustlyQuasiconvex.of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (α : ℝ) :
    IsRobustlyQuasiconvex α φ := by
  refine isRobustlyQuasiconvex_iff.mpr fun u _ r ↦ convex_sublevelSet_of_convex_epigraph ?_ r
  rintro ⟨x, s₁⟩ hx ⟨y, s₂⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, ereal_add_coe_le_coe_iff] at hx hy ⊢
  have hmem := hconv (x := (x, s₁ - inner ℝ u x)) (y := (y, s₂ - inner ℝ u y)) hx hy ha hb hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_ofPred_eq] at hmem
  rwa [show a * (s₁ - inner ℝ u x) + b * (s₂ - inner ℝ u y) =
      a * s₁ + b * s₂ - inner ℝ u (a • x + b • y) by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring] at hmem

private lemma scaled_dir_mem_ball {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hγα : γ ≤ α / 2)
    {z : E} (hz : z ≠ 0) : (γ / ‖z‖) • z ∈ Metric.ball (0 : E) α := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg
    (div_nonneg hγ (norm_nonneg z)), div_mul_cancel₀ γ (norm_ne_zero_iff.mpr hz)]
  exact lt_of_le_of_lt hγα (half_lt_self hα)

/-- **Local minimizers of $\alpha$-robustly quasiconvex functions ($\alpha > 0$) are global.** -/
theorem IsRobustlyQuasiconvex.isMinOn_univ_of_isLocalMin {α : ℝ} {f : E → ℝ}
    (hrob : IsRobustlyQuasiconvex α (fun x ↦ (f x : EReal))) (hα : 0 < α) {x₀ : E}
    (hloc : IsLocalMin f x₀) : IsMinOn f Set.univ x₀ := by
  intro y _; change f x₀ ≤ f y; by_contra hlt; push Not at hlt
  have hne : y - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ (ne_of_lt hlt) (congrArg f h)
  have hd_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let γ := min (α / 2) ((f x₀ - f y) / (2 * ‖y - x₀‖))
  have hγ_pos : 0 < γ :=
    lt_min (half_pos hα) (div_pos (sub_pos.mpr hlt) (mul_pos zero_lt_two hd_pos))
  let u : E := (γ / ‖y - x₀‖) • (y - x₀)
  have hu_self : inner ℝ u (y - x₀) = γ * ‖y - x₀‖ := by
    dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
  have hdiff : inner ℝ u y - inner ℝ u x₀ = γ * ‖y - x₀‖ := by rw [← inner_sub_right, hu_self]
  let θ := min (1 / 2 : ℝ) (δ / (2 * ‖y - x₀‖))
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos hδ (mul_pos zero_lt_two hd_pos))
  have hγ_le : γ ≤ (f x₀ - f y) / (2 * ‖y - x₀‖) := min_le_right _ _
  have hz_mem := (isRobustlyQuasiconvex_iff.mp hrob) u
    (scaled_dir_mem_ball hα hγ_pos.le (min_le_left _ _) hne) (f x₀ + inner ℝ u x₀)
    (x := x₀) (by rw [mem_sublevelSet_iff, ← EReal.coe_add])
    (y := y) (by rw [mem_sublevelSet_iff, ← EReal.coe_add, EReal.coe_le_coe_iff]
                 linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp hγ_le])
    (by linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * ‖y - x₀‖))]) hθ_pos.le (sub_add_cancel 1 θ)
  rw [mem_sublevelSet_iff, ← EReal.coe_add, EReal.coe_le_coe_iff,
    show (1 - θ) • x₀ + θ • y = x₀ + θ • (y - x₀) by rw [sub_smul, one_smul, smul_sub]; abel,
    inner_add_right, real_inner_smul_right, hu_self] at hz_mem
  have hdist : dist (x₀ + θ • (y - x₀)) x₀ < δ := by
    have hθ_le : θ ≤ δ / (2 * ‖y - x₀‖) := min_le_right _ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ_pos.le]
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp hθ_le]
  exact not_le_of_gt (by linarith [mul_pos (mul_pos hθ_pos hγ_pos) hd_pos]) (hball hdist)

/-- **Horizon-kernel coincidence under $\alpha$-robust quasiconvexity ($\alpha > 0$).** -/
theorem qHorizonKernel_coe_eq_horizonKernel_of_isRobustlyQuasiconvex {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hrob : IsRobustlyQuasiconvex α (fun x ↦ (f x : EReal))) :
    qHorizonKernel (fun x ↦ (f x : EReal)) = horizonKernel (fun x ↦ (f x : EReal)) := by
  refine Subset.antisymm (qHorizonKernel_subset_horizonKernel
    ⟨fun x ↦ EReal.coe_ne_bot (f x), 0, EReal.coe_ne_top (f 0)⟩) fun d hd_kern ↦ ?_
  by_contra hd_not_q; rw [mem_qHorizonKernel_coe_iff] at hd_not_q; push Not at hd_not_q
  obtain ⟨x₀, t₀, ht₀, hlt⟩ := hd_not_q
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hlt
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let σ := (f (x₀ + t₀ • d) - f x₀) / t₀; have hσ_pos : 0 < σ := div_pos (sub_pos.mpr hlt) ht₀
  let γ := min (σ / (2 * ‖d‖)) (α / 2)
  have hγ_pos : 0 < γ := lt_min (div_pos hσ_pos (mul_pos zero_lt_two hd_pos)) (half_pos hα)
  let v : E := -((γ / ‖d‖) • d); let ψ : E → ℝ := fun z ↦ f z + inner ℝ v z
  let β := ψ x₀ + σ * t₀ / 4; let L : Set E := {z : E | ψ z ≤ β}
  have hv_ball : v ∈ Metric.ball (0 : E) α := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right]
    exact Metric.mem_ball.mp (scaled_dir_mem_ball hα hγ_pos.le (min_le_right _ _) hd_ne)
  have hγd_le : γ * ‖d‖ ≤ σ / 2 := by
    have h1 : γ ≤ σ / (2 * ‖d‖) := min_le_left _ _
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp h1]
  have hz₁_not_L : x₀ + t₀ • d ∉ L := fun hmem ↦ by
    have hdiff : inner ℝ v (x₀ + t₀ • d) - inner ℝ v x₀ = -t₀ * (γ * ‖d‖) := by
      dsimp only [v]; rw [inner_add_right, add_sub_cancel_left, real_inner_smul_right,
        inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
    have hmul : t₀ * (γ * ‖d‖) ≤ t₀ * (σ / 2) := mul_le_mul_of_nonneg_left hγd_le ht₀.le
    have hσ_eq : f (x₀ + t₀ • d) - f x₀ = σ * t₀ := (div_mul_cancel₀ _ ht₀.ne').symm
    change ψ (x₀ + t₀ • d) ≤ β at hmem; dsimp only [ψ, β] at hmem; linarith [mul_pos hσ_pos ht₀]
  have hL_conv : Convex ℝ L :=
    (show L = sublevelSet (fun z ↦ (f z : EReal) + ((inner ℝ v z : ℝ) : EReal)) β by
      ext; simp [L, ψ, ← EReal.coe_add]) ▸ (isRobustlyQuasiconvex_iff.mp hrob) v hv_ball β
  have hL_cl : IsClosed L :=
    (hf_lsc.add (innerSL ℝ v).continuous.lowerSemicontinuous).isClosed_preimage β
  obtain ⟨p, c, hp_lt, hc_lt⟩ := geometric_hahn_banach_closed_point hL_conv hL_cl hz₁_not_L
  have hpd_pos : 0 < p d := (mul_pos_iff_of_pos_left ht₀).mp (by
    have hx₀_L : x₀ ∈ L := by change ψ x₀ ≤ ψ x₀ + σ * t₀ / 4; linarith [mul_pos hσ_pos ht₀]
    linarith [hp_lt x₀ hx₀_L, show c < p x₀ + t₀ * p d by simpa [map_add, map_smul] using hc_lt])
  refine not_le_of_gt (lt_of_lt_of_le (EReal.coe_pos.mpr (mul_pos hγ_pos hd_pos)) ?_)
    (mem_horizonKernel_iff.mp hd_kern)
  rw [asymptoticFunction_apply]; refine le_sInf fun _ ⟨t, dSeq, ht_pos, ht, hd, hlim⟩ ↦ hlim ▸ ?_
  have hev : ∀ᶠ k in atTop, ((β / t k + (γ / ‖d‖) * inner ℝ d (dSeq k) : ℝ) : EReal) ≤
      ((f (t k • dSeq k) : EReal) / (t k : EReal)) := by
    filter_upwards [((p.continuous.tendsto d).comp hd).eventually
        (Ici_mem_nhds (half_lt_self hpd_pos)),
      ht.eventually (eventually_ge_atTop (2 * (|c| + 1) / p d))] with k hpk htk
    have hc_pt : c < p (t k • dSeq k) := by
      dsimp only [Function.comp_apply] at hpk; rw [map_smul, smul_eq_mul]
      linarith [mul_le_mul htk hpk (half_pos hpd_pos).le (ht_pos k).le, le_abs_self c,
        show 2 * (|c| + 1) / p d * (p d / 2) = |c| + 1 by field_simp [hpd_pos.ne']]
    have hnotL : β < ψ (t k • dSeq k) := not_le.mp fun hm ↦ not_lt_of_ge (hp_lt _ hm).le hc_pt
    have hinner_v : inner ℝ v (t k • dSeq k) = -t k * ((γ / ‖d‖) * inner ℝ d (dSeq k)) := by
      dsimp only [v]; rw [real_inner_smul_right, inner_neg_left, real_inner_smul_left]; ring
    have hprod : (β / t k + γ / ‖d‖ * inner ℝ d (dSeq k)) * t k =
        β + t k * (γ / ‖d‖ * inner ℝ d (dSeq k)) := by field_simp [(ht_pos k).ne']
    dsimp only [ψ] at hnotL; rw [← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ (ht_pos k)]
    linarith
  exact (EReal.tendsto_coe.mpr <| by
    rw [← show (γ / ‖d‖) * inner ℝ d d = γ * ‖d‖ by
      rw [real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']]
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp ht).const_mul β).add
      (((innerSL ℝ d).continuous.tendsto d |>.comp hd).const_mul (γ / ‖d‖))).liminf_eq.symm.le.trans
    (liminf_le_liminf hev)

end RobustQuasiconvexity

/-! ### Separating witnesses on $\mathbb{R}$ via $x \mapsto \sqrt{|x|}$ -/

section SqrtAbsWitness

/-- The function $x \mapsto \sqrt{\lvert x \rvert}$ is quasiconvex on $\mathbb{R}$. -/
theorem quasiconvexOn_sqrt_abs : QuasiconvexOn ℝ Set.univ (fun x : ℝ ↦ Real.sqrt |x|) := by
  rw [quasiconvexOn_iff_le_max]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have habs : |a * x + b * y| ≤ max |x| |y| := (abs_add_le (a * x) (b * y)).trans <| by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab] using add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left |x| |y|) ha)
      (mul_le_mul_of_nonneg_left (le_max_right |x| |y|) hb)
  rw [smul_eq_mul, smul_eq_mul]; refine (Real.sqrt_le_sqrt habs).trans ?_
  rcases le_total |x| |y| with h | h <;> simp [h, Real.sqrt_le_sqrt h]

/-- The function $x \mapsto \sqrt{\lvert x \rvert}$ is not convex on $\mathbb{R}$. -/
theorem not_convexOn_sqrt_abs : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.sqrt |x|) := fun hconv ↦ by
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, abs_zero, Real.sqrt_zero, abs_one,
    Real.sqrt_one] at hmid
  have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
    mul_self_le_mul_self (Real.sqrt_nonneg _)
      (by simpa [abs_of_pos (by positivity : 0 < (1 / 2 : ℝ))] using hmid)
  rw [Real.mul_self_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- The global minimizer set of $x \mapsto \sqrt{\lvert x \rvert}$ on $\mathbb{R}$ is `{0}`. -/
theorem setOf_isMinOn_sqrt_abs :
    {x : ℝ | IsMinOn (fun z : ℝ ↦ Real.sqrt |z|) Set.univ x} = {0} := by
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun hmin ↦ by simpa using hmin (mem_univ (0 : ℝ)), fun h ↦ h ▸ fun _ _ ↦ by simp⟩

/-- $\varphi_\infty(d) = 0$ identically for $x \mapsto \sqrt{\lvert x \rvert}$ on $\mathbb{R}$. -/
theorem asymptoticFunction_sqrt_abs (d : ℝ) :
    asymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) d = 0 := by
  refine le_antisymm ?_
    (asymptoticFunction_nonneg (fun _ ↦ EReal.coe_nonneg.mpr (Real.sqrt_nonneg _)) d)
  refine (asymptoticFunction_le_liminf _ ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    tendsto_const_nhds).trans ?_
  have hterm (k : ℕ) : (Real.sqrt |(((k : ℝ) + 1) ^ 2) • d| : EReal) /
      ((((k : ℝ) + 1) ^ 2 : ℝ) : EReal) = ((Real.sqrt |d| * ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [smul_eq_mul, abs_mul, abs_of_pos (sq_pos_of_pos hk),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le, ← EReal.coe_div]
    congr 1; field_simp [hk.ne']
  exact (Filter.liminf_congr (Filter.Eventually.of_forall hterm)).trans_le (EReal.tendsto_coe.mpr
    (by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (Real.sqrt |d|))).liminf_eq.le

/-- The horizon kernel of $x \mapsto \sqrt{\lvert x \rvert}$ is all of $\mathbb{R}$. -/
theorem horizonKernel_sqrt_abs :
    horizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) = Set.univ := by
  ext d; simp [asymptoticFunction_sqrt_abs]

/-- For `d ≠ 0`, `qAsymptoticFunction (x ↦ √|x|) d = ⊤`. -/
theorem qAsymptoticFunction_sqrt_abs_of_ne_zero {d : ℝ} (hd : d ≠ 0) :
    qAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) d = ⊤ := by
  have hcoe (M : ℝ) : (M : EReal) <
      qAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) d := by
    rw [qAsymptoticFunction_coe]
    let B := max (M + 1) 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hd_pos : 0 < |d| := abs_pos.mpr hd
    let t₀ := |d| / B ^ 2; have ht₀ : 0 < t₀ := div_pos hd_pos (sq_pos_of_pos hB)
    refine lt_of_lt_of_le ?_ (le_iSup₂ (0 : ℝ) ⟨t₀, ht₀⟩)
    rw [EReal.coe_lt_coe_iff, zero_add, abs_zero, Real.sqrt_zero, sub_zero, smul_eq_mul, abs_mul,
      abs_of_pos ht₀, show t₀ * |d| = (|d| / B) ^ 2 by dsimp only [t₀]; field_simp [hB.ne'],
      Real.sqrt_sq (div_nonneg hd_pos.le hB.le),
      show (|d| / B) / t₀ = B by dsimp only [t₀]; field_simp [hd_pos.ne', hB.ne']]
    exact lt_of_lt_of_le (lt_add_one M) (le_max_left _ 1)
  rw [eq_top_iff]; refine le_of_forall_lt fun z hz ↦ ?_
  induction z with
  | bot => exact (hcoe 0).trans_le' bot_le | coe M => exact hcoe M
  | top => exact absurd hz (lt_irrefl _)

/-- The $q$-horizon kernel of $x \mapsto \sqrt{\lvert x \rvert}$ equals `{0}`. -/
theorem qHorizonKernel_sqrt_abs :
    qHorizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) = {0} := by
  ext d; simp only [mem_qHorizonKernel_iff, mem_singleton_iff]
  by_cases hd : d = 0
  · subst hd; exact ⟨fun _ ↦ rfl, fun _ ↦ zero_mem_qHorizonKernel _⟩
  · simp [hd, qAsymptoticFunction_sqrt_abs_of_ne_zero hd]

/-- For every $\alpha > 0$, $x \mapsto \sqrt{\lvert x \rvert}$ is not $\alpha$-robustly QC. -/
theorem not_isRobustlyQuasiconvex_sqrt_abs {α : ℝ} (hα : 0 < α) :
    ¬ IsRobustlyQuasiconvex α (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) := fun hrob ↦ by
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ Real.sqrt |x|) :=
    (Real.continuous_sqrt.comp continuous_abs).lowerSemicontinuous
  have heq := qHorizonKernel_coe_eq_horizonKernel_of_isRobustlyQuasiconvex hα hlsc hrob
  rw [qHorizonKernel_sqrt_abs, horizonKernel_sqrt_abs] at heq
  exact one_ne_zero (mem_singleton_iff.mp (heq.symm ▸ mem_univ (1 : ℝ)))

end SqrtAbsWitness

end VariationalAnalysis
