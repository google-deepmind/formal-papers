/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Zorn

/-!
# Maximal Monotone Extensions and Tseng's Armijo–Goldstein Splitting

This module develops monotone-operator extension and continuity results together with Tseng's
modified forward–backward (forward–backward–forward) splitting algorithm using Armijo–Goldstein
backtracking line search, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Maximal monotone extensions and continuity**: Zorn's-lemma extension of any set-monotone
  operator on a real inner product space to a maximally monotone operator, maximal monotonicity of
  hemicontinuous single-valued monotone operators, maximal monotonicity of a continuous monotone
  operator on a closed convex set plus its normal cone, and local boundedness and automatic
  continuity of single-valued maximally monotone operators in finite dimensions.
* **Tseng's FBF algorithm with Armijo–Goldstein backtracking**: the Armijo–Goldstein backtracking
  stepsize predicate and exponent, finite termination at every point, the Hilbert-space one-step
  Fejér-type descent inequality, and full iterate convergence to a zero of $B + \partial f$ on
  finite-dimensional real inner product spaces.
* **Non-vacuity and sharpness witnesses**: convergence of Armijo–Goldstein FBF on the
  non-cocoercive planar quarter-turn rotation and non-uniqueness of maximal monotone extensions
  from a proper closed interval.

## Main definitions

* `MonotoneOperator.restrictOp`: domain restriction of a single-valued operator to a subset `C`.
* `MonotoneOperator.IsTsengArmijoCond`: Armijo–Goldstein backtracking acceptance condition.
* `MonotoneOperator.tsengArmijoExp`: minimal accepted backtracking exponent (defaulting to `0`).
* `MonotoneOperator.tsengArmijoStepsize`: Armijo–Goldstein backtracking stepsize $\sigma \beta^i$.
* `MonotoneOperator.IsTsengFBFSeq`: Tseng's forward–backward–forward sequence predicate.

## Main results

* `MonotoneOperator.exists_isMaximalMonotone_extension`,
  `MonotoneOperator.isMaximalMonotone_ofFun_of_hemicontinuous`,
  `MonotoneOperator.opAdd_extension_convexNormalCone_eq`,
  `MonotoneOperator.isMaximalMonotone_opAdd_restrictOp_convexNormalCone`.
* `MonotoneOperator.locallyBounded_of_isMonotoneOperator`,
  `MonotoneOperator.continuous_of_isMaximalMonotone_ofFun`.
* `MonotoneOperator.exists_tsengArmijoCond`, `MonotoneOperator.tsengFBF_one_step_norm_sq_le`,
  `MonotoneOperator.tendsto_of_isTsengFBFSeq_armijo`,
  `MonotoneOperator.tendsto_of_isTsengFBFSeq_armijo_of_isMaximalMonotone`.
* `MonotoneOperator.exists_nontrivial_tsengFBF_armijo_witness`,
  `MonotoneOperator.exists_two_maximalMonotone_extensions_unitInterval`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017, ISBN 978-3-319-48310-8,
  doi:10.1007/978-3-319-48311-5.
* P. Tseng, *A modified forward-backward splitting method for maximal monotone mappings*,
  SIAM Journal on Control and Optimization **38** (2000), no. 2, 431–446,
  doi:10.1137/s0363012998338806.
* G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*, Duke Mathematical Journal
  **29** (1962), no. 3, 341–346, doi:10.1215/s0012-7094-62-02933-2.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer-Verlag, New York, 2004, doi:10.1007/b97544.
* E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, Cambridge University Press, 2022, doi:10.1017/9781009160865.
* Younes Belkouchi, Jean-Christophe Pesquet, Audrey Repetti, Hugues Talbot, *Learning truly
  monotone operators with applications to nonlinear inverse problems*, arXiv:2404.00390 (2024)
  (source licensed under CC BY 4.0).

## Tags

monotone operator, maximal monotone, Zorn extension, Tseng splitting, Armijo backtracking
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Maximal Monotone Extensions, Restrictions, and Continuity -/

section MaximalMonotoneExtensions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Zorn's maximal monotone extension theorem** (Bauschke–Combettes, Thm. 20.21): every
set-monotone operator $A : H \to \mathcal{P}(H)$ on a real inner product space admits a maximally
monotone extension $\widetilde{A}$ with $\mathrm{gra}(A) \subseteq \mathrm{gra}(\widetilde{A})$.
-/
theorem exists_isMaximalMonotone_extension {A : H → Set H} (hA : IsSetMonotone A) :
    ∃ A' : H → Set H, IsMaximalMonotone A' ∧ graph A ⊆ graph A' := by
  let S : Set (Set (H × H)) :=
    {G | ∀ ⦃p q : H × H⦄, p ∈ G → q ∈ G → 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ}
  have hA_mem : graph A ∈ S := fun p q hp hq ↦ hA hp hq
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → (⋃₀ c) ∈ S := by
    intro c hcS hch p q hp hq
    obtain ⟨G₁, hG₁c, hpG₁⟩ := mem_sUnion.mp hp
    obtain ⟨G₂, hG₂c, hqG₂⟩ := mem_sUnion.mp hq
    rcases hch.total hG₁c hG₂c with h12 | h21
    · exact hcS hG₂c (h12 hpG₁) hqG₂
    · exact hcS hG₁c hpG₁ (h21 hqG₂)
  obtain ⟨M, hAM, hmax⟩ := zorn_subset_nonempty S
    (fun c hcS hch _ ↦ ⟨⋃₀ c, hchain c hcS hch, fun G hGc ↦ subset_sUnion_of_mem hGc⟩)
    (graph A) hA_mem
  have hM_mem : M ∈ S := hmax.prop
  let A' : H → Set H := fun x ↦ {u | (x, u) ∈ M}
  refine ⟨A', ⟨fun x y u v hu hv ↦ hM_mem hu hv, fun x u hrel ↦ ?_⟩, hAM⟩
  have hins_mem : insert (x, u) M ∈ S := by
    intro p q hp hq
    rcases mem_insert_iff.mp hp with rfl | hpM <;> rcases mem_insert_iff.mp hq with rfl | hqM
    · simp
    · exact hrel hqM
    · rw [show p.1 - x = -(x - p.1) by abel, show p.2 - u = -(u - p.2) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
      exact hrel hpM
    · exact hM_mem hpM hqM
  have heq : M = insert (x, u) M := hmax.eq_of_subset hins_mem (subset_insert (x, u) M)
  change (x, u) ∈ M
  rw [heq]
  exact mem_insert (x, u) M

/-- Every single-valued monotone operator $B : H \to H$ that is ray-continuous along every direction
(hemicontinuous) is maximally monotone. -/
theorem isMaximalMonotone_ofFun_of_hemicontinuous {B : H → H}
    (hB_mono : IsMonotoneOperator B)
    (hB_hemi : ∀ x z : H, Tendsto (fun t : ℝ ↦ B (x - t • z)) (𝓝[>] (0 : ℝ)) (𝓝 (B x))) :
    IsMaximalMonotone (ofFun B) := by
  refine ⟨isSetMonotone_ofFun_iff.mpr hB_mono, fun x u h ↦ ?_⟩
  have hall : ∀ z : H, 0 ≤ ⟪z, u - B x⟫_ℝ := fun z ↦ by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪z, u - B (x - t • z)⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hty := h (y := x - t • z) (v := B (x - t • z)) rfl
      rw [show x - (x - t • z) = t • z by abel, real_inner_smul_left] at hty
      exact nonneg_of_mul_nonneg_right hty ht
    exact ge_of_tendsto (tendsto_const_nhds.inner (tendsto_const_nhds.sub (hB_hemi x z))) hpos
  have hneg := hall (-(u - B x))
  rw [inner_neg_left, real_inner_self_eq_norm_sq, neg_nonneg] at hneg
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - B x)]))

/-- Restriction of a single-valued operator $B : \alpha \to \beta$ to a domain subset $C$,
yielding $\{B(x)\}$ for $x \in C$ and $\varnothing$ for $x \notin C$. -/
@[expose] def restrictOp {α β : Type*} (C : Set α) (B : α → β) (x : α) : Set β :=
  {u | x ∈ C ∧ u = B x}

/-- Definitional unfolding of `MonotoneOperator.restrictOp`. -/
theorem restrictOp_def {α β : Type*} (C : Set α) (B : α → β) (x : α) :
    restrictOp C B x = {u | x ∈ C ∧ u = B x} := rfl

/-- Membership characterization for `MonotoneOperator.restrictOp`. -/
@[simp, grind =]
theorem mem_restrictOp_iff {α β : Type*} {C : Set α} {B : α → β} {x : α} {u : β} :
    u ∈ restrictOp C B x ↔ x ∈ C ∧ u = B x := Iff.rfl

/-- The effective domain of `restrictOp C B` is `C`. -/
@[simp]
theorem effectiveDomain_restrictOp {α β : Type*} (C : Set α) (B : α → β) :
    effectiveDomain (restrictOp C B) = C := by
  ext x
  rw [mem_effectiveDomain_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨B x, hx, rfl⟩⟩

/-- `restrictOp C B` is set-monotone if and only if `B` is monotone on `C`. -/
theorem isSetMonotone_restrictOp_iff {C : Set H} {B : H → H} :
    IsSetMonotone (restrictOp C B) ↔ GameTheory.IsMonotoneOperatorOn C B := by
  simp only [isSetMonotone_iff, mem_restrictOp_iff, GameTheory.isMonotoneOperatorOn_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x y u v ⟨hx, hu⟩ ⟨hy, hv⟩ ↦ ?_⟩
  · rw [real_inner_comm]
    exact h ⟨hx, rfl⟩ ⟨hy, rfl⟩
  · subst hu; subst hv
    rw [real_inner_comm]
    exact h x hx y hy

/-- Pointwise addition of `restrictOp C B` and `VariationalAnalysis.convexNormalCone C` agrees with
adding `ofFun B` and `VariationalAnalysis.convexNormalCone C`. -/
theorem opAdd_restrictOp_convexNormalCone_eq (C : Set H) (B : H → H) :
    opAdd (restrictOp C B) (VariationalAnalysis.convexNormalCone C) =
      opAdd (ofFun B) (VariationalAnalysis.convexNormalCone C) := by
  funext x; ext w
  simp only [mem_opAdd_iff, mem_restrictOp_iff, mem_ofFun_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  exact ⟨fun ⟨u, ⟨_, hu⟩, v, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩,
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, ⟨hv.1, hu⟩, v, hv, h⟩⟩

/-- Segment-limit helper for Minty-style normal-cone characterizations on a convex set `C`. -/
private lemma inner_sub_le_zero_of_convex_continuousOn {C : Set H} (hC_conv : Convex ℝ C)
    {B : H → H} (hB_cont : ContinuousOn B C) {x y w : H} (hxC : x ∈ C) (hyC : y ∈ C)
    (hmono : ∀ z ∈ C, 0 ≤ ⟪x - z, w - B z⟫_ℝ) :
    ⟪w - B x, y - x⟫_ℝ ≤ 0 := by
  let z : ℝ → H := fun t ↦ (1 - t) • x + t • y
  have hz_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t ∈ C := fun t ht ↦
    hC_conv hxC hyC (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hz_lim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h0 : Tendsto z (𝓝 (0 : ℝ)) (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • y)) :=
      ((tendsto_const_nhds.sub (continuous_id.tendsto (0 : ℝ))).smul_const x).add
        ((continuous_id.tendsto (0 : ℝ)).smul_const y)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using h0.mono_left nhdsWithin_le_nhds
  have hz_within : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[C] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hz_lim, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hz_mem t ht
  have hBz_lim : Tendsto (fun t ↦ B (z t)) (𝓝[>] (0 : ℝ)) (𝓝 (B x)) :=
    (hB_cont x hxC).tendsto.comp hz_within
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ⟪w - B (z t), y - x⟫_ℝ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hm := hmono (z t) (hz_mem t ht)
    have hsub : x - z t = -(t • (y - x)) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsub, inner_neg_left, real_inner_smul_left, neg_nonneg, real_inner_comm] at hm
    exact nonpos_of_mul_nonpos_right hm ht.1
  exact le_of_tendsto ((tendsto_const_nhds.sub hBz_lim).inner tendsto_const_nhds) hnonpos

/-- For a continuous monotone operator $B$ on a convex set $C$, every monotone extension
$\widetilde{B}$ of `restrictOp C B` satisfies
$\widetilde{B}(x) + N_C(x) = \{B(x)\} + N_C(x)$ at every point $x \in H$. -/
theorem opAdd_extension_convexNormalCone_eq {C : Set H} (hC_conv : Convex ℝ C) {B : H → H}
    (hB_cont : ContinuousOn B C) {B' : H → Set H} (hB'_mono : IsSetMonotone B')
    (hext : graph (restrictOp C B) ⊆ graph B') :
    opAdd B' (VariationalAnalysis.convexNormalCone C) =
      opAdd (restrictOp C B) (VariationalAnalysis.convexNormalCone C) := by
  funext x; ext w
  simp only [mem_opAdd_iff, mem_restrictOp_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hxC, hv⟩, rfl⟩
    refine ⟨B x, ⟨hxC, rfl⟩, (u - B x) + v, ⟨hxC, fun y hyC ↦ ?_⟩, by abel⟩
    rw [inner_add_left]
    have hdiff : ⟪u - B x, y - x⟫_ℝ ≤ 0 :=
      inner_sub_le_zero_of_convex_continuousOn hC_conv hB_cont hxC hyC fun z hzC ↦
        hB'_mono hu (hext (a := (z, B z)) ⟨hzC, rfl⟩)
    exact add_nonpos hdiff (hv y hyC)
  · rintro ⟨_, ⟨hxC, rfl⟩, v, ⟨_, hv⟩, rfl⟩
    exact ⟨B x, hext (a := (x, B x)) ⟨hxC, rfl⟩, v, ⟨hxC, hv⟩, rfl⟩

/-- **Maximal monotonicity of a continuous monotone operator plus a normal cone**: if
$C \subseteq H$ is a nonempty closed convex subset of a real Hilbert space $H$ and $B : H \to H$ is
monotone and continuous on $C$, then
`opAdd (restrictOp C B) (VariationalAnalysis.convexNormalCone C)` is maximally monotone. -/
theorem isMaximalMonotone_opAdd_restrictOp_convexNormalCone [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hB_mono : GameTheory.IsMonotoneOperatorOn C B) (hB_cont : ContinuousOn B C) :
    IsMaximalMonotone (opAdd (restrictOp C B) (VariationalAnalysis.convexNormalCone C)) := by
  refine ⟨isSetMonotone_opAdd (isSetMonotone_restrictOp_iff.mpr hB_mono)
    (isSetMonotone_convexNormalCone C), fun x w hrel ↦ ?_⟩
  -- Step 1: Force `x ∈ C` by testing against `p = P_C(x)` along the normal ray `x - p`.
  have hxC : x ∈ C := by
    by_contra hxnot
    let p : H := Metric.nearestPointProj C x
    have hp_cone := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hC_ne hC_closed hC_conv x
    have hpC : p ∈ C := hp_cone.1
    have hxp_ne : x - p ≠ 0 := sub_ne_zero.mpr fun heq ↦ hxnot (heq ▸ hpC)
    have hnorm_pos : 0 < ‖x - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxp_ne)
    let t : ℝ := max 1 ((⟪x - p, w - B p⟫_ℝ + 1) / ‖x - p‖ ^ 2)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmem : B p + t • (x - p) ∈
        opAdd (restrictOp C B) (VariationalAnalysis.convexNormalCone C) p :=
      ⟨B p, mem_restrictOp_iff.mpr ⟨hpC, rfl⟩, t • (x - p),
        VariationalAnalysis.smul_mem_convexNormalCone ht_pos.le hp_cone, rfl⟩
    have hm := hrel hmem
    rw [show w - (B p + t • (x - p)) = (w - B p) - t • (x - p) by abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hm
    have hmul : ⟪x - p, w - B p⟫_ℝ + 1 ≤ t * ‖x - p‖ ^ 2 :=
      (div_le_iff₀ hnorm_pos).mp (le_max_right _ _)
    linarith
  -- Step 2: Show `w - B x ∈ N_C(x)` via the convex-segment limit inside `C`.
  refine ⟨B x, mem_restrictOp_iff.mpr ⟨hxC, rfl⟩, w - B x, ⟨hxC, fun y hyC ↦ ?_⟩, by abel⟩
  exact inner_sub_le_zero_of_convex_continuousOn hC_conv hB_cont hxC hyC fun z hzC ↦
    hrel ⟨B z, mem_restrictOp_iff.mpr ⟨hzC, rfl⟩, 0,
      VariationalAnalysis.zero_mem_convexNormalCone hzC, add_zero _⟩

/-- One-sided coordinate inner-product bound for a full-domain monotone operator against any unit
perturbation `e` of `x₀`. -/
private lemma inner_unit_le_of_isMonotoneOperator {B : H → H} (hB : IsMonotoneOperator B)
    {x₀ x e : H} {r M : ℝ} (hr1 : r ≤ 1) (hx : ‖x - x₀‖ ≤ r) (he : ‖e‖ = 1)
    (hBe : ‖B (x₀ + e)‖ ≤ M) :
    ⟪e, B x⟫_ℝ ≤ r * ‖B x‖ + 2 * M := by
  have hm := (isMonotoneOperator_iff.mp hB) (x₀ + e) x
  rw [real_inner_comm, show (x₀ + e) - x = (x₀ - x) + e by abel,
    inner_add_left, inner_sub_right, inner_sub_right] at hm
  have hcs1 : -⟪x₀ - x, B x⟫_ℝ ≤ r * ‖B x‖ := by
    have h0 : -⟪x₀ - x, B x⟫_ℝ ≤ ‖x - x₀‖ * ‖B x‖ := by
      rw [← inner_neg_left, neg_sub]
      exact real_inner_le_norm _ _
    exact h0.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have htri : ‖(x₀ - x) + e‖ ≤ 2 := by
    have hdx : ‖x₀ - x‖ ≤ 1 := by rw [norm_sub_rev]; exact hx.trans hr1
    calc ‖(x₀ - x) + e‖ ≤ ‖x₀ - x‖ + ‖e‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [he]; linarith
      _ = 2 := by norm_num
  have h2 : ⟪(x₀ - x) + e, B (x₀ + e)⟫_ℝ ≤ 2 * M :=
    (real_inner_le_norm _ _).trans (mul_le_mul htri hBe (norm_nonneg _) (by positivity))
  have hrew : ⟪(x₀ - x) + e, B (x₀ + e)⟫_ℝ =
      ⟪x₀ - x, B (x₀ + e)⟫_ℝ + ⟪e, B (x₀ + e)⟫_ℝ := inner_add_left _ _ _
  linarith

/-- **Local boundedness of full-domain monotone operators in finite dimensions** (Rockafellar):
every single-valued monotone operator $B : H \to H$ on a finite-dimensional real inner product
space is locally bounded at every point. -/
theorem locallyBounded_of_isMonotoneOperator [FiniteDimensional ℝ H] {B : H → H}
    (hB : IsMonotoneOperator B) (x₀ : H) :
    ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ x ∈ Metric.closedBall x₀ r, ‖B x‖ ≤ M := by
  let d : ℕ := Module.finrank ℝ H
  by_cases hd : d = 0
  · have hsub : Subsingleton H := Module.finrank_zero_iff.mp hd
    refine ⟨1, zero_lt_one, ‖B x₀‖, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x x₀]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    let b : OrthonormalBasis (Fin d) ℝ H := stdOrthonormalBasis ℝ H
    let M : ℝ := ∑ i : Fin d, (‖B (x₀ + b i)‖ + ‖B (x₀ - b i)‖)
    refine ⟨1 / (2 * (d : ℝ)), by positivity, 4 * (d : ℝ) * M, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hhalf_le : 1 / (2 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
      linarith
    -- Step 1: Bound every orthonormal coordinate `|⟪b i, B x⟫|` via `x₀ ± b i`.
    have hcoord_bound : ∀ i : Fin d, |⟪b i, B x⟫_ℝ| ≤ (1 / (2 * (d : ℝ))) * ‖B x‖ + 2 * M := by
      intro i
      have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
      have hsum_ge : ‖B (x₀ + b i)‖ + ‖B (x₀ - b i)‖ ≤ M :=
        Finset.single_le_sum (f := fun j : Fin d ↦ ‖B (x₀ + b j)‖ + ‖B (x₀ - b j)‖)
          (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
      have hpos_i : ‖B (x₀ + b i)‖ ≤ M :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans hsum_ge
      have hneg_i : ‖B (x₀ + -(b i))‖ ≤ M := by
        simpa only [← sub_eq_add_neg] using (le_add_of_nonneg_left (norm_nonneg _)).trans hsum_ge
      rw [abs_le]
      refine ⟨?_, inner_unit_le_of_isMonotoneOperator hB hhalf_le hx hbi_norm hpos_i⟩
      have hneg := inner_unit_le_of_isMonotoneOperator hB hhalf_le hx
        (by rw [norm_neg, hbi_norm]) hneg_i
      rw [inner_neg_left] at hneg
      linarith
    -- Step 2: Sum coordinate bounds against the $\ell^1$–$\ell^2$ inequality for `‖B x‖`.
    have hnorm_le_sum : ‖B x‖ ≤ ∑ i : Fin d, |⟪b i, B x⟫_ℝ| := by
      have hsq : ‖B x‖ ^ 2 ≤ (∑ i : Fin d, |⟪b i, B x⟫_ℝ|) ^ 2 := by
        have hparseval : ∑ i : Fin d, ‖⟪b i, B x⟫_ℝ‖ ^ 2 = ‖B x‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (B x)
        rw [← hparseval]
        simpa only [Real.norm_eq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun i : Fin d ↦ |⟪b i, B x⟫_ℝ|) (fun _ _ ↦ abs_nonneg _)
      have hsum_nn : 0 ≤ ∑ i : Fin d, |⟪b i, B x⟫_ℝ| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [norm_nonneg (B x)]
    have hsum_le : ∑ i : Fin d, |⟪b i, B x⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖B x‖ + 2 * (d : ℝ) * M := by
      calc ∑ i : Fin d, |⟪b i, B x⟫_ℝ|
          ≤ ∑ _i : Fin d, ((1 / (2 * (d : ℝ))) * ‖B x‖ + 2 * M) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_bound i
        _ = (d : ℝ) * ((1 / (2 * (d : ℝ))) * ‖B x‖ + 2 * M) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (1 / 2 : ℝ) * ‖B x‖ + 2 * (d : ℝ) * M := by field_simp [hd_rpos.ne']
    linarith

/-- **Automatic continuity of single-valued maximally monotone operators in finite dimensions**
(Bauschke–Combettes, Cor. 20.28): every single-valued operator $B : H \to H$ on a
finite-dimensional real inner product space such that `ofFun B` is maximally monotone is
continuous. -/
theorem continuous_of_isMaximalMonotone_ofFun [FiniteDimensional ℝ H] {B : H → H}
    (hB : IsMaximalMonotone (ofFun B)) : Continuous B := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfail⟩ := hnot
  obtain ⟨r, hr, M, hM⟩ :=
    locallyBounded_of_isMonotoneOperator (isSetMonotone_ofFun_iff.mp hB.isSetMonotone) x₀
  have hex : ∀ k : ℕ, ∃ x : H, dist x x₀ < min r (1 / ((k : ℝ) + 1)) ∧ ε ≤ dist (B x) (B x₀) :=
    fun k ↦ hfail (min r (1 / ((k : ℝ) + 1))) (lt_min hr (by positivity))
  choose x hx_dist hx_eps using hex
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    calc dist (x k) x₀ < min r (1 / ((k : ℝ) + 1)) := hx_dist k
      _ ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
      _ < δ := hN
  have hBx_mem : ∀ k : ℕ, B (x k) ∈ Metric.closedBall (0 : H) M := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM (x k) (Metric.mem_closedBall.mpr ((hx_dist k).le.trans (min_le_left _ _)))
  have hcomp : IsCompact (Metric.closedBall (0 : H) M) := isCompact_closedBall 0 M
  obtain ⟨u, _, φ, hφ_mono, hu_lim⟩ := hcomp.tendsto_subseq hBx_mem
  have hxφ_lim : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hx_tendsto.comp hφ_mono.tendsto_atTop
  have hu_mem : u ∈ ofFun B x₀ := by
    refine hB.mem_of_monotone fun y v hv ↦ ?_
    rw [mem_ofFun_iff] at hv; subst hv
    have hnonneg : ∀ m : ℕ, 0 ≤ ⟪x (φ m) - y, B (x (φ m)) - B y⟫_ℝ := fun m ↦
      hB.isSetMonotone (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    exact ge_of_tendsto' ((hxφ_lim.sub tendsto_const_nhds).inner
      (hu_lim.sub tendsto_const_nhds)) hnonneg
  rw [mem_ofFun_iff] at hu_mem
  have hdist_lim : Tendsto (fun m ↦ dist (B (x (φ m))) (B x₀)) atTop (𝓝 (dist u (B x₀))) :=
    hu_lim.dist tendsto_const_nhds
  rw [hu_mem, dist_self] at hdist_lim
  have hge : ε ≤ 0 := ge_of_tendsto' hdist_lim fun m ↦ hx_eps (φ m)
  linarith

end MaximalMonotoneExtensions

/-! ### Tseng's FBF Algorithm with Armijo–Goldstein Backtracking -/

section TsengArmijoDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Armijo–Goldstein backtracking acceptance condition at exponent $i \in \mathbb{N}$ for
Tseng's forward–backward–forward method with parameters $\sigma > 0$, $\beta, \theta \in (0, 1)$.
-/
@[expose] def IsTsengArmijoCond (f : H → EReal) (B : H → H) (σ β θ : ℝ) (x : H) (i : ℕ) : Prop :=
  let γ : ℝ := σ * β ^ i
  let z : H := VariationalAnalysis.proximalOp f (Real.toNNReal γ) (x - γ • B x)
  γ * ‖B z - B x‖ ≤ θ * ‖z - x‖

/-- Definitional unfolding of `MonotoneOperator.IsTsengArmijoCond`. -/
theorem isTsengArmijoCond_def (f : H → EReal) (B : H → H) (σ β θ : ℝ) (x : H) (i : ℕ) :
    IsTsengArmijoCond f B σ β θ x i =
      ((σ * β ^ i) *
        ‖B (VariationalAnalysis.proximalOp f (Real.toNNReal (σ * β ^ i))
          (x - (σ * β ^ i) • B x)) - B x‖ ≤
        θ * ‖VariationalAnalysis.proximalOp f (Real.toNNReal (σ * β ^ i))
          (x - (σ * β ^ i) • B x) - x‖) := rfl

/-- Characterization of `MonotoneOperator.IsTsengArmijoCond`. -/
@[simp, grind =]
theorem isTsengArmijoCond_iff {f : H → EReal} {B : H → H} {σ β θ : ℝ} {x : H} {i : ℕ} :
    IsTsengArmijoCond f B σ β θ x i ↔
      (σ * β ^ i) *
        ‖B (VariationalAnalysis.proximalOp f (Real.toNNReal (σ * β ^ i))
          (x - (σ * β ^ i) • B x)) - B x‖ ≤
        θ * ‖VariationalAnalysis.proximalOp f (Real.toNNReal (σ * β ^ i))
          (x - (σ * β ^ i) • B x) - x‖ := Iff.rfl

/-- Least backtracking exponent $i \in \mathbb{N}$ satisfying `IsTsengArmijoCond` (defaulting to
`0` if no exponent satisfies the condition). -/
@[expose] noncomputable def tsengArmijoExp (f : H → EReal) (B : H → H) (σ β θ : ℝ) (x : H) : ℕ := by
  classical exact if h : ∃ i : ℕ, IsTsengArmijoCond f B σ β θ x i then Nat.find h else 0

/-- Definitional unfolding of `MonotoneOperator.tsengArmijoExp`. -/
theorem tsengArmijoExp_def (f : H → EReal) (B : H → H) (σ β θ : ℝ) (x : H) :
    tsengArmijoExp f B σ β θ x = by
      classical
      exact if h : ∃ i : ℕ, IsTsengArmijoCond f B σ β θ x i then Nat.find h else 0 := rfl

/-- Totalized-value guard: when no exponent satisfies `IsTsengArmijoCond`, `tsengArmijoExp`
returns `0`. -/
theorem tsengArmijoExp_eq_zero_of_not_exists {f : H → EReal} {B : H → H} {σ β θ : ℝ} {x : H}
    (h : ¬ ∃ i : ℕ, IsTsengArmijoCond f B σ β θ x i) :
    tsengArmijoExp f B σ β θ x = 0 := by
  classical
  simp only [tsengArmijoExp_def, h, ↓reduceDIte]

/-- Acceptance specification for `MonotoneOperator.tsengArmijoExp`. -/
theorem tsengArmijoExp_spec {f : H → EReal} {B : H → H} {σ β θ : ℝ} {x : H}
    (h : ∃ i : ℕ, IsTsengArmijoCond f B σ β θ x i) :
    IsTsengArmijoCond f B σ β θ x (tsengArmijoExp f B σ β θ x) := by
  classical
  simp only [tsengArmijoExp_def, h, ↓reduceDIte]
  exact Nat.find_spec h

/-- Minimality of `MonotoneOperator.tsengArmijoExp`: every strictly smaller exponent violates
the Armijo–Goldstein inequality. -/
theorem tsengArmijoExp_min {f : H → EReal} {B : H → H} {σ β θ : ℝ} {x : H} {j : ℕ}
    (hj : j < tsengArmijoExp f B σ β θ x) : ¬ IsTsengArmijoCond f B σ β θ x j := by
  classical
  by_cases h : ∃ i : ℕ, IsTsengArmijoCond f B σ β θ x i
  · simp only [tsengArmijoExp_def, h, ↓reduceDIte] at hj
    exact Nat.find_min h hj
  · simp only [tsengArmijoExp_def, h, ↓reduceDIte] at hj
    exact absurd hj (Nat.not_lt_zero j)

/-- Armijo–Goldstein stepsize $\gamma = \sigma \beta^{i}$ selected by backtracking. -/
@[expose] noncomputable def tsengArmijoStepsize
    (f : H → EReal) (B : H → H) (σ β θ : ℝ) (x : H) : ℝ :=
  σ * β ^ tsengArmijoExp f B σ β θ x

/-- Definitional unfolding of `MonotoneOperator.tsengArmijoStepsize`. -/
theorem tsengArmijoStepsize_def (f : H → EReal) (B : H → H) (σ β θ : ℝ) (x : H) :
    tsengArmijoStepsize f B σ β θ x = σ * β ^ tsengArmijoExp f B σ β θ x := rfl

/-- Positivity of `tsengArmijoStepsize` whenever $\sigma > 0$ and $\beta > 0$. -/
theorem tsengArmijoStepsize_pos {f : H → EReal} {B : H → H} {σ β θ : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (x : H) : 0 < tsengArmijoStepsize f B σ β θ x := by
  rw [tsengArmijoStepsize_def]
  exact mul_pos hσ (pow_pos hβ _)

/-- Upper bound `tsengArmijoStepsize ≤ σ` whenever $\sigma > 0$ and $\beta \in (0, 1)$. -/
theorem tsengArmijoStepsize_le {f : H → EReal} {B : H → H} {σ β θ : ℝ} (hσ : 0 < σ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (x : H) : tsengArmijoStepsize f B σ β θ x ≤ σ := by
  rw [tsengArmijoStepsize_def]
  exact mul_le_of_le_one_right hσ.le (pow_le_one₀ hβ₀ hβ₁)

/-- Sequence predicate for Tseng's forward–backward–forward iteration on a set $C$:
$z_k = \mathrm{prox}_{\gamma_k f}(x_k - \gamma_k B(x_k))$ and
$x_{k+1} = P_C(z_k - \gamma_k (B(z_k) - B(x_k)))$. -/
@[expose] def IsTsengFBFSeq
    (C : Set H) (f : H → EReal) (B : H → H) (γ : ℕ → ℝ) (x z : ℕ → H) : Prop :=
  ∀ k : ℕ,
    z k = VariationalAnalysis.proximalOp f (Real.toNNReal (γ k)) (x k - γ k • B (x k)) ∧
    x (k + 1) = Metric.nearestPointProj C (z k - γ k • (B (z k) - B (x k)))

/-- Definitional unfolding of `MonotoneOperator.IsTsengFBFSeq`. -/
theorem isTsengFBFSeq_def (C : Set H) (f : H → EReal) (B : H → H) (γ : ℕ → ℝ) (x z : ℕ → H) :
    IsTsengFBFSeq C f B γ x z =
      (∀ k : ℕ,
        z k = VariationalAnalysis.proximalOp f (Real.toNNReal (γ k)) (x k - γ k • B (x k)) ∧
        x (k + 1) = Metric.nearestPointProj C (z k - γ k • (B (z k) - B (x k)))) := rfl

/-- Characterization of `MonotoneOperator.IsTsengFBFSeq`. -/
@[simp, grind =]
theorem isTsengFBFSeq_iff {C : Set H} {f : H → EReal} {B : H → H} {γ : ℕ → ℝ} {x z : ℕ → H} :
    IsTsengFBFSeq C f B γ x z ↔
      ∀ k : ℕ,
        z k = VariationalAnalysis.proximalOp f (Real.toNNReal (γ k)) (x k - γ k • B (x k)) ∧
        x (k + 1) = Metric.nearestPointProj C (z k - γ k • (B (z k) - B (x k))) := Iff.rfl

end TsengArmijoDefs

section TsengArmijoConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_proximalOp_sub_le_of_mem_subdifferential [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (u : H) {y v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) f y) :
    ‖VariationalAnalysis.proximalOp f (Real.toNNReal γ) u - y‖ ≤ ‖u - (y + γ • v)‖ := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  have hcoe : (Real.toNNReal γ : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  have hy_eq : VariationalAnalysis.proximalOp f (Real.toNNReal γ) (y + γ • v) = y := by
    symm
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf_prop hf_conv hf_lsc hτ,
      hcoe, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']
    exact hv
  have hlip := (VariationalAnalysis.lipschitzWith_one_proximalOp
    hf_prop hf_conv hf_lsc hτ).dist_le_mul u (y + γ • v)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, hy_eq] at hlip
  exact hlip

private lemma inv_smul_sub_proximalOp_mem_subdifferential [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x w z : H)
    (hz : z = VariationalAnalysis.proximalOp f (Real.toNNReal γ) (x - γ • w)) :
    γ⁻¹ • ((x - γ • w) - z) ∈ TauCeti.subdifferential (innerₗ H) f z := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  have h := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hf_prop hf_conv hf_lsc hτ (x - γ • w)
  rwa [← hz, Real.coe_toNNReal γ hγ.le] at h

private lemma norm_proximalOp_sub_smul_sub_le [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (u w y v : H)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) f y) :
    ‖VariationalAnalysis.proximalOp f (Real.toNNReal γ) (u - γ • w) - y‖ ≤
      ‖u - y‖ + γ * (‖w‖ + ‖v‖) := by
  have hprox := norm_proximalOp_sub_le_of_mem_subdifferential hf_prop hf_conv hf_lsc
    hγ (u - γ • w) hv
  have hsub_eq : (u - γ • w) - (y + γ • v) = (u - y) - γ • (w + v) := by
    rw [smul_add]; abel
  rw [hsub_eq] at hprox
  calc ‖VariationalAnalysis.proximalOp f (Real.toNNReal γ) (u - γ • w) - y‖
      ≤ ‖(u - y) - γ • (w + v)‖ := hprox
    _ ≤ ‖u - y‖ + ‖γ • (w + v)‖ := norm_sub_le _ _
    _ = ‖u - y‖ + γ * ‖w + v‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
    _ ≤ ‖u - y‖ + γ * (‖w‖ + ‖v‖) := by gcongr; exact norm_add_le _ _

private lemma norm_inv_smul_sub_le_of_armijo_fail {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ)
    {x z u v : H} (hfail : θ * ‖z - x‖ < γ * ‖u - v‖) :
    ‖γ⁻¹ • (x - z)‖ ≤ θ⁻¹ * ‖u - v‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), norm_sub_rev]
  have hdiv1 : ‖z - x‖ < (γ / θ) * ‖u - v‖ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hθ]; linarith
  calc γ⁻¹ * ‖z - x‖
      ≤ γ⁻¹ * ((γ / θ) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hdiv1.le (inv_nonneg.mpr hγ.le)
    _ = θ⁻¹ * ‖u - v‖ := by field_simp [hγ.ne', hθ.ne']

private lemma neg_mem_subdifferential_of_tendsto [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {x z w : ℕ → H} {xBar wBar : H}
    (hz_sub : ∀ k, (γ k)⁻¹ • ((x k - γ k • w k) - z k) ∈
      TauCeti.subdifferential (innerₗ H) f (z k))
    (hz_lim : Tendsto z atTop (𝓝 xBar))
    (hw_lim : Tendsto w atTop (𝓝 wBar))
    (hquot_lim : Tendsto (fun k ↦ ‖(γ k)⁻¹ • (x k - z k)‖) atTop (𝓝 (0 : ℝ))) :
    -wBar ∈ TauCeti.subdifferential (innerₗ H) f xBar := by
  have heq : (fun k ↦ (γ k)⁻¹ • ((x k - γ k • w k) - z k)) =
      fun k ↦ (γ k)⁻¹ • (x k - z k) - w k := by
    funext k
    rw [show (x k - γ k • w k) - z k = (x k - z k) - γ k • w k by abel,
      smul_sub, inv_smul_smul₀ (hγ k).ne']
  have hstep_lim : Tendsto (fun k ↦ (γ k)⁻¹ • ((x k - γ k • w k) - z k)) atTop (𝓝 (-wBar)) := by
    rw [heq]
    simpa only [zero_sub] using (tendsto_zero_iff_norm_tendsto_zero.mpr hquot_lim).sub hw_lim
  have hmax := isMaximalMonotone_subdifferential hf_prop hf_conv hf_lsc
  refine hmax.mem_of_monotone fun y v hv ↦ ?_
  have hnonneg : ∀ k, 0 ≤ ⟪z k - y, (γ k)⁻¹ • ((x k - γ k • w k) - z k) - v⟫_ℝ := fun k ↦
    hmax.isSetMonotone (hz_sub k) hv
  exact ge_of_tendsto' ((hz_lim.sub tendsto_const_nhds).inner
    (hstep_lim.sub tendsto_const_nhds)) hnonneg

/-- **One-step Fejér-type descent inequality for Tseng's FBF method** (valid in any real Hilbert
space): if $x^\star \in C$ solves $0 \in B(x^\star) + \partial f(x^\star)$, the sum
`opAdd (restrictOp C B) (∂ f)` is monotone, and the stepsize $\gamma_k > 0$ satisfies
$\gamma_k \|B(z_k) - B(x_k)\| \le \theta \|z_k - x_k\|$, then
$\|x_{k+1} - x^\star\|^2 \le \|x_k - x^\star\|^2 - (1 - \theta^2) \|z_k - x_k\|^2$. -/
theorem tsengFBF_one_step_norm_sq_le [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hdom : effectiveDomain (TauCeti.subdifferential (innerₗ H) f) ⊆ C) {B : H → H}
    (hmono : IsSetMonotone (opAdd (restrictOp C B) (TauCeti.subdifferential (innerₗ H) f)))
    {xStar : H} (hxStar_C : xStar ∈ C)
    (hxStar_sol : (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar)
    {γ θ : ℝ} (hγ : 0 < γ) {x z xNext : H}
    (hz : z = VariationalAnalysis.proximalOp f (Real.toNNReal γ) (x - γ • B x))
    (hxNext : xNext = Metric.nearestPointProj C (z - γ • (B z - B x)))
    (harm : γ * ‖B z - B x‖ ≤ θ * ‖z - x‖) :
    ‖xNext - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (1 - θ ^ 2) * ‖z - x‖ ^ 2 := by
  have hC_ne : C.Nonempty := ⟨xStar, hxStar_C⟩
  -- Step 1: Extract the subgradient inclusion at `z` and apply monotonicity against `xStar`.
  have hsub_z : γ⁻¹ • ((x - γ • B x) - z) ∈ TauCeti.subdifferential (innerₗ H) f z :=
    inv_smul_sub_proximalOp_mem_subdifferential hf_prop hf_conv hf_lsc hγ x (B x) z hz
  have hz_C : z ∈ C := hdom ⟨_, hsub_z⟩
  have hsum_z : γ⁻¹ • (x - z) + (B z - B x) ∈
      opAdd (restrictOp C B) (TauCeti.subdifferential (innerₗ H) f) z := by
    refine ⟨B z, mem_restrictOp_iff.mpr ⟨hz_C, rfl⟩, γ⁻¹ • ((x - γ • B x) - z), hsub_z, ?_⟩
    rw [show (x - γ • B x) - z = (x - z) - γ • B x by abel, smul_sub, inv_smul_smul₀ hγ.ne']
    abel
  have hsum_star : (0 : H) ∈
      opAdd (restrictOp C B) (TauCeti.subdifferential (innerₗ H) f) xStar := by
    obtain ⟨u, hu, v, hv, h0⟩ := hxStar_sol
    rw [mem_ofFun_iff] at hu
    exact ⟨u, mem_restrictOp_iff.mpr ⟨hxStar_C, hu⟩, v, hv, h0⟩
  have hmon_ineq : 0 ≤ ⟪z - xStar, γ⁻¹ • (x - z) + (B z - B x)⟫_ℝ := by
    simpa only [sub_zero] using hmono hsum_z hsum_star
  have hmon_scaled : 0 ≤ ⟪z - xStar, (x - z) + γ • (B z - B x)⟫_ℝ := by
    have hsm := mul_nonneg hγ.le hmon_ineq
    rw [← real_inner_smul_right, smul_add, smul_inv_smul₀ hγ.ne'] at hsm
    exact hsm
  -- Step 2: Contract via `P_C`, expand both norm squares around `z - xStar`, and apply Armijo.
  set xHat : H := z - γ • (B z - B x)
  have hproj_le : ‖xNext - xStar‖ ^ 2 ≤ ‖xHat - xStar‖ ^ 2 := by
    have hfirm := (isMaximalMonotone_convexNormalCone hC_ne hC_closed
      hC_conv).isFirmlyNonexpansive_resolvent zero_lt_one
    have hlip := hfirm.lipschitzWith_one.dist_le_mul xHat xStar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm,
      resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv zero_lt_one,
      Metric.nearestPointProj_of_mem hxStar_C] at hlip
    rw [hxNext]
    have hnn1 : 0 ≤ ‖Metric.nearestPointProj C xHat - xStar‖ := norm_nonneg _
    exact sq_le_sq' (by linarith) hlip
  have hexp1 : ‖xHat - xStar‖ ^ 2 = ‖z - xStar‖ ^ 2 -
      2 * ⟪z - xStar, γ • (B z - B x)⟫_ℝ + ‖γ • (B z - B x)‖ ^ 2 := by
    have hrew : xHat - xStar = (z - xStar) - γ • (B z - B x) := by dsimp only [xHat]; abel
    rw [hrew, norm_sub_sq_real]
  have hexp2 : ‖x - xStar‖ ^ 2 = ‖z - xStar‖ ^ 2 +
      2 * ⟪z - xStar, x - z⟫_ℝ + ‖z - x‖ ^ 2 := by
    have hrew : x - xStar = (z - xStar) + (x - z) := by abel
    rw [hrew, norm_add_sq_real, norm_sub_rev x z]
  have hnorm_Bz : ‖γ • (B z - B x)‖ ^ 2 ≤ θ ^ 2 * ‖z - x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) harm 2
    linarith [show (θ * ‖z - x‖) ^ 2 = θ ^ 2 * ‖z - x‖ ^ 2 by ring,
      show (γ * ‖B z - B x‖) ^ 2 = (γ * ‖B z - B x‖) ^ 2 by ring]
  have hinner_comb : ⟪z - xStar, x - z⟫_ℝ + ⟪z - xStar, γ • (B z - B x)⟫_ℝ ≥ 0 := by
    rwa [← inner_add_right]
  nlinarith

/-- **Finite termination of Tseng's Armijo–Goldstein backtracking rule**: on a finite-dimensional
real inner product space, for every $x \in H$ (assuming $C$ is closed and convex, $f$ is proper,
lsc, and convex with $\mathrm{dom}(\partial f) \subseteq C$, and $B$ is continuous on $C$), there
exists an exponent $i \in \mathbb{N}$ satisfying `IsTsengArmijoCond`. -/
theorem exists_tsengArmijoCond [FiniteDimensional ℝ H] {C : Set H} (hC_closed : IsClosed C)
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hdom : effectiveDomain (TauCeti.subdifferential (innerₗ H) f) ⊆ C) {B : H → H}
    (hB_cont : ContinuousOn B C) {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hθ₀ : 0 < θ) (x : H) : ∃ i : ℕ, IsTsengArmijoCond f B σ β θ x i := by
  by_contra hno
  push Not at hno
  let γ : ℕ → ℝ := fun i ↦ σ * β ^ i
  let z : ℕ → H := fun i ↦
    VariationalAnalysis.proximalOp f (Real.toNNReal (γ i)) (x - γ i • B x)
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦ mul_pos hσ (pow_pos hβ₀ i)
  have hγ_le : ∀ i, γ i ≤ σ := fun i ↦ mul_le_of_le_one_right hσ.le (pow_le_one₀ hβ₀.le hβ₁.le)
  have hγ_lim : Tendsto γ atTop (𝓝 (0 : ℝ)) := by
    simpa only [γ, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).const_mul σ
  have hfail : ∀ i, θ * ‖z i - x‖ < γ i * ‖B (z i) - B x‖ := fun i ↦
    lt_of_not_ge (by simpa only [isTsengArmijoCond_iff, γ, z] using hno i)
  have hz_sub : ∀ i, (γ i)⁻¹ • ((x - γ i • B x) - z i) ∈
      TauCeti.subdifferential (innerₗ H) f (z i) := fun i ↦
    inv_smul_sub_proximalOp_mem_subdifferential hf_prop hf_conv hf_lsc (hγ_pos i) x (B x) (z i) rfl
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hdom ⟨_, hz_sub i⟩
  by_cases hx_cl : x ∈ closure (effectiveDomain (TauCeti.subdifferential (innerₗ H) f))
  · -- Step 1 (`x ∈ closure (dom ∂f)`): show `z i → x`, forcing `-B x ∈ ∂f x` and `z 0 = x`.
    have hx_C : x ∈ C := hC_closed.closure_subset (closure_mono hdom hx_cl)
    have hz_lim : Tendsto z atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨y, ⟨v, hv⟩, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 3) (by positivity)
      rw [dist_eq_norm] at hy_dist
      have hconst_pos : 0 < ‖B x‖ + ‖v‖ + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hγ_lim ((ε / 3) / (‖B x‖ + ‖v‖ + 1))
        (by positivity)
      refine ⟨N, fun i hi ↦ ?_⟩
      have hγi : γ i < (ε / 3) / (‖B x‖ + ‖v‖ + 1) := by
        have := hN i hi
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos i)] at this
      have hprox := norm_proximalOp_sub_smul_sub_le hf_prop hf_conv hf_lsc
        (hγ_pos i) x (B x) y v hv
      have hγ_term : γ i * (‖B x‖ + ‖v‖) < ε / 3 := by
        have hmul : γ i * (‖B x‖ + ‖v‖ + 1) < ε / 3 := (lt_div_iff₀ hconst_pos).mp hγi
        nlinarith [hγ_pos i]
      rw [dist_eq_norm]
      calc ‖z i - x‖ ≤ ‖z i - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖z i - y‖ + ‖x - y‖ := by rw [norm_sub_rev y x]
        _ < ε := by linarith
    have hBz_lim : Tendsto (fun i ↦ B (z i)) atTop (𝓝 (B x)) :=
      (hB_cont x hx_C).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_C⟩)
    have hquot_lim : Tendsto (fun i ↦ ‖(γ i)⁻¹ • (x - z i)‖) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ norm_inv_smul_sub_le_of_armijo_fail (hγ_pos i) hθ₀ (hfail i))
        (by simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hBz_lim).const_mul θ⁻¹)
    have hsub_x : -B x ∈ TauCeti.subdifferential (innerₗ H) f x :=
      neg_mem_subdifferential_of_tendsto hf_prop hf_conv hf_lsc hγ_pos hz_sub hz_lim
        tendsto_const_nhds hquot_lim
    have hz0_eq : z 0 = x := by
      symm
      have hτ0 : (0 : ℝ≥0) < Real.toNNReal (γ 0) := Real.toNNReal_pos.mpr (hγ_pos 0)
      rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf_prop hf_conv hf_lsc hτ0,
        Real.coe_toNNReal (γ 0) (hγ_pos 0).le,
        show (x - γ 0 • B x) - x = -(γ 0 • B x) by abel, smul_neg,
        inv_smul_smul₀ (hγ_pos 0).ne']
      exact hsub_x
    have hfail0 := hfail 0
    rw [hz0_eq, sub_self, sub_self, norm_zero, mul_zero, mul_zero] at hfail0
    exact lt_irrefl 0 hfail0
  · -- Step 2 (`x ∉ closure (dom ∂f)`): `z i` stays in a compact set while `γ i → 0`.
    have hmax := isMaximalMonotone_subdifferential hf_prop hf_conv hf_lsc
    obtain ⟨⟨y₀, v₀⟩, hv₀⟩ := hmax.graph_nonempty
    let R : ℝ := ‖x - y₀‖ + σ * (‖B x‖ + ‖v₀‖)
    let K : Set H := C ∩ Metric.closedBall y₀ R
    have hK_comp : IsCompact K := (isCompact_closedBall y₀ R).inter_left hC_closed
    have hz_mem_K : ∀ i, z i ∈ K := fun i ↦ by
      refine ⟨hz_C i, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_eq_norm]
      have hprox := norm_proximalOp_sub_smul_sub_le hf_prop hf_conv hf_lsc
        (hγ_pos i) x (B x) y₀ v₀ hv₀
      have hmul : γ i * (‖B x‖ + ‖v₀‖) ≤ σ * (‖B x‖ + ‖v₀‖) :=
        mul_le_mul_of_nonneg_right (hγ_le i) (by positivity)
      exact hprox.trans (add_le_add le_rfl hmul)
    have hBK_comp : IsCompact (B '' K) :=
      hK_comp.image_of_continuousOn (hB_cont.mono inter_subset_left)
    obtain ⟨M, hM⟩ := hBK_comp.isBounded.subset_closedBall (0 : H)
    have hd_pos : 0 < Metric.infDist x
        (closure (effectiveDomain (TauCeti.subdifferential (innerₗ H) f))) := by
      have hne : (closure (effectiveDomain (TauCeti.subdifferential (innerₗ H) f))).Nonempty :=
        ⟨y₀, subset_closure ⟨v₀, hv₀⟩⟩
      exact (isClosed_closure.notMem_iff_infDist_pos hne).mp hx_cl
    have hbound : ∀ i, ‖B (z i) - B x‖ ≤ max 0 M + ‖B x‖ := fun i ↦ by
      have hBzi : ‖B (z i)‖ ≤ M := by
        have := hM (mem_image_of_mem B (hz_mem_K i))
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      calc ‖B (z i) - B x‖ ≤ ‖B (z i)‖ + ‖B x‖ := norm_sub_le _ _
        _ ≤ max 0 M + ‖B x‖ := add_le_add (hBzi.trans (le_max_right 0 M)) le_rfl
    have hlow : ∀ i, Metric.infDist x
        (closure (effectiveDomain (TauCeti.subdifferential (innerₗ H) f))) ≤ ‖z i - x‖ := fun i ↦ by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem (subset_closure ⟨_, hz_sub i⟩)
    have hprod_lim : Tendsto (fun i ↦ γ i * (max 0 M + ‖B x‖)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hγ_lim.mul_const (max 0 M + ‖B x‖)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprod_lim
      (θ * Metric.infDist x (closure (effectiveDomain (TauCeti.subdifferential (innerₗ H) f))))
      (mul_pos hθ₀ hd_pos)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hγ_pos N).le (by positivity))] at hlt
    have h1 := hfail N
    have h2 : γ N * ‖B (z N) - B x‖ ≤ γ N * (max 0 M + ‖B x‖) :=
      mul_le_mul_of_nonneg_left (hbound N) (hγ_pos N).le
    have h3 : θ * Metric.infDist x
        (closure (effectiveDomain (TauCeti.subdifferential (innerₗ H) f))) ≤ θ * ‖z N - x‖ :=
      mul_le_mul_of_nonneg_left (hlow N) hθ₀.le
    linarith

/-- **Tseng's convergence theorem with Armijo–Goldstein backtracking** (Tseng 2000, Thm. 3.4): on a
finite-dimensional real inner product space $H$, let $C \subseteq H$ be closed and convex, let
$f : H \to \overline{\mathbb{R}}$ be proper, lower semicontinuous, and convex with
$\mathrm{dom}(\partial f) \subseteq C$, and let $B : H \to H$ be continuous on $C$ such that
`opAdd (restrictOp C B) (∂ f)` is monotone and admits a zero in $C$. Then any sequence $(x_k)$
generated by Tseng's FBF algorithm with Armijo–Goldstein backtracking stepsizes converges to a
solution $x^\star \in C$ of $0 \in B(x^\star) + \partial f(x^\star)$. -/
theorem tendsto_of_isTsengFBFSeq_armijo [FiniteDimensional ℝ H] {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hdom : effectiveDomain (TauCeti.subdifferential (innerₗ H) f) ⊆ C) {B : H → H}
    (hmono : IsSetMonotone (opAdd (restrictOp C B) (TauCeti.subdifferential (innerₗ H) f)))
    (hB_cont : ContinuousOn B C)
    (hsol : ∃ xStar ∈ C, (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → H} (hseq : IsTsengFBFSeq C f B γ x z)
    (harm : ∀ k : ℕ, γ k = tsengArmijoStepsize f B σ β θ (x k)) :
    ∃ xStar ∈ C, (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨x₀Star, hx₀Star_C, hx₀Star_sol⟩ := hsol
  have hC_ne : C.Nonempty := ⟨x₀Star, hx₀Star_C⟩
  -- Step 1: Establish Armijo acceptance, Fejér monotonicity, and `‖z k - x k‖ → 0`.
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by
    rw [harm k]; exact tsengArmijoStepsize_pos hσ hβ₀ (x k)
  have harm_cond : ∀ k, γ k * ‖B (z k) - B (x k)‖ ≤ θ * ‖z k - x k‖ := fun k ↦ by
    have hex := exists_tsengArmijoCond hC_closed hf_prop hf_conv hf_lsc hdom hB_cont
      hσ hβ₀ hβ₁ hθ₀ (x k)
    have hsp := tsengArmijoExp_spec hex
    rw [isTsengArmijoCond_iff] at hsp
    have hgk : σ * β ^ tsengArmijoExp f B σ β θ (x k) = γ k := (harm k).symm
    rw [hgk] at hsp
    simpa only [(hseq k).1] using hsp
  have hdesc : ∀ xStar ∈ C,
      (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar →
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - (1 - θ ^ 2) * ‖z k - x k‖ ^ 2 :=
    fun xStar hxStar_C hxStar_sol k ↦
      tsengFBF_one_step_norm_sq_le hC_closed hC_conv hf_prop hf_conv hf_lsc hdom hmono
        hxStar_C hxStar_sol (hγ_pos k) (hseq k).1 (hseq k).2 (harm_cond k)
  have h1θ_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have hanti : ∀ xStar ∈ C,
      (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar →
      Antitone (fun k ↦ ‖x k - xStar‖ ^ 2) := fun xStar hxStar_C hxStar_sol ↦
    antitone_nat_of_succ_le fun k ↦ by
      have h := hdesc xStar hxStar_C hxStar_sol k
      nlinarith [sq_nonneg ‖z k - x k‖]
  have hzx_lim : Tendsto (fun k ↦ ‖z k - x k‖) atTop (𝓝 (0 : ℝ)) := by
    have hanti0 := hanti x₀Star hx₀Star_C hx₀Star_sol
    obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun k ↦ ‖x k - x₀Star‖ ^ 2) atTop (𝓝 L) :=
      ⟨⨅ k, ‖x k - x₀Star‖ ^ 2, tendsto_atTop_ciInf hanti0 ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩⟩
    have hdiff_lim : Tendsto (fun k ↦ ‖x k - x₀Star‖ ^ 2 - ‖x (k + 1) - x₀Star‖ ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_apply, sub_self] using hL.sub (hL.comp (tendsto_add_atTop_nat 1))
    have hsq_lim : Tendsto (fun k ↦ ‖z k - x k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [zero_div] using hdiff_lim.div_const (1 - θ ^ 2))
      rw [le_div_iff₀ h1θ_pos]
      linarith [hdesc x₀Star hx₀Star_C hx₀Star_sol k]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  -- Step 2: Extract a convergent subsequence `x (ψ j) → xBar ∈ C` via compactness in `H`.
  have hx_C : ∀ k : ℕ, x (k + 1) ∈ C := fun k ↦ by
    rw [(hseq k).2]
    exact (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hC_ne hC_closed hC_conv _).1
  have hz_sub : ∀ k : ℕ, (γ k)⁻¹ • ((x k - γ k • B (x k)) - z k) ∈
      TauCeti.subdifferential (innerₗ H) f (z k) := fun k ↦
    inv_smul_sub_proximalOp_mem_subdifferential hf_prop hf_conv hf_lsc
      (hγ_pos k) (x k) (B (x k)) (z k) (hseq k).1
  have hx_bdd : ∀ k : ℕ, x (k + 1) ∈ Metric.closedBall x₀Star ‖x 0 - x₀Star‖ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle := hanti x₀Star hx₀Star_C hx₀Star_sol (Nat.zero_le (k + 1))
    nlinarith [norm_nonneg (x (k + 1) - x₀Star), norm_nonneg (x 0 - x₀Star)]
  obtain ⟨xBar, _, φ, hφ_mono, hxφ_lim⟩ :=
    (isCompact_closedBall x₀Star ‖x 0 - x₀Star‖).tendsto_subseq hx_bdd
  let ψ : ℕ → ℕ := fun j ↦ φ j + 1
  change Tendsto (fun j ↦ x (ψ j)) atTop (𝓝 xBar) at hxφ_lim
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1
  have hxψ_C : ∀ j, x (ψ j) ∈ C := fun j ↦ hx_C (φ j)
  have hxBar_C : xBar ∈ C := hC_closed.mem_of_tendsto hxφ_lim (Eventually.of_forall hxψ_C)
  have hzxψ_lim : Tendsto (fun j ↦ ‖z (ψ j) - x (ψ j)‖) atTop (𝓝 (0 : ℝ)) :=
    hzx_lim.comp hψ_mono.tendsto_atTop
  have hzψ_lim : Tendsto (fun j ↦ z (ψ j)) atTop (𝓝 xBar) := by
    have hsub : Tendsto (fun j ↦ z (ψ j) - x (ψ j)) atTop (𝓝 (0 : H)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hzxψ_lim
    simpa only [sub_add_cancel, zero_add] using hsub.add hxφ_lim
  have hBxψ_lim : Tendsto (fun j ↦ B (x (ψ j))) atTop (𝓝 (B xBar)) :=
    (hB_cont xBar hxBar_C).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxφ_lim, Eventually.of_forall hxψ_C⟩)
  -- Step 3: Prove `-B xBar ∈ ∂f xBar` by splitting on whether `γ (ψ j) → 0`.
  have hxBar_sub : -B xBar ∈ TauCeti.subdifferential (innerₗ H) f xBar := by
    by_cases hlim0 : Tendsto (fun j ↦ γ (ψ j)) atTop (𝓝 (0 : ℝ))
    · have hev_lt : ∀ᶠ j in atTop, γ (ψ j) < σ :=
        (eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim0 σ hσ)).mono fun j hj ↦ by
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos (ψ j))] at hj
      have hi_pos : ∀ᶠ j in atTop, 1 ≤ tsengArmijoExp f B σ β θ (x (ψ j)) :=
        hev_lt.mono fun j hj ↦ by
          by_contra h0
          have heq0 : tsengArmijoExp f B σ β θ (x (ψ j)) = 0 := by omega
          rw [harm (ψ j), tsengArmijoStepsize_def, heq0, pow_zero, mul_one] at hj
          exact lt_irrefl σ hj
      let γPrev : ℕ → ℝ := fun j ↦ σ * β ^ (tsengArmijoExp f B σ β θ (x (ψ j)) - 1)
      let zPrev : ℕ → H := fun j ↦ VariationalAnalysis.proximalOp f (Real.toNNReal (γPrev j))
        (x (ψ j) - γPrev j • B (x (ψ j)))
      have hγPrev_pos : ∀ j, 0 < γPrev j := fun j ↦ mul_pos hσ (pow_pos hβ₀ _)
      have hγPrev_eq : ∀ᶠ j in atTop, γPrev j = γ (ψ j) / β := hi_pos.mono fun j hj ↦ by
        rw [harm (ψ j), tsengArmijoStepsize_def]
        have hpow : β ^ tsengArmijoExp f B σ β θ (x (ψ j)) =
            β ^ (tsengArmijoExp f B σ β θ (x (ψ j)) - 1) * β := by
          rw [← pow_succ, Nat.sub_add_cancel hj]
        rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ hβ₀.ne']
      have hγPrev_lim : Tendsto γPrev atTop (𝓝 (0 : ℝ)) :=
        (show Tendsto (fun j ↦ γ (ψ j) / β) atTop (𝓝 0) by
          simpa only [zero_div] using hlim0.div_const β).congr'
            (hγPrev_eq.mono fun _ h ↦ h.symm)
      have hzPrev_sub : ∀ j, (γPrev j)⁻¹ • ((x (ψ j) - γPrev j • B (x (ψ j))) - zPrev j) ∈
          TauCeti.subdifferential (innerₗ H) f (zPrev j) := fun j ↦
        inv_smul_sub_proximalOp_mem_subdifferential hf_prop hf_conv hf_lsc
          (hγPrev_pos j) (x (ψ j)) (B (x (ψ j))) (zPrev j) rfl
      have hzPrev_C : ∀ j, zPrev j ∈ C := fun j ↦ hdom ⟨_, hzPrev_sub j⟩
      have hzPrev_lim : Tendsto zPrev atTop (𝓝 xBar) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hzψ_lim (ε / 4) (by positivity)
        let y : H := z (ψ j₀)
        let v : H := (γ (ψ j₀))⁻¹ • ((x (ψ j₀) - γ (ψ j₀) • B (x (ψ j₀))) - z (ψ j₀))
        have hv : v ∈ TauCeti.subdifferential (innerₗ H) f y := hz_sub (ψ j₀)
        have hy_dist : ‖xBar - y‖ < ε / 4 := by
          have := hj₀ j₀ le_rfl; rwa [dist_comm, dist_eq_norm] at this
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxφ_lim (ε / 4) (by positivity)
        have hB_bdd : ∀ᶠ j in atTop, ‖B (x (ψ j))‖ ≤ ‖B xBar‖ + 1 :=
          (eventually_atTop.mpr (Metric.tendsto_atTop.mp hBxψ_lim 1 zero_lt_one)).mono
            fun j hj ↦ by
              rw [dist_eq_norm] at hj
              calc ‖B (x (ψ j))‖ = ‖(B (x (ψ j)) - B xBar) + B xBar‖ := by abel_nf
                _ ≤ ‖B (x (ψ j)) - B xBar‖ + ‖B xBar‖ := norm_add_le _ _
                _ ≤ 1 + ‖B xBar‖ := by linarith
                _ = ‖B xBar‖ + 1 := add_comm _ _
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hB_bdd
        have hconst : 0 < ‖B xBar‖ + 1 + ‖v‖ := by positivity
        obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hγPrev_lim
          ((ε / 4) / (‖B xBar‖ + 1 + ‖v‖)) (by positivity)
        refine ⟨max N₁ (max N₂ N₃), fun j hj ↦ ?_⟩
        have hx_dist : ‖x (ψ j) - xBar‖ < ε / 4 := by
          have := hN₁ j ((le_max_left _ _).trans hj); rwa [dist_eq_norm] at this
        have hγ_lt : γPrev j < (ε / 4) / (‖B xBar‖ + 1 + ‖v‖) := by
          have := hN₃ j (((le_max_right _ _).trans (le_max_right _ _)).trans hj)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hγPrev_pos j)] at this
        have hprox := norm_proximalOp_sub_smul_sub_le hf_prop hf_conv hf_lsc
          (hγPrev_pos j) (x (ψ j)) (B (x (ψ j))) y v hv
        have hxy : ‖x (ψ j) - y‖ ≤ ‖x (ψ j) - xBar‖ + ‖xBar - y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hB_j : ‖B (x (ψ j))‖ ≤ ‖B xBar‖ + 1 :=
          hN₂ j (((le_max_left _ _).trans (le_max_right _ _)).trans hj)
        have hγ_term : γPrev j * (‖B xBar‖ + 1 + ‖v‖) < ε / 4 := (lt_div_iff₀ hconst).mp hγ_lt
        have hγ_mul : γPrev j * (‖B (x (ψ j))‖ + ‖v‖) ≤ γPrev j * (‖B xBar‖ + 1 + ‖v‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hB_j le_rfl) (hγPrev_pos j).le
        rw [dist_eq_norm]
        calc ‖zPrev j - xBar‖ ≤ ‖zPrev j - y‖ + ‖y - xBar‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖zPrev j - y‖ + ‖xBar - y‖ := by rw [norm_sub_rev y xBar]
          _ < ε := by linarith
      have hBzPrev_lim : Tendsto (fun j ↦ B (zPrev j)) atTop (𝓝 (B xBar)) :=
        (hB_cont xBar hxBar_C).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hzPrev_lim, Eventually.of_forall hzPrev_C⟩)
      have hfail_prev : ∀ᶠ j in atTop,
          θ * ‖zPrev j - x (ψ j)‖ < γPrev j * ‖B (zPrev j) - B (x (ψ j))‖ :=
        hi_pos.mono fun j hj ↦ by
          have hlt : tsengArmijoExp f B σ β θ (x (ψ j)) - 1 <
              tsengArmijoExp f B σ β θ (x (ψ j)) := by omega
          have hnot := tsengArmijoExp_min hlt
          rw [isTsengArmijoCond_iff] at hnot
          exact lt_of_not_ge hnot
      have hquot_lim : Tendsto (fun j ↦ ‖(γPrev j)⁻¹ • (x (ψ j) - zPrev j)‖)
          atTop (𝓝 (0 : ℝ)) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hfail_prev.mono fun j hj ↦
            norm_inv_smul_sub_le_of_armijo_fail (hγPrev_pos j) hθ₀ hj)
          (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
            (by simpa only [sub_self] using hBzPrev_lim.sub hBxψ_lim)).const_mul θ⁻¹)
      exact neg_mem_subdifferential_of_tendsto hf_prop hf_conv hf_lsc hγPrev_pos hzPrev_sub
        hzPrev_lim hBxψ_lim hquot_lim
    · rw [Metric.tendsto_atTop] at hlim0
      push Not at hlim0
      obtain ⟨δ, hδ, hfreq⟩ := hlim0
      have hex : ∀ m : ℕ, ∃ j ≥ m, δ ≤ γ (ψ j) := fun m ↦ by
        obtain ⟨j, hjm, hj⟩ := hfreq m
        rw [Real.dist_eq, sub_zero, abs_of_pos (hγ_pos (ψ j))] at hj
        exact ⟨j, hjm, hj⟩
      let seq : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ (hex (prev + 1)).choose)
      have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun m ↦
        Nat.lt_of_succ_le (hex (seq m + 1)).choose_spec.1
      have hγ_ge : ∀ m : ℕ, δ ≤ γ (ψ (seq m)) := fun m ↦ by
        cases m with
        | zero => exact (hex 0).choose_spec.2
        | succ m => exact (hex (seq m + 1)).choose_spec.2
      have hquot_lim : Tendsto (fun m ↦ ‖(γ (ψ (seq m)))⁻¹ • (x (ψ (seq m)) - z (ψ (seq m)))‖)
          atTop (𝓝 (0 : ℝ)) := by
        refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
          (by simpa only [mul_zero] using
            (hzxψ_lim.comp hseq_mono.tendsto_atTop).const_mul δ⁻¹)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos _).le), norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hγ_ge m)) (norm_nonneg _)
      exact neg_mem_subdifferential_of_tendsto hf_prop hf_conv hf_lsc (fun m ↦ hγ_pos (ψ (seq m)))
        (fun m ↦ hz_sub (ψ (seq m))) (hzψ_lim.comp hseq_mono.tendsto_atTop)
        (hBxψ_lim.comp hseq_mono.tendsto_atTop) hquot_lim
  -- Step 4: Upgrade subsequential convergence to full convergence via Fejér monotonicity at `xBar`.
  have hxBar_sol : (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xBar :=
    ⟨B xBar, mem_ofFun_iff.mpr rfl, -B xBar, hxBar_sub, add_neg_cancel _⟩
  refine ⟨xBar, hxBar_C, hxBar_sol, ?_⟩
  have hanti_bar := hanti xBar hxBar_C hxBar_sol
  have hconv_bar : Tendsto (fun k ↦ ‖x k - xBar‖ ^ 2) atTop
      (𝓝 (⨅ k, ‖x k - xBar‖ ^ 2)) :=
    tendsto_atTop_ciInf hanti_bar ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hsub_zero : Tendsto (fun j ↦ ‖x (ψ j) - xBar‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hxφ_lim
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hnorm.pow 2
  have hinf_eq : (⨅ k, ‖x k - xBar‖ ^ 2) = 0 :=
    tendsto_nhds_unique (hconv_bar.comp hψ_mono.tendsto_atTop) hsub_zero
  rw [hinf_eq] at hconv_bar
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hconv_bar
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Corollary of `tendsto_of_isTsengFBFSeq_armijo` for a single-valued maximally monotone operator
$B : H \to H$ on a finite-dimensional real inner product space (whose continuity is automatic). -/
theorem tendsto_of_isTsengFBFSeq_armijo_of_isMaximalMonotone [FiniteDimensional ℝ H] {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hdom : effectiveDomain (TauCeti.subdifferential (innerₗ H) f) ⊆ C) {B : H → H}
    (hB_max : IsMaximalMonotone (ofFun B))
    (hsol : ∃ xStar ∈ C, (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → H} (hseq : IsTsengFBFSeq C f B γ x z)
    (harm : ∀ k : ℕ, γ k = tsengArmijoStepsize f B σ β θ (x k)) :
    ∃ xStar ∈ C, (0 : H) ∈ opAdd (ofFun B) (TauCeti.subdifferential (innerₗ H) f) xStar ∧
      Tendsto x atTop (𝓝 xStar) := by
  have hB_cont : Continuous B := continuous_of_isMaximalMonotone_ofFun hB_max
  have hB_mono : GameTheory.IsMonotoneOperatorOn C B := fun x _ y _ ↦
    (isMonotoneOperator_iff.mp (isSetMonotone_ofFun_iff.mp hB_max.isSetMonotone)) x y
  exact tendsto_of_isTsengFBFSeq_armijo hC_closed hC_conv hf_prop hf_conv hf_lsc hdom
    (isSetMonotone_opAdd (isSetMonotone_restrictOp_iff.mpr hB_mono)
      (isSetMonotone_subdifferential f))
    hB_cont.continuousOn hsol hσ hβ₀ hβ₁ hθ₀ hθ₁ hseq harm

end TsengArmijoConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the skew-symmetric quarter-turn operator
$(u, v) \mapsto (-v, u)$ is maximally monotone and non-cocoercive, and Tseng's FBF algorithm with
Armijo–Goldstein backtracking starting from $(1, 0)$ converges to its unique zero $0$. -/
theorem exists_nontrivial_tsengFBF_armijo_witness :
    let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
    IsMaximalMonotone (ofFun B) ∧
    (∀ β > (0 : ℝ), ¬ IsCocoercive β B) ∧
    ∃ (γ : ℕ → ℝ) (x z : ℕ → EuclideanSpace ℝ (Fin 2)),
      x 0 = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      IsTsengFBFSeq Set.univ (0 : EuclideanSpace ℝ (Fin 2) → EReal) B γ x z ∧
      (∀ k, γ k = tsengArmijoStepsize (0 : EuclideanSpace ℝ (Fin 2) → EReal) B
        (1 / 2) (1 / 2) (1 / 2) (x k)) ∧
      Tendsto x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
  have hB_mono : IsMonotoneOperator B := by
    rw [isMonotoneOperator_iff]
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, B]
    linarith
  have hB_cont : Continuous B := by
    let Blin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := B
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [B, add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [B] }
    exact Blin.continuous_of_finiteDimensional
  have hB_max : IsMaximalMonotone (ofFun B) :=
    isMaximalMonotone_ofFun_of_continuous hB_mono hB_cont
  have hB_not_coc : ∀ β > (0 : ℝ), ¬ IsCocoercive β B := by
    intro β hβ hcoc
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    have h1 := (isCocoercive_iff.mp hcoc) e₀ 0
    have hBe₀_norm : ‖B e₀ - B 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [B, e₀]
    have hinner : ⟪B e₀ - B 0, e₀ - 0⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [B, e₀]
    rw [hBe₀_norm, hinner] at h1
    linarith
  have hf_prop : VariationalAnalysis.IsProperPotential
      (0 : EuclideanSpace ℝ (Fin 2) → EReal) :=
    ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have hf_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ |
      (0 : EuclideanSpace ℝ (Fin 2) → EReal) q.1 ≤ q.2} := by
    intro a ha b hb s t hs ht _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at ha hb ⊢
    change 0 ≤ s * a.2 + t * b.2
    nlinarith
  have hf_lsc : LowerSemicontinuous (0 : EuclideanSpace ℝ (Fin 2) → EReal) :=
    lowerSemicontinuous_const
  let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    let g := tsengArmijoStepsize (0 : EuclideanSpace ℝ (Fin 2) → EReal) B (1 / 2) (1 / 2) (1 / 2) u
    let w := VariationalAnalysis.proximalOp (0 : EuclideanSpace ℝ (Fin 2) → EReal)
      (Real.toNNReal g) (u - g • B u)
    Metric.nearestPointProj Set.univ (w - g • (B w - B u))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun _ prev ↦ step prev)
  let γ : ℕ → ℝ := fun k ↦
    tsengArmijoStepsize (0 : EuclideanSpace ℝ (Fin 2) → EReal) B (1 / 2) (1 / 2) (1 / 2) (x k)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    VariationalAnalysis.proximalOp (0 : EuclideanSpace ℝ (Fin 2) → EReal)
      (Real.toNNReal (γ k)) (x k - γ k • B (x k))
  have hsub0 : ∀ u : EuclideanSpace ℝ (Fin 2),
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (0 : EuclideanSpace ℝ (Fin 2) → EReal) u = {0} := fun u ↦ by
    ext v
    rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, h⟩
      have hv := h (u + v)
      simp only [Pi.zero_apply, zero_add, add_sub_cancel_left, innerₗ_apply_apply,
        real_inner_self_eq_norm_sq, EReal.coe_nonpos] at hv
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    · rintro rfl
      refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun w ↦ by simp⟩
  have hsol : ∃ xStar ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ opAdd (ofFun B)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (0 : EuclideanSpace ℝ (Fin 2) → EReal)) xStar := by
    refine ⟨0, Set.mem_univ _, 0, ?_, 0, ?_, add_zero 0⟩
    · rw [mem_ofFun_iff]; ext i; fin_cases i <;> simp [B]
    · rw [hsub0]; exact Set.mem_singleton 0
  obtain ⟨xStar, _, hxStar_sol, hlim⟩ :=
    tendsto_of_isTsengFBFSeq_armijo_of_isMaximalMonotone isClosed_univ convex_univ
      hf_prop hf_conv hf_lsc (subset_univ _) hB_max hsol
      (σ := 1 / 2) (β := 1 / 2) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (γ := γ) (x := x) (z := z) (fun k ↦ ⟨rfl, rfl⟩) (fun _ ↦ rfl)
  have hxStar_zero : xStar = 0 := by
    obtain ⟨u, hu, v, hv, h0⟩ := hxStar_sol
    rw [mem_ofFun_iff] at hu
    rw [hsub0, Set.mem_singleton_iff] at hv
    subst hu; subst hv
    rw [add_zero] at h0
    ext i; fin_cases i
    · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) h0
      simpa [B] using this
    · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0
      simpa [B] using this
  subst hxStar_zero
  exact ⟨hB_max, hB_not_coc, γ, x, z, rfl, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl, hlim⟩

/-- Sharpness witness for maximal monotone extensions: the constant zero operator restricted to
$[0, 1] \subseteq \mathbb{R}$ admits at least two distinct maximally monotone extensions on
$\mathbb{R}$, namely `ofFun 0` and `VariationalAnalysis.convexNormalCone (Set.Icc 0 1)`. -/
theorem exists_two_maximalMonotone_extensions_unitInterval :
    ∃ A₁ A₂ : ℝ → Set ℝ,
      IsMaximalMonotone A₁ ∧ IsMaximalMonotone A₂ ∧
      graph (restrictOp (Set.Icc (0 : ℝ) 1) (0 : ℝ → ℝ)) ⊆ graph A₁ ∧
      graph (restrictOp (Set.Icc (0 : ℝ) 1) (0 : ℝ → ℝ)) ⊆ graph A₂ ∧
      A₁ ≠ A₂ := by
  refine ⟨ofFun (0 : ℝ → ℝ), VariationalAnalysis.convexNormalCone (Set.Icc (0 : ℝ) 1),
    isMaximalMonotone_zero,
    isMaximalMonotone_convexNormalCone ⟨0, left_mem_Icc.mpr zero_le_one⟩ isClosed_Icc
      (convex_Icc 0 1),
    fun ⟨x, u⟩ h ↦ ?_, fun ⟨x, u⟩ h ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_graph_iff, mem_restrictOp_iff] at h
    exact mem_ofFun_iff.mpr h.2
  · rw [mem_graph_iff, mem_restrictOp_iff] at h
    rw [mem_graph_iff, h.2]
    exact VariationalAnalysis.zero_mem_convexNormalCone h.1
  · have hmem : (0 : ℝ) ∈ ofFun (0 : ℝ → ℝ) 2 := rfl
    rw [heq, VariationalAnalysis.mem_convexNormalCone_iff] at hmem
    norm_num at hmem

end Witnesses

end MonotoneOperator
