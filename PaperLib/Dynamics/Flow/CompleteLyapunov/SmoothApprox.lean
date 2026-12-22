module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Rescaling
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Zero-One Separation and Whitney $C^1$ Approximation on Open Domains

This module provides reusable smooth cutoff, separation, and Whitney-type $C^1$ smooth
approximation results on arbitrary open subsets $U \subseteq E$ of finite-dimensional real normed
spaces under standard Lean axioms:

1. **Exact derivative sign of `Real.smoothTransition`**:
   explicit quotient derivative formula `ODE.smoothTransition_hasDerivAt` and strict-positivity /
   vanishing equivalences `ODE.smoothTransition_deriv_pos_iff` and
   `ODE.smoothTransition_deriv_eq_zero_iff` on $(0, 1)$.
2. **Smooth zero-one separation of disjoint relatively closed sets**:
   `ODE.exists_contDiffOn_nonneg_zero_iff_mem` and `ODE.exists_contDiffOn_zero_one_separated`
   producing $C^\infty$ functions on $U$ with values in $[0, 1]$ realizing any prescribed pair of
   disjoint relatively closed sets $F_0, F_1 \subseteq U$ as exact $0$- and $1$-level sets.
3. **Whitney $C^1$ smooth approximation on open domains**:
   `ODE.exists_contDiffOn_c1_approx` approximating any $C^1$ map $f : E \to F$ on an open set
   $U \subseteq E$ within an arbitrary continuous positive tolerance $\eta : U \to (0, \infty)$ in
   both $C^0$ norm and Fréchet derivative norm simultaneously via a locally finite smooth partition
   of unity and mollification on compact supports.

## Main declarations

* `ODE.smoothTransition_hasDerivAt`, `ODE.smoothTransition_deriv_pos_iff`,
  `ODE.smoothTransition_deriv_eq_zero_iff`
* `ODE.exists_contDiffOn_nonneg_zero_iff_mem`, `ODE.exists_contDiffOn_zero_one_separated`
* `ODE.exists_contDiffOn_c1_approx`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Real Set TopologicalSpace
open scoped ContDiff Topology

namespace ODE

/-! ### Part 1: Exact derivative formula and sign for `Real.smoothTransition` -/

section SmoothTransitionDeriv

/-- Exact pointwise derivative formula for `Real.smoothTransition` at every $x \in \mathbb{R}$. -/
theorem smoothTransition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition
      (((x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * expNegInvGlue x * expNegInvGlue (1 - x)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have hg : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x :=
    expNegInvGlue.hasDerivAt x
  have hh_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hh : HasDerivAt (fun y ↦ expNegInvGlue (1 - y))
      (((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)) * (-1)) x :=
    (expNegInvGlue.hasDerivAt (1 - x)).comp x hh_sub
  have hdiv : HasDerivAt
      (fun y ↦ expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      ((x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (x⁻¹ ^ 2 * expNegInvGlue x +
          ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x)) * (-1))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    hg.div (hg.add hh) (Real.smoothTransition.pos_denom x).ne'
  have hfun : (fun y ↦ expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y))) =
      Real.smoothTransition := by
    funext y
    rfl
  rw [hfun] at hdiv
  convert hdiv using 1
  ring

/-- `deriv Real.smoothTransition x` is strictly positive if and only if $x \in (0, 1)$. -/
theorem smoothTransition_deriv_pos_iff {x : ℝ} :
    0 < deriv Real.smoothTransition x ↔ x ∈ Ioo 0 1 := by
  rw [(smoothTransition_hasDerivAt x).deriv]
  constructor
  · intro hpos
    by_contra hx
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx0 | hx1
    · rw [expNegInvGlue.zero_of_nonpos hx0, mul_zero, zero_mul, zero_div] at hpos
      exact lt_irrefl 0 hpos
    · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx1), mul_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨hx0, hx1⟩
    have hg : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
    have hh : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (sub_pos.mpr hx1)
    have hinv : 0 < x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by positivity
    have hden : 0 < (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 :=
      pow_pos (Real.smoothTransition.pos_denom x) 2
    positivity

/-- `deriv Real.smoothTransition x` vanishes if and only if $x \notin (0, 1)$. -/
theorem smoothTransition_deriv_eq_zero_iff {x : ℝ} :
    deriv Real.smoothTransition x = 0 ↔ x ∉ Ioo 0 1 := by
  rw [← smoothTransition_deriv_pos_iff]
  exact ⟨fun h hlt ↦ hlt.ne' h,
    fun hnot ↦ le_antisymm (not_lt.mp hnot) (Real.smoothTransition.deriv_nonneg x)⟩

end SmoothTransitionDeriv

/-! ### Part 2: Smooth zero-one separation of disjoint relatively closed sets -/

section SmoothSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For any sets $U, F \subseteq E$ with $U \setminus F$ open, there exists a globally smooth
function $a : E \to \mathbb{R}$ taking values in $[0, 1]$ such that for all $x \in U$,
$a(x) = 0 \iff x \in F$. -/
theorem exists_contDiffOn_nonneg_zero_iff_mem {U F : Set E} (hF_open : IsOpen (U \ F)) :
    ∃ a : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧
      (∀ x ∈ U, a x = 0 ↔ x ∈ F) := by
  obtain ⟨a, ha_cd, ha_range, ha_supp, -⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hF_open isClosed_empty (empty_subset _)
  refine ⟨a, ha_cd, fun x ↦ ha_range (mem_range_self x), fun x hxU ↦ ?_⟩
  by_cases hax : a x = 0
  · have hx_not : x ∉ support a := notMem_support.mpr hax
    rw [ha_supp] at hx_not
    simp only [hax, true_iff]
    exact of_not_not fun hxF ↦ hx_not ⟨hxU, hxF⟩
  · have hx_supp : x ∈ support a := mem_support.mpr hax
    rw [ha_supp] at hx_supp
    simp only [hax, false_iff]
    exact hx_supp.2

/-- Smooth Urysohn separation on open domains: given sets $U, F_0, F_1 \subseteq E$ with
$U \setminus F_0$ and $U \setminus F_1$ open and $F_0 \cap F_1 = \emptyset$, there exists a
smooth function $u : E \to \mathbb{R}$ on $U$ with values in $[0, 1]$ such that for all
$x \in U$, $u(x) = 0 \iff x \in F_0$ and $u(x) = 1 \iff x \in F_1$. -/
theorem exists_contDiffOn_zero_one_separated {U F₀ F₁ : Set E}
    (hF₀_open : IsOpen (U \ F₀)) (hF₁_open : IsOpen (U \ F₁)) (hdisj : Disjoint F₀ F₁) :
    ∃ u : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u U ∧ (∀ x ∈ U, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∈ U, (u x = 0 ↔ x ∈ F₀) ∧ (u x = 1 ↔ x ∈ F₁)) := by
  obtain ⟨a₀, ha₀_cd, ha₀_bds, ha₀_zero⟩ := exists_contDiffOn_nonneg_zero_iff_mem hF₀_open
  obtain ⟨a₁, ha₁_cd, ha₁_bds, ha₁_zero⟩ := exists_contDiffOn_nonneg_zero_iff_mem hF₁_open
  let u : E → ℝ := fun x ↦ a₀ x / (a₀ x + a₁ x)
  have hden_pos : ∀ x ∈ U, 0 < a₀ x + a₁ x := by
    intro x hxU
    have h0 := (ha₀_bds x).1
    have h1 := (ha₁_bds x).1
    rcases h0.lt_or_eq with ha₀_pos | ha₀_eq
    · linarith
    · have hxF₀ : x ∈ F₀ := (ha₀_zero x hxU).mp ha₀_eq.symm
      have hx_notF₁ : x ∉ F₁ := hdisj.notMem_of_mem_left hxF₀
      have ha₁_ne : a₁ x ≠ 0 := fun h ↦ hx_notF₁ ((ha₁_zero x hxU).mp h)
      have ha₁_pos : 0 < a₁ x := lt_of_le_of_ne h1 ha₁_ne.symm
      linarith
  have hu_cd : ContDiffOn ℝ (⊤ : ℕ∞) u U :=
    ha₀_cd.contDiffOn.div (ha₀_cd.contDiffOn.add ha₁_cd.contDiffOn)
      fun x hxU ↦ (hden_pos x hxU).ne'
  refine ⟨u, hu_cd, fun x hxU ↦ ?_, fun x hxU ↦ ?_⟩
  · have hpos := hden_pos x hxU
    exact ⟨div_nonneg (ha₀_bds x).1 hpos.le,
      (div_le_one hpos).mpr (le_add_of_nonneg_right (ha₁_bds x).1)⟩
  · have hpos := hden_pos x hxU
    constructor
    · rw [← ha₀_zero x hxU]
      exact ⟨fun h ↦ (div_eq_zero_iff.mp h).resolve_right hpos.ne',
        fun h ↦ by dsimp only [u]; rw [h, zero_div]⟩
    · rw [← ha₁_zero x hxU]
      dsimp only [u]
      rw [div_eq_one_iff_eq hpos.ne']
      exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h, add_zero]⟩

end SmoothSeparation

/-! ### Part 4: Whitney $C^1$ smooth approximation on open subsets -/

section WhitneyApprox

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma exists_contDiff_approx_c1_on_compact_aux {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x ∈ K, ‖g x - f x‖ < ε) ∧
      (∀ x ∈ K, ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε) := by
  obtain ⟨g, _, _, _, hg, hl⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hKU
  obtain ⟨n, hn0, hn1⟩ := ((tendstoUniformlyOn_iff.mp (hl 0 (by simp)) ε hε).and
    (tendstoUniformlyOn_iff.mp (hl 1 le_rfl) ε hε)).exists
  refine ⟨g n, (hg n).1.of_le (by simp), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine lt_of_le_of_lt ?_ (by simpa [dist_eq_norm] using hn0 x hx)
    simpa [iteratedFDeriv_zero_apply, norm_sub_rev] using
      (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 (g n) x).le_opNorm Fin.elim0
  · refine lt_of_le_of_lt ?_ (by simpa [dist_eq_norm] using hn1 x hx)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simpa [iteratedFDeriv_one_apply, norm_sub_rev] using
      (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (g n) x).le_opNorm (fun _ ↦ v)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private lemma opNorm_smulRight_le_aux (c' : E →L[ℝ] ℝ) (y : F) :
    ‖c'.smulRight y‖ ≤ ‖c'‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c') (norm_nonneg y))
    fun v ↦ ?_
  calc ‖(c'.smulRight y) v‖ = ‖c' v‖ * ‖y‖ := by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    _ ≤ (‖c'‖ * ‖v‖) * ‖y‖ := mul_le_mul_of_nonneg_right (c'.le_opNorm v) (norm_nonneg y)
    _ = (‖c'‖ * ‖y‖) * ‖v‖ := by ring

private lemma sum_pow_inv_two_shift_lt (S : Finset ℕ) :
    ∑ j ∈ S, (1 / 2 : ℝ) ^ (j + 2) < 1 / 2 := by
  let N : ℕ := S.sup id + 1
  have hS_sub : S ⊆ Finset.range N := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hle : ∑ j ∈ S, (1 / 2 : ℝ) ^ (j + 2) ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦ by positivity
  have hshift : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 2) =
      (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hgeom : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j < 2 := by
    rw [geom_sum_eq (by norm_num) N]
    have hval : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    rw [hval]
    linarith
  linarith

/-- Whitney $C^1$ smooth approximation on open subsets: given an open set $U \subseteq E$, a $C^1$
function $f : E \to F$ on $U$, and a continuous positive tolerance $\eta : E \to \mathbb{R}$ on $U$,
there exists a $C^\infty$ function $g : E \to F$ on $U$ such that
`‖g x - f x‖ < η x` and `‖fderiv ℝ g x - fderiv ℝ f x‖ < η x` for all $x \in U$. -/
theorem exists_contDiffOn_c1_approx {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ 1 f U) {η : E → ℝ} (hη_cont : ContinuousOn η U)
    (hη_pos : ∀ x ∈ U, 0 < η x) :
    ∃ g : E → F, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
      (∀ x ∈ U, ‖g x - f x‖ < η x) ∧
      (∀ x ∈ U, ‖fderiv ℝ g x - fderiv ℝ f x‖ < η x) := by
  classical
  obtain ⟨_, χ, _, _, _, hχ_props, hχ_lf, hχ_sum, _, _, _⟩ :=
    exists_contDiffOn_proper_exhaustion hU
  have hχ_global : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) := fun j ↦
    (hχ_props j).1.contDiff_of_tsupport_subset hU (hχ_props j).2.2.2
  have hex_approx : ∀ j : ℕ, ∃ g_j : E → F, ContDiff ℝ (⊤ : ℕ∞) g_j ∧
      (∀ x ∈ tsupport (χ j),
        ‖g_j x - f x‖ < η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖)) ∧
        ‖fderiv ℝ g_j x - fderiv ℝ f x‖ <
          η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖))) := by
    intro j
    let Cj : Set E := tsupport (χ j)
    have hCj_comp : IsCompact Cj := (hχ_props j).2.2.1
    have hCj_U : Cj ⊆ U := (hχ_props j).2.2.2
    rcases Cj.eq_empty_or_nonempty with hCj_empty | hCj_ne
    · refine ⟨fun _ ↦ 0, contDiff_const, fun x hx ↦ ?_⟩
      exfalso
      change x ∈ Cj at hx
      rw [hCj_empty] at hx
      exact hx
    · obtain ⟨x_min, hx_min_C, hmin_le⟩ :=
        hCj_comp.exists_isMinOn hCj_ne (hη_cont.mono hCj_U)
      have hm_pos : 0 < η x_min := hη_pos x_min (hCj_U hx_min_C)
      have hfd_cont : Continuous (fun x ↦ ‖fderiv ℝ (χ j) x‖) :=
        ((hχ_global j).continuous_fderiv (by simp)).norm
      obtain ⟨L, hL⟩ := (hCj_comp.image hfd_cont).bddAbove
      let L₀ : ℝ := max 0 L
      have hL₀_nonneg : 0 ≤ L₀ := le_max_left 0 L
      have hL_bound : ∀ x ∈ Cj, ‖fderiv ℝ (χ j) x‖ ≤ L₀ := fun x hx ↦
        (hL ⟨x, hx, rfl⟩).trans (le_max_right 0 L)
      let δ : ℝ := η x_min / (2 ^ (j + 2) * (1 + L₀))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨g_j, hg_j_cd, hg_j_c0, hg_j_c1⟩ :=
        exists_contDiff_approx_c1_on_compact_aux hU hCj_comp hCj_U hf hδ_pos
      refine ⟨g_j, hg_j_cd, fun x hx ↦ ?_⟩
      have hden_le : 2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖) ≤ 2 ^ (j + 2) * (1 + L₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hL_bound x hx]) (by positivity)
      have hden_pos : 0 < 2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖) := by positivity
      have hη_le : η x_min ≤ η x := isMinOn_iff.mp hmin_le x hx
      have hδ_le : δ ≤ η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖)) :=
        div_le_div₀ (le_trans hm_pos.le hη_le) hη_le hden_pos hden_le
      exact ⟨(hg_j_c0 x hx).trans_le hδ_le, (hg_j_c1 x hx).trans_le hδ_le⟩
  choose g_seq hg_seq_cd hg_seq_approx using hex_approx
  let g : E → F := fun x ↦ ∑ᶠ j : ℕ, χ j x • g_seq j x
  have hloc_fin : ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∃ S : Finset ℕ,
      ∀ y ∈ V, ∀ j ∉ S, y ∉ tsupport (χ j) := by
    intro x hxU
    obtain ⟨V, hV_nhds, hVU, hfin⟩ := hχ_lf x hxU
    obtain ⟨W, hWV, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp hV_nhds
    refine ⟨W, hW_open.mem_nhds hxW, hWV.trans hVU, hfin.toFinset, fun y hyW j hjS ↦ ?_⟩
    have hj_not : ¬ (V ∩ support (χ j)).Nonempty := by
      simpa only [Set.Finite.mem_toFinset, mem_ofPred_eq] using hjS
    have hdisj : Disjoint W (support (χ j)) := Set.disjoint_left.mpr fun z hzW hz_supp ↦
      hj_not ⟨z, hWV hzW, hz_supp⟩
    exact Set.disjoint_left.mp (hdisj.closure_right hW_open) hyW
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
    intro x hxU
    obtain ⟨V, hV_nhds, _, S, hS⟩ := hloc_fin x hxU
    have hev : g =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ S, χ j y • g_seq j y := by
      refine eventually_of_mem hV_nhds fun y hyV ↦ ?_
      change ∑ᶠ j : ℕ, χ j y • g_seq j y = ∑ j ∈ S, χ j y • g_seq j y
      refine finsum_eq_sum_of_support_subset _ fun j hj_supp ↦ ?_
      by_contra hjS
      have h0 : χ j y = 0 := image_eq_zero_of_notMem_tsupport (hS y hyV j hjS)
      exact hj_supp (by simp [h0])
    have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∑ j ∈ S, χ j y • g_seq j y) :=
      ContDiff.sum fun j _ ↦ (hχ_global j).smul (hg_seq_cd j)
    exact (hsum_cd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨g, hg_cd, fun x hxU ↦ ?_, fun x hxU ↦ ?_⟩
  · obtain ⟨V, hV_nhds, hVU, S, hS⟩ := hloc_fin x hxU
    have hxV : x ∈ V := mem_of_mem_nhds hV_nhds
    have hsum_one : ∑ j ∈ S, χ j x = 1 := by
      have hfin_eq : ∑ᶠ j : ℕ, χ j x = ∑ j ∈ S, χ j x :=
        finsum_eq_sum_of_support_subset _ fun j hj_supp ↦ by
          by_contra hjS
          exact hj_supp (image_eq_zero_of_notMem_tsupport (hS x hxV j hjS))
      rw [← hfin_eq, hχ_sum x hxU]
    have hg_sum : g x = ∑ j ∈ S, χ j x • g_seq j x :=
      finsum_eq_sum_of_support_subset _ fun j hj_supp ↦ by
        by_contra hjS
        have h0 : χ j x = 0 := image_eq_zero_of_notMem_tsupport (hS x hxV j hjS)
        exact hj_supp (by simp [h0])
    have hf_sum : f x = ∑ j ∈ S, χ j x • f x := by
      rw [← Finset.sum_smul, hsum_one, one_smul]
    have hdiff_eq : g x - f x = ∑ j ∈ S, χ j x • (g_seq j x - f x) := by
      rw [hg_sum]
      conv_lhs => rw [hf_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    have hterm_le : ∀ j ∈ S, ‖χ j x • (g_seq j x - f x)‖ ≤ η x * (1 / 2 : ℝ) ^ (j + 2) := by
      intro j _
      by_cases hxC : x ∈ tsupport (χ j)
      · have hχ_bds := (hχ_props j).2.1 x hxU
        have h0 := (hg_seq_approx j x hxC).1
        have h1_le : 1 ≤ 1 + ‖fderiv ℝ (χ j) x‖ := le_add_of_nonneg_right (norm_nonneg _)
        have hdiv_le : η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖)) ≤ η x * (1 / 2) ^ (j + 2) :=
          by
            rw [div_eq_mul_inv, mul_comm (2 ^ (j + 2) : ℝ), mul_inv, ← mul_assoc]
            have hpow_eq : (2 ^ (j + 2) : ℝ)⁻¹ = (1 / 2 : ℝ) ^ (j + 2) := by
              rw [one_div, inv_pow]
            rw [hpow_eq]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_of_le_one_right (hη_pos x hxU).le (inv_le_one_of_one_le₀ h1_le)
        rw [norm_smul, Real.norm_of_nonneg hχ_bds.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hχ_bds.2).trans (h0.le.trans hdiv_le)
      · have h0 : χ j x = 0 := image_eq_zero_of_notMem_tsupport hxC
        rw [h0, zero_smul, norm_zero]
        exact mul_nonneg (hη_pos x hxU).le (by positivity)
    calc ‖g x - f x‖ = ‖∑ j ∈ S, χ j x • (g_seq j x - f x)‖ := by rw [hdiff_eq]
      _ ≤ ∑ j ∈ S, ‖χ j x • (g_seq j x - f x)‖ := norm_sum_le S _
      _ ≤ ∑ j ∈ S, η x * (1 / 2 : ℝ) ^ (j + 2) := Finset.sum_le_sum hterm_le
      _ = η x * ∑ j ∈ S, (1 / 2 : ℝ) ^ (j + 2) := (Finset.mul_sum _ _ _).symm
      _ < η x * (1 / 2) := mul_lt_mul_of_pos_left (sum_pow_inv_two_shift_lt S) (hη_pos x hxU)
      _ < η x := by linarith [hη_pos x hxU]
  · obtain ⟨V, hV_nhds, hVU, S, hS⟩ := hloc_fin x hxU
    have hev : (fun y ↦ g y - f y) =ᶠ[𝓝 x]
        fun y ↦ ∑ j ∈ S, χ j y • (g_seq j y - f y) := by
      refine eventually_of_mem hV_nhds fun y hyV ↦ ?_
      dsimp only
      have hyU : y ∈ U := hVU hyV
      have hsum_one : ∑ j ∈ S, χ j y = 1 := by
        have hfin_eq : ∑ᶠ j : ℕ, χ j y = ∑ j ∈ S, χ j y :=
          finsum_eq_sum_of_support_subset _ fun j hj_supp ↦ by
            by_contra hjS
            exact hj_supp (image_eq_zero_of_notMem_tsupport (hS y hyV j hjS))
        rw [← hfin_eq, hχ_sum y hyU]
      have hg_sum : g y = ∑ j ∈ S, χ j y • g_seq j y :=
        finsum_eq_sum_of_support_subset _ fun j hj_supp ↦ by
          by_contra hjS
          have h0 : χ j y = 0 := image_eq_zero_of_notMem_tsupport (hS y hyV j hjS)
          exact hj_supp (by simp [h0])
      rw [hg_sum]
      conv_lhs => rw [show f y = ∑ j ∈ S, χ j y • f y by rw [← Finset.sum_smul, hsum_one, one_smul]]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    have hg_at : DifferentiableAt ℝ g x :=
      (hg_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hf_at : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hfd_sub : fderiv ℝ g x - fderiv ℝ f x =
        fderiv ℝ (fun y ↦ ∑ j ∈ S, χ j y • (g_seq j y - f y)) x := by
      rw [← fderiv_sub hg_at hf_at]
      exact hev.fderiv_eq
    have hterm_diff : ∀ j ∈ S,
        DifferentiableAt ℝ (fun y ↦ χ j y • (g_seq j y - f y)) x := fun j _ ↦
      ((hχ_global j).differentiable (by simp) x).smul
        (((hg_seq_cd j).differentiable (by simp) x).sub hf_at)
    have hfd_sum : fderiv ℝ (fun y ↦ ∑ j ∈ S, χ j y • (g_seq j y - f y)) x =
        ∑ j ∈ S, fderiv ℝ (fun y ↦ χ j y • (g_seq j y - f y)) x :=
      fderiv_fun_sum hterm_diff
    have hterm_le : ∀ j ∈ S,
        ‖fderiv ℝ (fun y ↦ χ j y • (g_seq j y - f y)) x‖ ≤ η x * (1 / 2 : ℝ) ^ (j + 2) := by
      intro j _
      by_cases hxC : x ∈ tsupport (χ j)
      · have hχ_bds := (hχ_props j).2.1 x hxU
        obtain ⟨h0, h1⟩ := hg_seq_approx j x hxC
        have hsub_fd : fderiv ℝ (fun y ↦ g_seq j y - f y) x =
            fderiv ℝ (g_seq j) x - fderiv ℝ f x :=
          (((hg_seq_cd j).differentiable (by simp) x).hasFDerivAt.sub hf_at.hasFDerivAt).fderiv
        have hprod : HasFDerivAt (fun y ↦ χ j y • (g_seq j y - f y))
            (χ j x • fderiv ℝ (fun y ↦ g_seq j y - f y) x +
              (fderiv ℝ (χ j) x).smulRight (g_seq j x - f x)) x :=
          ((hχ_global j).differentiable (by simp) x).hasFDerivAt.smul
            (((hg_seq_cd j).differentiable (by simp) x).sub hf_at).hasFDerivAt
        rw [hprod.fderiv, hsub_fd]
        have hsmul_le : ‖χ j x • (fderiv ℝ (g_seq j) x - fderiv ℝ f x)‖ ≤
            χ j x * ‖fderiv ℝ (g_seq j) x - fderiv ℝ f x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hχ_bds.1]
        have hright_le : ‖(fderiv ℝ (χ j) x).smulRight (g_seq j x - f x)‖ ≤
            ‖fderiv ℝ (χ j) x‖ * ‖g_seq j x - f x‖ := opNorm_smulRight_le_aux _ _
        have h1_le : ‖χ j x • (fderiv ℝ (g_seq j) x - fderiv ℝ f x) +
            (fderiv ℝ (χ j) x).smulRight (g_seq j x - f x)‖ ≤
            (1 + ‖fderiv ℝ (χ j) x‖) *
              (η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖))) := by
          refine (norm_add_le _ _).trans ?_
          have ha : χ j x * ‖fderiv ℝ (g_seq j) x - fderiv ℝ f x‖ ≤
              1 * (η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖))) :=
            mul_le_mul hχ_bds.2 h1.le (norm_nonneg _) zero_le_one
          have hb : ‖fderiv ℝ (χ j) x‖ * ‖g_seq j x - f x‖ ≤
              ‖fderiv ℝ (χ j) x‖ * (η x / (2 ^ (j + 2) * (1 + ‖fderiv ℝ (χ j) x‖))) :=
            mul_le_mul_of_nonneg_left h0.le (norm_nonneg _)
          linarith
        refine h1_le.trans_eq ?_
        have hpos_den : 0 < 1 + ‖fderiv ℝ (χ j) x‖ := by positivity
        field_simp [hpos_den.ne']
        simp
      · have hev0 : (fun y ↦ χ j y • (g_seq j y - f y)) =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
          eventually_of_mem ((isClosed_tsupport (χ j)).isOpen_compl.mem_nhds hxC) fun y hy ↦ by
            simp [image_eq_zero_of_notMem_tsupport hy]
        have hfd0 : fderiv ℝ (fun _ : E ↦ (0 : F)) x = 0 := fderiv_const_apply (0 : F)
        rw [hev0.fderiv_eq, hfd0, norm_zero]
        exact mul_nonneg (hη_pos x hxU).le (by positivity)
    calc ‖fderiv ℝ g x - fderiv ℝ f x‖
        = ‖∑ j ∈ S, fderiv ℝ (fun y ↦ χ j y • (g_seq j y - f y)) x‖ := by rw [hfd_sub, hfd_sum]
      _ ≤ ∑ j ∈ S, ‖fderiv ℝ (fun y ↦ χ j y • (g_seq j y - f y)) x‖ := norm_sum_le S _
      _ ≤ ∑ j ∈ S, η x * (1 / 2 : ℝ) ^ (j + 2) := Finset.sum_le_sum hterm_le
      _ = η x * ∑ j ∈ S, (1 / 2 : ℝ) ^ (j + 2) := (Finset.mul_sum _ _ _).symm
      _ < η x * (1 / 2) := mul_lt_mul_of_pos_left (sum_pow_inv_two_shift_lt S) (hη_pos x hxU)
      _ < η x := by linarith [hη_pos x hxU]

end WhitneyApprox

end ODE
