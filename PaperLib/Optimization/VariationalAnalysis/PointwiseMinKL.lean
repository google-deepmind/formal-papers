/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Nat.Nth

/-!
# Finite Pointwise Minima and Separable Quadratic Perturbations in Kurdyka–Łojasiewicz Theory

This module establishes two fundamental Kurdyka–Łojasiewicz (`KL`) exponent transfer principles
from nonsmooth variational analysis (Li–Pong, *Calc. Var.* 2018):

1. **Finite pointwise minima (Theorem 3.1 / Corollary 3.1)**: Fréchet and Mordukhovich limiting
   subdifferential inclusions for finite pointwise infima `x ↦ ⨅ i : ι, f i x`, local active-index
   stabilization under lower semicontinuity and domain-relative continuity, and transfer of
   `HasTwoSidedLojasiewiczAt` and `HasSubdiffLojasiewiczAt` from active components to the pointwise
   minimum.
2. **Separable quadratic coupling perturbations (Theorem 3.6)**: exact limiting subdifferential
   characterization and quadratic dual-norm coercivity bound for
   `z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` on `WithLp 2 (H₁ × H₂)` in real Hilbert
   spaces, preservation of the Łojasiewicz exponent `1 / 2` from `θ ∈ [0, 1 / 2]`, and global
   `IsTwoSidedKLFun` / `IsSubdiffKLFun` inheritance when critical points of `f` have exponent
   `1 / 2`.
3. **Non-vacuity and sharpness witnesses**: concrete critical-point witnesses on `ℝ` and
   `WithLp 2 (ℝ × ℝ)` together with a finite-valued counterexample showing that lower
   semicontinuity cannot be dropped in the limiting subdifferential inclusion for pointwise minima.

## Main declarations

- `VariationalAnalysis.frechetSubdiff_iInf_subset`,
  `VariationalAnalysis.limitingSubdiff_iInf_subset_of_lowerSemicontinuousAt`,
  `VariationalAnalysis.exists_nhds_limitingSubdiff_iInf_subset`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_iInf_of_forall_mem_active`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_iInf_of_forall_mem_active`.
- `VariationalAnalysis.contDiff_quad_comp_sub`, `VariationalAnalysis.fderiv_quad_comp_sub`,
  `VariationalAnalysis.mem_limitingSubdiff_add_quad_comp_sub_iff`,
  `VariationalAnalysis.sq_norm_innerSL_prodLp_add_adjoint_ge`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_hasTwoSidedLojasiewiczAt`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_add_quad_comp_sub_at`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_nonempty`,
  `VariationalAnalysis.isTwoSidedKLFun_add_quad_comp_sub`,
  `VariationalAnalysis.isSubdiffKLFun_add_quad_comp_sub`.
- `VariationalAnalysis.exists_nontrivial_hasTwoSidedLojasiewiczAt_iInf`,
  `VariationalAnalysis.exists_nontrivial_isTwoSidedKLFun_add_quad_comp_sub`,
  `VariationalAnalysis.exists_nontrivial_not_limitingSubdiff_iInf_subset_without_lsc`.

## References

* Peng Wang, Huikang Liu, Anthony Man-Cho So, *Linear Convergence of a Proximal Alternating
  Minimization Method with Extrapolation for $\ell_1$-Norm Principal Component Analysis*,
  arXiv:2107.07107 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Finite Pointwise Minimum Subdifferential and KL Transfer -/

section PointwiseMin

private lemma exists_apply_eq_iInf {ι α : Type*} [Finite ι] [Nonempty ι]
    [CompleteLinearOrder α] (g : ι → α) :
    ∃ i : ι, g i = ⨅ j, g j := by
  have := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
  exact ⟨i, le_antisymm (le_iInf fun j ↦ hi j (Finset.mem_univ j)) (iInf_le g i)⟩

private lemma exists_between_ereal_of_lt {a : ℝ} {b : EReal} (hab : (a : EReal) < b) :
    ∃ r : ℝ, a < r ∧ (r : EReal) < b := by
  induction b with
  | bot => exact False.elim (bot_le.not_gt hab)
  | top => exact ⟨a + 1, lt_add_one a, EReal.coe_lt_top _⟩
  | coe d =>
    have hlt : a < d := EReal.coe_lt_coe_iff.1 hab
    exact ⟨(a + d) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩

private lemma exists_strictMono_const_fiber {ι : Type*} [Finite ι] (idx : ℕ → ι) :
    ∃ (i₀ : ι) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ k, idx (σ k) = i₀ := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
  have hi₀' : {n : ℕ | idx n = i₀}.Infinite := Set.infinite_coe_iff.1 hi₀
  refine ⟨i₀, Nat.nth (fun n ↦ idx n = i₀), Nat.nth_strictMono hi₀', fun k ↦ ?_⟩
  exact Nat.nth_mem_of_infinite hi₀' k

/-- **Fréchet subdifferential inclusion for pointwise infima**: if `i` is active at `x₀`
(`f i x₀ = ⨅ j, f j x₀`), then every Fréchet subgradient of `x ↦ ⨅ j, f j x` at `x₀` is a
Fréchet subgradient of `f i` at `x₀`. -/
theorem frechetSubdiff_iInf_subset {ι E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → EReal} {x₀ : E} {i : ι} (hi : f i x₀ = ⨅ j, f j x₀) :
    frechetSubdiff (fun x ↦ ⨅ j, f j x) x₀ ⊆ frechetSubdiff (f i) x₀ := by
  intro ξ hξ
  rw [mem_frechetSubdiff_iff] at hξ ⊢
  refine ⟨hi ▸ hξ.1, hi ▸ hξ.2.1, fun ε hε ↦ ?_⟩
  filter_upwards [hξ.2.2 ε hε] with y hy
  rw [hi]
  exact hy.trans (iInf_le (fun j ↦ f j y) i)

/-- **Limiting subdifferential inclusion for finite pointwise infima**: if each `f i` is lower
semicontinuous at `x₀`, then every `ξ ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) x₀` belongs to
`limitingSubdiff (f i) x₀` for some active index `i` satisfying `f i x₀ = ⨅ j, f j x₀`. -/
theorem limitingSubdiff_iInf_subset_of_lowerSemicontinuousAt {ι E : Type*}
    [Finite ι] [Nonempty ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → EReal} {x₀ : E} (hlsc : ∀ i, LowerSemicontinuousAt (f i) x₀) :
    limitingSubdiff (fun x ↦ ⨅ i, f i x) x₀ ⊆
      ⋃ i ∈ {i : ι | f i x₀ = ⨅ j, f j x₀}, limitingSubdiff (f i) x₀ := by
  intro ξ hξ
  rw [mem_limitingSubdiff_iff] at hξ
  rcases hξ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hact : ∀ n, ∃ i : ι, f i (u n) = ⨅ j, f j (u n) := fun n ↦
    exists_apply_eq_iInf (fun i ↦ f i (u n))
  choose idx hidx using hact
  obtain ⟨i₀, σ, hσ_mono, hσ_eq⟩ := exists_strictMono_const_fiber idx
  have hfre : ∀ k, η (σ k) ∈ frechetSubdiff (f i₀) (u (σ k)) := fun k ↦
    frechetSubdiff_iInf_subset (hσ_eq k ▸ hidx (σ k)) (hmem (σ k))
  have hu_sub : Tendsto (u ∘ σ) atTop (𝓝 x₀) := hu.comp hσ_mono.tendsto_atTop
  have hval_sub : Tendsto (fun k ↦ (⨅ j, f j (u (σ k))).toReal) atTop
      (𝓝 (⨅ j, f j x₀).toReal) := hval.comp hσ_mono.tendsto_atTop
  have hi₀_eq : f i₀ x₀ = ⨅ j, f j x₀ := by
    by_contra hne
    have hlt : (⨅ j, f j x₀) < f i₀ x₀ := lt_of_le_of_ne (iInf_le (fun j ↦ f j x₀) i₀) (Ne.symm hne)
    have hcoe_lt : ((⨅ j, f j x₀).toReal : EReal) < f i₀ x₀ := by
      rwa [EReal.coe_toReal htop hbot]
    obtain ⟨r, hcr, hrf⟩ := exists_between_ereal_of_lt hcoe_lt
    have hev_nhds : ∀ᶠ x in 𝓝 x₀, (r : EReal) < f i₀ x := hlsc i₀ (r : EReal) hrf
    have hev_k : ∀ᶠ k in atTop, (r : EReal) < f i₀ (u (σ k)) := hu_sub.eventually hev_nhds
    have hr_le_k : ∀ᶠ k in atTop, r ≤ (⨅ j, f j (u (σ k))).toReal := by
      filter_upwards [hev_k] with k hk
      have hk_bot : (⨅ j, f j (u (σ k))) ≠ ⊥ := (hmem (σ k)).1
      have hk_top : (⨅ j, f j (u (σ k))) ≠ ⊤ := (hmem (σ k)).2.1
      rw [← hσ_eq k, hidx (σ k), ← EReal.coe_toReal hk_top hk_bot, EReal.coe_lt_coe_iff] at hk
      exact hk.le
    have hlim_le : r ≤ (⨅ j, f j x₀).toReal := ge_of_tendsto hval_sub hr_le_k
    linarith
  refine Set.mem_iUnion₂.2 ⟨i₀, hi₀_eq, ?_⟩
  rw [mem_limitingSubdiff_iff]
  refine ⟨hi₀_eq ▸ hbot, hi₀_eq ▸ htop, u ∘ σ, η ∘ σ, hfre, hu_sub, ?_,
    hη.comp hσ_mono.tendsto_atTop⟩
  simpa only [Function.comp_apply, hi₀_eq] using hval_sub.congr fun k ↦ by
    rw [← hidx (σ k), hσ_eq k]

/-- **Local active-index stabilization for limiting subdifferentials of finite pointwise infima**:
under finiteness at `x₀`, local lower semicontinuity near `x₀`, and continuity of
`x ↦ (⨅ i, f i x).toReal` within `{x | (⨅ i, f i x) ≠ ⊤}` at `x₀`, there exists a neighborhood
`U ∈ 𝓝 x₀` such that for all `y ∈ U` and `ξ ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) y`, some
index `i` active at `x₀` is also active at `y` with `ξ ∈ limitingSubdiff (f i) y`. -/
theorem exists_nhds_limitingSubdiff_iInf_subset {ι E : Type*}
    [Finite ι] [Nonempty ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → EReal} {x₀ : E}
    (hbot : (⨅ i, f i x₀) ≠ ⊥) (htop : (⨅ i, f i x₀) ≠ ⊤)
    (hlsc : ∀ i, ∀ᶠ y in 𝓝 x₀, LowerSemicontinuousAt (f i) y)
    (hcont : ContinuousWithinAt (fun x ↦ (⨅ i, f i x).toReal) {x | (⨅ i, f i x) ≠ ⊤} x₀) :
    ∃ U ∈ 𝓝 x₀, ∀ y ∈ U, ∀ ξ ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) y,
      ∃ i : ι, f i x₀ = (⨅ j, f j x₀) ∧ f i y = (⨅ j, f j y) ∧ ξ ∈ limitingSubdiff (f i) y := by
  classical
  let F : E → EReal := fun x ↦ ⨅ i, f i x
  have hlsc_all : ∀ᶠ y in 𝓝 x₀, ∀ i, LowerSemicontinuousAt (f i) y := Filter.eventually_all.2 hlsc
  have hlsc₀ : ∀ i, LowerSemicontinuousAt (f i) x₀ := fun i ↦ (hlsc i).self_of_nhds
  have havoid : ∀ i : ι, ∀ᶠ y in 𝓝 x₀, f i x₀ ≠ F x₀ → F y ≠ ⊥ → F y ≠ ⊤ → f i y ≠ F y := by
    intro i
    by_cases hi : f i x₀ = F x₀
    · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hi)
    · have hlt : F x₀ < f i x₀ := lt_of_le_of_ne (iInf_le (fun j ↦ f j x₀) i) (Ne.symm hi)
      have hcoe_lt : ((F x₀).toReal : EReal) < f i x₀ := by rwa [EReal.coe_toReal htop hbot]
      obtain ⟨r, hcr, hrf⟩ := exists_between_ereal_of_lt hcoe_lt
      have h1 : ∀ᶠ y in 𝓝 x₀, (r : EReal) < f i y := hlsc₀ i (r : EReal) hrf
      have h2 : ∀ᶠ y in 𝓝 x₀, F y ≠ ⊤ → (F y).toReal < r := by
        change ∀ᶠ y in 𝓝 x₀, y ∈ {x | F x ≠ ⊤} → (F y).toReal < r
        rw [← eventually_nhdsWithin_iff]
        exact hcont.eventually (Iio_mem_nhds hcr)
      filter_upwards [h1, h2] with y hy1 hy2 _ hybot hytop
      have hy_lt : F y < (r : EReal) := by
        rw [← EReal.coe_toReal hytop hybot, EReal.coe_lt_coe_iff]
        exact hy2 hytop
      exact (hy_lt.trans hy1).ne'
  have havoid_all : ∀ᶠ y in 𝓝 x₀, ∀ i : ι, f i x₀ ≠ F x₀ → F y ≠ ⊥ → F y ≠ ⊤ → f i y ≠ F y :=
    Filter.eventually_all.2 havoid
  refine ⟨{y | (∀ i, LowerSemicontinuousAt (f i) y) ∧
      ∀ i, f i x₀ ≠ F x₀ → F y ≠ ⊥ → F y ≠ ⊤ → f i y ≠ F y},
    hlsc_all.and havoid_all, fun y hy ξ hξ ↦ ?_⟩
  obtain ⟨i, hi_eq, hξi⟩ :=
    Set.mem_iUnion₂.1 (limitingSubdiff_iInf_subset_of_lowerSemicontinuousAt hy.1 hξ)
  have hi₀ : f i x₀ = F x₀ := by
    by_contra hne
    exact hy.2 i hne (ne_bot_of_mem_limitingSubdiff hξ) (ne_top_of_mem_limitingSubdiff hξ) hi_eq
  exact ⟨i, hi₀, hi_eq, hξi⟩

/-- **Two-sided Łojasiewicz exponent transfer for finite pointwise infima** (Li–Pong 2018,
Theorem 3.1): if each active component `f i` (`f i x₀ = ⨅ j, f j x₀`) satisfies
`HasTwoSidedLojasiewiczAt (f i) x₀ θ` (`θ ∈ [0, 1)`), and the components satisfy the local
lower semicontinuity and domain-relative continuity hypotheses at `x₀`, then
`x ↦ ⨅ i, f i x` satisfies `HasTwoSidedLojasiewiczAt _ x₀ θ`. -/
theorem hasTwoSidedLojasiewiczAt_iInf_of_forall_mem_active {ι E : Type*}
    [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → EReal} {x₀ : E} {θ : ℝ}
    (hlsc : ∀ i, ∀ᶠ y in 𝓝 x₀, LowerSemicontinuousAt (f i) y)
    (hcont : ContinuousWithinAt (fun x ↦ (⨅ i, f i x).toReal) {x | (⨅ i, f i x) ≠ ⊤} x₀)
    (hkl : ∀ i, f i x₀ = (⨅ j, f j x₀) → HasTwoSidedLojasiewiczAt (f i) x₀ θ) :
    HasTwoSidedLojasiewiczAt (fun x ↦ ⨅ i, f i x) x₀ θ := by
  classical
  have := Fintype.ofFinite ι
  let F : E → EReal := fun x ↦ ⨅ i, f i x
  obtain ⟨i₀, hi₀⟩ := exists_apply_eq_iInf (fun i ↦ f i x₀)
  have hkl₀ : HasTwoSidedLojasiewiczAt (f i₀) x₀ θ := hkl i₀ hi₀
  have hθ : θ ∈ Set.Ico 0 1 := hkl₀.1
  have hbot : F x₀ ≠ ⊥ := by dsimp only [F]; rw [← hi₀]; exact hkl₀.2.1
  have htop : F x₀ ≠ ⊤ := by dsimp only [F]; rw [← hi₀]; exact hkl₀.2.2.1
  obtain ⟨U₀, hU₀, hstab⟩ := exists_nhds_limitingSubdiff_iInf_subset hbot htop hlsc hcont
  have hex : ∀ i : ι, ∃ (U : Set E) (η c : ℝ),
      U ∈ 𝓝 x₀ ∧ 0 < η ∧ 0 < c ∧
        (f i x₀ = F x₀ → ∀ y ∈ U, f i y ≠ ⊥ → f i y ≠ ⊤ →
          0 < |(f i y).toReal - (f i x₀).toReal| → |(f i y).toReal - (f i x₀).toReal| < η →
          ∀ ξ ∈ limitingSubdiff (f i) y, c * |(f i y).toReal - (f i x₀).toReal| ^ θ ≤ ‖ξ‖) := by
    intro i
    by_cases hi : f i x₀ = F x₀
    · obtain ⟨_, _, _, Ui, hUi, ηi, hηi, ci, hci, hbound⟩ :=
        hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.1 (hkl i hi)
      exact ⟨Ui, ηi, ci, hUi, hηi, hci, fun _ ↦ hbound⟩
    · exact ⟨Set.univ, 1, 1, Filter.univ_mem, zero_lt_one, zero_lt_one,
        fun h ↦ False.elim (hi h)⟩
  choose U η c hU_nhds hη_pos hc_pos hbound using hex
  let V : Set E := U₀ ∩ ⋂ i : ι, U i
  have hV : V ∈ 𝓝 x₀ := Filter.inter_mem hU₀ (Filter.iInter_mem.2 hU_nhds)
  let η₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hη_pos i
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hc_pos i
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hθ, hbot, htop, V, hV, η₀, hη₀_pos, c₀, hc₀_pos,
    fun y hy hybot hytop hpos hlt ξ hξ ↦ ?_⟩
  obtain ⟨i, hi_x₀, hi_y, hξi⟩ := hstab y hy.1 ξ hξ
  have hyUi : y ∈ U i := (Set.mem_iInter.1 hy.2) i
  have hη_le : η₀ ≤ η i := Finset.inf'_le (f := η) (Finset.mem_univ i)
  have hc_le : c₀ ≤ c i := Finset.inf'_le (f := c) (Finset.mem_univ i)
  have hi_bound := hbound i hi_x₀ y hyUi (hi_y ▸ hybot) (hi_y ▸ hytop)
    (by simpa [hi_x₀, hi_y] using hpos) (by simpa [hi_x₀, hi_y] using hlt.trans_le hη_le) ξ hξi
  have hrpow_nn : 0 ≤ |(F y).toReal - (F x₀).toReal| ^ θ := Real.rpow_nonneg (abs_nonneg _) θ
  calc c₀ * |(F y).toReal - (F x₀).toReal| ^ θ
      ≤ c i * |(F y).toReal - (F x₀).toReal| ^ θ := mul_le_mul_of_nonneg_right hc_le hrpow_nn
    _ = c i * |(f i y).toReal - (f i x₀).toReal| ^ θ := by rw [hi_x₀, hi_y]
    _ ≤ ‖ξ‖ := hi_bound

/-- **One-sided Łojasiewicz exponent transfer for finite pointwise infima**: if each active
component `f i` (`f i x₀ = ⨅ j, f j x₀`) satisfies `HasSubdiffLojasiewiczAt (f i) x₀ θ`
(`θ ∈ (0, 1)`), and the components satisfy the local lower semicontinuity and domain-relative
continuity hypotheses at `x₀`, then `x ↦ ⨅ i, f i x` satisfies
`HasSubdiffLojasiewiczAt _ x₀ θ`. -/
theorem hasSubdiffLojasiewiczAt_iInf_of_forall_mem_active {ι E : Type*}
    [Finite ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → EReal} {x₀ : E} {θ : ℝ}
    (hlsc : ∀ i, ∀ᶠ y in 𝓝 x₀, LowerSemicontinuousAt (f i) y)
    (hcont : ContinuousWithinAt (fun x ↦ (⨅ i, f i x).toReal) {x | (⨅ i, f i x) ≠ ⊤} x₀)
    (hkl : ∀ i, f i x₀ = (⨅ j, f j x₀) → HasSubdiffLojasiewiczAt (f i) x₀ θ) :
    HasSubdiffLojasiewiczAt (fun x ↦ ⨅ i, f i x) x₀ θ := by
  classical
  have := Fintype.ofFinite ι
  let F : E → EReal := fun x ↦ ⨅ i, f i x
  obtain ⟨i₀, hi₀⟩ := exists_apply_eq_iInf (fun i ↦ f i x₀)
  have hkl₀ : HasSubdiffLojasiewiczAt (f i₀) x₀ θ := hkl i₀ hi₀
  have hθ : θ ∈ Set.Ioo 0 1 := hkl₀.1
  have hbot : F x₀ ≠ ⊥ := by dsimp only [F]; rw [← hi₀]; exact hkl₀.2.1
  have htop : F x₀ ≠ ⊤ := by dsimp only [F]; rw [← hi₀]; exact hkl₀.2.2.1
  obtain ⟨U₀, hU₀, hstab⟩ := exists_nhds_limitingSubdiff_iInf_subset hbot htop hlsc hcont
  have hex : ∀ i : ι, ∃ (U : Set E) (η c : ℝ),
      U ∈ 𝓝 x₀ ∧ 0 < η ∧ 0 < c ∧
        (f i x₀ = F x₀ → ∀ y ∈ U, f i y ≠ ⊥ → f i y ≠ ⊤ →
          (f i y).toReal ∈ Set.Ioo (f i x₀).toReal ((f i x₀).toReal + η) →
          ∀ ξ ∈ limitingSubdiff (f i) y, c * ((f i y).toReal - (f i x₀).toReal) ^ θ ≤ ‖ξ‖) := by
    intro i
    by_cases hi : f i x₀ = F x₀
    · obtain ⟨_, _, _, Ui, hUi, ηi, hηi, ci, hci, hbound⟩ :=
        hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 (hkl i hi)
      exact ⟨Ui, ηi, ci, hUi, hηi, hci, fun _ ↦ hbound⟩
    · exact ⟨Set.univ, 1, 1, Filter.univ_mem, zero_lt_one, zero_lt_one,
        fun h ↦ False.elim (hi h)⟩
  choose U η c hU_nhds hη_pos hc_pos hbound using hex
  let V : Set E := U₀ ∩ ⋂ i : ι, U i
  have hV : V ∈ 𝓝 x₀ := Filter.inter_mem hU₀ (Filter.iInter_mem.2 hU_nhds)
  let η₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hη_pos i
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hc_pos i
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hθ, hbot, htop, V, hV, η₀, hη₀_pos, c₀, hc₀_pos,
    fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
  obtain ⟨i, hi_x₀, hi_y, hξi⟩ := hstab y hy.1 ξ hξ
  have hyUi : y ∈ U i := (Set.mem_iInter.1 hy.2) i
  have hη_le : η₀ ≤ η i := Finset.inf'_le (f := η) (Finset.mem_univ i)
  have hc_le : c₀ ≤ c i := Finset.inf'_le (f := c) (Finset.mem_univ i)
  have hyval_i : (f i y).toReal ∈ Set.Ioo (f i x₀).toReal ((f i x₀).toReal + η i) := by
    rw [hi_x₀, hi_y]
    exact ⟨hyval.1, lt_of_lt_of_le hyval.2 (by linarith)⟩
  have hi_bound := hbound i hi_x₀ y hyUi (hi_y ▸ hybot) (hi_y ▸ hytop) hyval_i ξ hξi
  have hrpow_nn : 0 ≤ ((F y).toReal - (F x₀).toReal) ^ θ :=
    Real.rpow_nonneg (sub_nonneg.2 hyval.1.le) θ
  calc c₀ * ((F y).toReal - (F x₀).toReal) ^ θ
      ≤ c i * ((F y).toReal - (F x₀).toReal) ^ θ := mul_le_mul_of_nonneg_right hc_le hrpow_nn
    _ = c i * ((f i y).toReal - (f i x₀).toReal) ^ θ := by rw [hi_x₀, hi_y]
    _ ≤ ‖ξ‖ := hi_bound

end PointwiseMin

/-! ### Separable Quadratic Coupling Perturbation and KL Exponent `1 / 2` -/

section QuadraticCouplingSmooth

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private noncomputable def quadDiffLin (L : H₁ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] H₂ :=
  let e : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ × H₂ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ × H₂)
  L.comp ((ContinuousLinearMap.fst ℝ H₁ H₂).comp e) -
    (ContinuousLinearMap.snd ℝ H₁ H₂).comp e

private lemma quadDiffLin_apply (L : H₁ →L[ℝ] H₂) (z : WithLp 2 (H₁ × H₂)) :
    quadDiffLin L z = L z.fst - z.snd := rfl

private lemma innerSL_prodLp_eq (g₁ : H₁) (g₂ : H₂) (w : WithLp 2 (H₁ × H₂)) :
    innerSL ℝ (WithLp.toLp 2 (g₁, g₂)) w = ⟪g₁, w.fst⟫ + ⟪g₂, w.snd⟫ := by
  simp [WithLp.prod_inner_apply]

private lemma innerSL_prodLp_comp_inl (g₁ : H₁) (g₂ : H₂) :
    (innerSL ℝ (WithLp.toLp 2 (g₁, g₂))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
        H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp (ContinuousLinearMap.inl ℝ H₁ H₂)) =
      innerSL ℝ g₁ := by
  ext h₁; simp [WithLp.prod_inner_apply]

private lemma innerSL_prodLp_comp_inr (g₁ : H₁) (g₂ : H₂) :
    (innerSL ℝ (WithLp.toLp 2 (g₁, g₂))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
        H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp (ContinuousLinearMap.inr ℝ H₁ H₂)) =
      innerSL ℝ g₂ := by
  ext h₂; simp [WithLp.prod_inner_apply]

private lemma sq_norm_prodLp_toLp (g₁ : H₁) (g₂ : H₂) :
    ‖WithLp.toLp 2 (g₁, g₂)‖ ^ 2 = ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp

/-- Smoothness (`C¹`) of the quadratic coupling term
`z ↦ (β / 2) * ‖L z.fst - z.snd‖ ^ 2` on `WithLp 2 (H₁ × H₂)`. -/
theorem contDiff_quad_comp_sub (L : H₁ →L[ℝ] H₂) (β : ℝ) :
    ContDiff ℝ 1 (fun z : WithLp 2 (H₁ × H₂) ↦ (β / 2) * ‖L z.fst - z.snd‖ ^ 2) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ (E := H₂)).comp (quadDiffLin L).contDiff)

end QuadraticCouplingSmooth

section QuadraticCouplingKL

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Exact Fréchet derivative of the quadratic coupling term
`z ↦ (β / 2) * ‖L z.fst - z.snd‖ ^ 2` on `WithLp 2 (H₁ × H₂)`. -/
theorem fderiv_quad_comp_sub (L : H₁ →L[ℝ] H₂) (β : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    fderiv ℝ (fun w : WithLp 2 (H₁ × H₂) ↦ (β / 2) * ‖L w.fst - w.snd‖ ^ 2) z =
      innerSL ℝ (WithLp.toLp 2 (β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd)))) := by
  have h2 : HasFDerivAt (fun w : WithLp 2 (H₁ × H₂) ↦ ‖L w.fst - w.snd‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ (quadDiffLin L z)).comp (quadDiffLin L))) z :=
    (quadDiffLin L).hasFDerivAt.norm_sq
  have h3 : HasFDerivAt (fun w : WithLp 2 (H₁ × H₂) ↦ (β / 2) * ‖L w.fst - w.snd‖ ^ 2)
      ((β / 2) • ((2 : ℕ) • ((innerSL ℝ (quadDiffLin L z)).comp (quadDiffLin L)))) z :=
    h2.const_mul (β / 2)
  rw [h3.fderiv]
  ext w
  rw [innerSL_prodLp_eq]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, quadDiffLin_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  rw [real_inner_smul_left, inner_neg_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
  ring

/-- Exact limiting subdifferential characterization for the quadratically coupled functional
`z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` on `WithLp 2 (H₁ × H₂)`. -/
theorem mem_limitingSubdiff_add_quad_comp_sub_iff
    {f : H₁ → EReal} {L : H₁ →L[ℝ] H₂} {β : ℝ}
    {z : WithLp 2 (H₁ × H₂)} {ξ : WithLp 2 (H₁ × H₂) →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff
        (fun w : WithLp 2 (H₁ × H₂) ↦
          f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) z ↔
      ∃ v : H₁, innerSL ℝ v ∈ limitingSubdiff f z.fst ∧
        ξ = innerSL ℝ
          (WithLp.toLp 2 (v + β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd)))) := by
  let q : WithLp 2 (H₁ × H₂) → ℝ := fun w ↦ (β / 2) * ‖L w.fst - w.snd‖ ^ 2
  have hq : ContDiffAt ℝ 1 q z := (contDiff_quad_comp_sub L β).contDiffAt
  let inlLp : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
      H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp (ContinuousLinearMap.inl ℝ H₁ H₂)
  let inrLp : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
      H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp (ContinuousLinearMap.inr ℝ H₁ H₂)
  rw [mem_limitingSubdiff_withLp_fst_add_coe_iff hq, fderiv_quad_comp_sub L β z]
  constructor
  · rintro ⟨h1, h2⟩
    let ζ₁ : H₁ →L[ℝ] ℝ := (ξ - innerSL ℝ
      (WithLp.toLp 2 (β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd))))).comp inlLp
    let v : H₁ := (InnerProductSpace.toDual ℝ H₁).symm ζ₁
    have hv_eq : innerSL ℝ v = ζ₁ := by
      ext x
      simp only [v, innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    refine ⟨v, hv_eq.symm ▸ h1, ?_⟩
    ext w
    have hsplit : w = inlLp w.fst + inrLp w.snd := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).injective
      ext <;> simp [inlLp, inrLp]
    have hw1 : ξ (inlLp w.fst) = ⟪v + β • L.adjoint (L z.fst - z.snd), w.fst⟫ := by
      have hz1 : ζ₁ w.fst = ξ (inlLp w.fst) -
          (innerSL ℝ (WithLp.toLp 2 (β • L.adjoint (L z.fst - z.snd),
            -(β • (L z.fst - z.snd))))) (inlLp w.fst) := rfl
      have hsub1 : (innerSL ℝ (WithLp.toLp 2 (β • L.adjoint (L z.fst - z.snd),
          -(β • (L z.fst - z.snd))))) (inlLp w.fst) =
          ⟪β • L.adjoint (L z.fst - z.snd), w.fst⟫ := by
        simp [inlLp, WithLp.prod_inner_apply]
      have hv1 : ⟪v, w.fst⟫ = ζ₁ w.fst := by
        simpa [innerSL_apply_apply] using congrArg (· w.fst) hv_eq
      rw [inner_add_left, hv1, hz1, hsub1]
      ring
    have hw2 : ξ (inrLp w.snd) = ⟪-(β • (L z.fst - z.snd)), w.snd⟫ := by
      have hcomp : (innerSL ℝ (WithLp.toLp 2
          (β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd))))).comp inrLp =
          innerSL ℝ (-(β • (L z.fst - z.snd))) :=
        innerSL_prodLp_comp_inr _ _
      have h2' := congrArg (· w.snd) (h2.trans hcomp)
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h2'
      exact h2'
    calc ξ w = ξ (inlLp w.fst + inrLp w.snd) := by rw [← hsplit]
      _ = ξ (inlLp w.fst) + ξ (inrLp w.snd) := ξ.map_add _ _
      _ = ⟪v + β • L.adjoint (L z.fst - z.snd), w.fst⟫ +
            ⟪-(β • (L z.fst - z.snd)), w.snd⟫ := by rw [hw1, hw2]
      _ = innerSL ℝ (WithLp.toLp 2
            (v + β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd)))) w :=
          (innerSL_prodLp_eq _ _ w).symm
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · have hsub : (innerSL ℝ (WithLp.toLp 2
          (v + β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd)))) -
          innerSL ℝ (WithLp.toLp 2
            (β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd))))).comp inlLp =
          innerSL ℝ v := by
        ext h₁
        simp only [ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply]
        have h1 := congrArg (· h₁)
          (innerSL_prodLp_comp_inl (v + β • L.adjoint (L z.fst - z.snd)) (-(β • (L z.fst - z.snd))))
        have h2 := congrArg (· h₁)
          (innerSL_prodLp_comp_inl (β • L.adjoint (L z.fst - z.snd)) (-(β • (L z.fst - z.snd))))
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h1 h2
        rw [show ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm : H₁ × H₂ →L[ℝ]
            WithLp 2 (H₁ × H₂)) (ContinuousLinearMap.inl ℝ H₁ H₂ h₁) = inlLp h₁ from rfl] at h1 h2
        rw [h1, h2, inner_add_left]
        ring
      rwa [hsub]
    · rw [innerSL_prodLp_comp_inr, innerSL_prodLp_comp_inr]

/-- **Quadratic dual-norm coercivity bound** (Li–Pong 2018, Theorem 3.6):
`‖innerSL ℝ (WithLp.toLp 2 (v + β • L†(L x - y), -(β • (L x - y))))‖ ^ 2` is bounded below by
`(1 / (2 + 2 * ‖L‖ ^ 2)) * ‖v‖ ^ 2 + (β ^ 2 / 2) * ‖L x - y‖ ^ 2`. -/
theorem sq_norm_innerSL_prodLp_add_adjoint_ge
    (L : H₁ →L[ℝ] H₂) (β : ℝ) (v x : H₁) (y : H₂) :
    (1 / (2 + 2 * ‖L‖ ^ 2)) * ‖v‖ ^ 2 + (β ^ 2 / 2) * ‖L x - y‖ ^ 2 ≤
      ‖innerSL ℝ (WithLp.toLp 2 (v + β • L.adjoint (L x - y), -(β • (L x - y))))‖ ^ 2 := by
  let w : H₁ := β • L.adjoint (L x - y)
  let lam : ℝ := 1 / (2 + 2 * ‖L‖ ^ 2)
  have hden1 : 0 < 2 + 2 * ‖L‖ ^ 2 := by positivity
  have hden2 : 0 < 1 + 2 * ‖L‖ ^ 2 := by positivity
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_lt1 : lam < 1 := by
    dsimp [lam]; rw [div_lt_one hden1]; linarith [sq_nonneg ‖L‖]
  have h1lam_eq : 1 - lam = (1 + 2 * ‖L‖ ^ 2) / (2 + 2 * ‖L‖ ^ 2) := by
    dsimp [lam]; field_simp [hden1.ne']; ring
  have hratio : lam / (1 - lam) = 1 / (1 + 2 * ‖L‖ ^ 2) := by
    rw [h1lam_eq]; dsimp [lam]; field_simp [hden1.ne', hden2.ne']
  have hweighted : lam * ‖v‖ ^ 2 - (1 / (1 + 2 * ‖L‖ ^ 2)) * ‖w‖ ^ 2 ≤ ‖v + w‖ ^ 2 := by
    have h := weighted_rpow_sub_le_norm_add_rpow (a := v) (b := w) (p := 2) (lam := lam)
      (by norm_num) ⟨hlam_pos, hlam_lt1⟩
    rw [hratio, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h
    exact_mod_cast h
  have hw_norm : ‖w‖ ≤ |β| * ‖L‖ * ‖L x - y‖ := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc ‖L.adjoint (L x - y)‖ ≤ ‖L.adjoint‖ * ‖L x - y‖ := L.adjoint.le_opNorm _
      _ = ‖L‖ * ‖L x - y‖ := by rw [LinearIsometryEquiv.norm_map]
  have hw_sq : ‖w‖ ^ 2 ≤ β ^ 2 * ‖L‖ ^ 2 * ‖L x - y‖ ^ 2 := by
    calc ‖w‖ ^ 2 ≤ (|β| * ‖L‖ * ‖L x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
      _ = β ^ 2 * ‖L‖ ^ 2 * ‖L x - y‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have hcoeff : (1 / 2 : ℝ) ≤ 1 - ‖L‖ ^ 2 / (1 + 2 * ‖L‖ ^ 2) := by
    rw [le_sub_iff_add_le]
    have hdiv : ‖L‖ ^ 2 / (1 + 2 * ‖L‖ ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden2]
      linarith [sq_nonneg ‖L‖]
    linarith
  have hterm2 : ‖-(β • (L x - y))‖ ^ 2 = β ^ 2 * ‖L x - y‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [innerSL_apply_norm, sq_norm_prodLp_toLp, hterm2]
  calc lam * ‖v‖ ^ 2 + (β ^ 2 / 2) * ‖L x - y‖ ^ 2
      = lam * ‖v‖ ^ 2 + (1 / 2) * (β ^ 2 * ‖L x - y‖ ^ 2) := by ring
    _ ≤ lam * ‖v‖ ^ 2 + (1 - ‖L‖ ^ 2 / (1 + 2 * ‖L‖ ^ 2)) * (β ^ 2 * ‖L x - y‖ ^ 2) := by
        gcongr
    _ = lam * ‖v‖ ^ 2 - (1 / (1 + 2 * ‖L‖ ^ 2)) * (β ^ 2 * ‖L‖ ^ 2 * ‖L x - y‖ ^ 2) +
          β ^ 2 * ‖L x - y‖ ^ 2 := by ring
    _ ≤ lam * ‖v‖ ^ 2 - (1 / (1 + 2 * ‖L‖ ^ 2)) * ‖w‖ ^ 2 + β ^ 2 * ‖L x - y‖ ^ 2 := by
        gcongr
    _ ≤ ‖v + w‖ ^ 2 + β ^ 2 * ‖L x - y‖ ^ 2 := add_le_add hweighted le_rfl

/-- **Quadratic coupling Łojasiewicz `1 / 2` transfer at `(x₀, L x₀)`** (Li–Pong 2018,
Theorem 3.6): if `0 < β`, `θ ∈ Set.Icc 0 (1 / 2)`, and `HasTwoSidedLojasiewiczAt f x₀ θ`, then
`z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` satisfies `HasTwoSidedLojasiewiczAt` at
`WithLp.toLp 2 (x₀, L x₀)` with exponent `1 / 2`. -/
theorem hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_hasTwoSidedLojasiewiczAt
    {f : H₁ → EReal} {L : H₁ →L[ℝ] H₂} {β : ℝ} (hβ : 0 < β)
    {x₀ : H₁} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hf : HasTwoSidedLojasiewiczAt f x₀ θ) :
    HasTwoSidedLojasiewiczAt
      (fun z : WithLp 2 (H₁ × H₂) ↦
        f z.fst + (((β / 2) * ‖L z.fst - z.snd‖ ^ 2 : ℝ) : EReal))
      (WithLp.toLp 2 (x₀, L x₀)) (1 / 2) := by
  let Ψ : WithLp 2 (H₁ × H₂) → EReal :=
    fun z ↦ f z.fst + (((β / 2) * ‖L z.fst - z.snd‖ ^ 2 : ℝ) : EReal)
  have hf_half : HasTwoSidedLojasiewiczAt f x₀ (1 / 2) :=
    hf.mono_exponent hθ.2 (by norm_num)
  obtain ⟨_, hf_bot, hf_top, U₀, hU₀, η₀, hη₀, c₀, hc₀, hf_kl⟩ :=
    hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.1 hf_half
  let z₀ : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (x₀, L x₀)
  have hz₀_eq : Ψ z₀ = f x₀ := by
    simp [Ψ, z₀, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, add_zero]
  have hz₀_bot : Ψ z₀ ≠ ⊥ := hz₀_eq ▸ hf_bot
  have hz₀_top : Ψ z₀ ≠ ⊤ := hz₀_eq ▸ hf_top
  have hfst_cont : Continuous (fun z : WithLp 2 (H₁ × H₂) ↦ z.fst) :=
    ((ContinuousLinearMap.fst ℝ H₁ H₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂ :
        WithLp 2 (H₁ × H₂) →L[ℝ] H₁ × H₂)).continuous
  have hU₁ : {z : WithLp 2 (H₁ × H₂) | z.fst ∈ U₀} ∈ 𝓝 z₀ :=
    (hfst_cont.continuousAt (x := z₀)).preimage_mem_nhds hU₀
  have hq_cont : Continuous (fun z : WithLp 2 (H₁ × H₂) ↦ (β / 2) * ‖L z.fst - z.snd‖ ^ 2) :=
    (contDiff_quad_comp_sub L β).continuous
  have hq_z₀ : (β / 2) * ‖L z₀.fst - z₀.snd‖ ^ 2 = 0 := by simp [z₀]
  have hU₂ : {z : WithLp 2 (H₁ × H₂) | (β / 2) * ‖L z.fst - z.snd‖ ^ 2 < η₀ / 2} ∈ 𝓝 z₀ := by
    change (fun z : WithLp 2 (H₁ × H₂) ↦ (β / 2) * ‖L z.fst - z.snd‖ ^ 2) ⁻¹' Iio (η₀ / 2) ∈
      𝓝 z₀
    exact (hq_cont.continuousAt (x := z₀)).preimage_mem_nhds
      (by rw [hq_z₀]; exact Iio_mem_nhds (half_pos hη₀))
  let A : ℝ := 1 / (2 + 2 * ‖L‖ ^ 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let m : ℝ := min (A * c₀ ^ 2) β
  have hm_pos : 0 < m := lt_min (mul_pos hA_pos (sq_pos_of_pos hc₀)) hβ
  let c : ℝ := Real.sqrt m
  have hc_pos : 0 < c := Real.sqrt_pos.2 hm_pos
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨⟨by norm_num, by norm_num⟩, hz₀_bot, hz₀_top,
    {z | z.fst ∈ U₀} ∩ {z | (β / 2) * ‖L z.fst - z.snd‖ ^ 2 < η₀ / 2}, Filter.inter_mem hU₁ hU₂,
    η₀ / 2, half_pos hη₀, c, hc_pos, fun z hz hz_bot hz_top hz_pos hz_lt ξ hξ ↦ ?_⟩
  have hx_bot : f z.fst ≠ ⊥ := fun h ↦ hz_bot (by rw [h, EReal.bot_add])
  have hx_top : f z.fst ≠ ⊤ := fun h ↦ hz_top (by rw [h, EReal.top_add_coe])
  have hΨ_real : (Ψ z).toReal = (f z.fst).toReal + (β / 2) * ‖L z.fst - z.snd‖ ^ 2 := by
    dsimp only [Ψ]
    rw [EReal.toReal_add hx_top hx_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  have hdiff_eq : (Ψ z).toReal - (Ψ z₀).toReal =
      ((f z.fst).toReal - (f x₀).toReal) + (β / 2) * ‖L z.fst - z.snd‖ ^ 2 := by
    rw [hΨ_real, hz₀_eq]; ring
  have hq_nn : 0 ≤ (β / 2) * ‖L z.fst - z.snd‖ ^ 2 := by positivity
  have hfx_lt : |(f z.fst).toReal - (f x₀).toReal| < η₀ := by
    have hsub_eq : (f z.fst).toReal - (f x₀).toReal =
        ((Ψ z).toReal - (Ψ z₀).toReal) - (β / 2) * ‖L z.fst - z.snd‖ ^ 2 := by linarith
    calc |(f z.fst).toReal - (f x₀).toReal|
        ≤ |(Ψ z).toReal - (Ψ z₀).toReal| + |(β / 2) * ‖L z.fst - z.snd‖ ^ 2| := by
            rw [hsub_eq]; exact abs_sub _ _
      _ = |(Ψ z).toReal - (Ψ z₀).toReal| + (β / 2) * ‖L z.fst - z.snd‖ ^ 2 := by
            rw [abs_of_nonneg hq_nn]
      _ < η₀ / 2 + η₀ / 2 := add_lt_add hz_lt hz.2
      _ = η₀ := add_halves η₀
  obtain ⟨v, hv_mem, rfl⟩ := mem_limitingSubdiff_add_quad_comp_sub_iff.1 hξ
  have hv_sq : c₀ ^ 2 * |(f z.fst).toReal - (f x₀).toReal| ≤ ‖v‖ ^ 2 := by
    rcases eq_or_lt_of_le (abs_nonneg ((f z.fst).toReal - (f x₀).toReal)) with h0 | hpos
    · rw [← h0, mul_zero]; exact sq_nonneg _
    · have hv_bound := hf_kl z.fst hz.1 hx_bot hx_top hpos hfx_lt (innerSL ℝ v) hv_mem
      rw [innerSL_apply_norm, ← Real.sqrt_eq_rpow] at hv_bound
      have hsq := pow_le_pow_left₀ (mul_nonneg hc₀.le (Real.sqrt_nonneg _)) hv_bound 2
      rwa [mul_pow, Real.sq_sqrt hpos.le] at hsq
  have hnorm_sq : m * |(Ψ z).toReal - (Ψ z₀).toReal| ≤
      ‖innerSL ℝ (WithLp.toLp 2
        (v + β • L.adjoint (L z.fst - z.snd), -(β • (L z.fst - z.snd))))‖ ^ 2 := by
    have hcoerc := sq_norm_innerSL_prodLp_add_adjoint_ge L β v z.fst z.snd
    have h1 : m * |(f z.fst).toReal - (f x₀).toReal| ≤ A * ‖v‖ ^ 2 := by
      calc m * |(f z.fst).toReal - (f x₀).toReal|
          ≤ (A * c₀ ^ 2) * |(f z.fst).toReal - (f x₀).toReal| :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
        _ = A * (c₀ ^ 2 * |(f z.fst).toReal - (f x₀).toReal|) := by ring
        _ ≤ A * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hv_sq hA_pos.le
    have h2 : m * ((β / 2) * ‖L z.fst - z.snd‖ ^ 2) ≤ (β ^ 2 / 2) * ‖L z.fst - z.snd‖ ^ 2 := by
      calc m * ((β / 2) * ‖L z.fst - z.snd‖ ^ 2)
          ≤ β * ((β / 2) * ‖L z.fst - z.snd‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hq_nn
        _ = (β ^ 2 / 2) * ‖L z.fst - z.snd‖ ^ 2 := by ring
    have htri : |(Ψ z).toReal - (Ψ z₀).toReal| ≤
        |(f z.fst).toReal - (f x₀).toReal| + (β / 2) * ‖L z.fst - z.snd‖ ^ 2 := by
      rw [hdiff_eq]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hq_nn])
    calc m * |(Ψ z).toReal - (Ψ z₀).toReal|
        ≤ m * (|(f z.fst).toReal - (f x₀).toReal| + (β / 2) * ‖L z.fst - z.snd‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htri hm_pos.le
      _ = m * |(f z.fst).toReal - (f x₀).toReal| + m * ((β / 2) * ‖L z.fst - z.snd‖ ^ 2) := by
            ring
      _ ≤ A * ‖v‖ ^ 2 + (β ^ 2 / 2) * ‖L z.fst - z.snd‖ ^ 2 := add_le_add h1 h2
      _ ≤ _ := hcoerc
  rw [← Real.sqrt_eq_rpow]
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_mul hm_pos.le, Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **Pointwise quadratic coupling Łojasiewicz `1 / 2` theorem** (Li–Pong 2018, Theorem 3.6):
at any `z₀ : WithLp 2 (H₁ × H₂)` where `f z₀.fst` is finite, if `0 < β` and
`(0 : H₁ →L[ℝ] ℝ) ∈ limitingSubdiff f z₀.fst → HasTwoSidedLojasiewiczAt f z₀.fst (1 / 2)`,
then `z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` satisfies `HasTwoSidedLojasiewiczAt` at `z₀`
with exponent `1 / 2`. -/
theorem hasTwoSidedLojasiewiczAt_add_quad_comp_sub_at
    {f : H₁ → EReal} {L : H₁ →L[ℝ] H₂} {β : ℝ} (hβ : 0 < β)
    {z₀ : WithLp 2 (H₁ × H₂)} (hbot : f z₀.fst ≠ ⊥) (htop : f z₀.fst ≠ ⊤)
    (hcrit : (0 : H₁ →L[ℝ] ℝ) ∈ limitingSubdiff f z₀.fst →
      HasTwoSidedLojasiewiczAt f z₀.fst (1 / 2)) :
    HasTwoSidedLojasiewiczAt
      (fun z : WithLp 2 (H₁ × H₂) ↦
        f z.fst + (((β / 2) * ‖L z.fst - z.snd‖ ^ 2 : ℝ) : EReal)) z₀ (1 / 2) := by
  let Ψ : WithLp 2 (H₁ × H₂) → EReal :=
    fun z ↦ f z.fst + (((β / 2) * ‖L z.fst - z.snd‖ ^ 2 : ℝ) : EReal)
  have hΨ_bot : Ψ z₀ ≠ ⊥ := by
    dsimp only [Ψ]; exact EReal.add_ne_bot_iff.2 ⟨hbot, EReal.coe_ne_bot _⟩
  have hΨ_top : Ψ z₀ ≠ ⊤ := EReal.add_ne_top htop (EReal.coe_ne_top _)
  by_cases h0 : (0 : WithLp 2 (H₁ × H₂) →L[ℝ] ℝ) ∈ limitingSubdiff Ψ z₀
  · obtain ⟨v, hv_mem, h0_eq⟩ := mem_limitingSubdiff_add_quad_comp_sub_iff.1 h0
    have hzero_vec : WithLp.toLp 2
        (v + β • L.adjoint (L z₀.fst - z₀.snd), -(β • (L z₀.fst - z₀.snd))) = 0 :=
      (innerSL_inj (𝕜 := ℝ)).1 (by simpa using h0_eq.symm)
    have hfst_zero : v + β • L.adjoint (L z₀.fst - z₀.snd) = 0 :=
      congrArg Prod.fst (congrArg WithLp.ofLp hzero_vec)
    have hsnd_zero : -(β • (L z₀.fst - z₀.snd)) = 0 :=
      congrArg Prod.snd (congrArg WithLp.ofLp hzero_vec)
    have hsub_zero : L z₀.fst - z₀.snd = 0 := by
      rw [neg_eq_zero, smul_eq_zero] at hsnd_zero
      exact hsnd_zero.resolve_left hβ.ne'
    have hz₀_snd : z₀.snd = L z₀.fst := (sub_eq_zero.1 hsub_zero).symm
    have hv_zero : v = 0 := by
      rw [hsub_zero, map_zero, smul_zero, add_zero] at hfst_zero
      exact hfst_zero
    have hf0 : (0 : H₁ →L[ℝ] ℝ) ∈ limitingSubdiff f z₀.fst := by
      simpa [hv_zero] using hv_mem
    have hz₀_eq : z₀ = WithLp.toLp 2 (z₀.fst, L z₀.fst) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).injective
      ext <;> simp [hz₀_snd]
    rw [hz₀_eq]
    exact hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_hasTwoSidedLojasiewiczAt
      hβ ⟨by norm_num, le_rfl⟩ (hcrit hf0)
  · exact hasTwoSidedLojasiewiczAt_of_zero_notMem_limitingSubdiff
      hΨ_bot hΨ_top h0 ⟨by norm_num, by norm_num⟩

/-- At every point `z` where the limiting subdifferential of
`z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` is nonempty, it satisfies
`HasTwoSidedLojasiewiczAt` with exponent `1 / 2`, provided `0 < β` and every critical point of
`f` satisfies `HasTwoSidedLojasiewiczAt f x (1 / 2)`. -/
theorem hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_nonempty
    {f : H₁ → EReal} {L : H₁ →L[ℝ] H₂} {β : ℝ} (hβ : 0 < β)
    (hcrit : ∀ x : H₁, (0 : H₁ →L[ℝ] ℝ) ∈ limitingSubdiff f x →
      HasTwoSidedLojasiewiczAt f x (1 / 2))
    {z : WithLp 2 (H₁ × H₂)}
    (hne : (limitingSubdiff (fun w : WithLp 2 (H₁ × H₂) ↦
      f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) z).Nonempty) :
    HasTwoSidedLojasiewiczAt
      (fun w : WithLp 2 (H₁ × H₂) ↦
        f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) z (1 / 2) := by
  obtain ⟨ξ, hξ⟩ := hne
  let Ψ : WithLp 2 (H₁ × H₂) → EReal :=
    fun w ↦ f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)
  have hΨ_bot : Ψ z ≠ ⊥ := ne_bot_of_mem_limitingSubdiff hξ
  have hΨ_top : Ψ z ≠ ⊤ := ne_top_of_mem_limitingSubdiff hξ
  have hbot : f z.fst ≠ ⊥ := fun h ↦
    hΨ_bot (by change f z.fst + _ = ⊥; rw [h, EReal.bot_add])
  have htop : f z.fst ≠ ⊤ := fun h ↦
    hΨ_top (by change f z.fst + _ = ⊤; rw [h, EReal.top_add_coe])
  exact hasTwoSidedLojasiewiczAt_add_quad_comp_sub_at hβ hbot htop (hcrit z.fst)

/-- **Global two-sided KL property for separable quadratic coupling perturbations** (Li–Pong 2018,
Theorem 3.6): if `0 < β` and every critical point of `f` has `HasTwoSidedLojasiewiczAt f x (1 / 2)`,
then `z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` is a `IsTwoSidedKLFun`. -/
theorem isTwoSidedKLFun_add_quad_comp_sub
    {f : H₁ → EReal} {L : H₁ →L[ℝ] H₂} {β : ℝ} (hβ : 0 < β)
    (hcrit : ∀ x : H₁, (0 : H₁ →L[ℝ] ℝ) ∈ limitingSubdiff f x →
      HasTwoSidedLojasiewiczAt f x (1 / 2)) :
    IsTwoSidedKLFun
      (fun w : WithLp 2 (H₁ × H₂) ↦
        f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) :=
  fun _ hne ↦
    (hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_nonempty hβ hcrit hne).hasLocalTwoSidedKLAt

/-- **Global one-sided subdifferential KL property for separable quadratic coupling perturbations**:
if `0 < β` and every critical point of `f` has `HasTwoSidedLojasiewiczAt f x (1 / 2)`, then
`z ↦ f z.fst + (β / 2) * ‖L z.fst - z.snd‖ ^ 2` is an `IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_add_quad_comp_sub
    {f : H₁ → EReal} {L : H₁ →L[ℝ] H₂} {β : ℝ} (hβ : 0 < β)
    (hcrit : ∀ x : H₁, (0 : H₁ →L[ℝ] ℝ) ∈ limitingSubdiff f x →
      HasTwoSidedLojasiewiczAt f x (1 / 2)) :
    IsSubdiffKLFun
      (fun w : WithLp 2 (H₁ × H₂) ↦
        f w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) :=
  (isTwoSidedKLFun_add_quad_comp_sub hβ hcrit).isSubdiffKLFun

end QuadraticCouplingKL

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for finite pointwise minimum KL transfer: `min (x ^ 2) ((x - 2) ^ 2)` has
critical point `0` and satisfies both `HasTwoSidedLojasiewiczAt _ 0 (1 / 2)` and
`HasSubdiffLojasiewiczAt _ 0 (1 / 2)`. -/
theorem exists_nontrivial_hasTwoSidedLojasiewiczAt_iInf :
    ∃ (f : Fin 2 → ℝ → EReal) (x₀ : ℝ),
      (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) x₀ ∧
        HasTwoSidedLojasiewiczAt (fun x ↦ ⨅ i, f i x) x₀ (1 / 2) ∧
        HasSubdiffLojasiewiczAt (fun x ↦ ⨅ i, f i x) x₀ (1 / 2) := by
  let f : Fin 2 → ℝ → EReal := fun i x ↦
    if i = 0 then ((x ^ 2 : ℝ) : EReal) else (((x - 2) ^ 2 : ℝ) : EReal)
  have hf0_eq : f 0 = fun x ↦ ((x ^ 2 : ℝ) : EReal) := by ext x; simp [f]
  have hf1_eq : f 1 = fun x ↦ (((x - 2) ^ 2 : ℝ) : EReal) := by ext x; simp [f]
  have hcont_f : ∀ i : Fin 2, Continuous (f i) := by
    intro i
    fin_cases i
    · exact hf0_eq ▸ continuous_coe_real_ereal.comp (continuous_id.pow 2)
    · change Continuous (f 1)
      exact hf1_eq ▸ continuous_coe_real_ereal.comp ((continuous_id.sub continuous_const).pow 2)
  have hlsc : ∀ i : Fin 2, ∀ᶠ y in 𝓝 (0 : ℝ), LowerSemicontinuousAt (f i) y := fun i ↦
    Eventually.of_forall fun y ↦ (hcont_f i).lowerSemicontinuous y
  have hiInf_coe : ∀ x : ℝ, (⨅ i : Fin 2, f i x) = ((min (x ^ 2) ((x - 2) ^ 2) : ℝ) : EReal) := by
    intro x
    refine le_antisymm ?_ (le_iInf fun i ↦ ?_)
    · rcases le_total (x ^ 2) ((x - 2) ^ 2) with h | h
      · rw [min_eq_left h]
        exact iInf_le (fun i ↦ f i x) 0
      · rw [min_eq_right h]
        exact iInf_le (fun i ↦ f i x) 1
    · fin_cases i
      · change ((min (x ^ 2) ((x - 2) ^ 2) : ℝ) : EReal) ≤ f 0 x
        rw [hf0_eq]
        exact EReal.coe_le_coe_iff.2 (min_le_left _ _)
      · change ((min (x ^ 2) ((x - 2) ^ 2) : ℝ) : EReal) ≤ f 1 x
        rw [hf1_eq]
        exact EReal.coe_le_coe_iff.2 (min_le_right _ _)
  have hreal_eq : ∀ x : ℝ, (⨅ i : Fin 2, f i x).toReal = min (x ^ 2) ((x - 2) ^ 2) := fun x ↦ by
    rw [hiInf_coe x, EReal.toReal_coe]
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ (⨅ i : Fin 2, f i x).toReal)
      {x : ℝ | (⨅ i : Fin 2, f i x) ≠ ⊤} 0 := by
    have hc : Continuous (fun x : ℝ ↦ min (x ^ 2) ((x - 2) ^ 2)) :=
      (continuous_id.pow 2).min ((continuous_id.sub continuous_const).pow 2)
    exact ((hc.continuousAt (x := 0)).congr (Eventually.of_forall fun x ↦
      (hreal_eq x).symm)).continuousWithinAt
  have hact0 : ∀ i : Fin 2, f i 0 = ⨅ j, f j 0 → i = 0 := by
    intro i hi
    fin_cases i
    · rfl
    · have h0 : f 1 0 ≤ f 0 0 := hi.symm ▸ iInf_le (fun j ↦ f j 0) 0
      rw [hf0_eq, hf1_eq] at h0
      rw [EReal.coe_le_coe_iff] at h0
      norm_num at h0
  have hf0_kl : HasTwoSidedLojasiewiczAt (f 0) 0 (1 / 2) := by
    rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ 2) y := fun y ↦
      (contDiff_id.pow 2).contDiffAt
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num, fun y _ _ _ _ _ ξ hξ ↦ ?_⟩
    rw [hf0_eq, limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y),
      Set.mem_singleton_iff] at hξ
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have hξ1 : ξ 1 = 2 * y := by rw [hξ, hderiv.hasFDerivAt.fderiv]; simp
    have hnorm : 2 * |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    have hrpow : |(f 0 y).toReal - (f 0 0).toReal| ^ (1 / 2 : ℝ) = |y| := by
      rw [hf0_eq]
      change |(((y ^ 2 : ℝ) : EReal).toReal) - (((0 ^ 2 : ℝ) : EReal).toReal)| ^ (1 / 2 : ℝ) = |y|
      rw [EReal.toReal_coe, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        abs_of_nonneg (sq_nonneg y), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rwa [hrpow]
  have hkl : HasTwoSidedLojasiewiczAt (fun x ↦ ⨅ i, f i x) 0 (1 / 2) :=
    hasTwoSidedLojasiewiczAt_iInf_of_forall_mem_active hlsc hcont fun i hi ↦ by
      rw [hact0 i hi]; exact hf0_kl
  have hcrit : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) 0 := by
    refine zero_mem_limitingSubdiff_of_isMinOn hkl.2.1 hkl.2.2.1 Filter.univ_mem fun x _ ↦ ?_
    change (⨅ i, f i 0) ≤ (⨅ i, f i x)
    rw [hiInf_coe 0, hiInf_coe x, EReal.coe_le_coe_iff]
    simp only [zero_pow two_ne_zero, zero_sub, even_two, Even.neg_pow,
      min_eq_left (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
    exact le_min (sq_nonneg x) (sq_nonneg (x - 2))
  exact ⟨f, 0, hcrit, hkl, hkl.hasSubdiffLojasiewiczAt (by norm_num)⟩

/-- Positive witness for separable quadratic coupling KL transfer:
`z ↦ z.fst ^ 2 + (1 / 2) * (z.fst - z.snd) ^ 2` on `WithLp 2 (ℝ × ℝ)` has critical point `0`,
satisfies `HasTwoSidedLojasiewiczAt _ 0 (1 / 2)`, and is both `IsTwoSidedKLFun` and
`IsSubdiffKLFun`. -/
theorem exists_nontrivial_isTwoSidedKLFun_add_quad_comp_sub :
    ∃ Ψ : WithLp 2 (ℝ × ℝ) → EReal,
      (∀ z : WithLp 2 (ℝ × ℝ),
        Ψ z = (((z.fst ^ 2 + (1 / 2) * (z.fst - z.snd) ^ 2) : ℝ) : EReal)) ∧
      (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) ∈ limitingSubdiff Ψ 0 ∧
      HasTwoSidedLojasiewiczAt Ψ 0 (1 / 2) ∧
      IsTwoSidedKLFun Ψ ∧
      IsSubdiffKLFun Ψ := by
  let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let Ψ : WithLp 2 (ℝ × ℝ) → EReal :=
    fun z ↦ f z.fst + ((((1 : ℝ) / 2) * ‖L z.fst - z.snd‖ ^ 2 : ℝ) : EReal)
  have hf_cd : ∀ x : ℝ, ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ 2) x := fun x ↦
    (contDiff_id.pow 2).contDiffAt
  have hf_crit : ∀ x : ℝ, (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff f x →
      HasTwoSidedLojasiewiczAt f x (1 / 2) := by
    intro x hx
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hf_cd x), Set.mem_singleton_iff] at hx
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hx0 : x = 0 := by
      have h1 : 2 * x = 0 := by simpa [hderiv.hasFDerivAt.fderiv] using congrArg (· (1 : ℝ)) hx.symm
      linarith
    subst hx0
    rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num, fun y _ _ _ _ _ ξ hξ ↦ ?_⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hf_cd y), Set.mem_singleton_iff] at hξ
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have hξ1 : ξ 1 = 2 * y := by rw [hξ, hd.hasFDerivAt.fderiv]; simp
    have hnorm : 2 * |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    have hrpow : |(f y).toReal - (f 0).toReal| ^ (1 / 2 : ℝ) = |y| := by
      dsimp only [f]
      rw [EReal.toReal_coe, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        abs_of_nonneg (sq_nonneg y), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rwa [hrpow]
  have hΨ_eq : ∀ z : WithLp 2 (ℝ × ℝ),
      Ψ z = (((z.fst ^ 2 + (1 / 2) * (z.fst - z.snd) ^ 2) : ℝ) : EReal) := fun z ↦ by
    simp [Ψ, f, L, Real.norm_eq_abs, sq_abs, EReal.coe_add]
  have h0_mem : (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) ∈ limitingSubdiff Ψ 0 := by
    refine zero_mem_limitingSubdiff_of_isMinOn
      (by rw [hΨ_eq]; exact EReal.coe_ne_bot _)
      (by rw [hΨ_eq]; exact EReal.coe_ne_top _) Filter.univ_mem fun z _ ↦ ?_
    change Ψ 0 ≤ Ψ z
    rw [hΨ_eq 0, hΨ_eq z, EReal.coe_le_coe_iff]
    have h0fst : (0 : WithLp 2 (ℝ × ℝ)).fst = 0 := rfl
    have h0snd : (0 : WithLp 2 (ℝ × ℝ)).snd = 0 := rfl
    rw [h0fst, h0snd]
    norm_num
    positivity
  have hkl_fun : IsTwoSidedKLFun Ψ :=
    isTwoSidedKLFun_add_quad_comp_sub (f := f) (L := L) (β := 1) zero_lt_one hf_crit
  have hkl_0 : HasTwoSidedLojasiewiczAt Ψ 0 (1 / 2) :=
    hasTwoSidedLojasiewiczAt_add_quad_comp_sub_of_nonempty
      (f := f) (L := L) (β := 1) zero_lt_one hf_crit (z := 0) ⟨0, h0_mem⟩
  exact ⟨Ψ, hΨ_eq, h0_mem, hkl_0, hkl_fun, hkl_fun.isSubdiffKLFun⟩

/-- Negative sharpness witness showing `LowerSemicontinuousAt` cannot be dropped in
`limitingSubdiff_iInf_subset_of_lowerSemicontinuousAt`: there exist everywhere-finite functionals
`f : Fin 2 → ℝ → EReal` and `ξ ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) 0` such that `ξ` belongs
to `limitingSubdiff (f i) 0` for no active index `i`. -/
theorem exists_nontrivial_not_limitingSubdiff_iInf_subset_without_lsc :
    ∃ (f : Fin 2 → ℝ → EReal) (ξ : ℝ →L[ℝ] ℝ),
      (∀ i x, f i x ≠ ⊥ ∧ f i x ≠ ⊤) ∧
      ξ ∈ limitingSubdiff (fun x ↦ ⨅ i, f i x) 0 ∧
      ∀ i : Fin 2, f i 0 = (⨅ j, f j 0) → ξ ∉ limitingSubdiff (f i) 0 := by
  let f : Fin 2 → ℝ → EReal := fun i x ↦
    if i = 0 then (if x = 0 then (1 : EReal) else ((-|x| : ℝ) : EReal)) else (0 : EReal)
  have hf0_eq : ∀ x : ℝ, f 0 x = if x = 0 then (1 : EReal) else ((-|x| : ℝ) : EReal) :=
    fun x ↦ by simp [f]
  have hf1_eq : f 1 = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := by ext x; simp [f]
  have hfin : ∀ i x, f i x ≠ ⊥ ∧ f i x ≠ ⊤ := by
    intro i x
    fin_cases i
    · change f 0 x ≠ ⊥ ∧ f 0 x ≠ ⊤
      rw [hf0_eq]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, ← EReal.coe_one]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      · simp [hx, EReal.coe_ne_bot, EReal.coe_ne_top]
    · change f 1 x ≠ ⊥ ∧ f 1 x ≠ ⊤
      rw [hf1_eq]
      simp
  have hiInf_eq : ∀ x : ℝ, (⨅ i : Fin 2, f i x) = ((-|x| : ℝ) : EReal) := by
    intro x
    refine le_antisymm ?_ (le_iInf fun i ↦ ?_)
    · by_cases hx : x = 0
      · subst hx
        exact (iInf_le (fun i ↦ f i 0) 1).trans (by rw [hf1_eq]; simp)
      · exact (iInf_le (fun i ↦ f i x) 0).trans
          (by rw [hf0_eq, ite_eq_right_iff.2 fun h ↦ absurd h hx])
    · fin_cases i
      · change ((-|x| : ℝ) : EReal) ≤ f 0 x
        rw [hf0_eq]
        by_cases hx : x = 0 <;> simp [hx]
      · change ((-|x| : ℝ) : EReal) ≤ f 1 x
        rw [hf1_eq]
        exact EReal.coe_le_coe_iff.2 (neg_nonpos.2 (abs_nonneg x))
  let u : ℕ → ℝ := fun n ↦ (-1 : ℝ) / ((n : ℝ) + 1)
  have hu_neg : ∀ n : ℕ, u n < 0 := fun n ↦ by
    dsimp [u]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have hfre : ∀ n : ℕ, ContinuousLinearMap.id ℝ ℝ ∈
      frechetSubdiff (fun x ↦ ⨅ i : Fin 2, f i x) (u n) := fun n ↦ by
    simp only [hiInf_eq]
    rw [mem_frechetSubdiff_coe_iff]
    intro ε hε
    refine Filter.Eventually.mono (Iio_mem_nhds (hu_neg n)) fun y hy ↦ ?_
    rw [abs_of_neg (hu_neg n), abs_of_neg hy, ContinuousLinearMap.id_apply]
    linarith [mul_nonneg hε.le (norm_nonneg (y - u n))]
  have hval_lim : Tendsto (fun n ↦ (⨅ i : Fin 2, f i (u n)).toReal) atTop
      (𝓝 (⨅ i : Fin 2, f i 0).toReal) := by
    simp only [hiInf_eq, EReal.toReal_coe, abs_zero, neg_zero]
    rw [show (0 : ℝ) = -|0| by simp]
    exact continuous_abs.neg.continuousAt.tendsto.comp hu_lim
  have hmem : ContinuousLinearMap.id ℝ ℝ ∈
      limitingSubdiff (fun x ↦ ⨅ i : Fin 2, f i x) 0 := by
    rw [mem_limitingSubdiff_iff]
    exact ⟨by rw [hiInf_eq]; exact EReal.coe_ne_bot _,
      by rw [hiInf_eq]; exact EReal.coe_ne_top _,
      u, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, hfre, hu_lim, hval_lim, tendsto_const_nhds⟩
  refine ⟨f, ContinuousLinearMap.id ℝ ℝ, hfin, hmem, fun i hi hsub ↦ ?_⟩
  fin_cases i
  · change f 0 0 = (⨅ j, f j 0) at hi
    rw [hiInf_eq, hf0_eq] at hi
    simp at hi
  · change ContinuousLinearMap.id ℝ ℝ ∈ limitingSubdiff (f 1) 0 at hsub
    rw [hf1_eq,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt (contDiff_const (c := (0 : ℝ))).contDiffAt,
      Set.mem_singleton_iff] at hsub
    have h1 := congrArg (· (1 : ℝ)) hsub
    simp at h1

end Witnesses

end VariationalAnalysis
