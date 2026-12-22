/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic

import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Subdifferential.Basic

/-!
# Prox-Convexity Criteria for Convex, Annulus Quadratic, and Nonconvex Functions

This module proves the core verification criteria for prox-convexity (complementing separable
$\ell^2$-product preservation in `PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic`) and
one-dimensional nonconvex criteria and thresholds under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Convex functionals**:
   - On any complete real inner product space, every extended-real functional `h : H → EReal` with
     `∀ y, h y ≠ ⊥`, `∃ y₀ ∈ K, h y₀ ≠ ⊤`, convex real epigraph, and `LowerSemicontinuousOn h K`
     on a closed convex set `K` satisfies `IsProxConvexAtOn 1 β h K Set.univ` (and hence
     `IsProxConvexOn β h K`) for every `β > 0`.
   - Real-valued `[CompleteSpace H]` specialization for `ConvexOn ℝ K g` and
     `LowerSemicontinuousOn g K` on nonempty closed convex `K`.
2. **Positive quadratics on nonconvex annuli**:
   - On any real inner product space `H`, for `0 ≤ c` and nonempty
     `K := {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` (which forces `r₁ ≤ r₂`),
     `x ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)` satisfies `IsProxConvexAtOn 1 β _ K K` and
     `IsProxConvexOn β _ K` for every `β > 0`.
3. **Nonconvex annulus witnesses and 1D criteria**:
   - Nonconvexity of closed annuli `{x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` (`0 < r₁ ≤ r₂`) in any
     nontrivial real normed space (`not_convex_annulus`) and prox-convexity witness in any
     nontrivial real inner product space (`exists_nonconvex_annulus_isProxConvexOn`).
   - Sharp parameter threshold on `[0, r]`: `x ↦ -a * x ^ 2 - b * x` (`0 < a`, `0 ≤ b`, `0 ≤ r`)
     satisfies `IsProxConvexAtOn 1 β _ (Set.Icc 0 r) (Set.Icc 0 r)` iff
     `r ≤ (β : ℝ) * (a * r + b)` (and iff `r / (a * r + b) ≤ (β : ℝ)` when `0 < a * r + b`).
   - General 1D lower-slope criteria on `[a, b]` when `(b - a) / c ≤ (β : ℝ)` and
     `∀ x ∈ Set.Icc a b, c * (x - a) ≤ h x - h a`, plus linear-plus-monotone corollaries for
     `x ↦ c * x + f x`.

## Main results

- `PaperLib.VariationalAnalysis.isProxConvexAtOn_one_of_convex_epigraph`
- `PaperLib.VariationalAnalysis.isProxConvexOn_of_convex_epigraph`
- `PaperLib.VariationalAnalysis.isProxConvexAtOn_one_coe_of_convexOn`
- `PaperLib.VariationalAnalysis.isProxConvexOn_coe_of_convexOn`
- `PaperLib.VariationalAnalysis.isProxConvexAtOn_one_norm_sq_annulus`
- `PaperLib.VariationalAnalysis.isProxConvexOn_norm_sq_annulus`
- `PaperLib.VariationalAnalysis.not_convex_annulus`
- `PaperLib.VariationalAnalysis.exists_nonconvex_annulus_isProxConvexOn`
- `PaperLib.VariationalAnalysis.isProxConvexAtOn_neg_mul_sq_sub_iff`
- `PaperLib.VariationalAnalysis.isProxConvexAtOn_neg_sq_sub_iff_le_beta`
- `PaperLib.VariationalAnalysis.isProxConvexAtOn_one_Icc_of_slope_le`
- `PaperLib.VariationalAnalysis.isProxConvexOn_Icc_of_slope_le`
- `PaperLib.VariationalAnalysis.isProxConvexAtOn_one_Icc_mul_add_monotoneOn`
- `PaperLib.VariationalAnalysis.isProxConvexOn_Icc_mul_add_monotoneOn`

## References

- Felipe Lara, *On Strongly Quasiconvex Functions: Existence Results and Proximal Point
  Algorithms*, J. Optim. Theory Appl. 192 (2022), 891–911, doi:10.1007/s10957-021-01996-8.
- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
* José de Brito, Felipe Lara, Tran Van Thang, *Splitting Proximal Point Algorithms for the Sum
  of Prox-Convex Functions*, arXiv:2601.06970 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.VariationalAnalysis

section ConvexCriteria

private lemma lowerSemicontinuous_add_charIndicator {H : Type*} [TopologicalSpace H]
    {K : Set H} (hK : IsClosed K) {h : H → EReal}
    (hbot : ∀ y, h y ≠ ⊥) (hlsc : LowerSemicontinuousOn h K) :
    LowerSemicontinuous (fun y ↦ h y + charIndicator K y) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · convert isClosed_univ using 1; ext y; simp
  · have hpre : (fun y ↦ h y + charIndicator K y) ⁻¹' Iic a = K ∩ h ⁻¹' Iic a := by
      ext y
      by_cases hyK : y ∈ K
      · simp [hyK]
      · simp only [mem_preimage, mem_Iic, charIndicator_of_notMem hyK,
          EReal.add_top_of_ne_bot (hbot y), top_le_iff, mem_inter_iff, hyK, false_and, iff_false]
        exact ha_top
    rw [hpre]
    obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc a
    exact hv_eq ▸ hK.inter hv_closed

private lemma convex_epigraph_add_charIndicator {H : Type*} [AddCommMonoid H] [SMul ℝ H]
    {K : Set H} (hK : Convex ℝ K) {h : H → EReal}
    (hbot : ∀ y, h y ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ | h p.1 + charIndicator K p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hpK : p.1 ∈ K := by
    by_contra hnot
    rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot p.1), top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hqK : q.1 ∈ K := by
    by_contra hnot
    rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot q.1), top_le_iff] at hq
    exact EReal.coe_ne_top q.2 hq
  rw [charIndicator_of_mem hpK, add_zero] at hp
  rw [charIndicator_of_mem hqK, add_zero] at hq
  have hmemK : (a • p + b • q).1 ∈ K := by
    simpa [Prod.fst_add, Prod.fst_smul] using hK hpK hqK ha hb hab
  rw [charIndicator_of_mem hmemK, add_zero]
  exact hconv hp hq ha hb hab

/-- **Convex prox-convexity criterion (extended-real form)**:
on a complete real inner product space, every functional `h : H → EReal` with `h ≠ ⊥` everywhere,
`K ∩ dom h` nonempty, convex real epigraph, and `LowerSemicontinuousOn h K` on a closed convex set
`K` satisfies `IsProxConvexAtOn 1 β h K Set.univ` for every `β > 0`. -/
theorem isProxConvexAtOn_one_of_convex_epigraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {h : H → EReal} {β : ℝ≥0}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn h K) (hβ : 0 < β) :
    IsProxConvexAtOn 1 β h K Set.univ := by
  set φ : H → EReal := fun y ↦ h y + charIndicator K y
  obtain ⟨y₀, hy₀K, hy₀t⟩ := hdom
  have hφ_prop : IsProperPotential φ := by
    refine ⟨fun y ↦ EReal.add_ne_bot_iff.mpr ⟨hbot y, charIndicator_ne_bot K y⟩, y₀, ?_⟩
    simpa [φ, charIndicator_of_mem hy₀K] using hy₀t
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_add_charIndicator hK_conv hbot hconv
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_add_charIndicator hK_closed hbot hlsc
  refine isProxConvexAtOn_iff.mpr ⟨one_pos, hβ, fun z _ ↦ ?_⟩
  obtain ⟨p, hp, -⟩ := existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hβ z
  refine ⟨⟨p, (mem_proxSetOn_iff).mpr hp⟩, fun xbar hxbar x hxK ↦ ?_⟩
  have hxbar' : xbar ∈ TauCeti.moreauYosidaResolvent φ β z := (mem_proxSetOn_iff).mp hxbar
  have hsub := mem_subdifferential_of_mem_moreauYosidaResolvent hβ hφ_prop.ne_bot hφ_conv
    hφ_prop.exists_ne_top hxbar'
  have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn hβ hbot ⟨y₀, hy₀K, hy₀t⟩ hxbar
  have hmem := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsub x
  dsimp only [φ] at hmem
  rw [charIndicator_of_mem hxbarK, charIndicator_of_mem hxK, add_zero, add_zero,
    innerₗ_apply_apply, real_inner_smul_right] at hmem
  have hcomm : ⟪x - xbar, z - xbar⟫_ℝ = -⟪xbar - z, x - xbar⟫_ℝ := by
    rw [show xbar - z = -(z - xbar) by abel, inner_neg_left, real_inner_comm, neg_neg]
  rw [hcomm] at hmem
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hxbar_top : h xbar ≠ ⊤ := apply_ne_top_of_mem_proxSetOn hβ ⟨y₀, hy₀K, hy₀t⟩ hxbar
    rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxt (hbot x)] at hmem ⊢
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hmem ⊢
    rw [one_div]
    linarith

/-- Convex functionals on closed convex sets are `IsProxConvexOn β h K` for every `β > 0`. -/
theorem isProxConvexOn_of_convex_epigraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {h : H → EReal} {β : ℝ≥0}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuousOn h K) (hβ : 0 < β) :
    IsProxConvexOn β h K :=
  isProxConvexOn_iff.mpr ⟨hK_closed, hbot, hdom, 1, one_pos,
    (isProxConvexAtOn_one_of_convex_epigraph hK_closed hK_conv hbot hdom hconv hlsc hβ).mono_evalSet
      (subset_univ K)⟩

/-- Real-valued convex prox-convexity criterion on a complete real inner product space:
if `K` is nonempty, closed, and convex, and `g : H → ℝ` is convex and lower semicontinuous on
`K`, then `fun y ↦ (g y : EReal)` satisfies `IsProxConvexAtOn 1 β _ K Set.univ` for every
`β > 0`. -/
theorem isProxConvexAtOn_one_coe_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {g : H → ℝ} {β : ℝ≥0}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_conv : ConvexOn ℝ K g) (hg_lsc : LowerSemicontinuousOn g K) (hβ : 0 < β) :
    IsProxConvexAtOn 1 β (fun y ↦ (g y : EReal)) K Set.univ := by
  classical
  let φ : H → EReal := fun y ↦ if y ∈ K then (g y : EReal) else ⊤
  have hφ_bot : ∀ y, φ y ≠ ⊥ := TauCeti.ite_ne_bot
  obtain ⟨y₀, hy₀⟩ := hK_ne
  have hφ_dom : ∃ y₀ ∈ K, φ y₀ ≠ ⊤ := ⟨y₀, hy₀, by simp [φ, hy₀]⟩
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hg_conv
  have hφ_lsc : LowerSemicontinuousOn φ K := by
    intro x hx a ha
    rcases eq_or_ne a ⊥ with rfl | ha_bot
    · exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.mpr (hφ_bot y)
    rcases eq_or_ne a ⊤ with rfl | ha_top
    · exact (not_top_lt ha).elim
    rw [← EReal.coe_toReal ha_top ha_bot] at ha ⊢
    dsimp only [φ] at ha
    rw [ite_eq_left hx] at ha
    have ha_lt : a.toReal < g x := EReal.coe_lt_coe_iff.mp ha
    filter_upwards [hg_lsc x hx a.toReal ha_lt, eventually_mem_nhdsWithin] with y hy_lt hyK
    change (a.toReal : EReal) < φ y
    dsimp only [φ]
    rw [ite_eq_left hyK, EReal.coe_lt_coe_iff]
    exact hy_lt
  have hprox := isProxConvexAtOn_one_of_convex_epigraph hK_closed hK_conv hφ_bot hφ_dom hφ_conv
    hφ_lsc hβ
  refine isProxConvexAtOn_iff.mpr ⟨one_pos, hβ, fun z _ ↦ ?_⟩
  have hz := (isProxConvexAtOn_iff.mp hprox).2.2 (mem_univ z)
  have hproxSet_eq : proxSetOn (fun y ↦ (g y : EReal)) K β z = proxSetOn φ K β z := by
    ext p
    simp only [mem_proxSetOn_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    refine forall_congr' fun w ↦ ?_
    have heq : ∀ u : H, (g u : EReal) + charIndicator K u = φ u + charIndicator K u :=
        fun u ↦ by
      by_cases hu : u ∈ K
      · simp [φ, hu]
      · simp [φ, hu]
    rw [heq p, heq w]
  rw [hproxSet_eq]
  refine ⟨hz.1, fun xbar hxbar x hxK ↦ ?_⟩
  have hineq := hz.2 hxbar hxK
  have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn hβ hφ_bot hφ_dom hxbar
  simpa only [φ, hxbarK, ↓reduceIte, hxK] using hineq

/-- Real-valued convex functions that are lower semicontinuous on nonempty closed convex sets in
a complete real inner product space are `IsProxConvexOn β _ K` for every `β > 0`. -/
theorem isProxConvexOn_coe_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {g : H → ℝ} {β : ℝ≥0}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_conv : ConvexOn ℝ K g) (hg_lsc : LowerSemicontinuousOn g K) (hβ : 0 < β) :
    IsProxConvexOn β (fun y ↦ (g y : EReal)) K :=
  isProxConvexOn_iff.mpr ⟨hK_closed, fun _ ↦ EReal.coe_ne_bot _,
    let ⟨y₀, hy₀⟩ := hK_ne; ⟨y₀, hy₀, EReal.coe_ne_top _⟩, 1, one_pos,
    (isProxConvexAtOn_one_coe_of_convexOn hK_ne hK_closed hK_conv hg_conv hg_lsc hβ).mono_evalSet
      (subset_univ K)⟩

end ConvexCriteria

section AnnulusQuadratic

/-- **Positive quadratics on nonconvex annuli**: on any real inner product space `H`, for
`0 ≤ c` and nonempty closed annulus `K := {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` (which forces
`r₁ ≤ r₂`), `x ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)` satisfies `IsProxConvexAtOn 1 β _ K K` for every
`β > 0`. -/
theorem isProxConvexAtOn_one_norm_sq_annulus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r₁ r₂ c : ℝ} {β : ℝ≥0}
    (hc : 0 ≤ c) (hβ : 0 < β)
    (hne : ({x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}).Nonempty) :
    IsProxConvexAtOn 1 β (fun x : H ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal))
      {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := by
  set K : Set H := {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  set q : H → EReal := fun x ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)
  have hβ_pos : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  set lam : ℝ := 1 + 2 * (β : ℝ) * c
  have hlam_ge : 1 ≤ lam := by dsimp only [lam]; linarith [mul_nonneg hβ_pos.le hc]
  have hlam_pos : 0 < lam := by linarith
  have hbot : ∀ y, q y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  obtain ⟨y₀, hy₀⟩ := hne
  have hr₁₂ : r₁ ≤ r₂ := hy₀.1.trans hy₀.2
  have hdom : ∃ y₀ ∈ K, q y₀ ≠ ⊤ := ⟨y₀, hy₀, EReal.coe_ne_top _⟩
  refine isProxConvexAtOn_iff.mpr ⟨one_pos, hβ, fun z hzK ↦ ?_⟩
  have hmin_iff : ∀ p : H, p ∈ proxSetOn q K β z ↔
      p ∈ K ∧ ∀ x ∈ K,
        c * ‖p‖ ^ 2 + ‖z - p‖ ^ 2 / (2 * (β : ℝ)) ≤ c * ‖x‖ ^ 2 + ‖z - x‖ ^ 2 / (2 * (β : ℝ)) := by
    intro p
    constructor
    · intro hp
      have hpK : p ∈ K := mem_of_mem_proxSetOn hβ hbot hdom hp
      refine ⟨hpK, fun x hxK ↦ ?_⟩
      have hle := apply_add_le_apply_add_of_mem_proxSetOn hβ hbot hdom hp hxK
      rwa [dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle
    · rintro ⟨hpK, hmin⟩
      rw [mem_proxSetOn_iff_isMinOn hβ, isMinOn_univ_iff]
      intro x
      by_cases hxK : x ∈ K
      · rw [charIndicator_of_mem hpK, charIndicator_of_mem hxK, add_zero, add_zero, dist_eq_norm,
          dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hmin x hxK
      · rw [charIndicator_of_notMem hxK, EReal.add_top_of_ne_bot (hbot x),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  by_cases hcase : r₁ ≤ ‖z‖ / lam
  · set p : H := lam⁻¹ • z
    have hp_norm : ‖p‖ = ‖z‖ / lam := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), inv_mul_eq_div]
    have hpK : p ∈ K := by
      refine ⟨hcase.trans_eq hp_norm.symm, ?_⟩
      rw [hp_norm]
      exact (div_le_self (norm_nonneg z) hlam_ge).trans hzK.2
    have hcomp_sq : ∀ x : H,
        c * ‖x‖ ^ 2 + ‖z - x‖ ^ 2 / (2 * (β : ℝ)) =
          c * ‖p‖ ^ 2 + ‖z - p‖ ^ 2 / (2 * (β : ℝ)) + (lam / (2 * (β : ℝ))) * ‖x - p‖ ^ 2 := by
      intro x
      have hxp : ‖z - x‖ ^ 2 - ‖z - p‖ ^ 2 =
          2 * ⟪p - z, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
        rw [show z - x = (z - p) - (x - p) by abel, norm_sub_sq_real (z - p) (x - p),
          show p - z = -(z - p) by abel, inner_neg_left]
        ring
      have hnormx : ‖x‖ ^ 2 - ‖p‖ ^ 2 = 2 * ⟪p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
        conv_lhs => rw [show x = p + (x - p) by abel, norm_add_sq_real p (x - p)]
        ring
      have hgrad : z - p = (2 * (β : ℝ) * c) • p := by
        have hp_z : z = lam • p := by
          dsimp only [p]
          rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
        conv_lhs => rw [hp_z]
        rw [show lam • p - p = (lam - 1) • p by module, show lam - 1 = 2 * (β : ℝ) * c by
          dsimp only [lam]; ring]
      have hinner0 : c * (2 * ⟪p, x - p⟫_ℝ) + (2 * ⟪p - z, x - p⟫_ℝ) / (2 * (β : ℝ)) = 0 := by
        have hcomm : ⟪p - z, x - p⟫_ℝ = -⟪z - p, x - p⟫_ℝ := by
          rw [show p - z = -(z - p) by abel, inner_neg_left]
        have hinner_scaled : ⟪z - p, x - p⟫_ℝ = (2 * (β : ℝ) * c) * ⟪p, x - p⟫_ℝ := by
          rw [hgrad, real_inner_smul_left]
        rw [hcomm, hinner_scaled]
        field_simp [hβ_pos.ne']
        ring
      have hdiv_all : c * (‖x‖ ^ 2 - ‖p‖ ^ 2) + (‖z - x‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * (β : ℝ)) =
          (lam / (2 * (β : ℝ))) * ‖x - p‖ ^ 2 := by
        rw [hnormx, hxp]
        have hsplit : (2 * ⟪p - z, x - p⟫_ℝ + ‖x - p‖ ^ 2) / (2 * (β : ℝ)) =
            (2 * ⟪p - z, x - p⟫_ℝ) / (2 * (β : ℝ)) + ‖x - p‖ ^ 2 / (2 * (β : ℝ)) := by ring
        rw [mul_add, hsplit]
        have hsum0 : c * (2 * ⟪p, x - p⟫_ℝ) + c * ‖x - p‖ ^ 2 +
            ((2 * ⟪p - z, x - p⟫_ℝ) / (2 * (β : ℝ)) + ‖x - p‖ ^ 2 / (2 * (β : ℝ))) =
            (c * (2 * ⟪p, x - p⟫_ℝ) + (2 * ⟪p - z, x - p⟫_ℝ) / (2 * (β : ℝ))) +
              (c + 1 / (2 * (β : ℝ))) * ‖x - p‖ ^ 2 := by ring
        rw [hsum0, hinner0, zero_add]
        have hlam_div : c + 1 / (2 * (β : ℝ)) = lam / (2 * (β : ℝ)) := by
          dsimp only [lam]; field_simp [hβ_pos.ne']; ring
        rw [hlam_div]
      rw [mul_sub, sub_div] at hdiv_all
      linarith
    have hp_prox : p ∈ proxSetOn q K β z := (hmin_iff p).mpr ⟨hpK, fun x _ ↦ by
      rw [hcomp_sq x]
      exact le_add_of_nonneg_right (by positivity)⟩
    refine ⟨⟨p, hp_prox⟩, fun xbar hxbar x hxK ↦ ?_⟩
    have hxbar_min := ((hmin_iff xbar).mp hxbar).2 p hpK
    rw [hcomp_sq xbar] at hxbar_min
    have hsq_nonneg : (lam / (2 * (β : ℝ))) * ‖xbar - p‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖xbar - p‖ = 0 := by
      have h2 : 0 < lam / (2 * (β : ℝ)) := by positivity
      have h3 : ‖xbar - p‖ ^ 2 ≤ 0 := (mul_nonpos_iff.mp hsq_nonneg).elim
        (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ absurd h2 (not_lt.mpr h))
      nlinarith [sq_nonneg ‖xbar - p‖, norm_nonneg (xbar - p)]
    obtain rfl : xbar = p := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hgrad : p - z = -(2 * (β : ℝ) * c) • p := by
      have hp_z : z = lam • p := by
        dsimp only [p]
        rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
      conv_lhs => rw [hp_z]
      rw [show p - lam • p = -(lam - 1) • p by module, show lam - 1 = 2 * (β : ℝ) * c by
        dsimp only [lam]; ring]
    have hineq : c * ‖p‖ ^ 2 ≤ c * ‖x‖ ^ 2 + (1 / (β : ℝ)) * ⟪p - z, x - p⟫_ℝ := by
      rw [hgrad, neg_smul, inner_neg_left, real_inner_smul_left]
      have hcs : c * ‖x - p‖ ^ 2 ≥ 0 := mul_nonneg hc (sq_nonneg _)
      have hnormx : ‖x‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, x - p⟫_ℝ + ‖x - p‖ ^ 2 := by
        conv_lhs => rw [show x = p + (x - p) by abel, norm_add_sq_real p (x - p)]
      have hdiv_eq :
          (1 / (β : ℝ)) * -(2 * (β : ℝ) * c * ⟪p, x - p⟫_ℝ) = -(2 * c * ⟪p, x - p⟫_ℝ) := by
        field_simp [hβ_pos.ne']
      rw [hdiv_eq, hnormx]
      nlinarith
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hineq
  · have hlt : ‖z‖ / lam < r₁ := lt_of_not_ge hcase
    have hr₁_pos : 0 < r₁ := by
      have : 0 ≤ ‖z‖ / lam := div_nonneg (norm_nonneg z) hlam_pos.le
      linarith
    have hc_pos : 0 < c := by
      by_contra hcn
      have hc0 : c = 0 := le_antisymm (not_lt.mp hcn) hc
      have hlam1 : lam = 1 := by simp [lam, hc0]
      rw [hlam1, div_one] at hlt
      exact not_lt_of_ge hzK.1 hlt
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr₁_pos hzK.1
    set p : H := (r₁ / ‖z‖) • z
    have hp_norm : ‖p‖ = r₁ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz_pos.ne']
    have hpK : p ∈ K := ⟨hp_norm.ge, hp_norm.le.trans hr₁₂⟩
    have hzp_norm : ‖z - p‖ = ‖z‖ - r₁ := by
      have hsub : z - p = (1 - r₁ / ‖z‖) • z := by dsimp only [p]; module
      have hcoef : 0 ≤ 1 - r₁ / ‖z‖ := sub_nonneg.mpr ((div_le_one hz_pos).mpr hzK.1)
      rw [hsub, norm_smul, Real.norm_of_nonneg hcoef, sub_mul, one_mul,
        div_mul_cancel₀ _ hz_pos.ne']
    have hquad_strict : ∀ y ∈ K, y ≠ p →
        c * ‖p‖ ^ 2 + ‖z - p‖ ^ 2 / (2 * (β : ℝ)) <
          c * ‖y‖ ^ 2 + ‖z - y‖ ^ 2 / (2 * (β : ℝ)) := by
      intro y hyK hyp
      have hrev : ‖z‖ - ‖y‖ ≤ ‖z - y‖ := norm_sub_norm_le z y
      have hrev2 : ‖y‖ - ‖z‖ ≤ ‖z - y‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le y z
      have habs : |‖y‖ - ‖z‖| ≤ ‖z - y‖ := abs_le.mpr ⟨by linarith, hrev2⟩
      have hsq_tri : (‖y‖ - ‖z‖) ^ 2 ≤ ‖z - y‖ ^ 2 := by
        nlinarith [sq_abs (‖y‖ - ‖z‖), norm_nonneg (z - y)]
      have hdiff_id : (c * ‖y‖ ^ 2 + (‖y‖ - ‖z‖) ^ 2 / (2 * (β : ℝ))) -
          (c * r₁ ^ 2 + (‖z‖ - r₁) ^ 2 / (2 * (β : ℝ))) =
          (‖y‖ - r₁) * ((lam * (‖y‖ + r₁) - 2 * ‖z‖) / (2 * (β : ℝ))) := by
        dsimp only [lam]
        field_simp [hβ_pos.ne']
        ring
      by_cases hnorm_eq : ‖y‖ = r₁
      · have hy_ne_sq : ‖z - y‖ ^ 2 > (‖z‖ - r₁) ^ 2 := by
          have hpar : ‖z - y‖ ^ 2 - (‖z‖ - r₁) ^ 2 = 2 * (‖z‖ * r₁ - ⟪z, y⟫_ℝ) := by
            rw [norm_sub_sq_real z y, hnorm_eq]; ring
          have hinner_lt : ⟪z, y⟫_ℝ < ‖z‖ * r₁ := by
            by_contra hge
            have hle_cs := real_inner_le_norm z y
            rw [hnorm_eq] at hle_cs
            have heq_cs : ⟪z, y⟫_ℝ = ‖z‖ * ‖y‖ := by rw [hnorm_eq]; linarith
            have hcol : ‖y‖ • z = ‖z‖ • y := inner_eq_norm_mul_iff_real.mp heq_cs
            rw [hnorm_eq] at hcol
            have hyp_eq : y = (r₁ / ‖z‖) • z := by
              calc y = (‖z‖)⁻¹ • (‖z‖ • y) := (inv_smul_smul₀ hz_pos.ne' y).symm
                _ = (‖z‖)⁻¹ • (r₁ • z) := by rw [hcol]
                _ = (r₁ / ‖z‖) • z := by rw [smul_smul, inv_mul_eq_div]
            exact hyp hyp_eq
          linarith
        have hdiv_lt : (‖z‖ - r₁) ^ 2 / (2 * (β : ℝ)) < ‖z - y‖ ^ 2 / (2 * (β : ℝ)) :=
          div_lt_div_of_pos_right hy_ne_sq (by positivity)
        rw [hp_norm, hzp_norm, hnorm_eq]
        linarith
      · have hy_gt : r₁ < ‖y‖ := lt_of_le_of_ne hyK.1 (Ne.symm hnorm_eq)
        have hpos_rhs : 0 < (‖y‖ - r₁) * ((lam * (‖y‖ + r₁) - 2 * ‖z‖) / (2 * (β : ℝ))) := by
          have h1 : 0 < ‖y‖ - r₁ := sub_pos.mpr hy_gt
          have h2 : 2 * ‖z‖ < lam * (‖y‖ + r₁) := by
            have hlt' : ‖z‖ < r₁ * lam := (div_lt_iff₀ hlam_pos).mp hlt
            nlinarith
          have h3 : 0 < (lam * (‖y‖ + r₁) - 2 * ‖z‖) / (2 * (β : ℝ)) :=
            div_pos (sub_pos.mpr h2) (by positivity)
          exact mul_pos h1 h3
        have hdiv_tri : (‖y‖ - ‖z‖) ^ 2 / (2 * (β : ℝ)) ≤ ‖z - y‖ ^ 2 / (2 * (β : ℝ)) :=
          div_le_div_of_nonneg_right hsq_tri (by positivity)
        rw [hp_norm, hzp_norm]
        linarith
    have hp_prox : p ∈ proxSetOn q K β z := (hmin_iff p).mpr ⟨hpK, fun x hxK ↦ by
      by_cases hxp : x = p
      · subst hxp; exact le_rfl
      · exact (hquad_strict x hxK hxp).le⟩
    refine ⟨⟨p, hp_prox⟩, fun xbar hxbar x hxK ↦ ?_⟩
    have hxbarK : xbar ∈ K := ((hmin_iff xbar).mp hxbar).1
    have hxbar_eq_p : xbar = p := by
      by_contra hne_p
      have h1 := ((hmin_iff xbar).mp hxbar).2 p hpK
      have h2 := hquad_strict xbar hxbarK hne_p
      linarith
    subst hxbar_eq_p
    set s : ℝ := (‖z‖ / r₁ - 1) / (2 * (β : ℝ) * c)
    have hs0 : 0 ≤ s := by
      have h1 : 1 ≤ ‖z‖ / r₁ := (one_le_div hr₁_pos).mpr hzK.1
      have h2 : 0 ≤ ‖z‖ / r₁ - 1 := sub_nonneg.mpr h1
      have h3 : 0 < 2 * (β : ℝ) * c := by positivity
      exact div_nonneg h2 h3.le
    have hs1 : s < 1 := by
      have hlt_lam : ‖z‖ / r₁ < lam := (div_lt_iff₀ hr₁_pos).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hlam_pos).mp hlt)
      have hsub : ‖z‖ / r₁ - 1 < 2 * (β : ℝ) * c := by
        dsimp only [lam] at hlt_lam; linarith
      exact (div_lt_one (by positivity)).mpr hsub
    have hsp_eq : (2 * (β : ℝ) * c * s) • p = z - p := by
      have hcoef : 2 * (β : ℝ) * c * s = ‖z‖ / r₁ - 1 := by
        dsimp only [s]; field_simp [hβ_pos.ne', hc_pos.ne']
      rw [hcoef]
      dsimp only [p]
      rw [smul_smul]
      have h1 : (‖z‖ / r₁ - 1) * (r₁ / ‖z‖) = 1 - r₁ / ‖z‖ := by
        field_simp [hr₁_pos.ne', hz_pos.ne']
      rw [h1, sub_smul, one_smul]
    have hsp_norm : ‖s • p‖ = s * r₁ := by
      rw [norm_smul, Real.norm_of_nonneg hs0, hp_norm]
    have hnorm_id : c * (‖x‖ ^ 2 - ‖p‖ ^ 2) - (1 / (β : ℝ)) * ⟪z - p, x - p⟫_ℝ =
        c * (‖x - s • p‖ ^ 2 - (1 - s) ^ 2 * r₁ ^ 2) := by
      rw [← hsp_eq, real_inner_smul_left, norm_sub_sq_real x (s • p), real_inner_smul_right,
        hsp_norm, hp_norm]
      have hdiv_cancel : (1 / (β : ℝ)) * (2 * (β : ℝ) * c * s * ⟪p, x - p⟫_ℝ) =
          2 * c * s * ⟪p, x - p⟫_ℝ := by
        field_simp [hβ_pos.ne']
      have hinner_xp : ⟪p, x - p⟫_ℝ = ⟪x, p⟫_ℝ - ‖p‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      rw [hdiv_cancel, hinner_xp, hp_norm]
      ring
    have hrev_tri : (1 - s) * r₁ ≤ ‖x - s • p‖ := by
      have h1 : ‖x‖ - ‖s • p‖ ≤ ‖x - s • p‖ := norm_sub_norm_le x (s • p)
      have h2 : ‖s • p‖ = s * r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hs0, hp_norm]
      linarith [hxK.1]
    have hsq_ge : (1 - s) ^ 2 * r₁ ^ 2 ≤ ‖x - s • p‖ ^ 2 := by
      have h1s : 0 ≤ (1 - s) * r₁ := mul_nonneg (sub_nonneg.mpr hs1.le) hr₁_pos.le
      nlinarith
    have hineq : c * ‖p‖ ^ 2 ≤ c * ‖x‖ ^ 2 + (1 / (β : ℝ)) * ⟪p - z, x - p⟫_ℝ := by
      have hpos_diff : 0 ≤ c * (‖x‖ ^ 2 - ‖p‖ ^ 2) - (1 / (β : ℝ)) * ⟪z - p, x - p⟫_ℝ := by
        rw [hnorm_id]
        exact mul_nonneg hc (sub_nonneg.mpr hsq_ge)
      have hcomm : ⟪p - z, x - p⟫_ℝ = -⟪z - p, x - p⟫_ℝ := by
        rw [show p - z = -(z - p) by abel, inner_neg_left]
      rw [hcomm]
      linarith
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hineq

/-- Positive quadratics `x ↦ c * ‖x‖ ^ 2` (`c ≥ 0`) on nonempty closed annuli are
`IsProxConvexOn β _ K` for every `β > 0`. -/
theorem isProxConvexOn_norm_sq_annulus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r₁ r₂ c : ℝ} {β : ℝ≥0}
    (hc : 0 ≤ c) (hβ : 0 < β)
    (hne : ({x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}).Nonempty) :
    IsProxConvexOn β (fun x : H ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal))
      {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := by
  set K : Set H := {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨y₀, hy₀⟩ := hne
  exact isProxConvexOn_iff.mpr ⟨hK_closed, fun _ ↦ EReal.coe_ne_bot _,
    ⟨y₀, hy₀, EReal.coe_ne_top _⟩, 1, one_pos,
    isProxConvexAtOn_one_norm_sq_annulus hc hβ ⟨y₀, hy₀⟩⟩

end AnnulusQuadratic

section ConcreteCriteriaAndWitnesses

private lemma exists_unit_vector {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] : ∃ u : H, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']

/-- Every closed annulus `{x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` with `0 < r₁ ≤ r₂` in a nontrivial
real normed space is nonconvex. -/
theorem not_convex_annulus {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    ¬ Convex ℝ {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := by
  intro hconv
  obtain ⟨u, hu⟩ := exists_unit_vector (H := H)
  let x₁ : H := r₁ • u
  let x₂ : H := (-r₁) • u
  have hx₁_norm : ‖x₁‖ = r₁ := by
    dsimp only [x₁]
    rw [norm_smul, Real.norm_of_nonneg hr₁.le, hu, mul_one]
  have hx₂_norm : ‖x₂‖ = r₁ := by
    dsimp only [x₂]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr₁, hu, mul_one]
  have hx₁K : x₁ ∈ {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := ⟨hx₁_norm.ge, hx₁_norm.le.trans hr₁₂⟩
  have hx₂K : x₂ ∈ {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := ⟨hx₂_norm.ge, hx₂_norm.le.trans hr₁₂⟩
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
    hconv hx₁K hx₂K (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    dsimp only [x₁, x₂]
    module
  rw [hzero, mem_ofPred_eq, norm_zero] at hmid
  linarith [hmid.1]

/-- General nonconvex annulus prox-convexity witness: on any nontrivial real inner product space
`H`, for `0 < r₁ ≤ r₂`, `0 ≤ c`, and `β > 0`, the closed annulus
`K := {x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}` is nonconvex, yet `x ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)` is
`IsProxConvexOn β _ K`. -/
theorem exists_nonconvex_annulus_isProxConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {r₁ r₂ c : ℝ} {β : ℝ≥0}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hc : 0 ≤ c) (hβ : 0 < β) :
    let K : Set H := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
    ¬ Convex ℝ K ∧ IsProxConvexOn β (fun x ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) K := by
  obtain ⟨u, hu⟩ := exists_unit_vector (H := H)
  have hx₁_norm : ‖r₁ • u‖ = r₁ := by
    rw [norm_smul, Real.norm_of_nonneg hr₁.le, hu, mul_one]
  have hx₁K : r₁ • u ∈ ({x : H | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}) := ⟨hx₁_norm.ge, hx₁_norm.le.trans hr₁₂⟩
  exact ⟨not_convex_annulus hr₁ hr₁₂, isProxConvexOn_norm_sq_annulus hc hβ ⟨r₁ • u, hx₁K⟩⟩

private lemma mem_proxSetOn_real_iff {K : Set ℝ} (hne : K.Nonempty) {g : ℝ → ℝ}
    {β : ℝ≥0} (hβ : 0 < β) {z xbar : ℝ} :
    xbar ∈ proxSetOn (fun x ↦ (g x : EReal)) K β z ↔
      xbar ∈ K ∧ ∀ y ∈ K, g xbar + (xbar - z) ^ 2 / (2 * (β : ℝ)) ≤
        g y + (y - z) ^ 2 / (2 * (β : ℝ)) := by
  have hbot : ∀ y, ((g y : ℝ) : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  obtain ⟨y₀, hy₀⟩ := hne
  have hdom : ∃ y₀ ∈ K, ((g y₀ : ℝ) : EReal) ≠ ⊤ := ⟨y₀, hy₀, EReal.coe_ne_top _⟩
  constructor
  · intro hxbar
    refine ⟨mem_of_mem_proxSetOn hβ hbot hdom hxbar, fun y hyK ↦ ?_⟩
    have hmin := apply_add_le_apply_add_of_mem_proxSetOn hβ hbot hdom hxbar hyK
    rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      sub_sq_comm z xbar, sub_sq_comm z y, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin
  · rintro ⟨hxbarK, hmin⟩
    rw [mem_proxSetOn_iff_isMinOn hβ, isMinOn_univ_iff]
    intro y
    by_cases hyK : y ∈ K
    · rw [charIndicator_of_mem hxbarK, charIndicator_of_mem hyK, add_zero, add_zero,
        dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        sub_sq_comm z xbar, sub_sq_comm z y, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hmin y hyK
    · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (hbot y),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Sharp division-free parameter characterization on `[0, r]`: `g x = -a * x ^ 2 - b * x`
(`0 < a`, `0 ≤ b`, `0 ≤ r`, `0 < β`) satisfies `IsProxConvexAtOn 1 β _ (Set.Icc 0 r) (Set.Icc 0 r)`
if and only if `r ≤ (β : ℝ) * (a * r + b)`. -/
theorem isProxConvexAtOn_neg_mul_sq_sub_iff {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) {β : ℝ≥0} (hβ : 0 < β) :
    IsProxConvexAtOn 1 β (fun x : ℝ ↦ ((-a * x ^ 2 - b * x : ℝ) : EReal))
      (Set.Icc 0 r) (Set.Icc 0 r) ↔ r ≤ (β : ℝ) * (a * r + b) := by
  set K : Set ℝ := Set.Icc 0 r
  set g : ℝ → ℝ := fun x ↦ -a * x ^ 2 - b * x
  set q : ℝ → EReal := fun x ↦ (g x : EReal)
  have hne : K.Nonempty := ⟨0, le_rfl, hr⟩
  have hβ_pos : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  constructor
  · intro hpc
    by_contra! hlt
    have hr_pos : 0 < r :=
      lt_of_le_of_lt (mul_nonneg hβ_pos.le (add_nonneg (mul_nonneg ha.le hr) hb)) hlt
    have hz0 : (0 : ℝ) ∈ K := ⟨le_rfl, hr⟩
    rcases le_or_gt 1 (2 * a * (β : ℝ)) with hβ_half | hβ_half
    · have hmin_r : r ∈ proxSetOn q K β 0 :=
        (mem_proxSetOn_real_iff hne hβ).mpr ⟨⟨hr, le_rfl⟩, fun y hyK ↦ by
          have hdiff : (g r + (r - 0) ^ 2 / (2 * (β : ℝ))) -
              (g y + (y - 0) ^ 2 / (2 * (β : ℝ))) =
              (y - r) * ((a - 1 / (2 * (β : ℝ))) * (y + r) + b) := by
            dsimp only [g]; field_simp [hβ_pos.ne']; ring
          have h1 : y - r ≤ 0 := sub_nonpos.mpr hyK.2
          have h2 : 0 ≤ a - 1 / (2 * (β : ℝ)) := by
            have hdiv : 1 / (2 * (β : ℝ)) ≤ a := by
              rw [div_le_iff₀ (by positivity)]
              linarith
            linarith
          have h3 : 0 ≤ (a - 1 / (2 * (β : ℝ))) * (y + r) + b :=
            add_nonneg (mul_nonneg h2 (add_nonneg hyK.1 hr)) hb
          linarith [mul_nonpos_of_nonpos_of_nonneg h1 h3]⟩
      have hineq_r := ((isProxConvexAtOn_iff.mp hpc).2.2 hz0).2 hmin_r hz0
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hineq_r
      simp only [g, one_div, sub_zero, RCLike.inner_apply, conj_trivial] at hineq_r
      have h0_eq : -a * (0 : ℝ) ^ 2 - b * 0 = 0 := by ring
      have hdiv_r : (β : ℝ)⁻¹ * ((0 - r) * r) = -(r ^ 2 / (β : ℝ)) := by ring
      rw [h0_eq, hdiv_r, zero_add] at hineq_r
      have hmul_le : r ^ 2 ≤ (β : ℝ) * (a * r ^ 2 + b * r) := by
        have h1 : r ^ 2 / (β : ℝ) ≤ a * r ^ 2 + b * r := by linarith
        linarith [(div_le_iff₀ hβ_pos).mp h1]
      nlinarith [hr_pos]
    · set A : ℝ := (1 - 2 * a * (β : ℝ)) / (2 * (β : ℝ))
      have hden_pos : 0 < 1 - 2 * a * (β : ℝ) := by linarith
      have hA_pos : 0 < A := div_pos hden_pos (by positivity)
      set y_star : ℝ := min r (b * (β : ℝ) / (1 - 2 * a * (β : ℝ)))
      have hy_nonneg : 0 ≤ y_star :=
        le_min hr (div_nonneg (mul_nonneg hb hβ_pos.le) hden_pos.le)
      have hyK : y_star ∈ K := ⟨hy_nonneg, min_le_left _ _⟩
      have hopt_y : ∀ y ∈ K, g y_star + (y_star - 0) ^ 2 / (2 * (β : ℝ)) ≤
          g y + (y - 0) ^ 2 / (2 * (β : ℝ)) := by
        intro y hyK_y
        have hcomp : ∀ u : ℝ, g u + (u - 0) ^ 2 / (2 * (β : ℝ)) = A * u ^ 2 - b * u := by
          intro u; dsimp only [g, A]; field_simp [hβ_pos.ne']; ring
        rw [hcomp y_star, hcomp y]
        have hderiv : 2 * A * y_star - b ≤ 0 := by
          have hy_le : y_star ≤ b * (β : ℝ) / (1 - 2 * a * (β : ℝ)) := min_le_right _ _
          have heq : 2 * A * (b * (β : ℝ) / (1 - 2 * a * (β : ℝ))) = b := by
            dsimp only [A]; field_simp [hβ_pos.ne', hden_pos.ne']
          have hmul := mul_le_mul_of_nonneg_left hy_le (show 0 ≤ 2 * A by linarith)
          linarith
        have hdiff_q : (A * y ^ 2 - b * y) - (A * y_star ^ 2 - b * y_star) =
            A * (y - y_star) ^ 2 + (2 * A * y_star - b) * (y - y_star) := by ring
        rcases le_or_gt r (b * (β : ℝ) / (1 - 2 * a * (β : ℝ))) with hr_le | hr_gt
        · have hy_eq : y_star = r := min_eq_left hr_le
          have hy_le_r : y - y_star ≤ 0 := sub_nonpos.mpr (hy_eq ▸ hyK_y.2)
          have hq_nonneg : 0 ≤ A * (y - y_star) ^ 2 + (2 * A * y_star - b) * (y - y_star) :=
            add_nonneg (mul_nonneg hA_pos.le (sq_nonneg _))
              (mul_nonneg_of_nonpos_of_nonpos hderiv hy_le_r)
          linarith [hdiff_q, hq_nonneg]
        · have hy_eq : y_star = b * (β : ℝ) / (1 - 2 * a * (β : ℝ)) := min_eq_right hr_gt.le
          have hderiv0 : 2 * A * y_star - b = 0 := by
            rw [hy_eq]; dsimp only [A]; field_simp [hβ_pos.ne', hden_pos.ne']; ring
          rw [hderiv0, zero_mul, add_zero] at hdiff_q
          have hq_nonneg : 0 ≤ A * (y - y_star) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
          linarith [hdiff_q, hq_nonneg]
      have hy_prox : y_star ∈ proxSetOn q K β 0 :=
        (mem_proxSetOn_real_iff hne hβ).mpr ⟨hyK, hopt_y⟩
      rcases eq_or_lt_of_le hb with hb0 | hb_pos
      · have hy_eq0 : y_star = 0 := by
          dsimp only [y_star]
          rw [hb0.symm, zero_mul, zero_div, min_eq_right hr]
        have hineq_r := ((isProxConvexAtOn_iff.mp hpc).2.2 hz0).2 hy_prox ⟨hr, le_rfl⟩
        rw [hy_eq0, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq_r
        simp only [g, one_div, sub_zero, RCLike.inner_apply, conj_trivial, mul_zero,
          add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hineq_r
        have har : 0 < a * r ^ 2 := mul_pos ha (sq_pos_of_pos hr_pos)
        have hbr : 0 ≤ b * r := mul_nonneg hb hr
        linarith
      · have hy_pos : 0 < y_star := lt_min hr_pos (div_pos (mul_pos hb_pos hβ_pos) hden_pos)
        have hineq_y := ((isProxConvexAtOn_iff.mp hpc).2.2 hz0).2 hy_prox hz0
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hineq_y
        simp only [g, one_div, sub_zero, RCLike.inner_apply, conj_trivial] at hineq_y
        have h0_eq : -a * (0 : ℝ) ^ 2 - b * 0 = 0 := by ring
        have hdiv_y : (β : ℝ)⁻¹ * ((0 - y_star) * y_star) = -(y_star ^ 2 / (β : ℝ)) := by ring
        rw [h0_eq, hdiv_y, zero_add] at hineq_y
        have hmul_y : y_star ≤ (β : ℝ) * (a * y_star + b) := by
          have h1 : y_star ^ 2 / (β : ℝ) ≤ a * y_star ^ 2 + b * y_star := by linarith
          have h2 : y_star ^ 2 ≤ (β : ℝ) * (a * y_star ^ 2 + b * y_star) := by
            linarith [(div_le_iff₀ hβ_pos).mp h1]
          have h3 : y_star * y_star ≤ y_star * ((β : ℝ) * (a * y_star + b)) := by
            calc y_star * y_star = y_star ^ 2 := (sq y_star).symm
              _ ≤ (β : ℝ) * (a * y_star ^ 2 + b * y_star) := h2
              _ = y_star * ((β : ℝ) * (a * y_star + b)) := by ring
          exact le_of_mul_le_mul_left h3 hy_pos
        rcases le_or_gt r (b * (β : ℝ) / (1 - 2 * a * (β : ℝ))) with hr_le | hr_gt
        · have hy_eq : y_star = r := min_eq_left hr_le
          rw [hy_eq] at hmul_y
          linarith
        · have hy_eq : y_star = b * (β : ℝ) / (1 - 2 * a * (β : ℝ)) := min_eq_right hr_gt.le
          rw [hy_eq] at hmul_y
          have hmul_den := mul_le_mul_of_nonneg_right hmul_y hden_pos.le
          have hid1 : b * (β : ℝ) / (1 - 2 * a * (β : ℝ)) * (1 - 2 * a * (β : ℝ)) =
              b * (β : ℝ) :=
            div_mul_cancel₀ _ hden_pos.ne'
          have hid2 : (β : ℝ) * (a * (b * (β : ℝ) / (1 - 2 * a * (β : ℝ))) + b) *
              (1 - 2 * a * (β : ℝ)) = b * (β : ℝ) - a * b * (β : ℝ) ^ 2 := by
            calc (β : ℝ) * (a * (b * (β : ℝ) / (1 - 2 * a * (β : ℝ))) + b) *
                  (1 - 2 * a * (β : ℝ))
              _ = (β : ℝ) * a * (b * (β : ℝ) / (1 - 2 * a * (β : ℝ)) * (1 - 2 * a * (β : ℝ))) +
                    (β : ℝ) * b * (1 - 2 * a * (β : ℝ)) := by ring
              _ = (β : ℝ) * a * (b * (β : ℝ)) + (β : ℝ) * b * (1 - 2 * a * (β : ℝ)) := by
                    rw [div_mul_cancel₀ _ hden_pos.ne']
              _ = b * (β : ℝ) - a * b * (β : ℝ) ^ 2 := by ring
          rw [hid1, hid2] at hmul_den
          have hpos_term : 0 < a * b * (β : ℝ) ^ 2 :=
            mul_pos (mul_pos ha hb_pos) (sq_pos_of_pos hβ_pos)
          linarith
  · intro hbeta_mul
    refine isProxConvexAtOn_iff.mpr ⟨one_pos, hβ, fun z hzK ↦ ?_⟩
    have hmin_r : r ∈ proxSetOn q K β z :=
      (mem_proxSetOn_real_iff hne hβ).mpr ⟨⟨hr, le_rfl⟩, fun y hyK ↦ by
        have hdiff : (g r + (r - z) ^ 2 / (2 * (β : ℝ))) -
            (g y + (y - z) ^ 2 / (2 * (β : ℝ))) =
            (y - r) * (a * (y + r) + b - (r + y - 2 * z) / (2 * (β : ℝ))) := by
          dsimp only [g]; field_simp [hβ_pos.ne']; ring
        have hyr : y - r ≤ 0 := sub_nonpos.mpr hyK.2
        have hlin : (r + y - 2 * z) / (2 * (β : ℝ)) ≤ a * (y + r) + b := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : r + y - 2 * z ≤ 2 * r := by linarith [hyK.2, hzK.1]
          have hay : 0 ≤ 2 * (β : ℝ) * (a * y) :=
            mul_nonneg (by positivity) (mul_nonneg ha.le hyK.1)
          have hid : (a * (y + r) + b) * (2 * (β : ℝ)) =
              2 * ((β : ℝ) * (a * r + b)) + 2 * (β : ℝ) * (a * y) := by ring
          linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg hyr (sub_nonneg.mpr hlin)]⟩
    have hstrict_r : ∀ y ∈ K, y ≠ r →
        g r + (r - z) ^ 2 / (2 * (β : ℝ)) < g y + (y - z) ^ 2 / (2 * (β : ℝ)) := by
      intro y hyK hyr
      have hdiff : (g r + (r - z) ^ 2 / (2 * (β : ℝ))) -
          (g y + (y - z) ^ 2 / (2 * (β : ℝ))) =
          (y - r) * (a * (y + r) + b - (r + y - 2 * z) / (2 * (β : ℝ))) := by
        dsimp only [g]; field_simp [hβ_pos.ne']; ring
      have hyr_lt : y - r < 0 := sub_neg.mpr (lt_of_le_of_ne hyK.2 hyr)
      have hlin_lt : (r + y - 2 * z) / (2 * (β : ℝ)) < a * (y + r) + b := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : r + y - 2 * z < 2 * r := by linarith [hyK.2, hzK.1, hyr_lt]
        have hay : 0 ≤ 2 * (β : ℝ) * (a * y) :=
          mul_nonneg (by positivity) (mul_nonneg ha.le hyK.1)
        have hid : (a * (y + r) + b) * (2 * (β : ℝ)) =
            2 * ((β : ℝ) * (a * r + b)) + 2 * (β : ℝ) * (a * y) := by ring
        linarith
      linarith [mul_neg_of_neg_of_pos hyr_lt (sub_pos.mpr hlin_lt)]
    refine ⟨⟨r, hmin_r⟩, fun xbar hxbar x hxK ↦ ?_⟩
    have hxbarK := ((mem_proxSetOn_real_iff hne hβ).mp hxbar).1
    have hxbar_eq : xbar = r := by
      by_contra hne_r
      have h1 := ((mem_proxSetOn_real_iff hne hβ).mp hxbar).2 r ⟨hr, le_rfl⟩
      have h2 := hstrict_r xbar hxbarK hne_r
      linarith
    rw [hxbar_eq]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [g]
    have hinner : (1 / (β : ℝ)) * ⟪r - z, x - r⟫_ℝ = ((r - z) / (β : ℝ)) * (x - r) := by
      simp only [one_div, RCLike.inner_apply, conj_trivial]
      ring
    rw [hinner]
    have hdiff_ineq : (-a * r ^ 2 - b * r) -
        ((-a * x ^ 2 - b * x) + ((r - z) / (β : ℝ)) * (x - r)) =
        (x - r) * (a * (r + x) + b - (r - z) / (β : ℝ)) := by ring
    have hxr : x - r ≤ 0 := sub_nonpos.mpr hxK.2
    have hfac : (r - z) / (β : ℝ) ≤ a * (r + x) + b := by
      rw [div_le_iff₀ hβ_pos]
      have h1 : r - z ≤ r := by linarith [hzK.1]
      have hax : 0 ≤ (β : ℝ) * (a * x) := mul_nonneg hβ_pos.le (mul_nonneg ha.le hxK.1)
      have hid : (a * (r + x) + b) * (β : ℝ) =
          (β : ℝ) * (a * r + b) + (β : ℝ) * (a * x) := by ring
      linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg hxr (sub_nonneg.mpr hfac)]

/-- Sharp parameter threshold on `[0, r]`: `g x = -a * x ^ 2 - b * x` (`0 < a`, `0 ≤ b`, `0 ≤ r`,
`0 < a * r + b`, `0 < β`) satisfies `IsProxConvexAtOn 1 β _ (Set.Icc 0 r) (Set.Icc 0 r)` if and
only if `r / (a * r + b) ≤ (β : ℝ)`. -/
theorem isProxConvexAtOn_neg_sq_sub_iff_le_beta {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hab : 0 < a * r + b) {β : ℝ≥0} (hβ : 0 < β) :
    IsProxConvexAtOn 1 β (fun x : ℝ ↦ ((-a * x ^ 2 - b * x : ℝ) : EReal))
      (Set.Icc 0 r) (Set.Icc 0 r) ↔ r / (a * r + b) ≤ (β : ℝ) := by
  rw [isProxConvexAtOn_neg_mul_sq_sub_iff ha hb hr hβ, div_le_iff₀ hab]

/-- One-dimensional lower-slope prox-convexity criterion on `[a, b]`: if `a ≤ b`, `0 < c`,
`0 < β`, `(b - a) / c ≤ (β : ℝ)`, and `c * (x - a) ≤ h x - h a` for all `x ∈ Set.Icc a b`, then
`x ↦ (h x : EReal)` satisfies `IsProxConvexAtOn 1 β _ (Set.Icc a b) (Set.Icc a b)`. -/
theorem isProxConvexAtOn_one_Icc_of_slope_le {a b c : ℝ} {h : ℝ → ℝ} {β : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hβ : 0 < β) (hbound : (b - a) / c ≤ (β : ℝ))
    (hh : ∀ x ∈ Set.Icc a b, c * (x - a) ≤ h x - h a) :
    IsProxConvexAtOn 1 β (fun x : ℝ ↦ (h x : EReal)) (Set.Icc a b) (Set.Icc a b) := by
  set K : Set ℝ := Set.Icc a b
  have hne : K.Nonempty := ⟨a, le_rfl, hab⟩
  have hβ_pos : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have hba_le : b - a ≤ (β : ℝ) * c := (div_le_iff₀ hc).mp hbound
  have hc_ge : (b - a) / (β : ℝ) ≤ c := (div_le_iff₀ hβ_pos).mpr (by linarith)
  refine isProxConvexAtOn_iff.mpr ⟨one_pos, hβ, fun z hzK ↦ ?_⟩
  have hstrict_a : ∀ y ∈ K, y ≠ a →
      h a + (a - z) ^ 2 / (2 * (β : ℝ)) < h y + (y - z) ^ 2 / (2 * (β : ℝ)) := by
    intro y hyK hya
    have hy_gt : a < y := lt_of_le_of_ne hyK.1 (Ne.symm hya)
    have hquad_pos : 0 < c * (y - a) + ((y - z) ^ 2 - (a - z) ^ 2) / (2 * (β : ℝ)) := by
      have hid : c * (y - a) + ((y - z) ^ 2 - (a - z) ^ 2) / (2 * (β : ℝ)) =
          (y - a) * (c + (y + a - 2 * z) / (2 * (β : ℝ))) := by
        field_simp [hβ_pos.ne']; ring
      have hnum_lt : -2 * (b - a) < y + a - 2 * z := by linarith [hy_gt, hzK.2]
      have hdiv_lt : -((b - a) / (β : ℝ)) < (y + a - 2 * z) / (2 * (β : ℝ)) := by
        have h1 : (-2 * (b - a)) / (2 * (β : ℝ)) < (y + a - 2 * z) / (2 * (β : ℝ)) :=
          div_lt_div_of_pos_right hnum_lt (by positivity)
        have heq : (-2 * (b - a)) / (2 * (β : ℝ)) = -((b - a) / (β : ℝ)) := by
          field_simp [hβ_pos.ne']
        linarith
      have hfac : 0 < c + (y + a - 2 * z) / (2 * (β : ℝ)) := by linarith
      rw [hid]
      exact mul_pos (sub_pos.mpr hy_gt) hfac
    rw [sub_div] at hquad_pos
    have hslope : c * (y - a) ≤ h y - h a := hh y hyK
    linarith
  have hmin_a : a ∈ proxSetOn (fun x : ℝ ↦ (h x : EReal)) K β z :=
    (mem_proxSetOn_real_iff hne hβ).mpr ⟨⟨le_rfl, hab⟩, fun y hyK ↦ by
      by_cases hya : y = a
      · subst hya; exact le_rfl
      · exact (hstrict_a y hyK hya).le⟩
  refine ⟨⟨a, hmin_a⟩, fun xbar hxbar x hxK ↦ ?_⟩
  have hxbarK := ((mem_proxSetOn_real_iff hne hβ).mp hxbar).1
  have hxbar_eq : xbar = a := by
    by_contra hne_a
    have h1 := ((mem_proxSetOn_real_iff hne hβ).mp hxbar).2 a ⟨le_rfl, hab⟩
    have h2 := hstrict_a xbar hxbarK hne_a
    linarith
  rw [hxbar_eq]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hinner : (1 / (β : ℝ)) * ⟪a - z, x - a⟫_ℝ = (1 / (β : ℝ)) * ((a - z) * (x - a)) := by
    simp only [one_div, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner]
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hxK.1
  have haz : -(b - a) ≤ a - z := by linarith [hzK.2]
  have hmul_az : -((b - a) * (x - a)) ≤ (a - z) * (x - a) := by
    have h1 := mul_le_mul_of_nonneg_right haz hxa
    linarith
  have hdiv_az : -((b - a) / (β : ℝ) * (x - a)) ≤ (1 / (β : ℝ)) * ((a - z) * (x - a)) := by
    have h1 := mul_le_mul_of_nonneg_left hmul_az (show 0 ≤ 1 / (β : ℝ) by positivity)
    have h2 : (1 / (β : ℝ)) * -((b - a) * (x - a)) = -((b - a) / (β : ℝ) * (x - a)) := by ring
    linarith
  have hc_mul : (b - a) / (β : ℝ) * (x - a) ≤ c * (x - a) :=
    mul_le_mul_of_nonneg_right hc_ge hxa
  have hslope : c * (x - a) ≤ h x - h a := hh x hxK
  linarith

/-- One-dimensional lower-slope `IsProxConvexOn` criterion on `[a, b]`: under the hypotheses of
`isProxConvexAtOn_one_Icc_of_slope_le`, `x ↦ (h x : EReal)` is `IsProxConvexOn β _ (Set.Icc a b)`.
-/
theorem isProxConvexOn_Icc_of_slope_le {a b c : ℝ} {h : ℝ → ℝ} {β : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hβ : 0 < β) (hbound : (b - a) / c ≤ (β : ℝ))
    (hh : ∀ x ∈ Set.Icc a b, c * (x - a) ≤ h x - h a) :
    IsProxConvexOn β (fun x : ℝ ↦ (h x : EReal)) (Set.Icc a b) :=
  isProxConvexOn_iff.mpr ⟨isClosed_Icc, fun _ ↦ EReal.coe_ne_bot _,
    ⟨a, ⟨le_rfl, hab⟩, EReal.coe_ne_top _⟩, 1, one_pos,
    isProxConvexAtOn_one_Icc_of_slope_le hab hc hβ hbound hh⟩

/-- Linear-plus-monotone `IsProxConvexAtOn` criterion on `[a, b]`: if `a ≤ b`, `0 < c`, `0 < β`,
`(b - a) / c ≤ (β : ℝ)`, and `f` is monotone on `Set.Icc a b`, then
`x ↦ ((c * x + f x : ℝ) : EReal)` satisfies `IsProxConvexAtOn 1 β _ (Set.Icc a b) (Set.Icc a b)`.
-/
theorem isProxConvexAtOn_one_Icc_mul_add_monotoneOn {a b c : ℝ} {f : ℝ → ℝ} {β : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hβ : 0 < β) (hbound : (b - a) / c ≤ (β : ℝ))
    (hf : MonotoneOn f (Set.Icc a b)) :
    IsProxConvexAtOn 1 β (fun x : ℝ ↦ ((c * x + f x : ℝ) : EReal))
      (Set.Icc a b) (Set.Icc a b) :=
  isProxConvexAtOn_one_Icc_of_slope_le (h := fun x ↦ c * x + f x) hab hc hβ hbound
    fun x hx ↦ by linarith [hf ⟨le_rfl, hab⟩ hx hx.1]

/-- Linear-plus-monotone `IsProxConvexOn` criterion on `[a, b]`. -/
theorem isProxConvexOn_Icc_mul_add_monotoneOn {a b c : ℝ} {f : ℝ → ℝ} {β : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hβ : 0 < β) (hbound : (b - a) / c ≤ (β : ℝ))
    (hf : MonotoneOn f (Set.Icc a b)) :
    IsProxConvexOn β (fun x : ℝ ↦ ((c * x + f x : ℝ) : EReal)) (Set.Icc a b) :=
  isProxConvexOn_Icc_of_slope_le (h := fun x ↦ c * x + f x) hab hc hβ hbound
    fun x hx ↦ by linarith [hf ⟨le_rfl, hab⟩ hx hx.1]

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsProxConvexOn (1 : ℝ≥0) (fun _ : H ↦ ((0 : ℝ) : EReal)) Set.univ :=
  isProxConvexOn_coe_of_convexOn ⟨0, Set.mem_univ 0⟩ isClosed_univ convex_univ
    (convexOn_const 0 convex_univ) continuousOn_const.lowerSemicontinuousOn one_pos

example :
    IsProxConvexOn (1 : ℝ≥0) (fun y : ℝ ↦ (y : EReal)) (Set.Ici 0) :=
  isProxConvexOn_coe_of_convexOn ⟨0, le_rfl⟩ isClosed_Ici (convex_Ici 0)
    (convexOn_id (convex_Ici 0)) continuousOn_id.lowerSemicontinuousOn one_pos

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    let K : Set H := {x | (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
    ¬ Convex ℝ K ∧ IsProxConvexOn (1 : ℝ≥0) (fun x ↦ ((2 * ‖x‖ ^ 2 : ℝ) : EReal)) K :=
  exists_nonconvex_annulus_isProxConvexOn (by norm_num) (by norm_num) (by norm_num) one_pos

example :
    IsProxConvexOn (1 : ℝ≥0) (fun x : ℝ ↦ ((‖x‖ ^ 2 : ℝ) : EReal))
      {x : ℝ | (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
  simpa only [one_mul] using isProxConvexOn_norm_sq_annulus (H := ℝ) zero_le_one one_pos
    ⟨(1 : ℝ), by rw [mem_ofPred_eq, norm_one]; exact ⟨le_rfl, by norm_num⟩⟩

example :
    IsProxConvexAtOn 1 (NNReal.mk 2 (by norm_num))
      (fun x : ℝ ↦ ((-2 * x ^ 2 - 0 * x : ℝ) : EReal)) (Set.Icc 0 3) (Set.Icc 0 3) ∧
      ¬ IsProxConvexAtOn 1 (NNReal.mk (1 / 4) (by norm_num))
        (fun x : ℝ ↦ ((-2 * x ^ 2 - 0 * x : ℝ) : EReal)) (Set.Icc 0 3) (Set.Icc 0 3) := by
  rw [isProxConvexAtOn_neg_mul_sq_sub_iff (by norm_num) le_rfl (by norm_num)
      (NNReal.coe_pos.1 (by norm_num)),
    isProxConvexAtOn_neg_mul_sq_sub_iff (by norm_num) le_rfl (by norm_num)
      (NNReal.coe_pos.1 (by norm_num))]
  simp only [NNReal.coe_mk]
  norm_num

example :
    IsProxConvexAtOn 1 (1 : ℝ≥0) (fun x : ℝ ↦ ((-1 * x ^ 2 - 1 * x : ℝ) : EReal))
      (Set.Icc 0 1) (Set.Icc 0 1) :=
  (isProxConvexAtOn_neg_sq_sub_iff_le_beta one_pos zero_le_one zero_le_one (by norm_num)
    one_pos).mpr (by norm_num)

example :
    IsProxConvexOn (NNReal.mk (1 / 5) (by norm_num))
      (fun x : ℝ ↦ ((5 * x + -(2 - x) ^ 2 : ℝ) : EReal)) (Set.Icc 1 2) :=
  isProxConvexOn_Icc_mul_add_monotoneOn (by norm_num) (by norm_num)
    (NNReal.coe_pos.1 (by norm_num)) (by simp only [NNReal.coe_mk]; norm_num)
    fun x hx y hy hxy ↦ by nlinarith [hx.2, hy.2, hxy]

end ConcreteCriteriaAndWitnesses

end PaperLib.VariationalAnalysis
