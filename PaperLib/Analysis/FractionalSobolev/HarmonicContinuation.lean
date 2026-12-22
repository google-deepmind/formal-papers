module

public import PaperLib.Analysis.FractionalSobolev.HarmonicMorseStability

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

/-!
# Clopen Parametric Continuation and `C¹` Ground-State Branches

Building on `PaperLib.Analysis.FractionalSobolev.HarmonicMorseStability`, this module establishes
purely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Connected clopen uniqueness continuation and parametric Banach contraction in `L^q(E)`**:
   `subsingleton_of_compact_continuation`, `continuousLinearEquiv_one_sub_of_injective`, and
   `exists_local_fixedPoint_of_continuousWithinAt`.
2. **Two-leg `(1, -1) → (s₀, -1) → (s₀, λ₀)` continuation and `C¹` ground-state branches**:
   `posMorseOneLpSet`, `subsingleton_posMorseOne_of_continuation`,
   `tendsto_of_unique_groundState_branch`, `hasStrictFDerivAt_of_unique_nondegenerate_branch`, and
   `differentiableAt_harmonicMass_of_differentiableAt`.

## Main declarations

* `PaperLib.RealFracSobolev.subsingleton_of_compact_continuation`,
  `PaperLib.RealFracSobolev.continuousLinearEquiv_one_sub_of_injective`,
  `PaperLib.RealFracSobolev.exists_local_fixedPoint_of_continuousWithinAt`.
* `PaperLib.RealFracSobolev.posMorseOneLpSet`,
  `PaperLib.RealFracSobolev.subsingleton_posMorseOne_of_continuation`,
  `PaperLib.RealFracSobolev.tendsto_of_unique_groundState_branch`,
  `PaperLib.RealFracSobolev.hasStrictFDerivAt_of_unique_nondegenerate_branch`,
  `PaperLib.RealFracSobolev.differentiableAt_harmonicMass_of_differentiableAt`.

## References

* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
  TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib.RealFracSobolev

/-! ### 1. Connected Clopen Continuation and Parametric Banach Contraction -/

section AbstractContinuation

/-- **Clopen uniqueness continuation on `[a, b]`**: if `F : ℝ → Set X` has sequentially compact
graph over `Icc a b`, admits a continuous local selection and local uniqueness ball around every
`(t₀, x₀)` with `x₀ ∈ F t₀`, and `(F a).Subsingleton`, then `(F t).Subsingleton` for all
`t ∈ Icc a b`. -/
theorem subsingleton_of_compact_continuation {X : Type*} [MetricSpace X] {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → Set X) (ha : (F a).Subsingleton)
    (hcomp : ∀ (t : ℕ → ℝ) (x : ℕ → X) (t₀ : ℝ),
      (∀ n, t n ∈ Icc a b ∧ x n ∈ F (t n)) → Tendsto t atTop (𝓝 t₀) →
      ∃ x₀ ∈ F t₀, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 x₀))
    (hloc_exist : ∀ t₀ ∈ Icc a b, ∀ x₀ ∈ F t₀,
      ∃ δ > 0, ∃ γ : ℝ → X, ContinuousWithinAt γ (Icc a b) t₀ ∧ γ t₀ = x₀ ∧
        ∀ t ∈ Icc a b, |t - t₀| < δ → γ t ∈ F t)
    (hloc_uniq : ∀ t₀ ∈ Icc a b, ∀ x₀ ∈ F t₀,
      ∃ δ > 0, ∃ r > 0, ∀ t ∈ Icc a b, |t - t₀| < δ →
        (F t ∩ Metric.closedBall x₀ r).Subsingleton) :
    ∀ t ∈ Icc a b, (F t).Subsingleton := by
  let I := Icc a b
  have hI_conn : ConnectedSpace I := Subtype.connectedSpace ⟨⟨a, le_rfl, hab⟩, isPreconnected_Icc⟩
  set V : Set I := {τ : I | (F τ.val).Subsingleton}
  have hclosed : IsClosed V := by
    refine IsSeqClosed.isClosed fun τ τ₀ hτV hτ_lim y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨δ₁, hδ₁, γ₁, hγ₁_c, hγ₁_0, hγ₁_mem⟩ := hloc_exist τ₀.val τ₀.property y₁ hy₁
    obtain ⟨δ₂, hδ₂, γ₂, hγ₂_c, hγ₂_0, hγ₂_mem⟩ := hloc_exist τ₀.val τ₀.property y₂ hy₂
    have hval_lim : Tendsto (fun n ↦ (τ n).val) atTop (𝓝 τ₀.val) :=
      continuous_subtypeVal.continuousAt.tendsto.comp hτ_lim
    have hnhdsW : Tendsto (fun n ↦ (τ n).val) atTop (𝓝[I] τ₀.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨hval_lim, .of_forall fun n ↦ (τ n).property⟩
    have hlim1 : Tendsto (fun n ↦ γ₁ (τ n).val) atTop (𝓝 y₁) := hγ₁_0 ▸ hγ₁_c.tendsto.comp hnhdsW
    have hlim2 : Tendsto (fun n ↦ γ₂ (τ n).val) atTop (𝓝 y₂) := hγ₂_0 ▸ hγ₂_c.tendsto.comp hnhdsW
    have hev_eq : (fun n ↦ γ₂ (τ n).val) =ᶠ[atTop] fun n ↦ γ₁ (τ n).val := by
      have hd1 : ∀ᶠ n in atTop, |(τ n).val - τ₀.val| < δ₁ := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hval_lim δ₁ hδ₁
      have hd2 : ∀ᶠ n in atTop, |(τ n).val - τ₀.val| < δ₂ := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hval_lim δ₂ hδ₂
      filter_upwards [hd1, hd2] with n hn1 hn2
      exact (hτV n (hγ₁_mem (τ n).val (τ n).property hn1) (hγ₂_mem (τ n).val
          (τ n).property hn2)).symm
    exact tendsto_nhds_unique hlim1 (hlim2.congr' hev_eq)
  have hopen : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro τ₀ hτ₀V
    by_contra hnot
    push Not at hnot
    have hseq : ∀ n : ℕ, ∃ τ : I, dist τ τ₀ < 1 / ((n : ℝ) + 1) ∧
        ∃ x ∈ F τ.val, ∃ y ∈ F τ.val, x ≠ y := fun n ↦ by
      obtain ⟨τ, hτ_ball, hτ_not⟩ := Set.not_subset.mp (hnot (1 / ((n : ℝ) + 1)) (by positivity))
      obtain ⟨x, hx, y, hy, hne⟩ := Set.not_subsingleton_iff.mp hτ_not
      exact ⟨τ, mem_ball.mp hτ_ball, x, hx, y, hy, hne⟩
    choose τ hτ_dist x hx y hy hxy_ne using hseq
    have hτ_lim : Tendsto (fun n ↦ (τ n).val) atTop (𝓝 τ₀.val) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
      refine ⟨N, fun n hn ↦ lt_of_lt_of_le (hτ_dist n) ?_⟩
      have hcast : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
      exact (one_div_le_one_div_of_le (by positivity) hcast).trans hN.le
    obtain ⟨x₀, hx₀, ψ₁, hψ₁, hx_lim⟩ :=
      hcomp (fun n ↦ (τ n).val) x τ₀.val (fun n ↦ ⟨(τ n).property, hx n⟩) hτ_lim
    obtain ⟨y₀, hy₀, ψ₂, hψ₂, hy_lim⟩ :=
      hcomp (fun k ↦ (τ (ψ₁ k)).val) (fun k ↦ y (ψ₁ k)) τ₀.val
        (fun k ↦ ⟨(τ (ψ₁ k)).property, hy (ψ₁ k)⟩) (hτ_lim.comp hψ₁.tendsto_atTop)
    have hxy₀ : x₀ = y₀ := hτ₀V hx₀ hy₀
    subst hxy₀
    obtain ⟨δ, hδ_pos, r, hr_pos, huniq⟩ := hloc_uniq τ₀.val τ₀.property x₀ hx₀
    have hsub_t : Tendsto (fun m ↦ (τ (ψ₁ (ψ₂ m))).val) atTop (𝓝 τ₀.val) :=
      (hτ_lim.comp hψ₁.tendsto_atTop).comp hψ₂.tendsto_atTop
    have hsub_x : Tendsto (fun m ↦ x (ψ₁ (ψ₂ m))) atTop (𝓝 x₀) :=
      hx_lim.comp hψ₂.tendsto_atTop
    have hd_t : ∀ᶠ m in atTop, |(τ (ψ₁ (ψ₂ m))).val - τ₀.val| < δ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hsub_t δ hδ_pos
    have hd_x : ∀ᶠ m in atTop, x (ψ₁ (ψ₂ m)) ∈ Metric.closedBall x₀ r :=
      (Metric.tendsto_nhds.mp hsub_x r hr_pos).mono fun _ hm ↦ le_of_lt hm
    have hd_y : ∀ᶠ m in atTop, y (ψ₁ (ψ₂ m)) ∈ Metric.closedBall x₀ r :=
      (Metric.tendsto_nhds.mp hy_lim r hr_pos).mono fun _ hm ↦ le_of_lt hm
    obtain ⟨m, hmt, hmx, hmy⟩ := (hd_t.and (hd_x.and hd_y)).exists
    exact hxy_ne (ψ₁ (ψ₂ m))
      (huniq (τ (ψ₁ (ψ₂ m))).val (τ (ψ₁ (ψ₂ m))).property hmt
        ⟨hx (ψ₁ (ψ₂ m)), hmx⟩ ⟨hy (ψ₁ (ψ₂ m)), hmy⟩)
  have huniv : V = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨a, le_rfl, hab⟩, ha⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : I) ∈ V := huniv ▸ mem_univ _
  exact hmem

/-- **Riesz–Fredholm linear isomorphism**: if `K : X →L[ℝ] X` is compact on a real Banach space `X`
and `1` is not an eigenvalue (`∀ x, K x = x → x = 0`), then `1 - K` is a continuous linear
equivalence `X ≃L[ℝ] X`. -/
theorem continuousLinearEquiv_one_sub_of_injective {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {K : X →L[ℝ] X} (hK : IsCompactOperator K)
    (hinj : ∀ x : X, K x = x → x = 0) :
    ∃ e : X ≃L[ℝ] X, (e : X →L[ℝ] X) = 1 - K := by
  rcases hK.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero with heig | hres
  · obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
    have hKx : K x = x := by
      simpa only [one_smul, ContinuousLinearMap.coe_coe] using hx.apply_eq_smul
    exact absurd (hinj x hKx) hx.2
  · have hunit : IsUnit (1 - K : X →L[ℝ] X) := by
      simpa only [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul]
        using hres
    have hbij : Function.Bijective (1 - K : X →L[ℝ] X) :=
      ContinuousLinearMap.isUnit_iff_bijective.mp hunit
    exact ⟨ContinuousLinearEquiv.ofBijective (1 - K)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩

/-- **Parametric Banach contraction for Birman–Schwinger fixed points**: given a `C¹` subcritical
Nemytskii kernel `hK`, an operator family `A : ℝ → (L^{q'}(E) →L[ℝ] L^q(E))` norm-continuous within
`S` at `t₀ ∈ S`, and a fixed point `w₀ = A t₀ (N(w₀))` such that `A t₀` is compact and
`h = A t₀ (DN(w₀) h) → h = 0`, there exist `δ > 0`, `r > 0`, and `γ : ℝ → L^q(E)` continuous within
`S` at `t₀` with `γ t₀ = w₀` giving the unique fixed point of `w = A t (N(w))` in
`closedBall w₀ r` for `t ∈ S ∩ (t₀ - δ, t₀ + δ)`. -/
theorem exists_local_fixedPoint_of_continuousWithinAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : ℝ} {φ φ' : ℝ → ℝ}
    (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {A : ℝ → (Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E))}
    (hA_cont : ContinuousWithinAt A S t₀) (hA_comp : IsCompactOperator (A t₀))
    {w₀ : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)}
    (hw₀ : A t₀ (nemytskiiMap hK w₀) = w₀)
    (hker : ∀ h, A t₀ (nemytskiiDerivCLM hK w₀ h) = h → h = 0) :
    ∃ δ > 0, ∃ r > 0, ∃ γ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure E),
      γ t₀ = w₀ ∧ ContinuousWithinAt γ S t₀ ∧
      (∀ t ∈ S, |t - t₀| < δ →
        γ t ∈ Metric.closedBall w₀ r ∧ A t (nemytskiiMap hK (γ t)) = γ t) ∧
      (∀ t ∈ S, |t - t₀| < δ → ∀ w ∈ Metric.closedBall w₀ r,
        A t (nemytskiiMap hK w) = w → w = γ t) := by
  let Lq := Lp ℝ (ENNReal.ofReal q) (volume : Measure E)
  let N := nemytskiiMap (E := E) hK
  let DN₀ := nemytskiiDerivCLM hK w₀
  have hK_op : IsCompactOperator ((A t₀).comp DN₀) := hA_comp.comp_clm DN₀
  obtain ⟨e, he⟩ := continuousLinearEquiv_one_sub_of_injective hK_op hker
  have he_apply : ∀ h : Lq, e h = h - A t₀ (DN₀ h) := fun h ↦ by
    change ((e : Lq →L[ℝ] Lq) h) = _
    rw [he, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
    rfl
  set Cinv : ℝ := ‖(e.symm : Lq →L[ℝ] Lq)‖ + 1
  have hCinv_pos : 0 < Cinv := by positivity
  set MA : ℝ := ‖A t₀‖ + 1
  have hMA_pos : 0 < MA := by positivity
  have hfderiv := hasStrictFDerivAt_nemytskiiMap hK w₀
  rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff] at hfderiv
  have hεN : 0 < 1 / (4 * Cinv * MA) := by positivity
  have hf_prod := hfderiv hεN
  rw [nhds_prod_eq] at hf_prod
  obtain ⟨U, hU_nhds, hU_prod⟩ :=
    (Filter.eventually_prod_self_iff (r := fun y₁ y₂ : Lq ↦
      ‖N y₁ - N y₂ - DN₀ (y₁ - y₂)‖ ≤ (1 / (4 * Cinv * MA)) * ‖y₁ - y₂‖)).mp hf_prod
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  set r : ℝ := r₁ / 2
  have hr_pos : 0 < r := half_pos hr₁_pos
  have hr_err : ∀ w₁ ∈ Metric.closedBall w₀ r, ∀ w₂ ∈ Metric.closedBall w₀ r,
      ‖N w₁ - N w₂ - DN₀ (w₁ - w₂)‖ ≤ (1 / (4 * Cinv * MA)) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    exact hU_prod w₁
      (hr₁_sub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw₁) (half_lt_self hr₁_pos))))
      w₂
      (hr₁_sub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw₂) (half_lt_self hr₁_pos))))
  set MD : ℝ := ‖DN₀‖ + ‖N w₀‖ + 1
  have hMD_pos : 0 < MD := by positivity
  set η : ℝ := min 1 (min (1 / (4 * Cinv * MD)) (r / (2 * Cinv * MD)))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hA_cont η hη_pos
  let Φ (t : ℝ) (w : Lq) : Lq := w - e.symm (w - A t (N w))
  have hΦ_fp_iff : ∀ (t : ℝ) (w : Lq), Φ t w = w ↔ A t (N w) = w := fun t w ↦ by
    dsimp only [Φ]
    rw [sub_eq_self, AddEquivClass.map_eq_zero_iff, sub_eq_zero, eq_comm]
  have hΦ_lip : ∀ t ∈ S, |t - t₀| < δ →
      ∀ w₁ ∈ Metric.closedBall w₀ r, ∀ w₂ ∈ Metric.closedBall w₀ r,
        ‖Φ t w₁ - Φ t w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
    intro t htS htd w₁ hw₁ w₂ hw₂
    have hAt_dist : ‖A t - A t₀‖ < η := by
      simpa [dist_eq_norm, Real.dist_eq] using hδ htS (by simpa [Real.dist_eq] using htd)
    have hAt_norm : ‖A t‖ ≤ MA := by
      have h1 : ‖A t‖ ≤ ‖A t₀‖ + ‖A t - A t₀‖ := norm_le_insert' (A t) (A t₀)
      have h2 : η ≤ 1 := min_le_left _ _
      dsimp only [MA]; linarith
    have hid : Φ t w₁ - Φ t w₂ =
        e.symm (A t (N w₁ - N w₂ - DN₀ (w₁ - w₂)) + (A t - A t₀) (DN₀ (w₁ - w₂))) := by
      have hlhs : w₁ - w₂ = e.symm (e (w₁ - w₂)) := (e.symm_apply_apply _).symm
      dsimp only [Φ]
      calc (w₁ - e.symm (w₁ - A t (N w₁))) - (w₂ - e.symm (w₂ - A t (N w₂)))
          = (w₁ - w₂) - (e.symm (w₁ - A t (N w₁)) - e.symm (w₂ - A t (N w₂))) := by abel
        _ = e.symm (e (w₁ - w₂) - ((w₁ - A t (N w₁)) - (w₂ - A t (N w₂)))) := by
            conv_lhs => rw [hlhs]
            rw [← map_sub, ← map_sub]
        _ = e.symm (A t (N w₁ - N w₂ - DN₀ (w₁ - w₂)) + (A t - A t₀) (DN₀ (w₁ - w₂))) := by
            congr 1
            rw [he_apply]
            simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
            abel
    rw [hid]
    have hC_le : ‖(e.symm : Lq →L[ℝ] Lq)‖ ≤ Cinv := by dsimp only [Cinv]; linarith
    have ht1 : ‖A t (N w₁ - N w₂ - DN₀ (w₁ - w₂))‖ ≤ (1 / (4 * Cinv)) * ‖w₁ - w₂‖ := by
      calc ‖A t (N w₁ - N w₂ - DN₀ (w₁ - w₂))‖
          ≤ ‖A t‖ * ‖N w₁ - N w₂ - DN₀ (w₁ - w₂)‖ := (A t).le_opNorm _
        _ ≤ MA * ((1 / (4 * Cinv * MA)) * ‖w₁ - w₂‖) :=
            mul_le_mul hAt_norm (hr_err w₁ hw₁ w₂ hw₂) (norm_nonneg _) hMA_pos.le
        _ = (1 / (4 * Cinv)) * ‖w₁ - w₂‖ := by field_simp [hMA_pos.ne', hCinv_pos.ne']
    have ht2 : ‖(A t - A t₀) (DN₀ (w₁ - w₂))‖ ≤ (1 / (4 * Cinv)) * ‖w₁ - w₂‖ := by
      have hη2 : ‖A t - A t₀‖ ≤ 1 / (4 * Cinv * MD) :=
        hAt_dist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hDN_le : ‖DN₀ (w₁ - w₂)‖ ≤ MD * ‖w₁ - w₂‖ := by
        refine (DN₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        dsimp only [MD]; linarith [norm_nonneg (N w₀)]
      calc ‖(A t - A t₀) (DN₀ (w₁ - w₂))‖
          ≤ ‖A t - A t₀‖ * ‖DN₀ (w₁ - w₂)‖ := (A t - A t₀).le_opNorm _
        _ ≤ (1 / (4 * Cinv * MD)) * (MD * ‖w₁ - w₂‖) :=
            mul_le_mul hη2 hDN_le (norm_nonneg _) (by positivity)
        _ = (1 / (4 * Cinv)) * ‖w₁ - w₂‖ := by field_simp [hMD_pos.ne', hCinv_pos.ne']
    calc ‖e.symm (A t (N w₁ - N w₂ - DN₀ (w₁ - w₂)) + (A t - A t₀) (DN₀ (w₁ - w₂)))‖
        ≤ Cinv * ‖A t (N w₁ - N w₂ - DN₀ (w₁ - w₂)) + (A t - A t₀) (DN₀ (w₁ - w₂))‖ :=
          ((e.symm : Lq →L[ℝ] Lq).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
      _ ≤ Cinv * ((1 / (4 * Cinv)) * ‖w₁ - w₂‖ + (1 / (4 * Cinv)) * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) hCinv_pos.le
      _ = (1 / 2) * ‖w₁ - w₂‖ := by field_simp [hCinv_pos.ne']; ring
  have hΦ_center : ∀ t : ℝ, ‖Φ t w₀ - w₀‖ ≤ Cinv * MD * ‖A t - A t₀‖ := fun t ↦ by
    have heq : Φ t w₀ - w₀ = e.symm ((A t - A t₀) (N w₀)) := by
      dsimp only [Φ]
      rw [sub_sub_cancel_left, ← map_neg, show -(w₀ - A t (N w₀)) = A t (N w₀) - w₀ by abel]
      congr 1
      rw [FunLike.coe_sub, Pi.sub_apply, hw₀]
    rw [heq]
    have hC_le : ‖(e.symm : Lq →L[ℝ] Lq)‖ ≤ Cinv := by dsimp only [Cinv]; linarith
    have hNw₀ : ‖N w₀‖ ≤ MD := by dsimp only [MD]; linarith [norm_nonneg DN₀]
    calc ‖e.symm ((A t - A t₀) (N w₀))‖
        ≤ Cinv * ‖(A t - A t₀) (N w₀)‖ :=
          ((e.symm : Lq →L[ℝ] Lq).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
      _ ≤ Cinv * (‖A t - A t₀‖ * MD) :=
          mul_le_mul_of_nonneg_left
            (((A t - A t₀).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hNw₀ (norm_nonneg _))) hCinv_pos.le
      _ = Cinv * MD * ‖A t - A t₀‖ := by ring
  have hΦ_maps : ∀ t ∈ S, |t - t₀| < δ → MapsTo (Φ t) (Metric.closedBall w₀ r)
      (Metric.closedBall w₀ r) := by
    intro t htS htd w hw
    have hw_norm : ‖w - w₀‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    rw [mem_closedBall, dist_eq_norm]
    have hAt_dist : ‖A t - A t₀‖ < η := by
      simpa [dist_eq_norm, Real.dist_eq] using hδ htS (by simpa [Real.dist_eq] using htd)
    have hη3 : ‖A t - A t₀‖ ≤ r / (2 * Cinv * MD) :=
      hAt_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc : ‖Φ t w₀ - w₀‖ ≤ r / 2 :=
      (hΦ_center t).trans ((mul_le_mul_of_nonneg_left hη3 (by positivity)).trans_eq
        (by field_simp [hCinv_pos.ne', hMD_pos.ne']))
    have hl := hΦ_lip t htS htd w hw w₀ (mem_closedBall_self hr_pos.le)
    calc ‖Φ t w - w₀‖ = ‖(Φ t w - Φ t w₀) + (Φ t w₀ - w₀)‖ := by congr 1; abel
      _ ≤ ‖Φ t w - Φ t w₀‖ + ‖Φ t w₀ - w₀‖ := norm_add_le _ _
      _ ≤ (1 / 2) * r + r / 2 := add_le_add (hl.trans (by linarith)) hc
      _ = r := by ring
  have hex_uniq : ∀ t : ℝ, t ∈ S → |t - t₀| < δ →
      ∃! w : Lq, w ∈ Metric.closedBall w₀ r ∧ A t (N w) = w := by
    intro t htS htd
    let B : Set Lq := Metric.closedBall w₀ r
    have : IsClosed B := isClosed_closedBall
    have hB_comp : CompleteSpace B := inferInstance
    have hB_ne : Nonempty B := ⟨⟨w₀, mem_closedBall_self hr_pos.le⟩⟩
    let fB : B → B := (hΦ_maps t htS htd).restrict (Φ t) B B
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) fB := by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
      change dist (Φ t u.val) (Φ t v.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u.val v.val
      simpa [dist_eq_norm] using hΦ_lip t htS htd u.val u.property v.val v.property
    let w_star := hcontr.fixedPoint fB
    have hfp : Φ t w_star.val = w_star.val := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    refine ⟨w_star.val, ⟨w_star.property, (hΦ_fp_iff t w_star.val).mp hfp⟩, fun y ⟨hyB, hyfp⟩ ↦ ?_⟩
    have hy_fB : IsFixedPt fB (⟨y, hyB⟩ : B) := Subtype.ext ((hΦ_fp_iff t y).mpr hyfp)
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hy_fB)
  classical
  let γ (t : ℝ) : Lq :=
    if ht : t ∈ S ∧ |t - t₀| < δ then (hex_uniq t ht.1 ht.2).choose else w₀
  have hγ_spec : ∀ t ∈ S, |t - t₀| < δ →
      γ t ∈ Metric.closedBall w₀ r ∧ A t (N (γ t)) = γ t := fun t htS htd ↦ by
    have ht : t ∈ S ∧ |t - t₀| < δ := ⟨htS, htd⟩
    dsimp only [γ]; simp only [ht]
    exact (hex_uniq t htS htd).choose_spec.1
  have hγ_uniq : ∀ t ∈ S, |t - t₀| < δ → ∀ w ∈ Metric.closedBall w₀ r,
      A t (N w) = w → w = γ t := fun t htS htd w hwB hwfp ↦ by
    have ht : t ∈ S ∧ |t - t₀| < δ := ⟨htS, htd⟩
    dsimp only [γ]; simp only [ht]
    exact (hex_uniq t htS htd).choose_spec.2 w ⟨hwB, hwfp⟩
  have hγ_t₀ : γ t₀ = w₀ :=
    (hγ_uniq t₀ ht₀ (by simp [hδ_pos]) w₀ (mem_closedBall_self hr_pos.le) hw₀).symm
  have hγ_cont : ContinuousWithinAt γ S t₀ := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hεA : 0 < ε / (2 * Cinv * MD) := by positivity
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp hA_cont
      (ε / (2 * Cinv * MD)) hεA
    refine ⟨min δ δ', lt_min hδ_pos hδ'_pos, fun {t} htS htd ↦ ?_⟩
    have htd1 : |t - t₀| < δ :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using htd) (min_le_left _ _)
    have htd2 : dist t t₀ < δ' := lt_of_lt_of_le htd (min_le_right _ _)
    obtain ⟨hγB, hγfp⟩ := hγ_spec t htS htd1
    have hΦγ : Φ t (γ t) = γ t := (hΦ_fp_iff t (γ t)).mpr hγfp
    have hlip0 := hΦ_lip t htS htd1 (γ t) hγB w₀ (mem_closedBall_self hr_pos.le)
    have htri : ‖γ t - w₀‖ ≤ (1 / 2) * ‖γ t - w₀‖ + ‖Φ t w₀ - w₀‖ := by
      calc ‖γ t - w₀‖ = ‖(Φ t (γ t) - Φ t w₀) + (Φ t w₀ - w₀)‖ := by rw [hΦγ]; congr 1; abel
        _ ≤ ‖Φ t (γ t) - Φ t w₀‖ + ‖Φ t w₀ - w₀‖ := norm_add_le _ _
        _ ≤ (1 / 2) * ‖γ t - w₀‖ + ‖Φ t w₀ - w₀‖ := add_le_add hlip0 le_rfl
    have hAt_lt : ‖A t - A t₀‖ < ε / (2 * Cinv * MD) := by
      simpa [dist_eq_norm] using hδ' htS htd2
    have hbound : ‖γ t - w₀‖ ≤ 2 * (Cinv * MD * ‖A t - A t₀‖) := by linarith [hΦ_center t]
    have hlt_ε : 2 * (Cinv * MD * (ε / (2 * Cinv * MD))) = ε := by
      field_simp [hCinv_pos.ne', hMD_pos.ne']
    rw [hγ_t₀, dist_eq_norm]
    exact lt_of_le_of_lt hbound (by nlinarith)
  exact ⟨δ, hδ_pos, r, hr_pos, γ, hγ_t₀, hγ_cont, hγ_spec, hγ_uniq⟩

end AbstractContinuation

/-! ### 2. Two-Leg `(1, -1) → (s₀, -1) → (s₀, λ₀)` Continuation and `C¹` Ground-State Branches -/

section TwoLegAndC1Branch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L^q(E)` carrier of nonzero a.e.-nonnegative Morse-index-`1` weak solutions at `(s, λ)`. -/
def posMorseOneLpSet [Nontrivial E] (s q lam : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    Set (Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :=
  {w | ∃ (hs : 0 < s) (hq : IsHarmonicSobolevSubcritical E s q),
    ∃ u : HarmonicFracSobolev E hs,
      u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
        IsHarmonicWeakSolution q lam u ∧ HasHarmonicMorseIndexOne q lam u ∧
        harmonicToLpQCLM hs hq.1.le hq.2 u = w}

private lemma compact_continuation_leg [Nontrivial E] {q a b : ℝ} (hab : a ≤ b) (hq2 : 2 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (s_of lam_of : ℝ → ℝ)
    (hs_of : ∀ t ∈ Icc a b, 0 < s_of t)
    (hs₁_of : ∀ t ∈ Icc a b, s_of t ≤ 1)
    (hq_of : ∀ t ∈ Icc a b, IsHarmonicSobolevSubcritical E (s_of t) q)
    (hlam_of : ∀ (t : ℝ) (ht : t ∈ Icc a b), lam_of t < harmonicFirstEigenvalue E (hs_of t ht))
    (A_of : ℝ → (Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E)))
    (hA_eq : ∀ (t : ℝ) (ht : t ∈ Icc a b),
      A_of t = harmonicShiftedResolventLpQ (hs_of t ht) (hq_of t ht) (hlam_of t ht))
    (hA_cont : ContinuousOn A_of (Icc a b))
    (hapriori : ∃ C : ℝ, ∀ (t : ℝ) (_ : t ∈ Icc a b)
      (w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)),
      w ∈ posMorseOneLpSet (E := E) (s_of t) q (lam_of t) → ‖w‖ ≤ C)
    (hnd : ∀ (t : ℝ) (ht : t ∈ Icc a b) (u : HarmonicFracSobolev E (hs_of t ht)),
      u ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q (lam_of t) u → HasHarmonicMorseIndexOne q (lam_of t) u →
      IsHarmonicNondegenerate q (lam_of t) u)
    (hend : (posMorseOneLpSet (E := E) (s_of a) q (lam_of a)).Subsingleton ∨
      (posMorseOneLpSet (E := E) (s_of b) q (lam_of b)).Subsingleton) :
    ∀ t ∈ Icc a b, (posMorseOneLpSet (E := E) (s_of t) q (lam_of t)).Subsingleton := by
  classical
  let dir : ℝ := if (posMorseOneLpSet (E := E) (s_of a) q (lam_of a)).Subsingleton then 1 else -1
  let base : ℝ := if (posMorseOneLpSet (E := E) (s_of a) q (lam_of a)).Subsingleton then a else b
  let θ (r : ℝ) : ℝ := base + dir * r
  have hθ_mem : ∀ r ∈ Icc 0 (b - a), θ r ∈ Icc a b := fun r ⟨hr0, hr1⟩ ↦ by
    dsimp only [θ, base, dir]
    split_ifs <;> constructor <;> linarith
  have hθ_cont : Continuous θ := continuous_const.add (continuous_const.mul continuous_id)
  let F (r : ℝ) := posMorseOneLpSet (E := E) (s_of (θ r)) q (lam_of (θ r))
  have hF0 : (F 0).Subsingleton := by
    dsimp only [F, θ, base, dir]
    split_ifs with ha_sub
    · simpa using ha_sub
    · simpa using hend.resolve_left ha_sub
  obtain ⟨Cap, hCap⟩ := hapriori
  set Cpos : ℝ := max Cap 1
  obtain ⟨MA, hMA_pos, hMA⟩ : ∃ MA : ℝ, 0 < MA ∧ ∀ t ∈ Icc a b, ‖A_of t‖ ≤ MA := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hA_cont).isBounded.exists_norm_le
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun t ht ↦ le_trans (hM _ ⟨t, ht, rfl⟩) (le_max_left _ _)⟩
  let Ktr := isSubcritNemytskiiKernel_trunc hq2
  have hcomp_F : ∀ (r_seq : ℕ → ℝ)
      (w_seq : ℕ → Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) (r₀ : ℝ),
      (∀ n, r_seq n ∈ Icc 0 (b - a) ∧ w_seq n ∈ F (r_seq n)) →
      Tendsto r_seq atTop (𝓝 r₀) →
      ∃ w₀ ∈ F r₀, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w_seq ∘ ψ) atTop (𝓝 w₀) := by
    intro r_seq w_seq r₀ hseq hr_lim
    have hr₀ : r₀ ∈ Icc 0 (b - a) :=
      isClosed_Icc.mem_of_tendsto hr_lim (.of_forall fun n ↦ (hseq n).1)
    have ht₀ : θ r₀ ∈ Icc a b := hθ_mem r₀ hr₀
    have ht_seq : ∀ n, θ (r_seq n) ∈ Icc a b := fun n ↦ hθ_mem (r_seq n) (hseq n).1
    have ht_lim : Tendsto (fun n ↦ θ (r_seq n)) atTop (𝓝 (θ r₀)) :=
      (hθ_cont.tendsto r₀).comp hr_lim
    have hAt_lim : Tendsto (fun n ↦ A_of (θ (r_seq n))) atTop (𝓝 (A_of (θ r₀))) :=
      (hA_cont (θ r₀) ht₀).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, .of_forall ht_seq⟩)
    have hdata : ∀ n, ∃ u : HarmonicFracSobolev E (hs_of (θ (r_seq n)) (ht_seq n)),
        u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
        IsHarmonicWeakSolution q (lam_of (θ (r_seq n))) u ∧
        HasHarmonicMorseIndexOne q (lam_of (θ (r_seq n))) u ∧
        harmonicToLpQCLM (hs_of (θ (r_seq n)) (ht_seq n))
          (hq_of (θ (r_seq n)) (ht_seq n)).1.le (hq_of (θ (r_seq n)) (ht_seq n)).2 u =
          w_seq n := by
      intro n
      obtain ⟨hs', _, u, hu_ne, hnn, hweak, hmorse, hJu⟩ := (hseq n).2
      have hhs : hs' = hs_of (θ (r_seq n)) (ht_seq n) := Subsingleton.elim _ _
      subst hhs
      exact ⟨u, hu_ne, hnn, hweak, hmorse, hJu⟩
    choose un hun_ne hun_nn hun_weak hun_morse hun_J using hdata
    have hw_fp : ∀ n,
        w_seq n ≠ 0 ∧ A_of (θ (r_seq n)) (nemytskiiTrunc hq2 (w_seq n)) = w_seq n := by
      intro n
      rw [hA_eq (θ (r_seq n)) (ht_seq n)]
      exact (truncFixedPoint_iff_nonneg_weakSolution (hs₁_of _ (ht_seq n))
        (hq_of _ (ht_seq n)) (hlam_of _ (ht_seq n)) (w_seq n)).mpr
        ⟨un n, hun_ne n, hun_nn n, hun_weak n, hun_J n⟩
    have hw_lower : ∀ n, (1 / MA) ^ (1 / (q - 2)) ≤ ‖w_seq n‖ := fun n ↦ by
      have hw_pos : 0 < ‖w_seq n‖ := norm_pos_iff.mpr (hw_fp n).1
      have h1 : ‖w_seq n‖ ≤ MA * ‖w_seq n‖ ^ (q - 1) := by
        calc ‖w_seq n‖ = ‖A_of (θ (r_seq n)) (nemytskiiTrunc hq2 (w_seq n))‖ :=
              congrArg norm (hw_fp n).2.symm
          _ ≤ ‖A_of (θ (r_seq n))‖ * ‖nemytskiiTrunc hq2 (w_seq n)‖ :=
              (A_of (θ (r_seq n))).le_opNorm _
          _ ≤ MA * ‖w_seq n‖ ^ (q - 1) :=
              mul_le_mul (hMA _ (ht_seq n)) (norm_nemytskiiMap_le Ktr (w_seq n))
                (norm_nonneg _) hMA_pos.le
      have hpow : ‖w_seq n‖ ^ (q - 1) = ‖w_seq n‖ * ‖w_seq n‖ ^ (q - 2) := by
        calc ‖w_seq n‖ ^ (q - 1) = ‖w_seq n‖ ^ (1 : ℝ) * ‖w_seq n‖ ^ (q - 2) := by
              rw [← Real.rpow_add hw_pos]; congr 1; ring
          _ = ‖w_seq n‖ * ‖w_seq n‖ ^ (q - 2) := by rw [Real.rpow_one]
      rw [hpow] at h1
      have h2 : 1 / MA ≤ ‖w_seq n‖ ^ (q - 2) :=
        (div_le_iff₀' hMA_pos).mpr (le_of_mul_le_mul_left (by linarith) hw_pos)
      have hqm2 : 0 < q - 2 := sub_pos.mpr hq2
      have h3 := Real.rpow_le_rpow (by positivity) h2 (one_div_nonneg.mpr hqm2.le)
      rwa [← Real.rpow_mul hw_pos.le, mul_one_div_cancel hqm2.ne', Real.rpow_one] at h3
    let g_seq (n : ℕ) := nemytskiiTrunc hq2 (w_seq n)
    have hg_bdd : ∀ n, ‖g_seq n‖ ≤ Cpos ^ (q - 1) := fun n ↦ by
      have hw_le : ‖w_seq n‖ ≤ Cpos :=
        (hCap (θ (r_seq n)) (ht_seq n) (w_seq n) (hseq n).2).trans (le_max_left _ _)
      exact (norm_nemytskiiMap_le Ktr (w_seq n)).trans
        (Real.rpow_le_rpow (norm_nonneg _) hw_le (by linarith))
    have hcomp₀ : IsCompactOperator (A_of (θ r₀)) := by
      rw [hA_eq (θ r₀) ht₀]
      exact isCompactOperator_harmonicShiftedResolventLpQ _ _ _
    obtain ⟨Kset, hKset, hKsub⟩ := hcomp₀.image_closedBall_subset_compact (Cpos ^ (q - 1))
    obtain ⟨w₀, _, ψ, hψ, hy_lim⟩ := hKset.tendsto_subseq fun n ↦
      hKsub ⟨g_seq n, mem_closedBall_zero_iff.mpr (hg_bdd n), rfl⟩
    have hw_sub_lim : Tendsto (w_seq ∘ ψ) atTop (𝓝 w₀) := by
      have hdiff : Tendsto (fun k ↦ (A_of (θ (r_seq (ψ k))) - A_of (θ r₀)) (g_seq (ψ k)))
          atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h0 : Tendsto (fun k ↦ ‖A_of (θ (r_seq (ψ k))) - A_of (θ r₀)‖ * Cpos ^ (q - 1))
            atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
            (hAt_lim.comp hψ.tendsto_atTop)).mul_const (Cpos ^ (q - 1))
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
        rw [sub_zero]
        exact ((A_of (θ (r_seq (ψ k))) - A_of (θ r₀)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hg_bdd (ψ k)) (norm_nonneg _))
      have hsum := hy_lim.add hdiff
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      change A_of (θ r₀) (g_seq (ψ k)) +
        (A_of (θ (r_seq (ψ k))) - A_of (θ r₀)) (g_seq (ψ k)) = w_seq (ψ k)
      rw [FunLike.coe_sub, Pi.sub_apply, add_sub_cancel]
      exact (hw_fp (ψ k)).2
    have hw₀_ne : w₀ ≠ 0 := by
      have hge := ge_of_tendsto hw_sub_lim.norm (.of_forall fun k ↦ hw_lower (ψ k))
      have hpos : 0 < (1 / MA) ^ (1 / (q - 2)) :=
        Real.rpow_pos_of_pos (div_pos zero_lt_one hMA_pos) _
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos hge)
    have hw₀_fp : harmonicShiftedResolventLpQ (hs_of (θ r₀) ht₀) (hq_of (θ r₀) ht₀)
        (hlam_of (θ r₀) ht₀) (nemytskiiTrunc hq2 w₀) = w₀ := by
      rw [← hA_eq (θ r₀) ht₀]
      have hlhs := tendsto_clm_apply_seq (hAt_lim.comp hψ.tendsto_atTop)
        (((hasStrictFDerivAt_nemytskiiMap Ktr w₀).continuousAt.tendsto).comp hw_sub_lim)
      exact tendsto_nhds_unique hlhs (hw_sub_lim.congr fun k ↦ (hw_fp (ψ k)).2.symm)
    obtain ⟨u₀, hu₀_ne, hu₀_nn, hu₀_weak, hJu₀⟩ :=
      (truncFixedPoint_iff_nonneg_weakSolution (hs₁_of (θ r₀) ht₀) (hq_of (θ r₀) ht₀)
        (hlam_of (θ r₀) ht₀) w₀).mp ⟨hw₀_ne, hw₀_fp⟩
    have hmorse₀ : HasHarmonicMorseIndexOne q (lam_of (θ r₀)) u₀ :=
      morseIndexOne_of_seq_tendsto
        (fun k ↦ hq_of (θ (r_seq (ψ k))) (ht_seq (ψ k)))
        (fun k ↦ hlam_of (θ (r_seq (ψ k))) (ht_seq (ψ k)))
        (fun k ↦ hun_ne (ψ k)) (fun k ↦ hun_weak (ψ k)) (fun k ↦ hun_morse (ψ k))
        (hq_of (θ r₀) ht₀) (hlam_of (θ r₀) ht₀) hu₀_ne hu₀_weak
        (by
          rw [← hA_eq (θ r₀) ht₀]
          exact (hAt_lim.comp hψ.tendsto_atTop).congr fun k ↦
            hA_eq (θ (r_seq (ψ k))) (ht_seq (ψ k)))
        (by
          rw [hJu₀]
          exact hw_sub_lim.congr fun k ↦ (hun_J (ψ k)).symm)
    exact ⟨w₀, ⟨hs_of (θ r₀) ht₀, hq_of (θ r₀) ht₀, u₀, hu₀_ne, hu₀_nn, hu₀_weak, hmorse₀, hJu₀⟩,
      ψ, hψ, hw_sub_lim⟩
  have hloc_both : ∀ r₀ ∈ Icc 0 (b - a), ∀ w₀ ∈ F r₀,
      (∃ δ > 0, ∃ γ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure E),
        ContinuousWithinAt γ (Icc 0 (b - a)) r₀ ∧ γ r₀ = w₀ ∧
        ∀ r ∈ Icc 0 (b - a), |r - r₀| < δ → γ r ∈ F r) ∧
      (∃ δ > 0, ∃ rad > 0, ∀ r ∈ Icc 0 (b - a), |r - r₀| < δ →
        (F r ∩ Metric.closedBall w₀ rad).Subsingleton) := by
    intro r₀ hr₀ w₀ hw₀
    have ht₀ : θ r₀ ∈ Icc a b := hθ_mem r₀ hr₀
    obtain ⟨hs', _, u₀, hu₀_ne, hu₀_nn, hu₀_weak, hmorse₀, hJu₀⟩ := hw₀
    have hhs : hs' = hs_of (θ r₀) ht₀ := Subsingleton.elim _ _
    subst hhs
    have hnd₀ := hnd (θ r₀) ht₀ u₀ hu₀_ne hu₀_nn hu₀_weak hmorse₀
    have hw₀_fp := (truncFixedPoint_iff_nonneg_weakSolution (hs₁_of (θ r₀) ht₀)
      (hq_of (θ r₀) ht₀) (hlam_of (θ r₀) ht₀) w₀).mpr ⟨u₀, hu₀_ne, hu₀_nn, hu₀_weak, hJu₀⟩
    have hker₀ : ∀ h, (A_of ∘ θ) r₀ (nemytskiiDerivCLM Ktr w₀ h) = h → h = 0 := by
      simp only [Function.comp_apply, hA_eq (θ r₀) ht₀, ← hJu₀]
      exact ker_resolvent_deriv_trivial_of_nondegenerate (hq_of (θ r₀) ht₀)
        (hlam_of (θ r₀) ht₀) hu₀_nn hnd₀
    have hAθ_cont : ContinuousWithinAt (A_of ∘ θ) (Icc 0 (b - a)) r₀ :=
      (hA_cont (θ r₀) ht₀).comp hθ_cont.continuousWithinAt hθ_mem
    have hAθ_comp : IsCompactOperator ((A_of ∘ θ) r₀) := by
      simp only [Function.comp_apply, hA_eq (θ r₀) ht₀]
      exact isCompactOperator_harmonicShiftedResolventLpQ _ _ _
    obtain ⟨δ₁, hδ₁_pos, rad, hrad_pos, γ, hγ_0, hγ_cont, hγ_spec, hγ_uniq⟩ :=
      exists_local_fixedPoint_of_continuousWithinAt Ktr hr₀ hAθ_cont hAθ_comp
        (by
          rw [Function.comp_apply, hA_eq (θ r₀) ht₀,
            show nemytskiiMap Ktr w₀ = nemytskiiTrunc (hq_of (θ r₀) ht₀).1 w₀ from rfl]
          exact hw₀_fp.2)
        hker₀
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_fp.1
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hγ_cont (‖w₀‖ / 2)
      (half_pos hw₀_pos)
    set δ₃ := min δ₁ δ₂
    have hδ₃_pos : 0 < δ₃ := lt_min hδ₁_pos hδ₂_pos
    have hγ_sol : ∀ (r : ℝ) (hr : r ∈ Icc 0 (b - a)), |r - r₀| < δ₃ →
        ∃ u : HarmonicFracSobolev E (hs_of (θ r) (hθ_mem r hr)),
          u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
          IsHarmonicWeakSolution q (lam_of (θ r)) u ∧
          harmonicToLpQCLM (hs_of (θ r) (hθ_mem r hr))
            (hq_of (θ r) (hθ_mem r hr)).1.le (hq_of (θ r) (hθ_mem r hr)).2 u = γ r := by
      intro r hr hrd
      have h1 : |r - r₀| < δ₁ := lt_of_lt_of_le hrd (min_le_left _ _)
      have h2 : dist r r₀ < δ₂ := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hrd (min_le_right _ _)
      have hdist_γ : ‖γ r - w₀‖ < ‖w₀‖ / 2 := by
        simpa [dist_eq_norm, hγ_0] using hδ₂ hr h2
      have hγ_ne : γ r ≠ 0 := fun h0 ↦ by
        rw [h0, zero_sub, norm_neg] at hdist_γ; linarith
      have hfp := (hγ_spec r hr h1).2
      simp only [Function.comp_apply, hA_eq (θ r) (hθ_mem r hr)] at hfp
      exact (truncFixedPoint_iff_nonneg_weakSolution (hs₁_of _ (hθ_mem r hr))
        (hq_of _ (hθ_mem r hr)) (hlam_of _ (hθ_mem r hr)) (γ r)).mp ⟨hγ_ne, hfp⟩
    have hev_morse : ∃ δ₄ > 0, δ₄ ≤ δ₃ ∧ ∀ (r : ℝ) (hr : r ∈ Icc 0 (b - a)), |r - r₀| < δ₄ →
        ∀ u : HarmonicFracSobolev E (hs_of (θ r) (hθ_mem r hr)),
          u ≠ 0 → IsHarmonicWeakSolution q (lam_of (θ r)) u →
          harmonicToLpQCLM (hs_of (θ r) (hθ_mem r hr))
            (hq_of (θ r) (hθ_mem r hr)).1.le (hq_of (θ r) (hθ_mem r hr)).2 u = γ r →
          HasHarmonicMorseIndexOne q (lam_of (θ r)) u := by
      by_contra hno
      push Not at hno
      have hbad : ∀ n : ℕ, ∃ r : ℝ, ∃ hr : r ∈ Icc 0 (b - a),
          |r - r₀| < min δ₃ (1 / ((n : ℝ) + 1)) ∧
          ∃ u : HarmonicFracSobolev E (hs_of (θ r) (hθ_mem r hr)),
            u ≠ 0 ∧ IsHarmonicWeakSolution q (lam_of (θ r)) u ∧
            harmonicToLpQCLM (hs_of (θ r) (hθ_mem r hr))
              (hq_of (θ r) (hθ_mem r hr)).1.le (hq_of (θ r) (hθ_mem r hr)).2 u = γ r ∧
            ¬ HasHarmonicMorseIndexOne q (lam_of (θ r)) u := fun n ↦
        hno (min δ₃ (1 / ((n : ℝ) + 1))) (lt_min hδ₃_pos (by positivity)) (min_le_left _ _)
      choose rn hrn hrn_d un hun_ne hun_weak hun_J hun_not using hbad
      have hrn_lim : Tendsto rn atTop (𝓝 r₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have hcast : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
        exact lt_of_lt_of_le (lt_of_lt_of_le (hrn_d n) (min_le_right _ _))
          ((one_div_le_one_div_of_le (by positivity) hcast).trans hN.le)
      have hrn_nhdsW : Tendsto rn atTop (𝓝[Icc 0 (b - a)] r₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hrn_lim, .of_forall hrn⟩
      have hA_rn : Tendsto (fun n ↦ harmonicShiftedResolventLpQ
          (hs_of (θ (rn n)) (hθ_mem (rn n) (hrn n)))
          (hq_of (θ (rn n)) (hθ_mem (rn n) (hrn n)))
          (hlam_of (θ (rn n)) (hθ_mem (rn n) (hrn n))))
          atTop (𝓝 (harmonicShiftedResolventLpQ (hs_of (θ r₀) ht₀)
            (hq_of (θ r₀) ht₀) (hlam_of (θ r₀) ht₀))) := by
        rw [← hA_eq (θ r₀) ht₀]
        exact (hAθ_cont.tendsto.comp hrn_nhdsW).congr fun n ↦
          hA_eq (θ (rn n)) (hθ_mem (rn n) (hrn n))
      have hJ_rn : Tendsto (fun n ↦ harmonicToLpQCLM
          (hs_of (θ (rn n)) (hθ_mem (rn n) (hrn n)))
          (hq_of (θ (rn n)) (hθ_mem (rn n) (hrn n))).1.le
          (hq_of (θ (rn n)) (hθ_mem (rn n) (hrn n))).2 (un n))
          atTop (𝓝 (harmonicToLpQCLM (hs_of (θ r₀) ht₀) (hq_of (θ r₀) ht₀).1.le
            (hq_of (θ r₀) ht₀).2 u₀)) := by
        simp_rw [hun_J, hJu₀]
        exact hγ_0 ▸ hγ_cont.tendsto.comp hrn_nhdsW
      have hev := eventually_morseIndexOne_of_tendsto
        (fun n ↦ hq_of _ (hθ_mem (rn n) (hrn n)))
        (fun n ↦ hlam_of _ (hθ_mem (rn n) (hrn n)))
        hun_ne hun_weak (hq_of (θ r₀) ht₀) (hlam_of (θ r₀) ht₀) hu₀_ne hu₀_weak hmorse₀ hnd₀
        hA_rn hJ_rn
      obtain ⟨n, hn⟩ := hev.exists
      exact hun_not n hn
    obtain ⟨δ₄, hδ₄_pos, hδ₄_le, hδ₄_morse⟩ := hev_morse
    refine ⟨⟨δ₄, hδ₄_pos, γ, hγ_cont, hγ_0, fun r hr hrd ↦ ?_⟩,
      ⟨δ₁, hδ₁_pos, rad, hrad_pos, fun r hr hrd w₁ ⟨hw₁F, hw₁B⟩ w₂ ⟨hw₂F, hw₂B⟩ ↦ ?_⟩⟩
    · obtain ⟨u, hu_ne, hu_nn, hu_weak, hJu⟩ := hγ_sol r hr (lt_of_lt_of_le hrd hδ₄_le)
      exact ⟨hs_of (θ r) (hθ_mem r hr), hq_of (θ r) (hθ_mem r hr), u, hu_ne, hu_nn, hu_weak,
        hδ₄_morse r hr hrd u hu_ne hu_weak hJu, hJu⟩
    · obtain ⟨hs1, _, u₁, hu₁_ne, hu₁_nn, hu₁_weak, _, hJu₁⟩ := hw₁F
      obtain ⟨hs2, _, u₂, hu₂_ne, hu₂_nn, hu₂_weak, _, hJu₂⟩ := hw₂F
      have hhs1 : hs1 = hs_of (θ r) (hθ_mem r hr) := Subsingleton.elim _ _
      have hhs2 : hs2 = hs_of (θ r) (hθ_mem r hr) := Subsingleton.elim _ _
      subst hhs1; subst hhs2
      have hfp1 := (truncFixedPoint_iff_nonneg_weakSolution (hs₁_of _ (hθ_mem r hr))
        (hq_of _ (hθ_mem r hr)) (hlam_of _ (hθ_mem r hr)) w₁).mpr
        ⟨u₁, hu₁_ne, hu₁_nn, hu₁_weak, hJu₁⟩
      have hfp2 := (truncFixedPoint_iff_nonneg_weakSolution (hs₁_of _ (hθ_mem r hr))
        (hq_of _ (hθ_mem r hr)) (hlam_of _ (hθ_mem r hr)) w₂).mpr
        ⟨u₂, hu₂_ne, hu₂_nn, hu₂_weak, hJu₂⟩
      have heq1 := hγ_uniq r hr hrd w₁ hw₁B (by
        rw [Function.comp_apply, hA_eq (θ r) (hθ_mem r hr),
          show nemytskiiMap Ktr w₁ = nemytskiiTrunc (hq_of (θ r) (hθ_mem r hr)).1 w₁ from rfl]
        exact hfp1.2)
      have heq2 := hγ_uniq r hr hrd w₂ hw₂B (by
        rw [Function.comp_apply, hA_eq (θ r) (hθ_mem r hr),
          show nemytskiiMap Ktr w₂ = nemytskiiTrunc (hq_of (θ r) (hθ_mem r hr)).1 w₂ from rfl]
        exact hfp2.2)
      exact heq1.trans heq2.symm
  have hall := subsingleton_of_compact_continuation (sub_nonneg.mpr hab) F hF0 hcomp_F
    (fun r₀ hr₀ w₀ hw₀ ↦ (hloc_both r₀ hr₀ w₀ hw₀).1)
    (fun r₀ hr₀ w₀ hw₀ ↦ (hloc_both r₀ hr₀ w₀ hw₀).2)
  intro t ht
  set r : ℝ := if (posMorseOneLpSet (E := E) (s_of a) q (lam_of a)).Subsingleton
    then t - a else b - t
  have hr : r ∈ Icc 0 (b - a) := by
    dsimp only [r]
    split_ifs <;> constructor <;> linarith [ht.1, ht.2]
  have hθr : θ r = t := by
    dsimp only [θ, base, dir, r]
    split_ifs <;> ring
  simpa only [F, hθr] using hall r hr

/-- **Two-leg `(1, -1) → (s₀, -1) → (s₀, λ₀)` continuation theorem**: if `(1, -1)` has at most one
nonzero a.e.-nonnegative Morse-index-`1` weak solution, nondegeneracy holds for such solutions,
`s ↦ harmonicResolventLpQ E s q` is norm-continuous on `[s₀, 1]`, and *a priori* `L^q` bounds hold
along both legs, then at `(s₀, λ₀)` (`0 < s₀ ≤ 1`, `λ₀ < λ_{1,s₀}`) there is at most one nonzero
a.e.-nonnegative Morse-index-`1` weak solution in `HarmonicFracSobolev E hs₀`. -/
theorem subsingleton_posMorseOne_of_continuation [Nontrivial E] {s₀ q lam₀ : ℝ} {hs₀ : 0 < s₀}
    (hs₁ : s₀ ≤ 1) (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (huniq_one : (posMorseOneLpSet (E := E) 1 q (-1)).Subsingleton)
    (hres_cont : ContinuousOn (fun s ↦ harmonicResolventLpQ E s q) (Icc s₀ 1))
    (hapriori_s : ∃ C : ℝ, ∀ s ∈ Icc s₀ 1, ∀ w ∈ posMorseOneLpSet (E := E) s q (-1), ‖w‖ ≤ C)
    (hapriori_lam : ∃ C : ℝ, ∀ lam ∈ uIcc (-1) lam₀,
      ∀ w ∈ posMorseOneLpSet (E := E) s₀ q lam, ‖w‖ ≤ C)
    (hnd : ∀ {s lam : ℝ} (hs : 0 < s), s ≤ 1 → IsHarmonicSobolevSubcritical E s q →
      lam < harmonicFirstEigenvalue E hs → ∀ u : HarmonicFracSobolev E hs,
      u ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam u → HasHarmonicMorseIndexOne q lam u →
      IsHarmonicNondegenerate q lam u) :
    ∀ u₁ u₂ : HarmonicFracSobolev E hs₀,
      u₁ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₁.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₁ → HasHarmonicMorseIndexOne q lam₀ u₁ →
      u₂ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₂.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₂ → HasHarmonicMorseIndexOne q lam₀ u₂ →
      u₁ = u₂ := by
  have hleg1 := compact_continuation_leg hs₁ hq₀.1 id (fun _ ↦ -1)
    (fun s hs ↦ lt_of_lt_of_le hs₀ hs.1)
    (fun s hs ↦ hs.2)
    (fun s hs ↦ TauCeti.RealFracSobolev.IsHarmonicSobolevSubcritical.mono_s hs.1 hq₀)
    (fun s hs ↦ lt_trans (by norm_num : (-1 : ℝ) < 0)
      (harmonicFirstEigenvalue_pos (lt_of_lt_of_le hs₀ hs.1)))
    (fun s ↦ harmonicResolventLpQ E s q)
    (fun s hs ↦ harmonicResolventLpQ_eq (lt_of_lt_of_le hs₀ hs.1)
      (TauCeti.RealFracSobolev.IsHarmonicSobolevSubcritical.mono_s hs.1 hq₀))
    hres_cont hapriori_s
    (fun s hs u hu_ne hnn hweak hmorse ↦
      hnd (lt_of_lt_of_le hs₀ hs.1) hs.2
        (TauCeti.RealFracSobolev.IsHarmonicSobolevSubcritical.mono_s hs.1 hq₀)
        (lt_trans (by norm_num : (-1 : ℝ) < 0)
          (harmonicFirstEigenvalue_pos (lt_of_lt_of_le hs₀ hs.1)))
        u hu_ne hnn hweak hmorse)
    (Or.inr huniq_one)
  have hs₀_neg1 : (posMorseOneLpSet (E := E) s₀ q (-1)).Subsingleton :=
    hleg1 s₀ ⟨le_rfl, hs₁⟩
  set a := min (-1) lam₀
  set b := max (-1) lam₀
  have hab : a ≤ b := min_le_max
  have hb_lt : b < harmonicFirstEigenvalue E hs₀ :=
    max_lt (lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs₀)) hlam₀
  have hleg2 := compact_continuation_leg hab hq₀.1 (fun _ ↦ s₀) id
    (fun _ _ ↦ hs₀) (fun _ _ ↦ hs₁) (fun _ _ ↦ hq₀)
    (fun lam hlam ↦ lt_of_le_of_lt hlam.2 hb_lt)
    (harmonicShiftedResolventLpQTotal (E := E) hs₀ hq₀)
    (fun lam hlam ↦ harmonicShiftedResolventLpQTotal_eq hs₀ hq₀ (lt_of_le_of_lt hlam.2 hb_lt))
    ((continuousOn_harmonicShiftedResolventLpQTotal hs₀ hq₀).mono
      fun lam hlam ↦ lt_of_le_of_lt hlam.2 hb_lt)
    (by
      obtain ⟨C, hC⟩ := hapriori_lam
      exact ⟨C, fun lam hlam w hw ↦ hC lam hlam w hw⟩)
    (fun lam hlam u hu_ne hnn hweak hmorse ↦
      hnd hs₀ hs₁ hq₀ (lt_of_le_of_lt hlam.2 hb_lt) u hu_ne hnn hweak hmorse)
    (by
      rcases le_total (-1) lam₀ with hle | hge
      · left; simpa [a, min_eq_left hle] using hs₀_neg1
      · right; simpa [b, max_eq_left hge] using hs₀_neg1)
  have hlam₀_sub : (posMorseOneLpSet (E := E) s₀ q lam₀).Subsingleton :=
    hleg2 lam₀ ⟨min_le_right _ _, le_max_right _ _⟩
  intro u₁ u₂ hu₁_ne hu₁_nn hu₁_w hu₁_m hu₂_ne hu₂_nn hu₂_w hu₂_m
  have hw_eq : harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₁ =
      harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₂ :=
    hlam₀_sub ⟨hs₀, hq₀, u₁, hu₁_ne, hu₁_nn, hu₁_w, hu₁_m, rfl⟩
      ⟨hs₀, hq₀, u₂, hu₂_ne, hu₂_nn, hu₂_w, hu₂_m, rfl⟩
  exact harmonicToLpQCLM_injective hs₀ hq₀ hw_eq

/-- **Norm continuity of a unique nonnegative ground-state branch `λ ↦ u λ` in
`HarmonicFracSobolev E hs`**: proved constructively from Nehari quotient energy bounds, Rellich
compactness, and uniqueness at `lam₀`. -/
theorem tendsto_of_unique_groundState_branch [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_gs : ∀ lam < harmonicFirstEigenvalue E hs,
      IsHarmonicGroundState q lam (u lam) ∧ ∀ᵐ x : E ∂volume, 0 ≤ (u lam).toFracSobolev.toLp x)
    (huniq : ∀ v : HarmonicFracSobolev E hs,
      u lam₀ ≠ 0 → IsHarmonicGroundState q lam₀ v →
      (∀ᵐ x : E ∂volume, 0 ≤ v.toFracSobolev.toLp x) → v = u lam₀) :
    Tendsto u (𝓝 lam₀) (𝓝 (u lam₀)) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hbad_ε⟩ := hnot
  set Λ := harmonicFirstEigenvalue E hs
  set δ₀ := (Λ - lam₀) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.mpr hlam₀)
  have hseq : ∀ n : ℕ, ∃ lam : ℝ, |lam - lam₀| < min δ₀ (1 / ((n : ℝ) + 1)) ∧
      ε ≤ dist (u lam) (u lam₀) := fun n ↦ by
    have hrad_pos : 0 < min δ₀ (1 / ((n : ℝ) + 1)) := lt_min hδ₀_pos (by positivity)
    obtain ⟨lam', hge', hball'⟩ :=
      (hbad_ε.and_eventually (Metric.ball_mem_nhds lam₀ hrad_pos)).exists
    rw [Real.dist_eq] at hball'
    exact ⟨lam', hball', hge'⟩
  choose lam_n hlam_d hdist_ε using hseq
  have hlam_lim : Tendsto lam_n atTop (𝓝 lam₀) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hr
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hcast : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
    exact lt_of_lt_of_le (lt_of_lt_of_le (hlam_d n) (min_le_right _ _))
      ((one_div_le_one_div_of_le (by positivity) hcast).trans hN.le)
  set b_hi := lam₀ + δ₀
  have hb_hi_lt : b_hi < Λ := by dsimp only [b_hi, δ₀]; linarith
  have hlam_le_b : ∀ n, lam_n n ≤ b_hi := fun n ↦ by
    have h := lt_of_lt_of_le (hlam_d n) (min_le_left _ _)
    dsimp only [b_hi]; linarith [(abs_lt.mp h).2]
  have hlam_ge_lo : ∀ n, lam₀ - δ₀ ≤ lam_n n := fun n ↦ by
    have h := lt_of_lt_of_le (hlam_d n) (min_le_left _ _)
    linarith [(abs_lt.mp h).1]
  have hlam_lt_Λ : ∀ n, lam_n n < Λ := fun n ↦ lt_of_le_of_lt (hlam_le_b n) hb_hi_lt
  obtain ⟨c_hi, hc_hi_pos, hc_hi⟩ := isCoercive_harmonicShiftedFormCLM (E := E) hs hb_hi_lt
  obtain ⟨φ₁, hφ₁_m, hφ₁_e⟩ := exists_harmonicPrincipalEigenfunction (E := E) hs
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by rw [h0, harmonicMass_zero] at hφ₁_m; norm_num at hφ₁_m
  set B₁ := ∫ x : E, |φ₁.toFracSobolev.toLp x| ^ q
  have hB₁_pos : 0 < B₁ := integral_abs_rpow_pos_of_ne_zero hq hφ₁_ne
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  have hun_bdd : ∃ M : ℝ, ∀ n, ‖u (lam_n n)‖ ≤ M := by
    set Emax := (Λ - (lam₀ - δ₀)) ^ (q / (q - 2)) / B₁ ^ (2 / (q - 2))
    have hlo_gap : 0 < Λ - (lam₀ - δ₀) := by linarith [hlam₀, hδ₀_pos]
    have hEmax_pos : 0 < Emax := div_pos (Real.rpow_pos_of_pos hlo_gap _)
      (Real.rpow_pos_of_pos hB₁_pos _)
    refine ⟨Real.sqrt (Emax / c_hi) + 1, fun n ↦ ?_⟩
    have hgs_n := (hu_gs (lam_n n) (hlam_lt_Λ n)).1
    have hA₁ : 0 < harmonicSchrodingerEnergy φ₁ - lam_n n * harmonicMass φ₁ := by
      rw [hφ₁_e, hφ₁_m, mul_one]; linarith [hlam_lt_Λ n]
    have hquot := harmonicActionFunctional_le_nehari_quotient hq.1 hgs_n φ₁ hA₁ hB₁_pos
    rw [hφ₁_e, hφ₁_m, mul_one] at hquot
    have hneh := isHarmonicWeakSolution_implies_nehari hq0.ne' hgs_n.2.1
    have hact : harmonicActionFunctional q (lam_n n) (u (lam_n n)) =
        (1 / 2 - 1 / q) * harmonicShiftedFormCLM hs (lam_n n) (u (lam_n n)) (u (lam_n n)) := by
      rw [harmonicActionFunctional_def, harmonicShiftedFormCLM_self]
      rw [harmonicNehariFunctional_def] at hneh
      have h1 : (∫ x : E, |(u (lam_n n)).toFracSobolev.toLp x| ^ q) =
          harmonicSchrodingerEnergy (u (lam_n n)) - lam_n n * harmonicMass (u (lam_n n)) := by
        linarith
      rw [h1]; ring
    rw [hact, mul_div_assoc] at hquot
    have hB_le : harmonicShiftedFormCLM hs (lam_n n) (u (lam_n n)) (u (lam_n n)) ≤ Emax := by
      refine (le_of_mul_le_mul_left hquot hcoef).trans ?_
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr (hlam_lt_Λ n).le)
          (by linarith [hlam_ge_lo n]) (div_nonneg hq0.le hqm2.le))
        (Real.rpow_nonneg hB₁_pos.le _)
    have hc_le : c_hi * ‖u (lam_n n)‖ ^ 2 ≤
        harmonicShiftedFormCLM hs (lam_n n) (u (lam_n n)) (u (lam_n n)) := by
      have hc := hc_hi (u (lam_n n)); rw [mul_assoc, ← sq] at hc
      refine hc.trans ?_
      rw [harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self]
      nlinarith [hlam_le_b n, harmonicMass_nonneg (u (lam_n n))]
    have hsq : ‖u (lam_n n)‖ ^ 2 ≤ (Real.sqrt (Emax / c_hi)) ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg hEmax_pos.le hc_hi_pos.le)]
      exact (le_div_iff₀' hc_hi_pos).mpr (hc_le.trans hB_le)
    linarith [le_of_sq_le_sq hsq (Real.sqrt_nonneg _)]
  obtain ⟨Mnorm, hMnorm⟩ := hun_bdd
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let D := harmonicDualOfLpConj (E := E) hs hq
  let Ktr := isSubcritNemytskiiKernel_trunc hq.1
  obtain ⟨Kset, hKset, hKsub⟩ :=
    (isCompactOperator_harmonicToLpQCLM (E := E) hs hq.1.le hq.2).image_closedBall_subset_compact
      Mnorm
  obtain ⟨w_inf, _, ψ, hψ, hw_lim⟩ := hKset.tendsto_subseq fun n ↦
    hKsub ⟨u (lam_n n), mem_closedBall_zero_iff.mpr (hMnorm n), rfl⟩
  have hlam_ψ : Tendsto (fun k ↦ lam_n (ψ k)) atTop (𝓝 lam₀) := hlam_lim.comp hψ.tendsto_atTop
  have hA_cont := (continuousOn_harmonicShiftedResolventLpQTotal (E := E) hs hq lam₀ hlam₀).tendsto
  have hA_ψ : Tendsto (fun k ↦ harmonicShiftedResolventLpQ hs hq (hlam_lt_Λ (ψ k))) atTop
      (𝓝 (harmonicShiftedResolventLpQ hs hq hlam₀)) := by
    have hnhdsW : Tendsto (fun k ↦ lam_n (ψ k)) atTop (𝓝[Iio Λ] lam₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlam_ψ, .of_forall fun k ↦ hlam_lt_Λ (ψ k)⟩
    have hc := hA_cont.comp hnhdsW
    rw [harmonicShiftedResolventLpQTotal_eq hs hq hlam₀] at hc
    exact hc.congr fun k ↦ harmonicShiftedResolventLpQTotal_eq hs hq (hlam_lt_Λ (ψ k))
  have hw_fp_k : ∀ k, J (u (lam_n (ψ k))) ≠ 0 ∧
      harmonicShiftedResolventLpQ hs hq (hlam_lt_Λ (ψ k))
        (nemytskiiTrunc hq.1 (J (u (lam_n (ψ k))))) = J (u (lam_n (ψ k))) := fun k ↦ by
    obtain ⟨hgs_k, hnn_k⟩ := hu_gs (lam_n (ψ k)) (hlam_lt_Λ (ψ k))
    exact (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq (hlam_lt_Λ (ψ k)) _).mpr
      ⟨u (lam_n (ψ k)), hgs_k.1, hnn_k, hgs_k.2.1, rfl⟩
  have hw_inf_ne : w_inf ≠ 0 := by
    obtain ⟨MA, hMA_pos, hMA⟩ := exists_pos_norm_bound_of_tendsto hA_ψ
    have hlow : ∀ k, (1 / MA) ^ (1 / (q - 2)) ≤ ‖J (u (lam_n (ψ k)))‖ := fun k ↦ by
      have hp : 0 < ‖J (u (lam_n (ψ k)))‖ := norm_pos_iff.mpr (hw_fp_k k).1
      have h1 : ‖J (u (lam_n (ψ k)))‖ ≤ MA * ‖J (u (lam_n (ψ k)))‖ ^ (q - 1) := by
        calc ‖J (u (lam_n (ψ k)))‖
            = ‖harmonicShiftedResolventLpQ hs hq (hlam_lt_Λ (ψ k))
                (nemytskiiTrunc hq.1 (J (u (lam_n (ψ k)))))‖ :=
              congrArg norm (hw_fp_k k).2.symm
          _ ≤ ‖harmonicShiftedResolventLpQ hs hq (hlam_lt_Λ (ψ k))‖ *
                ‖nemytskiiTrunc hq.1 (J (u (lam_n (ψ k))))‖ :=
              (harmonicShiftedResolventLpQ hs hq _).le_opNorm _
          _ ≤ MA * ‖J (u (lam_n (ψ k)))‖ ^ (q - 1) :=
              mul_le_mul (hMA k) (norm_nemytskiiMap_le Ktr _) (norm_nonneg _) hMA_pos.le
      have hpow : ‖J (u (lam_n (ψ k)))‖ ^ (q - 1) =
          ‖J (u (lam_n (ψ k)))‖ * ‖J (u (lam_n (ψ k)))‖ ^ (q - 2) := by
        calc ‖J (u (lam_n (ψ k)))‖ ^ (q - 1)
            = ‖J (u (lam_n (ψ k)))‖ ^ (1 : ℝ) * ‖J (u (lam_n (ψ k)))‖ ^ (q - 2) := by
              rw [← Real.rpow_add hp]; congr 1; ring
          _ = ‖J (u (lam_n (ψ k)))‖ * ‖J (u (lam_n (ψ k)))‖ ^ (q - 2) := by rw [Real.rpow_one]
      rw [hpow] at h1
      have h2 : 1 / MA ≤ ‖J (u (lam_n (ψ k)))‖ ^ (q - 2) :=
        (div_le_iff₀' hMA_pos).mpr (le_of_mul_le_mul_left (by linarith) hp)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (one_div_nonneg.mpr hqm2.le)
      rwa [← Real.rpow_mul hp.le, mul_one_div_cancel hqm2.ne', Real.rpow_one] at h3
    have hge := ge_of_tendsto hw_lim.norm (.of_forall hlow)
    exact norm_pos_iff.mp (lt_of_lt_of_le
      (Real.rpow_pos_of_pos (div_pos zero_lt_one hMA_pos) _) hge)
  have hw_inf_fp : harmonicShiftedResolventLpQ hs hq hlam₀ (nemytskiiTrunc hq.1 w_inf) = w_inf := by
    have hlhs := tendsto_clm_apply_seq hA_ψ
      (((hasStrictFDerivAt_nemytskiiMap Ktr w_inf).continuousAt.tendsto).comp hw_lim)
    exact tendsto_nhds_unique hlhs (hw_lim.congr fun k ↦ (hw_fp_k k).2.symm)
  obtain ⟨u_inf, hu_inf_ne, hu_inf_nn, hu_inf_weak, hJu_inf⟩ :=
    (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq hlam₀ w_inf).mp ⟨hw_inf_ne, hw_inf_fp⟩
  have hu_sub_lim : Tendsto (fun k ↦ u (lam_n (ψ k))) atTop (𝓝 u_inf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let g_k (k : ℕ) := D (nemytskiiTrunc hq.1 (J (u (lam_n (ψ k)))))
    let g_0 := D (nemytskiiTrunc hq.1 w_inf)
    have hg_lim : Tendsto g_k atTop (𝓝 g_0) :=
      (D.continuous.tendsto _).comp
        (((hasStrictFDerivAt_nemytskiiMap Ktr w_inf).continuousAt.tendsto).comp hw_lim)
    have hu_eq_sol : ∀ k, u (lam_n (ψ k)) =
        (isCoercive_harmonicShiftedFormCLM hs (hlam_lt_Λ (ψ k))).solutionOfFunctional (g_k k) := by
      intro k
      obtain ⟨hgs_k, hnn_k⟩ := hu_gs (lam_n (ψ k)) (hlam_lt_Λ (ψ k))
      refine (isCoercive_harmonicShiftedFormCLM hs (hlam_lt_Λ (ψ k))).eq_solutionOfFunctional
        fun v ↦ ?_
      rw [harmonicShiftedFormCLM_apply, hgs_k.2.1 v, harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [hnn_k, nemytskiiMap_coeFn_ae Ktr (J (u (lam_n (ψ k)))),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 (u (lam_n (ψ k)))] with x hx h1 h2
      have h2' : (J (u (lam_n (ψ k)))) x = (u (lam_n (ψ k))).toFracSobolev.toLp x := h2
      change _ = nemytskiiTrunc hq.1 (J (u (lam_n (ψ k)))) x * v.toFracSobolev.toLp x
      rw [nemytskiiTrunc_def, h1, h2', max_eq_left hx, abs_of_nonneg hx]
      by_cases hx0 : (u (lam_n (ψ k))).toFracSobolev.toLp x = 0
      · simp [hx0, Real.zero_rpow (by linarith [hq.1] : q - 1 ≠ 0)]
      · have hp : 0 < (u (lam_n (ψ k))).toFracSobolev.toLp x := lt_of_le_of_ne hx (Ne.symm hx0)
        calc (u (lam_n (ψ k))).toFracSobolev.toLp x ^ (q - 2) *
              (u (lam_n (ψ k))).toFracSobolev.toLp x * v.toFracSobolev.toLp x
            = (u (lam_n (ψ k))).toFracSobolev.toLp x ^ (q - 2) *
              (u (lam_n (ψ k))).toFracSobolev.toLp x ^ (1 : ℝ) * v.toFracSobolev.toLp x := by
              rw [Real.rpow_one]
          _ = (u (lam_n (ψ k))).toFracSobolev.toLp x ^ (q - 1) * v.toFracSobolev.toLp x := by
              rw [← Real.rpow_add hp]; congr 2; ring
    have hu0_eq_sol : u_inf =
        (isCoercive_harmonicShiftedFormCLM hs hlam₀).solutionOfFunctional g_0 := by
      refine (isCoercive_harmonicShiftedFormCLM hs hlam₀).eq_solutionOfFunctional fun v ↦ ?_
      rw [harmonicShiftedFormCLM_apply, hu_inf_weak v, harmonicDualOfLpConj_apply, ← hJu_inf]
      refine integral_congr_ae ?_
      filter_upwards [hu_inf_nn, nemytskiiMap_coeFn_ae Ktr (J u_inf),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u_inf] with x hx h1 h2
      have h2' : (J u_inf) x = u_inf.toFracSobolev.toLp x := h2
      change _ = nemytskiiTrunc hq.1 (J u_inf) x * v.toFracSobolev.toLp x
      rw [nemytskiiTrunc_def, h1, h2', max_eq_left hx, abs_of_nonneg hx]
      by_cases hx0 : u_inf.toFracSobolev.toLp x = 0
      · simp [hx0, Real.zero_rpow (by linarith [hq.1] : q - 1 ≠ 0)]
      · have hp : 0 < u_inf.toFracSobolev.toLp x := lt_of_le_of_ne hx (Ne.symm hx0)
        calc u_inf.toFracSobolev.toLp x ^ (q - 2) * u_inf.toFracSobolev.toLp x *
              v.toFracSobolev.toLp x
            = u_inf.toFracSobolev.toLp x ^ (q - 2) * u_inf.toFracSobolev.toLp x ^ (1 : ℝ) *
              v.toFracSobolev.toLp x := by rw [Real.rpow_one]
          _ = u_inf.toFracSobolev.toLp x ^ (q - 1) * v.toFracSobolev.toLp x := by
              rw [← Real.rpow_add hp]; congr 2; ring
    have hupp : Tendsto (fun k ↦ c_hi⁻¹ * (‖g_k k - g_0‖ + |lam_n (ψ k) - lam₀| * ‖u_inf‖))
        atTop (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hg_lim
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hlam_ψ).mul_const ‖u_inf‖
      simpa using (h1.add h2).const_mul c_hi⁻¹
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hupp
    set d := u (lam_n (ψ k)) - u_inf
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; positivity
    · have hdp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      have hc : c_hi * ‖d‖ ^ 2 ≤ harmonicShiftedFormCLM hs (lam_n (ψ k)) d d := by
        have h1 := hc_hi d; rw [mul_assoc, ← sq] at h1
        refine h1.trans ?_
        rw [harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self]
        nlinarith [hlam_le_b (ψ k), harmonicMass_nonneg d]
      have hBid : harmonicShiftedFormCLM hs (lam_n (ψ k)) d d =
          (g_k k - g_0) d + (lam_n (ψ k) - lam₀) *
            ⟪u_inf.toFracSobolev.toLp, d.toFracSobolev.toLp⟫_ℝ := by
        have ha : harmonicShiftedFormCLM hs (lam_n (ψ k)) (u (lam_n (ψ k))) d = g_k k d := by
          conv_lhs => rw [hu_eq_sol k]
          exact (isCoercive_harmonicShiftedFormCLM hs
            (hlam_lt_Λ (ψ k))).apply_solutionOfFunctional_eq (g_k k) d
        have hb : harmonicShiftedFormCLM hs lam₀ u_inf d = g_0 d := by
          conv_lhs => rw [hu0_eq_sol]
          exact (isCoercive_harmonicShiftedFormCLM hs hlam₀).apply_solutionOfFunctional_eq g_0 d
        have hexp : harmonicShiftedFormCLM hs (lam_n (ψ k)) d d =
            harmonicShiftedFormCLM hs (lam_n (ψ k)) (u (lam_n (ψ k))) d -
              harmonicShiftedFormCLM hs (lam_n (ψ k)) u_inf d :=
          congrArg (· d)
            (map_sub (harmonicShiftedFormCLM hs (lam_n (ψ k))) (u (lam_n (ψ k))) u_inf)
        rw [hexp, ha, FunLike.coe_sub, Pi.sub_apply, ← hb,
          harmonicShiftedFormCLM_apply, harmonicShiftedFormCLM_apply]
        ring
      have hrhs_le : (g_k k - g_0) d + (lam_n (ψ k) - lam₀) *
          ⟪u_inf.toFracSobolev.toLp, d.toFracSobolev.toLp⟫_ℝ ≤
          (‖g_k k - g_0‖ + |lam_n (ψ k) - lam₀| * ‖u_inf‖) * ‖d‖ := by
        have h1 : (g_k k - g_0) d ≤ ‖g_k k - g_0‖ * ‖d‖ :=
          (le_abs_self _).trans ((g_k k - g_0).le_opNorm d)
        have h2 : |⟪u_inf.toFracSobolev.toLp, d.toFracSobolev.toLp⟫_ℝ| ≤ ‖u_inf‖ * ‖d‖ := by
          refine (abs_real_inner_le_norm _ _).trans
            (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
          · have hsq : ‖u_inf.toFracSobolev.toLp‖ ^ 2 ≤ ‖u_inf‖ ^ 2 := by
              rw [← harmonicMass_eq_norm_toLp_sq, norm_sq_eq_schrodingerEnergy_add_mass]
              linarith [harmonicSchrodingerEnergy_nonneg u_inf]
            exact le_of_sq_le_sq hsq (norm_nonneg _)
          · have hsq : ‖d.toFracSobolev.toLp‖ ^ 2 ≤ ‖d‖ ^ 2 := by
              rw [← harmonicMass_eq_norm_toLp_sq, norm_sq_eq_schrodingerEnergy_add_mass]
              linarith [harmonicSchrodingerEnergy_nonneg d]
            exact le_of_sq_le_sq hsq (norm_nonneg _)
        have h3 : (lam_n (ψ k) - lam₀) * ⟪u_inf.toFracSobolev.toLp, d.toFracSobolev.toLp⟫_ℝ ≤
            |lam_n (ψ k) - lam₀| * (‖u_inf‖ * ‖d‖) :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
        linarith
      have hcomb := hc.trans (hBid.le.trans hrhs_le)
      have hdiv : c_hi * ‖d‖ ≤ ‖g_k k - g_0‖ + |lam_n (ψ k) - lam₀| * ‖u_inf‖ := by nlinarith
      exact (le_inv_mul_iff₀' hc_hi_pos).mpr (by linarith)
  have hu_inf_gs : IsHarmonicGroundState q lam₀ u_inf := by
    refine ⟨hu_inf_ne, hu_inf_weak, fun z hz_ne hz_neh ↦ ?_⟩
    have hz_Q_pos : 0 < ∫ x : E, |z.toFracSobolev.toLp x| ^ q :=
      integral_abs_rpow_pos_of_ne_zero hq hz_ne
    have hz_B0 : harmonicSchrodingerEnergy z - lam₀ * harmonicMass z =
        ∫ x : E, |z.toFracSobolev.toLp x| ^ q := by
      rw [harmonicNehariFunctional_def] at hz_neh; linarith
    have hz_B_lim : Tendsto (fun k ↦ harmonicSchrodingerEnergy z - lam_n (ψ k) * harmonicMass z)
        atTop (𝓝 (∫ x : E, |z.toFracSobolev.toLp x| ^ q)) := by
      rw [← hz_B0]
      exact tendsto_const_nhds.sub (hlam_ψ.mul tendsto_const_nhds)
    have hz_B_pos : ∀ᶠ k in atTop, 0 < harmonicSchrodingerEnergy z - lam_n (ψ k) * harmonicMass z :=
      hz_B_lim.eventually (lt_mem_nhds hz_Q_pos)
    have hact_k_lim : Tendsto
        (fun k ↦ harmonicActionFunctional q (lam_n (ψ k)) (u (lam_n (ψ k))))
        atTop (𝓝 (harmonicActionFunctional q lam₀ u_inf)) := by
      have hact_eq : ∀ (lam : ℝ) (v : HarmonicFracSobolev E hs),
          IsHarmonicWeakSolution q lam v →
          harmonicActionFunctional q lam v = (1 / 2 - 1 / q) * ‖J v‖ ^ q := fun lam v hv ↦ by
        have hn := isHarmonicWeakSolution_implies_nehari hq0.ne' hv
        dsimp only [J]
        rw [harmonicActionFunctional_def,
          ← norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 v]
        rw [harmonicNehariFunctional_def,
          ← norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 v]
          at hn
        have h1 : harmonicSchrodingerEnergy v - lam * harmonicMass v =
            ‖harmonicToLpQCLM hs hq.1.le hq.2 v‖ ^ q := by linarith
        rw [h1]; ring
      have hlhs_eq : ∀ k, harmonicActionFunctional q (lam_n (ψ k)) (u (lam_n (ψ k))) =
          (1 / 2 - 1 / q) * ‖J (u (lam_n (ψ k)))‖ ^ q := fun k ↦
        hact_eq _ _ (hu_gs (lam_n (ψ k)) (hlam_lt_Λ (ψ k))).1.2.1
      simp_rw [hlhs_eq, hact_eq lam₀ u_inf hu_inf_weak]
      have hJw : J u_inf = w_inf := hJu_inf
      rw [hJw]
      exact (((Real.continuous_rpow_const hq0.le).tendsto ‖w_inf‖).comp hw_lim.norm).const_mul _
    have hrhs_lim : Tendsto (fun k ↦ (1 / 2 - 1 / q) *
        (harmonicSchrodingerEnergy z - lam_n (ψ k) * harmonicMass z) ^ (q / (q - 2)) /
          (∫ x : E, |z.toFracSobolev.toLp x| ^ q) ^ (2 / (q - 2)))
        atTop (𝓝 (harmonicActionFunctional q lam₀ z)) := by
      have h1 := (((Real.continuous_rpow_const (div_nonneg hq0.le hqm2.le)).tendsto _).comp
        hz_B_lim).const_mul (1 / 2 - 1 / q) |>.div_const
        ((∫ x : E, |z.toFracSobolev.toLp x| ^ q) ^ (2 / (q - 2)))
      have hrhs_z : (1 / 2 - 1 / q) *
          (∫ x : E, |z.toFracSobolev.toLp x| ^ q) ^ (q / (q - 2)) /
            (∫ x : E, |z.toFracSobolev.toLp x| ^ q) ^ (2 / (q - 2)) =
          harmonicActionFunctional q lam₀ z := by
        rw [mul_div_assoc, ← Real.rpow_sub hz_Q_pos,
          show q / (q - 2) - 2 / (q - 2) = 1 by rw [← sub_div, div_self hqm2.ne'],
          Real.rpow_one, harmonicActionFunctional_def, hz_B0]; ring
      rwa [hrhs_z] at h1
    refine le_of_tendsto_of_tendsto hact_k_lim hrhs_lim ?_
    filter_upwards [hz_B_pos] with k hBk
    exact harmonicActionFunctional_le_nehari_quotient hq.1
      (hu_gs (lam_n (ψ k)) (hlam_lt_Λ (ψ k))).1 z hBk hz_Q_pos
  have hu_eq : u_inf = u lam₀ :=
    huniq u_inf (hu_gs lam₀ hlam₀).1.1 hu_inf_gs hu_inf_nn
  subst hu_eq
  have hdist_lim : Tendsto (fun k ↦ dist (u (lam_n (ψ k))) (u lam₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hu_sub_lim
  have hge := ge_of_tendsto hdist_lim (.of_forall fun k ↦ hdist_ε (ψ k))
  linarith

/-- **Implicit Function Theorem `C¹` regularity (`HasStrictFDerivAt`) of a unique nondegenerate
ground-state branch `λ ↦ u λ` in `HarmonicFracSobolev E hs`**. -/
theorem hasStrictFDerivAt_of_unique_nondegenerate_branch [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_gs : ∀ lam < harmonicFirstEigenvalue E hs,
      IsHarmonicGroundState q lam (u lam) ∧ ∀ᵐ x : E ∂volume, 0 ≤ (u lam).toFracSobolev.toLp x)
    (huniq : ∀ v : HarmonicFracSobolev E hs,
      u lam₀ ≠ 0 → IsHarmonicGroundState q lam₀ v →
      (∀ᵐ x : E ∂volume, 0 ≤ v.toFracSobolev.toLp x) → v = u lam₀)
    (hnd₀ : IsHarmonicNondegenerate q lam₀ (u lam₀)) :
    ∃ u' : ℝ →L[ℝ] HarmonicFracSobolev E hs, HasStrictFDerivAt u u' lam₀ := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  let W := HarmonicFracSobolev E hs
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let D := harmonicDualOfLpConj (E := E) hs hq
  let B0 := harmonicShiftedFormCLM (E := E) hs 0
  let L2 := harmonicL2DualCLM (E := E) hs
  let Kpow := isSubcritNemytskiiKernel_power hq.1
  let F (p : ℝ × W) : StrongDual ℝ W :=
    B0 p.2 - p.1 • L2 p.2 - D (nemytskiiMap Kpow (J p.2))
  have hl2_eval : ∀ v φ : W, L2 v φ = ⟪v.toFracSobolev.toLp, φ.toFracSobolev.toLp⟫_ℝ :=
    fun v φ ↦ by
      exact harmonicL2DualCLM_apply hs v φ
  have hF_zero_iff : ∀ (lam : ℝ) (v : W), F (lam, v) = 0 ↔ IsHarmonicWeakSolution q lam v := by
    intro lam v
    have hD_eval : ∀ φ : W, D (nemytskiiMap Kpow (J v)) φ =
        ∫ x : E, |v.toFracSobolev.toLp x| ^ (q - 2) *
          v.toFracSobolev.toLp x * φ.toFracSobolev.toLp x := fun φ ↦ by
      dsimp only [D]
      rw [harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiMap_coeFn_ae Kpow (J v),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 v] with x hn hv
      have hv' : (J v) x = v.toFracSobolev.toLp x := hv
      rw [hn, hv']
    constructor
    · intro h0 φ
      have hφ : F (lam, v) φ = 0 := by rw [h0]; rfl
      change B0 v φ - lam * L2 v φ - D (nemytskiiMap Kpow (J v)) φ = 0 at hφ
      have hB0_v : B0 v φ = harmonicSchrodingerForm v φ := by
        dsimp only [B0]; rw [harmonicShiftedFormCLM_apply, zero_mul, sub_zero]
      rw [hB0_v, hl2_eval, hD_eval] at hφ
      linarith
    · intro hv
      ext φ
      change B0 v φ - lam * L2 v φ - D (nemytskiiMap Kpow (J v)) φ = 0
      have hB0_v : B0 v φ = harmonicSchrodingerForm v φ := by
        dsimp only [B0]; rw [harmonicShiftedFormCLM_apply, zero_mul, sub_zero]
      rw [hB0_v, hl2_eval, hD_eval, ← hv φ]; ring
  let p₀ : ℝ × W := (lam₀, u lam₀)
  let fstCLM := ContinuousLinearMap.fst ℝ ℝ W
  let sndCLM := ContinuousLinearMap.snd ℝ ℝ W
  have hd_B0 : HasStrictFDerivAt (fun p : ℝ × W ↦ B0 p.2) (B0.comp sndCLM) p₀ :=
    (B0.comp sndCLM).hasStrictFDerivAt
  have hd_smul : HasStrictFDerivAt (fun p : ℝ × W ↦ p.1 • L2 p.2)
      (lam₀ • L2.comp sndCLM + fstCLM.smulRight (L2 (u lam₀))) p₀ :=
    (fstCLM.hasStrictFDerivAt (x := p₀)).smul ((L2.comp sndCLM).hasStrictFDerivAt (x := p₀))
  let DN₀ := nemytskiiDerivCLM Kpow (J (u lam₀))
  have hd_nl : HasStrictFDerivAt (fun p : ℝ × W ↦ D (nemytskiiMap Kpow (J p.2)))
      ((D.comp (DN₀.comp J)).comp sndCLM) p₀ := by
    have h1 := D.hasStrictFDerivAt.comp (J p₀.2) (hasStrictFDerivAt_nemytskiiMap Kpow (J p₀.2))
    exact h1.comp p₀ (J.comp sndCLM).hasStrictFDerivAt
  let f'p₀ := B0.comp sndCLM - (lam₀ • L2.comp sndCLM + fstCLM.smulRight (L2 (u lam₀))) -
    (D.comp (DN₀.comp J)).comp sndCLM
  have hdf : HasStrictFDerivAt F f'p₀ p₀ := (hd_B0.sub hd_smul).sub hd_nl
  let P : W →L[ℝ] StrongDual ℝ W := f'p₀.comp (.inr ℝ ℝ W)
  have hDN_eval : ∀ v φ : W, D (DN₀ (J v)) φ =
      (q - 1) * ∫ x : E, |(u lam₀).toFracSobolev.toLp x| ^ (q - 2) *
        v.toFracSobolev.toLp x * φ.toFracSobolev.toLp x := fun v φ ↦ by
    dsimp only [D]
    rw [harmonicDualOfLpConj_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow (J (u lam₀)) (J v),
      harmonicToLpQCLM_ae hs hq.1.le hq.2 (u lam₀),
      harmonicToLpQCLM_ae hs hq.1.le hq.2 v] with x hd hu hv
    have hu' : (J (u lam₀)) x = (u lam₀).toFracSobolev.toLp x := hu
    have hv' : (J v) x = v.toFracSobolev.toLp x := hv
    rw [hd, hu', hv']; ring
  have hP_apply : ∀ v φ : W, P v φ = harmonicLinearizedForm q lam₀ (u lam₀) v φ := fun v φ ↦ by
    change B0 v φ - (lam₀ * L2 v φ + (0 : ℝ) * L2 (u lam₀) φ) - D (DN₀ (J v)) φ = _
    have hB0_v : B0 v φ = harmonicSchrodingerForm v φ := by
      dsimp only [B0]; rw [harmonicShiftedFormCLM_apply, zero_mul, sub_zero]
    rw [hB0_v, hl2_eval, zero_mul, add_zero, hDN_eval, harmonicLinearizedForm_def]
  let hB₀ := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam₀
  let S₀ : StrongDual ℝ W →L[ℝ] W := hB₀.solutionOfFunctional
  let K_W : W →L[ℝ] W := S₀.comp (D.comp (DN₀.comp J))
  have hK_W_comp : IsCompactOperator K_W :=
    ((isCompactOperator_harmonicToLpQCLM (E := E) hs hq.1.le hq.2).clm_comp DN₀).clm_comp
      (S₀.comp D)
  have hSP_eq : S₀.comp P = 1 - K_W := by
    ext1 v
    refine (hB₀.eq_solutionOfFunctional fun φ ↦ ?_).symm
    change harmonicShiftedFormCLM hs lam₀ (v - K_W v) φ = P v φ
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
    have h1 : harmonicShiftedFormCLM hs lam₀ (K_W v) φ = D (DN₀ (J v)) φ :=
      hB₀.apply_solutionOfFunctional_eq (D (DN₀ (J v))) φ
    rw [h1, hP_apply, harmonicLinearizedForm_def, harmonicShiftedFormCLM_apply, hDN_eval]
  have hK_W_inj : ∀ v : W, K_W v = v → v = 0 := fun v hv ↦ by
    have h1 : (1 - K_W) v = 0 := by
      change v - K_W v = 0; rw [hv, sub_self]
    rw [← hSP_eq, ContinuousLinearMap.comp_apply] at h1
    refine hnd₀ v fun φ ↦ ?_
    rw [← hP_apply v φ]
    have h2 := hB₀.apply_solutionOfFunctional_eq (P v) φ
    change harmonicShiftedFormCLM hs lam₀ (S₀ (P v)) φ = P v φ at h2
    rw [h1, map_zero] at h2
    exact h2.symm
  obtain ⟨eW, heW⟩ := continuousLinearEquiv_one_sub_of_injective hK_W_comp hK_W_inj
  have hP_bij : Function.Bijective P := by
    have hS₀_inj : Function.Injective S₀ := fun ℓ₁ ℓ₂ h ↦ by
      ext φ
      rw [← hB₀.apply_solutionOfFunctional_eq ℓ₁ φ, ← hB₀.apply_solutionOfFunctional_eq ℓ₂ φ]
      change harmonicShiftedFormCLM hs lam₀ (S₀ ℓ₁) φ = harmonicShiftedFormCLM hs lam₀ (S₀ ℓ₂) φ
      rw [h]
    have hcomp_bij : Function.Bijective (S₀ ∘ P) := by
      have heq_fn : S₀ ∘ P = eW := by
        funext v; change (S₀.comp P) v = (eW : W →L[ℝ] W) v; rw [hSP_eq, heW]
      rw [heq_fn]; exact eW.bijective
    exact ⟨Function.Injective.of_comp hcomp_bij.1, fun ℓ ↦ by
      obtain ⟨v, hv⟩ := hcomp_bij.2 (S₀ ℓ)
      exact ⟨v, hS₀_inj hv⟩⟩
  have hP_inv : P.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective P
      (LinearMap.ker_eq_bot.mpr hP_bij.1) (LinearMap.range_eq_top.mpr hP_bij.2), rfl⟩
  have hF_p₀ : F p₀ = 0 := (hF_zero_iff lam₀ (u lam₀)).mpr (hu_gs lam₀ hlam₀).1.2.1
  have hu_cont : Tendsto u (𝓝 lam₀) (𝓝 (u lam₀)) :=
    tendsto_of_unique_groundState_branch hs₁ hq hlam₀ hu_gs huniq
  have hprod_lim : Tendsto (fun lam ↦ (lam, u lam)) (𝓝 lam₀) (𝓝 p₀) :=
    continuous_id.continuousAt.tendsto.prodMk_nhds hu_cont
  have hev_mem : (fun lam ↦ (lam, u lam)) ⁻¹'
      {v | F v = F p₀ ↔ hdf.implicitFunctionOfProdDomain hP_inv v.1 = v.2} ∈ 𝓝 lam₀ :=
    hprod_lim.eventually (hdf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hP_inv)
  have hev_eq : hdf.implicitFunctionOfProdDomain hP_inv =ᶠ[𝓝 lam₀] u := by
    filter_upwards [hev_mem, Iio_mem_nhds hlam₀] with lam hiff hlam_lt
    have hFl : F (lam, u lam) = F p₀ := by
      rw [hF_p₀, (hF_zero_iff lam (u lam)).mpr (hu_gs lam hlam_lt).1.2.1]
    exact hiff.mp hFl
  exact ⟨_, (hdf.hasStrictFDerivAt_implicitFunctionOfProdDomain hP_inv).congr_of_eventuallyEq
    hev_eq⟩

/-- Differentiability of `λ ↦ harmonicMass (u λ)` from differentiability of `λ ↦ u λ` in
`HarmonicFracSobolev E hs`. -/
theorem differentiableAt_harmonicMass_of_differentiableAt {s lam₀ : ℝ} {hs : 0 < s}
    {u : ℝ → HarmonicFracSobolev E hs} (hu : DifferentiableAt ℝ u lam₀) :
    DifferentiableAt ℝ (fun lam ↦ harmonicMass (u lam)) lam₀ := by
  let L := InhomogFracSobolev.toL2CLM (E := E) hs aestronglyMeasurable_harmonicPot
    harmonicPot_nonneg
  have hL : DifferentiableAt ℝ (fun lam ↦ L (u lam)) lam₀ := L.differentiableAt.comp lam₀ hu
  have hsq : DifferentiableAt ℝ (fun lam ↦ ⟪L (u lam), L (u lam)⟫_ℝ) lam₀ := hL.inner ℝ hL
  refine hsq.congr_of_eventuallyEq (.of_forall fun lam ↦ ?_)
  dsimp only [L]
  rw [InhomogFracSobolev.toL2CLM_apply, real_inner_self_eq_norm_sq, harmonicMass_eq_norm_toLp_sq]

end TwoLegAndC1Branch

end PaperLib.RealFracSobolev
