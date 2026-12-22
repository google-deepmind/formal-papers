module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Scalar Heteroclinic Connecting Orbits and Invariant-Subspace Trapping

This module develops reusable one-dimensional autonomous ODE phase-line theory for heteroclinic
connecting orbits between equilibria, together with an invariant-subspace trapping criterion for
autonomous systems admitting a linear invariant functional that is repelling near a target
equilibrium:

1. **Scalar heteroclinic connections**: `ODE.IsScalarHeteroclinic g a b γ` packages a global
   solution `γ : ℝ → ℝ` of `γ'(ξ) = g (γ ξ)` connecting `a` at `-∞` to `b` at `+∞`.
2. **Existence on positivity / negativity intervals**: whenever `g` is `C¹` on an open neighborhood
   of `[a, b]` (`a < b`) with `g a = g b = 0`, positivity `g > 0` on `(a, b)` yields a strictly
   increasing global heteroclinic from `a` to `b`
   (`ODE.exists_strictMono_heteroclinic_of_pos_on_Ioo`), and negativity `g < 0` on `(a, b)` yields
   a strictly decreasing global heteroclinic from `b` to `a`
   (`ODE.exists_strictAnti_heteroclinic_of_neg_on_Ioo`).
3. **Intermediate-equilibrium obstruction**: if a `C¹` vector field `g` vanishes at an interior
   point `c ∈ (a, b)` (with `a < b` or `b < a`), then no global solution of `γ' = g ∘ γ` can
   connect `a` to `b` (`ODE.not_exists_heteroclinic_of_root_mem_Ioo`).
4. **Linear-invariant repelling trapping**: on a real normed space `E`, if a continuous linear
   functional `φ : E →L[ℝ] ℝ` vanishes at `xStar` and satisfies `φ (V x) = α x * φ x` with
   `0 ≤ α x` near `xStar`, then any global solution converging to `xStar` at `+∞` must lie in
   `ker φ` for all `ξ ∈ ℝ` (`ODE.eq_zero_along_orbit_of_linear_invariant_nonneg`).

## Main declarations

* `ODE.IsScalarHeteroclinic`: predicate for a global heteroclinic orbit of `γ' = g ∘ γ` from `a` to
  `b`.
* `ODE.exists_strictMono_heteroclinic_of_pos_on_Ioo`: existence of a strictly increasing
  heteroclinic from `a` to `b` when `g > 0` on `(a, b)`.
* `ODE.exists_strictAnti_heteroclinic_of_neg_on_Ioo`: existence of a strictly decreasing
  heteroclinic from `b` to `a` when `g < 0` on `(a, b)`.
* `ODE.not_exists_heteroclinic_of_root_mem_Ioo`: intermediate equilibrium obstruction blocking any
  heteroclinic between `a` and `b`.
* `ODE.eq_zero_along_orbit_of_linear_invariant_nonneg`: invariant-hyperplane trapping of orbits
  converging to an equilibrium at `+∞` when the transverse multiplier is non-negative nearby.
* `ODE.exists_logistic_heteroclinic_witness`,
  `ODE.not_exists_bistable_zero_one_heteroclinic_witness`: concrete base-case and obstruction
  witnesses.

## References

* L. F. Lozano, I. Ledoino, B. J. Plohr, D. Marchesin, *Structure of undercompressive shock
  waves in three-phase flow in porous media*, arXiv:2412.04439 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

section HeteroclinicDefs

/-- A curve `γ : ℝ → ℝ` is a scalar heteroclinic orbit of the autonomous ODE `γ' = g ∘ γ`
connecting `a` (as `ξ → -∞`) to `b` (as `ξ → +∞`). -/
def IsScalarHeteroclinic (g : ℝ → ℝ) (a b : ℝ) (γ : ℝ → ℝ) : Prop :=
  (∀ ξ : ℝ, HasDerivAt γ (g (γ ξ)) ξ) ∧
    Tendsto γ atBot (𝓝 a) ∧
    Tendsto γ atTop (𝓝 b)

/-- Definitional unfolding of `ODE.IsScalarHeteroclinic`. -/
@[simp, grind =]
theorem isScalarHeteroclinic_iff {g : ℝ → ℝ} {a b : ℝ} {γ : ℝ → ℝ} :
    IsScalarHeteroclinic g a b γ ↔
      (∀ ξ : ℝ, HasDerivAt γ (g (γ ξ)) ξ) ∧
        Tendsto γ atBot (𝓝 a) ∧
        Tendsto γ atTop (𝓝 b) :=
  Iff.rfl

end HeteroclinicDefs

section Existence

/-- Clamping onto `[a, b]` yields a globally `1`-Lipschitz retraction. -/
private lemma lipschitzWith_projIcc {a b : ℝ} :
    LipschitzWith 1 (fun x : ℝ ↦ max a (min b x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor
  · have h1 : min b x ≤ min b y + |x - y| := by
      rcases le_total x y with hxy | _
      · exact (min_le_min_left b hxy).trans (le_add_of_nonneg_right (abs_nonneg _))
      · exact min_le_iff.mpr (Or.elim (le_total b y)
          (fun hby ↦ Or.inl (by linarith [abs_nonneg (x - y), min_eq_left hby, min_le_left b x]))
          (fun hyb ↦ Or.inr (by linarith [le_abs_self (x - y), min_eq_right hyb])))
    exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left a (min b y), abs_nonneg (x - y)])
      (by linarith [h1, le_max_right a (min b y)]))
  · have h1 : min b y ≤ min b x + |x - y| := by
      rcases le_total y x with hyx | _
      · exact (min_le_min_left b hyx).trans (le_add_of_nonneg_right (abs_nonneg _))
      · exact min_le_iff.mpr (Or.elim (le_total b x)
          (fun hbx ↦ Or.inl (by linarith [abs_nonneg (x - y), min_eq_left hbx, min_le_left b y]))
          (fun hxb ↦ Or.inr (by linarith [neg_le_abs (x - y), min_eq_right hxb])))
    exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left a (min b x), abs_nonneg (x - y)])
      (by linarith [h1, le_max_right a (min b x)]))

private lemma projIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : max a (min b x) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma projIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : max a (min b x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- For a `C¹` scalar vector field `g` on an open neighborhood of `[a, b]` (`a < b`), if
`g a = 0`, `g b = 0`, and `g > 0` on `(a, b)`, then there exists a strictly increasing global
heteroclinic orbit `γ` connecting `a` (at `-∞`) to `b` (at `+∞`) inside `(a, b)`. -/
theorem exists_strictMono_heteroclinic_of_pos_on_Ioo
    {g : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) (hga : g a = 0) (hgb : g b = 0)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s) :
    ∃ γ : ℝ → ℝ, StrictMono γ ∧ (∀ ξ : ℝ, γ ξ ∈ Ioo a b) ∧ IsScalarHeteroclinic g a b γ := by
  have hg_lip : ∃ K : ℝ≥0, LipschitzOnWith K g (Icc a b) := by
    have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ g x‖₊) (Icc a b) := by
      have hfd : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
      exact (continuous_nnNorm.comp_continuousOn hfd).mono hsub
    obtain ⟨M, _, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hcont
    refine ⟨‖fderiv ℝ g M‖₊, (convex_Icc a b).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hx)))
      fun x hx ↦ hM hx⟩
  obtain ⟨K, hK⟩ := hg_lip
  let clamp : ℝ → ℝ := fun x ↦ max a (min b x)
  let gtilde : ℝ → ℝ := fun x ↦ g (clamp x)
  have hgt_lip : LipschitzWith K gtilde := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hK.dist_le_mul (clamp x) (projIcc_mem hab.le x) (clamp y) (projIcc_mem hab.le y)
    have h2 := (lipschitzWith_projIcc (a := a) (b := b)).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  let φ : Flow ℝ ℝ := TauCeti.flowOfLipschitz gtilde hgt_lip
  let s₀ : ℝ := (a + b) / 2
  have hs₀_mem : s₀ ∈ Ioo a b := ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
  let γ : ℝ → ℝ := fun ξ ↦ φ ξ s₀
  have hgt_a : gtilde a = 0 := by
    simp only [gtilde, clamp, projIcc_eq_self (left_mem_Icc.mpr hab.le), hga]
  have hgt_b : gtilde b = 0 := by
    simp only [gtilde, clamp, projIcc_eq_self (right_mem_Icc.mpr hab.le), hgb]
  have hφ_a : ∀ t : ℝ, φ t a = a :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hgt_lip a).mpr hgt_a
  have hφ_b : ∀ t : ℝ, φ t b = b :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hgt_lip b).mpr hgt_b
  have hγ_ne_a : ∀ ξ : ℝ, γ ξ ≠ a := fun ξ h ↦ by
    have h0 : φ (-ξ) (γ ξ) = φ (-ξ) a := by rw [h]
    dsimp only [γ] at h0
    rw [Flow.map_neg_apply_map, hφ_a] at h0
    exact hs₀_mem.1.ne' h0
  have hγ_ne_b : ∀ ξ : ℝ, γ ξ ≠ b := fun ξ h ↦ by
    have h0 : φ (-ξ) (γ ξ) = φ (-ξ) b := by rw [h]
    dsimp only [γ] at h0
    rw [Flow.map_neg_apply_map, hφ_b] at h0
    exact hs₀_mem.2.ne h0
  have hγ_cont : Continuous γ :=
    φ.continuous continuous_id continuous_const
  have hγ0 : γ 0 = s₀ := by simp [γ]
  have hγ_mem : ∀ ξ : ℝ, γ ξ ∈ Ioo a b := by
    intro ξ
    have ha_lt : a < γ ξ := by
      by_contra hle
      push Not at hle
      rcases le_total 0 ξ with h | h
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h hγ_cont.continuousOn
          ⟨hle, hγ0 ▸ hs₀_mem.1.le⟩
        exact hγ_ne_a c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h hγ_cont.continuousOn
          ⟨hle, hγ0 ▸ hs₀_mem.1.le⟩
        exact hγ_ne_a c hc
    have hlt_b : γ ξ < b := by
      by_contra hle
      push Not at hle
      rcases le_total 0 ξ with h | h
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h hγ_cont.continuousOn
          ⟨hγ0 ▸ hs₀_mem.2.le, hle⟩
        exact hγ_ne_b c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h hγ_cont.continuousOn
          ⟨hγ0 ▸ hs₀_mem.2.le, hle⟩
        exact hγ_ne_b c hc
    exact ⟨ha_lt, hlt_b⟩
  have hγ_deriv : ∀ ξ : ℝ, HasDerivAt γ (g (γ ξ)) ξ := by
    intro ξ
    have hd := TauCeti.hasDerivAt_flowOfLipschitz hgt_lip s₀ ξ
    have hmem := hγ_mem ξ
    have heq : gtilde (γ ξ) = g (γ ξ) := by
      simp only [gtilde, clamp, projIcc_eq_self (Ioo_subset_Icc_self hmem)]
    rwa [heq] at hd
  have hγ_mono : StrictMono γ :=
    strictMono_of_deriv_pos fun ξ ↦ by
      rw [(hγ_deriv ξ).deriv]
      exact hpos _ (hγ_mem ξ)
  have hg_cont_Icc : ContinuousOn g (Icc a b) := (hg.continuousOn).mono hsub
  have hlim_top : Tendsto γ atTop (𝓝 b) := by
    have hbdd : BddAbove (range γ) := ⟨b, forall_mem_range.2 fun ξ ↦ (hγ_mem ξ).2.le⟩
    have hL : Tendsto γ atTop (𝓝 (⨆ ξ : ℝ, γ ξ)) := tendsto_atTop_ciSup hγ_mono.monotone hbdd
    set L : ℝ := ⨆ ξ : ℝ, γ ξ
    have hLa : a < L := hs₀_mem.1.trans_le (hγ0 ▸ le_ciSup hbdd 0)
    have hLb : L ≤ b := ciSup_le fun ξ ↦ (hγ_mem ξ).2.le
    by_contra hne
    have hL_lt : L < b := lt_of_le_of_ne hLb fun heq ↦ hne (heq ▸ hL)
    have hgL : 0 < g L := hpos L ⟨hLa, hL_lt⟩
    have hlim_diff : Tendsto (fun n : ℕ ↦ γ ((n : ℝ) + 1) - γ (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ γ ((n : ℝ) + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ ↦ γ (n : ℝ)) atTop (𝓝 L) :=
        hL.comp tendsto_natCast_atTop_atTop
      simpa only [sub_self] using h1.sub h2
    have hge : ∀ᶠ n : ℕ in atTop, g L / 2 ≤ γ ((n : ℝ) + 1) - γ (n : ℝ) := by
      have hgc : ContinuousAt g L := hg_cont_Icc.continuousAt (Icc_mem_nhds hLa hL_lt)
      have hlim_g : Tendsto (fun x ↦ g (γ x)) atTop (𝓝 (g L)) := hgc.tendsto.comp hL
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hlim_g.eventually (Ioi_mem_nhds (by linarith : g L / 2 < g L)))
      refine eventually_atTop.2 ⟨⌈max N 0⌉₊, fun n hn ↦ ?_⟩
      have hnN : N ≤ (n : ℝ) := (le_max_left N 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope γ (fun x ↦ g (γ x))
        (by linarith : (n : ℝ) < (n : ℝ) + 1)
        (fun x _ ↦ (hγ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hγ_deriv x)
      have hcN : N ≤ c := hnN.trans hc.1.le
      have hgc_gt : g L / 2 < g (γ c) := hN c hcN
      rw [show ((n : ℝ) + 1 - (n : ℝ)) = 1 by ring, div_one] at hce
      linarith
    have h0_ge := ge_of_tendsto hlim_diff hge
    linarith
  have hlim_bot : Tendsto γ atBot (𝓝 a) := by
    have hbdd : BddBelow (range γ) := ⟨a, forall_mem_range.2 fun ξ ↦ (hγ_mem ξ).1.le⟩
    have hL : Tendsto γ atBot (𝓝 (⨅ ξ : ℝ, γ ξ)) := tendsto_atBot_ciInf hγ_mono.monotone hbdd
    set L : ℝ := ⨅ ξ : ℝ, γ ξ
    have hLa : a ≤ L := le_ciInf fun ξ ↦ (hγ_mem ξ).1.le
    have hLb : L < b := (ciInf_le hbdd 0).trans_lt (hγ0 ▸ hs₀_mem.2)
    by_contra hne
    have ha_lt : a < L := lt_of_le_of_ne hLa fun heq ↦ hne (heq.symm ▸ hL)
    have hgL : 0 < g L := hpos L ⟨ha_lt, hLb⟩
    have hlim_diff : Tendsto (fun n : ℕ ↦ γ (-(n : ℝ)) - γ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ γ (-(n : ℝ))) atTop (𝓝 L) :=
        hL.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ γ (-((n : ℝ) + 1))) atTop (𝓝 L) :=
        hL.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [sub_self] using h1.sub h2
    have hge : ∀ᶠ n : ℕ in atTop, g L / 2 ≤ γ (-(n : ℝ)) - γ (-((n : ℝ) + 1)) := by
      have hgc : ContinuousAt g L := hg_cont_Icc.continuousAt (Icc_mem_nhds ha_lt hLb)
      have hlim_g : Tendsto (fun x ↦ g (γ x)) atBot (𝓝 (g L)) := hgc.tendsto.comp hL
      obtain ⟨N, hN⟩ := eventually_atBot.1
        (hlim_g.eventually (Ioi_mem_nhds (by linarith : g L / 2 < g L)))
      refine eventually_atTop.2 ⟨⌈max (-N) 0⌉₊, fun n hn ↦ ?_⟩
      have hnN : -N ≤ (n : ℝ) :=
        (le_max_left (-N) 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope γ (fun x ↦ g (γ x))
        (by linarith : -((n : ℝ) + 1) < -(n : ℝ))
        (fun x _ ↦ (hγ_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hγ_deriv x)
      have hcN : c ≤ N := hc.2.le.trans (by linarith)
      have hgc_gt : g L / 2 < g (γ c) := hN c hcN
      rw [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring, div_one] at hce
      linarith
    have h0_ge := ge_of_tendsto hlim_diff hge
    linarith
  exact ⟨γ, hγ_mono, hγ_mem, hγ_deriv, hlim_bot, hlim_top⟩

/-- Symmetric decreasing heteroclinic existence: if `g` is `C¹` on an open neighborhood of `[a, b]`
(`a < b`), `g a = g b = 0`, and `g < 0` on `(a, b)`, then there exists a strictly decreasing global
heteroclinic orbit connecting `b` (at `-∞`) to `a` (at `+∞`) inside `(a, b)`. -/
theorem exists_strictAnti_heteroclinic_of_neg_on_Ioo
    {g : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) (hga : g a = 0) (hgb : g b = 0)
    (hneg : ∀ s ∈ Ioo a b, g s < 0) :
    ∃ γ : ℝ → ℝ, StrictAnti γ ∧ (∀ ξ : ℝ, γ ξ ∈ Ioo a b) ∧ IsScalarHeteroclinic g b a γ := by
  have hneg_pos : ∀ s ∈ Ioo a b, 0 < (-g) s := fun s hs ↦ neg_pos.mpr (hneg s hs)
  obtain ⟨γ₀, hγ₀_mono, hγ₀_mem, hγ₀_het⟩ :=
    exists_strictMono_heteroclinic_of_pos_on_Ioo hab hU hsub hg.neg
      (by simp [hga]) (by simp [hgb]) hneg_pos
  refine ⟨fun ξ ↦ γ₀ (-ξ), fun ξ₁ ξ₂ hlt ↦ hγ₀_mono (neg_lt_neg hlt),
    fun ξ ↦ hγ₀_mem (-ξ), ?_, ?_, ?_⟩
  · intro ξ
    have hcomp := (hγ₀_het.1 (-ξ)).comp ξ (hasDerivAt_neg ξ)
    simpa only [Function.comp_def, neg_mul_neg, mul_one] using hcomp
  · exact hγ₀_het.2.2.comp tendsto_neg_atBot_atTop
  · exact hγ₀_het.2.1.comp tendsto_neg_atTop_atBot

end Existence

section Obstruction

/-- Intermediate-equilibrium obstruction: if `g` is `C¹` near an interior root `c` strictly between
`a` and `b`, then no global solution `γ` of `γ' = g ∘ γ` can connect `a` at `-∞` to `b` at `+∞`.
Equivalently, an interior equilibrium blocks any scalar heteroclinic orbit across it. -/
theorem not_exists_heteroclinic_of_root_mem_Ioo
    {g : ℝ → ℝ} {U : Set ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo (min a b) (max a b)) (hU : IsOpen U) (hcU : c ∈ U)
    (hg : ContDiffOn ℝ 1 g U) (hgc : g c = 0) :
    ¬ ∃ γ : ℝ → ℝ, IsScalarHeteroclinic g a b γ := by
  rintro ⟨γ, hγ_deriv, hγ_bot, hγ_top⟩
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun ξ ↦ (hγ_deriv ξ).continuousAt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hU c hcU
  have hlip : ∃ K : ℝ≥0, LipschitzOnWith K g (closedBall c (δ / 2)) := by
    have hcb : closedBall c (δ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hδ_sub
    have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ g x‖₊) (closedBall c (δ / 2)) :=
      (continuous_nnNorm.comp_continuousOn
        (hg.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hcb
    obtain ⟨M, _, hM⟩ := (isCompact_closedBall c (δ / 2)).exists_isMaxOn
      ⟨c, mem_closedBall_self (half_pos hδ_pos).le⟩ hcont
    exact ⟨‖fderiv ℝ g M‖₊, (convex_closedBall c (δ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hcb hx)))
      fun x hx ↦ hM hx⟩
  obtain ⟨K, hK⟩ := hlip
  have hξ₀ : ∃ ξ₀ : ℝ, γ ξ₀ = c := by
    rcases lt_trichotomy a b with hab | hab | hba
    · rw [min_eq_left hab.le, max_eq_right hab.le] at hc
      obtain ⟨ξ₁, hξ₁⟩ := (hγ_bot.eventually (Iio_mem_nhds hc.1)).exists
      obtain ⟨ξ₂, hξ₂⟩ := (hγ_top.eventually (Ioi_mem_nhds hc.2)).exists
      rcases le_total ξ₁ ξ₂ with h12 | _
      · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc h12 hγ_cont.continuousOn ⟨hξ₁.le, hξ₂.le⟩
        exact ⟨ξ, hξ⟩
      · obtain ⟨ξ₁', hξ₁', h12⟩ := ((hγ_bot.eventually (Iio_mem_nhds hc.1)).and
          (eventually_le_atBot ξ₂)).exists
        obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc h12 hγ_cont.continuousOn ⟨hξ₁'.le, hξ₂.le⟩
        exact ⟨ξ, hξ⟩
    · subst hab
      simp only [min_self, max_self, Ioo_self, mem_empty_iff_false] at hc
    · rw [min_eq_right hba.le, max_eq_left hba.le] at hc
      obtain ⟨ξ₂, hξ₂⟩ := (hγ_top.eventually (Iio_mem_nhds hc.1)).exists
      obtain ⟨ξ₁', hξ₁', h12⟩ := ((hγ_bot.eventually (Ioi_mem_nhds hc.2)).and
        (eventually_le_atBot ξ₂)).exists
      obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc' h12 hγ_cont.continuousOn ⟨hξ₂.le, hξ₁'.le⟩
      exact ⟨ξ, hξ⟩
  obtain ⟨ξ₀, hξ₀⟩ := hξ₀
  let S : Set ℝ := {ξ : ℝ | γ ξ = c}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hγ_cont
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro η hη
    have hη_eq : γ η = c := hη
    have hball : ∀ᶠ ξ in 𝓝 η, γ ξ ∈ closedBall c (δ / 2) := by
      refine hγ_cont.continuousAt.tendsto.eventually ?_
      rw [hη_eq]
      exact closedBall_mem_nhds c (half_pos hδ_pos)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1 hball
    refine ⟨ε, hε_pos, fun ξ hξ ↦ ?_⟩
    rw [mem_ball, Real.dist_eq] at hξ
    rcases le_total η ξ with hle | hge
    · let w : ℝ → ℝ := fun t ↦ γ (η + t) - c
      have hw_cont : ContinuousOn w (Icc 0 (ξ - η)) :=
        (hγ_cont.comp (continuous_const.add continuous_id)).sub continuous_const |>.continuousOn
      have hw_deriv : ∀ t ∈ Ico 0 (ξ - η), HasDerivWithinAt w (g (γ (η + t))) (Ici t) t := by
        intro t _
        have hd := (hγ_deriv (η + t)).comp t ((hasDerivAt_const t η).add (hasDerivAt_id t))
        have hd' : HasDerivAt w (g (γ (η + t))) t := by
          simpa only [w, Function.comp_def, zero_add, mul_one] using hd.sub_const c
        exact hd'.hasDerivWithinAt
      have hw0 : w 0 = 0 := by simp [w, hη_eq]
      have hbound : ∀ t ∈ Ico 0 (ξ - η), ‖g (γ (η + t))‖ ≤ (K : ℝ) * ‖w t‖ := by
        intro t ht
        have hmem : γ (η + t) ∈ closedBall c (δ / 2) := hε (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
          exact ht.2.trans_le (le_abs_self _ |>.trans hξ.le))
        have hlip_pt := hK.dist_le_mul (γ (η + t)) hmem c
          (mem_closedBall_self (half_pos hδ_pos).le)
        rw [hgc, Real.dist_eq, sub_zero, Real.dist_eq] at hlip_pt
        simpa only [Real.norm_eq_abs, w] using hlip_pt
      have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont hw_deriv hw0 hbound
        (ξ - η) ⟨sub_nonneg.mpr hle, le_rfl⟩
      change γ ξ = c
      simpa only [w, add_sub_cancel, sub_eq_zero] using hz
    · let w : ℝ → ℝ := fun t ↦ γ (η - t) - c
      have hw_cont : ContinuousOn w (Icc 0 (η - ξ)) :=
        (hγ_cont.comp (continuous_const.sub continuous_id)).sub continuous_const |>.continuousOn
      have hw_deriv : ∀ t ∈ Ico 0 (η - ξ), HasDerivWithinAt w (-g (γ (η - t))) (Ici t) t := by
        intro t _
        have hd := (hγ_deriv (η - t)).comp t ((hasDerivAt_const t η).sub (hasDerivAt_id t))
        have hd' : HasDerivAt w (-g (γ (η - t))) t := by
          simpa only [w, Function.comp_def, zero_sub, mul_neg, mul_one] using hd.sub_const c
        exact hd'.hasDerivWithinAt
      have hw0 : w 0 = 0 := by simp [w, hη_eq]
      have hbound : ∀ t ∈ Ico 0 (η - ξ), ‖-g (γ (η - t))‖ ≤ (K : ℝ) * ‖w t‖ := by
        intro t ht
        have hmem : γ (η - t) ∈ closedBall c (δ / 2) := hε (by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1]
          have : η - ξ ≤ |ξ - η| := by rw [abs_sub_comm]; exact le_abs_self _
          exact ht.2.trans_le (this.trans hξ.le))
        have hlip_pt := hK.dist_le_mul (γ (η - t)) hmem c
          (mem_closedBall_self (half_pos hδ_pos).le)
        rw [hgc, Real.dist_eq, sub_zero, Real.dist_eq] at hlip_pt
        simpa only [norm_neg, Real.norm_eq_abs, w] using hlip_pt
      have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont hw_deriv hw0 hbound
        (η - ξ) ⟨sub_nonneg.mpr hge, le_rfl⟩
      change γ ξ = c
      simpa only [w, sub_sub_cancel, sub_eq_zero] using hz
  have hS_univ : S = univ :=
    isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (Set.Nonempty.ne_empty ⟨ξ₀, hξ₀⟩)
  have hconst : γ = fun _ ↦ c := funext fun ξ ↦ by
    have hmem : ξ ∈ S := hS_univ ▸ mem_univ ξ
    exact hmem
  have hcb : c = b := tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) hγ_top
  rcases le_or_gt a b with hab | hba
  · rw [max_eq_right hab] at hc
    exact hc.2.ne hcb
  · rw [min_eq_right hba.le] at hc
    exact hc.1.ne' hcb

end Obstruction

section LinearInvariantTrapping

/-- If an autonomous ODE `γ' = V(γ)` in a normed real space `E` admits a continuous linear
functional `φ : E →L[ℝ] ℝ` with `φ xStar = 0` and `φ (V x) = α x * φ x` on an open set `U` where
`α` is continuous and non-negative in a neighborhood of `xStar`, then any global solution `γ`
lying in `U` and converging to `xStar` as `ξ → +∞` satisfies `φ (γ ξ) = 0` for all `ξ : ℝ`. -/
theorem eq_zero_along_orbit_of_linear_invariant_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {U : Set E} {φ : E →L[ℝ] ℝ} {α : E → ℝ} {xStar : E} {δ : ℝ}
    (hδ : 0 < δ) (hxStar : φ xStar = 0)
    (hmult : ∀ x ∈ U, φ (V x) = α x * φ x)
    (hα_cont : ContinuousOn α U)
    (hα_nonneg : ∀ x ∈ ball xStar δ, 0 ≤ α x)
    {γ : ℝ → E} (hγU : ∀ ξ : ℝ, γ ξ ∈ U) (hγ_deriv : ∀ ξ : ℝ, HasDerivAt γ (V (γ ξ)) ξ)
    (hγ_top : Tendsto γ atTop (𝓝 xStar)) :
    ∀ ξ : ℝ, φ (γ ξ) = 0 := by
  let r : ℝ → ℝ := fun ξ ↦ φ (γ ξ)
  have hr_deriv : ∀ ξ : ℝ, HasDerivAt r (α (γ ξ) * r ξ) ξ := fun ξ ↦ by
    have hd := φ.hasFDerivAt.comp_hasDerivAt ξ (hγ_deriv ξ)
    rwa [hmult (γ ξ) (hγU ξ)] at hd
  have hr_top : Tendsto r atTop (𝓝 0) :=
    (hxStar ▸ φ.continuous.tendsto xStar).comp hγ_top
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atTop.1 (hγ_top.eventually (ball_mem_nhds xStar hδ))
  have hr2_mono : MonotoneOn (fun ξ ↦ r ξ ^ 2) (Ici ξ₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ξ₀)
      (fun ξ _ ↦ ((hr_deriv ξ).fun_pow 2).continuousAt.continuousWithinAt)
      (fun ξ _ ↦ ((hr_deriv ξ).fun_pow 2).differentiableAt.differentiableWithinAt) fun ξ hξ ↦ ?_
    have h2 : HasDerivAt (fun t ↦ r t ^ 2) (2 * r ξ * (α (γ ξ) * r ξ)) ξ := by
      convert (hr_deriv ξ).fun_pow 2 using 1
      ring
    rw [h2.deriv]
    have hα_pos : 0 ≤ α (γ ξ) := hα_nonneg _ (hξ₀ ξ (interior_subset hξ))
    nlinarith [sq_nonneg (r ξ)]
  have hr_tail : ∀ ξ ≥ ξ₀, r ξ = 0 := by
    intro ξ hξ
    have hsq_le : r ξ ^ 2 ≤ 0 := by
      have hlim2 : Tendsto (fun t ↦ r t ^ 2) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0)] using
          ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.comp hr_top
      exact ge_of_tendsto hlim2
        (eventually_atTop.2 ⟨ξ, fun t ht ↦ hr2_mono hξ (hξ.trans ht) ht⟩)
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  intro ξ
  rcases le_or_gt ξ₀ ξ with hle | hlt
  · exact hr_tail ξ hle
  · let w : ℝ → ℝ := fun t ↦ r (ξ₀ - t)
    have hw_cont : ContinuousOn w (Icc 0 (ξ₀ - ξ)) :=
      fun t _ ↦ ((hr_deriv (ξ₀ - t)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have hw_deriv : ∀ t ∈ Ico 0 (ξ₀ - ξ),
        HasDerivWithinAt w (-(α (γ (ξ₀ - t)) * w t)) (Ici t) t := fun t _ ↦ by
      have hc := (hr_deriv (ξ₀ - t)).comp t ((hasDerivAt_const t ξ₀).sub (hasDerivAt_id t))
      have hc' : HasDerivAt w (-(α (γ (ξ₀ - t)) * w t)) t := by
        simpa only [w, Function.comp_def, zero_sub, mul_neg, mul_one] using hc
      exact hc'.hasDerivWithinAt
    have hK_bdd : ∃ K : ℝ, ∀ t ∈ Icc 0 (ξ₀ - ξ), |α (γ (ξ₀ - t))| ≤ K := by
      have hcomp_cont : ContinuousOn (fun t ↦ |α (γ (ξ₀ - t))|) (Icc 0 (ξ₀ - ξ)) := by
        refine continuous_abs.comp_continuousOn (hα_cont.comp ?_ fun t _ ↦ hγU (ξ₀ - t))
        exact (Continuous.comp (continuous_iff_continuousAt.2 fun s ↦ (hγ_deriv s).continuousAt)
          (continuous_const.sub continuous_id)).continuousOn
      obtain ⟨M, _, hM⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (by linarith)⟩ hcomp_cont
      exact ⟨|α (γ (ξ₀ - M))|, fun t ht ↦ hM ht⟩
    obtain ⟨K, hK⟩ := hK_bdd
    have hw0 : w 0 = 0 := by simpa only [w, sub_zero] using hr_tail ξ₀ le_rfl
    have hbound : ∀ t ∈ Ico 0 (ξ₀ - ξ), ‖-(α (γ (ξ₀ - t)) * w t)‖ ≤ K * ‖w t‖ := fun t ht ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht)) (abs_nonneg _)
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont hw_deriv hw0 hbound
      (ξ₀ - ξ) ⟨by linarith, le_rfl⟩
    simpa only [w, sub_sub_cancel] using hzero

end LinearInvariantTrapping

section Witnesses

/-- Base-case witness: the logistic vector field `s ↦ s * (1 - s)` admits a strictly increasing
heteroclinic orbit from `0` to `1` inside `(0, 1)`. -/
theorem exists_logistic_heteroclinic_witness :
    ∃ γ : ℝ → ℝ, StrictMono γ ∧ (∀ ξ : ℝ, γ ξ ∈ Ioo (0 : ℝ) 1) ∧
      IsScalarHeteroclinic (fun s : ℝ ↦ s * (1 - s)) 0 1 γ :=
  exists_strictMono_heteroclinic_of_pos_on_Ioo zero_lt_one isOpen_univ (subset_univ _)
    (by fun_prop) (by norm_num) (by norm_num) fun _ hs ↦ mul_pos hs.1 (sub_pos.mpr hs.2)

/-- Obstruction sharpness witness: the bistable cubic `s ↦ s * (s - 1 / 2) * (1 - s)` admits no
global heteroclinic orbit connecting `0` to `1` because of the interior equilibrium `1 / 2`. -/
theorem not_exists_bistable_zero_one_heteroclinic_witness :
    ¬ ∃ γ : ℝ → ℝ, IsScalarHeteroclinic (fun s : ℝ ↦ s * (s - 1 / 2) * (1 - s)) 0 1 γ :=
  not_exists_heteroclinic_of_root_mem_Ioo (c := 1 / 2)
    ⟨by norm_num, by norm_num⟩ isOpen_univ (mem_univ _) (by fun_prop) (by norm_num)

end Witnesses

end ODE
