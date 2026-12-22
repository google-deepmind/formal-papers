module

public import PaperLib.Topology.JordanCurve.ArcCrossing
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Equivariant Curve Convergence and Planar Non-Linking Criteria

This module links continuous equivariant curves in `ℍ` with ideal boundary endpoints,
ultraparallelism, and non-separating geodesic triples via Maehara–Jordan `ArcCrossing`:

- Any continuous `g`-equivariant curve `c : ℝ → ℍ` (`c (t + 1) = g • c t`) for hyperbolic `g`
  converges in `discCoordinate I` to `cayleyBoundary (attractingFixedPoint hg)` as `t → +∞` and
  to `cayleyBoundary (repellingFixedPoint hg)` as `t → -∞`
  (`tendsto_discCoordinate_I_equivariant_atTop`, `tendsto_discCoordinate_I_equivariant_atBot`).
- Ultraparallelism of geodesics with disjoint ideal endpoints is equivalent to non-separation on
  `sphere (0 : ℂ) 1` (`areUltraparallel_iff_not_curveSeparates`).
- Disjoint continuous equivariant curves with disjoint fixed-point sets have ultraparallel axes
  (`areUltraparallel_of_disjoint_equivariant_curves`), and three pairwise disjoint equivariant
  curves connected to a common point by paths avoiding the other two curves have axes forming a
  non-separating triple (`areNonSeparatingTriple_of_connected_witness`).
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

section EquivariantCurves

/-- Along any continuous `g`-equivariant curve `c : ℝ → ℍ` (`c (t + 1) = g • c t`), the Cayley
disc coordinate `discCoordinate I (c t)` converges to `cayleyBoundary (attractingFixedPoint hg)` as
`t → +∞`. -/
theorem tendsto_discCoordinate_I_equivariant_atTop {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {c : ℝ → ℍ} (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) :
    Tendsto (fun t : ℝ ↦ discCoordinate UpperHalfPlane.I (c t)) atTop
      (𝓝 (cayleyBoundary (attractingFixedPoint hg) : ℂ)) := by
  have hc_zpow : ∀ (n : ℤ) (s : ℝ), c (s + n) = (g ^ n) • c s := by
    intro n
    induction n using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have heq : s + (((n : ℤ) + 1 : ℤ) : ℝ) = (s + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [heq, hc_eq, ih, ← mul_smul, ← zpow_one_add, add_comm (1 : ℤ)]
    | pred n ih =>
      intro s
      have h1 := hc_eq (s + (-((n : ℤ) + 1) : ℝ))
      have heq1 : s + -((n : ℤ) + 1 : ℝ) + 1 = s + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [heq1, ih s] at h1
      have h2 := congrArg (g⁻¹ • ·) h1
      rw [inv_smul_smul, ← mul_smul, ← zpow_neg_one, ← zpow_add] at h2
      have heq2 : s + (((-(n : ℤ) - 1 : ℤ) : ℝ)) = s + -((n : ℤ) + 1 : ℝ) := by push_cast; ring
      rw [heq2, show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring]
      exact h2.symm
  have hcomp : IsCompact (c '' Icc (0 : ℝ) 1) := isCompact_Icc.image hc_cont
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (c 0)
  have hR_bound : ∀ s ∈ Icc (0 : ℝ) 1, dist (c s) (c 0) ≤ R :=
    fun s hs ↦ mem_closedBall.1 (hR (mem_image_of_mem c hs))
  have hR_nonneg : 0 ≤ R :=
    (dist_nonneg (x := c 0) (y := c 0)).trans (hR_bound 0 ⟨le_rfl, zero_le_one⟩)
  set σ := hyperbolicAxis hg
  set ℓ := translationLength hg
  have hlim_pow : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I ((g ^ n) • c 0)) atTop
      (𝓝 (cayleyBoundary (attractingFixedPoint hg) : ℂ)) := by
    simpa only [hyperbolicAxis_smul_infty] using
      tendsto_discCoordinate_I_pow_smul_of_eq_conj_dilation (translationLength_pos hg)
        (eq_conj_dilation_translationLength hg) (c 0)
  have hdist_top : Tendsto (fun n : ℕ ↦ dist ((g ^ n) • c 0) UpperHalfPlane.I) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hpow_g (n : ℕ) : g ^ n = σ * ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := by
      rw [eq_conj_dilation_translationLength hg, conj_pow]
      congr 2
      induction n with
      | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
      | succ n ih =>
        rw [pow_succ, ih, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
        congr 2; push_cast; ring
    have hℓ := translationLength_pos hg
    refine ⟨⌈(max M 0 + dist (c 0) UpperHalfPlane.I) / ℓ⌉₊ + 1, fun n hn ↦ ?_⟩
    have hdisp : (n : ℝ) * ℓ ≤ dist ((g ^ n) • c 0) (c 0) := by
      rw [hpow_g n]
      have hnn : 0 ≤ (n : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg n) hℓ.le
      simpa only [abs_of_nonneg hnn] using
        Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul σ ((n : ℝ) * ℓ) (c 0)
    have htri := dist_triangle ((g ^ n) • c 0) UpperHalfPlane.I (c 0)
    rw [dist_comm UpperHalfPlane.I (c 0)] at htri
    have hn_ge : (max M 0 + dist (c 0) UpperHalfPlane.I) / ℓ < (n : ℝ) := by
      have h1 : (max M 0 + dist (c 0) UpperHalfPlane.I) / ℓ ≤
          (⌈(max M 0 + dist (c 0) UpperHalfPlane.I) / ℓ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(max M 0 + dist (c 0) UpperHalfPlane.I) / ℓ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hn
      linarith
    have hmul := (div_lt_iff₀ hℓ).1 hn_ge
    linarith [le_max_left M 0]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 hlim_pow) (ε / 2) (half_pos hε))
  have hcosh_top : Tendsto (fun n : ℕ ↦ Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2))
      atTop atTop :=
    Real.tendsto_cosh_atTop.comp (hdist_top.atTop_div_const zero_lt_two)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (hcosh_top.eventually_ge_atTop (max 1 (Real.sinh (R / 2) / (ε / 2) + 1)))
  rw [Filter.eventually_atTop]
  refine ⟨(max N₁ N₂ : ℕ), fun t ht ↦ ?_⟩
  set n : ℕ := ⌊t⌋₊
  have hn_ge : max N₁ N₂ ≤ n := Nat.le_floor (by exact_mod_cast ht)
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
  set s : ℝ := t - (n : ℝ)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.2 (Nat.floor_le ht0), ?_⟩
    linarith [Nat.lt_floor_add_one t]
  have hct : c t = (g ^ n) • c s := by
    have h1 := hc_zpow (n : ℤ) s
    rw [zpow_natCast, show s + (n : ℤ) = t by dsimp [s]; push_cast; ring] at h1
    exact h1
  have hdiff : ‖discCoordinate UpperHalfPlane.I (c t) -
      discCoordinate UpperHalfPlane.I ((g ^ n) • c 0)‖ < ε / 2 := by
    rw [norm_discCoordinate_I_sub, hct, (isometry_smul ℍ (g ^ n)).dist_eq]
    have hsinh : Real.sinh (dist (c s) (c 0) / 2) ≤ Real.sinh (R / 2) :=
      Real.sinh_le_sinh.2 (div_le_div_of_nonneg_right (hR_bound s hs_mem) zero_le_two)
    have hcosh1 : 1 ≤ Real.cosh (dist ((g ^ n) • c s) UpperHalfPlane.I / 2) :=
      Real.one_le_cosh _
    have hcosh2 : max 1 (Real.sinh (R / 2) / (ε / 2) + 1) ≤
        Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2) :=
      hN₂ n (le_trans (le_max_right N₁ N₂) hn_ge)
    have hcosh2_pos : 0 < Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2) :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hcosh2)
    have hden_le : Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2) ≤
        Real.cosh (dist ((g ^ n) • c s) UpperHalfPlane.I / 2) *
        Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2) :=
      le_mul_of_one_le_left hcosh2_pos.le hcosh1
    have hnum_nn : 0 ≤ Real.sinh (dist (c s) (c 0) / 2) :=
      Real.sinh_nonneg_iff.2 (div_nonneg dist_nonneg zero_le_two)
    calc
      Real.sinh (dist (c s) (c 0) / 2) /
          (Real.cosh (dist ((g ^ n) • c s) UpperHalfPlane.I / 2) *
            Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2))
        ≤ Real.sinh (R / 2) / Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2) :=
          div_le_div₀ (Real.sinh_nonneg_iff.2 (div_nonneg hR_nonneg zero_le_two))
            hsinh hcosh2_pos hden_le
      _ < ε / 2 := by
        rw [div_lt_iff₀ hcosh2_pos]
        have hgt : Real.sinh (R / 2) / (ε / 2) <
            Real.cosh (dist ((g ^ n) • c 0) UpperHalfPlane.I / 2) :=
          lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hcosh2)
        have hmul := (div_lt_iff₀ (half_pos hε)).1 hgt
        linarith
  rw [← Complex.dist_eq] at hdiff
  have htri := dist_triangle (discCoordinate UpperHalfPlane.I (c t))
    (discCoordinate UpperHalfPlane.I ((g ^ n) • c 0))
    (cayleyBoundary (attractingFixedPoint hg) : ℂ)
  linarith [hN₁ n (le_trans (le_max_left N₁ N₂) hn_ge)]

/-- Along any continuous `g`-equivariant curve `c : ℝ → ℍ` (`c (t + 1) = g • c t`), the Cayley
disc coordinate `discCoordinate I (c t)` converges to `cayleyBoundary (repellingFixedPoint hg)` as
`t → -∞`. -/
theorem tendsto_discCoordinate_I_equivariant_atBot {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {c : ℝ → ℍ} (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) :
    Tendsto (fun t : ℝ ↦ discCoordinate UpperHalfPlane.I (c t)) atBot
      (𝓝 (cayleyBoundary (repellingFixedPoint hg) : ℂ)) := by
  have hneg_eq : ∀ t : ℝ, c (-(t + 1)) = g⁻¹ • c (-t) := fun t ↦ by
    have h1 := hc_eq (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at h1
    exact (inv_smul_eq_iff.2 h1).symm
  have htop := tendsto_discCoordinate_I_equivariant_atTop (isHyperbolic_inv_iff.2 hg)
    (hc_cont.comp continuous_neg) hneg_eq
  rw [attractingFixedPoint_inv hg] at htop
  exact (htop.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp

/-- Compactify a continuous `g`-equivariant curve `c : ℝ → ℍ` into a `Path` in
`closedBall (0 : ℂ) 1` from `cayleyBoundary (repellingFixedPoint hg)` to
`cayleyBoundary (attractingFixedPoint hg)` whose `Ioo 0 1` image is
`discCoordinate I '' range c ⊆ ball (0 : ℂ) 1`. -/
private def pathOfEquivariantCurve {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) :
    Path (cayleyBoundary (repellingFixedPoint hg) : ℂ)
      (cayleyBoundary (attractingFixedPoint hg) : ℂ) where
  toFun u :=
    if u = 0 then (cayleyBoundary (repellingFixedPoint hg) : ℂ)
    else if u = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
    else discCoordinate UpperHalfPlane.I (c (Real.log ((u : ℝ) / (1 - (u : ℝ)))))
  source' := by simp
  target' := by simp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      have hlog_bot : Tendsto (fun v : unitInterval ↦ Real.log ((v : ℝ) / (1 - (v : ℝ))))
          (𝓝[≠] (0 : unitInterval)) atBot := by
        have hpos : ∀ᶠ v : unitInterval in 𝓝[≠] (0 : unitInterval),
            0 < (v : ℝ) / (1 - (v : ℝ)) := by
          have hlt1 : ∀ᶠ v : unitInterval in 𝓝 (0 : unitInterval), (v : ℝ) < 1 :=
            (continuous_subtypeVal.tendsto 0).eventually (gt_mem_nhds zero_lt_one)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with v hv0 hv1
          have hvpos : (0 : ℝ) < v := lt_of_le_of_ne (unitInterval.nonneg v)
            (fun h ↦ hv0 (Subtype.ext h.symm))
          exact div_pos hvpos (sub_pos.2 hv1)
        have hdiv0 : Tendsto (fun v : unitInterval ↦ (v : ℝ) / (1 - (v : ℝ)))
            (𝓝[≠] (0 : unitInterval)) (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, hpos⟩
          have h1 : Tendsto (fun v : unitInterval ↦ (v : ℝ) / (1 - (v : ℝ)))
              (𝓝 (0 : unitInterval)) (𝓝 ((0 : ℝ) / (1 - 0))) :=
            (continuous_subtypeVal.tendsto 0).div
              (tendsto_const_nhds.sub (continuous_subtypeVal.tendsto 0)) (by norm_num)
          rw [sub_zero, zero_div] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact Real.tendsto_log_nhdsGT_zero.comp hdiv0
      have hlim := (tendsto_discCoordinate_I_equivariant_atBot hg hc_cont hc_eq).comp hlog_bot
      rw [continuousAt_iff_punctured_nhds]
      have h0eq : (if (0 : unitInterval) = 0 then (cayleyBoundary (repellingFixedPoint hg) : ℂ)
          else if (0 : unitInterval) = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
          else discCoordinate UpperHalfPlane.I (c (Real.log (((0 : unitInterval) : ℝ) /
            (1 - ((0 : unitInterval) : ℝ)))))) = (cayleyBoundary (repellingFixedPoint hg) : ℂ) := by
        simp
      rw [h0eq]
      refine hlim.congr' ?_
      have hne1 : ∀ᶠ v : unitInterval in 𝓝 (0 : unitInterval), v ≠ 1 :=
        (isOpen_ne.mem_nhds zero_ne_one)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne1] with v hv0 hv1
      simp [mem_compl_singleton_iff.1 hv0, hv1]
    · by_cases hu1 : u = 1
      · subst hu1
        have hlog_top : Tendsto (fun v : unitInterval ↦ Real.log ((v : ℝ) / (1 - (v : ℝ))))
            (𝓝[≠] (1 : unitInterval)) atTop := by
          have hdiv_top : Tendsto (fun v : unitInterval ↦ (v : ℝ) / (1 - (v : ℝ)))
              (𝓝[≠] (1 : unitInterval)) atTop := by
            have hnum : Tendsto (fun v : unitInterval ↦ (v : ℝ))
                (𝓝[≠] (1 : unitInterval)) (𝓝 (1 : ℝ)) :=
              (continuous_subtypeVal.tendsto 1).mono_left nhdsWithin_le_nhds
            have hden : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
                (𝓝[≠] (1 : unitInterval)) (𝓝[>] (0 : ℝ)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · have h1 : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
                    (𝓝 (1 : unitInterval)) (𝓝 (1 - 1)) :=
                  tendsto_const_nhds.sub (continuous_subtypeVal.tendsto 1)
                rw [sub_self] at h1
                exact h1.mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with v hv1
                exact sub_pos.2 (lt_of_le_of_ne (unitInterval.le_one v)
                  (fun h ↦ hv1 (Subtype.ext h)))
            exact (hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)).congr
              fun _ ↦ (div_eq_mul_inv _ _).symm
          exact Real.tendsto_log_atTop.comp hdiv_top
        have hlim := (tendsto_discCoordinate_I_equivariant_atTop hg hc_cont hc_eq).comp hlog_top
        rw [continuousAt_iff_punctured_nhds]
        have h1eq : (if (1 : unitInterval) = 0 then (cayleyBoundary (repellingFixedPoint hg) : ℂ)
            else if (1 : unitInterval) = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
            else discCoordinate UpperHalfPlane.I (c (Real.log (((1 : unitInterval) : ℝ) /
              (1 - ((1 : unitInterval) : ℝ)))))) =
            (cayleyBoundary (attractingFixedPoint hg) : ℂ) := by
          simp
        rw [h1eq]
        refine hlim.congr' ?_
        have hne0 : ∀ᶠ v : unitInterval in 𝓝 (1 : unitInterval), v ≠ 0 :=
          (isOpen_ne.mem_nhds one_ne_zero)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne0] with v hv1 hv0
        simp [hv0, mem_compl_singleton_iff.1 hv1]
      · have hopen : IsOpen ({v : unitInterval | v ≠ 0 ∧ v ≠ 1}) :=
          isOpen_ne.inter isOpen_ne
        have hu_in : u ∈ ({v : unitInterval | v ≠ 0 ∧ v ≠ 1} : Set unitInterval) := ⟨hu0, hu1⟩
        have hratio_ne : (u : ℝ) / (1 - (u : ℝ)) ≠ 0 := by
          have hu_pos : (0 : ℝ) < u := lt_of_le_of_ne (unitInterval.nonneg u)
            (fun h ↦ hu0 (Subtype.ext h.symm))
          have hu_lt1 : (u : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one u)
            (fun h ↦ hu1 (Subtype.ext h))
          exact (div_pos hu_pos (sub_pos.2 hu_lt1)).ne'
        have hcont_at : ContinuousAt
            (fun v : unitInterval ↦
              discCoordinate UpperHalfPlane.I (c (Real.log ((v : ℝ) / (1 - (v : ℝ)))))) u := by
          have hsub_ne : (1 : ℝ) - (u : ℝ) ≠ 0 := sub_ne_zero.2 fun h ↦ hu1 (Subtype.ext h.symm)
          have hdiv : ContinuousAt (fun v : unitInterval ↦ (v : ℝ) / (1 - (v : ℝ))) u :=
            continuous_subtypeVal.continuousAt.div
              (continuousAt_const.sub continuous_subtypeVal.continuousAt) hsub_ne
          have hlog : ContinuousAt
              (fun v : unitInterval ↦ Real.log ((v : ℝ) / (1 - (v : ℝ)))) u :=
            ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hratio_ne) hdiv
          have hc_at : ContinuousAt
              (fun v : unitInterval ↦ c (Real.log ((v : ℝ) / (1 - (v : ℝ))))) u :=
            ContinuousAt.comp (g := c) hc_cont.continuousAt hlog
          exact ContinuousAt.comp (g := discCoordinate UpperHalfPlane.I)
            (continuous_discCoordinate UpperHalfPlane.I).continuousAt hc_at
        refine hcont_at.congr ?_
        filter_upwards [hopen.mem_nhds hu_in] with v ⟨hv0, hv1⟩
        simp [hv0, hv1]

private theorem pathOfEquivariantCurve_image_Ioo {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {c : ℝ → ℍ} (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) :
    pathOfEquivariantCurve hg hc_cont hc_eq '' Ioo (0 : unitInterval) 1 =
      discCoordinate UpperHalfPlane.I '' Set.range c := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_range]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨c (Real.log ((u : ℝ) / (1 - (u : ℝ)))), ⟨_, rfl⟩, ?_⟩
    simp [pathOfEquivariantCurve, hu0.ne', hu1.ne]
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    set r : ℝ := Real.exp t / (1 + Real.exp t)
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hr0 : 0 < r := div_pos hpos (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨⟨r, hr0.le, hr1.le⟩, ⟨hr0, hr1⟩, ?_⟩
    have hne0 : (⟨r, hr0.le, hr1.le⟩ : unitInterval) ≠ 0 := fun h ↦ hr0.ne' (congrArg Subtype.val h)
    have hne1 : (⟨r, hr0.le, hr1.le⟩ : unitInterval) ≠ 1 := fun h ↦ hr1.ne (congrArg Subtype.val h)
    have hratio : r / (1 - r) = Real.exp t := by
      dsimp [r]; field_simp; ring
    simp [pathOfEquivariantCurve, hne0, hne1, hratio]

private theorem mem_boundaryLeftHalfPlane_one_iff (ξ : OnePoint ℝ) :
    ξ ∈ boundaryLeftHalfPlane (1 : PSL(2, ℝ)) ↔ ∃ x : ℝ, x < 0 ∧ ξ = (x : OnePoint ℝ) := by
  rw [boundaryLeftHalfPlane_def, one_smul]; simp only [Set.mem_image, Set.mem_Iio, eq_comm]

/-- **Ultraparallelism equals boundary non-separation**: two geodesics with disjoint ideal
endpoints are ultraparallel if and only if their endpoint pairs do not separate each other on the
unit circle `sphere (0 : ℂ) 1`. -/
theorem areUltraparallel_iff_not_curveSeparates (g₁ g₂ : PSL(2, ℝ))
    (hdisj : Disjoint ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set (OnePoint ℝ))
      {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞}) :
    AreUltraparallel g₁ g₂ ↔
      ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
          (cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
          (cayleyBoundary (g₁ • ∞) : ℂ)
          (cayleyBoundary (g₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
          (cayleyBoundary (g₂ • ∞) : ℂ) := by
  have hmemS (u : Circle) : (u : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hstep1 :
      TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
          (cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
          (cayleyBoundary (g₁ • ∞) : ℂ)
          (cayleyBoundary (g₂ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
          (cayleyBoundary (g₂ • ∞) : ℂ) ↔
      TauCeti.CurveSeparates (Set.univ : Set (OnePoint ℝ))
          (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₁ • ∞)
          (g₂ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ∞) := by
    have heq := (TauCeti.curveSeparates_iff_circleSeparates
      Circle.homeomorphSphere.symm
      (hmemS (cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ))))
      (hmemS (cayleyBoundary (g₁ • ∞)))
      (hmemS (cayleyBoundary (g₂ • ((0 : ℝ) : OnePoint ℝ))))
      (hmemS (cayleyBoundary (g₂ • ∞))))
    have hsymm (u : Circle) : Circle.homeomorphSphere.symm ⟨(u : ℂ), hmemS u⟩ = u := by
      apply Circle.homeomorphSphere.injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext; simp
    rw [hsymm, hsymm, hsymm, hsymm] at heq
    have hcirc :
        Circle.Separates (cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ)))
          (cayleyBoundary (g₁ • ∞))
          (cayleyBoundary (g₂ • ((0 : ℝ) : OnePoint ℝ)))
          (cayleyBoundary (g₂ • ∞)) ↔
        TauCeti.CurveSeparates (Set.univ : Set (OnePoint ℝ))
          (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₁ • ∞)
          (g₂ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ∞) := by
      have h1 := TauCeti.curveSeparates_univ_circle_iff
        (cayleyBoundary (g₁ • ((0 : ℝ) : OnePoint ℝ))) (cayleyBoundary (g₁ • ∞))
        (cayleyBoundary (g₂ • ((0 : ℝ) : OnePoint ℝ))) (cayleyBoundary (g₂ • ∞))
      rw [← h1]
      have h2 := TauCeti.curveSeparates_image_homeomorph_iff cayleyBoundary (C := Set.univ)
        (a := g₁ • ((0 : ℝ) : OnePoint ℝ)) (b := g₁ • ∞)
        (c := g₂ • ((0 : ℝ) : OnePoint ℝ)) (d := g₂ • ∞)
      rwa [Set.image_univ, cayleyBoundary.surjective.range_eq] at h2
    exact heq.trans hcirc
  -- Apply the homeomorphism `Homeomorph.smul g₁⁻¹` on `OnePoint ℝ` to normalize `g₁` to `1`.
  let φ : OnePoint ℝ ≃ₜ OnePoint ℝ :=
    { toFun := fun ξ ↦ g₁⁻¹ • ξ
      invFun := fun ξ ↦ g₁ • ξ
      left_inv := fun ξ ↦ smul_inv_smul g₁ ξ
      right_inv := fun ξ ↦ inv_smul_smul g₁ ξ
      continuous_toFun := continuous_psl_smul_onePoint g₁⁻¹
      continuous_invFun := continuous_psl_smul_onePoint g₁ }
  have hstep2 :
      TauCeti.CurveSeparates (Set.univ : Set (OnePoint ℝ))
          (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₁ • ∞)
          (g₂ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ∞) ↔
      TauCeti.CurveSeparates (Set.univ : Set (OnePoint ℝ))
          ((0 : ℝ) : OnePoint ℝ) ∞
          ((g₁⁻¹ * g₂) • ((0 : ℝ) : OnePoint ℝ)) ((g₁⁻¹ * g₂) • ∞) := by
    have h := (TauCeti.curveSeparates_image_homeomorph_iff φ (C := Set.univ)
      (a := g₁ • ((0 : ℝ) : OnePoint ℝ)) (b := g₁ • ∞)
      (c := g₂ • ((0 : ℝ) : OnePoint ℝ)) (d := g₂ • ∞)).symm
    rw [Set.image_univ, φ.surjective.range_eq] at h
    simpa only [φ, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, inv_smul_smul, mul_smul] using h
  rw [hstep1, hstep2, ← areUltraparallel_mul_left g₁⁻¹, inv_mul_cancel]
  set h := g₁⁻¹ * g₂
  have h0_mem : h • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) ∧
      h • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := by
    have hd := Set.disjoint_left.1 hdisj
    refine ⟨fun heq ↦ hd (mem_insert _ _) ?_, fun heq ↦ hd (mem_insert_of_mem _ rfl) ?_⟩
    · rw [show g₁ • ((0 : ℝ) : OnePoint ℝ) = g₂ • ((0 : ℝ) : OnePoint ℝ) from by
        have := congrArg (g₁ • ·) heq; simpa [h, mul_smul] using this.symm]
      exact mem_insert _ _
    · rw [show g₁ • (∞ : OnePoint ℝ) = g₂ • ((0 : ℝ) : OnePoint ℝ) from by
        have := congrArg (g₁ • ·) heq; simpa [h, mul_smul] using this.symm]
      exact mem_insert _ _
  have hi_mem : h • (∞ : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) ∧
      h • (∞ : OnePoint ℝ) ≠ ∞ := by
    have hd := Set.disjoint_left.1 hdisj
    refine ⟨fun heq ↦ hd (mem_insert _ _) ?_, fun heq ↦ hd (mem_insert_of_mem _ rfl) ?_⟩
    · rw [show g₁ • ((0 : ℝ) : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ) from by
        have := congrArg (g₁ • ·) heq; simpa [h, mul_smul] using this.symm]
      exact mem_insert_of_mem _ rfl
    · rw [show g₁ • (∞ : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ) from by
        have := congrArg (g₁ • ·) heq; simpa [h, mul_smul] using this.symm]
      exact mem_insert_of_mem _ rfl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, h • ((0 : ℝ) : OnePoint ℝ) = (x : OnePoint ℝ) := by
    cases h0 : h • ((0 : ℝ) : OnePoint ℝ) with
    | infty => exact absurd h0 h0_mem.2
    | coe x => exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, h • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) := by
    cases hi : h • (∞ : OnePoint ℝ) with
    | infty => exact absurd hi hi_mem.2
    | coe y => exact ⟨y, rfl⟩
  have hx0 : x ≠ 0 := fun h0 ↦ h0_mem.1 (hx.trans (congrArg _ h0))
  have hy0 : y ≠ 0 := fun h0 ↦ hi_mem.1 (hy.trans (congrArg _ h0))
  -- Identify `CurveSeparates univ 0 ∞ x y` with `x` and `y` having opposite signs!
  have hsep_iff :
      TauCeti.CurveSeparates (Set.univ : Set (OnePoint ℝ))
          ((0 : ℝ) : OnePoint ℝ) ∞ (x : OnePoint ℝ) (y : OnePoint ℝ) ↔
      (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
    have hcomp_neg : IsConnected (((↑) : ℝ → OnePoint ℝ) '' Iio 0) :=
      isConnected_Iio.image _ OnePoint.continuous_coe.continuousOn
    have hcomp_pos : IsConnected (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) :=
      isConnected_Ioi.image _ OnePoint.continuous_coe.continuousOn
    have hsub_neg : (((↑) : ℝ → OnePoint ℝ) '' Iio 0) ⊆
        (Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞} := by
      rintro _ ⟨r, hr, rfl⟩
      simp [ne_of_lt hr]
    have hsub_pos : (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) ⊆
        (Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞} := by
      rintro _ ⟨r, hr, rfl⟩
      simp [ne_of_gt hr]
    have hopen_neg : IsOpen (((↑) : ℝ → OnePoint ℝ) '' Iio 0) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Iio
    have hopen_pos : IsOpen (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Ioi
    have hcover : (Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞} =
        (((↑) : ℝ → OnePoint ℝ) '' Iio 0) ∪ (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) := by
      ext ξ
      induction ξ using OnePoint.rec with
      | infty => simp
      | coe r =>
        simp only [Set.mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe,
          OnePoint.coe_ne_infty, or_false, true_and, mem_union, mem_image, mem_Iio, mem_Ioi,
          exists_eq_right]
        exact ne_iff_lt_or_gt
    have hdisj_np : Disjoint (((↑) : ℝ → OnePoint ℝ) '' Iio 0)
        (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', heq⟩
      have hrr' : r' = r := OnePoint.coe_injective heq
      have hr_lt : r < 0 := hr
      have hr'_gt : 0 < r' := hr'
      linarith
    have hcc_neg : ∀ r < (0 : ℝ),
        connectedComponentIn ((Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞})
          (r : OnePoint ℝ) = (((↑) : ℝ → OnePoint ℝ) '' Iio 0) := by
      intro r hr
      apply Subset.antisymm
      · have hcl : IsClosed (((↑) : ℝ → OnePoint ℝ) '' Iio 0 ∪ {((0 : ℝ) : OnePoint ℝ), ∞}) := by
          have : (((↑) : ℝ → OnePoint ℝ) '' Iio 0 ∪ {((0 : ℝ) : OnePoint ℝ), ∞})ᶜ =
              (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) := by
            ext ξ; induction ξ using OnePoint.rec with
            | infty => simp
            | coe a =>
              simp only [mem_compl_iff, mem_union, mem_image, mem_Iio, OnePoint.coe_eq_coe,
                exists_eq_right, mem_insert_iff, mem_singleton_iff, OnePoint.coe_ne_infty,
                or_false, not_or, not_lt, mem_Ioi]
              exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
          rw [← isOpen_compl_iff, this]; exact hopen_pos
        have hconn := isPreconnected_connectedComponentIn
          (F := (Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞}) (x := (r : OnePoint ℝ))
        have hsub : connectedComponentIn
            ((Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞}) (r : OnePoint ℝ) ⊆
            (((↑) : ℝ → OnePoint ℝ) '' Iio 0) ∪ (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) :=
          hcover ▸ connectedComponentIn_subset _ _
        rcases hconn.subset_left_of_subset_union hopen_neg hopen_pos hdisj_np hsub
            ⟨(r : OnePoint ℝ), mem_connectedComponentIn (hsub_neg ⟨r, hr, rfl⟩), ⟨r, hr, rfl⟩⟩ with
          h
        exact h
      · exact hcomp_neg.isPreconnected.subset_connectedComponentIn ⟨r, hr, rfl⟩ hsub_neg
    have hcc_pos : ∀ r : ℝ, 0 < r →
        connectedComponentIn ((Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞})
          (r : OnePoint ℝ) = (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) := by
      intro r hr
      apply Subset.antisymm
      · have hconn := isPreconnected_connectedComponentIn
          (F := (Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞}) (x := (r : OnePoint ℝ))
        have hsub : connectedComponentIn
            ((Set.univ : Set (OnePoint ℝ)) \ {((0 : ℝ) : OnePoint ℝ), ∞}) (r : OnePoint ℝ) ⊆
            (((↑) : ℝ → OnePoint ℝ) '' Ioi 0) ∪ (((↑) : ℝ → OnePoint ℝ) '' Iio 0) := by
          rw [union_comm, ← hcover]; exact connectedComponentIn_subset _ _
        exact hconn.subset_left_of_subset_union hopen_pos hopen_neg hdisj_np.symm hsub
          ⟨(r : OnePoint ℝ), mem_connectedComponentIn (hsub_pos ⟨r, hr, rfl⟩), ⟨r, hr, rfl⟩⟩
      · exact hcomp_pos.isPreconnected.subset_connectedComponentIn ⟨r, hr, rfl⟩ hsub_pos
    rw [TauCeti.curveSeparates_iff]
    constructor
    · rintro ⟨_, _, _, _, _, _, _, hccne⟩
      rcases lt_or_gt_of_ne hx0 with hxlt | hxgt <;> rcases lt_or_gt_of_ne hy0 with hylt | hygt
      · exfalso; exact hccne ((hcc_neg x hxlt).trans (hcc_neg y hylt).symm)
      · exact Or.inl ⟨hxlt, hygt⟩
      · exact Or.inr ⟨hxgt, hylt⟩
      · exfalso; exact hccne ((hcc_pos x hxgt).trans (hcc_pos y hygt).symm)
    · intro hsign
      refine ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _, OnePoint.coe_ne_infty 0,
        by simp [hx0], by simp [hy0], ?_⟩
      rcases hsign with ⟨hxlt, hygt⟩ | ⟨hxgt, hylt⟩
      · rw [hcc_neg x hxlt, hcc_pos y hygt]
        intro heq
        exact Set.disjoint_left.1 hdisj_np ⟨x, hxlt, rfl⟩ (heq ▸ ⟨x, hxlt, rfl⟩)
      · rw [hcc_pos x hxgt, hcc_neg y hylt]
        intro heq
        exact Set.disjoint_left.1 hdisj_np (heq ▸ ⟨x, hxgt, rfl⟩) ⟨x, hxgt, rfl⟩
  rw [hx, hy, hsep_iff, areUltraparallel_def, endpointsInLeft_def, endpointsInLeft_def,
    one_mul, hx, hy, mem_boundaryLeftHalfPlane_one_iff, mem_boundaryLeftHalfPlane_one_iff,
    mem_boundaryLeftHalfPlane_pslS_iff, mem_boundaryLeftHalfPlane_pslS_iff]
  simp only [OnePoint.coe_eq_coe, exists_eq_right']
  rcases lt_or_gt_of_ne hx0 with hxlt | hxgt <;> rcases lt_or_gt_of_ne hy0 with hylt | hygt <;>
    constructor <;> intro hh
  · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
  · exact Or.inl ⟨hxlt, hylt⟩
  · exfalso; rcases hh with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · exfalso; exact hh (Or.inl ⟨hxlt, hygt⟩)
  · exfalso; rcases hh with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · exfalso; exact hh (Or.inr ⟨hxgt, hylt⟩)
  · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
  · exact Or.inr ⟨hxgt, hygt⟩

/-- **Non-linking / ultraparallelism from disjoint equivariant curves**: if two hyperbolic elements
`g₁, g₂ ∈ PSL(2, ℝ)` have disjoint ideal fixed-point sets and admit disjoint continuous equivariant
curves in `ℍ`, then their geodesic axes are ultraparallel (`AreUltraparallel`). -/
theorem areUltraparallel_of_disjoint_equivariant_curves {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : IsHyperbolic g₁) (hg₂ : IsHyperbolic g₂)
    (hfp : Disjoint ({repellingFixedPoint hg₁, attractingFixedPoint hg₁} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₂, attractingFixedPoint hg₂})
    {c₁ c₂ : ℝ → ℍ} (hc₁_cont : Continuous c₁) (hc₁_eq : ∀ t : ℝ, c₁ (t + 1) = g₁ • c₁ t)
    (hc₂_cont : Continuous c₂) (hc₂_eq : ∀ t : ℝ, c₂ (t + 1) = g₂ • c₂ t)
    (hdisj : Disjoint (Set.range c₁) (Set.range c₂)) :
    AreUltraparallel (hyperbolicAxis hg₁) (hyperbolicAxis hg₂) := by
  rw [areUltraparallel_iff_not_curveSeparates _ _ (by simpa using hfp)]
  intro hsep
  rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, hyperbolicAxis_smul_zero,
    hyperbolicAxis_smul_infty] at hsep
  have hJC : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) := TauCeti.isJordanCurve_sphere 0 one_pos
  have hfill : TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    rw [TauCeti.filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]
  have hγ_sub : pathOfEquivariantCurve hg₁ hc₁_cont hc₁_eq '' Ioo 0 1 ⊆
      TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    rw [pathOfEquivariantCurve_image_Ioo, hfill]
    rintro _ ⟨z, -, rfl⟩
    exact mem_ball_zero_iff.2 (norm_discCoordinate_lt_one UpperHalfPlane.I z)
  have hδ_sub : pathOfEquivariantCurve hg₂ hc₂_cont hc₂_eq '' Ioo 0 1 ⊆
      TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
    rw [pathOfEquivariantCurve_image_Ioo, hfill]
    rintro _ ⟨z, -, rfl⟩
    exact mem_ball_zero_iff.2 (norm_discCoordinate_lt_one UpperHalfPlane.I z)
  obtain ⟨s, hs, t, ht, hst, -⟩ :=
    hJC.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep hγ_sub hδ_sub
  have hm1 : pathOfEquivariantCurve hg₁ hc₁_cont hc₁_eq s ∈
      discCoordinate UpperHalfPlane.I '' Set.range c₁ :=
    pathOfEquivariantCurve_image_Ioo hg₁ hc₁_cont hc₁_eq ▸ mem_image_of_mem _ hs
  have hm2 : pathOfEquivariantCurve hg₂ hc₂_cont hc₂_eq t ∈
      discCoordinate UpperHalfPlane.I '' Set.range c₂ :=
    pathOfEquivariantCurve_image_Ioo hg₂ hc₂_cont hc₂_eq ▸ mem_image_of_mem _ ht
  obtain ⟨z₁, hz₁, heq₁⟩ := hm1
  obtain ⟨z₂, hz₂, heq₂⟩ := hm2
  have hz : z₁ = z₂ := discCoordinate_injective UpperHalfPlane.I (heq₁.trans (hst.trans heq₂.symm))
  exact Set.disjoint_left.1 hdisj hz₁ (hz ▸ hz₂)

/-- Helper: given a path `α` in `ℍ` from `p` to `c t₀`, compose with the forward half of `c` in
`closedBall (0 : ℂ) 1` to obtain a continuous path from `discCoordinate I p` to
`cayleyBoundary (attractingFixedPoint hg)` staying inside `ball (0 : ℂ) 1` on `[0, 1)`. -/
private def rayPathFromPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t)
    {p : ℍ} {t₀ : ℝ} (α : Path p (c t₀)) :
    Path (discCoordinate UpperHalfPlane.I p)
      (cayleyBoundary (attractingFixedPoint hg) : ℂ) := by
  let q : Path (discCoordinate UpperHalfPlane.I (c t₀))
      (cayleyBoundary (attractingFixedPoint hg) : ℂ) :=
    { toFun := fun u ↦
        if u = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
        else discCoordinate UpperHalfPlane.I (c (t₀ + (u : ℝ) / (1 - (u : ℝ))))
      source' := by simp
      target' := by simp
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro u
        by_cases hu1 : u = 1
        · subst hu1
          have htop : Tendsto (fun v : unitInterval ↦ t₀ + (v : ℝ) / (1 - (v : ℝ)))
              (𝓝[≠] (1 : unitInterval)) atTop := by
            have hnum : Tendsto (fun v : unitInterval ↦ (v : ℝ))
                (𝓝[≠] (1 : unitInterval)) (𝓝 (1 : ℝ)) :=
              (continuous_subtypeVal.tendsto 1).mono_left nhdsWithin_le_nhds
            have hden : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
                (𝓝[≠] (1 : unitInterval)) (𝓝[>] (0 : ℝ)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, ?_⟩
              · have h1 : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
                    (𝓝 (1 : unitInterval)) (𝓝 (1 - 1)) :=
                  tendsto_const_nhds.sub (continuous_subtypeVal.tendsto 1)
                rw [sub_self] at h1
                exact h1.mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with v hv1
                exact sub_pos.2 (lt_of_le_of_ne (unitInterval.le_one v)
                  (fun h ↦ hv1 (Subtype.ext h)))
            have hdiv : Tendsto (fun v : unitInterval ↦ (v : ℝ) / (1 - (v : ℝ)))
                (𝓝[≠] (1 : unitInterval)) atTop :=
              (hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)).congr
                fun _ ↦ (div_eq_mul_inv _ _).symm
            exact tendsto_const_nhds.add_atTop hdiv
          have hlim := (tendsto_discCoordinate_I_equivariant_atTop hg hc_cont hc_eq).comp htop
          rw [continuousAt_iff_punctured_nhds]
          have h1eq : (if (1 : unitInterval) = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
              else discCoordinate UpperHalfPlane.I
                (c (t₀ + ((1 : unitInterval) : ℝ) / (1 - ((1 : unitInterval) : ℝ))))) =
              (cayleyBoundary (attractingFixedPoint hg) : ℂ) := by
            simp
          rw [h1eq]
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with v hv1
          simp [mem_compl_singleton_iff.1 hv1]
        · have hsub_ne : (1 : ℝ) - (u : ℝ) ≠ 0 := sub_ne_zero.2 fun h ↦ hu1 (Subtype.ext h.symm)
          have hcont_at : ContinuousAt
              (fun v : unitInterval ↦
                discCoordinate UpperHalfPlane.I (c (t₀ + (v : ℝ) / (1 - (v : ℝ))))) u :=
            (continuous_discCoordinate UpperHalfPlane.I).continuousAt.comp
              (hc_cont.continuousAt.comp (continuousAt_const.add
                (continuous_subtypeVal.continuousAt.div
                  (continuousAt_const.sub continuous_subtypeVal.continuousAt) hsub_ne)))
          refine hcont_at.congr ?_
          filter_upwards [isOpen_ne.mem_nhds hu1] with v hv1
          simp [hv1] }
  exact (α.map (continuous_discCoordinate UpperHalfPlane.I)).trans q

private theorem rayPathFromPoint_mem_of_lt_one {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t)
    {p : ℍ} {t₀ : ℝ} (α : Path p (c t₀)) {u : unitInterval} (hu : u < 1) :
    rayPathFromPoint hg hc_cont hc_eq α u ∈
      discCoordinate UpperHalfPlane.I '' (Set.range α ∪ Set.range c) := by
  dsimp only [rayPathFromPoint]
  rw [Path.trans_apply]
  split_ifs with hhalf
  · exact ⟨α _, Or.inl (mem_range_self _), rfl⟩
  · have hne1 : ∀ h : 2 * (u : ℝ) - 1 ∈ unitInterval,
        (⟨2 * (u : ℝ) - 1, h⟩ : unitInterval) ≠ 1 := by
      intro h heq
      have hval : 2 * (u : ℝ) - 1 = 1 := congrArg Subtype.val heq
      have hu' : (u : ℝ) < 1 := hu
      linarith
    simp only [Path.coe_mk_mk, hne1, ↓reduceIte]
    exact ⟨c _, Or.inr (mem_range_self _), rfl⟩

/-- **Non-separating triple criterion via a connected interior witness**: if three hyperbolic
elements `g₀, g₁, g₂` have pairwise disjoint fixed-point sets and pairwise disjoint continuous
equivariant curves `c₀, c₁, c₂ : ℝ → ℍ`, and there exist a point `p : ℍ` and paths
`α₀ : Path p (c₀ t₀)`, `α₁ : Path p (c₁ t₁)`, `α₂ : Path p (c₂ t₂)` whose images avoid the other
two curves (specifically `Disjoint (range α_i) (range c_j)` for all `i ≠ j`), then their axes form
a non-separating pairwise ultraparallel triple (`AreNonSeparatingTriple`). -/
theorem areNonSeparatingTriple_of_connected_witness {g₀ g₁ g₂ : PSL(2, ℝ)}
    (hg₀ : IsHyperbolic g₀) (hg₁ : IsHyperbolic g₁) (hg₂ : IsHyperbolic g₂)
    (hfp01 : Disjoint ({repellingFixedPoint hg₀, attractingFixedPoint hg₀} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₁, attractingFixedPoint hg₁})
    (hfp12 : Disjoint ({repellingFixedPoint hg₁, attractingFixedPoint hg₁} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₂, attractingFixedPoint hg₂})
    (hfp20 : Disjoint ({repellingFixedPoint hg₂, attractingFixedPoint hg₂} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₀, attractingFixedPoint hg₀})
    {c₀ c₁ c₂ : ℝ → ℍ}
    (hc₀_cont : Continuous c₀) (hc₀_eq : ∀ t : ℝ, c₀ (t + 1) = g₀ • c₀ t)
    (hc₁_cont : Continuous c₁) (hc₁_eq : ∀ t : ℝ, c₁ (t + 1) = g₁ • c₁ t)
    (hc₂_cont : Continuous c₂) (hc₂_eq : ∀ t : ℝ, c₂ (t + 1) = g₂ • c₂ t)
    (hdisj01 : Disjoint (Set.range c₀) (Set.range c₁))
    (hdisj12 : Disjoint (Set.range c₁) (Set.range c₂))
    (hdisj20 : Disjoint (Set.range c₂) (Set.range c₀))
    {p : ℍ} {t₀ t₁ t₂ : ℝ} (α₀ : Path p (c₀ t₀)) (α₁ : Path p (c₁ t₁)) (α₂ : Path p (c₂ t₂))
    (hα01 : Disjoint (Set.range α₀) (Set.range c₁))
    (hα02 : Disjoint (Set.range α₀) (Set.range c₂))
    (hα10 : Disjoint (Set.range α₁) (Set.range c₀))
    (hα12 : Disjoint (Set.range α₁) (Set.range c₂))
    (hα20 : Disjoint (Set.range α₂) (Set.range c₀))
    (hα21 : Disjoint (Set.range α₂) (Set.range c₁)) :
    AreNonSeparatingTriple (hyperbolicAxis hg₀) (hyperbolicAxis hg₁) (hyperbolicAxis hg₂) := by
  -- Helper: given an axis `a` and two other axes `b, d` ultraparallel to `a` whose attracting
  -- endpoints are connected by a curve disjoint from `c_a`, orient `a` so both `b` and `d` lie
  -- in its left half-plane.
  have horient : ∀ {ga gb gd : PSL(2, ℝ)} (hga : IsHyperbolic ga) (hgb : IsHyperbolic gb)
      (hgd : IsHyperbolic gd)
      (hfpab : Disjoint ({repellingFixedPoint hga, attractingFixedPoint hga} : Set (OnePoint ℝ))
        {repellingFixedPoint hgb, attractingFixedPoint hgb})
      (hfpad : Disjoint ({repellingFixedPoint hga, attractingFixedPoint hga} : Set (OnePoint ℝ))
        {repellingFixedPoint hgd, attractingFixedPoint hgd})
      {ca cb cd : ℝ → ℍ}
      (hca : Continuous ca) (hca_eq : ∀ t, ca (t + 1) = ga • ca t)
      (hcb : Continuous cb) (hcb_eq : ∀ t, cb (t + 1) = gb • cb t)
      (hcd : Continuous cd) (hcd_eq : ∀ t, cd (t + 1) = gd • cd t)
      (hdab : Disjoint (Set.range ca) (Set.range cb))
      (hdad : Disjoint (Set.range ca) (Set.range cd))
      {tb td : ℝ} (αb : Path p (cb tb)) (αd : Path p (cd td))
      (hαba : Disjoint (Set.range αb) (Set.range ca))
      (hαda : Disjoint (Set.range αd) (Set.range ca)),
      ∃ ha : PSL(2, ℝ),
        Set.range (geodesicLine ha) = Set.range (geodesicLine (hyperbolicAxis hga)) ∧
        EndpointsInLeft ha (hyperbolicAxis hgb) ∧
        EndpointsInLeft ha (hyperbolicAxis hgd) := by
    intro ga gb gd hga hgb hgd hfpab hfpad ca cb cd hca hca_eq hcb hcb_eq hcd hcd_eq
      hdab hdad tb td αb αd hαba hαda
    have hub := areUltraparallel_of_disjoint_equivariant_curves hga hgb hfpab
      hca hca_eq hcb hcb_eq hdab
    have hud := areUltraparallel_of_disjoint_equivariant_curves hga hgd hfpad
      hca hca_eq hcd hcd_eq hdad
    -- Show `{ga⁻, ga⁺}` does NOT separate `gb⁺` from `gd⁺` on `sphere 0 1`.
    have hnot_sep : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
        (cayleyBoundary (repellingFixedPoint hga) : ℂ)
        (cayleyBoundary (attractingFixedPoint hga) : ℂ)
        (cayleyBoundary (attractingFixedPoint hgb) : ℂ)
        (cayleyBoundary (attractingFixedPoint hgd) : ℂ) := by
      intro hsep
      have hJC : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) := TauCeti.isJordanCurve_sphere 0 one_pos
      have hfill : TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
        rw [TauCeti.filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]
      let γ := pathOfEquivariantCurve hga hca hca_eq
      let δ := (rayPathFromPoint hgb hcb hcb_eq αb).symm.trans
        (rayPathFromPoint hgd hcd hcd_eq αd)
      have hγ_sub : γ '' Ioo 0 1 ⊆
          TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
        rw [pathOfEquivariantCurve_image_Ioo, hfill]
        rintro _ ⟨z, -, rfl⟩; exact mem_ball_zero_iff.2 (norm_discCoordinate_lt_one _ z)
      have hδ_mem : ∀ u ∈ Ioo (0 : unitInterval) 1,
          δ u ∈ discCoordinate UpperHalfPlane.I ''
            (Set.range αb ∪ Set.range cb ∪ (Set.range αd ∪ Set.range cd)) := by
        intro u ⟨hu0, hu1⟩
        dsimp only [δ]
        rw [Path.trans_apply]
        split_ifs with hhalf
        · have hmemI : 2 * (u : ℝ) ∈ unitInterval :=
            ⟨by linarith [unitInterval.nonneg u], by linarith⟩
          have hlt : unitInterval.symm ⟨2 * (u : ℝ), hmemI⟩ < 1 := by
            change 1 - 2 * (u : ℝ) < 1
            have : (0 : ℝ) < u := hu0; linarith
          obtain ⟨z, hz, hze⟩ := rayPathFromPoint_mem_of_lt_one hgb hcb hcb_eq αb hlt
          exact ⟨z, Or.inl hz, hze⟩
        · have hmemI : 2 * (u : ℝ) - 1 ∈ unitInterval :=
            ⟨by linarith, by linarith [unitInterval.le_one u]⟩
          have hlt : (⟨2 * (u : ℝ) - 1, hmemI⟩ : unitInterval) < 1 := by
            change 2 * (u : ℝ) - 1 < 1
            have : (u : ℝ) < 1 := hu1; linarith
          obtain ⟨z, hz, hze⟩ := rayPathFromPoint_mem_of_lt_one hgd hcd hcd_eq αd hlt
          exact ⟨z, Or.inr hz, hze⟩
      have hδ_sub : δ '' Ioo 0 1 ⊆
          TauCeti.filledHull (sphere (0 : ℂ) 1) \ sphere (0 : ℂ) 1 := by
        rw [hfill]
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨z, -, hze⟩ := hδ_mem u hu
        rw [← hze]; exact mem_ball_zero_iff.2 (norm_discCoordinate_lt_one _ z)
      obtain ⟨s, hs, t, ht, hst, -⟩ :=
        hJC.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep hγ_sub hδ_sub
      have hm1 : γ s ∈ discCoordinate UpperHalfPlane.I '' Set.range ca :=
        pathOfEquivariantCurve_image_Ioo hga hca hca_eq ▸ mem_image_of_mem _ hs
      obtain ⟨z₁, hz₁, heq₁⟩ := hm1
      obtain ⟨z₂, hz₂, heq₂⟩ := hδ_mem t ht
      have hz : z₁ = z₂ :=
        discCoordinate_injective UpperHalfPlane.I (heq₁.trans (hst.trans heq₂.symm))
      rw [← hz] at hz₂
      rcases hz₂ with (h1 | h2) | (h3 | h4)
      · exact Set.disjoint_left.1 hαba h1 hz₁
      · exact Set.disjoint_left.1 hdab hz₁ h2
      · exact Set.disjoint_left.1 hαda h3 hz₁
      · exact Set.disjoint_left.1 hdad hz₁ h4
    -- Now `hub` puts `gb` in `Left (axis ga)` or `Left (axis ga * pslS)`, and similarly `hud`
    -- for `gd`. If they lay on opposite sides, `{ga⁻, ga⁺}` would separate `gb⁺` and `gd⁺`!
    rcases (areUltraparallel_def _ _).1 hub with hbL | hbR <;>
      rcases (areUltraparallel_def _ _).1 hud with hdL | hdR
    · exact ⟨hyperbolicAxis hga, rfl, hbL, hdL⟩
    · exfalso
      -- `gb⁺` is in `boundaryLeftHalfPlane (axis ga)` and `gd⁺` is in
      -- `boundaryLeftHalfPlane (axis ga * pslS)`: after normalizing by `(axis ga)⁻¹`, one is
      -- negative and one is positive, so `{ga⁻, ga⁺}` separates `gb⁺` and `gd⁺`!
      have hb_neg : ((hyperbolicAxis hga)⁻¹ • attractingFixedPoint hgb) ∈
          boundaryLeftHalfPlane (1 : PSL(2, ℝ)) := by
        have h2 := (endpointsInLeft_mul_left (hyperbolicAxis hga)⁻¹ _ _).2 hbL
        rw [inv_mul_cancel, endpointsInLeft_def] at h2
        simpa [mul_smul] using h2.2
      have hd_pos : ((hyperbolicAxis hga)⁻¹ • attractingFixedPoint hgd) ∈
          boundaryLeftHalfPlane pslS := by
        have h2 := (endpointsInLeft_mul_left (hyperbolicAxis hga)⁻¹ _ _).2 hdR
        rw [← mul_assoc, inv_mul_cancel, one_mul, endpointsInLeft_def] at h2
        simpa [mul_smul] using h2.2
      obtain ⟨xb, hxb_lt, hxb⟩ := (mem_boundaryLeftHalfPlane_one_iff _).1 hb_neg
      obtain ⟨xd, hxd_gt, hxd⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hd_pos
      have hne : xb ≠ xd := by linarith
      have haux : ¬ AreUltraparallel (hyperbolicAxis hga)
          (hyperbolicAxis hga * geodesicFromTo (Sum.inr (xb : OnePoint ℝ))
            (Sum.inr (xd : OnePoint ℝ))) := by
        rw [← areUltraparallel_mul_left (hyperbolicAxis hga)⁻¹, inv_mul_cancel, ← mul_assoc,
          inv_mul_cancel, one_mul, areUltraparallel_def, endpointsInLeft_def,
          endpointsInLeft_def, one_mul]
        have hgeo := isGeodesicFromTo_geodesicFromTo
          (show (Sum.inr (xb : OnePoint ℝ) : ℍ ⊕ OnePoint ℝ) ≠ Sum.inr (xd : OnePoint ℝ) from
            fun h ↦ hne (OnePoint.coe_injective (Sum.inr.inj h)))
        obtain ⟨hg0, hgi⟩ := isGeodesicFromTo_inr_inr.1 hgeo
        rw [hg0, hgi, mem_boundaryLeftHalfPlane_one_iff, mem_boundaryLeftHalfPlane_one_iff,
          mem_boundaryLeftHalfPlane_pslS_iff, mem_boundaryLeftHalfPlane_pslS_iff]
        rintro (⟨_, ⟨r, hr, heq⟩⟩ | ⟨⟨r, hr, heq⟩, _⟩)
        · linarith [OnePoint.coe_injective heq]
        · linarith [OnePoint.coe_injective heq]
      have hgeo := isGeodesicFromTo_geodesicFromTo
        (show (Sum.inr (xb : OnePoint ℝ) : ℍ ⊕ OnePoint ℝ) ≠ Sum.inr (xd : OnePoint ℝ) from
          fun h ↦ hne (OnePoint.coe_injective (Sum.inr.inj h)))
      obtain ⟨hg0, hgi⟩ := isGeodesicFromTo_inr_inr.1 hgeo
      set k := hyperbolicAxis hga *
        geodesicFromTo (Sum.inr (xb : OnePoint ℝ)) (Sum.inr (xd : OnePoint ℝ))
      have hk0 : k • ((0 : ℝ) : OnePoint ℝ) = attractingFixedPoint hgb := by
        dsimp [k]; rw [mul_smul, hg0, ← hxb, smul_inv_smul]
      have hki : k • (∞ : OnePoint ℝ) = attractingFixedPoint hgd := by
        dsimp [k]; rw [mul_smul, hgi, ← hxd, smul_inv_smul]
      have hdisj_k : Disjoint ({hyperbolicAxis hga • ((0 : ℝ) : OnePoint ℝ),
          hyperbolicAxis hga • ∞} : Set (OnePoint ℝ))
          {k • ((0 : ℝ) : OnePoint ℝ), k • ∞} := by
        rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, hk0, hki, Set.disjoint_left]
        intro ξ hξ1 hξ2
        rcases mem_insert_iff.1 hξ2 with rfl | rfl
        · exact Set.disjoint_left.1 hfpab hξ1 (mem_insert_of_mem _ rfl)
        · exact Set.disjoint_left.1 hfpad hξ1 (mem_insert_of_mem _ rfl)
      have hsep_k := (not_iff_not.2 (areUltraparallel_iff_not_curveSeparates _ _ hdisj_k)).1 haux
      rw [not_not, hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, hk0, hki] at hsep_k
      exact hnot_sep hsep_k
    · exfalso
      have hb_pos : ((hyperbolicAxis hga)⁻¹ • attractingFixedPoint hgb) ∈
          boundaryLeftHalfPlane pslS := by
        have h2 := (endpointsInLeft_mul_left (hyperbolicAxis hga)⁻¹ _ _).2 hbR
        rw [← mul_assoc, inv_mul_cancel, one_mul, endpointsInLeft_def] at h2
        simpa [mul_smul] using h2.2
      have hd_neg : ((hyperbolicAxis hga)⁻¹ • attractingFixedPoint hgd) ∈
          boundaryLeftHalfPlane (1 : PSL(2, ℝ)) := by
        have h2 := (endpointsInLeft_mul_left (hyperbolicAxis hga)⁻¹ _ _).2 hdL
        rw [inv_mul_cancel, endpointsInLeft_def] at h2
        simpa [mul_smul] using h2.2
      obtain ⟨xb, hxb_gt, hxb⟩ := (mem_boundaryLeftHalfPlane_pslS_iff _).1 hb_pos
      obtain ⟨xd, hxd_lt, hxd⟩ := (mem_boundaryLeftHalfPlane_one_iff _).1 hd_neg
      have hne : xb ≠ xd := by linarith
      have hgeo := isGeodesicFromTo_geodesicFromTo
        (show (Sum.inr (xb : OnePoint ℝ) : ℍ ⊕ OnePoint ℝ) ≠ Sum.inr (xd : OnePoint ℝ) from
          fun h ↦ hne (OnePoint.coe_injective (Sum.inr.inj h)))
      obtain ⟨hg0, hgi⟩ := isGeodesicFromTo_inr_inr.1 hgeo
      set k := hyperbolicAxis hga *
        geodesicFromTo (Sum.inr (xb : OnePoint ℝ)) (Sum.inr (xd : OnePoint ℝ))
      have hk0 : k • ((0 : ℝ) : OnePoint ℝ) = attractingFixedPoint hgb := by
        dsimp [k]; rw [mul_smul, hg0, ← hxb, smul_inv_smul]
      have hki : k • (∞ : OnePoint ℝ) = attractingFixedPoint hgd := by
        dsimp [k]; rw [mul_smul, hgi, ← hxd, smul_inv_smul]
      have haux : ¬ AreUltraparallel (hyperbolicAxis hga) k := by
        dsimp [k]; rw [← areUltraparallel_mul_left (hyperbolicAxis hga)⁻¹, inv_mul_cancel,
          ← mul_assoc, inv_mul_cancel, one_mul, areUltraparallel_def, endpointsInLeft_def,
          endpointsInLeft_def, one_mul, hg0, hgi, mem_boundaryLeftHalfPlane_one_iff,
          mem_boundaryLeftHalfPlane_one_iff, mem_boundaryLeftHalfPlane_pslS_iff,
          mem_boundaryLeftHalfPlane_pslS_iff]
        rintro (⟨⟨r, hr, heq⟩, _⟩ | ⟨_, ⟨r, hr, heq⟩⟩)
        · linarith [OnePoint.coe_injective heq]
        · linarith [OnePoint.coe_injective heq]
      have hdisj_k : Disjoint ({hyperbolicAxis hga • ((0 : ℝ) : OnePoint ℝ),
          hyperbolicAxis hga • ∞} : Set (OnePoint ℝ))
          {k • ((0 : ℝ) : OnePoint ℝ), k • ∞} := by
        rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, hk0, hki, Set.disjoint_left]
        intro ξ hξ1 hξ2
        rcases mem_insert_iff.1 hξ2 with rfl | rfl
        · exact Set.disjoint_left.1 hfpab hξ1 (mem_insert_of_mem _ rfl)
        · exact Set.disjoint_left.1 hfpad hξ1 (mem_insert_of_mem _ rfl)
      have hsep_k := (not_iff_not.2 (areUltraparallel_iff_not_curveSeparates _ _ hdisj_k)).1 haux
      rw [not_not, hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, hk0, hki] at hsep_k
      exact hnot_sep hsep_k
    · exact ⟨hyperbolicAxis hga * pslS, range_geodesicLine_mul_pslS _, hbR, hdR⟩
  obtain ⟨h₀, hr₀, h01, h02⟩ := horient hg₀ hg₁ hg₂ hfp01 hfp20.symm
    hc₀_cont hc₀_eq hc₁_cont hc₁_eq hc₂_cont hc₂_eq hdisj01 hdisj20.symm α₁ α₂ hα10 hα20
  obtain ⟨h₁, hr₁, h10, h12⟩ := horient hg₁ hg₀ hg₂ hfp01.symm hfp12
    hc₁_cont hc₁_eq hc₀_cont hc₀_eq hc₂_cont hc₂_eq hdisj01.symm hdisj12 α₀ α₂ hα01 hα21
  obtain ⟨h₂, hr₂, h20, h21⟩ := horient hg₂ hg₀ hg₁ hfp20 hfp12.symm
    hc₂_cont hc₂_eq hc₀_cont hc₀_eq hc₁_cont hc₁_eq hdisj20 hdisj12.symm α₀ α₁ hα02 hα12
  have hend (a b b' : PSL(2, ℝ)) (h : Set.range (geodesicLine b) = Set.range (geodesicLine b')) :
      EndpointsInLeft a b ↔ EndpointsInLeft a b' := by
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq h with
      ⟨s, rfl⟩ | ⟨s, rfl⟩
    · simp only [endpointsInLeft_def, mul_smul, dilation_smul_zero, dilation_smul_infty]
    · simp only [endpointsInLeft_def, mul_smul, dilation_smul_zero, dilation_smul_infty,
        pslS_smul_zero, pslS_smul_infty, and_comm]
  rw [areNonSeparatingTriple_def]
  refine ⟨h₀, h₁, h₂, hr₀, hr₁, hr₂, ?_⟩
  rw [areInwardTriple_def]
  exact ⟨(hend h₀ _ _ hr₁).2 h01, (hend h₀ _ _ hr₂).2 h02, (hend h₁ _ _ hr₀).2 h10,
    (hend h₁ _ _ hr₂).2 h12, (hend h₂ _ _ hr₀).2 h20, (hend h₂ _ _ hr₁).2 h21⟩

end EquivariantCurves

end TauCeti.UpperHalfPlane
