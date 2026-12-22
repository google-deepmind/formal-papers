/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CalculusOfVariations.SzulkinSlope
public import PaperLib.Optimization.VariationalAnalysis.GlobalSlope.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Global-Slope Ekeland Principle, Graphical Density, and Convex Subdifferential Duality

On complete metric spaces and real normed spaces, the global descending slope
`VariationalAnalysis.globalDescendingSlope` supports a global-slope formulation of Ekeland's
variational principle, graphical approximation by points of finite global slope, and—for
extended-real convex functions—exact equality with both the local metric descending slope
`TauCeti.descendingSlope` and the minimal dual norm of subgradients
`TauCeti.subdifferential (topDualPairing ℝ E).flip`.

## Main declarations

* `VariationalAnalysis.exists_globalDescendingSlope_le_and_add_mul_dist_le`: global-slope Ekeland
  variational principle on complete metric spaces.
* `VariationalAnalysis.exists_tendsto_and_globalDescendingSlope_ne_top`: graphical density of points
  with finite global descending slope.
* `VariationalAnalysis.descendingSlope_eq_globalDescendingSlope_of_convex`: equality
  `descendingSlope f x = globalDescendingSlope f x` for extended-real convex functionals.
* `VariationalAnalysis.globalDescendingSlope_eq_szulkinSlope_zero`: equality with the
  zero-smooth-part Szulkin slope `szulkinSlope (fun _ ↦ 0) f x`.
* `VariationalAnalysis.globalDescendingSlope_eq_iInf_subdifferential`: subdifferential dual formula
  `globalDescendingSlope f x = ⨅ ξ ∈ ∂f(x), ENNReal.ofReal ‖ξ‖`.
* `VariationalAnalysis.globalDescendingSlope_le_of_mem_subdifferential` and
  `VariationalAnalysis.globalDescendingSlope_ne_top_iff_nonempty_subdifferential`: finite global
  slope characterization of subdifferentiability.
* `VariationalAnalysis.globalDescendingSlope_norm_zero`,
  `VariationalAnalysis.globalDescendingSlope_norm_of_ne_zero`,
  `VariationalAnalysis.globalDescendingSlope_abs_one`,
  `VariationalAnalysis.exists_norm_globalDescendingSlope_eq_one`,
  `VariationalAnalysis.descendingSlope_cos_zero`,
  `VariationalAnalysis.globalDescendingSlope_cos_zero_bounds`,
  `VariationalAnalysis.descendingSlope_cos_zero_lt_globalDescendingSlope`: norm examples and a
  non-convex example separating local and global descending slopes.

## References

* Milen Ivanov, Nadia Zlateva, *Slopes and Moreau-Rockafellar Theorem*, arXiv:2309.03505 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

namespace VariationalAnalysis

/-! ### Global-slope Ekeland principle and graphical density -/

section MetricVariational

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Global-slope Ekeland variational principle.** On a complete metric space `X`, given a proper,
lower semicontinuous, bounded-below energy `f : X → EReal`, a point `x₀` with `f x₀ ≠ ⊤`, and
`lam > 0`, there exists `x : X` such that `f x ≠ ⊤`,
`globalDescendingSlope f x ≤ ENNReal.ofReal lam`, and
`f x + ((lam * dist x₀ x : ℝ) : EReal) ≤ f x₀`. -/
theorem exists_globalDescendingSlope_le_and_add_mul_dist_le {f : X → EReal}
    (hf_prop : IsProper f) (hlsc : LowerSemicontinuous f)
    (hbdd : ∃ m : ℝ, ∀ z : X, (m : EReal) ≤ f z) {x₀ : X} (hx₀ : f x₀ ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ x : X, f x ≠ ⊤ ∧ globalDescendingSlope f x ≤ ENNReal.ofReal lam ∧
      f x + ((lam * dist x₀ x : ℝ) : EReal) ≤ f x₀ := by
  obtain ⟨m, hm⟩ := hbdd
  set S : Set X := {z : X | f z ≤ f x₀}
  have hS_closed : IsClosed S := hlsc.isClosed_preimage (f x₀)
  have hS_comp : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  let φ : S → ℝ := fun z ↦ (f z.val).toReal
  have hφ_coe (z : S) : (φ z : EReal) = f z.val :=
    EReal.coe_toReal (ne_top_of_le_ne_top hx₀ z.property) (hf_prop.ne_bot z.val)
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro b
    have heq : φ ⁻¹' Iic b = Subtype.val ⁻¹' {y : X | f y ≤ (b : EReal)} := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, ← EReal.coe_le_coe_iff, hφ_coe z]
    rw [heq]
    exact (hlsc.isClosed_preimage (b : EReal)).preimage continuous_subtypeVal
  have hφ_bdd : BddBelow (range φ) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [← EReal.coe_le_coe_iff, hφ_coe z]
    exact hm z.val
  let x₀' : S := ⟨x₀, show f x₀ ≤ f x₀ from le_rfl⟩
  obtain ⟨x', hx'_le, hx'_lt⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hlam x₀'
  have hx_top : f x'.val ≠ ⊤ := ne_top_of_le_ne_top hx₀ x'.property
  refine ⟨x'.val, hx_top, (globalDescendingSlope_le_ofReal_iff hlam.le).2 fun y ↦ ?_, ?_⟩
  · by_cases hyS : y ∈ S
    · by_cases hyx : y = x'.val
      · simp [hyx]
      · have hne : (⟨y, hyS⟩ : S) ≠ x' := fun h ↦ hyx (congrArg Subtype.val h)
        have hstrict := hx'_lt ⟨y, hyS⟩ hne
        change (f x'.val).toReal < (f y).toReal + lam * dist y x'.val at hstrict
        rw [← hφ_coe x', ← hφ_coe ⟨y, hyS⟩, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hstrict.le
    · have hgt : f x₀ < f y := lt_of_not_ge hyS
      have hle_y : f x'.val ≤ f y := x'.property.trans hgt.le
      exact hle_y.trans (le_add_of_nonneg_right
        (EReal.coe_nonneg.2 (mul_nonneg hlam.le dist_nonneg)))
  · change (f x'.val).toReal + lam * dist x'.val x₀ ≤ (f x₀).toReal at hx'_le
    rw [← hφ_coe x', ← hφ_coe x₀', ← EReal.coe_add, EReal.coe_le_coe_iff, dist_comm x₀ x'.val]
    exact hx'_le

/-- **Graphical density of points with finite global descending slope.** On a complete metric space
`X`, every point `x` in the effective domain of a proper, lower semicontinuous, bounded-below
energy `f : X → EReal` is the limit of a sequence `u : ℕ → X` with `f (u n) ≠ ⊤`,
`globalDescendingSlope f (u n) ≠ ⊤`, and `(f (u n)).toReal → (f x).toReal`. -/
theorem exists_tendsto_and_globalDescendingSlope_ne_top {f : X → EReal}
    (hf_prop : IsProper f) (hlsc : LowerSemicontinuous f)
    (hbdd : ∃ m : ℝ, ∀ z : X, (m : EReal) ≤ f z) {x : X} (hx : f x ≠ ⊤) :
    ∃ u : ℕ → X, (∀ n : ℕ, f (u n) ≠ ⊤ ∧ globalDescendingSlope f (u n) ≠ ⊤) ∧
      Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 (f x).toReal) := by
  obtain ⟨m, hm⟩ := hbdd
  have hm_le : m ≤ (f x).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx (hf_prop.ne_bot x)]
    exact hm x
  set C : ℝ := (f x).toReal - m + 1
  have hC : 0 < C := by linarith
  have hstep (n : ℕ) : ∃ y : X, f y ≠ ⊤ ∧ globalDescendingSlope f y ≠ ⊤ ∧
      f y ≤ f x ∧ dist x y ≤ 1 / ((n : ℝ) + 1) := by
    have hlam : 0 < ((n : ℝ) + 1) * C := by positivity
    obtain ⟨y, hy_top, hy_sl, hy_le⟩ :=
      exists_globalDescendingSlope_le_and_add_mul_dist_le hf_prop hlsc ⟨m, hm⟩ hx hlam
    have hy_sl_top : globalDescendingSlope f y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy_sl
    have hy_real : (f y).toReal + ((n : ℝ) + 1) * C * dist x y ≤ (f x).toReal := by
      rwa [← EReal.coe_toReal hy_top (hf_prop.ne_bot y), ← EReal.coe_toReal hx (hf_prop.ne_bot x),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_le
    have hm_y : m ≤ (f y).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_top (hf_prop.ne_bot y)]
      exact hm y
    have hy_f_le : f y ≤ f x := by
      rw [← EReal.coe_toReal hy_top (hf_prop.ne_bot y), ← EReal.coe_toReal hx (hf_prop.ne_bot x),
        EReal.coe_le_coe_iff]
      nlinarith [dist_nonneg (x := x) (y := y)]
    have hdist : dist x y ≤ 1 / ((n : ℝ) + 1) := by
      have hmul_le : ((n : ℝ) + 1) * C * dist x y ≤ C := by linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact le_of_mul_le_mul_right (by linarith) hC
    exact ⟨y, hy_top, hy_sl_top, hy_f_le, hdist⟩
  choose u hu_top hu_sl hu_le hu_dist using hstep
  have hu_tend : Tendsto u atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_)
    · rw [dist_comm]; exact hu_dist n
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨u, fun n ↦ ⟨hu_top n, hu_sl n⟩, hu_tend, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : (((f x).toReal - ε : ℝ) : EReal) < f x := by
    conv_rhs => rw [← EReal.coe_toReal hx (hf_prop.ne_bot x)]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hev : ∀ᶠ n in atTop, (((f x).toReal - ε : ℝ) : EReal) < f (u n) :=
    hu_tend.eventually ((hlsc.isOpen_preimage _).mem_nhds hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : (f x).toReal - ε < (f (u n)).toReal := by
    have hlt_n := hN n hn
    rwa [← EReal.coe_toReal (hu_top n) (hf_prop.ne_bot (u n)), EReal.coe_lt_coe_iff] at hlt_n
  have h2 : (f (u n)).toReal ≤ (f x).toReal :=
    EReal.toReal_le_toReal (hu_le n) (hf_prop.ne_bot (u n)) hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end MetricVariational

/-! ### Convex slope equality and subdifferential duality -/

section ConvexDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convex slope equality.** For an extended-real function `f : E → EReal` with convex real
epigraph and `∀ v, f v ≠ ⊥`, at any point `x` with `f x ≠ ⊤`, the local descending slope and
global descending slope coincide: `descendingSlope f x = globalDescendingSlope f x`. -/
theorem descendingSlope_eq_globalDescendingSlope_of_convex {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ v : E, f v ≠ ⊥)
    {x : E} (hx : f x ≠ ⊤) :
    descendingSlope f x = globalDescendingSlope f x := by
  refine le_antisymm (descendingSlope_le_globalDescendingSlope f x) ?_
  rw [globalDescendingSlope_apply]
  refine iSup₂_le fun y hyx ↦ ?_
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.sub_top, EReal.toENNReal_bot, ENNReal.zero_div]
    exact zero_le
  rcases le_or_gt (f x) (f y) with hxy | hyx_lt
  · rw [EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 hxy), ENNReal.zero_div]
    exact zero_le
  let g : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg_zero : g 0 = x := by simp [g]
  have hg_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hg_cont.tendsto' 0 x hg_zero).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) htx
    have hsub : g t - x = t • (y - x) := by
      dsimp [g]; rw [sub_smul, one_smul]; module
    have h0 : t • (y - x) = 0 := by rw [← hsub, htx, sub_self]
    exact (smul_ne_zero ht.ne' (sub_ne_zero.2 hyx)) h0
  refine le_descendingSlope_of_tendsto (f := fun _ ↦ (f x - f y).toENNReal / edist x y)
    hg_tend tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hepi := le_coe_of_convex_epigraph hconv hx hy_top (sub_nonneg.2 ht.2.le) ht.1.le
    (sub_add_cancel 1 t)
  change f (g t) ≤ (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) at hepi
  have hnum : ENNReal.ofReal t * (f x - f y).toENNReal ≤ (f x - f (g t)).toENNReal := by
    have hsub_le : ((t * ((f x).toReal - (f y).toReal) : ℝ) : EReal) ≤ f x - f (g t) := by
      have hfx : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx (hbot x)).symm
      calc ((t * ((f x).toReal - (f y).toReal) : ℝ) : EReal)
          = ((f x).toReal : EReal) -
              (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) := by
            rw [← EReal.coe_sub]; congr 1; ring
        _ ≤ f x - f (g t) := by rw [hfx]; exact EReal.sub_le_sub le_rfl hepi
    have hto := EReal.toENNReal_le_toENNReal hsub_le
    rw [EReal.real_coe_toENNReal, ENNReal.ofReal_mul ht.1.le] at hto
    have hxy_sub : (f x - f y).toENNReal = ENNReal.ofReal ((f x).toReal - (f y).toReal) := by
      conv_lhs =>
        rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_sub,
          EReal.real_coe_toENNReal]
    rwa [hxy_sub]
  have hden : edist x (g t) = ENNReal.ofReal t * edist x y := by
    have hsub : x - g t = t • (x - y) := by
      dsimp [g]; rw [sub_smul, one_smul]; module
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hsub, norm_smul,
      Real.norm_of_nonneg ht.1.le, ENNReal.ofReal_mul ht.1.le]
  calc (f x - f y).toENNReal / edist x y
      = (ENNReal.ofReal t * (f x - f y).toENNReal) / (ENNReal.ofReal t * edist x y) := by
        rw [ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 ht.1).ne' ENNReal.ofReal_ne_top]
    _ ≤ (f x - f (g t)).toENNReal / (ENNReal.ofReal t * edist x y) :=
        ENNReal.div_le_div_right hnum _
    _ = (f x - f (g t)).toENNReal / edist x (g t) := by rw [hden]

/-- **Convex global slope = zero-smooth Szulkin slope.** For `f : E → EReal` with convex real
epigraph and `∀ v, f v ≠ ⊥`, at any `x` with `f x ≠ ⊤`,
`globalDescendingSlope f x = szulkinSlope (fun _ : E ↦ (0 : ℝ)) f x`. -/
theorem globalDescendingSlope_eq_szulkinSlope_zero {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ v : E, f v ≠ ⊥)
    {x : E} (hx : f x ≠ ⊤) :
    globalDescendingSlope f x = szulkinSlope (fun _ : E ↦ (0 : ℝ)) f x := by
  rw [globalDescendingSlope_apply,
    szulkinSlope_eq_iSup (φ := fun _ : E ↦ (0 : ℝ)) (ψ := f) hconv hbot hx]
  refine iSup_congr fun v ↦ iSup_congr fun _ ↦ ?_
  have hvar : -szulkinVariation (fun _ : E ↦ (0 : ℝ)) f x v = f x - f v := by
    rcases eq_or_ne (f v) ⊤ with hv_top | hv_top
    · rw [szulkinVariation_eq_top_of_right (hbot x) hv_top, hv_top, EReal.sub_top, EReal.neg_top]
    · rw [szulkinVariation_of_ne_top hx (hbot x) hv_top (hbot v), fderiv_const_apply,
        zero_apply, zero_add, ← EReal.coe_neg]
      conv_rhs =>
        rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hv_top (hbot v), ← EReal.coe_sub]
      congr 1; ring
  have hed : ENNReal.ofReal ‖v - x‖ = edist x v := by
    rw [edist_dist, dist_eq_norm, norm_sub_rev]
  rw [hvar, hed]

/-- **Convex global slope dual formula.** For `f : E → EReal` with convex real epigraph and
`∀ v, f v ≠ ⊥`, at any `x` with `f x ≠ ⊤`, `globalDescendingSlope f x` equals
`⨅ ξ ∈ subdifferential (topDualPairing ℝ E).flip f x, ENNReal.ofReal ‖ξ‖`. -/
theorem globalDescendingSlope_eq_iInf_subdifferential {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ v : E, f v ≠ ⊥)
    {x : E} (hx : f x ≠ ⊤) :
    globalDescendingSlope f x =
      ⨅ ξ ∈ subdifferential (topDualPairing ℝ E).flip f x, ENNReal.ofReal ‖ξ‖ := by
  rw [globalDescendingSlope_eq_szulkinSlope_zero hconv hbot hx, szulkinSlope_def,
    fderiv_const_apply]
  simp only [zero_add]

/-- Any continuous linear subgradient `ξ ∈ ∂f(x)` bounds the global descending slope from above
by `ENNReal.ofReal ‖ξ‖` (without requiring convexity of `f`). -/
theorem globalDescendingSlope_le_of_mem_subdifferential {f : E → EReal} {x : E}
    {ξ : StrongDual ℝ E} (hξ : ξ ∈ subdifferential (topDualPairing ℝ E).flip f x) :
    globalDescendingSlope f x ≤ ENNReal.ofReal ‖ξ‖ := by
  refine (globalDescendingSlope_le_ofReal_iff (norm_nonneg ξ)).2 fun y ↦ ?_
  have hsub := add_le_of_mem_subdifferential (topDualPairing ℝ E).flip hξ y
  rw [LinearMap.flip_apply, topDualPairing_apply] at hsub
  have hle : -(ξ (y - x)) ≤ ‖ξ‖ * dist y x := by
    rw [dist_eq_norm, ← map_neg]
    exact (Real.le_norm_self _).trans ((ξ.le_opNorm _).trans_eq (by rw [norm_neg]))
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_coe]; exact le_top
  · have hx_bot := ne_bot_of_mem_subdifferential (topDualPairing ℝ E).flip hξ
    have hx_top := ne_top_of_mem_subdifferential (topDualPairing ℝ E).flip hξ
    have hy_bot := apply_ne_bot_of_mem_subdifferential (topDualPairing ℝ E).flip hξ y
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub ⊢
    linarith

/-- **Subdifferentiability iff finite global slope.** For `f : E → EReal` with convex real epigraph
and `∀ v, f v ≠ ⊥`, at any `x` with `f x ≠ ⊤`, `globalDescendingSlope f x ≠ ⊤` if and only if
`subdifferential (topDualPairing ℝ E).flip f x` is nonempty. -/
theorem globalDescendingSlope_ne_top_iff_nonempty_subdifferential {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ v : E, f v ≠ ⊥)
    {x : E} (hx : f x ≠ ⊤) :
    globalDescendingSlope f x ≠ ⊤ ↔
      (subdifferential (topDualPairing ℝ E).flip f x).Nonempty := by
  constructor
  · intro hne
    by_contra hmt
    rw [not_nonempty_iff_eq_empty] at hmt
    have htop : globalDescendingSlope f x = ⊤ := by
      rw [globalDescendingSlope_eq_szulkinSlope_zero hconv hbot hx]
      exact szulkinSlope_eq_top_of_subdifferential_eq_empty hmt
    exact hne htop
  · rintro ⟨ξ, hξ⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (globalDescendingSlope_le_of_mem_subdifferential hξ)

end ConvexDuality

/-! ### Examples: norms and non-convex separation -/

section Examples

/-- On any normed additive commutative group `E`, the norm functional `y ↦ (‖y‖ : EReal)` has
global descending slope `0` at `0`. -/
@[simp]
theorem globalDescendingSlope_norm_zero (E : Type*) [NormedAddCommGroup E] :
    globalDescendingSlope (fun y : E ↦ (‖y‖ : EReal)) 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine globalDescendingSlope_le_of_forall_le fun y _ ↦ ?_
  simp [norm_zero]

/-- On any normed additive commutative group `E`, the norm functional `y ↦ (‖y‖ : EReal)` has
global descending slope `1` at every nonzero point `x ≠ 0`. -/
theorem globalDescendingSlope_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    {x : E} (hx : x ≠ 0) :
    globalDescendingSlope (fun y : E ↦ (‖y‖ : EReal)) x = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_one]
    refine (globalDescendingSlope_le_ofReal_iff zero_le_one).2 fun y ↦ ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, one_mul, dist_eq_norm, norm_sub_rev]
    linarith [norm_sub_norm_le x y]
  · have h0x : (0 : E) ≠ x := hx.symm
    have hdiv := div_edist_le_globalDescendingSlope (φ := fun y : E ↦ (‖y‖ : EReal)) h0x
    have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_zero, ← EReal.coe_sub ‖x‖ 0, sub_zero, EReal.real_coe_toENNReal, edist_dist,
      dist_zero_right, ENNReal.div_self (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
      at hdiv
    exact hdiv

/-- On `ℝ`, the absolute-value functional `y ↦ (|y| : EReal)` has global descending slope `1` at
`1`. -/
theorem globalDescendingSlope_abs_one :
    globalDescendingSlope (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 1 = 1 := by
  have h := globalDescendingSlope_norm_of_ne_zero (x := (1 : ℝ)) one_ne_zero
  simp only [Real.norm_eq_abs] at h
  exact h

/-- On any nontrivial real normed space `E`, there exists `x ≠ 0` at which the local and global
descending slopes of `y ↦ (‖y‖ : EReal)` both equal `1`. -/
theorem exists_norm_globalDescendingSlope_eq_one (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ x : E, x ≠ 0 ∧
      descendingSlope (fun y : E ↦ (‖y‖ : EReal)) x = 1 ∧
      globalDescendingSlope (fun y : E ↦ (‖y‖ : EReal)) x = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hconv : Convex ℝ {p : E × ℝ | (‖p.1‖ : EReal) ≤ p.2} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 (convexOn_univ_norm : ConvexOn ℝ univ norm)
  have heq := descendingSlope_eq_globalDescendingSlope_of_convex hconv
    (fun v ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top ‖x‖)
  have h1 := globalDescendingSlope_norm_of_ne_zero hx
  exact ⟨x, hx, heq.trans h1, h1⟩

/-- The smooth bounded non-convex cosine potential `x ↦ (Real.cos x : EReal)` on `ℝ` has
local descending slope `0` at `0`. -/
theorem descendingSlope_cos_zero :
    descendingSlope (fun x : ℝ ↦ (Real.cos x : EReal)) 0 = 0 := by
  have hd : HasDerivAt Real.cos 0 0 := by
    simpa [Real.sin_zero] using Real.hasDerivAt_cos 0
  simpa using hd.descendingSlope_eq

/-- At `0`, the cosine potential `x ↦ (Real.cos x : EReal)` has global descending slope bounded
between `ENNReal.ofReal (2 / Real.pi)` and `1`. -/
theorem globalDescendingSlope_cos_zero_bounds :
    ENNReal.ofReal (2 / Real.pi) ≤
        globalDescendingSlope (fun x : ℝ ↦ (Real.cos x : EReal)) 0 ∧
      globalDescendingSlope (fun x : ℝ ↦ (Real.cos x : EReal)) 0 ≤ 1 := by
  constructor
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv := div_edist_le_globalDescendingSlope
      (φ := fun x : ℝ ↦ (Real.cos x : EReal)) (x := 0) hpi
    rw [Real.cos_zero, Real.cos_pi, ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
      Real.dist_eq, zero_sub, abs_neg, abs_of_pos Real.pi_pos,
      ← ENNReal.ofReal_div_of_pos Real.pi_pos] at hdiv
    simpa [sub_neg_eq_add, one_add_one_eq_two] using hdiv
  · rw [← ENNReal.ofReal_one]
    refine (globalDescendingSlope_le_ofReal_iff zero_le_one).2 fun y ↦ ?_
    rw [Real.cos_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, one_mul, dist_zero_right,
      Real.norm_eq_abs]
    have hcos : 1 - Real.cos y ≤ |y| := by
      have hlip := Real.abs_cos_sub_cos_le 0 y
      rw [Real.cos_zero, zero_sub, abs_neg] at hlip
      exact (le_abs_self _).trans hlip
    linarith

/-- Strict separation for a non-convex function: `descendingSlope < globalDescendingSlope` at `0`
for `x ↦ (Real.cos x : EReal)`. -/
theorem descendingSlope_cos_zero_lt_globalDescendingSlope :
    descendingSlope (fun x : ℝ ↦ (Real.cos x : EReal)) 0 <
      globalDescendingSlope (fun x : ℝ ↦ (Real.cos x : EReal)) 0 := by
  rw [descendingSlope_cos_zero]
  exact (ENNReal.ofReal_pos.2 (div_pos two_pos Real.pi_pos)).trans_le
    globalDescendingSlope_cos_zero_bounds.1

end Examples

end VariationalAnalysis

end

end
