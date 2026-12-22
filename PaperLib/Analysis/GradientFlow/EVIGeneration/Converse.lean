/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.EVIGeneration.CauchyComparison
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup

import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Daneri–Savaré Converse and Hilbert Indicator / Double-Well Witnesses

This module proves the Daneri–Savaré converse recovering `λ`-convexity along geodesic segments from
existence of `EVI_λ` trajectories on interior points, together with non-degenerate Hilbert-space
indicator and one-dimensional double-well energy witnesses separating `λ`-geodesic convexity and
`EVI_λ` generation regimes.

## Main declarations

* `TauCeti.convexAlong_of_mem_eviDomain`, `TauCeti.convexAlongGeodesics_of_mem_eviDomain`,
  `TauCeti.geodesicallyConvex_of_mem_eviDomain`,
  `TauCeti.convexAlongGeodesics_of_eviDomain_eq_univ`, and
  `TauCeti.geodesicallyConvex_of_eviDomain_eq_univ`: Daneri–Savaré converse theorems recovering
  geodesic `λ`-convexity from `EVI_λ` generation.
* `TauCeti.eviFlow_ite_zero_of_mem`, `TauCeti.geodesicallyConvex_zero_of_convex_epigraph`,
  `TauCeti.hasUniformPenalizedResolvent_zero_of_convex_epigraph`,
  `TauCeti.eviDomain_zero_eq_closure_of_convex_epigraph`,
  `TauCeti.hasUniformPenalizedResolvent_ite_zero`, `TauCeti.eviDomain_ite_zero`, and
  `TauCeti.exists_hasUniformPenalizedResolvent_eviDomain_singleton_zero`: Hilbert-space convex and
  indicator witnesses.
* `TauCeti.strongConvexOn_quarter_sq_sub_one_sq`,
  `TauCeti.hasUniformPenalizedResolvent_quarter_sq_sub_one_sq`,
  `TauCeti.hasUniformPenalizedResolvent_neg_one_half_quarter_sq_sub_one_sq`,
  `TauCeti.eviDomain_neg_one_quarter_sq_sub_one_sq`,
  `TauCeti.not_geodesicallyConvex_zero_quarter_sq_sub_one_sq`, and
  `TauCeti.eviDomain_zero_quarter_sq_sub_one_sq_ne_univ`: one-dimensional double-well witnesses
  separating `λ = -1` generation from `λ = 0`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Daneri–Savaré converse: EVI generation implies geodesic convexity -/

section DaneriSavare

variable {X : Type*} [PseudoMetricSpace X]

/-- **Daneri–Savaré converse along a geodesic segment.** -/
theorem convexAlong_of_mem_eviDomain {lam : ℝ} {φ : X → EReal} {γ : ℝ → X} {x₀ x₁ : X}
    (hlsc : LowerSemicontinuous φ) (hγ : IsGeodesicSegment γ x₀ x₁) (hx₀ : φ x₀ ≠ ⊤)
    (hx₁ : φ x₁ ≠ ⊤) (hdom : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ eviDomain lam φ) :
    ConvexAlong lam φ γ := by
  have hbot : ∀ z, φ z ≠ ⊥ :=
    ne_bot_of_nonempty_eviDomain hlsc ⟨γ (1 / 2), hdom (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, φ x₀ = a₀ := ⟨_, (EReal.coe_toReal hx₀ (hbot x₀)).symm⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, φ x₁ = a₁ := ⟨_, (EReal.coe_toReal hx₁ (hbot x₁)).symm⟩
  rw [hγ.convexAlong_iff]
  intro s hs
  rw [ha₀, ha₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [hγ.source, ha₀]; exact EReal.coe_le_coe_iff.2 (by ring_nf; exact le_rfl)
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [hγ.target, ha₁]; exact EReal.coe_le_coe_iff.2 (by ring_nf; exact le_rfl)
  obtain ⟨u, hu, hu0⟩ := mem_eviDomain.1 (hdom s ⟨hs0, hs1⟩)
  set z := γ s
  have hz_comb : (1 - s) * dist z x₀ ^ 2 + s * dist z x₁ ^ 2 =
      s * (1 - s) * dist x₀ x₁ ^ 2 := by
    rw [dist_comm z x₀, hγ.dist_source_apply hs, hγ.dist_apply_target hs]; ring
  have hlim_coeff : Tendsto (fun t : ℝ ↦
      (1 - Real.exp (lam * t)) / (2 * ∫ r in 0..t, Real.exp (lam * r))) (𝓝[>] 0)
      (𝓝 (-(lam / 2))) := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) lam 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
    have hint_d : HasDerivAt (fun t : ℝ ↦ ∫ r in 0..t, Real.exp (lam * r)) 1 0 := by
      simpa using hasDerivAt_integral_exp_mul_sub lam 0
    have hsl₁ := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
      (fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl (0 : ℝ) h)).1 hexp_d.hasDerivWithinAt
    have hsl₂ := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
      (fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl (0 : ℝ) h)).1 hint_d.hasDerivWithinAt
    have hquot := hsl₁.neg.div (hsl₂.const_mul 2) (by norm_num)
    rw [show (-lam) / (2 * (1 : ℝ)) = -(lam / 2) by ring] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Pi.div_apply, slope_def_field, mul_zero, Real.exp_zero, sub_zero,
      intervalIntegral.integral_same]
    field_simp; ring
  by_contra! hgt
  obtain ⟨r, hbr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 z) :=
    hu0 ▸ (hu.continuousOn 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hev_φ := hu_tendsto.eventually ((hlsc.isOpen_preimage (r : EReal)).mem_nhds hr)
  have hrhs_lim : Tendsto (fun t : ℝ ↦ (1 - s) * a₀ + s * a₁ +
      (1 - Real.exp (lam * t)) / (2 * ∫ q in 0..t, Real.exp (lam * q)) *
        (s * (1 - s) * dist x₀ x₁ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - s) * a₀ + s * a₁ - lam / 2 * s * (1 - s) * dist x₀ x₁ ^ 2)) := by
    rw [show (1 - s) * a₀ + s * a₁ - lam / 2 * s * (1 - s) * dist x₀ x₁ ^ 2 =
        (1 - s) * a₀ + s * a₁ + (-(lam / 2)) * (s * (1 - s) * dist x₀ x₁ ^ 2) by ring]
    exact tendsto_const_nhds.add (hlim_coeff.mul_const _)
  refine not_le_of_gt (EReal.coe_lt_coe_iff.1 hbr)
    (ge_of_tendsto hrhs_lim ((hev_φ.and self_mem_nhdsWithin).mono fun t ⟨hφt, ht⟩ ↦ ?_))
  have ht0 : 0 < t := ht
  set E_t := ∫ q in 0..t, Real.exp (lam * q)
  have hE_pos : 0 < E_t := integral_exp_mul_pos lam ht0
  have hreg₀ := hu.apply_le hlsc ht0 (y := x₀)
  have hreg₁ := hu.apply_le hlsc ht0 (y := x₁)
  obtain ⟨et, het⟩ : ∃ et : ℝ, φ (u t) = et :=
    ⟨_, (EReal.coe_toReal (hu.apply_ne_top ht0) (hu.apply_ne_bot ht0)).symm⟩
  rw [het, hu0, ha₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hreg₀
  rw [het, hu0, ha₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hreg₁
  rw [mem_Ioi, het, EReal.coe_lt_coe_iff] at hφt
  have htri_sq : s * (1 - s) * dist x₀ x₁ ^ 2 ≤
      (1 - s) * dist (u t) x₀ ^ 2 + s * dist (u t) x₁ ^ 2 := by
    have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_left x₀ x₁ (u t)) 2
    have hid : (1 - s) * dist (u t) x₀ ^ 2 + s * dist (u t) x₁ ^ 2 -
        s * (1 - s) * (dist (u t) x₀ + dist (u t) x₁) ^ 2 =
        ((1 - s) * dist (u t) x₀ - s * dist (u t) x₁) ^ 2 := by ring
    nlinarith [sq_nonneg ((1 - s) * dist (u t) x₀ - s * dist (u t) x₁),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hs0.le (sub_nonneg.2 hs1.le))]
  have hcomb : et ≤ (1 - s) * a₀ + s * a₁ +
      (((1 - s) * dist z x₀ ^ 2 + s * dist z x₁ ^ 2) -
        Real.exp (lam * t) * ((1 - s) * dist (u t) x₀ ^ 2 + s * dist (u t) x₁ ^ 2)) /
        (2 * E_t) := by
    have hm₀ := mul_le_mul_of_nonneg_left hreg₀ (sub_nonneg.2 hs1.le)
    have hm₁ := mul_le_mul_of_nonneg_left hreg₁ hs0.le
    have hsum : (1 - s) * (a₀ + (dist z x₀ ^ 2 - Real.exp (lam * t) * dist (u t) x₀ ^ 2) /
          (2 * E_t)) +
        s * (a₁ + (dist z x₁ ^ 2 - Real.exp (lam * t) * dist (u t) x₁ ^ 2) / (2 * E_t)) =
        (1 - s) * a₀ + s * a₁ +
          (((1 - s) * dist z x₀ ^ 2 + s * dist z x₁ ^ 2) -
            Real.exp (lam * t) * ((1 - s) * dist (u t) x₀ ^ 2 + s * dist (u t) x₁ ^ 2)) /
            (2 * E_t) := by ring
    linarith [show (1 - s) * et + s * et = et by ring]
  rw [hz_comb] at hcomb
  have hmono_num : s * (1 - s) * dist x₀ x₁ ^ 2 -
        Real.exp (lam * t) * ((1 - s) * dist (u t) x₀ ^ 2 + s * dist (u t) x₁ ^ 2) ≤
      (1 - Real.exp (lam * t)) * (s * (1 - s) * dist x₀ x₁ ^ 2) := by
    nlinarith [Real.exp_pos (lam * t)]
  have hdiv := div_le_div_of_nonneg_right hmono_num (by positivity : (0 : ℝ) ≤ 2 * E_t)
  rw [mul_div_right_comm] at hdiv; linarith

/-- **Daneri–Savaré converse for convexity along geodesics.** -/
theorem convexAlongGeodesics_of_mem_eviDomain {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ)
    (hdom : ∀ ⦃x₀ x₁ : X⦄ ⦃γ : ℝ → X⦄, φ x₀ ≠ ⊤ → φ x₁ ≠ ⊤ → IsGeodesicSegment γ x₀ x₁ →
      ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ eviDomain lam φ) :
    ConvexAlongGeodesics lam φ :=
  convexAlongGeodesics_def.2 fun _ _ hx₀ hx₁ _ hγ ↦
    convexAlong_of_mem_eviDomain hlsc hγ hx₀ hx₁ (hdom hx₀ hx₁ hγ)

/-- **Daneri–Savaré converse in a geodesic space.** -/
theorem geodesicallyConvex_of_mem_eviDomain [IsGeodesicSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ)
    (hdom : ∀ ⦃x₀ x₁ : X⦄ ⦃γ : ℝ → X⦄, φ x₀ ≠ ⊤ → φ x₁ ≠ ⊤ → IsGeodesicSegment γ x₀ x₁ →
      ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ eviDomain lam φ) :
    GeodesicallyConvex lam φ :=
  (convexAlongGeodesics_of_mem_eviDomain hlsc hdom).geodesicallyConvex

/-- Specialization of Daneri–Savaré when `eviDomain lam φ = univ`: `ConvexAlongGeodesics lam φ`. -/
theorem convexAlongGeodesics_of_eviDomain_eq_univ {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (huniv : eviDomain lam φ = univ) :
    ConvexAlongGeodesics lam φ :=
  convexAlongGeodesics_of_mem_eviDomain hlsc fun _ _ γ _ _ _ s _ ↦ huniv ▸ mem_univ (γ s)

/-- Specialization of Daneri–Savaré on a geodesic space when `eviDomain lam φ = univ`:
`GeodesicallyConvex lam φ`. -/
theorem geodesicallyConvex_of_eviDomain_eq_univ [IsGeodesicSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (huniv : eviDomain lam φ = univ) :
    GeodesicallyConvex lam φ :=
  (convexAlongGeodesics_of_eviDomain_eq_univ hlsc huniv).geodesicallyConvex

end DaneriSavare

/-! ### Non-degenerate Hilbert indicator and double-well witnesses -/

section HilbertIndicatorWitnesses

variable {H : Type*} [NormedAddCommGroup H]

private lemma lowerSemicontinuous_ite_zero {C : Set H} [DecidablePred (· ∈ C)] (hC : IsClosed C) :
    LowerSemicontinuous (fun x ↦ if x ∈ C then (0 : EReal) else ⊤) := by
  convert hC.isOpen_compl.lowerSemicontinuous_indicator (y := (⊤ : EReal)) le_top using 1
  ext x; by_cases hx : x ∈ C <;> simp [hx]

/-- On `C`, the `EVI_0` flow of the indicator of a closed set `C ⊆ H` is stationary. -/
theorem eviFlow_ite_zero_of_mem {C : Set H} [DecidablePred (· ∈ C)] (hclosed : IsClosed C) {x : H}
    (hx : x ∈ C) (t : ℝ≥0) :
    eviFlow 0 (fun y ↦ if y ∈ C then (0 : EReal) else ⊤) t x = x := by
  have hsol : IsEVISolution 0 (fun y ↦ if y ∈ C then (0 : EReal) else ⊤) (fun _ ↦ x) := by
    refine ⟨continuousOn_const, fun _ ↦ by simp [hx], fun _ ↦ by simp [hx], fun {y} hy {r} _ ↦ ?_⟩
    have hyC : y ∈ C := by by_contra hyC; simp [hyC] at hy
    have hsl : (fun s ↦ ((slope (fun _ : ℝ ↦ dist x y ^ 2 / 2) r s : ℝ) : EReal)) = fun _ ↦ 0 := by
      ext s; simp [slope_def_field]
    rw [hsl, limsup_const]; simp [hx, hyC]
  simpa using hsol.eviFlow_eq (lowerSemicontinuous_ite_zero hclosed) t

variable [InnerProductSpace ℝ H]

/-- Any functional `φ : H → EReal` with convex real epigraph and `∀ x, φ x ≠ ⊥` is `0`-geodesically
convex along affine segments. -/
theorem geodesicallyConvex_zero_of_convex_epigraph {φ : H → EReal} (hbot : ∀ x, φ x ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) : GeodesicallyConvex 0 φ := by
  rw [geodesicallyConvex_def]
  intro x y hx hy
  refine ⟨AffineMap.lineMap x y, isGeodesicSegment_lineMap x y, ?_⟩
  rw [(isGeodesicSegment_lineMap x y).convexAlong_iff]
  intro t ht
  rw [AffineMap.lineMap_apply_module]
  refine (le_coe_of_convex_epigraph hconv hx hy (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)).trans_eq ?_
  have hx' : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx (hbot x)).symm
  have hy' : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy (hbot y)).symm
  conv_rhs => rw [hx', hy', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1; ring

variable [CompleteSpace H]

/-- On a Hilbert space `H`, every proper lower semicontinuous functional `φ` with convex real
epigraph satisfies `HasUniformPenalizedResolvent 0 τ_star φ` for every `0 < τ_star`. -/
theorem hasUniformPenalizedResolvent_zero_of_convex_epigraph {φ : H → EReal} {τ_star : ℝ≥0}
    (hτ_star : 0 < τ_star) (hφ : IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) : HasUniformPenalizedResolvent 0 τ_star φ :=
  (geodesicallyConvex_zero_of_convex_epigraph hφ.ne_bot hconv).hasUniformPenalizedResolvent
    hτ_star hφ hlsc fun _ hτ x _ ↦
      (existsUnique_mem_moreauYosidaResolvent hφ hconv hlsc hτ.1 x).exists

/-- On a Hilbert space `H`, every proper lower semicontinuous functional `φ` with convex real
epigraph satisfies `eviDomain 0 φ = closure {x | φ x ≠ ⊤}`. -/
theorem eviDomain_zero_eq_closure_of_convex_epigraph {φ : H → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    eviDomain 0 φ = closure {x | φ x ≠ ⊤} :=
  (hasUniformPenalizedResolvent_zero_of_convex_epigraph one_pos hφ hconv hlsc).eviDomain_eq_closure

/-- For any nonempty closed convex `C ⊆ H` and `0 < τ_star`, the extended-real indicator of `C`
satisfies `HasUniformPenalizedResolvent 0 τ_star`. -/
theorem hasUniformPenalizedResolvent_ite_zero {C : Set H} [DecidablePred (· ∈ C)] {τ_star : ℝ≥0}
    (hτ_star : 0 < τ_star) (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    HasUniformPenalizedResolvent 0 τ_star (fun x ↦ if x ∈ C then (0 : EReal) else ⊤) :=
  hasUniformPenalizedResolvent_zero_of_convex_epigraph hτ_star (isProper_ite hne (fun _ ↦ 0))
    ((convexOn_iff_convex_epigraph_ite (Ω := C) (u := fun _ ↦ 0)).1 (convexOn_const 0 hconv))
    (lowerSemicontinuous_ite_zero hclosed)

/-- For any nonempty closed convex `C ⊆ H`, the `EVI_0` domain of the indicator of `C` is `C`. -/
theorem eviDomain_ite_zero {C : Set H} [DecidablePred (· ∈ C)] (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    eviDomain 0 (fun x ↦ if x ∈ C then (0 : EReal) else ⊤) = C := by
  rw [(hasUniformPenalizedResolvent_ite_zero one_pos hne hclosed hconv).eviDomain_eq_closure]
  have hdom : {x : H | (if x ∈ C then (0 : EReal) else ⊤) ≠ ⊤} = C :=
    setOf_ite_ne_top (Ω := C) (u := fun _ ↦ 0)
  rw [hdom, hclosed.closure_eq]

/-- Non-vacuity and non-tautology witness on any nontrivial Hilbert space `H`: `{0}` indicator vs
radial double-well potential `ψ(x) = (‖x‖² - 1)² / 4`. -/
theorem exists_hasUniformPenalizedResolvent_eviDomain_singleton_zero [Nontrivial H] :
    ∃ (φ ψ : H → EReal) (v : H),
      v ≠ 0 ∧ HasUniformPenalizedResolvent 0 1 φ ∧ eviDomain 0 φ = {0} ∧ v ∉ eviDomain 0 φ ∧
        IsProper ψ ∧ LowerSemicontinuous ψ ∧
        ∀ τ_star : ℝ≥0, ¬ HasUniformPenalizedResolvent 0 τ_star ψ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set φ : H → EReal := fun x ↦ if x ∈ ({0} : Set H) then (0 : EReal) else ⊤
  set ψ : H → EReal := fun x ↦ (((‖x‖ ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)
  have hφ_res : HasUniformPenalizedResolvent 0 1 φ :=
    hasUniformPenalizedResolvent_ite_zero one_pos (singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hφ_dom : eviDomain 0 φ = {0} :=
    eviDomain_ite_zero (singleton_nonempty 0) isClosed_singleton (convex_singleton 0)
  have hψ_cont : Continuous (fun x : H ↦ (‖x‖ ^ 2 - 1) ^ 2 / 4) := by fun_prop
  have hψ_lsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous
  refine ⟨φ, ψ, v, hv, hφ_res, hφ_dom, by simp [hφ_dom, hv], isProper_coe _, hψ_lsc,
    fun τ_star hψ_res ↦ ?_⟩
  have huniv : eviDomain 0 ψ = univ := by
    rw [hψ_res.eviDomain_eq_closure]; simp [ψ, EReal.coe_ne_top]
  have hconv := convexAlongGeodesics_of_eviDomain_eq_univ hψ_lsc huniv
  set e : H := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv
  have hseg := (isGeodesicSegment_lineMap (-e) e).convexAlong_iff.1
    (convexAlongGeodesics_def.1 hconv (EReal.coe_ne_top _) (EReal.coe_ne_top _)
      (isGeodesicSegment_lineMap (-e) e)) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid : AffineMap.lineMap (-e) e (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module]; module
  rw [hmid] at hseg
  simp only [ψ, norm_zero, norm_neg, he_norm] at hseg
  norm_num [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hseg

end HilbertIndicatorWitnesses

section DoubleWellWitness

/-- The double-well potential `x ↦ (x ^ 2 - 1) ^ 2 / 4` on `ℝ` is `(-1)`-strongly convex. -/
theorem strongConvexOn_quarter_sq_sub_one_sq :
    StrongConvexOn univ (-1) (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2 / 4) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  have hsq4₁ : ((a * x + b * y) ^ 2) ^ 2 ≤ (a * x ^ 2 + b * y ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hsq 2
  have hsq4₂ : (a * x ^ 2 + b * y ^ 2) ^ 2 ≤ a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 := by
    have : a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 - (a * x ^ 2 + b * y ^ 2) ^ 2 =
        a * b * (x ^ 2 - y ^ 2) ^ 2 := by
      calc a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 - (a * x ^ 2 + b * y ^ 2) ^ 2
          = (a + b) * (a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2) - (a * x ^ 2 + b * y ^ 2) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (x ^ 2 - y ^ 2) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x ^ 2 - y ^ 2)]
  have h4 : (a * x + b * y) ^ 4 ≤ a * x ^ 4 + b * y ^ 4 := by linarith
  linarith [show ((a * x + b * y) ^ 2 - 1) ^ 2 / 4 - (-1) / 2 * (a * x + b * y) ^ 2 =
      ((a * x + b * y) ^ 4 + 1) / 4 by ring,
    show a * ((x ^ 2 - 1) ^ 2 / 4 - (-1) / 2 * x ^ 2) +
      b * ((y ^ 2 - 1) ^ 2 / 4 - (-1) / 2 * y ^ 2) =
      (a * x ^ 4 + b * y ^ 4 + (a + b)) / 4 by ring]

/-- On `ℝ`, `φ_dw(x) = ((x ^ 2 - 1) ^ 2 / 4 : EReal)` satisfies
`HasUniformPenalizedResolvent (-1) τ_star φ_dw` for every `0 < τ_star`. -/
theorem hasUniformPenalizedResolvent_quarter_sq_sub_one_sq {τ_star : ℝ≥0} (hτ_star : 0 < τ_star) :
    HasUniformPenalizedResolvent (-1) τ_star
      (fun x : ℝ ↦ (((x ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) := by
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ (((x ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  refine strongConvexOn_quarter_sq_sub_one_sq.geodesicallyConvex.hasUniformPenalizedResolvent
    hτ_star (isProper_coe _) hlsc fun _ hτ _ _ ↦ ?_
  have hbot : moreauYosida (fun z : ℝ ↦ (((z ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) τ_star 0 ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (0 : ℝ)) (le_moreauYosida_iff.2 fun _ _ ↦
      add_nonneg (EReal.coe_nonneg.2 (by positivity)) (EReal.coe_ennreal_nonneg _))
  exact moreauYosidaResolvent_nonempty_of_lowerSemicontinuous hlsc hτ.2 hbot

/-- Specialization at `τ_star = 1 / 2`: `HasUniformPenalizedResolvent (-1) (1 / 2) φ_dw`. -/
theorem hasUniformPenalizedResolvent_neg_one_half_quarter_sq_sub_one_sq :
    HasUniformPenalizedResolvent (-1) (1 / 2)
      (fun x : ℝ ↦ (((x ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) :=
  hasUniformPenalizedResolvent_quarter_sq_sub_one_sq (by norm_num)

/-- Global `EVI_{-1}` generation for the double-well energy on `ℝ`:
`eviDomain (-1) φ_dw = univ`. -/
theorem eviDomain_neg_one_quarter_sq_sub_one_sq :
    eviDomain (-1) (fun x : ℝ ↦ (((x ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) = univ := by
  rw [hasUniformPenalizedResolvent_neg_one_half_quarter_sq_sub_one_sq.eviDomain_eq_closure]
  simp [EReal.coe_ne_top]

/-- The double-well energy `φ_dw(x) = ((x ^ 2 - 1) ^ 2 / 4 : EReal)` on `ℝ` fails `0`-geodesic
convexity. -/
theorem not_geodesicallyConvex_zero_quarter_sq_sub_one_sq :
    ¬ GeodesicallyConvex 0 (fun x : ℝ ↦ (((x ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) := by
  intro hconv
  obtain ⟨γ, hγ, hγ_conv⟩ := geodesicallyConvex_def.1 hconv (x := -1) (y := 1)
    (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have h1 := hγ.dist_source_apply (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := hγ.dist_apply_target (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Real.dist_eq] at h1 h2
  have hγ0 : γ (1 / 2) = 0 := by
    have hs1 : (-1 - γ (1 / 2)) ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    have hs2 : (γ (1 / 2) - 1) ^ 2 = 1 := by rw [← sq_abs, h2]; norm_num
    linarith
  have hmid := (hγ.convexAlong_iff.1 hγ_conv) (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hγ0] at hmid
  norm_num [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hmid

/-- By the Daneri–Savaré converse, `eviDomain 0 φ_dw ≠ univ` for the double-well energy on `ℝ`. -/
theorem eviDomain_zero_quarter_sq_sub_one_sq_ne_univ :
    eviDomain 0 (fun x : ℝ ↦ (((x ^ 2 - 1) ^ 2 / 4 : ℝ) : EReal)) ≠ univ := fun huniv ↦
  not_geodesicallyConvex_zero_quarter_sq_sub_one_sq
    (geodesicallyConvex_of_eviDomain_eq_univ
      (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous huniv)

end DoubleWellWitness

end TauCeti

end

end
