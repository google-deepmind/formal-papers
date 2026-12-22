/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Analysis.Complex.WolffDenjoy.ErgodicRates

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Ergodic Theory, Dissipativity, and Cowen Classification of Inner Functions

Under standard Lean axioms, ergodic and dissipativity foundations for `Complex.innerRadialMap g`
of an inner function
`g` on `Metric.ball (0 : ℂ) 1` with respect to `Complex.unitCircleMeasure` (see also
`PaperLib.Analysis.Complex.InnerFunction.Conservativity` for divergence-criterion recurrence,
BFJK criteria, and unconditional recurrence-implies-ergodicity):

1. **Orbit, ergodic, and recurrence foundations**: basepoint independence of `∑ (1 - ‖g^[n] z‖)`,
   iterate invariance of `¬ IsEllipticAut g` and conservativity, backward iterate inheritance of
   quasi-ergodicity, elliptic conservativity, and frequent visits / a.e. dense boundary orbits
   from `Conservative ∧ QuasiErgodic`.
2. **Ergodicity and non-ergodicity across Cowen types**: Doering–Mañé–Bonfert directional
   theorems (`QuasiErgodic` for non-automorphism elliptic and doubly parabolic; `¬ QuasiErgodic`
   for hyperbolic and simply parabolic).
3. **Simply parabolic summability and Borel–Cantelli dissipativity**: quadratic decay and
   summability of `1 - ‖g^[n] z‖` for simply parabolic self-maps, Borel–Cantelli boundary
   convergence, divergence necessity for conservativity, and `¬ Conservative` in the hyperbolic
   and simply parabolic regimes.
4. **Base cases and sharpness counterexamples (under standard Lean axioms)**: concrete
   inner-function
   witnesses
   (`z ↦ z ^ 2`, `id`, hyperbolic Möbius, simply parabolic Möbius).

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Complex

/-! ### Section 1: standard Lean axioms Orbit, Ergodic, and Recurrence Foundations -/

section StandardAxiomsFoundations

private lemma iterate_diffOn_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∀ n : ℕ, DifferentiableOn ℂ (g^[n]) (ball (0 : ℂ) 1)
  | 0 => differentiableOn_id
  | n + 1 => by
      rw [Function.iterate_succ']
      exact hg.comp (iterate_diffOn_ball hg hmaps n) (hmaps.iterate n)

private lemma exp_two_mul_hyperbolicDist_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Real.exp (2 * TauCeti.hyperbolicDist w 0) = (1 + ‖w‖) / (1 - ‖w‖) := by
  have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [TauCeti.hyperbolicDist_zero_right,
    Real.artanh_eq_half_log ⟨by linarith [norm_nonneg w], hlt.le⟩,
    show 2 * ((1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) =
      Real.log ((1 + ‖w‖) / (1 - ‖w‖)) by ring,
    Real.exp_log (div_pos (by linarith [norm_nonneg w]) (sub_pos.mpr hlt))]

private lemma one_sub_norm_le_mul_of_hyperbolicDist_le {u v : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) {d : ℝ}
    (hd : TauCeti.hyperbolicDist u v ≤ d) :
    1 - ‖u‖ ≤ 2 * Real.exp (2 * d) * (1 - ‖v‖) := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  have h1u : 0 < 1 - ‖u‖ := sub_pos.mpr hu1
  have h1v : 0 < 1 - ‖v‖ := sub_pos.mpr hv1
  have htri : TauCeti.hyperbolicDist v 0 ≤ TauCeti.hyperbolicDist u 0 + d := by
    have h1 := TauCeti.hyperbolicDist_triangle hv (mem_ball_self one_pos) hu
    rw [TauCeti.hyperbolicDist_comm v u] at h1; linarith
  have hlo : 1 / (1 - ‖v‖) ≤ 2 / (1 - ‖u‖) * Real.exp (2 * d) := by
    calc 1 / (1 - ‖v‖) ≤ (1 + ‖v‖) / (1 - ‖v‖) :=
          div_le_div_of_nonneg_right (by linarith [norm_nonneg v]) h1v.le
      _ = Real.exp (2 * TauCeti.hyperbolicDist v 0) := (exp_two_mul_hyperbolicDist_zero hv).symm
      _ ≤ Real.exp (2 * TauCeti.hyperbolicDist u 0 + 2 * d) := Real.exp_le_exp.mpr (by linarith)
      _ = (1 + ‖u‖) / (1 - ‖u‖) * Real.exp (2 * d) := by
          rw [Real.exp_add, exp_two_mul_hyperbolicDist_zero hu]
      _ ≤ 2 / (1 - ‖u‖) * Real.exp (2 * d) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) h1u.le) (Real.exp_pos _).le
  have hmul : 1 / (1 - ‖v‖) * (1 - ‖u‖) ≤ 2 * Real.exp (2 * d) := by
    calc 1 / (1 - ‖v‖) * (1 - ‖u‖) ≤ (2 / (1 - ‖u‖) * Real.exp (2 * d)) * (1 - ‖u‖) :=
          mul_le_mul_of_nonneg_right hlo h1u.le
      _ = 2 * Real.exp (2 * d) := by field_simp [h1u.ne']
  exact (div_le_iff₀ h1v).mp (by simpa [one_div, mul_comm, div_eq_mul_inv] using hmul)

/-- **Basepoint independence of Blaschke-orbit summability**: for any holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1` and any two points `z, w ∈ ball 0 1`, `∑ (1 - ‖g^[n] z‖)` converges if and
only if `∑ (1 - ‖g^[n] w‖)` converges. -/
theorem summable_one_sub_norm_iterate_iff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) ↔ Summable (fun n : ℕ ↦ 1 - ‖g^[n] w‖) := by
  have hdir : ∀ {a b : ℂ}, a ∈ ball (0 : ℂ) 1 → b ∈ ball (0 : ℂ) 1 →
      Summable (fun n : ℕ ↦ 1 - ‖g^[n] b‖) → Summable (fun n : ℕ ↦ 1 - ‖g^[n] a‖) :=
    fun ha hb hsb ↦ Summable.of_nonneg_of_le
      (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hmaps.iterate n ha)).le)
      (fun n ↦ one_sub_norm_le_mul_of_hyperbolicDist_le (hmaps.iterate n ha) (hmaps.iterate n hb)
        (TauCeti.hyperbolicDist_map_le (iterate_diffOn_ball hg hmaps n) (hmaps.iterate n) ha hb))
      (hsb.mul_left _)
  exact ⟨hdir hw hz, hdir hz hw⟩

/-- If a holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` is not an elliptic automorphism, then
no positive iterate `g^[k]` (`1 ≤ k`) is an elliptic automorphism. -/
theorem not_isEllipticAut_iterate {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnot : ¬ IsEllipticAut g) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsEllipticAut (g^[k]) := by
  intro hellk
  obtain ⟨_, _, z₀, hz₀, hgkz₀⟩ := isEllipticAut_iff.mp hellk
  have hell_g : HasCowenType g .elliptic := (hasCowenType_elliptic_iterate_iff hg hmaps hk).mp <|
    hasCowenType_elliptic_iff.mpr ⟨iterate_diffOn_ball hg hmaps k, hmaps.iterate k, z₀, hz₀, hgkz₀⟩
  obtain ⟨_, _, p, hp, hgp⟩ := hasCowenType_elliptic_iff.mp hell_g
  obtain ⟨p', _, _, hdp', hconv⟩ : ∃ p' ∈ ball (0 : ℂ) 1, g p' = p' ∧ ‖deriv g p'‖ < 1 ∧
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p') atTop (ball (0 : ℂ) 1) := by
    rcases exists_fixedPt_or_denjoy_wolff_sphere hg hmaps hnot with h | ⟨hnofix, _⟩
    · exact h
    · exact (hnofix p hp hgp).elim
  have hp_eq : p = p' := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hgp n).symm) (hconv.tendsto_at hp)
  have hderiv_k : ∀ m : ℕ, deriv (g^[m]) p = (deriv g p) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ']
      have h1 : HasDerivAt g (deriv g p) (g^[m] p) := by
        rw [(Function.IsFixedPt.iterate hgp m).eq]
        exact (hg.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
      have h2 : HasDerivAt (g^[m]) ((deriv g p) ^ m) p := by
        rw [← ih]
        exact ((iterate_diffOn_ball hg hmaps m).differentiableAt
          (isOpen_ball.mem_nhds hp)).hasDerivAt
      rw [(h1.comp p h2).deriv, pow_succ']
  have hnorm_k_lt : ‖deriv (g^[k]) p‖ < 1 := by
    rw [hderiv_k k, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hp_eq ▸ hdp') (by omega)
  obtain ⟨w, hw, hgw, hdw⟩ := (isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one
    (iterate_diffOn_ball hg hmaps k) (hmaps.iterate k)).mp hellk
  rcases eq_or_ne w p with rfl | hne
  · linarith
  · have hmul_top : Tendsto (fun m : ℕ ↦ k * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by nlinarith⟩
    have hconst : ∀ m : ℕ, g^[k * m] w = w := fun m ↦ by
      rw [Function.iterate_mul]; exact (Function.IsFixedPt.iterate hgw m).eq
    exact hne (tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hconst m).symm)
      ((hp_eq ▸ hconv.tendsto_at hw).comp hmul_top))

private lemma ae_iterate_eq_of_ae_eq {T₁ T₂ : ℂ → ℂ} {μ : Measure ℂ}
    (hT₁ : IsNonsingular T₁ μ) (hEq : T₁ =ᵐ[μ] T₂) :
    ∀ n : ℕ, T₁^[n] =ᵐ[μ] T₂^[n]
  | 0 => EventuallyEq.rfl
  | n + 1 => by
      have hstep : (fun x ↦ T₁ (T₁^[n] x)) =ᵐ[μ] fun x ↦ T₂ (T₁^[n] x) :=
        (hT₁.quasiMeasurePreserving.iterate n).ae hEq
      have hstep2 : (fun x ↦ T₂ (T₁^[n] x)) =ᵐ[μ] fun x ↦ T₂ (T₂^[n] x) :=
        (ae_iterate_eq_of_ae_eq hT₁ hEq n).mono fun _ hx ↦ congrArg T₂ hx
      filter_upwards [hstep, hstep2] with x h1 h2
      simpa only [Function.iterate_succ_apply'] using h1.trans h2

private lemma conservative_congr_ae {T₁ T₂ : ℂ → ℂ} {μ : Measure ℂ}
    (hT₁ : IsNonsingular T₁ μ) (hT₂ : IsNonsingular T₂ μ) (hEq : T₁ =ᵐ[μ] T₂) :
    Conservative T₁ μ ↔ Conservative T₂ μ := by
  have hdir : ∀ {S₁ S₂ : ℂ → ℂ}, IsNonsingular S₁ μ → IsNonsingular S₂ μ → S₁ =ᵐ[μ] S₂ →
      Conservative S₁ μ → Conservative S₂ μ := by
    intro S₁ S₂ hS₁ hS₂ h12 hC₁
    refine ⟨hS₂.quasiMeasurePreserving, fun s hs hμs ↦ ?_⟩
    let E : Set ℂ := ⋂ n : ℕ, {x : ℂ | S₁^[n] x = S₂^[n] x}
    have hEm : MeasurableSet E := MeasurableSet.iInter fun n ↦
      measurableSet_eq_fun (hS₁.measurable.iterate n) (hS₂.measurable.iterate n)
    have hEae : ∀ᵐ x ∂μ, x ∈ E := by
      simp only [E, mem_iInter]
      exact ae_all_iff.mpr fun n ↦ ae_iterate_eq_of_ae_eq hS₁ h12 n
    have hμsE : μ (s ∩ E) ≠ 0 := by
      rwa [measure_congr (inter_eventuallyEqSet_left.mpr (hEae.mono fun _ hx _ ↦ hx))]
    obtain ⟨x, ⟨hxs, hxE⟩, m, hm0, hxm⟩ := hC₁.exists_mem_iterate_mem' (hs.inter hEm) hμsE
    exact ⟨x, hxs, m, hm0, (mem_iInter.mp hxE m : S₁^[m] x = S₂^[m] x) ▸ hxm.1⟩
  exact ⟨hdir hT₁ hT₂ hEq, hdir hT₂ hT₁ hEq.symm⟩

private lemma quasiErgodic_congr_ae {T₁ T₂ : ℂ → ℂ} {μ : Measure ℂ}
    (hT₁ : IsNonsingular T₁ μ) (hT₂ : IsNonsingular T₂ μ) (hEq : T₁ =ᵐ[μ] T₂) :
    QuasiErgodic T₁ μ ↔ QuasiErgodic T₂ μ := by
  have hdir : ∀ {S₁ S₂ : ℂ → ℂ}, IsNonsingular S₁ μ → IsNonsingular S₂ μ → S₁ =ᵐ[μ] S₂ →
      QuasiErgodic S₁ μ → QuasiErgodic S₂ μ := fun {S₁ S₂} _ hS₂ h12 hE₁ ↦
    ⟨hS₂.quasiMeasurePreserving, ⟨fun s hs hinv ↦ by
      have hpre : S₁ ⁻¹' s =ᵐ[μ] S₂ ⁻¹' s :=
        h12.mono fun x hx ↦ by simp only [mem_preimage, hx]
      exact hE₁.aeconst_set hs (hpre.trans hinv)⟩⟩
  exact ⟨hdir hT₁ hT₂ hEq, hdir hT₂ hT₁ hEq.symm⟩

/-- **Iterate invariance of conservativity for inner functions (under standard Lean axioms)**: for
every inner
function `g` and every positive integer `k`, `innerRadialMap (g^[k])` is conservative with respect
to `Complex.unitCircleMeasure` if and only if `innerRadialMap g` is conservative. -/
theorem IsInnerFunction.conservative_innerRadialMap_iterate_iff {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {k : ℕ} (hk : 0 < k) :
    Conservative (innerRadialMap (g^[k])) unitCircleMeasure ↔
      Conservative (innerRadialMap g) unitCircleMeasure := by
  rw [conservative_congr_ae (hg.iterate k).isNonsingular_innerRadialMap
    (hg.isNonsingular_innerRadialMap.iterate k) (hg.ae_innerRadialMap_iterate k)]
  exact hg.isNonsingular_innerRadialMap.conservative_iterate_iff hk

/-- If some positive iterate `g^[k]` of an inner function `g` has a quasi-ergodic radial boundary
map, then `innerRadialMap g` is quasi-ergodic. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_of_iterate {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {k : ℕ} (hEk : QuasiErgodic (innerRadialMap (g^[k])) unitCircleMeasure) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  rw [quasiErgodic_congr_ae (hg.iterate k).isNonsingular_innerRadialMap
    (hg.isNonsingular_innerRadialMap.iterate k) (hg.ae_innerRadialMap_iterate k)] at hEk
  exact hg.isNonsingular_innerRadialMap.quasiErgodic_of_iterate hEk

/-- **Conservativity of elliptic inner functions (under standard Lean axioms)**: every inner
function of elliptic
Cowen type has a conservative radial boundary map with respect to `Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.conservative_innerRadialMap_of_elliptic {g : ℂ → ℂ} (hg : IsInnerFunction g)
    (hell : HasCowenType g .elliptic) :
    Conservative (innerRadialMap g) unitCircleMeasure := by
  obtain ⟨_, _, p, hp, hgp⟩ := hasCowenType_elliptic_iff.mp hell
  exact hg.conservative_innerRadialMap_of_exists_fixedPt hp hgp

/-- **Frequent visits from conservativity and quasi-ergodicity (under standard Lean axioms)**: if
`innerRadialMap g`
is conservative and quasi-ergodic, then for every measurable set `s` of positive
`unitCircleMeasure`, almost every boundary orbit visits `s` infinitely often. -/
theorem IsInnerFunction.ae_frequently_mem_of_conservative_of_quasiErgodic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hC : Conservative (innerRadialMap g) unitCircleMeasure)
    (hE : QuasiErgodic (innerRadialMap g) unitCircleMeasure)
    {s : Set ℂ} (hs : MeasurableSet s) (hμs : 0 < unitCircleMeasure s) :
    ∀ᵐ ξ ∂unitCircleMeasure, ∃ᶠ n in atTop, innerRadialMap (g^[n]) ξ ∈ s := by
  have hfreq :=
    (hg.isNonsingular_innerRadialMap.conservative_and_quasiErgodic_iff_ae_frequently_mem).mp
      ⟨hC, hE⟩ s hs hμs
  filter_upwards [hfreq, hg.ae_forall_iterate_mem_unitCircleSet] with ξ hξ hEq
  exact hξ.mono fun n hn ↦ by simpa only [(hEq n).2] using hn

/-- **Almost every boundary orbit is dense on `unitCircleSet` (under standard Lean axioms)**: if
`innerRadialMap g`
is conservative and quasi-ergodic, then for `unitCircleMeasure`-almost every `ξ`, the forward
orbits `{(g*)^[n] ξ}` and `{(g^[n])* ξ}` both have closure equal to `unitCircleSet`. -/
theorem IsInnerFunction.ae_closure_range_innerRadialMap_iterate_eq_unitCircleSet {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hC : Conservative (innerRadialMap g) unitCircleMeasure)
    (hE : QuasiErgodic (innerRadialMap g) unitCircleMeasure) :
    ∀ᵐ ξ ∂unitCircleMeasure,
      closure (Set.range fun n : ℕ ↦ (innerRadialMap g)^[n] ξ) = unitCircleSet ∧
        closure (Set.range fun n : ℕ ↦ innerRadialMap (g^[n]) ξ) = unitCircleSet := by
  have hfreq :=
    (hg.isNonsingular_innerRadialMap.conservative_and_quasiErgodic_iff_ae_frequently_mem).mp
      ⟨hC, hE⟩
  have hbasis : ∀ U ∈ countableBasis ℂ,
      ∀ᵐ ξ ∂unitCircleMeasure, (U ∩ unitCircleSet).Nonempty →
        ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ U := fun U hU ↦ by
    by_cases hne : (U ∩ unitCircleSet).Nonempty
    · obtain ⟨ζ, hζU, hζS⟩ := hne
      have hUo : IsOpen U := isOpen_of_mem_countableBasis hU
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo ζ hζU
      exact (hfreq U hUo.measurableSet
        ((unitCircleMeasure_ball_pos hζS hr).trans_le (measure_mono hball))).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ hne' ↦ absurd hne' hne
  filter_upwards [(ae_ball_iff (countable_countableBasis ℂ)).mpr hbasis,
    hg.ae_forall_iterate_mem_unitCircleSet] with ξ hξ hEq
  have hcl1 : closure (Set.range fun n : ℕ ↦ (innerRadialMap g)^[n] ξ) = unitCircleSet := by
    refine Subset.antisymm (closure_minimal (by rintro _ ⟨n, rfl⟩; exact (hEq n).1) isClosed_sphere)
      fun ζ hζ ↦ _root_.mem_closure_iff.mpr fun V hVo hζV ↦ ?_
    obtain ⟨U, hU_mem, hζU, hUV⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (hVo.mem_nhds hζV)
    obtain ⟨n, -, hxn⟩ := frequently_atTop.mp (hξ U hU_mem ⟨ζ, hζU, hζ⟩) 0
    exact ⟨(innerRadialMap g)^[n] ξ, hUV hxn, n, rfl⟩
  have hrng : (Set.range fun n : ℕ ↦ innerRadialMap (g^[n]) ξ) =
      Set.range fun n : ℕ ↦ (innerRadialMap g)^[n] ξ := by
    ext y; simp [fun n ↦ (hEq n).2]
  exact ⟨hcl1, hrng ▸ hcl1⟩

/-! ### Section 2: standard Lean axioms Ergodicity & Non-Ergodicity Across Cowen Types -/

private lemma quasiErgodic_innerRadialMap_of_forall_hyperbolicDist_tendsto_zero {g : ℂ → ℂ}
    (hg : IsInnerFunction g)
    (hdist : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n] z) (g^[n] w)) atTop (𝓝 0)) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  refine QuasiErgodic.of_preimage_eq_of_measurable hg.measurable_innerRadialMap
    hg.isNonsingular_innerRadialMap.quasiMeasurePreserving
    fun s hs hinv ↦ ?_
  let φ : ℂ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hφ_meas : Measurable φ := measurable_const.indicator hs
  have hφ_bd : ∀ ξ, |φ ξ| ≤ 1 := fun ξ ↦ by
    by_cases hξ : ξ ∈ s <;> simp [φ, hξ]
  have hφ_comp : ∀ ξ, φ (innerRadialMap g ξ) = φ ξ := fun ξ ↦ by
    have hiff : innerRadialMap g ξ ∈ s ↔ ξ ∈ s := by
      change ξ ∈ (innerRadialMap g) ⁻¹' s ↔ ξ ∈ s
      rw [hinv]
    by_cases hξ : ξ ∈ s <;> simp [φ, hξ, hiff]
  have hinv_int : ∀ u ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 (g u) ζ * φ ζ ∂unitCircleMeasure =
        ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure := fun u hu ↦ by
    calc ∫ ζ, poissonKernel 0 (g u) ζ * φ ζ ∂unitCircleMeasure
        = ∫ ζ, φ ζ ∂diskHarmonicMeasure (g u) := by
            simpa [smul_eq_mul] using (integral_diskHarmonicMeasure_eq (hg.mapsTo hu) φ).symm
      _ = ∫ ζ, φ ζ ∂Measure.map (innerRadialMap g) (diskHarmonicMeasure u) := by
            rw [hg.map_innerRadialMap_diskHarmonicMeasure hu]
      _ = ∫ ζ, φ (innerRadialMap g ζ) ∂diskHarmonicMeasure u :=
            integral_map hg.measurable_innerRadialMap.aemeasurable hφ_meas.aestronglyMeasurable
      _ = ∫ ζ, φ ζ ∂diskHarmonicMeasure u := by simp_rw [hφ_comp]
      _ = ∫ ζ, poissonKernel 0 u ζ * φ ζ ∂unitCircleMeasure := by
            simpa [smul_eq_mul] using integral_diskHarmonicMeasure_eq hu φ
  set c : ℝ := ∫ ζ, poissonKernel 0 0 ζ * φ ζ ∂unitCircleMeasure
  have hconst : ∀ z ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure = c := fun z hz ↦
    integral_poissonKernel_mul_eq_of_comp_eq_of_tendsto_zero hg.mapsTo
      hφ_meas.aestronglyMeasurable (Eventually.of_forall hφ_bd) hinv_int hz
      (mem_ball_self one_pos) (hdist z hz 0 (mem_ball_self one_pos))
  let f : ℂ → ℂ := fun ζ ↦ ((φ ζ - c : ℝ) : ℂ)
  have hf_meas : Measurable f :=
    Complex.continuous_ofReal.measurable.comp (hφ_meas.sub measurable_const)
  have hf_bd : ∀ ζ, ‖f ζ‖ ≤ 1 + |c| := fun ζ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add_left (hφ_bd ζ) _)
  have hf_zero : ∀ w ∈ ball (0 : ℂ) 1,
      ∫ ζ, poissonKernel 0 w ζ • f ζ ∂unitCircleMeasure = 0 := fun w hw ↦ by
    have hK_cont : ContinuousOn (poissonKernel 0 w) unitCircleSet :=
      TauCeti.continuousOn_poissonKernel fun hmem ↦
        (mem_ball_zero_iff.mp hw).ne (mem_unitCircleSet_iff.mp hmem)
    obtain ⟨K, hK⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
    have hK_meas : Measurable (poissonKernel 0 w) := by
      have hfn : poissonKernel 0 w = fun z ↦ (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
        funext (poissonKernel_def 0 w)
      rw [hfn]; fun_prop
    have hi1 : Integrable (fun ζ ↦ poissonKernel 0 w ζ * φ ζ) unitCircleMeasure :=
      Integrable.of_bound (hK_meas.mul hφ_meas).aestronglyMeasurable (max K 0 * 1)
        (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hK ζ hζ).trans (le_max_left K 0)) (hφ_bd ζ) (abs_nonneg _)
            (le_max_right K 0))
    have hi2 : Integrable (fun ζ ↦ poissonKernel 0 w ζ * c) unitCircleMeasure :=
      Integrable.of_bound (hK_meas.mul measurable_const).aestronglyMeasurable (max K 0 * |c|)
        (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hK ζ hζ).trans (le_max_left K 0)) le_rfl (abs_nonneg _)
            (le_max_right K 0))
    have hreal : ∫ ζ, poissonKernel 0 w ζ * (φ ζ - c) ∂unitCircleMeasure = 0 := by
      have hsub : (fun ζ ↦ poissonKernel 0 w ζ * (φ ζ - c)) =
          fun ζ ↦ poissonKernel 0 w ζ * φ ζ - poissonKernel 0 w ζ * c := by
        funext ζ; ring
      rw [hsub, integral_sub hi1 hi2, hconst w hw, integral_mul_const,
        integral_poissonKernel_unitCircleMeasure hw, one_mul, sub_self]
    have hsmul : (fun ζ ↦ poissonKernel 0 w ζ • f ζ) =
        fun ζ ↦ Complex.ofRealCLM (poissonKernel 0 w ζ * (φ ζ - c)) := by
      funext ζ; simp [f, Complex.real_smul, Complex.ofRealCLM_apply]
    have hint_diff : Integrable (fun ζ ↦ poissonKernel 0 w ζ * (φ ζ - c)) unitCircleMeasure :=
      (hi1.sub hi2).congr (Eventually.of_forall fun ζ ↦ by simp [mul_sub])
    rw [hsmul, Complex.ofRealCLM.integral_comp_comm hint_diff, hreal, map_zero]
  have hae_f := ae_eq_zero_of_forall_integral_poissonKernel_eq_zero hf_meas hf_bd hf_zero
  have hae_φ : ∀ᵐ ζ ∂unitCircleMeasure, φ ζ = c := hae_f.mono fun ζ hζ ↦ by
    have h0 : ((φ ζ - c : ℝ) : ℂ) = 0 := hζ
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
  obtain ⟨ζ₀, hζ₀⟩ := hae_φ.exists
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hs₀ : ζ₀ ∈ s
  · have hc1 : c = 1 := by simpa [φ, hs₀] using hζ₀.symm
    right
    rw [ae_eq_univ]
    have hsub : sᶜ ⊆ {ζ | ¬ φ ζ = c} := fun ζ hζ heq ↦ by
      have h0 : φ ζ = 0 := by simp [φ, show ζ ∉ s from hζ]
      linarith [show φ ζ = c from heq]
    exact measure_mono_null hsub (ae_iff.mp hae_φ)
  · have hc0 : c = 0 := by simpa [φ, hs₀] using hζ₀.symm
    left
    rw [ae_eq_empty]
    have hsub : s ⊆ {ζ | ¬ φ ζ = c} := fun ζ hζ heq ↦ by
      have h1 : φ ζ = 1 := by simp [φ, hζ]
      linarith [show φ ζ = c from heq]
    exact measure_mono_null hsub (ae_iff.mp hae_φ)

/-- **Ergodicity of non-automorphism elliptic inner functions (under standard Lean axioms)**:
every inner function
of elliptic Cowen type that is not an elliptic automorphism has a quasi-ergodic radial boundary
map with respect to `Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_of_elliptic {g : ℂ → ℂ} (hg : IsInnerFunction g)
    (hell : HasCowenType g .elliptic) (hnot : ¬ IsEllipticAut g) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure :=
  quasiErgodic_innerRadialMap_of_forall_hyperbolicDist_tendsto_zero hg fun _ hz _ hw ↦
    hyperbolicDist_iterate_tendsto_zero_of_elliptic hell hnot hz hw

/-- **Ergodicity of doubly parabolic inner functions (under standard Lean axioms)**: every inner
function of doubly
parabolic Cowen type has a quasi-ergodic radial boundary map with respect to
`Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_of_doublyParabolic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hdp : HasCowenType g .doublyParabolic) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure :=
  quasiErgodic_innerRadialMap_of_forall_hyperbolicDist_tendsto_zero hg fun _ hz _ hw ↦
    hyperbolicDist_iterate_tendsto_zero_of_doublyParabolic hg.differentiableOn hg.mapsTo hdp hz hw

private lemma ae_eq_const_of_quasiErgodic_real {T : ℂ → ℂ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hE : QuasiErgodic T μ) {u : ℂ → ℝ} (hu_meas : Measurable u) {M : ℝ} (hu_bd : ∀ x, |u x| ≤ M)
    (hinv : u ∘ T =ᵐ[μ] u) :
    ∃ c : ℝ, u =ᵐ[μ] fun _ ↦ c := by
  have hzero_one : ∀ t : ℝ, μ {x | u x ≤ t} = 0 ∨ μ {x | u x ≤ t} = 1 := fun t ↦ by
    refine hE.prob_eq_zero_or_one (measurableSet_le hu_meas measurable_const).nullMeasurableSet ?_
    exact hinv.mono fun x hx ↦ by
      change u (T x) = u x at hx
      simp only [mem_preimage, mem_ofPred_eq, hx]
  let S : Set ℝ := {t : ℝ | μ {x | u x ≤ t} = 1}
  have hSne : S.Nonempty := ⟨M, by
    have huniv : {x | u x ≤ M} = univ := eq_univ_of_forall fun x ↦ (le_abs_self _).trans (hu_bd x)
    simp [S, huniv]⟩
  have hSbdd : BddBelow S := ⟨-M - 1, fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    have hempty : {x | u x ≤ t} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      have hbd : -M ≤ u x := (abs_le.mp (hu_bd x)).1
      have hut : u x ≤ t := hx
      linarith
    have h0 : μ {x | u x ≤ t} = 0 := by simp [hempty]
    have h1 : μ {x | u x ≤ t} = 1 := ht
    exact zero_ne_one (h0.symm.trans h1)⟩
  set c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have hle_c : ∀ k : ℕ, ∀ᵐ x ∂μ, u x ≤ c + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨t, htS, htc⟩ :=
      Real.lt_sInf_add_pos hSne (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    have h1 : μ {x | u x ≤ t} = 1 := htS
    have hae_t : ∀ᵐ x ∂μ, u x ≤ t := by
      rw [ae_iff]
      have hcompl := prob_compl_eq_zero_iff (measurableSet_le hu_meas measurable_const) |>.mpr h1
      simpa [Set.compl_def] using hcompl
    exact hae_t.mono fun x hx ↦ hx.trans htc.le
  have hge_c : ∀ k : ℕ, ∀ᵐ x ∂μ, c - 1 / ((k : ℝ) + 1) < u x := fun k ↦ by
    have hnot : c - 1 / ((k : ℝ) + 1) ∉ S := fun hmem ↦ by
      have hle := csInf_le hSbdd hmem
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have h0 : μ {x | u x ≤ c - 1 / ((k : ℝ) + 1)} = 0 :=
      (hzero_one _).resolve_right hnot
    have hae_not : ∀ᵐ x ∂μ, ¬ (u x ≤ c - 1 / ((k : ℝ) + 1)) := by
      simpa [ae_iff] using h0
    exact hae_not.mono fun x hx ↦ lt_of_not_ge hx
  filter_upwards [ae_all_iff.mpr hle_c, ae_all_iff.mpr hge_c] with x hx1 hx2
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact (hx1 k).trans (by linarith)
  · exact le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [hx2 k]

private lemma not_quasiErgodic_of_exists_nonconst_invariant_bounded_holomorphic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {Φ : ℂ → ℂ}
    (hΦ : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) Φ)
    (hinv : ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hne : Φ z₁ ≠ Φ z₂) :
    ¬ QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  intro hE
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hcomp : innerRadialMap Φ ∘ innerRadialMap g =ᵐ[unitCircleMeasure] innerRadialMap Φ := by
    have h1 := (hg.ae_innerRadialMap_comp hΦ).symm
    have h2 : innerRadialMap (Φ ∘ g) = innerRadialMap Φ := innerRadialMap_congr_ball hinv
    rwa [h2] at h1
  rcases hΦ with ⟨hΦ_diff, M, hM0, hM⟩
  have hmeas_Φ : Measurable (innerRadialMap Φ) := measurable_innerRadialMap hΦ_diff.continuousOn
  have hbd_Φ : ∀ ξ, ‖innerRadialMap Φ ξ‖ ≤ M := norm_innerRadialMap_le hM0 hM
  obtain ⟨cRe, hcRe⟩ := ae_eq_const_of_quasiErgodic_real hE
    (Complex.continuous_re.measurable.comp hmeas_Φ)
    (fun ξ ↦ (Complex.abs_re_le_norm _).trans (hbd_Φ ξ))
    (hcomp.mono fun ξ hξ ↦ congrArg Complex.re hξ)
  obtain ⟨cIm, hcIm⟩ := ae_eq_const_of_quasiErgodic_real hE
    (Complex.continuous_im.measurable.comp hmeas_Φ)
    (fun ξ ↦ (Complex.abs_im_le_norm _).trans (hbd_Φ ξ))
    (hcomp.mono fun ξ hξ ↦ congrArg Complex.im hξ)
  let c : ℂ := ⟨cRe, cIm⟩
  have hc_ae : innerRadialMap Φ =ᵐ[unitCircleMeasure] fun _ ↦ c := by
    filter_upwards [hcRe, hcIm] with ξ h1 h2
    exact Complex.ext h1 h2
  have heval : ∀ z ∈ ball (0 : ℂ) 1, Φ z = c := fun z hz ↦ by
    rw [eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn ⟨hΦ_diff, M, hM0, hM⟩ hz]
    have hcongr : (fun ξ ↦ poissonKernel 0 z ξ • innerRadialMap Φ ξ) =ᵐ[unitCircleMeasure]
        fun ξ ↦ poissonKernel 0 z ξ • c :=
      hc_ae.mono fun ξ hξ ↦ by simp [hξ]
    rw [integral_congr_ae hcongr, integral_smul_const, integral_poissonKernel_unitCircleMeasure hz,
      one_smul]
  exact hne ((heval z₁ hz₁).trans (heval z₂ hz₂).symm)

private lemma complex_log_ofReal_mul_of_im_pos {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : 0 < w.im) :
    Complex.log ((l : ℂ) * w) = (Real.log l : ℂ) + Complex.log w := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, norm_mul,
      Complex.norm_of_nonneg hl.le]
    exact Real.log_mul hl.ne' (norm_ne_zero_iff.mpr hw0)
  · simp [Complex.log_im, Complex.arg_ofReal_mul hl w]

/-- **Non-ergodicity of hyperbolic inner functions (under standard Lean axioms)**: every inner
function of hyperbolic
Cowen type has a non-quasi-ergodic radial boundary map with respect to `Complex.unitCircleMeasure`.
-/
theorem IsInnerFunction.not_quasiErgodic_innerRadialMap_of_hyperbolic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hhyp : HasCowenType g .hyperbolic) :
    ¬ QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  obtain ⟨l, hl, hm⟩ := hasCowenType_hyperbolic_iff.mp hhyp
  obtain ⟨V, hmV⟩ := hasCowenModel_iff.mp hm
  obtain ⟨hV, ψ, hψ_diff, hψ_maps, _, hψV, hsemi⟩ := hasCowenModelFor_iff.mp hmV
  have hlogl : 0 < Real.log l := Real.log_pos hl
  have hlogl_c : ((Real.log l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogl.ne'
  let Φ : ℂ → ℂ := fun z ↦
    Complex.exp ((2 * (π : ℂ) * I / (Real.log l : ℂ)) * Complex.log (ψ z))
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hslit : ψ z ∈ Complex.slitPlane := Or.inr (hψ_maps hz).ne'
    have hlog_at : DifferentiableAt ℂ (fun u ↦ Complex.log (ψ u)) z :=
      (Complex.differentiableAt_log hslit).comp z
        (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz))
    exact (hlog_at.const_mul _).cexp.differentiableWithinAt
  have hΦ_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖Φ z‖ ≤ 1 := fun z hz ↦ by
    have harg_nn : 0 ≤ Complex.arg (ψ z) := Complex.arg_nonneg_iff.mpr (hψ_maps hz).le
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.mpr ?_
    have hre : ((2 * (π : ℂ) * I / (Real.log l : ℂ)) * Complex.log (ψ z)).re =
        -(2 * π / Real.log l) * Complex.arg (ψ z) := by
      have hfactor : (2 * (π : ℂ) * I / (Real.log l : ℂ)) =
          (((2 * π / Real.log l : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [hfactor, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul]
      simp [Complex.log_im]
    rw [hre]
    have hpos : 0 ≤ 2 * π / Real.log l := by positivity
    nlinarith
  have hΦ_inv : ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z := fun z hz ↦ by
    dsimp only [Φ]
    rw [hsemi z hz, complex_log_ofReal_mul_of_im_pos (by linarith) (hψ_maps hz), mul_add,
      Complex.exp_add]
    have hterm : (2 * (π : ℂ) * I / (Real.log l : ℂ)) * (Real.log l : ℂ) = 2 * (π : ℂ) * I :=
      div_mul_cancel₀ _ hlogl_c
    rw [hterm, Complex.exp_two_pi_mul_I, one_mul]
  obtain ⟨w₀, v₀, hv₀V, rfl⟩ := hψV.isAbsorbingDomain.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hψV.isAbsorbingDomain.isOpen (ψ v₀)
    (mem_image_of_mem ψ hv₀V)
  have hw₀_pos : 0 < ‖ψ v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have him := hψ_maps (hV.isAbsorbingDomain.subset hv₀V)
    simp [h0] at him
  set t : ℝ := min (r / (2 * ‖ψ v₀‖)) ((l - 1) / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by linarith)
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_lt_l : 1 + t < l := by
    have : t ≤ (l - 1) / 2 := min_le_right _ _
    linarith
  have hw₁_mem : ((1 + t : ℝ) : ℂ) * ψ v₀ ∈ ψ '' V := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm,
      show ((1 + t : ℝ) : ℂ) * ψ v₀ - ψ v₀ = (t : ℂ) * ψ v₀ by push_cast; ring,
      norm_mul, Complex.norm_of_nonneg ht_pos.le]
    have hle : t ≤ r / (2 * ‖ψ v₀‖) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle hw₀_pos.le
    rw [div_mul_eq_mul_div,
      show r * ‖ψ v₀‖ / (2 * ‖ψ v₀‖) = r / 2 by field_simp [hw₀_pos.ne']] at hmul
    linarith
  obtain ⟨v₁, hv₁V, hv₁_eq⟩ := hw₁_mem
  have hne : Φ v₁ ≠ Φ v₀ := by
    intro heq
    have hlog1 : Complex.log (ψ v₁) = (Real.log (1 + t) : ℂ) + Complex.log (ψ v₀) := by
      rw [hv₁_eq]
      exact complex_log_ofReal_mul_of_im_pos h1t_pos (hψ_maps (hV.isAbsorbingDomain.subset hv₀V))
    have hprod : Complex.exp ((2 * (π : ℂ) * I / (Real.log l : ℂ)) * (Real.log (1 + t) : ℂ)) *
        Φ v₀ = 1 * Φ v₀ := by
      calc Complex.exp ((2 * (π : ℂ) * I / (Real.log l : ℂ)) * (Real.log (1 + t) : ℂ)) * Φ v₀
          = Φ v₁ := by dsimp only [Φ]; rw [hlog1, mul_add, Complex.exp_add]
        _ = 1 * Φ v₀ := by rw [one_mul, heq]
    have hexp1 : Complex.exp ((2 * (π : ℂ) * I / (Real.log l : ℂ)) * (Real.log (1 + t) : ℂ)) = 1 :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) hprod
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hratio_eq : (Real.log (1 + t) / Real.log l : ℝ) = (n : ℝ) := by
      have hc : (((Real.log (1 + t) / Real.log l : ℝ) : ℂ)) * (2 * (π : ℂ) * I) =
          (n : ℂ) * (2 * (π : ℂ) * I) := by
        convert hn using 1
        push_cast; ring
      have h2piI : (2 : ℂ) * (π : ℂ) * I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      exact_mod_cast mul_right_cancel₀ h2piI hc
    have hpos_r : 0 < Real.log (1 + t) / Real.log l :=
      div_pos (Real.log_pos (by linarith)) hlogl
    have hlt1_r : Real.log (1 + t) / Real.log l < 1 :=
      (div_lt_one hlogl).mpr (Real.log_lt_log h1t_pos h1t_lt_l)
    rw [hratio_eq] at hpos_r hlt1_r
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hpos_r
    have hn1 : n < (1 : ℤ) := by exact_mod_cast hlt1_r
    omega
  exact not_quasiErgodic_of_exists_nonconst_invariant_bounded_holomorphic hg
    ⟨hΦ_diff, 1, zero_le_one, hΦ_bd⟩ hΦ_inv (hV.isAbsorbingDomain.subset hv₁V)
    (hV.isAbsorbingDomain.subset hv₀V) hne

/-- **Non-ergodicity of simply parabolic inner functions (under standard Lean axioms)**: every
inner function of
simply parabolic Cowen type has a non-quasi-ergodic radial boundary map with respect to
`Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.not_quasiErgodic_innerRadialMap_of_simplyParabolic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hsp : HasCowenType g .simplyParabolic) :
    ¬ QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  obtain ⟨s, hs, hm⟩ := hasCowenType_simplyParabolic_iff.mp hsp
  obtain ⟨V, hmV⟩ := hasCowenModel_iff.mp hm
  obtain ⟨hV, ψ, hψ_diff, hψ_maps, _, hψV, hsemi⟩ := hasCowenModelFor_iff.mp hmV
  let Φ : ℂ → ℂ := fun z ↦ Complex.exp (2 * (π : ℂ) * I * ψ z)
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) :=
    ((differentiableOn_const _).mul hψ_diff).cexp
  have hΦ_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖Φ z‖ ≤ 1 := fun z hz ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.mpr ?_
    have hre : (2 * (π : ℂ) * I * ψ z).re = -(2 * π * (ψ z).im) := by
      have hfactor : (2 * (π : ℂ) * I * ψ z) = (((2 * π : ℝ) : ℂ) * (I * ψ z)) := by
        push_cast; ring
      rw [hfactor, Complex.re_ofReal_mul, Complex.I_mul]
      simp
    rw [hre]
    have him : 0 < (ψ z).im := hψ_maps hz
    nlinarith [Real.pi_pos]
  have hΦ_inv : ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z := fun z hz ↦ by
    dsimp only [Φ]
    rw [hsemi z hz, mul_add, Complex.exp_add]
    rcases hs with rfl | rfl
    · simp [Complex.exp_two_pi_mul_I]
    · simp [show 2 * (π : ℂ) * I * (-1 : ℂ) = -(2 * (π : ℂ) * I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I]
  obtain ⟨w₀, v₀, hv₀V, rfl⟩ := hψV.isAbsorbingDomain.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hψV.isAbsorbingDomain.isOpen (ψ v₀)
    (mem_image_of_mem ψ hv₀V)
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hw₁_mem : ψ v₀ + (δ : ℂ) ∈ ψ '' V := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨v₁, hv₁V, hv₁_eq⟩ := hw₁_mem
  have hne : Φ v₁ ≠ Φ v₀ := by
    intro heq
    have hprod : Complex.exp (2 * (π : ℂ) * I * (δ : ℂ)) * Φ v₀ = 1 * Φ v₀ := by
      calc Complex.exp (2 * (π : ℂ) * I * (δ : ℂ)) * Φ v₀
          = Φ v₀ * Complex.exp (2 * (π : ℂ) * I * (δ : ℂ)) := mul_comm _ _
        _ = Φ v₁ := by dsimp only [Φ]; rw [hv₁_eq, mul_add, Complex.exp_add]
        _ = 1 * Φ v₀ := by rw [one_mul, heq]
    have hexp1 : Complex.exp (2 * (π : ℂ) * I * (δ : ℂ)) = 1 :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) hprod
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2piI : (2 : ℂ) * (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hδ_eq : (δ : ℝ) = (n : ℝ) := by
      have hc : (δ : ℂ) * (2 * (π : ℂ) * I) = (n : ℂ) * (2 * (π : ℂ) * I) := by
        simpa only [mul_comm (δ : ℂ)] using hn
      exact_mod_cast mul_right_cancel₀ h2piI hc
    rw [hδ_eq] at hδ_pos hδ_lt1
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hδ_pos
    have hn1 : n < (1 : ℤ) := by exact_mod_cast hδ_lt1
    omega
  exact not_quasiErgodic_of_exists_nonconst_invariant_bounded_holomorphic hg
    ⟨hΦ_diff, 1, zero_le_one, hΦ_bd⟩ hΦ_inv (hV.isAbsorbingDomain.subset hv₁V)
    (hV.isAbsorbingDomain.subset hv₀V) hne

/-! ### Section 3: standard Lean axioms Simply Parabolic Summability & Borel–Cantelli
Dissipativity -/

private lemma iterate_add_const_real (s : ℝ) :
    ∀ n : ℕ, ∀ w : ℂ, (fun u : ℂ ↦ u + (s : ℂ))^[n] w = w + (n : ℂ) * (s : ℂ)
  | 0, _ => by simp
  | n + 1, w => by
      rw [Function.iterate_succ_apply', iterate_add_const_real s n w]
      push_cast; ring

private lemma iterate_semiconjOn_ball_add {g ψ : ℂ → ℂ} {s : ℝ}
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hs : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = ψ z + (s : ℂ)) :
    ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1, ψ (g^[n] z) = ψ z + (n : ℂ) * (s : ℂ)
  | 0, _, _ => by simp
  | n + 1, z, hz => by
      rw [Function.iterate_succ_apply', hs _ (hmaps.iterate n hz),
        iterate_semiconjOn_ball_add hmaps hs n z hz]
      push_cast; ring

/-- **Quadratic radial decay and summability for simply parabolic self-maps (in Lean with standard
axioms)**: for
every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` of simply parabolic Cowen type and every
`z ∈ ball 0 1`, `∑ (1 - ‖g^[n] z‖)` converges. -/
theorem summable_one_sub_norm_iterate_of_simplyParabolic {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hsp : HasCowenType g .simplyParabolic) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) := by
  obtain ⟨s, hs, hm⟩ := hasCowenType_simplyParabolic_iff.mp hsp
  obtain ⟨V, hmV⟩ := hasCowenModel_iff.mp hm
  obtain ⟨_, ψ, hψ_diff, hψ_maps, _, _, hsemi⟩ := hasCowenModelFor_iff.mp hmV
  let cay : ℂ → ℂ := fun w ↦ (w - I) / (w + I)
  have hcay_diff : DifferentiableOn ℂ cay {w : ℂ | 0 < w.im} :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le
  have hcay_maps : MapsTo cay {w : ℂ | 0 < w.im} (ball 0 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hcomp_diff : DifferentiableOn ℂ (cay ∘ ψ) (ball 0 1) := hcay_diff.comp hψ_diff hψ_maps
  have hcomp_maps : MapsTo (cay ∘ ψ) (ball 0 1) (ball 0 1) := hcay_maps.comp hψ_maps
  set y₀ : ℝ := (ψ z).im
  have hy₀_pos : 0 < y₀ := hψ_maps hz
  set C : ℝ := 4 * y₀ ^ 2 * Real.exp (2 * TauCeti.hyperbolicDist z 0)
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ n : ℕ, 1 - ‖g^[n] z‖ ≤ C * (1 / ((n : ℝ) ^ 2)) + (if n = 0 then 1 else 0) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Function.iterate_zero, id_eq, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, mul_zero, ↓reduceIte, zero_add]
      linarith [norm_nonneg z]
    · simp only [hn0, ↓reduceIte, add_zero]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hgn : g^[n] z ∈ ball (0 : ℂ) 1 := hmaps.iterate n hz
      have h1gn : 0 < 1 - ‖g^[n] z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hgn)
      have hψn : ψ (g^[n] z) = ψ z + (n : ℂ) * (s : ℂ) :=
        iterate_semiconjOn_ball_add hmaps hsemi n z hz
      set w₀ : ℍ := ⟨ψ z, hy₀_pos⟩
      set wn : ℍ := ⟨ψ (g^[n] z), hψ_maps hgn⟩
      have hwn_im : wn.im = y₀ := by
        change (ψ (g^[n] z)).im = y₀
        rw [hψn]
        simp [y₀]
      have hdist_coe : dist (wn : ℂ) (w₀ : ℂ) = (n : ℝ) := by
        change dist (ψ (g^[n] z)) (ψ z) = (n : ℝ)
        rw [hψn, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs]
        rcases hs with rfl | rfl <;> simp
      have hcosh : (n : ℝ) ^ 2 / (2 * y₀ ^ 2) ≤ Real.exp (dist wn w₀) := by
        have hc := UpperHalfPlane.cosh_dist wn w₀
        rw [hdist_coe, hwn_im] at hc
        have hce : Real.cosh (dist wn w₀) ≤ Real.exp (dist wn w₀) := by
          rw [Real.cosh_eq]
          have hle : Real.exp (-(dist wn w₀)) ≤ Real.exp (dist wn w₀) :=
            Real.exp_le_exp.mpr (by linarith [dist_nonneg (x := wn) (y := w₀)])
          linarith
        have hsq : 2 * y₀ * w₀.im = 2 * y₀ ^ 2 := by change 2 * y₀ * y₀ = 2 * y₀ ^ 2; ring
        rw [hsq] at hc
        linarith
      have hsp : dist wn w₀ ≤ 2 * TauCeti.hyperbolicDist (g^[n] z) z := by
        rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
        exact mul_le_mul_of_nonneg_left
          (TauCeti.hyperbolicDist_map_le hcomp_diff hcomp_maps hgn hz) two_pos.le
      have htri : TauCeti.hyperbolicDist (g^[n] z) z ≤
          TauCeti.hyperbolicDist (g^[n] z) 0 + TauCeti.hyperbolicDist z 0 := by
        have h1 := TauCeti.hyperbolicDist_triangle hgn hz (mem_ball_self one_pos)
        rw [TauCeti.hyperbolicDist_comm (0 : ℂ) z] at h1
        linarith
      have hexp_bound : (n : ℝ) ^ 2 / (2 * y₀ ^ 2) ≤
          2 * Real.exp (2 * TauCeti.hyperbolicDist z 0) / (1 - ‖g^[n] z‖) := by
        calc (n : ℝ) ^ 2 / (2 * y₀ ^ 2)
            ≤ Real.exp (dist wn w₀) := hcosh
          _ ≤ Real.exp (2 * TauCeti.hyperbolicDist (g^[n] z) 0 +
                2 * TauCeti.hyperbolicDist z 0) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = ((1 + ‖g^[n] z‖) / (1 - ‖g^[n] z‖)) * Real.exp (2 * TauCeti.hyperbolicDist z 0) := by
              rw [Real.exp_add, exp_two_mul_hyperbolicDist_zero hgn]
          _ ≤ (2 / (1 - ‖g^[n] z‖)) * Real.exp (2 * TauCeti.hyperbolicDist z 0) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith [mem_ball_zero_iff.mp hgn]) h1gn.le)
                (Real.exp_pos _).le
          _ = 2 * Real.exp (2 * TauCeti.hyperbolicDist z 0) / (1 - ‖g^[n] z‖) := by ring
      have hmul := (le_div_iff₀ h1gn).mp hexp_bound
      have hdiv2 : (n : ℝ) ^ 2 * (1 - ‖g^[n] z‖) ≤ C := by
        have h1 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 2 * y₀ ^ 2 by positivity)
        have h2 : (n : ℝ) ^ 2 / (2 * y₀ ^ 2) * (1 - ‖g^[n] z‖) * (2 * y₀ ^ 2) =
            (n : ℝ) ^ 2 * (1 - ‖g^[n] z‖) := by
          field_simp [hy₀_pos.ne']
        rw [h2] at h1
        dsimp only [C]
        linarith
      have h3 : 1 - ‖g^[n] z‖ ≤ C / (n : ℝ) ^ 2 :=
        (le_div_iff₀ (pow_pos hn_pos 2)).mpr (by linarith)
      simpa only [mul_one_div] using h3
  have hsum_rhs : Summable (fun n : ℕ ↦ C * (1 / ((n : ℝ) ^ 2)) + (if n = 0 then 1 else 0)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C).add
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn])
  exact Summable.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hmaps.iterate n hz)).le) hbound hsum_rhs

private lemma measure_frequently_eq_zero_of_summable_bound {s : ℕ → Set ℂ} {C : ℕ → ℝ}
    (hC_nn : ∀ n, 0 ≤ C n) (hC_sum : Summable C)
    (hle : ∀ n, unitCircleMeasure (s n) ≤ ENNReal.ofReal (C n)) :
    unitCircleMeasure {ξ : ℂ | ∃ᶠ n in atTop, ξ ∈ s n} = 0 := by
  have heq : {ξ : ℂ | ∃ᶠ n in atTop, ξ ∈ s n} = ⋂ N : ℕ, ⋃ n ≥ N, s n := by
    ext ξ
    simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion, exists_prop]
  rw [heq]
  have hle_tail : ∀ N : ℕ, unitCircleMeasure (⋂ M : ℕ, ⋃ n ≥ M, s n) ≤
      ENNReal.ofReal (∑' n : ℕ, C (N + n)) := fun N ↦ by
    have hsub : (⋂ M : ℕ, ⋃ n ≥ M, s n) ⊆ ⋃ n : ℕ, s (N + n) := fun ξ hξ ↦ by
      obtain ⟨m, hm, hξm⟩ := mem_iUnion₂.mp (mem_iInter.mp hξ N)
      exact mem_iUnion.mpr ⟨m - N, by rwa [Nat.add_sub_of_le hm]⟩
    calc unitCircleMeasure (⋂ M : ℕ, ⋃ n ≥ M, s n)
        ≤ unitCircleMeasure (⋃ n : ℕ, s (N + n)) := measure_mono hsub
      _ ≤ ∑' n : ℕ, unitCircleMeasure (s (N + n)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C (N + n)) :=
          tsum_le_tsum (fun n ↦ hle (N + n))
      _ = ENNReal.ofReal (∑' n : ℕ, C (N + n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hC_nn (N + n))
            (hC_sum.comp_injective (add_right_injective N))).symm
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (∑' n : ℕ, C (N + n))) atTop (𝓝 0) := by
    have htail_zero : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, C (N + n)) atTop (𝓝 0) := by
      have hpart : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, C n) - ∑ k ∈ Finset.range N, C k)
          atTop (𝓝 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := ∑' n : ℕ, C n)).sub hC_sum.hasSum.tendsto_sum_nat
      refine hpart.congr fun N ↦ ?_
      have hsplit := hC_sum.sum_add_tsum_nat_add N
      simp_rw [add_comm _ N] at hsplit
      linarith
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htail_zero
  exact le_antisymm (ge_of_tendsto' htend hle_tail) bot_le

/-- **Borel–Cantelli boundary convergence (under standard Lean axioms)**: if `g` is an inner
function whose origin
orbit converges to `p` with `∑ (1 - ‖g^[n] 0‖) < ∞`, then for `unitCircleMeasure`-almost every
`ξ`, the forward boundary orbit `(innerRadialMap g)^[n] ξ` converges to `p`. -/
theorem IsInnerFunction.ae_tendsto_denjoyWolff_of_summable {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {p : ℂ} (hconv : Tendsto (fun n : ℕ ↦ g^[n] 0) atTop (𝓝 p))
    (hsum : Summable (fun n : ℕ ↦ 1 - ‖g^[n] 0‖)) :
    ∀ᵐ ξ ∂unitCircleMeasure, Tendsto (fun n : ℕ ↦ (innerRadialMap g)^[n] ξ) atTop (𝓝 p) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have houtside : ∀ ε : ℝ, 0 < ε →
      unitCircleMeasure {ξ : ℂ | ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ (ball p ε)ᶜ} = 0 := by
    intro ε hε
    let A : Set ℂ := (ball p ε)ᶜ
    have hAm : MeasurableSet A := isOpen_ball.measurableSet.compl
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv (ε / 2) (half_pos hε))
    let C : ℕ → ℝ := fun n ↦ if n < N then 1 else (8 / ε ^ 2) * (1 - ‖g^[n] 0‖)
    have hC_nn : ∀ n, 0 ≤ C n := fun n ↦ by
      dsimp only [C]
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg (by positivity)
          (sub_nonneg.mpr (mem_ball_zero_iff.mp (hg.mapsTo.iterate n (mem_ball_self one_pos))).le)
    have hC_sum : Summable C := by
      refine Summable.of_nonneg_of_le hC_nn (fun n ↦ ?_)
        ((hsum.mul_left (8 / ε ^ 2)).add
          (summable_of_ne_finset_zero (f := fun n ↦ if n < N then (1 : ℝ) else 0)
            (s := Finset.range N) fun n hn ↦ by
              simp only [Finset.mem_range, not_lt] at hn
              exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)))
      dsimp only [C]
      split_ifs with hlt
      · have hnn : 0 ≤ 8 / ε ^ 2 * (1 - ‖g^[n] 0‖) := mul_nonneg (by positivity)
          (sub_nonneg.mpr (mem_ball_zero_iff.mp (hg.mapsTo.iterate n (mem_ball_self one_pos))).le)
        linarith
      · linarith
    refine measure_frequently_eq_zero_of_summable_bound (s := fun n ↦ (innerRadialMap g)^[n] ⁻¹' A)
      hC_nn hC_sum fun n ↦ ?_
    by_cases hlt : n < N
    · simp only [C, hlt, ↓reduceIte, ENNReal.ofReal_one]
      exact prob_le_one
    · simp only [C, hlt, ↓reduceIte]
      have hge : N ≤ n := not_lt.mp hlt
      have hmap_eq : unitCircleMeasure ((innerRadialMap g)^[n] ⁻¹' A) =
          diskHarmonicMeasure (g^[n] 0) A := by
        have hpre : (innerRadialMap g)^[n] ⁻¹' A =ᵐ[unitCircleMeasure]
            (innerRadialMap (g^[n])) ⁻¹' A :=
          (hg.ae_innerRadialMap_iterate n).symm.mono fun ξ hξ ↦ by simp [hξ]
        rw [measure_congr hpre, ← Measure.map_apply (hg.iterate n).measurable_innerRadialMap hAm,
          (hg.iterate n).map_innerRadialMap_unitCircleMeasure]
      rw [hmap_eq, diskHarmonicMeasure_def, withDensity_apply _ hAm]
      calc ∫⁻ ζ in A, ENNReal.ofReal (poissonKernel 0 (g^[n] 0) ζ) ∂unitCircleMeasure
          ≤ ∫⁻ _ in A, ENNReal.ofReal ((8 / ε ^ 2) * (1 - ‖g^[n] 0‖)) ∂unitCircleMeasure := by
            refine setLIntegral_mono_ae' hAm ?_
            filter_upwards [ae_mem_unitCircleSet] with ζ hζ hζA
            refine ENNReal.ofReal_le_ofReal ?_
            have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
            have hgn_lt : ‖g^[n] 0‖ < 1 :=
              mem_ball_zero_iff.mp (hg.mapsTo.iterate n (mem_ball_self one_pos))
            have hd_ge : ε / 2 ≤ ‖ζ - g^[n] 0‖ := by
              have h1 : ε ≤ dist ζ p := by
                simpa [A, mem_compl_iff, mem_ball, not_lt] using hζA
              rw [dist_eq_norm] at h1
              have h2 : dist (g^[n] 0) p < ε / 2 := hN n hge
              have h3 := dist_triangle ζ (g^[n] 0) p
              rw [dist_eq_norm, dist_eq_norm] at h3
              linarith
            have hsq_ge : (ε / 2) ^ 2 ≤ ‖ζ - g^[n] 0‖ ^ 2 :=
              (sq_le_sq₀ (half_pos hε).le (norm_nonneg _)).mpr hd_ge
            rw [poissonKernel_def, sub_zero, sub_zero, hζ1, one_pow]
            calc (1 - ‖g^[n] 0‖ ^ 2) / ‖ζ - g^[n] 0‖ ^ 2
                ≤ (1 - ‖g^[n] 0‖ ^ 2) / (ε / 2) ^ 2 :=
                  div_le_div_of_nonneg_left
                    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hgn_lt).le
                    (sq_pos_of_pos (half_pos hε)) hsq_ge
              _ ≤ (2 * (1 - ‖g^[n] 0‖)) / (ε / 2) ^ 2 := by
                  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                  have h1 : 1 - ‖g^[n] 0‖ ^ 2 = (1 + ‖g^[n] 0‖) * (1 - ‖g^[n] 0‖) := by ring
                  rw [h1]
                  nlinarith [sub_pos.mpr hgn_lt]
              _ = 8 / ε ^ 2 * (1 - ‖g^[n] 0‖) := by field_simp [hε.ne']; ring
        _ = ENNReal.ofReal ((8 / ε ^ 2) * (1 - ‖g^[n] 0‖)) * unitCircleMeasure A := by
            simp
        _ ≤ ENNReal.ofReal ((8 / ε ^ 2) * (1 - ‖g^[n] 0‖)) * 1 := by
            gcongr; exact prob_le_one
        _ = ENNReal.ofReal ((8 / ε ^ 2) * (1 - ‖g^[n] 0‖)) := mul_one _
  have hall : ∀ k : ℕ, ∀ᵐ ξ ∂unitCircleMeasure,
      ∀ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ ball p (1 / ((k : ℝ) + 1)) := fun k ↦ by
    have h0 := houtside (1 / ((k : ℝ) + 1)) (by positivity)
    have hset : {ξ : ℂ | ¬ ¬ (∃ᶠ n in atTop,
          (innerRadialMap g)^[n] ξ ∈ (ball p (1 / ((k : ℝ) + 1)))ᶜ)} =
        {ξ : ℂ | ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ (ball p (1 / ((k : ℝ) + 1)))ᶜ} := by
      ext ξ; simp only [mem_ofPred_eq, not_not]
    have hae : ∀ᵐ ξ ∂unitCircleMeasure,
        ¬ (∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ (ball p (1 / ((k : ℝ) + 1)))ᶜ) := by
      rw [ae_iff, hset]; exact h0
    exact hae.mono fun ξ hξ ↦ by
      rw [Filter.not_frequently] at hξ
      exact hξ.mono fun n hn ↦ by simpa [mem_compl_iff] using hn
  refine (ae_all_iff.mpr hall).mono fun ξ hξ ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hξ k)
  exact ⟨N, fun n hn ↦ (mem_ball.mp (hN n hn)).trans hk⟩

/-- **Divergence is necessary for conservativity (under standard Lean axioms)**: if `g` is an
inner function whose
radial boundary map `innerRadialMap g` is conservative with respect to `Complex.unitCircleMeasure`,
then `∑ (1 - ‖g^[n] z‖)` diverges for every `z ∈ ball 0 1`. -/
theorem IsInnerFunction.not_summable_one_sub_norm_iterate_of_conservative {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hC : Conservative (innerRadialMap g) unitCircleMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) := by
  intro hsum_z
  have hsum0 : Summable (fun n : ℕ ↦ 1 - ‖g^[n] 0‖) :=
    (summable_one_sub_norm_iterate_iff hg.differentiableOn hg.mapsTo
      (mem_ball_self one_pos) hz).mpr hsum_z
  by_cases hfix : ∃ z₀ ∈ ball (0 : ℂ) 1, g z₀ = z₀
  · obtain ⟨z₀, hz₀, hgz₀⟩ := hfix
    have hsum_z₀ : Summable (fun n : ℕ ↦ 1 - ‖g^[n] z₀‖) :=
      (summable_one_sub_norm_iterate_iff hg.differentiableOn hg.mapsTo hz₀ hz).mpr hsum_z
    have hconst : (fun n : ℕ ↦ 1 - ‖g^[n] z₀‖) = fun _ ↦ 1 - ‖z₀‖ := by
      ext n; rw [(Function.IsFixedPt.iterate hgz₀ n).eq]
    rw [hconst] at hsum_z₀
    have h0 := hsum_z₀.tendsto_atTop_zero
    have heq : 1 - ‖z₀‖ = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    linarith [mem_ball_zero_iff.mp hz₀]
  · push Not at hfix
    have hnot : ¬ IsEllipticAut g := fun hell ↦ by
      obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp hell
      exact hfix z₀ hz₀ hgz₀
    rcases exists_fixedPt_or_denjoy_wolff_sphere hg.differentiableOn hg.mapsTo hnot with
      ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, p, ⟨hp, hconv, _, _, _, _, _⟩, _⟩
    · exact hfix z₀ hz₀ hgz₀
    · have hae_p := hg.ae_tendsto_denjoyWolff_of_summable
        (hconv.tendsto_at (mem_ball_self one_pos)) hsum0
      let A : Set ℂ := ball (-p) (1 / 2)
      have hAm : MeasurableSet A := isOpen_ball.measurableSet
      have hneg_p : -p ∈ unitCircleSet := by
        rw [mem_unitCircleSet_iff, norm_neg, mem_sphere_zero_iff_norm.mp hp]
      have hA_pos : 0 < unitCircleMeasure A := unitCircleMeasure_ball_pos hneg_p (by norm_num)
      have hrec : unitCircleMeasure
          (A ∩ {ξ : ℂ | ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ A}) = unitCircleMeasure A :=
        hC.measure_inter_frequently_image_mem_eq hAm.nullMeasurableSet
      have hdisj : ∀ᵐ ξ ∂unitCircleMeasure,
          ¬ (∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ A) := by
        refine hae_p.mono fun ξ hξ hfreq ↦ ?_
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hξ (1 / 2) (by norm_num)
        obtain ⟨n, hnN, hnA⟩ := frequently_atTop.mp hfreq N
        have h1 : dist ((innerRadialMap g)^[n] ξ) p < 1 / 2 := hN n hnN
        have h2 : dist ((innerRadialMap g)^[n] ξ) (-p) < 1 / 2 := mem_ball.mp hnA
        have h3 : dist p (-p) ≤ dist p ((innerRadialMap g)^[n] ξ) +
            dist ((innerRadialMap g)^[n] ξ) (-p) := dist_triangle _ _ _
        rw [dist_comm p ((innerRadialMap g)^[n] ξ)] at h3
        have hp2 : dist p (-p) = 2 := by
          rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat,
            mem_sphere_zero_iff_norm.mp hp, mul_one]
        linarith
      have hset : {ξ : ℂ | ¬ ¬ (∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ A)} =
          {ξ : ℂ | ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ A} := by
        ext ξ; simp only [mem_ofPred_eq, not_not]
      have hnull : unitCircleMeasure {ξ : ℂ | ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ A} = 0 := by
        rw [← hset, ← ae_iff]; exact hdisj
      have hzero : unitCircleMeasure
          (A ∩ {ξ : ℂ | ∃ᶠ n in atTop, (innerRadialMap g)^[n] ξ ∈ A}) = 0 :=
        measure_mono_null inter_subset_right hnull
      rw [hrec] at hzero
      exact hA_pos.ne' hzero

/-- **Non-conservativity of hyperbolic inner functions (under standard Lean axioms)**. -/
theorem IsInnerFunction.not_conservative_innerRadialMap_of_hyperbolic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hhyp : HasCowenType g .hyperbolic) :
    ¬ Conservative (innerRadialMap g) unitCircleMeasure := fun hC ↦
  hg.not_summable_one_sub_norm_iterate_of_conservative hC (mem_ball_self one_pos)
    (summable_one_sub_norm_iterate_of_hyperbolic hg.differentiableOn hg.mapsTo hhyp
      (mem_ball_self one_pos))

/-- **Non-conservativity of simply parabolic inner functions (under standard Lean axioms)**. -/
theorem IsInnerFunction.not_conservative_innerRadialMap_of_simplyParabolic {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hsp : HasCowenType g .simplyParabolic) :
    ¬ Conservative (innerRadialMap g) unitCircleMeasure := fun hC ↦
  hg.not_summable_one_sub_norm_iterate_of_conservative hC (mem_ball_self one_pos)
    (summable_one_sub_norm_iterate_of_simplyParabolic hg.mapsTo hsp (mem_ball_self one_pos))

end StandardAxiomsFoundations

/-! ### Section 4: Unmarked Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/


section StandardAxiomsWitnesses

/-- **Under standard Lean axioms, elliptic base case**: the squaring map `z ↦ z ^ 2` is a
non-automorphism elliptic
inner function whose radial boundary map is both conservative and quasi-ergodic with respect to
`Complex.unitCircleMeasure`. -/
theorem isInnerFunction_sq_elliptic_conservative_quasiErgodic :
    let g : ℂ → ℂ := fun z ↦ z ^ 2
    IsInnerFunction g ∧ HasCowenType g .elliptic ∧ ¬ IsEllipticAut g ∧
      Conservative (innerRadialMap g) unitCircleMeasure ∧
      QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  dsimp only
  have hg : IsInnerFunction (fun z : ℂ ↦ z ^ 2) := isInnerFunction_pow (by norm_num)
  have hell : HasCowenType (fun z : ℂ ↦ z ^ 2) .elliptic :=
    hasCowenType_elliptic_iff.mpr
      ⟨hg.differentiableOn, hg.mapsTo, 0, mem_ball_self one_pos, by norm_num⟩
  have hnot : ¬ IsEllipticAut (fun z : ℂ ↦ z ^ 2) := by
    intro haut
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp haut
    have hderiv := (isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one
      hg.differentiableOn hg.mapsTo).mp haut
    obtain ⟨w, hw, hgw, hdw⟩ := hderiv
    have hw0 : w = 0 := by
      have hfac : w * (w - 1) = 0 := by linear_combination hgw
      rcases mul_eq_zero.mp hfac with rfl | h1
      · rfl
      · exfalso
        have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [sub_eq_zero.mp h1, norm_one] at hnorm
        exact lt_irrefl 1 hnorm
    subst hw0
    have hd0 : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
      simp
    rw [hd0, norm_zero] at hdw
    norm_num at hdw
  exact ⟨hg, hell, hnot, hg.conservative_innerRadialMap_of_elliptic hell,
    hg.quasiErgodic_innerRadialMap_of_elliptic hell hnot⟩

/-- **Sharpness (under standard Lean axioms) counterexample for `¬ IsEllipticAut`**: the identity
  map
`id : ℂ → ℂ` is
an elliptic inner function with conservative radial boundary map, yet `innerRadialMap id` is NOT
quasi-ergodic (witnessed by the invariant upper semicircle `{z : ℂ | 0 < z.im}`), showing that the
`¬ IsEllipticAut` hypothesis in Doering–Mañé–Bonfert ergodicity and Doering–Mañé
recurrence-implies-ergodicity is sharp. -/
theorem not_quasiErgodic_innerRadialMap_id :
    IsInnerFunction (id : ℂ → ℂ) ∧ HasCowenType (id : ℂ → ℂ) .elliptic ∧
      Conservative (innerRadialMap (id : ℂ → ℂ)) unitCircleMeasure ∧
      ¬ QuasiErgodic (innerRadialMap (id : ℂ → ℂ)) unitCircleMeasure := by
  have hg : IsInnerFunction (id : ℂ → ℂ) := isInnerFunction_id
  have hell : HasCowenType (id : ℂ → ℂ) .elliptic :=
    hasCowenType_elliptic_iff.mpr
      ⟨differentiableOn_id, mapsTo_id _, 0, mem_ball_self one_pos, rfl⟩
  refine ⟨hg, hell, hg.conservative_innerRadialMap_of_elliptic hell, fun hE ↦ ?_⟩
  let H : Set ℂ := {z : ℂ | 0 < z.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hinv : (innerRadialMap (id : ℂ → ℂ)) ⁻¹' H =ᵐ[unitCircleMeasure] H :=
    ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
      simp [innerRadialMap_of_continuousAt hξ continuousAt_id]
  have hH_pos : 0 < unitCircleMeasure H := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hHo I (by simp [H])
    exact (unitCircleMeasure_ball_pos (by simp [unitCircleSet_def]) hr).trans_le
      (measure_mono hball)
  have hHc_pos : 0 < unitCircleMeasure Hᶜ := by
    have hLo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hLo (-I) (by simp)
    have hsub : ball (-I) r ⊆ Hᶜ := fun z hz ↦ by
      have : z.im < 0 := hball hz
      simp [H, not_lt.mpr this.le]
    exact (unitCircleMeasure_ball_pos (by simp [unitCircleSet_def]) hr).trans_le
      (measure_mono hsub)
  rcases hE.measure_self_or_compl_eq_zero hHo.measurableSet.nullMeasurableSet hinv with h0 | h0
  · exact hH_pos.ne' h0
  · exact hHc_pos.ne' h0

/-- **Under standard Lean axioms, hyperbolic inner function witness**: the hyperbolic Möbius
automorphism
`g z = (1 + 3 * z) / (3 + z)` is a hyperbolic inner function whose radial boundary map is neither
conservative nor quasi-ergodic with respect to `Complex.unitCircleMeasure`. -/
theorem isInnerFunction_hyperbolic_not_conservative_not_quasiErgodic :
    let g : ℂ → ℂ := fun z ↦ (1 + 3 * z) / (3 + z)
    IsInnerFunction g ∧ HasCowenType g .hyperbolic ∧
      ¬ Conservative (innerRadialMap g) unitCircleMeasure ∧
      ¬ QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  let g : ℂ → ℂ := fun z ↦ (1 + 3 * z) / (3 + z)
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, (3 : ℂ) + z ≠ 0 := fun z hz h0 ↦ by
    have h1 := mem_closedBall_zero_iff.mp hz
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, Complex.norm_ofNat] at h1
    norm_num at h1
  have hdiff_cl : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add ((differentiableOn_const 3).mul differentiableOn_id)).div
      ((differentiableOn_const 3).add differentiableOn_id) hden
  have hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have h3z := hden z (ball_subset_closedBall hz)
    rw [mem_ball_zero_iff, show g z = (1 + 3 * z) / (3 + z) from rfl, norm_div,
      div_lt_one (norm_pos_iff.mpr h3z), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hz_sq : z.re * z.re + z.im * z.im < 1 := by
      simpa [Complex.sq_norm, Complex.normSq_apply] using
        (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
    simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, zero_add]
    rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num]
    nlinarith
  have hbdry : MapsTo g unitCircleSet unitCircleSet := fun z hz ↦ by
    have h3z := hden z (sphere_subset_closedBall hz)
    rw [mem_unitCircleSet_iff, show g z = (1 + 3 * z) / (3 + z) from rfl, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr h3z), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hz_sq : z.re * z.re + z.im * z.im = 1 := by
      have hsq := congrArg (· ^ 2) (mem_unitCircleSet_iff.mp hz)
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith
    simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, zero_add]
    rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num]
    linear_combination 8 * hz_sq
  have hg : IsInnerFunction g :=
    isInnerFunction_of_continuousOn_closedBall (hdiff_cl.mono ball_subset_closedBall)
      hmaps hdiff_cl.continuousOn hbdry
  exact ⟨hg, hasCowenType_hyperbolic_witness,
    hg.not_conservative_innerRadialMap_of_hyperbolic hasCowenType_hyperbolic_witness,
    hg.not_quasiErgodic_innerRadialMap_of_hyperbolic hasCowenType_hyperbolic_witness⟩

/-- **Under standard Lean axioms, simply parabolic inner function witness**: the parabolic Möbius
automorphism
`g z = (1 + (2 * I - 1) * z) / (1 + 2 * I - z)` is a simply parabolic inner function whose radial
boundary map is neither conservative nor quasi-ergodic with respect to `Complex.unitCircleMeasure`.
-/
theorem isInnerFunction_simplyParabolic_not_conservative_not_quasiErgodic :
    let g : ℂ → ℂ := fun z ↦ (1 + (2 * I - 1) * z) / (1 + 2 * I - z)
    IsInnerFunction g ∧ HasCowenType g .simplyParabolic ∧
      ¬ Conservative (innerRadialMap g) unitCircleMeasure ∧
      ¬ QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  let g : ℂ → ℂ := fun z ↦ (1 + (2 * I - 1) * z) / (1 + 2 * I - z)
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, (1 : ℂ) + 2 * I - z ≠ 0 := fun z hz h0 ↦ by
    have h1 := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr (mem_closedBall_zero_iff.mp hz)
    rw [(sub_eq_zero.mp h0).symm, Complex.sq_norm, Complex.normSq_apply] at h1
    norm_num at h1
  have hdiff_cl : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).div
      ((differentiableOn_const _).sub differentiableOn_id) hden
  have hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hdz := hden z (ball_subset_closedBall hz)
    rw [mem_ball_zero_iff, show g z = (1 + (2 * I - 1) * z) / (1 + 2 * I - z) from rfl, norm_div,
      div_lt_one (norm_pos_iff.mpr hdz), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hz_sq : z.re * z.re + z.im * z.im < 1 := by
      simpa [Complex.sq_norm, Complex.normSq_apply] using
        (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im, I_re, I_im,
      zero_add, sub_zero, mul_zero, mul_one]
    rw [show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
    nlinarith
  have hbdry : MapsTo g unitCircleSet unitCircleSet := fun z hz ↦ by
    have hdz := hden z (sphere_subset_closedBall hz)
    rw [mem_unitCircleSet_iff, show g z = (1 + (2 * I - 1) * z) / (1 + 2 * I - z) from rfl,
      norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hdz),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hz_sq : z.re * z.re + z.im * z.im = 1 := by
      have hsq := congrArg (· ^ 2) (mem_unitCircleSet_iff.mp hz)
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      linarith
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im, I_re, I_im,
      zero_add, sub_zero, mul_zero, mul_one]
    rw [show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
    linear_combination 4 * hz_sq
  have hg : IsInnerFunction g :=
    isInnerFunction_of_continuousOn_closedBall (hdiff_cl.mono ball_subset_closedBall)
      hmaps hdiff_cl.continuousOn hbdry
  exact ⟨hg, hasCowenType_simplyParabolic_witness,
    hg.not_conservative_innerRadialMap_of_simplyParabolic hasCowenType_simplyParabolic_witness,
    hg.not_quasiErgodic_innerRadialMap_of_simplyParabolic hasCowenType_simplyParabolic_witness⟩

end StandardAxiomsWitnesses

end Complex
