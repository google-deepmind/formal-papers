/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.BlaschkeProduct

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Finite Blaschke Product Characterization and Rotation Rigidity

This module develops finite Blaschke product characterization on dilated unit discs and
annulus/disc rotation-rigidity theorems on top of `PaperLib.Dynamics.Complex.BlaschkeProduct`:

1. **Boundary Unimodularity Dichotomy**:
   - `Complex.finite_or_eq_sphere_of_differentiableOn_annulus`: for any function $g$ holomorphic
     on an open annulus $\{z \in \mathbb{C} : r_1 < \lVert z \rVert < r_2\}$ containing the unit
     circle ($0 < r_1 < 1 < r_2$), the unimodular boundary locus
     $\{\xi \in \mathrm{sphere}(0, 1) \mid \lVert g(\xi) \rVert = 1\}$ is either finite or all of
     $\mathrm{sphere}(0, 1)$, proved via Schwarz reflection
     $F(z) := g(z)\overline{g(1/\overline{z})}$.
   - `Complex.finite_or_eq_sphere_of_differentiableOn_ball`: the $(1 + \varepsilon)\mathbb{D}$
     unit-disc specialization for maps sending $\overline{\mathbb{D}}$ into $\overline{\mathbb{D}}$.
2. **Finite Blaschke Characterization and Zero-Radius Bounds**:
   - `Complex.exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere` and
     `Complex.exists_blaschkeProduct_of_mapsTo_sphere`: any function holomorphic on
     $B(0, 1 + \varepsilon)$ ($\varepsilon > 0$) mapping $\mathrm{sphere}(0, 1)$ into itself agrees
     on $\overline{B}(0, 1)$ with a finite Blaschke product `Complex.blaschkeProduct u A` whose
     zeros satisfy `Complex.IsUnitDiscBlaschkeZeros A` and
     $\lVert a \rVert \le (1 + \varepsilon)^{-1}$, and satisfies the cleared-denominator polynomial
     identity across $B(0, 1 + \varepsilon)$.
   - `Complex.norm_lt_inv_of_mapsTo_ball_of_blaschke` and
     `Complex.norm_lt_inv_of_mapsTo_ball_self_of_blaschke`: boundedness on $B(0, 1 + \varepsilon)$
     (in particular self-mapping $B(0, 1 + \varepsilon) \to B(0, 1 + \varepsilon)$) upgrades the
     zero bound to the strict inequality $\lVert a \rVert < (1 + \varepsilon)^{-1}$.
3. **Surjectivity of Nonconstant Finite Blaschke Products**:
   - `Complex.surjOn_blaschkeProduct_ball`, `Complex.surjOn_blaschkeProduct_closedBall`, and
     `Complex.surjOn_blaschkeProduct_sphere`: every nonconstant finite Blaschke product ($A \ne 0$)
     with unit-disc zeros maps $B(0, 1)$, $\overline{B}(0, 1)$, and $\mathrm{sphere}(0, 1)$
     surjectively onto themselves.
4. **Dilated Disc-Invariance Rotation Rigidity**:
   - `Complex.eq_circle_mul_of_mapsTo_dilated_ball`: a function holomorphic on
     $B(0, 1 + \varepsilon)$ ($\varepsilon > 0$) with
     $f(\overline{B}(0, 1)) = \overline{B}(0, 1)$ and
     $f(B(0, 1 + \varepsilon)) \subseteq B(0, 1 + \varepsilon)$ is a rotation $z \mapsto \beta z$
     with $\beta \in S^1$.
5. **Non-Vacuity and Hypothesis-Sharpness Witnesses**:
   - `Complex.one_add_div_two_finite_sphere_witness`,
     `Complex.blaschkeFactor_half_dilated_counterexample`,
     `Complex.blaschkeFactor_half_pole_sharpness`,
     `Complex.const_one_not_surjOn_closedBall_witness`, and
     `Complex.I_mul_dilated_ball_witness`.

## Main declarations

* `Complex.finite_or_eq_sphere_of_differentiableOn_annulus`,
  `Complex.finite_or_eq_sphere_of_differentiableOn_ball`
* `Complex.exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere`,
  `Complex.exists_blaschkeProduct_of_mapsTo_sphere`,
  `Complex.norm_lt_inv_of_mapsTo_ball_of_blaschke`,
  `Complex.norm_lt_inv_of_mapsTo_ball_self_of_blaschke`
* `Complex.surjOn_blaschkeProduct_ball`,
  `Complex.surjOn_blaschkeProduct_closedBall`,
  `Complex.surjOn_blaschkeProduct_sphere`
* `Complex.eq_circle_mul_of_mapsTo_dilated_ball`
* `Complex.one_add_div_two_finite_sphere_witness`,
  `Complex.blaschkeFactor_half_dilated_counterexample`,
  `Complex.blaschkeFactor_half_pole_sharpness`,
  `Complex.const_one_not_surjOn_closedBall_witness`,
  `Complex.I_mul_dilated_ball_witness`

## References

* I. Chalendar, L. Oger, J. R. Partington, *Linear isometries of Hol(D)*, arXiv:2402.14671
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Boundary unimodularity dichotomy -/

section BoundaryUnimodularity

private lemma infinite_unitSphere : (sphere (0 : ℂ) 1).Infinite :=
  IsPreconnected.infinite_of_nontrivial
    (isConnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0
      zero_le_one).isPreconnected
    ⟨1, by simp, -1, by simp, by norm_num⟩

private lemma openAnnulus_eq_ball_sdiff (r₁ r₂ : ℝ) :
    {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} = ball (0 : ℂ) r₂ \ closedBall (0 : ℂ) r₁ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
    and_comm]

private lemma inv_conj_mem_annulus {r₁ r₂ : ℝ} (hr₁₀ : 0 < r₁) (hr₂ : 1 < r₂) {z : ℂ}
    (hz : z ∈ {w : ℂ | max r₁ r₂⁻¹ < ‖w‖ ∧ ‖w‖ < min r₂ r₁⁻¹}) :
    (starRingEnd ℂ z)⁻¹ ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
  have hr₁' : 0 < max r₁ r₂⁻¹ := lt_of_lt_of_le hr₁₀ (le_max_left _ _)
  have h1 : r₂⁻¹ < ‖z‖ := (le_max_right r₁ r₂⁻¹).trans_lt hz.1
  have h2 : ‖z‖ < r₁⁻¹ := hz.2.trans_le (min_le_right r₂ r₁⁻¹)
  have hzpos : 0 < ‖z‖ := hr₁'.trans hz.1
  have hnorm : ‖(starRingEnd ℂ z)⁻¹‖ = ‖z‖⁻¹ := by simp
  rw [Set.mem_ofPred_eq, hnorm]
  refine ⟨?_, ?_⟩
  · simpa using (inv_lt_inv₀ (inv_pos.mpr hr₁₀) hzpos).mpr h2
  · have hr₂pos : 0 < r₂ := zero_lt_one.trans hr₂
    exact inv_lt_of_inv_lt₀ hr₂pos h1

private lemma analyticOnNhd_reflectionProd {g : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₂ : 1 < r₂)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    AnalyticOnNhd ℂ (fun z ↦ g z * starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹))
      {z : ℂ | max r₁ r₂⁻¹ < ‖z‖ ∧ ‖z‖ < min r₂ r₁⁻¹} := by
  set U : Set ℂ := {z : ℂ | max r₁ r₂⁻¹ < ‖z‖ ∧ ‖z‖ < min r₂ r₁⁻¹}
  set A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  have hU_open : IsOpen U := by
    rw [show U = ball (0 : ℂ) (min r₂ r₁⁻¹) \ closedBall (0 : ℂ) (max r₁ r₂⁻¹) from
      openAnnulus_eq_ball_sdiff _ _]
    exact isOpen_ball.sdiff isClosed_closedBall
  have hA_open : IsOpen A := by
    rw [show A = ball (0 : ℂ) r₂ \ closedBall (0 : ℂ) r₁ from openAnnulus_eq_ball_sdiff _ _]
    exact isOpen_ball.sdiff isClosed_closedBall
  have hU_sub : U ⊆ A := fun z hz ↦
    ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have hdiff : DifferentiableOn ℂ (fun z ↦ g z * starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)) U := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := (lt_of_lt_of_le hr₁₀ (le_max_left _ _)).trans hz.1
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hzA : z ∈ A := hU_sub hz
    have hwA : (starRingEnd ℂ z)⁻¹ ∈ A := inv_conj_mem_annulus hr₁₀ hr₂ hz
    have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (hA_open.mem_nhds hzA)
    have hgw_at : DifferentiableAt ℂ g (starRingEnd ℂ z⁻¹) := by
      have hconj_inv : starRingEnd ℂ z⁻¹ = (starRingEnd ℂ z)⁻¹ := map_inv₀ (starRingEnd ℂ) z
      rw [hconj_inv]
      exact hg.differentiableAt (hA_open.mem_nhds hwA)
    have hcc : DifferentiableAt ℂ (⇑(starRingEnd ℂ) ∘ g ∘ ⇑(starRingEnd ℂ)) z⁻¹ := by
      simpa using hgw_at.conj_conj
    have hrefl : DifferentiableAt ℂ (fun w : ℂ ↦ starRingEnd ℂ (g (starRingEnd ℂ w)⁻¹)) z := by
      have hcomp := hcc.comp z (differentiableAt_inv hz_ne)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      simp [Function.comp_def]
    exact (hg_at.mul hrefl).differentiableWithinAt
  exact hdiff.analyticOnNhd hU_open

private lemma reflectionProd_eq_norm_sq_of_mem_sphere (g : ℂ → ℂ) {ξ : ℂ}
    (hξ : ξ ∈ sphere (0 : ℂ) 1) :
    g ξ * starRingEnd ℂ (g (starRingEnd ℂ ξ)⁻¹) = ((‖g ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hmul : starRingEnd ℂ ξ * ξ = 1 := by
    simp [Complex.conj_mul', hξ1]
  have hinv : (starRingEnd ℂ ξ)⁻¹ = ξ := inv_eq_of_mul_eq_one_right hmul
  rw [hinv, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma eqOn_one_reflectionProd_of_infinite {g : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁ : r₁ < 1) (hr₂ : 1 < r₂)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hinf : {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Infinite) :
    ∀ z ∈ {w : ℂ | max r₁ r₂⁻¹ < ‖w‖ ∧ ‖w‖ < min r₂ r₁⁻¹},
      g z * starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹) = 1 := by
  set U : Set ℂ := {w : ℂ | max r₁ r₂⁻¹ < ‖w‖ ∧ ‖w‖ < min r₂ r₁⁻¹}
  set F : ℂ → ℂ := fun z ↦ g z * starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹)
  set S : Set ℂ := {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}
  have hr₁'₀ : 0 < max r₁ r₂⁻¹ := lt_of_lt_of_le hr₁₀ (le_max_left _ _)
  have hr₁'₁ : max r₁ r₂⁻¹ < 1 := max_lt hr₁ (inv_lt_one_of_one_lt₀ hr₂)
  have hr₂'₁ : 1 < min r₂ r₁⁻¹ := lt_min hr₂ ((one_lt_inv₀ hr₁₀).mpr hr₁)
  have hF_an : AnalyticOnNhd ℂ F U := analyticOnNhd_reflectionProd hr₁₀ hr₂ hg
  have hU_pre : IsPreconnected U := by
    rw [show U = ball (0 : ℂ) (min r₂ r₁⁻¹) \ closedBall (0 : ℂ) (max r₁ r₂⁻¹) from
      openAnnulus_eq_ball_sdiff _ _]
    exact TauCeti.Complex.isPreconnected_ball_diff_closedBall hr₁'₀.le (min r₂ r₁⁻¹)
  have hS_sub : S ⊆ sphere (0 : ℂ) 1 := sep_subset _ _
  obtain ⟨z₀, hz₀_sph, hz₀_acc⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_sphere 0 1)
    hS_sub
  have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀_sph
  have hz₀_U : z₀ ∈ U := ⟨hz₀_norm.symm ▸ hr₁'₁, hz₀_norm.symm ▸ hr₂'₁⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 1 := by
    have hacc_freq := accPt_iff_frequently_nhdsNE.mp hz₀_acc
    refine hacc_freq.mono fun ξ hξ ↦ ?_
    dsimp only [F]
    rw [reflectionProd_eq_norm_sq_of_mem_sphere g hξ.1, hξ.2, one_pow, Complex.ofReal_one]
  exact hF_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU_pre hz₀_U hfreq

/-- **Boundary unimodularity dichotomy on an annulus**: if $g : \mathbb{C} \to \mathbb{C}$ is
holomorphic on an open annulus $\{z \in \mathbb{C} : r_1 < \lVert z \rVert < r_2\}$ containing the
unit circle ($0 < r_1 < 1 < r_2$), then the unimodular boundary locus
$\{\xi \in \mathrm{sphere}(0, 1) \mid \lVert g(\xi) \rVert = 1\}$ is either finite or equals the
entire unit circle $\mathrm{sphere}(0, 1)$. -/
theorem finite_or_eq_sphere_of_differentiableOn_annulus {g : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hr₁₀ : 0 < r₁) (hr₁ : r₁ < 1) (hr₂ : 1 < r₂)
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Finite ∨
      {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1} = sphere (0 : ℂ) 1 := by
  by_cases hfin : {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Finite
  · exact Or.inl hfin
  · right
    have hr₁'₁ : max r₁ r₂⁻¹ < 1 := max_lt hr₁ (inv_lt_one_of_one_lt₀ hr₂)
    have hr₂'₁ : 1 < min r₂ r₁⁻¹ := lt_min hr₂ ((one_lt_inv₀ hr₁₀).mpr hr₁)
    have hF1 := eqOn_one_reflectionProd_of_infinite hr₁₀ hr₁ hr₂ hg hfin
    ext ξ
    refine ⟨fun h ↦ h.1, fun hξ ↦ ⟨hξ, ?_⟩⟩
    have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have hξ_U : ξ ∈ {w : ℂ | max r₁ r₂⁻¹ < ‖w‖ ∧ ‖w‖ < min r₂ r₁⁻¹} :=
      ⟨hξ_norm.symm ▸ hr₁'₁, hξ_norm.symm ▸ hr₂'₁⟩
    have h1 := hF1 ξ hξ_U
    rw [reflectionProd_eq_norm_sq_of_mem_sphere g hξ] at h1
    have hsq : ‖g ξ‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h1
      simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] using hre
    nlinarith [norm_nonneg (g ξ)]

/-- **Boundary unimodularity dichotomy on a dilated disc**: if $\varepsilon > 0$ and
$g : \mathbb{C} \to \mathbb{C}$ is holomorphic on $B(0, 1 + \varepsilon)$ with
$g(\overline{B}(0, 1)) \subseteq \overline{B}(0, 1)$, then
$\{\xi \in \mathrm{sphere}(0, 1) \mid \lVert g(\xi) \rVert = 1\}$ is either finite or equals
$\mathrm{sphere}(0, 1)$. -/
theorem finite_or_eq_sphere_of_differentiableOn_ball {g : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (1 + ε)))
    (hmaps : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Finite ∨
      {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1} = sphere (0 : ℂ) 1 := by
  by_cases hmax : ∃ z ∈ ball (0 : ℂ) 1, ‖g z‖ = 1
  · right
    obtain ⟨z, hz, hgz⟩ := hmax
    have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := by
      have hsub : closure (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) (1 + ε) := by
        rw [closure_ball 0 one_ne_zero]
        exact closedBall_subset_ball (by linarith)
      exact (hg.mono hsub).diffContOnCl
    have hisMax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) z := fun w hw ↦ by
      have hw1 : ‖g w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (ball_subset_closedBall hw))
      simpa [Function.comp_apply, hgz] using hw1
    have hconst := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
      (convex_ball 0 1).isPreconnected isOpen_ball hdiff hz hisMax
    ext ξ
    refine ⟨fun h ↦ h.1, fun hξ ↦ ⟨hξ, ?_⟩⟩
    have hξ_cl : ξ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball 0 one_ne_zero]
      exact sphere_subset_closedBall hξ
    simpa [hgz] using hconst hξ_cl
  · have hsub : {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 + ε} ⊆ ball (0 : ℂ) (1 + ε) :=
      fun z hz ↦ mem_ball_zero_iff.mpr hz.2
    exact finite_or_eq_sphere_of_differentiableOn_annulus (r₁ := 1 / 2) (r₂ := 1 + ε)
      (by norm_num) (by norm_num) (by linarith) (hg.mono hsub)

end BoundaryUnimodularity

/-! ### Finite Blaschke characterization and zero-radius bounds -/

section BlaschkeCharacterization

private lemma mul_prod_one_sub_conj_mul_eq (u : Circle) (A : Multiset ℂ) {z : ℂ}
    (hden : ∀ a ∈ A, 1 - starRingEnd ℂ a * z ≠ 0) :
    blaschkeProduct u A z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
      (u : ℂ) * (A.map fun a ↦ z - a).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero]
  | cons a s ih =>
    have ha : 1 - starRingEnd ℂ a * z ≠ 0 := hden a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, 1 - starRingEnd ℂ b * z ≠ 0 :=
      fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb)
    rw [blaschkeProduct_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, blaschkeFactor_def]
    have hih := ih hs
    calc ((z - a) / (1 - starRingEnd ℂ a * z) * blaschkeProduct u s z) *
          ((1 - starRingEnd ℂ a * z) * (s.map fun b ↦ 1 - starRingEnd ℂ b * z).prod)
        = ((z - a) / (1 - starRingEnd ℂ a * z) * (1 - starRingEnd ℂ a * z)) *
            (blaschkeProduct u s z * (s.map fun b ↦ 1 - starRingEnd ℂ b * z).prod) := by ring
      _ = (z - a) * ((u : ℂ) * (s.map fun b ↦ z - b).prod) := by
            rw [div_mul_cancel₀ _ ha, hih]
      _ = (u : ℂ) * ((z - a) * (s.map fun b ↦ z - b).prod) := by ring

private lemma one_sub_conj_mul_ne_zero_of_le_inv {ε : ℝ} (hε : 0 < ε) {a z : ℂ}
    (ha : ‖a‖ ≤ (1 + ε)⁻¹) (hz : z ∈ ball (0 : ℂ) (1 + ε)) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  have hpos : 0 < 1 + ε := by linarith
  have hnorm : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    calc ‖a‖ * ‖z‖ ≤ (1 + ε)⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg z)
      _ < (1 + ε)⁻¹ * (1 + ε) := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (by positivity)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  exact sub_ne_zero.mpr fun h ↦ by
    have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [← h, norm_one]
    linarith

private lemma analyticOrderAt_blaschkeFactor_of_ne_zero {a p : ℂ}
    (hden : 1 - starRingEnd ℂ a * p ≠ 0) :
    analyticOrderAt (blaschkeFactor a) p = if p = a then 1 else 0 := by
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - a) p := analyticAt_id.sub analyticAt_const
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) p :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden
  have hinv_ne : (1 - starRingEnd ℂ a * p)⁻¹ ≠ 0 := inv_ne_zero hden
  have hmul : blaschkeFactor a = (fun z : ℂ ↦ z - a) * (fun z ↦ (1 - starRingEnd ℂ a * z)⁻¹) := by
    funext z
    simp [blaschkeFactor_def, div_eq_mul_inv]
  rw [hmul, analyticOrderAt_mul hlin hinv_an,
    hinv_an.analyticOrderAt_eq_zero.mpr hinv_ne, add_zero]
  by_cases hpa : p = a
  · subst hpa
    simp only [↓reduceIte]
    exact analyticOrderAt_id_sub_const_self
  · simp only [hpa, ↓reduceIte]
    exact hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hpa)

private lemma analyticOrderAt_blaschkeProduct_of_le_inv {ε : ℝ} (hε : 0 < ε) (u : Circle)
    {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) (1 + ε)) :
    analyticOrderAt (blaschkeProduct u A) p = (A.count p : ENat) := by
  classical
  induction A using Multiset.induction_on with
  | empty =>
    have heq : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := by
      funext z
      simp [blaschkeProduct_zero]
    rw [heq, Multiset.count_zero, Nat.cast_zero]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u)
  | cons a s ih =>
    have ha : ‖a‖ ≤ (1 + ε)⁻¹ := hA a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, ‖b‖ ≤ (1 + ε)⁻¹ := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hden : 1 - starRingEnd ℂ a * p ≠ 0 := one_sub_conj_mul_ne_zero_of_le_inv hε ha hp
    have hfun : blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s := by
      funext z
      exact blaschkeProduct_cons u a s z
    have hbf_an : AnalyticAt ℂ (blaschkeFactor a) p :=
      analyticOnNhd_blaschkeFactor a p (fun h ↦ hden (by rw [h, sub_self]))
    have hprod_an : AnalyticAt ℂ (blaschkeProduct u s) p :=
      analyticOnNhd_blaschkeProduct u s p fun b hb h ↦
        one_sub_conj_mul_ne_zero_of_le_inv hε (hs b hb) hp (by rw [h, sub_self])
    rw [hfun, analyticOrderAt_mul hbf_an hprod_an,
      analyticOrderAt_blaschkeFactor_of_ne_zero hden, ih hs, Multiset.count_cons]
    split_ifs with hpa
    · simp [add_comm]
    · simp

private lemma count_bind_replicate {S : Finset ℂ} (f : ℂ → ℕ) (w : ℂ) :
    (S.val.bind fun z ↦ Multiset.replicate (f z) z).count w = if w ∈ S then f w else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem fun h ↦ has (Finset.mem_val.mp h),
      Multiset.cons_bind, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hwa : w = a
    · subst hwa
      simp [has]
    · simp [Finset.mem_insert, hwa, Ne.symm hwa]

private lemma eq_circle_const_of_no_zeros {g : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (1 + ε)))
    (hclosed : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hsph : MapsTo g (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    (hnz : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) :
    ∃ u : Circle, ∀ z ∈ ball (0 : ℂ) (1 + ε), g z = (u : ℂ) := by
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  have hinv_diff : DifferentiableOn ℂ (fun z ↦ (g z)⁻¹) (closedBall (0 : ℂ) 1) :=
    (hg.mono hcb_sub).inv hnz
  have hinv_cl : DiffContOnCl ℂ (fun z ↦ (g z)⁻¹) (ball (0 : ℂ) 1) := by
    rw [← closure_ball 0 one_ne_zero] at hinv_diff
    exact hinv_diff.diffContOnCl
  have hfront : ∀ ξ ∈ frontier (ball (0 : ℂ) 1), ‖(g ξ)⁻¹‖ ≤ 1 := by
    intro ξ hξ
    rw [frontier_ball 0 one_ne_zero] at hξ
    rw [norm_inv, mem_sphere_zero_iff_norm.mp (hsph hξ), inv_one]
  have hg0_inv_le : ‖(g 0)⁻¹‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_cl hfront
      (subset_closure (mem_ball_self zero_lt_one))
  have hg0_ne : g 0 ≠ 0 := hnz 0 (mem_closedBall_self zero_le_one)
  have hg0_ge : 1 ≤ ‖g 0‖ := by
    rw [norm_inv, inv_le_one_iff₀] at hg0_inv_le
    exact hg0_inv_le.resolve_left (not_le_of_gt (norm_pos_iff.mpr hg0_ne))
  have hg0_le : ‖g 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclosed (mem_closedBall_self zero_le_one))
  have hg0_norm : ‖g 0‖ = 1 := le_antisymm hg0_le hg0_ge
  have hisMax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    have hw1 : ‖g w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclosed (ball_subset_closedBall hw))
    simpa [Function.comp_apply, hg0_norm] using hw1
  have hconst_ball : EqOn g (fun _ ↦ g 0) (ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
      isOpen_ball (hg.mono (ball_subset_ball (by linarith))) (mem_ball_self zero_lt_one) hisMax
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) (1 + ε)) := hg.analyticOnNhd isOpen_ball
  have hev : g =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ g 0 :=
    hconst_ball.eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one)
  have hconst_all : EqOn g (fun _ ↦ g 0) (ball (0 : ℂ) (1 + ε)) :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 (1 + ε)).isPreconnected (mem_ball_self (by linarith)) hev
  exact ⟨⟨g 0, mem_sphere_zero_iff_norm.mpr hg0_norm⟩, fun z hz ↦ hconst_all hz⟩

private lemma eq_circle_mul_blaschkeProduct_of_divisor_eq {g : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) (1 + ε)))
    (hsph : MapsTo g (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) {A : Multiset ℂ}
    (hA_unit : IsUnitDiscBlaschkeZeros A) (hA_rad : ∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹)
    (hdiv : ∀ p ∈ ball (0 : ℂ) (1 + ε), analyticOrderAt g p = (A.count p : ENat)) :
    ∃ u : Circle, ∀ z ∈ ball (0 : ℂ) (1 + ε), g z = blaschkeProduct u A z := by
  have h1_ball : (1 : ℂ) ∈ ball (0 : ℂ) (1 + ε) := by
    rw [mem_ball_zero_iff, norm_one]
    linarith
  have hg1_ne : g 1 ≠ 0 :=
    norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp (hsph (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1))) ▸ one_ne_zero)
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  set B : ℂ → ℂ := blaschkeProduct 1 A
  have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) (1 + ε)) :=
    (analyticOnNhd_blaschkeProduct 1 A).mono fun z hz a ha hmul ↦
      one_sub_conj_mul_ne_zero_of_le_inv hε (hA_rad a ha) hz (by rw [hmul, sub_self])
  have hB1_ne : B 1 ≠ 0 :=
    norm_ne_zero_iff.mp
      ((norm_blaschkeProduct_eq_one 1 hA_unit (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)) ▸
        one_ne_zero)
  have hdiv_eq : MeromorphicOn.divisor g (ball (0 : ℂ) (1 + ε)) =
      MeromorphicOn.divisor B (ball (0 : ℂ) (1 + ε)) := by
    ext p
    by_cases hp : p ∈ ball (0 : ℂ) (1 + ε)
    · rw [hg_an.meromorphicOn.divisor_apply hp, hB_an.meromorphicOn.divisor_apply hp,
        (hg_an p hp).meromorphicOrderAt_eq, (hB_an p hp).meromorphicOrderAt_eq,
        analyticOrderAt_blaschkeProduct_of_le_inv hε 1 hA_rad hp, hdiv p hp]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hp,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hp]
  have hsimply : IsSimplyConnected (ball (0 : ℂ) (1 + ε)) :=
    (convex_ball 0 (1 + ε)).isSimplyConnected ⟨1, h1_ball⟩
  obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hsimply isOpen_ball hg_an hB_an ⟨1, h1_ball, hg1_ne⟩ ⟨1, h1_ball, hB1_ne⟩ hdiv_eq
  set q : ℂ → ℂ := fun z ↦ Complex.exp (L z)
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) (1 + ε)) :=
    Complex.differentiable_exp.comp_differentiableOn hL_diff
  have hq_cl : DiffContOnCl ℂ q (ball (0 : ℂ) 1) :=
    (hq_diff.mono (by rw [closure_ball 0 one_ne_zero]; exact hcb_sub)).diffContOnCl
  have hq_inv_diff : DifferentiableOn ℂ (fun z ↦ (q z)⁻¹) (ball (0 : ℂ) (1 + ε)) :=
    hq_diff.inv fun z _ ↦ Complex.exp_ne_zero _
  have hq_inv_cl : DiffContOnCl ℂ (fun z ↦ (q z)⁻¹) (ball (0 : ℂ) 1) :=
    (hq_inv_diff.mono (by rw [closure_ball 0 one_ne_zero]; exact hcb_sub)).diffContOnCl
  have hq_sph : ∀ ξ ∈ sphere (0 : ℂ) 1, ‖q ξ‖ = 1 := fun ξ hξ ↦ by
    have hnorm := congrArg norm (hL_eq (hcb_sub (sphere_subset_closedBall hξ)))
    rw [norm_mul, mem_sphere_zero_iff_norm.mp (hsph hξ),
      norm_blaschkeProduct_eq_one 1 hA_unit hξ, one_mul] at hnorm
    exact hnorm.symm
  have hq_le : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1 := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq_cl
      (fun ξ hξ ↦ by rw [frontier_ball 0 one_ne_zero] at hξ; exact (hq_sph ξ hξ).le)
      (subset_closure hz)
  have hq_inv_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(q z)⁻¹‖ ≤ 1 := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq_inv_cl
      (fun ξ hξ ↦ by rw [frontier_ball 0 one_ne_zero] at hξ; rw [norm_inv, hq_sph ξ hξ, inv_one])
      (by rw [closure_ball 0 one_ne_zero]; exact hz)
  have hq0_norm : ‖q 0‖ = 1 := by
    have h1 : ‖q 0‖ ≤ 1 := hq_le 0 (mem_ball_self zero_lt_one)
    have h2 : ‖(q 0)⁻¹‖ ≤ 1 := hq_inv_le 0 (mem_closedBall_self zero_le_one)
    rw [norm_inv, inv_le_one_iff₀] at h2
    have hpos : 0 < ‖q 0‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    exact le_antisymm h1 (h2.resolve_left (not_le_of_gt hpos))
  have hisMax : IsMaxOn (norm ∘ q) (ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    simpa [Function.comp_apply, hq0_norm] using hq_le w hw
  have hq_const_ball : EqOn q (fun _ ↦ q 0) (ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
      isOpen_ball (hq_diff.mono (ball_subset_ball (by linarith)))
      (mem_ball_self zero_lt_one) hisMax
  have hq_const : EqOn q (fun _ ↦ q 0) (ball (0 : ℂ) (1 + ε)) :=
    (hq_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 (1 + ε)).isPreconnected (mem_ball_self (by linarith))
      (hq_const_ball.eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one))
  set u : Circle := ⟨q 0, mem_sphere_zero_iff_norm.mpr hq0_norm⟩
  refine ⟨u, fun z hz ↦ ?_⟩
  have hqz := hq_const hz
  dsimp only [q] at hqz
  rw [hL_eq hz]
  dsimp only
  rw [hqz]
  change B z * (u : ℂ) = blaschkeProduct u A z
  simp only [B, blaschkeProduct_def, Circle.coe_one, one_mul]
  ring

/-- **Finite Blaschke product characterization on dilated unit discs**: if $\varepsilon > 0$ and
$g : \mathbb{C} \to \mathbb{C}$ is holomorphic on $B(0, 1 + \varepsilon)$, maps
$\overline{B}(0, 1)$ into $\overline{B}(0, 1)$, and maps $\mathrm{sphere}(0, 1)$ into
$\mathrm{sphere}(0, 1)$, then there exist $u \in S^1$ and a finite multiset $A$ with
`Complex.IsUnitDiscBlaschkeZeros A` and $\lVert a \rVert \le (1 + \varepsilon)^{-1}$ for all
$a \in A$ such that
$g(z)\prod_{a \in A}(1 - \overline{a} z) = u \prod_{a \in A}(z - a)$ on $B(0, 1 + \varepsilon)$
and $g(z) = B_{u, A}(z)$ on $\overline{B}(0, 1)$. -/
theorem exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere {g : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (1 + ε)))
    (hclosed : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hsph : MapsTo g (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) :
    ∃ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      (∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + ε),
        g z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
          (u : ℂ) * (A.map fun a ↦ z - a).prod) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z = blaschkeProduct u A z) := by
  classical
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) (1 + ε)) := hg.analyticOnNhd isOpen_ball
  have h1_ball : (1 : ℂ) ∈ ball (0 : ℂ) (1 + ε) := by
    rw [mem_ball_zero_iff, norm_one]
    linarith
  have hg1_ne : g 1 ≠ 0 :=
    norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp (hsph (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1))) ▸ one_ne_zero)
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  have hZ_fin : {z ∈ closedBall (0 : ℂ) 1 | g z = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball 0 (1 + ε)).isPreconnected
      h1_ball hg1_ne (isCompact_closedBall 0 1) hcb_sub
  set Zfin : Finset ℂ := hZ_fin.toFinset
  set A : Multiset ℂ := Zfin.val.bind fun z ↦ Multiset.replicate (analyticOrderNatAt g z) z
  have hord_ne : ∀ z ∈ ball (0 : ℂ) (1 + ε), meromorphicOrderAt g z ≠ ⊤ := fun z hz ↦
    hg_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
      ((convex_ball 0 (1 + ε)).isConnected ⟨1, h1_ball⟩) ⟨1, h1_ball, hg1_ne⟩ hz
  have hA_ord_ne : ∀ z ∈ ball (0 : ℂ) (1 + ε), analyticOrderAt g z ≠ ⊤ := fun z hz htop ↦ by
    apply hord_ne z hz
    rw [(hg_an z hz).meromorphicOrderAt_eq, htop]
    rfl
  have hmem_A : ∀ w : ℂ, w ∈ A ↔ w ∈ closedBall (0 : ℂ) 1 ∧ g w = 0 := fun w ↦ by
    rw [← Multiset.count_pos, count_bind_replicate]
    by_cases hwZ : w ∈ Zfin
    · have hw : w ∈ closedBall (0 : ℂ) 1 ∧ g w = 0 := hZ_fin.mem_toFinset.mp hwZ
      have hw_ball : w ∈ ball (0 : ℂ) (1 + ε) := hcb_sub hw.1
      have hne0 : analyticOrderAt g w ≠ 0 :=
        (hg_an w hw_ball).analyticOrderAt_ne_zero.mpr hw.2
      have hne_top : analyticOrderAt g w ≠ ⊤ := hA_ord_ne w hw_ball
      have hpos : 0 < analyticOrderNatAt g w := by
        rw [analyticOrderNatAt]
        cases h : analyticOrderAt g w with
        | top => exact absurd h hne_top
        | coe n =>
          simp only [ENat.toNat_natCast, Nat.pos_iff_ne_zero]
          intro hn0
          apply hne0
          rw [h, hn0, Nat.cast_zero]
      simp [hwZ, hpos, hw]
    · have hnot : ¬ (w ∈ closedBall (0 : ℂ) 1 ∧ g w = 0) :=
        fun h ↦ hwZ (hZ_fin.mem_toFinset.mpr h)
      simp only [hwZ, ↓reduceIte]
      exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hnot⟩
  have hA_unit : IsUnitDiscBlaschkeZeros A := fun a ha ↦ by
    obtain ⟨ha_cb, ha0⟩ := (hmem_A a).mp ha
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha_cb) fun ha1 ↦ ?_
    have hnorm1 : ‖g a‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hsph (mem_sphere_zero_iff_norm.mpr ha1))
    rw [ha0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hr₁₀ : (0 : ℝ) < (1 + ε)⁻¹ := by positivity
  have hr₁ : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hr₂ : (1 : ℝ) < 1 + ε := by linarith
  have hU_sub : {z : ℂ | (1 + ε)⁻¹ < ‖z‖ ∧ ‖z‖ < 1 + ε} ⊆ ball (0 : ℂ) (1 + ε) :=
    fun z hz ↦ mem_ball_zero_iff.mpr hz.2
  have hrefl_one : ∀ z ∈ {w : ℂ | (1 + ε)⁻¹ < ‖w‖ ∧ ‖w‖ < 1 + ε},
      g z * starRingEnd ℂ (g (starRingEnd ℂ z)⁻¹) = 1 := by
    have hmax_eq : max (1 + ε)⁻¹ (1 + ε)⁻¹ = (1 + ε)⁻¹ := max_self _
    have hmin_eq : min (1 + ε) ((1 + ε)⁻¹)⁻¹ = 1 + ε := by rw [inv_inv, min_self]
    have hinf : {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Infinite := by
      have heq : {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1} = sphere (0 : ℂ) 1 := by
        ext ξ
        exact ⟨fun h ↦ h.1, fun hξ ↦ ⟨hξ, mem_sphere_zero_iff_norm.mp (hsph hξ)⟩⟩
      rw [heq]
      exact infinite_unitSphere
    simpa [hmax_eq, hmin_eq] using
      eqOn_one_reflectionProd_of_infinite hr₁₀ hr₁ hr₂ (hg.mono hU_sub) hinf
  have hg_ne_ann : ∀ z : ℂ, (1 + ε)⁻¹ < ‖z‖ → ‖z‖ < 1 + ε → g z ≠ 0 := fun z hz₁ hz₂ hg0 ↦ by
    have h1 := hrefl_one z ⟨hz₁, hz₂⟩
    rw [hg0, zero_mul] at h1
    exact zero_ne_one h1
  have hA_rad : ∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹ := fun a ha ↦ by
    by_contra hgt
    push Not at hgt
    have ha_lt1 : ‖a‖ < 1 := hA_unit a ha
    exact hg_ne_ann a hgt (by linarith) ((hmem_A a).mp ha).2
  by_cases hA0 : A = 0
  · obtain ⟨u, hu⟩ := eq_circle_const_of_no_zeros hε hg hclosed hsph fun z hz hgz ↦ by
      have hzA : z ∈ A := (hmem_A z).mpr ⟨hz, hgz⟩
      rw [hA0] at hzA
      exact Multiset.notMem_zero z hzA
    refine ⟨u, 0, isUnitDiscBlaschkeZeros_zero, fun _ h ↦ absurd h (Multiset.notMem_zero _),
      fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp [hu z hz]
    · simp [blaschkeProduct_zero, hu z (hcb_sub hz)]
  · have hdiv : ∀ p ∈ ball (0 : ℂ) (1 + ε), analyticOrderAt g p = (A.count p : ENat) :=
      fun p hp ↦ by
        have hcount_eq : analyticOrderNatAt g p = A.count p := by
          change analyticOrderNatAt g p =
            (Zfin.val.bind fun z ↦ Multiset.replicate (analyticOrderNatAt g z) z).count p
          rw [count_bind_replicate]
          split_ifs with hpZ
          · rfl
          · have hgp_ne : g p ≠ 0 := by
              by_cases hpc : p ∈ closedBall (0 : ℂ) 1
              · exact fun hp0 ↦ hpZ (hZ_fin.mem_toFinset.mpr ⟨hpc, hp0⟩)
              · rw [mem_closedBall_zero_iff, not_le] at hpc
                exact hg_ne_ann p (hr₁.trans hpc) (mem_ball_zero_iff.mp hp)
            have hord0 : analyticOrderAt g p = 0 :=
              (hg_an p hp).analyticOrderAt_eq_zero.mpr hgp_ne
            simp [analyticOrderNatAt, hord0]
        rw [← hcount_eq, Nat.cast_analyticOrderNatAt (hA_ord_ne p hp)]
    obtain ⟨u, hg_eq⟩ := eq_circle_mul_blaschkeProduct_of_divisor_eq hε hg_an hsph hA_unit hA_rad
      hdiv
    refine ⟨u, A, hA_unit, hA_rad, fun z hz ↦ ?_, fun z hz ↦ hg_eq z (hcb_sub hz)⟩
    rw [hg_eq z hz]
    exact mul_prod_one_sub_conj_mul_eq u A fun a ha ↦
      one_sub_conj_mul_ne_zero_of_le_inv hε (hA_rad a ha) hz

/-- **Finite Blaschke product characterization (unit-circle boundary form)**: if $\varepsilon > 0$
and $g : \mathbb{C} \to \mathbb{C}$ is holomorphic on $B(0, 1 + \varepsilon)$ and maps
$\mathrm{sphere}(0, 1)$ into $\mathrm{sphere}(0, 1)$, then $g$ agrees on $\overline{B}(0, 1)$
with a finite Blaschke product `Complex.blaschkeProduct u A` with
`Complex.IsUnitDiscBlaschkeZeros A` and $\lVert a \rVert \le (1 + \varepsilon)^{-1}$ for all
$a \in A$, satisfying the cleared-denominator polynomial identity on $B(0, 1 + \varepsilon)$. -/
theorem exists_blaschkeProduct_of_mapsTo_sphere {g : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (1 + ε)))
    (hsph : MapsTo g (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)) :
    ∃ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      (∀ a ∈ A, ‖a‖ ≤ (1 + ε)⁻¹) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + ε),
        g z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
          (u : ℂ) * (A.map fun a ↦ z - a).prod) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z = blaschkeProduct u A z) := by
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  have hcl : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := by
    rw [← closure_ball 0 one_ne_zero] at hcb_sub
    exact (hg.mono hcb_sub).diffContOnCl
  have hclosed : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun ξ hξ ↦ ?_)
      (by rw [closure_ball 0 one_ne_zero]; exact hz)
    rw [frontier_ball 0 one_ne_zero] at hξ
    exact (mem_sphere_zero_iff_norm.mp (hsph hξ)).le
  exact exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere hε hg hclosed hsph

/-- **Strict interior zero-radius bound**: if $g$ satisfies the cleared-denominator Blaschke
identity on $B(0, 1 + \varepsilon)$ ($\varepsilon > 0$) with `Complex.IsUnitDiscBlaschkeZeros A`
and $\lVert g \rVert$ is bounded above on $B(0, 1 + \varepsilon)$, then every Blaschke zero
$a \in A$ satisfies the strict bound $\lVert a \rVert < (1 + \varepsilon)^{-1}$. -/
theorem norm_lt_inv_of_mapsTo_ball_of_blaschke {g : ℂ → ℂ} {ε : ℝ} {u : Circle}
    {A : Multiset ℂ} (hε : 0 < ε) (hA : IsUnitDiscBlaschkeZeros A)
    (heq : ∀ z ∈ ball (0 : ℂ) (1 + ε),
      g z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
        (u : ℂ) * (A.map fun a ↦ z - a).prod)
    (hbdd : BddAbove (norm '' (g '' ball (0 : ℂ) (1 + ε)))) :
    ∀ a ∈ A, ‖a‖ < (1 + ε)⁻¹ := by
  intro a ha
  by_contra hle
  push Not at hle
  have hinv_pos : (0 : ℝ) < (1 + ε)⁻¹ := by positivity
  have ha_pos : 0 < ‖a‖ := hinv_pos.trans_le hle
  have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
  have ha_lt1 : ‖a‖ < 1 := hA a ha
  set z₀ : ℂ := (starRingEnd ℂ a)⁻¹
  have hz₀_norm : ‖z₀‖ = ‖a‖⁻¹ := by simp [z₀]
  have hz₀_gt1 : 1 < ‖z₀‖ := by
    rw [hz₀_norm]
    exact (one_lt_inv₀ ha_pos).mpr ha_lt1
  have hz₀_le : ‖z₀‖ ≤ 1 + ε := by
    rw [hz₀_norm]
    exact (inv_le_comm₀ (by linarith) ha_pos).mp hle
  obtain ⟨M, hM⟩ := hbdd
  set M₀ : ℝ := max M 1
  have hg_le : ∀ w ∈ ball (0 : ℂ) (1 + ε), ‖g w‖ ≤ M₀ := fun w hw ↦
    (hM ⟨g w, ⟨w, hw, rfl⟩, rfl⟩).trans (le_max_left M 1)
  set seq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z₀
  have hseq_mem : ∀ n : ℕ, seq n ∈ ball (0 : ℂ) (1 + ε) := fun n ↦ by
    have ht_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have ht_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [mem_ball_zero_iff]
    dsimp [seq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    calc (1 - 1 / ((n : ℝ) + 2)) * ‖z₀‖
        ≤ (1 - 1 / ((n : ℝ) + 2)) * (1 + ε) := mul_le_mul_of_nonneg_left hz₀_le ht_nn
      _ < 1 * (1 + ε) := mul_lt_mul_of_pos_right ht_lt (by linarith)
      _ = 1 + ε := one_mul _
  have hseq_lim : Tendsto seq atTop (𝓝 z₀) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcoeff : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      rw [← Complex.ofReal_one]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using tendsto_const_nhds.sub hinv0
    simpa [seq, one_mul] using hcoeff.mul tendsto_const_nhds
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem ha
  have hden_lim :
      Tendsto (fun n : ℕ ↦ ((a ::ₘ A').map fun b ↦ 1 - starRingEnd ℂ b * seq n).prod)
        atTop (𝓝 0) := by
    have hcont : ∀ M : Multiset ℂ,
        Continuous fun z : ℂ ↦ (M.map fun b ↦ 1 - starRingEnd ℂ b * z).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp only [Multiset.map_zero, Multiset.prod_zero]; exact continuous_const
      | cons b s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (continuous_const.sub (continuous_const.mul continuous_id)).mul ih
    have hzero : ((a ::ₘ A').map fun b ↦ 1 - starRingEnd ℂ b * z₀).prod = 0 := by
      rw [Multiset.map_cons, Multiset.prod_cons]
      have hconj_ne : starRingEnd ℂ a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha_ne
      simp [z₀, mul_inv_cancel₀ hconj_ne]
    rw [← hzero]
    exact ((hcont (a ::ₘ A')).tendsto z₀).comp hseq_lim
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ ‖(u : ℂ) * ((a ::ₘ A').map fun b ↦ seq n - b).prod‖)
        atTop (𝓝 ‖(u : ℂ) * ((a ::ₘ A').map fun b ↦ z₀ - b).prod‖) := by
    have hcont : ∀ M : Multiset ℂ,
        Continuous fun z : ℂ ↦ (u : ℂ) * (M.map fun b ↦ z - b).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]; exact continuous_const
      | cons b s ih =>
        have heq_f : (fun z : ℂ ↦ (u : ℂ) * ((b ::ₘ s).map fun c ↦ z - c).prod) =
            fun z ↦ (z - b) * ((u : ℂ) * (s.map fun c ↦ z - c).prod) := by
          funext z
          simp only [Multiset.map_cons, Multiset.prod_cons]
          ring
        rw [heq_f]
        exact (continuous_id.sub continuous_const).mul ih
    exact continuous_norm.continuousAt.tendsto.comp
      (((hcont (a ::ₘ A')).tendsto z₀).comp hseq_lim)
  have hlhs_lim :
      Tendsto (fun n : ℕ ↦ ‖g (seq n) * ((a ::ₘ A').map fun b ↦ 1 - starRingEnd ℂ b * seq n).prod‖)
        atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n ↦ M₀ * ‖((a ::ₘ A').map fun b ↦ 1 - starRingEnd ℂ b * seq n).prod‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hg_le (seq n) (hseq_mem n)) (norm_nonneg _)
    · simpa [mul_zero] using tendsto_const_nhds.mul hden_lim.norm
  have hnorm_eq : (fun n : ℕ ↦
        ‖g (seq n) * ((a ::ₘ A').map fun b ↦ 1 - starRingEnd ℂ b * seq n).prod‖) =
      fun n : ℕ ↦ ‖(u : ℂ) * ((a ::ₘ A').map fun b ↦ seq n - b).prod‖ := by
    funext n
    rw [heq (seq n) (hseq_mem n)]
  rw [hnorm_eq] at hlhs_lim
  have hlim_zero : ‖(u : ℂ) * ((a ::ₘ A').map fun b ↦ z₀ - b).prod‖ = 0 :=
    tendsto_nhds_unique hrhs_lim hlhs_lim
  rw [norm_eq_zero, mul_eq_zero, or_iff_right (Circle.coe_ne_zero u),
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at hlim_zero
  obtain ⟨b, hb, hbz⟩ := hlim_zero
  have hb_lt : ‖b‖ < 1 := hA b hb
  have hzb : z₀ = b := sub_eq_zero.mp hbz
  rw [hzb] at hz₀_gt1
  linarith

/-- **Strict zero-radius bound under dilated-disc invariance**: specialization of
`Complex.norm_lt_inv_of_mapsTo_ball_of_blaschke` when $g$ maps $B(0, 1 + \varepsilon)$ into
itself. -/
theorem norm_lt_inv_of_mapsTo_ball_self_of_blaschke {g : ℂ → ℂ} {ε : ℝ} {u : Circle}
    {A : Multiset ℂ} (hε : 0 < ε) (hA : IsUnitDiscBlaschkeZeros A)
    (heq : ∀ z ∈ ball (0 : ℂ) (1 + ε),
      g z * (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
        (u : ℂ) * (A.map fun a ↦ z - a).prod)
    (hmaps : MapsTo g (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε))) :
    ∀ a ∈ A, ‖a‖ < (1 + ε)⁻¹ :=
  norm_lt_inv_of_mapsTo_ball_of_blaschke hε hA heq
    ⟨1 + ε, by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (mem_ball_zero_iff.mp (hmaps hz)).le⟩

end BlaschkeCharacterization

/-! ### Surjectivity of nonconstant finite Blaschke products -/

section Surjectivity

/-- **Open-disc surjectivity of nonconstant finite Blaschke products**: if `A ≠ 0` and
`Complex.IsUnitDiscBlaschkeZeros A`, then `Complex.blaschkeProduct u A` maps
`Metric.ball (0 : ℂ) 1` surjectively onto itself. -/
theorem surjOn_blaschkeProduct_ball (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    SurjOn (blaschkeProduct u A) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro w hw
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set B : ℂ → ℂ := blaschkeProduct u A
  set G : ℂ → ℂ := fun z ↦ blaschkeFactor w (B z)
  have hB_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖B z‖ ≤ 1 := fun z hz ↦ by
    rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with hz1 | hz1
    · exact (norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr hz1)).le
    · exact norm_blaschkeProduct_le_one u hA (mem_ball_zero_iff.mpr hz1)
  have hden_ne : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ w * B z ≠ 0 := fun z hz ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hB_le z hz) hw_norm
  have hB_diff : DifferentiableOn ℂ B (closedBall (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_closedBall u hA
  have hG_diff : DifferentiableOn ℂ G (closedBall (0 : ℂ) 1) := by
    have hG_eq : G = fun z ↦ (B z - w) / (1 - starRingEnd ℂ w * B z) := by
      funext z
      exact blaschkeFactor_def w (B z)
    rw [hG_eq]
    exact (hB_diff.sub_const w).div ((differentiableOn_const 1).sub (hB_diff.const_mul _)) hden_ne
  have hG_sph : ∀ ξ ∈ sphere (0 : ℂ) 1, ‖G ξ‖ = 1 := fun ξ hξ ↦
    norm_blaschkeFactor_eq_one hw_norm (mapsTo_blaschkeProduct_sphere u hA hξ)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA a ha)
  have hBa0 : B a = 0 := (blaschkeProduct_eq_zero_iff u hA ha_ball).mpr ha
  have hGa_norm : ‖G a‖ = ‖w‖ := by
    simp [G, hBa0, blaschkeFactor_apply_zero]
  by_contra hnot
  have hG_ne : ∀ z ∈ closedBall (0 : ℂ) 1, G z ≠ 0 := fun z hz hGz0 ↦ by
    rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with hz1 | hz1
    · have hnorm1 := hG_sph z (mem_sphere_zero_iff_norm.mpr hz1)
      rw [hGz0, norm_zero] at hnorm1
      exact zero_ne_one hnorm1
    · have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
      rw [show G z = blaschkeFactor w (B z) from rfl, blaschkeFactor_def, div_eq_zero_iff,
        or_iff_left (hden_ne z hz), sub_eq_zero] at hGz0
      exact hnot ⟨z, hz_ball, hGz0⟩
  have hGinv_diff : DifferentiableOn ℂ (fun z ↦ (G z)⁻¹) (closedBall (0 : ℂ) 1) :=
    hG_diff.inv hG_ne
  have hGinv_cl : DiffContOnCl ℂ (fun z ↦ (G z)⁻¹) (ball (0 : ℂ) 1) := by
    rw [← closure_ball 0 one_ne_zero] at hGinv_diff
    exact hGinv_diff.diffContOnCl
  have hfront : ∀ ξ ∈ frontier (ball (0 : ℂ) 1), ‖(G ξ)⁻¹‖ ≤ 1 := fun ξ hξ ↦ by
    rw [frontier_ball 0 one_ne_zero] at hξ
    rw [norm_inv, hG_sph ξ hξ, inv_one]
  have hGa_inv_le : ‖(G a)⁻¹‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hGinv_cl hfront
      (subset_closure ha_ball)
  have hGa_pos : 0 < ‖G a‖ := norm_pos_iff.mpr (hG_ne a (ball_subset_closedBall ha_ball))
  rw [norm_inv, inv_le_one_iff₀] at hGa_inv_le
  have h1 : 1 ≤ ‖G a‖ := hGa_inv_le.resolve_left (not_le_of_gt hGa_pos)
  linarith

/-- **Closed-disc surjectivity of nonconstant finite Blaschke products**: if `A ≠ 0` and
`Complex.IsUnitDiscBlaschkeZeros A`, then `Complex.blaschkeProduct u A` maps
`Metric.closedBall (0 : ℂ) 1` surjectively onto itself. -/
theorem surjOn_blaschkeProduct_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    SurjOn (blaschkeProduct u A) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  have hcont : ContinuousOn (blaschkeProduct u A) (closedBall (0 : ℂ) 1) :=
    (differentiableOn_blaschkeProduct_closedBall u hA).continuousOn
  have hclosed_img : IsClosed (blaschkeProduct u A '' closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont).isClosed
  have hball_sub : ball (0 : ℂ) 1 ⊆ blaschkeProduct u A '' closedBall (0 : ℂ) 1 :=
    (surjOn_blaschkeProduct_ball u hA hne).trans (image_mono ball_subset_closedBall)
  have hcl_sub : closure (ball (0 : ℂ) 1) ⊆ blaschkeProduct u A '' closedBall (0 : ℂ) 1 :=
    closure_minimal hball_sub hclosed_img
  rwa [closure_ball 0 one_ne_zero] at hcl_sub

/-- **Unit-circle surjectivity of nonconstant finite Blaschke products**: if `A ≠ 0` and
`Complex.IsUnitDiscBlaschkeZeros A`, then `Complex.blaschkeProduct u A` maps
`Metric.sphere (0 : ℂ) 1` surjectively onto itself. -/
theorem surjOn_blaschkeProduct_sphere (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    SurjOn (blaschkeProduct u A) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  intro w hw
  obtain ⟨z, hz_cb, rfl⟩ := surjOn_blaschkeProduct_closedBall u hA hne (sphere_subset_closedBall hw)
  refine ⟨z, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
  refine le_antisymm (mem_closedBall_zero_iff.mp hz_cb) ?_
  by_contra hlt
  push Not at hlt
  have hlt1 := norm_blaschkeProduct_lt_one u hA hne (mem_ball_zero_iff.mpr hlt)
  rw [mem_sphere_zero_iff_norm.mp hw] at hlt1
  exact lt_irrefl 1 hlt1

end Surjectivity

/-! ### Dilated disc-invariance rotation rigidity -/

section RotationRigidity

private lemma one_le_norm_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : 1 < ‖z‖)
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    1 ≤ ‖blaschkeProduct u A z‖ := by
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero, Circle.norm_coe]
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    rw [blaschkeProduct_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le
      (one_lt_norm_blaschkeFactor hA.1 hz (hden a (Multiset.mem_cons_self a s))).le
      (ih hA.2 fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb))

private lemma eq_zero_of_mem_of_dilated_ball {f : ℂ → ℂ} {ε : ℝ} {u : Circle} {A : Multiset ℂ}
    (hε : 0 < ε) (hA_unit : IsUnitDiscBlaschkeZeros A) (hA_lt : ∀ a ∈ A, ‖a‖ < (1 + ε)⁻¹)
    (hf_eq : ∀ z ∈ ball (0 : ℂ) (1 + ε), f z = blaschkeProduct u A z)
    (hdil : MapsTo f (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε))) :
    ∀ α ∈ A, α = 0 := by
  intro α hα
  by_contra hα0
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hα_lt : ‖α‖ < (1 + ε)⁻¹ := hA_lt α hα
  have hα_lt1 : ‖α‖ < 1 := hA_unit α hα
  have h1ε_gt1 : 1 < 1 + ε := by linarith
  have hprod_lt1 : (1 + ε) * ‖α‖ < 1 := by
    calc (1 + ε) * ‖α‖ < (1 + ε) * (1 + ε)⁻¹ := mul_lt_mul_of_pos_left hα_lt (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  set r₀ : ℝ := ((1 + ε) + ‖α‖) / (1 + (1 + ε) * ‖α‖)
  set r : ℝ := (r₀ + (1 + ε)) / 2
  have hden_r₀ : 0 < 1 + (1 + ε) * ‖α‖ := by positivity
  have hr₀_gt1 : 1 < r₀ := by rw [one_lt_div hden_r₀]; nlinarith
  have hr₀_lt : r₀ < 1 + ε := by
    rw [div_lt_iff₀ hden_r₀]
    have hsq : 1 < (1 + ε) ^ 2 := by nlinarith
    nlinarith
  have hr_gt_r₀ : r₀ < r := by dsimp [r]; linarith
  have hr_gt1 : 1 < r := hr₀_gt1.trans hr_gt_r₀
  have hr_lt : r < 1 + ε := by dsimp [r]; linarith
  set z : ℂ := (r : ℂ) * (α / (‖α‖ : ℂ))
  have hz_norm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_mul, norm_div, Complex.norm_of_nonneg (by linarith),
      Complex.norm_of_nonneg hα_pos.le, div_self hα_pos.ne', mul_one]
  have hz_ball : z ∈ ball (0 : ℂ) (1 + ε) := mem_ball_zero_iff.mpr (hz_norm ▸ hr_lt)
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hα
  have hA'_unit : IsUnitDiscBlaschkeZeros A' := fun b hb ↦ hA_unit b (Multiset.mem_cons_of_mem hb)
  have hden_A' : ∀ b ∈ A', starRingEnd ℂ b * z ≠ 1 := fun b hb hmul ↦
    one_sub_conj_mul_ne_zero_of_le_inv hε (hA_lt b (Multiset.mem_cons_of_mem hb)).le hz_ball
      (by rw [hmul, sub_self])
  have hrest_ge : 1 ≤ ‖blaschkeProduct u A' z‖ :=
    one_le_norm_blaschkeProduct u hA'_unit (hz_norm ▸ hr_gt1) hden_A'
  have hnum_norm : ‖z - α‖ = r - ‖α‖ := by
    have hsub : z - α = (((r - ‖α‖) / ‖α‖ : ℝ) : ℂ) * α := by
      dsimp [z]; push_cast; field_simp [hα_pos.ne']
    rw [hsub, norm_mul, Complex.norm_of_nonneg (div_nonneg (by linarith) hα_pos.le),
      div_mul_cancel₀ _ hα_pos.ne']
  have hr_mul_lt1 : r * ‖α‖ < 1 :=
    (mul_lt_mul_of_pos_right hr_lt hα_pos).trans hprod_lt1
  have hden_norm : ‖1 - starRingEnd ℂ α * z‖ = 1 - r * ‖α‖ := by
    have hid : 1 - starRingEnd ℂ α * z = ((1 - r * ‖α‖ : ℝ) : ℂ) := by
      dsimp [z]
      have hconj : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      calc (1 : ℂ) - starRingEnd ℂ α * ((r : ℂ) * (α / (‖α‖ : ℂ)))
          = 1 - (r : ℂ) * ((starRingEnd ℂ α * α) / (‖α‖ : ℂ)) := by ring
        _ = 1 - (r : ℂ) * (((‖α‖ ^ 2 : ℝ) : ℂ) / (‖α‖ : ℂ)) := by rw [hconj]
        _ = ((1 - r * ‖α‖ : ℝ) : ℂ) := by push_cast; field_simp [hα_pos.ne']
    rw [hid, Complex.norm_of_nonneg (by linarith)]
  have hfac_gt : 1 + ε < ‖blaschkeFactor α z‖ := by
    rw [blaschkeFactor_def, norm_div, hnum_norm, hden_norm, lt_div_iff₀ (by linarith)]
    have hr₀_eq : r₀ * (1 + (1 + ε) * ‖α‖) = (1 + ε) + ‖α‖ := div_mul_cancel₀ _ hden_r₀.ne'
    nlinarith
  have hfz_gt : 1 + ε < ‖f z‖ := by
    rw [hf_eq z hz_ball, blaschkeProduct_cons, norm_mul]
    have hmul_ge : ‖blaschkeFactor α z‖ ≤ ‖blaschkeFactor α z‖ * ‖blaschkeProduct u A' z‖ :=
      le_mul_of_one_le_right (norm_nonneg _) hrest_ge
    linarith
  have hfz_lt : ‖f z‖ < 1 + ε := mem_ball_zero_iff.mp (hdil hz_ball)
  linarith

/-- **Dilated disc-invariance rotation rigidity**: if $\varepsilon > 0$ and
$f : \mathbb{C} \to \mathbb{C}$ is holomorphic on $B(0, 1 + \varepsilon)$, satisfies
$f(\overline{B}(0, 1)) = \overline{B}(0, 1)$, and maps $B(0, 1 + \varepsilon)$ into itself, then
there exists $\beta \in S^1$ such that $f(z) = \beta z$ for all $z \in B(0, 1 + \varepsilon)$. -/
theorem eq_circle_mul_of_mapsTo_dilated_ball {f : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) (1 + ε)))
    (himg : f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1)
    (hdil : MapsTo f (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε))) :
    ∃ β : Circle, ∀ z ∈ ball (0 : ℂ) (1 + ε), f z = (β : ℂ) * z := by
  have hclosed : MapsTo f (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    have hmaps := mapsTo_image f (closedBall (0 : ℂ) 1)
    rwa [himg] at hmaps
  have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c := by
    rintro ⟨c, hc⟩
    obtain ⟨z₀, hz₀, hz₀_eq⟩ : ∃ z₀ ∈ closedBall (0 : ℂ) 1, f z₀ = 0 := by
      rw [← mem_image, himg]
      exact mem_closedBall_self zero_le_one
    obtain ⟨z₁, hz₁, hz₁_eq⟩ : ∃ z₁ ∈ closedBall (0 : ℂ) 1, f z₁ = 1 := by
      rw [← mem_image, himg]
      simp
    exact zero_ne_one (hz₀_eq.symm.trans ((hc z₀ hz₀).trans ((hc z₁ hz₁).symm.trans hz₁_eq)))
  have hball_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1 := fun z hz ↦ by
    have hle : ‖f z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclosed (ball_subset_closedBall hz))
    refine lt_of_le_of_ne hle fun heq ↦ hnot_const ?_
    have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) 1) := by
      have hsub : closure (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) (1 + ε) := by
        rw [closure_ball 0 one_ne_zero]
        exact closedBall_subset_ball (by linarith)
      exact (hf.mono hsub).diffContOnCl
    have hisMax : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) z := fun w hw ↦ by
      have hw1 : ‖f w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclosed (ball_subset_closedBall hw))
      simpa [Function.comp_apply, heq] using hw1
    have hconst_cl := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (convex_ball 0 1).isPreconnected isOpen_ball hdiff hz hisMax
    rw [closure_ball 0 one_ne_zero] at hconst_cl
    exact ⟨f z, fun w hw ↦ hconst_cl hw⟩
  have hsph_sub : sphere (0 : ℂ) 1 ⊆ f '' {ξ ∈ sphere (0 : ℂ) 1 | ‖f ξ‖ = 1} := by
    intro w hw
    have hw_cb : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    rw [← himg] at hw_cb
    obtain ⟨z, hz_cb, rfl⟩ := hw_cb
    refine ⟨z, ⟨mem_sphere_zero_iff_norm.mpr ?_, mem_sphere_zero_iff_norm.mp hw⟩, rfl⟩
    refine le_antisymm (mem_closedBall_zero_iff.mp hz_cb) ?_
    by_contra hlt
    push Not at hlt
    have h1 := hball_lt z (mem_ball_zero_iff.mpr hlt)
    rw [mem_sphere_zero_iff_norm.mp hw] at h1
    exact lt_irrefl 1 h1
  have hinf : {ξ ∈ sphere (0 : ℂ) 1 | ‖f ξ‖ = 1}.Infinite := fun hfin ↦
    infinite_unitSphere ((hfin.image f).subset hsph_sub)
  have hsph : MapsTo f (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    have heq := (finite_or_eq_sphere_of_differentiableOn_ball hε hf hclosed).resolve_left hinf
    intro ξ hξ
    rw [← heq] at hξ
    exact mem_sphere_zero_iff_norm.mpr hξ.2
  obtain ⟨u, A, hA_unit, _, hprod, hB_cb⟩ :=
    exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere hε hf hclosed hsph
  have hA_lt : ∀ a ∈ A, ‖a‖ < (1 + ε)⁻¹ :=
    norm_lt_inv_of_mapsTo_ball_self_of_blaschke hε hA_unit hprod hdil
  have hf_eq : ∀ z ∈ ball (0 : ℂ) (1 + ε), f z = blaschkeProduct u A z := fun z hz ↦ by
    have hden_prod : (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
      obtain ⟨a, ha, ha0⟩ := h0
      exact one_sub_conj_mul_ne_zero_of_le_inv hε (hA_lt a ha).le hz ha0
    have hB_prod := mul_prod_one_sub_conj_mul_eq u A fun a ha ↦
      one_sub_conj_mul_ne_zero_of_le_inv hε (hA_lt a ha).le hz
    exact mul_right_cancel₀ hden_prod ((hprod z hz).trans hB_prod.symm)
  have hA_ne : A ≠ 0 := fun hA0 ↦
    hnot_const ⟨(u : ℂ), fun z hz ↦ by rw [hB_cb z hz, hA0, blaschkeProduct_zero]⟩
  have hA_zero : ∀ α ∈ A, α = 0 :=
    eq_zero_of_mem_of_dilated_ball hε hA_unit hA_lt hf_eq hdil
  have hA_rep : A = Multiset.replicate A.card 0 :=
    Multiset.eq_replicate_card.mpr hA_zero
  have hcard_lt2 : A.card < 2 := by
    by_contra hge2
    push Not at hge2
    set z : ℂ := ((1 + ε / 2 : ℝ) : ℂ)
    have hz_ball : z ∈ ball (0 : ℂ) (1 + ε) := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by linarith)]
      linarith
    have hfz_eq : f z = (u : ℂ) * z ^ A.card := by
      rw [hf_eq z hz_ball]
      nth_rw 1 [hA_rep]
      simp [blaschkeProduct_replicate]
    have hfz_norm : ‖f z‖ = (1 + ε / 2) ^ A.card := by
      rw [hfz_eq, norm_mul, Circle.norm_coe, one_mul, norm_pow,
        Complex.norm_of_nonneg (by linarith)]
    have hpow_ge : (1 + ε / 2) ^ 2 ≤ (1 + ε / 2) ^ A.card :=
      pow_le_pow_right₀ (by linarith) hge2
    have hsq_gt : 1 + ε < (1 + ε / 2) ^ 2 := by nlinarith
    have hfz_lt : ‖f z‖ < 1 + ε := mem_ball_zero_iff.mp (hdil hz_ball)
    linarith
  have hcard_pos : 0 < A.card := Multiset.card_pos.mpr hA_ne
  have hcard1 : A.card = 1 := by omega
  have hA_sing : A = {0} := by
    rw [hA_rep, hcard1, Multiset.replicate_one]
  refine ⟨u, fun z hz ↦ ?_⟩
  rw [hf_eq z hz, hA_sing, blaschkeProduct_singleton, blaschkeFactor_zero]

end RotationRigidity

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Finite boundary-unimodular witness**: $g(z) := (1 + z)/2$ is holomorphic on $B(0, 2)$ and
maps $\overline{B}(0, 1)$ into $\overline{B}(0, 1)$, yet
$\{\xi \in \mathrm{sphere}(0, 1) \mid \lVert g(\xi) \rVert = 1\} = \{1\}$ is finite and strictly
smaller than $\mathrm{sphere}(0, 1)$, realizing the first branch of
`Complex.finite_or_eq_sphere_of_differentiableOn_ball`. -/
theorem one_add_div_two_finite_sphere_witness :
    let g : ℂ → ℂ := fun z ↦ (1 + z) / 2
    DifferentiableOn ℂ g (ball (0 : ℂ) (1 + 1)) ∧
      MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1} = {(1 : ℂ)} := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · exact ((differentiableOn_const 1).add differentiableOn_id).div_const 2
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖(1 + z) / 2‖ ≤ 1
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one zero_lt_two]
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  · ext ξ
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, mem_singleton_iff]
    constructor
    · rintro ⟨hξ, hnorm⟩
      have h2 : ‖1 + ξ‖ = 2 := by
        change ‖(1 + ξ) / 2‖ = 1 at hnorm
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_one_iff_eq two_ne_zero] at hnorm
        exact hnorm
      have hsq : ‖1 + ξ‖ ^ 2 = 4 := by rw [h2]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
      have hξ_sq : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hξ
        rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa [sq] using this
      simp only [add_re, one_re, add_im, one_im, zero_add] at hsq
      have hre : ξ.re = 1 := by nlinarith
      have him : ξ.im = 0 := by nlinarith
      exact Complex.ext hre him
    · rintro rfl
      refine ⟨norm_one, ?_⟩
      change ‖(1 + (1 : ℂ)) / 2‖ = 1
      norm_num

/-- **Dilated-disc sharpness counterexample**: for $\varepsilon = 1/2$, the degree-$1$ Blaschke
product $f(z) = B_{1, \{1/2\}}(z) = (z - 1/2)/(1 - z/2)$ is holomorphic on $B(0, 1 + 1/2)$ and
satisfies $f(\overline{B}(0, 1)) = \overline{B}(0, 1)$ (by
`Complex.surjOn_blaschkeProduct_closedBall`), yet fails
$f(B(0, 1 + 1/2)) \subseteq B(0, 1 + 1/2)$ (since $f(5/4) = 2$) and is not a rotation, showing that
the dilated-disc invariance hypothesis in `Complex.eq_circle_mul_of_mapsTo_dilated_ball` cannot be
dropped. -/
theorem blaschkeFactor_half_dilated_counterexample :
    let f : ℂ → ℂ := blaschkeProduct 1 ({(1 / 2 : ℂ)} : Multiset ℂ)
    DifferentiableOn ℂ f (ball (0 : ℂ) (1 + 1 / 2)) ∧
      f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 ∧
      ¬ MapsTo f (ball (0 : ℂ) (1 + 1 / 2)) (ball (0 : ℂ) (1 + 1 / 2)) ∧
      ¬ ∃ β : Circle, ∀ z ∈ ball (0 : ℂ) (1 + 1 / 2), f z = (β : ℂ) * z := by
  intro f
  have hA : IsUnitDiscBlaschkeZeros ({(1 / 2 : ℂ)} : Multiset ℂ) := by
    rw [isUnitDiscBlaschkeZeros_singleton]
    norm_num
  have hne : ({(1 / 2 : ℂ)} : Multiset ℂ) ≠ 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (analyticOnNhd_blaschkeProduct 1 {(1 / 2 : ℂ)}).differentiableOn.mono ?_
    intro z hz a ha hmul
    rw [Multiset.mem_singleton] at ha
    subst ha
    have hnorm : ‖starRingEnd ℂ (1 / 2 : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_conj, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hz' := mem_ball_zero_iff.mp hz
      linarith
    rw [hmul, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  · refine Subset.antisymm ?_ (surjOn_blaschkeProduct_closedBall 1 hA hne)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff]
    rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with hz1 | hz1
    · exact (norm_blaschkeProduct_eq_one 1 hA (mem_sphere_zero_iff_norm.mpr hz1)).le
    · exact norm_blaschkeProduct_le_one 1 hA (mem_ball_zero_iff.mpr hz1)
  · intro hmaps
    have hz : (5 / 4 : ℂ) ∈ ball (0 : ℂ) (1 + 1 / 2) := by
      rw [mem_ball_zero_iff]
      norm_num
    have hfz := mem_ball_zero_iff.mp (hmaps hz)
    have hval : f (5 / 4 : ℂ) = 2 := by
      simp only [f, blaschkeProduct_singleton, blaschkeFactor_def, Circle.coe_one, one_mul,
        map_div₀, map_one, map_ofNat]
      norm_num
    rw [hval] at hfz
    norm_num at hfz
  · rintro ⟨β, hβ⟩
    have h0 := hβ 0 (mem_ball_self (by norm_num))
    simp only [f, blaschkeProduct_singleton, blaschkeFactor_apply_zero, Circle.coe_one, one_mul,
      mul_zero] at h0
    norm_num at h0

/-- **Zero-radius bound sharpness**: for $\varepsilon = 1$, $g(z) = B_{1, \{1/2\}}(z)$ is
holomorphic on $B(0, 2)$, maps $\overline{B}(0, 1)$ to $\overline{B}(0, 1)$ and
$\mathrm{sphere}(0, 1)$ to $\mathrm{sphere}(0, 1)$, and has zero $a = 1/2$ attaining equality
$\lVert a \rVert = (1 + 1)^{-1}$, showing that boundedness on $B(0, 1 + \varepsilon)$ in
`Complex.norm_lt_inv_of_mapsTo_ball_of_blaschke` cannot be dropped. -/
theorem blaschkeFactor_half_pole_sharpness :
    let g : ℂ → ℂ := blaschkeProduct 1 ({(1 / 2 : ℂ)} : Multiset ℂ)
    DifferentiableOn ℂ g (ball (0 : ℂ) (1 + 1)) ∧
      MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      MapsTo g (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) ∧
      ‖(1 / 2 : ℂ)‖ = (1 + 1 : ℝ)⁻¹ ∧
      ¬ BddAbove (norm '' (g '' ball (0 : ℂ) (1 + 1))) := by
  intro g
  have hA : IsUnitDiscBlaschkeZeros ({(1 / 2 : ℂ)} : Multiset ℂ) := by
    rw [isUnitDiscBlaschkeZeros_singleton]
    norm_num
  refine ⟨?_, ?_, mapsTo_blaschkeProduct_sphere 1 hA, by norm_num, ?_⟩
  · refine (analyticOnNhd_blaschkeProduct 1 {(1 / 2 : ℂ)}).differentiableOn.mono ?_
    intro z hz a ha hmul
    rw [Multiset.mem_singleton] at ha
    subst ha
    have hnorm : ‖starRingEnd ℂ (1 / 2 : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_conj, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hz' := mem_ball_zero_iff.mp hz
      linarith
    rw [hmul, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  · intro z hz
    rw [mem_closedBall_zero_iff]
    rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with hz1 | hz1
    · exact (norm_blaschkeProduct_eq_one 1 hA (mem_sphere_zero_iff_norm.mpr hz1)).le
    · exact norm_blaschkeProduct_le_one 1 hA (mem_ball_zero_iff.mpr hz1)
  · intro hbdd
    have heq : ∀ z ∈ ball (0 : ℂ) (1 + 1),
        g z * (({(1 / 2 : ℂ)} : Multiset ℂ).map fun a ↦ 1 - starRingEnd ℂ a * z).prod =
          ((1 : Circle) : ℂ) * (({(1 / 2 : ℂ)} : Multiset ℂ).map fun a ↦ z - a).prod := by
      intro z hz
      refine mul_prod_one_sub_conj_mul_eq 1 {(1 / 2 : ℂ)} fun a ha ↦ ?_
      rw [Multiset.mem_singleton] at ha
      subst ha
      exact one_sub_conj_mul_ne_zero_of_le_inv zero_lt_one (by norm_num) hz
    have hlt := norm_lt_inv_of_mapsTo_ball_of_blaschke zero_lt_one hA heq hbdd (1 / 2)
      (Multiset.mem_singleton_self _)
    norm_num at hlt

/-- **Empty-multiset sharpness witness**: the constant Blaschke product
`Complex.blaschkeProduct 1 0` satisfies `Complex.IsUnitDiscBlaschkeZeros 0` yet is not surjective
onto `Metric.closedBall (0 : ℂ) 1`, showing `A ≠ 0` is essential in
`Complex.surjOn_blaschkeProduct_closedBall`. -/
theorem const_one_not_surjOn_closedBall_witness :
    IsUnitDiscBlaschkeZeros (0 : Multiset ℂ) ∧
      ¬ SurjOn (blaschkeProduct 1 (0 : Multiset ℂ))
          (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  refine ⟨isUnitDiscBlaschkeZeros_zero, fun hsurj ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := hsurj (mem_closedBall_self zero_le_one)
  simp only [blaschkeProduct_zero, Circle.coe_one] at hz
  exact one_ne_zero hz

/-- **Positive rotation-rigidity witness**: for every $\varepsilon > 0$, $f(z) = i z$ satisfies all
hypotheses of `Complex.eq_circle_mul_of_mapsTo_dilated_ball`, maps $1 \in B(0, 1 + \varepsilon)$,
and is a nontrivial rotation ($f(1) = i \ne 1$). -/
theorem I_mul_dilated_ball_witness {ε : ℝ} (hε : 0 < ε) :
    let f : ℂ → ℂ := fun z ↦ Complex.I * z
    DifferentiableOn ℂ f (ball (0 : ℂ) (1 + ε)) ∧
      f '' closedBall (0 : ℂ) 1 = closedBall (0 : ℂ) 1 ∧
      MapsTo f (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) (1 + ε)) ∧
      (1 : ℂ) ∈ ball (0 : ℂ) (1 + ε) ∧
      f 1 ≠ 1 := by
  intro f
  refine ⟨differentiableOn_id.const_mul Complex.I, ?_, ?_, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      simpa [f] using hz
    · intro hw
      refine ⟨-Complex.I * w, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff] at hw ⊢
        simpa using hw
      · simp [f, ← mul_assoc]
  · intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simpa [f] using hz
  · rw [mem_ball_zero_iff, norm_one]
    linarith
  · intro h1
    have him := congrArg Complex.im h1
    simp [f] at him

end Witnesses

end Complex
