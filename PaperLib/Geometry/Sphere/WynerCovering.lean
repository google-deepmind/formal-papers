/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.Geometry.Sphere.CoveringRadius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Cap Covering Numbers and Wyner's Asymptotic Theorem

For a dimension `n : ℕ` and angular radius `θ : ℝ`, the spherical cap covering number
`InnerProductGeometry.sphericalCapCoveringNumber n θ` (`M_c(n, θ)`) is the minimum cardinality of a
finite subset `C` of the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` whose
closed spherical caps `Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ)` cover
the entire unit sphere.

In dimension `n ≥ 3`, orthogonal projection onto any unit direction pushes forward
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))` to a centered symmetric
`Beta ((n - 1) / 2, (n - 1) / 2)` distribution, identifying the uniform sphere measure of any
closed spherical cap at threshold `t ∈ [-1, 1]` with `ENNReal.ofReal (Metric.capVolume (n - 2) t)`
and yielding dimension-uniform two-sided asymptotics. Combining a union-bound lower estimate with
a greedy Tonelli covering argument and the spherical triangle inequality establishes Wyner's
asymptotic theorem `log M_c(n, θ) / n → -log (sin θ)` for `θ ∈ (0, π / 2)` and its exponential
covering-radius corollary `optSphericalCovRad n ⌊lam ^ n⌋₊ ≤ θ` whenever `lam * sin θ > 1`. A
six-point signed coordinate basis configuration on `EuclideanSpace ℝ (Fin 3)` certifies
`1 ≤ M_c(3, arccos (1 / √3)) ≤ 6`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InnerProductGeometry.sphericalCapCoveringNumber`: minimum size of a closed spherical cap cover
  of angular radius `θ` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`.
* `InnerProductGeometry.signedBasisCodeFinThree`: six-point signed coordinate basis covering code
  `{±e₀, ±e₁, ±e₂}` on `EuclideanSpace ℝ (Fin 3)`.

## Main results

* `InnerProductGeometry.sphericalCapCoveringNumber_def`,
  `InnerProductGeometry.exists_finset_closedSphericalCap_cover_card_eq`,
  `InnerProductGeometry.sphericalCapCoveringNumber_pos`,
  `InnerProductGeometry.sphericalCapCoveringNumber_le`,
  `InnerProductGeometry.optSphericalCovRad_le_of_sphericalCapCoveringNumber_le`: basic properties
  and covering-radius comparison for `sphericalCapCoveringNumber`.
* `InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_eq_ofReal_capVolume`,
  `InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_const`,
  `InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_toReal_eq_capVolume`,
  `InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_toReal_ge`,
  `InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_toReal_le`,
  `InnerProductGeometry.uniformSphereMeasure_closedSphericalCap_toReal_asymp`: exact Beta/slice cap
  measure identity, center independence, and two-sided uniform asymptotics for `n ≥ 3`.
* `InnerProductGeometry.tendsto_log_sphericalCapCoveringNumber_div`,
  `InnerProductGeometry.isLittleO_log_sphericalCapCoveringNumber_add`,
  `InnerProductGeometry.wyner_sphericalCapCoveringNumber`,
  `InnerProductGeometry.optSphericalCovRad_nat_floor_pow_le`,
  `InnerProductGeometry.optSphericalCovRad_pow_le`: Wyner's asymptotic cap covering theorem and
  exponential upper bounds on `optSphericalCovRad`.
* `InnerProductGeometry.signedBasisCodeFinThree_def`,
  `InnerProductGeometry.signedBasisCodeFinThree_card_le`,
  `InnerProductGeometry.sphericalCapCoveringNumber_three_arccos_inv_sqrt_three_le`,
  `InnerProductGeometry.one_le_sphericalCapCoveringNumber_three_arccos_inv_sqrt_three`: concrete
  octahedral covering witness on `EuclideanSpace ℝ (Fin 3)`.

## References

* K. Böröczky, Jr., *Finite Packing and Covering*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511546587`.
* C. A. Rogers, *Covering a sphere with spheres*, Mathematika **10** (1963), 157–164,
  `doi:10.1112/s0025579300004083`.
* K. Böröczky and G. Wintsche, *Covering the sphere by equal spherical balls*, in *Algorithms and
  Combinatorics*, Springer, 2003, 235–251, `doi:10.1007/978-3-642-55566-4_10`.
* I. Dumer, *Covering spheres with spheres*, Discrete Comput. Geom. **38** (2007), 665–679,
  `doi:10.1007/s00454-007-9000-7`.
* Bardia Zadeh, George A. Constantinides, *Direction-Preserving Number Representations*,
  arXiv:2605.07662 (2026) (source licensed under CC BY 4.0).

## Tags

spherical cap covering, Wyner's theorem, uniform sphere measure, covering radius
-/

public section

open scoped InnerProductSpace Asymptotics

namespace InnerProductGeometry

/-! ### 1. Spherical Cap Covering Number `M_c(n, θ)` -/

section SphericalCapCoveringNumber

/-- The spherical cap covering number `M_c(n, θ)`, defined as the minimum cardinality of a finite
subset `C` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` whose closed spherical caps
`Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ)` cover the unit sphere. -/
@[expose] noncomputable def sphericalCapCoveringNumber (n : ℕ) (θ : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
    C.card = m ∧
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        ⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ)}

/-- Definitional unfolding of `InnerProductGeometry.sphericalCapCoveringNumber`. -/
theorem sphericalCapCoveringNumber_def (n : ℕ) (θ : ℝ) :
    sphericalCapCoveringNumber n θ =
      sInf {m : ℕ | ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        C.card = m ∧
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
            ⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ)} :=
  (rfl)

/-- For every `n : ℕ` and `θ ∈ (0, π)`, there exists a finite cover `C` of the unit sphere in
`EuclideanSpace ℝ (Fin n)` by closed spherical caps of angular radius `θ` achieving cardinality
`sphericalCapCoveringNumber n θ`. -/
theorem exists_finset_closedSphericalCap_cover_card_eq (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      C.card = sphericalCapCoveringNumber n θ ∧
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          ⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ) := by
  set ρ : ℝ := 2 * Real.sin (θ / 2)
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos hθ.1 zero_lt_two)
      (by linarith [hθ.2, Real.pi_pos])
  have hρ_pos : 0 < ρ := mul_pos zero_lt_two hsin_pos
  obtain ⟨C, _, hcov, _⟩ := Metric.exists_finset_closedSphericalCap_cover
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) hρ_pos
  have hcos : 1 - ρ ^ 2 / 2 = Real.cos θ := by
    have htwo : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [htwo]
    dsimp [ρ]
    ring
  rw [hcos] at hcov
  exact Nat.sInf_mem (s := {m : ℕ | ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
    C.card = m ∧
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        ⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ)})
    ⟨C.card, C, rfl, hcov⟩

/-- For `1 ≤ n` and `θ ∈ (0, π)`, at least one cap is needed to cover the unit sphere:
`1 ≤ sphericalCapCoveringNumber n θ`. -/
theorem sphericalCapCoveringNumber_pos {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    1 ≤ sphericalCapCoveringNumber n θ := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_closedSphericalCap_cover_card_eq n hθ
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have hu₀ := hcov (Set.mem_univ u₀)
  simp only [Set.mem_iUnion, exists_prop] at hu₀
  obtain ⟨c, hc, _⟩ := hu₀
  rw [← hcard]
  exact Finset.card_pos.2 ⟨c, hc⟩

/-- Any finite cover `C` of the unit sphere in `EuclideanSpace ℝ (Fin n)` by closed spherical caps
of threshold `Real.cos θ` satisfies `sphericalCapCoveringNumber n θ ≤ C.card`. -/
theorem sphericalCapCoveringNumber_le {n : ℕ} {θ : ℝ}
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hcov : (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
      ⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ)) :
    sphericalCapCoveringNumber n θ ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hcov⟩

/-- For `2 ≤ n` and `θ ∈ (0, π)`, if `sphericalCapCoveringNumber n θ ≤ m`, then the optimal
`m`-point covering radius satisfies `optSphericalCovRad n m ≤ θ`. -/
theorem optSphericalCovRad_le_of_sphericalCapCoveringNumber_le {n m : ℕ} (hn : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hm : sphericalCapCoveringNumber n θ ≤ m) :
    optSphericalCovRad n m ≤ θ := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_closedSphericalCap_cover_card_eq n hθ
  have hpos : 1 ≤ C.card := hcard ▸ sphericalCapCoveringNumber_pos (by omega) hθ
  have hC_ne : C.Nonempty := Finset.card_pos.1 hpos
  have hrad : sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤ θ :=
    (sphericalCovRad_le_iff_closedSphericalCap C hC_ne ⟨hθ.1.le, hθ.2.le⟩).2 hcov
  exact (optSphericalCovRad_antitone hn hm).trans
    ((optSphericalCovRad_le_of_card_eq hcard).trans hrad)

end SphericalCapCoveringNumber

/-! ### 2. Exact Uniform Sphere Cap Measure and Uniform Asymptotics -/

section CapMeasureFormula

open MeasureTheory

private lemma inv_beta_half_eq_unitBallVolume_ratio {d : ℕ} (hd : 1 ≤ d) :
    (ProbabilityTheory.beta (1 / 2) (((d : ℝ) + 1) / 2))⁻¹ =
      Metric.unitBallVolume (d - 1) / Metric.unitBallVolume d := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 by ring,
    Metric.unitBallVolume_pred_div_unitBallVolume hd, inv_div]

private lemma ici_inter_Ioo_ae_eq_Ioc {t : ℝ} (ht : -1 ≤ t) (g : ℝ → ℝ) :
    (fun z : ℝ ↦ ENNReal.ofReal ((Set.Ici t ∩ Set.Ioo (-1 : ℝ) 1).indicator g z)) =ᵐ[
      volume] fun z : ℝ ↦ ENNReal.ofReal ((Set.Ioc t 1).indicator g z) := by
  have hnull : volume ({t} ∪ {1} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton t) (measure_singleton 1)
  refine ae_iff.2 (measure_mono_null (fun z hz ↦ ?_) hnull)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
  have hiff : z ∈ Set.Ici t ∩ Set.Ioo (-1 : ℝ) 1 ↔ z ∈ Set.Ioc t 1 := by
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ioc]
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), h3.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.le, lt_of_le_of_lt ht h1, lt_of_le_of_ne h2 hnot.2⟩⟩
  by_cases hmem : z ∈ Set.Ioc t 1
  · change ¬ (ENNReal.ofReal ((Set.Ici t ∩ Set.Ioo (-1 : ℝ) 1).indicator g z) =
      ENNReal.ofReal ((Set.Ioc t 1).indicator g z)) at hz
    exact hz (by rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.2 hmem)])
  · change ¬ (ENNReal.ofReal ((Set.Ici t ∩ Set.Ioo (-1 : ℝ) 1).indicator g z) =
      ENNReal.ofReal ((Set.Ioc t 1).indicator g z)) at hz
    exact hz (by rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.1 hmem)])

/-- In dimension `n ≥ 3`, the uniform sphere measure of any closed spherical cap
`Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t` for `t ∈ [-1, 1]` equals
`ENNReal.ofReal (Metric.capVolume (n - 2) t)`. -/
theorem uniformSphereMeasure_closedSphericalCap_eq_ofReal_capVolume {n : ℕ} (hn : 3 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t) =
      ENNReal.ofReal (Metric.capVolume (n - 2) t) := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let d : ℕ := n - 2
  have hd : 1 ≤ d := by omega
  have hd_real : (d : ℝ) = (n : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ n)
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha_eq : a = ((d : ℝ) + 1) / 2 := by dsimp [a]; rw [hd_real]; ring
  have ha_ge : (1 : ℝ) ≤ a := by
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  -- Step 1: Identify the cap measure with the centered Beta(a, a) slice integral.
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪(v : E), (u : E)⟫_ℝ
  have hf_meas : Measurable f := by fun_prop
  have hcap_eq : Metric.closedSphericalCap (v : E) t = f ⁻¹' Set.Ici t := by
    ext u
    simp only [Metric.mem_closedSphericalCap, Set.mem_preimage, Set.mem_Ici, f, real_inner_comm]
  have hlaw : σ.map f = (ProbabilityTheory.betaMeasure a a).map (fun x : ℝ ↦ -1 + 2 * x) := by
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure
      (by simpa [E] using (by omega : 2 ≤ n)) (v : E)]
    simp only [finrank_euclideanSpace_fin, norm_eq_of_mem_sphere v, one_mul, a]
  let g : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a
  have hb_pos : 0 < ProbabilityTheory.beta (1 / 2) a :=
    ProbabilityTheory.beta_pos (by norm_num) ha_pos
  have hstep1 : σ (Metric.closedSphericalCap (v : E) t) =
      ∫⁻ z in Set.Ici t, (Set.Ioo (-1 : ℝ) 1).indicator
        (fun z ↦ ENNReal.ofReal (g z)) z ∂volume := by
    rw [hcap_eq, ← Measure.map_apply hf_meas measurableSet_Ici, hlaw,
      TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
      withDensity_apply _ measurableSet_Ici]
  have hstep2 : (∫⁻ z in Set.Ici t, (Set.Ioo (-1 : ℝ) 1).indicator
        (fun z ↦ ENNReal.ofReal (g z)) z ∂volume) =
      ∫⁻ z, ENNReal.ofReal ((Set.Ici t ∩ Set.Ioo (-1 : ℝ) 1).indicator g z) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzt : z ∈ Set.Ici t <;> by_cases hzo : z ∈ Set.Ioo (-1 : ℝ) 1 <;>
      simp [hzt, hzo]
  -- Step 2: Replace the open-closed slice by Ioc t 1 a.e. and pass to the Bochner integral.
  have hg_cont : Continuous g :=
    ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
  have hg_int : Integrable ((Set.Ioc t 1).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).1 (hg_cont.intervalIntegrable t 1))
  have hg_nn : 0 ≤ᵐ[volume] (Set.Ioc t 1).indicator g := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ Set.Ioc t 1
    · rw [Set.indicator_of_mem hz]
      have h1 : -1 ≤ z := le_trans ht.1 hz.1.le
      have h2 : z ≤ 1 := hz.2
      exact div_nonneg (Real.rpow_nonneg (by nlinarith) _) hb_pos.le
    · simp [hz]
  -- Step 3: Match the Beta normalization factor to the unit-ball volume ratio in capVolume.
  have hreal_eq : (∫ z : ℝ, (Set.Ioc t 1).indicator g z ∂volume) = Metric.capVolume d t := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht.2]
    simp only [g, intervalIntegral.integral_div]
    rw [div_eq_inv_mul, ha_eq, inv_beta_half_eq_unitBallVolume_ratio hd,
      show ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 by ring, ← Metric.capVolume_def]
  rw [hstep1, hstep2, lintegral_congr_ae (ici_inter_Ioo_ae_eq_Ioc ht.1 g),
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hreal_eq]

/-- In dimension `n ≥ 3`, the uniform sphere measure of a closed spherical cap
`Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t` is independent of the center
`v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
theorem uniformSphereMeasure_closedSphericalCap_const {n : ℕ} (hn : 3 ≤ n)
    (v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (w : EuclideanSpace ℝ (Fin n)) t) := by
  rcases lt_or_ge t (-1) with hlt | hge
  · rw [Metric.closedSphericalCap_eq_univ_of_le_neg_one v hlt.le,
      Metric.closedSphericalCap_eq_univ_of_le_neg_one w hlt.le]
  · rcases le_or_gt t 1 with hle | hgt
    · rw [uniformSphereMeasure_closedSphericalCap_eq_ofReal_capVolume hn v ⟨hge, hle⟩,
        uniformSphereMeasure_closedSphericalCap_eq_ofReal_capVolume hn w ⟨hge, hle⟩]
    · rw [Metric.closedSphericalCap_eq_empty_of_one_lt v hgt,
        Metric.closedSphericalCap_eq_empty_of_one_lt w hgt]

/-- For `n ≥ 3`, `v` on the unit sphere, and `t ∈ [-1, 1]`, the real-valued uniform sphere
measure of `Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t` equals
`Metric.capVolume (n - 2) t`. -/
theorem uniformSphereMeasure_closedSphericalCap_toReal_eq_capVolume {n : ℕ} (hn : 3 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t)).toReal =
      Metric.capVolume (n - 2) t := by
  rw [uniformSphereMeasure_closedSphericalCap_eq_ofReal_capVolume hn v ht,
    ENNReal.toReal_ofReal (Metric.capVolume_nonneg (n - 2) ht)]

/-- Two-sided dimension-uniform cap measure asymptotics on `EuclideanSpace ℝ (Fin n)` for
`n ≥ 3` and `t ∈ [0, 1]`. -/
theorem uniformSphereMeasure_closedSphericalCap_toReal_asymp {n : ℕ} (hn : 3 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
        ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / (t * Real.sqrt ((n : ℝ) - 2) + 1)) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t)).toReal ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t)).toReal ≤
        (65 / (2 * Real.sqrt Real.pi)) *
          ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / (t * Real.sqrt ((n : ℝ) - 2) + 1)) := by
  have ht_icc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [uniformSphereMeasure_closedSphericalCap_toReal_eq_capVolume hn v ht_icc]
  have hasymp := Metric.capVolume_asymp (d := n - 2) (by omega) ht
  have hd_real : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    exact_mod_cast Nat.cast_sub (by omega : 2 ≤ n)
  rw [hd_real, show ((n : ℝ) - 2 + 1) / 2 = ((n : ℝ) - 1) / 2 by ring] at hasymp
  exact hasymp

/-- Dimension-uniform lower bound on the uniform sphere measure of `Metric.closedSphericalCap v t`
for `n ≥ 3` and `t ∈ [0, 1]`. -/
theorem uniformSphereMeasure_closedSphericalCap_toReal_ge {n : ℕ} (hn : 3 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
        ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / (t * Real.sqrt ((n : ℝ) - 2) + 1)) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t)).toReal :=
  (uniformSphereMeasure_closedSphericalCap_toReal_asymp hn v ht).1

/-- Dimension-uniform upper bound on the uniform sphere measure of `Metric.closedSphericalCap v t`
for `n ≥ 3` and `t ∈ [0, 1]`. -/
theorem uniformSphereMeasure_closedSphericalCap_toReal_le {n : ℕ} (hn : 3 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin n)) t)).toReal ≤
      (65 / (2 * Real.sqrt Real.pi)) *
        ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / (t * Real.sqrt ((n : ℝ) - 2) + 1)) :=
  (uniformSphereMeasure_closedSphericalCap_toReal_asymp hn v ht).2

end CapMeasureFormula

/-! ### 3. Greedy Tonelli Covering and Wyner's Asymptotic Theorem -/

section WynerAsymptotics

open MeasureTheory

private noncomputable def unitSphereBase (n : ℕ) (hn : 1 ≤ n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

private lemma exists_ge_of_lintegral_eq {S : Type*} [MeasurableSpace S]
    (σ : Measure S) [IsProbabilityMeasure σ] {g : S → ENNReal} (hg : Measurable g)
    (hg_le : ∀ x : S, g x ≤ 1) {c : ENNReal} (hc : c ≤ 1) (hint : (∫⁻ x : S, g x ∂σ) = c) :
    ∃ x : S, c ≤ g x := by
  by_contra hnot
  push Not at hnot
  have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  have hg_lt_top : ∀ x : S, g x < ⊤ := fun x ↦ lt_of_lt_of_le (hnot x) le_top
  have hreal_int : (∫ x : S, (g x).toReal ∂σ) = c.toReal := by
    rw [integral_toReal hg.aemeasurable (Filter.Eventually.of_forall hg_lt_top), hint]
  have hg_int : Integrable (fun x : S ↦ (g x).toReal) σ := by
    refine Integrable.of_bound hg.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le x)
  let φ : S → ℝ := fun x ↦ c.toReal - (g x).toReal
  have hφ_nn : 0 ≤ᵐ[σ] φ := Filter.Eventually.of_forall fun x ↦
    sub_nonneg.2 (ENNReal.toReal_mono hc_ne_top (hnot x).le)
  have hφ_int : Integrable φ σ := (integrable_const c.toReal).sub hg_int
  have hφ_zero : ∫ x : S, φ x ∂σ = 0 := by
    rw [integral_sub (integrable_const c.toReal) hg_int, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, hreal_int, sub_self]
  have hφ_ae : φ =ᵐ[σ] 0 := (integral_eq_zero_iff_of_nonneg_ae hφ_nn hφ_int).1 hφ_zero
  have hae_ne : (ae σ).NeBot := ae_neBot.2 fun h0 ↦ by
    have h1 : σ Set.univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  obtain ⟨x, hx0⟩ := hφ_ae.exists
  have hlt_x : (g x).toReal < c.toReal := ENNReal.toReal_strict_mono hc_ne_top (hnot x)
  have hsub_eq : c.toReal - (g x).toReal = 0 := hx0
  linarith

private lemma exists_greedy_cap_step {n : ℕ} (hn : 3 ≤ n)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hU : MeasurableSet U) (r : ℝ) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := TauCeti.Probability.uniformSphereMeasure E
    let v₀ := unitSphereBase n (by omega)
    ∃ x : Metric.sphere (0 : E) 1,
      (σ (U ∪ Metric.closedSphericalCap (x : E) r)ᶜ).toReal ≤
        (1 - (σ (Metric.closedSphericalCap (v₀ : E) r)).toReal) * (σ Uᶜ).toReal := by
  intro E σ v₀
  have : Nontrivial E := ⟨⟨(v₀ : E), 0, ne_zero_of_mem_sphere one_ne_zero v₀⟩⟩
  let S := Metric.sphere (0 : E) 1
  -- Step 1: Express the uncovered-cap gain g(x) = σ(Cap(x, r) \ U) via the product indicator f.
  let A : Set (S × S) :=
    {p : S × S | r ≤ ⟪(p.2 : E), (p.1 : E)⟫_ℝ} ∩ (Prod.snd ⁻¹' Uᶜ)
  have hcont : Continuous (fun p : S × S ↦ ⟪(p.2 : E), (p.1 : E)⟫_ℝ) :=
    (continuous_subtypeVal.comp continuous_snd).inner
      (continuous_subtypeVal.comp continuous_fst)
  have hA : MeasurableSet A :=
    (isClosed_le continuous_const hcont).measurableSet.inter (measurable_snd hU.compl)
  let f : S → S → ENNReal := fun x y ↦ A.indicator (1 : S × S → ENNReal) (x, y)
  have hf : Measurable (Function.uncurry f) := measurable_one.indicator hA
  let g : S → ENNReal := fun x ↦ σ (Metric.closedSphericalCap (x : E) r \ U)
  have hg_eq : ∀ x : S, g x = ∫⁻ y : S, f x y ∂σ := fun x ↦ by
    have hslice : (fun y : S ↦ f x y) =
        (Metric.closedSphericalCap (x : E) r \ U).indicator (1 : S → ENNReal) := by
      ext y
      by_cases hy : y ∈ Metric.closedSphericalCap (x : E) r \ U
      · have hxy : (x, y) ∈ A :=
          ⟨by simpa [Metric.mem_closedSphericalCap, real_inner_comm] using hy.1, hy.2⟩
        dsimp only [f]
        rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hy]
        rfl
      · have hxy : (x, y) ∉ A := fun h ↦
          hy ⟨by simpa [Metric.mem_closedSphericalCap, real_inner_comm] using h.1, h.2⟩
        dsimp only [f]
        rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hy]
    dsimp only [g]
    simp_rw [hslice]
    rw [lintegral_indicator_one
      ((Metric.isClosed_closedSphericalCap (x : E) r).measurableSet.diff hU)]
  have hg_meas : Measurable g := by
    rw [show g = fun x : S ↦ ∫⁻ y : S, f x y ∂σ from funext hg_eq]
    exact hf.lintegral_prod_right
  -- Step 2: Apply Tonelli's theorem and center invariance to evaluate ∫⁻ g dσ.
  let c : ENNReal := σ (Metric.closedSphericalCap (v₀ : E) r) * σ Uᶜ
  have htonelli : (∫⁻ x : S, g x ∂σ) = c := by
    simp_rw [hg_eq]
    rw [lintegral_lintegral_swap hf.aemeasurable]
    have hinner : ∀ y : S, (∫⁻ x : S, f x y ∂σ) =
        Uᶜ.indicator (fun _ ↦ σ (Metric.closedSphericalCap (v₀ : E) r)) y := fun y ↦ by
      by_cases hy : y ∈ Uᶜ
      · have hslice : (fun x : S ↦ f x y) =
            (Metric.closedSphericalCap (y : E) r).indicator (1 : S → ENNReal) := by
          ext x
          by_cases hx : x ∈ Metric.closedSphericalCap (y : E) r
          · have hxy : (x, y) ∈ A := by
              refine ⟨?_, hy⟩
              change r ≤ ⟪(y : E), (x : E)⟫_ℝ
              rw [real_inner_comm]
              exact Metric.mem_closedSphericalCap.1 hx
            dsimp only [f]
            rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hx]
            rfl
          · have hxy : (x, y) ∉ A := fun h ↦
              hx (Metric.mem_closedSphericalCap.2 (by rw [real_inner_comm]; exact h.1))
            dsimp only [f]
            rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hx]
        simp_rw [hslice]
        rw [lintegral_indicator_one (Metric.isClosed_closedSphericalCap (y : E) r).measurableSet,
          Set.indicator_of_mem hy, uniformSphereMeasure_closedSphericalCap_const hn y v₀ r]
      · have hslice : (fun x : S ↦ f x y) = 0 := by
          ext x
          have hxy : (x, y) ∉ A := fun h ↦ hy h.2
          dsimp only [f]
          rw [Set.indicator_of_notMem hxy, Pi.zero_apply]
        simp_rw [hslice]
        rw [Set.indicator_of_notMem hy]
        change (∫⁻ _ : S, (0 : ENNReal) ∂σ) = 0
        exact lintegral_zero
    simp_rw [hinner]
    rw [lintegral_indicator_const hU.compl _]
  -- Step 3: Pick x achieving g(x) ≥ c and deduce the multiplicative contraction of σ(Uᶜ).
  have hc_le_one : c ≤ 1 := by
    calc c = σ (Metric.closedSphericalCap (v₀ : E) r) * σ Uᶜ := rfl
      _ ≤ 1 * 1 := mul_le_mul' ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      _ = 1 := one_mul 1
  obtain ⟨x, hx⟩ := exists_ge_of_lintegral_eq σ hg_meas
    (fun z ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ) hc_le_one htonelli
  refine ⟨x, ?_⟩
  have hset_eq : (U ∪ Metric.closedSphericalCap (x : E) r)ᶜ =
      Uᶜ \ (Metric.closedSphericalCap (x : E) r \ U) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not]
    tauto
  have hmeas_diff : MeasurableSet (Metric.closedSphericalCap (x : E) r \ U) :=
    (Metric.isClosed_closedSphericalCap (x : E) r).measurableSet.diff hU
  have hsub : Metric.closedSphericalCap (x : E) r \ U ⊆ Uᶜ := Set.sdiff_subset_iff.2 (by simp)
  have hmeas_le : σ (U ∪ Metric.closedSphericalCap (x : E) r)ᶜ ≤ σ Uᶜ - c := by
    rw [hset_eq, measure_sdiff hsub hmeas_diff.nullMeasurableSet (measure_ne_top σ _)]
    exact tsub_le_tsub_left hx (σ Uᶜ)
  have hle_real := ENNReal.toReal_mono (ENNReal.sub_ne_top (measure_ne_top σ Uᶜ)) hmeas_le
  have hc_le_U : c ≤ σ Uᶜ := by
    calc c = σ (Metric.closedSphericalCap (v₀ : E) r) * σ Uᶜ := rfl
      _ ≤ 1 * σ Uᶜ := mul_le_mul_of_nonneg_right
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) bot_le
      _ = σ Uᶜ := one_mul _
  rw [ENNReal.toReal_sub_of_le hc_le_U (measure_ne_top σ Uᶜ), ENNReal.toReal_mul] at hle_real
  linarith

private lemma exists_greedy_cap_cover {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (k : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := TauCeti.Probability.uniformSphereMeasure E
    let v₀ := unitSphereBase n (by omega)
    ∃ C : Finset (Metric.sphere (0 : E) 1),
      C.card ≤ k ∧
        (σ (⋃ c ∈ C, Metric.closedSphericalCap (c : E) r)ᶜ).toReal ≤
          Real.exp (-(k : ℝ) * (σ (Metric.closedSphericalCap (v₀ : E) r)).toReal) := by
  intro E σ v₀
  have : Nontrivial E := ⟨⟨(v₀ : E), 0, ne_zero_of_mem_sphere one_ne_zero v₀⟩⟩
  let μ : ℝ := (σ (Metric.closedSphericalCap (v₀ : E) r)).toReal
  have hμ_le_one : μ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (Set.subset_univ _) :
        σ (Metric.closedSphericalCap (v₀ : E) r) ≤ σ Set.univ))
  have h1m_nn : 0 ≤ 1 - μ := sub_nonneg.2 hμ_le_one
  have hind : ∀ m : ℕ, ∃ C : Finset (Metric.sphere (0 : E) 1),
      C.card ≤ m ∧
        (σ (⋃ c ∈ C, Metric.closedSphericalCap (c : E) r)ᶜ).toReal ≤ (1 - μ) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, le_rfl, ?_⟩
      simp
    | succ m ih =>
      obtain ⟨C, hcard, hcov⟩ := ih
      let U : Set (Metric.sphere (0 : E) 1) := ⋃ c ∈ C, Metric.closedSphericalCap (c : E) r
      have hU : MeasurableSet U :=
        Finset.measurableSet_biUnion C fun c _ ↦
          (Metric.isClosed_closedSphericalCap (c : E) r).measurableSet
      obtain ⟨x, hx⟩ := exists_greedy_cap_step hn hU r
      refine ⟨insert x C, (Finset.card_insert_le x C).trans (Nat.succ_le_succ hcard), ?_⟩
      have hunion : (⋃ c ∈ insert x C, Metric.closedSphericalCap (c : E) r) =
          U ∪ Metric.closedSphericalCap (x : E) r := by
        rw [Finset.set_biUnion_insert, Set.union_comm]
      rw [hunion]
      calc (σ (U ∪ Metric.closedSphericalCap (x : E) r)ᶜ).toReal
          ≤ (1 - μ) * (σ Uᶜ).toReal := hx
        _ ≤ (1 - μ) * (1 - μ) ^ m := mul_le_mul_of_nonneg_left hcov h1m_nn
        _ = (1 - μ) ^ (m + 1) := (pow_succ' (1 - μ) m).symm
  obtain ⟨C, hcard, hpow⟩ := hind k
  refine ⟨C, hcard, hpow.trans ?_⟩
  have hexp : 1 - μ ≤ Real.exp (-μ) := by linarith [Real.add_one_le_exp (-μ)]
  calc (1 - μ) ^ k ≤ (Real.exp (-μ)) ^ k := pow_le_pow_left₀ h1m_nn hexp k
    _ = Real.exp (-(k : ℝ) * μ) := by rw [← Real.exp_natCast_mul]; ring_nf

private lemma univ_subset_iUnion_closedSphericalCap_of_measure_lt {n : ℕ} (hn : 3 ≤ n)
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    {θ₁ δ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo 0 Real.pi) (hδ : δ ∈ Set.Ioo 0 Real.pi)
    (hθ : θ₁ + δ ∈ Set.Ioo 0 Real.pi)
    (hlt : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos θ₁))ᶜ <
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap (unitSphereBase n (by omega) : EuclideanSpace ℝ (Fin n))
          (Real.cos δ))) :
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
      ⋃ c ∈ C, Metric.closedSphericalCap (c : EuclideanSpace ℝ (Fin n)) (Real.cos (θ₁ + δ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let v₀ := unitSphereBase n (by omega)
  intro z _
  by_contra hz
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and,
    Metric.mem_closedSphericalCap, not_le] at hz
  have hsub : Metric.closedSphericalCap (z : E) (Real.cos δ) ⊆
      (⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ₁))ᶜ := by
    intro y hy
    rw [Metric.mem_closedSphericalCap] at hy
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and,
      Metric.mem_closedSphericalCap, not_le]
    intro c hc
    have hyz_ang : InnerProductGeometry.angle (y : E) (z : E) ≤ δ := by
      rw [inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere z)]
        at hy
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨hδ.1.le, hδ.2.le⟩
        ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 hy
    have hzc_ang : θ₁ + δ < InnerProductGeometry.angle (z : E) (c : E) := by
      have hzc := hz c hc
      rw [inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere z) (norm_eq_of_mem_sphere c)]
        at hzc
      exact (Real.strictAntiOn_cos.lt_iff_gt ⟨angle_nonneg _ _, angle_le_pi _ _⟩
        ⟨hθ.1.le, hθ.2.le⟩).1 hzc
    have htri := angle_le_angle_add_angle (z : E) (y : E) (c : E)
    rw [angle_comm (z : E) (y : E)] at htri
    have hyc_ang : θ₁ < InnerProductGeometry.angle (y : E) (c : E) := by linarith
    rw [inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere c)]
    exact Real.strictAntiOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hyc_ang
  have hmeas_le : σ (Metric.closedSphericalCap (v₀ : E) (Real.cos δ)) ≤
      σ (⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ₁))ᶜ := by
    rw [uniformSphereMeasure_closedSphericalCap_const hn v₀ z (Real.cos δ)]
    exact measure_mono hsub
  exact not_lt_of_ge hmeas_le hlt

private lemma cos_sin_cap_lower_bound {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := TauCeti.Probability.uniformSphereMeasure E
    let v₀ := unitSphereBase n (by omega)
    let c₁ := Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))
    (c₁ / (2 * (n : ℝ))) * (Real.sin α) ^ ((n : ℝ) - 1) ≤
      (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos α))).toReal := by
  intro E σ v₀ c₁
  have hα_pi : α ∈ Set.Ioo 0 Real.pi := ⟨hα.1, lt_trans hα.2 (half_lt_self Real.pi_pos)⟩
  have hcos_nn : 0 ≤ Real.cos α :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩).le
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hlow := uniformSphereMeasure_closedSphericalCap_toReal_ge hn v₀ ⟨hcos_nn, hcos_le⟩
  have hsin_sq : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pi.1 hα_pi.2
  have hrpow : (1 - Real.cos α ^ 2) ^ (((n : ℝ) - 1) / 2) = (Real.sin α) ^ ((n : ℝ) - 1) := by
    rw [hsin_sq, ← Real.rpow_natCast (Real.sin α) 2, ← Real.rpow_mul hsin_pos.le]
    congr 1
    ring
  have hden_le : Real.cos α * Real.sqrt ((n : ℝ) - 2) + 1 ≤ 2 * (n : ℝ) := by
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt ((n : ℝ) - 2) ≤ (n : ℝ) := by
      have h1 : Real.sqrt ((n : ℝ) - 2) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      exact h1.trans h2
    have hmul_le : Real.cos α * Real.sqrt ((n : ℝ) - 2) ≤ 1 * (n : ℝ) :=
      mul_le_mul hcos_le hsqrt_le (Real.sqrt_nonneg _) zero_le_one
    linarith
  have hden_pos : 0 < Real.cos α * Real.sqrt ((n : ℝ) - 2) + 1 := by positivity
  have hdiv : (Real.sin α) ^ ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤
      (1 - Real.cos α ^ 2) ^ (((n : ℝ) - 1) / 2) /
        (Real.cos α * Real.sqrt ((n : ℝ) - 2) + 1) := by
    rw [hrpow]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hsin_pos.le _) hden_pos hden_le
  have hc₁_nn : 0 ≤ c₁ := by positivity
  calc (c₁ / (2 * (n : ℝ))) * (Real.sin α) ^ ((n : ℝ) - 1)
      = c₁ * ((Real.sin α) ^ ((n : ℝ) - 1) / (2 * (n : ℝ))) := by ring
    _ ≤ c₁ * ((1 - Real.cos α ^ 2) ^ (((n : ℝ) - 1) / 2) /
          (Real.cos α * Real.sqrt ((n : ℝ) - 2) + 1)) :=
        mul_le_mul_of_nonneg_left hdiv hc₁_nn
    _ ≤ (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos α))).toReal := hlow

private lemma wyner_lower_bound_eventually {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let c₂ : ℝ := 65 / (2 * Real.sqrt Real.pi)
    ∀ᶠ n : ℕ in Filter.atTop,
      -Real.log (Real.sin θ) + (Real.log (Real.sin θ) - Real.log c₂) / (n : ℝ) ≤
        Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ) := by
  intro c₂
  refine Filter.eventually_atTop.2 ⟨3, fun n hn ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let v₀ := unitSphereBase n (by omega)
  have : Nontrivial E := ⟨⟨(v₀ : E), 0, ne_zero_of_mem_sphere one_ne_zero v₀⟩⟩
  have hθ_pi : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  obtain ⟨C, hcard, hcov⟩ := exists_finset_closedSphericalCap_cover_card_eq n hθ_pi
  have hcos_nn : 0 ≤ Real.cos θ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pi.1 hθ_pi.2
  have hsin_sq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hrpow : (1 - Real.cos θ ^ 2) ^ (((n : ℝ) - 1) / 2) = (Real.sin θ) ^ ((n : ℝ) - 1) := by
    rw [hsin_sq, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_pos.le]
    congr 1
    ring
  have hup_cap : (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ))).toReal ≤
      c₂ * (Real.sin θ) ^ ((n : ℝ) - 1) := by
    have hup := uniformSphereMeasure_closedSphericalCap_toReal_le hn v₀ ⟨hcos_nn, hcos_le⟩
    have hden_ge : 1 ≤ Real.cos θ * Real.sqrt ((n : ℝ) - 2) + 1 := by
      have : 0 ≤ Real.cos θ * Real.sqrt ((n : ℝ) - 2) :=
        mul_nonneg hcos_nn (Real.sqrt_nonneg _)
      linarith
    have hdiv_le : (1 - Real.cos θ ^ 2) ^ (((n : ℝ) - 1) / 2) /
          (Real.cos θ * Real.sqrt ((n : ℝ) - 2) + 1) ≤
        (Real.sin θ) ^ ((n : ℝ) - 1) := by
      rw [hrpow]
      exact div_le_self (Real.rpow_nonneg hsin_pos.le _) hden_ge
    exact hup.trans (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
  have hunion_le : (1 : ENNReal) ≤
      (C.card : ENNReal) * σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ)) := by
    calc (1 : ENNReal) = σ Set.univ := measure_univ.symm
      _ ≤ σ (⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ)) := measure_mono hcov
      _ ≤ ∑ c ∈ C, σ (Metric.closedSphericalCap (c : E) (Real.cos θ)) :=
          measure_biUnion_finset_le C _
      _ = ∑ _c ∈ C, σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          exact uniformSphereMeasure_closedSphericalCap_const hn c v₀ (Real.cos θ)
      _ = (C.card : ENNReal) * σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hreal_one : (1 : ℝ) ≤
      (sphericalCapCoveringNumber n θ : ℝ) *
        (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ))).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top σ _)) hunion_le
    simpa [hcard] using h1
  have hprod_ge : (1 : ℝ) ≤
      (sphericalCapCoveringNumber n θ : ℝ) * (c₂ * (Real.sin θ) ^ ((n : ℝ) - 1)) :=
    hreal_one.trans (mul_le_mul_of_nonneg_left hup_cap (Nat.cast_nonneg _))
  have hM_pos : 0 < (sphericalCapCoveringNumber n θ : ℝ) := by
    have hpos : 1 ≤ sphericalCapCoveringNumber n θ :=
      sphericalCapCoveringNumber_pos (by omega) hθ_pi
    exact_mod_cast (by omega : 0 < sphericalCapCoveringNumber n θ)
  have hc₂_pos : 0 < c₂ := by positivity
  have hrpow_pos : 0 < (Real.sin θ) ^ ((n : ℝ) - 1) := Real.rpow_pos_of_pos hsin_pos _
  have hlog := Real.log_le_log zero_lt_one hprod_ge
  rw [Real.log_one, Real.log_mul hM_pos.ne' (mul_pos hc₂_pos hrpow_pos).ne',
    Real.log_mul hc₂_pos.ne' hrpow_pos.ne', Real.log_rpow hsin_pos] at hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
  linarith

private lemma c₁_lt_one :
    Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi)) < 1 := by
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hsq : 1 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  rw [div_lt_one (by positivity)]
  linarith

private lemma greedy_cover_step_count_bound {n : ℕ} (hn3 : 3 ≤ n) (hn_pos : 0 < (n : ℝ))
    {θ₁ : ℝ} (hδ_ioo : (1 / (n : ℝ)) ∈ Set.Ioo 0 (Real.pi / 2))
    (hθ₁_ioo : θ₁ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let E := EuclideanSpace ℝ (Fin n)
    let σ := TauCeti.Probability.uniformSphereMeasure E
    let v₀ := unitSphereBase n (by omega)
    let c₁ := Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))
    let K₁ := (4 * (-Real.log c₁) + 16) / c₁
    let δ := 1 / (n : ℝ)
    let μ₁ := (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ₁))).toReal
    let μδ := (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos δ))).toReal
    let k : ℕ := ⌊-Real.log μδ / μ₁⌋₊ + 1
    0 < μδ ∧ Real.exp (-(k : ℝ) * μ₁) < μδ ∧
      (k : ℝ) ≤ (K₁ * (n : ℝ) ^ 3) * (Real.sin θ₁) ^ (-(n : ℝ)) := by
  intro E σ v₀ c₁ K₁ δ μ₁ μδ k
  have : Nontrivial E := ⟨⟨(v₀ : E), 0, ne_zero_of_mem_sphere one_ne_zero v₀⟩⟩
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hδ_pos : 0 < δ := one_div_pos.2 hn_pos
  have hδ_le_one : δ ≤ 1 := by
    rw [one_div_le hn_pos zero_lt_one]
    linarith
  have hθ₁_pi : θ₁ ∈ Set.Ioo 0 Real.pi :=
    ⟨hθ₁_ioo.1, lt_trans hθ₁_ioo.2 (half_lt_self Real.pi_pos)⟩
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_lt_one : c₁ < 1 := c₁_lt_one
  have hsinδ_gt : 1 / (2 * (n : ℝ)) < Real.sin δ := by
    have hcube : δ - δ ^ 3 / 6 < Real.sin δ := Real.sin_gt_sub_cube hδ_pos
    have hδ3 : δ ^ 3 ≤ δ := by
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
            (by nlinarith [hδ_pos, hδ_le_one]) hδ_pos.le
        _ = δ := mul_one δ
    linarith [show δ / 2 = 1 / (2 * (n : ℝ)) by dsimp [δ]; ring]
  have hμδ_low : c₁ * (1 / (2 * (n : ℝ))) ^ (n + 1) ≤ μδ := by
    have h1 := cos_sin_cap_lower_bound hn3 hδ_ioo
    have hbase_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
    have hbase_le_one : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hrpow1 : (1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1) ≤ (Real.sin δ) ^ ((n : ℝ) - 1) :=
      Real.rpow_le_rpow hbase_pos.le hsinδ_gt.le (by linarith)
    have hrpow2 : (1 / (2 * (n : ℝ))) ^ (n : ℝ) ≤ (1 / (2 * (n : ℝ))) ^ ((n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one (by linarith)
    rw [Real.rpow_natCast] at hrpow2
    calc c₁ * (1 / (2 * (n : ℝ))) ^ (n + 1)
        = (c₁ / (2 * (n : ℝ))) * (1 / (2 * (n : ℝ))) ^ n := by rw [pow_succ]; ring
      _ ≤ (c₁ / (2 * (n : ℝ))) * (Real.sin δ) ^ ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (hrpow2.trans hrpow1) (by positivity)
      _ ≤ μδ := h1
  have hμδ_pos : 0 < μδ := lt_of_lt_of_le (by positivity) hμδ_low
  have hμδ_le_one : μδ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (Set.subset_univ _) :
        σ (Metric.closedSphericalCap (v₀ : E) (Real.cos δ)) ≤ σ Set.univ))
  have hsinθ₁_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_pi.1 hθ₁_pi.2
  have hsinθ₁_le_one : Real.sin θ₁ ≤ 1 := Real.sin_le_one θ₁
  have hμ₁_low : (c₁ / (2 * (n : ℝ))) * (Real.sin θ₁) ^ ((n : ℝ) - 1) ≤ μ₁ :=
    cos_sin_cap_lower_bound hn3 hθ₁_ioo
  have hμ₁_pos : 0 < μ₁ :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hsinθ₁_pos _)) hμ₁_low
  have hratio_nn : 0 ≤ -Real.log μδ / μ₁ :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hμδ_pos.le hμδ_le_one)) hμ₁_pos.le
  have hk_gt : -Real.log μδ / μ₁ < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (-Real.log μδ / μ₁)
  have hexp_lt : Real.exp (-(k : ℝ) * μ₁) < μδ := by
    have hmul : -Real.log μδ < (k : ℝ) * μ₁ := (div_lt_iff₀ hμ₁_pos).1 hk_gt
    have hlt : -(k : ℝ) * μ₁ < Real.log μδ := by linarith
    simpa [Real.exp_log hμδ_pos] using Real.exp_lt_exp.2 hlt
  let B : ℝ := -Real.log c₁ + ((n : ℝ) + 1) * Real.log (2 * (n : ℝ))
  have hneg_log_le : -Real.log μδ ≤ B := by
    have hlog_low := Real.log_le_log (by positivity) hμδ_low
    rw [Real.log_mul hc₁_pos.ne' (by positivity), Real.log_pow,
      one_div, Real.log_inv] at hlog_low
    push_cast at hlog_low
    dsimp [B]
    linarith
  have hinv_μ₁_le : 1 / μ₁ ≤ (2 * (n : ℝ) / c₁) * (Real.sin θ₁) ^ (-(n : ℝ)) := by
    have h1 : 1 / μ₁ ≤ 1 / ((c₁ / (2 * (n : ℝ))) * (Real.sin θ₁) ^ ((n : ℝ) - 1)) :=
      one_div_le_one_div_of_le
        (mul_pos (by positivity) (Real.rpow_pos_of_pos hsinθ₁_pos _)) hμ₁_low
    have h2 : ((Real.sin θ₁) ^ ((n : ℝ) - 1))⁻¹ ≤ (Real.sin θ₁) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_neg hsinθ₁_pos.le, show -((n : ℝ) - 1) = -(n : ℝ) + 1 by ring,
        Real.rpow_add hsinθ₁_pos, Real.rpow_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hsinθ₁_pos.le _) hsinθ₁_le_one
    calc 1 / μ₁
        ≤ 1 / ((c₁ / (2 * (n : ℝ))) * (Real.sin θ₁) ^ ((n : ℝ) - 1)) := h1
      _ = (2 * (n : ℝ) / c₁) * ((Real.sin θ₁) ^ ((n : ℝ) - 1))⁻¹ := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]
          ring
      _ ≤ (2 * (n : ℝ) / c₁) * (Real.sin θ₁) ^ (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hB_gt_one : 1 < B := by
    have hneg_c₁ : 0 < -Real.log c₁ := neg_pos.2 (Real.log_neg hc₁_pos hc₁_lt_one)
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp1 : Real.exp 1 ≤ 4 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by norm_num, Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have h0 : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
      nlinarith
    have hlog6 : 1 < Real.log (2 * (n : ℝ)) := by
      have hexp_lt : Real.exp 1 < 2 * (n : ℝ) := by linarith
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hprod4 : (4 : ℝ) < ((n : ℝ) + 1) * Real.log (2 * (n : ℝ)) := by
      calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
        _ < ((n : ℝ) + 1) * Real.log (2 * (n : ℝ)) :=
          mul_lt_mul' hn4 hlog6 zero_le_one (by positivity)
    dsimp [B]
    linarith
  have hfac_ge_one : 1 ≤ (2 * (n : ℝ) / c₁) * (Real.sin θ₁) ^ (-(n : ℝ)) := by
    have h1 : 1 ≤ 2 * (n : ℝ) / c₁ := by
      rw [le_div_iff₀ hc₁_pos]
      linarith
    have h2 : 1 ≤ (Real.sin θ₁) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg hsinθ₁_pos.le, Real.rpow_natCast]
      exact one_le_inv_iff₀.2 ⟨pow_pos hsinθ₁_pos n, pow_le_one₀ hsinθ₁_pos.le hsinθ₁_le_one⟩
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hk_le : (k : ℝ) ≤ (4 * (n : ℝ) * B / c₁) * (Real.sin θ₁) ^ (-(n : ℝ)) := by
    have hfloor : (k : ℝ) ≤ -Real.log μδ / μ₁ + 1 := by
      have hfl := Nat.floor_le hratio_nn
      dsimp [k]
      push_cast
      linarith
    have hprod_le : -Real.log μδ / μ₁ ≤
        B * ((2 * (n : ℝ) / c₁) * (Real.sin θ₁) ^ (-(n : ℝ))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hneg_log_le hinv_μ₁_le (by positivity) (by linarith)
    have hone_le : (1 : ℝ) ≤ B * ((2 * (n : ℝ) / c₁) * (Real.sin θ₁) ^ (-(n : ℝ))) :=
      one_le_mul_of_one_le_of_one_le hB_gt_one.le hfac_ge_one
    calc (k : ℝ) ≤ -Real.log μδ / μ₁ + 1 := hfloor
      _ ≤ 2 * (B * ((2 * (n : ℝ) / c₁) * (Real.sin θ₁) ^ (-(n : ℝ)))) := by linarith
      _ = (4 * (n : ℝ) * B / c₁) * (Real.sin θ₁) ^ (-(n : ℝ)) := by ring
  have hpoly_le : 4 * (n : ℝ) * B / c₁ ≤ K₁ * (n : ℝ) ^ 3 := by
    have hlog_le : Real.log (2 * (n : ℝ)) ≤ 2 * (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (n : ℝ))]
    have hB_le : B ≤ -Real.log c₁ + 4 * (n : ℝ) ^ 2 := by
      have hnp1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      have hmul_le : ((n : ℝ) + 1) * Real.log (2 * (n : ℝ)) ≤ 4 * (n : ℝ) ^ 2 := by
        calc ((n : ℝ) + 1) * Real.log (2 * (n : ℝ))
            ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
              mul_le_mul hnp1 hlog_le hlog_nn (by positivity)
          _ = 4 * (n : ℝ) ^ 2 := by ring
      dsimp [B]
      linarith
    have hn_le_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) = (n : ℝ) * 1 * 1 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr <;> linarith
        _ = (n : ℝ) ^ 3 := by ring
    have h4B_le : 4 * (n : ℝ) * B ≤ (4 * (-Real.log c₁) + 16) * (n : ℝ) ^ 3 := by
      have hneg_c₁_nn : 0 ≤ -Real.log c₁ := neg_nonneg.2 (Real.log_neg hc₁_pos hc₁_lt_one).le
      calc 4 * (n : ℝ) * B
          ≤ 4 * (n : ℝ) * (-Real.log c₁ + 4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * (-Real.log c₁) * (n : ℝ) + 16 * (n : ℝ) ^ 3 := by ring
        _ ≤ 4 * (-Real.log c₁) * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 3 := by gcongr
        _ = (4 * (-Real.log c₁) + 16) * (n : ℝ) ^ 3 := by ring
    dsimp [K₁]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h4B_le hc₁_pos.le
  exact ⟨hμδ_pos, hexp_lt, hk_le.trans (mul_le_mul_of_nonneg_right hpoly_le
    (Real.rpow_nonneg hsinθ₁_pos.le _))⟩

private lemma wyner_upper_bound_eventually {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let c₁ : ℝ := Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))
    let K₁ : ℝ := (4 * (-Real.log c₁) + 16) / c₁
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ) ≤
        Real.log K₁ / (n : ℝ) + 3 * (Real.log (n : ℝ) / (n : ℝ)) -
          Real.log (Real.sin (θ - 1 / (n : ℝ))) := by
  intro c₁ K₁
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / θ)
  refine Filter.eventually_atTop.2 ⟨max N₀ 3, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_right N₀ 3).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 3).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_div_lt : 2 / θ < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hnN₀)
  -- Step 1: Fix δ = 1 / n and shrunk radius θ₁ = θ - δ inside (0, π / 2).
  let δ : ℝ := 1 / (n : ℝ)
  let θ₁ : ℝ := θ - δ
  have hδ_pos : 0 < δ := one_div_pos.2 hn_pos
  have hδ_lt_half : δ < θ / 2 := by
    rw [one_div_lt hn_pos (div_pos hθ.1 zero_lt_two)]
    simpa [div_eq_mul_inv] using h2_div_lt
  have hδ_ioo : δ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨hδ_pos, lt_trans hδ_lt_half (by linarith [hθ.2])⟩
  have hθ₁_ioo : θ₁ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [hθ.1, hδ_lt_half], by linarith [hθ.2, hδ_pos]⟩
  have hθ₁_pi : θ₁ ∈ Set.Ioo 0 Real.pi :=
    ⟨hθ₁_ioo.1, lt_trans hθ₁_ioo.2 (half_lt_self Real.pi_pos)⟩
  have hδ_pi : δ ∈ Set.Ioo 0 Real.pi :=
    ⟨hδ_ioo.1, lt_trans hδ_ioo.2 (half_lt_self Real.pi_pos)⟩
  have hθ_pi : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  -- Step 2: Run the greedy Tonelli cover at radius θ₁ for k = ⌊-log μδ / μ₁⌋ + 1 steps.
  let E := EuclideanSpace ℝ (Fin n)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let v₀ := unitSphereBase n (by omega)
  let μ₁ : ℝ := (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos θ₁))).toReal
  let μδ : ℝ := (σ (Metric.closedSphericalCap (v₀ : E) (Real.cos δ))).toReal
  let k : ℕ := ⌊-Real.log μδ / μ₁⌋₊ + 1
  obtain ⟨_, hexp_lt, hk_le_poly⟩ :=
    greedy_cover_step_count_bound hn3 hn_pos hδ_ioo hθ₁_ioo
  obtain ⟨C, hcard_le, hcov_meas⟩ := exists_greedy_cap_cover hn3 (Real.cos θ₁) k
  have hlt_enn : σ (⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ₁))ᶜ <
      σ (Metric.closedSphericalCap (v₀ : E) (Real.cos δ)) := by
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top σ _) (measure_ne_top σ _)]
    exact hcov_meas.trans_lt hexp_lt
  -- Step 3: Inflate θ₁ by δ via the spherical triangle inequality and take logarithms.
  have hcov : (Set.univ : Set (Metric.sphere (0 : E) 1)) ⊆
      ⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ) := by
    have h := univ_subset_iUnion_closedSphericalCap_of_measure_lt hn3 C hθ₁_pi hδ_pi
      (by simpa [θ₁, δ] using hθ_pi) hlt_enn
    simpa [θ₁, δ] using h
  have hM_le_poly : (sphericalCapCoveringNumber n θ : ℝ) ≤
      (K₁ * (n : ℝ) ^ 3) * (Real.sin θ₁) ^ (-(n : ℝ)) :=
    (show (sphericalCapCoveringNumber n θ : ℝ) ≤ (k : ℝ) by
      exact_mod_cast (sphericalCapCoveringNumber_le C hcov).trans hcard_le).trans hk_le_poly
  have hM_pos : 0 < (sphericalCapCoveringNumber n θ : ℝ) := by
    have hpos : 1 ≤ sphericalCapCoveringNumber n θ :=
      sphericalCapCoveringNumber_pos (by omega) hθ_pi
    exact_mod_cast (by omega : 0 < sphericalCapCoveringNumber n θ)
  have hc₁_pos : 0 < c₁ := by positivity
  have hK₁_pos : 0 < K₁ := by
    have hneg_c₁ : 0 < -Real.log c₁ := neg_pos.2 (Real.log_neg hc₁_pos c₁_lt_one)
    dsimp [K₁]
    positivity
  have hsinθ₁_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_pi.1 hθ₁_pi.2
  have hlog_M := Real.log_le_log hM_pos hM_le_poly
  rw [Real.log_mul (mul_pos hK₁_pos (pow_pos hn_pos 3)).ne'
      (Real.rpow_pos_of_pos hsinθ₁_pos _).ne',
    Real.log_mul hK₁_pos.ne' (pow_pos hn_pos 3).ne',
    Real.log_pow, Real.log_rpow hsinθ₁_pos] at hlog_M
  rw [div_le_iff₀ hn_pos]
  calc Real.log (sphericalCapCoveringNumber n θ : ℝ)
      ≤ Real.log K₁ + 3 * Real.log (n : ℝ) + -(n : ℝ) * Real.log (Real.sin θ₁) := by
        simpa using hlog_M
    _ = (Real.log K₁ / (n : ℝ) + 3 * (Real.log (n : ℝ) / (n : ℝ)) -
          Real.log (Real.sin (θ - 1 / (n : ℝ)))) * (n : ℝ) := by
        dsimp [θ₁, δ]
        field_simp [hn_pos.ne']
        ring

/-- **Wyner's asymptotic spherical cap covering theorem**: for every `θ ∈ (0, π / 2)`,
`Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ) → -Real.log (Real.sin θ)` as
`n → ∞`. -/
theorem tendsto_log_sphericalCapCoveringNumber_div {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ))
      Filter.atTop (nhds (-Real.log (Real.sin θ))) := by
  let c₂ : ℝ := 65 / (2 * Real.sqrt Real.pi)
  let c₁ : ℝ := Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))
  let K₁ : ℝ := (4 * (-Real.log c₁) + 16) / c₁
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))
  have hdiv_tendsto : ∀ a : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ a / (n : ℝ)) Filter.atTop (nhds 0) := fun a ↦ by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ -Real.log (Real.sin θ) + (Real.log (Real.sin θ) - Real.log c₂) / (n : ℝ))
      Filter.atTop (nhds (-Real.log (Real.sin θ))) := by
    simpa using tendsto_const_nhds.add (hdiv_tendsto (Real.log (Real.sin θ) - Real.log c₂))
  have hlog_div_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have ho : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
      Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
    exact ho.tendsto_div_nhds_zero
  have harg_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ θ - 1 / (n : ℝ)) Filter.atTop (nhds θ) := by
    simpa using tendsto_const_nhds.sub (hdiv_tendsto 1)
  have hsin_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.sin (θ - 1 / (n : ℝ))) Filter.atTop (nhds (Real.sin θ)) :=
    (Real.continuous_sin.continuousAt.tendsto).comp harg_tendsto
  have hlog_sin_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.sin (θ - 1 / (n : ℝ)))) Filter.atTop
        (nhds (Real.log (Real.sin θ))) :=
    ((Real.continuousAt_log hsin_pos.ne').tendsto).comp hsin_tendsto
  have hup_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ Real.log K₁ / (n : ℝ) + 3 * (Real.log (n : ℝ) / (n : ℝ)) -
        Real.log (Real.sin (θ - 1 / (n : ℝ))))
      Filter.atTop (nhds (-Real.log (Real.sin θ))) := by
    have h := ((hdiv_tendsto (Real.log K₁)).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hlog_div_tendsto)).sub hlog_sin_tendsto
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto hup_tendsto
    (wyner_lower_bound_eventually hθ) (wyner_upper_bound_eventually hθ)

/-- Little-o formulation of Wyner's asymptotic cap covering theorem: for `θ ∈ (0, π / 2)`,
`log (sphericalCapCoveringNumber n θ) + n * log (sin θ)` is little-o of `n` as `n → ∞`. -/
theorem isLittleO_log_sphericalCapCoveringNumber_add {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun n : ℕ ↦ Real.log (sphericalCapCoveringNumber n θ : ℝ) + (n : ℝ) * Real.log (Real.sin θ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htend : Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ) + Real.log (Real.sin θ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_log_sphericalCapCoveringNumber_div hθ).add_const (Real.log (Real.sin θ))
  have hev := (Metric.tendsto_atTop.1 htend) c hc
  obtain ⟨N, hN⟩ := hev
  refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hdist := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hn_pos.le]
  have hid : Real.log (sphericalCapCoveringNumber n θ : ℝ) + (n : ℝ) * Real.log (Real.sin θ) =
      (Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ) +
        Real.log (Real.sin θ)) * (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hid, abs_mul, abs_of_pos hn_pos]
  exact mul_le_mul_of_nonneg_right hdist.le hn_pos.le

/-- Exponential asymptotic form of Wyner's cap covering theorem: for `θ ∈ (0, π / 2)`,
`(sphericalCapCoveringNumber n θ : ℝ) = Real.exp (-(n : ℝ) * Real.log (Real.sin θ) + o(n))`
eventually as `n → ∞`. -/
theorem wyner_sphericalCapCoveringNumber {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ᶠ n in Filter.atTop,
        (sphericalCapCoveringNumber n θ : ℝ) =
          Real.exp (-(n : ℝ) * Real.log (Real.sin θ) + f n) := by
  refine ⟨fun n : ℕ ↦
      Real.log (sphericalCapCoveringNumber n θ : ℝ) + (n : ℝ) * Real.log (Real.sin θ),
    isLittleO_log_sphericalCapCoveringNumber_add hθ, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have hθ_pi : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  have hM_pos : 0 < (sphericalCapCoveringNumber n θ : ℝ) := by
    have hpos : 1 ≤ sphericalCapCoveringNumber n θ := sphericalCapCoveringNumber_pos hn hθ_pi
    exact_mod_cast (by omega : 0 < sphericalCapCoveringNumber n θ)
  rw [show -(n : ℝ) * Real.log (Real.sin θ) +
      (Real.log (sphericalCapCoveringNumber n θ : ℝ) + (n : ℝ) * Real.log (Real.sin θ)) =
      Real.log (sphericalCapCoveringNumber n θ : ℝ) by ring,
    Real.exp_log hM_pos]

/-- Exponential upper bound on the optimal spherical covering radius: for `θ ∈ (0, π / 2)` and any
`lam : ℝ` with `1 < lam` and `1 < lam * Real.sin θ`, eventually
`optSphericalCovRad n ⌊lam ^ n⌋₊ ≤ θ`. -/
theorem optSphericalCovRad_nat_floor_pow_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {lam : ℝ} (hlam : 1 < lam)
    (hlam_sin : 1 < lam * Real.sin θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → optSphericalCovRad n ⌊lam ^ n⌋₊ ≤ θ := by
  have hθ_pi : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pi.1 hθ_pi.2
  have hinv_lt : (Real.sin θ)⁻¹ < lam := (inv_lt_iff_one_lt_mul₀ hsin_pos).2 hlam_sin
  have hlog_lt : -Real.log (Real.sin θ) < Real.log lam := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (inv_pos.2 hsin_pos) hinv_lt
  have hev := (tendsto_log_sphericalCapCoveringNumber_div hθ).eventually (gt_mem_nhds hlog_lt)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N₁ 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N₁ 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < (sphericalCapCoveringNumber n θ : ℝ) := by
    have hpos : 1 ≤ sphericalCapCoveringNumber n θ :=
      sphericalCapCoveringNumber_pos (by omega) hθ_pi
    exact_mod_cast (by omega : 0 < sphericalCapCoveringNumber n θ)
  have hdiv_lt : Real.log (sphericalCapCoveringNumber n θ : ℝ) / (n : ℝ) < Real.log lam :=
    hN₁ n ((le_max_left N₁ 2).trans hn)
  have hlog_pow_lt : Real.log (sphericalCapCoveringNumber n θ : ℝ) < Real.log (lam ^ n) := by
    rw [Real.log_pow, mul_comm]
    exact (div_lt_iff₀ hn_pos).1 hdiv_lt
  have hM_lt_pow : (sphericalCapCoveringNumber n θ : ℝ) < lam ^ n :=
    (Real.log_lt_log_iff hM_pos (pow_pos (by linarith) n)).1 hlog_pow_lt
  exact optSphericalCovRad_le_of_sphericalCapCoveringNumber_le hn2 hθ_pi
    (Nat.le_floor hM_lt_pow.le)

/-- Integer-base exponential upper bound on `optSphericalCovRad`: for `θ ∈ (0, π / 2)` and any
integer `q ≥ 2` with `1 < (q : ℝ) * Real.sin θ`, eventually `optSphericalCovRad n (q ^ n) ≤ θ`. -/
theorem optSphericalCovRad_pow_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {q : ℕ} (hq : 2 ≤ q)
    (hq_sin : 1 < (q : ℝ) * Real.sin θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → optSphericalCovRad n (q ^ n) ≤ θ := by
  obtain ⟨N, hN⟩ := optSphericalCovRad_nat_floor_pow_le hθ
    (by exact_mod_cast (by omega : 1 < q)) hq_sin
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rwa [← Nat.cast_pow, Nat.floor_natCast] at h

end WynerAsymptotics

/-! ### 4. Concrete Octahedral Covering Witness on `S²` -/

section ConcreteWitness

/-- The six-point signed coordinate basis code `{±e₀, ±e₁, ±e₂}` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
@[expose] noncomputable def signedBasisCodeFinThree :
    Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (Finset.univ : Finset (Fin 3)).image
      (fun i ↦ (⟨EuclideanSpace.single i 1, by simp⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∪
    (Finset.univ : Finset (Fin 3)).image
      (fun i ↦ -(⟨EuclideanSpace.single i 1, by simp⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- Definitional unfolding of `InnerProductGeometry.signedBasisCodeFinThree`. -/
theorem signedBasisCodeFinThree_def :
    signedBasisCodeFinThree =
      (Finset.univ : Finset (Fin 3)).image
          (fun i ↦ (⟨EuclideanSpace.single i 1, by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∪
        (Finset.univ : Finset (Fin 3)).image
          (fun i ↦ -(⟨EuclideanSpace.single i 1, by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  (rfl)

/-- The signed coordinate basis code `signedBasisCodeFinThree` has at most `6` elements. -/
theorem signedBasisCodeFinThree_card_le : signedBasisCodeFinThree.card ≤ 6 := by
  rw [signedBasisCodeFinThree_def]
  calc ((Finset.univ : Finset (Fin 3)).image
          (fun i ↦ (⟨EuclideanSpace.single i 1, by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∪
          (Finset.univ : Finset (Fin 3)).image
          (fun i ↦ -(⟨EuclideanSpace.single i 1, by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).card
      ≤ ((Finset.univ : Finset (Fin 3)).image
          (fun i ↦ (⟨EuclideanSpace.single i 1, by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).card +
          ((Finset.univ : Finset (Fin 3)).image
          (fun i ↦ -(⟨EuclideanSpace.single i 1, by simp⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin 3)).card + (Finset.univ : Finset (Fin 3)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 6 := by simp

/-- On `EuclideanSpace ℝ (Fin 3)`, the six signed coordinate basis vectors cover the unit sphere by
closed spherical caps of angular radius `Real.arccos (1 / Real.sqrt 3)`, certifying
`sphericalCapCoveringNumber 3 (Real.arccos (1 / Real.sqrt 3)) ≤ 6`. -/
theorem sphericalCapCoveringNumber_three_arccos_inv_sqrt_three_le :
    sphericalCapCoveringNumber 3 (Real.arccos (1 / Real.sqrt 3)) ≤ 6 := by
  have hcos : Real.cos (Real.arccos (1 / Real.sqrt 3)) = 1 / Real.sqrt 3 := by
    have h1 : 1 ≤ Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    have hnn : 0 ≤ 1 / Real.sqrt 3 := by positivity
    exact Real.cos_arccos (by linarith) (div_le_one_of_le₀ h1 (Real.sqrt_nonneg 3))
  refine (sphericalCapCoveringNumber_le signedBasisCodeFinThree fun u _ ↦ ?_).trans
    signedBasisCodeFinThree_card_le
  rw [hcos]
  have hsum : ∑ i : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) i) ^ 2 = 1 := by
    have hnorm := norm_eq_of_mem_sphere u
    have hsq : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq] at hsq
  have hex_sq : ∃ i : Fin 3, (1 / 3 : ℝ) ≤ ((u : EuclideanSpace ℝ (Fin 3)) i) ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ i : Fin 3, ((u : EuclideanSpace ℝ (Fin 3)) i) ^ 2 < ∑ _i : Fin 3, (1 / 3 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hnot i
    simp at hlt
    linarith
  obtain ⟨i, hi⟩ := hex_sq
  have habs : 1 / Real.sqrt 3 ≤ |(u : EuclideanSpace ℝ (Fin 3)) i| := by
    have hsqrt : Real.sqrt (1 / 3 : ℝ) ≤ Real.sqrt (((u : EuclideanSpace ℝ (Fin 3)) i) ^ 2) :=
      Real.sqrt_le_sqrt hi
    rwa [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq_eq_abs] at hsqrt
  simp only [Set.mem_iUnion, exists_prop, Metric.mem_closedSphericalCap]
  rcases le_total 0 ((u : EuclideanSpace ℝ (Fin 3)) i) with hui | hui
  · refine ⟨⟨EuclideanSpace.single i 1, by simp⟩, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    rw [abs_of_nonneg hui] at habs
    simpa [EuclideanSpace.inner_single_right] using habs
  · refine ⟨-⟨EuclideanSpace.single i 1, by simp⟩, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    rw [abs_of_nonpos hui] at habs
    simpa [EuclideanSpace.inner_single_right] using habs

/-- On `EuclideanSpace ℝ (Fin 3)`, at least one cap of angular radius
`Real.arccos (1 / Real.sqrt 3)` is needed to cover the unit sphere:
`1 ≤ sphericalCapCoveringNumber 3 (Real.arccos (1 / Real.sqrt 3))`. -/
theorem one_le_sphericalCapCoveringNumber_three_arccos_inv_sqrt_three :
    1 ≤ sphericalCapCoveringNumber 3 (Real.arccos (1 / Real.sqrt 3)) := by
  have h1 : 1 < Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hpos : 0 < 1 / Real.sqrt 3 := by positivity
  have hlt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).2 h1
  have hm1 : (-1 : ℝ) < 1 / Real.sqrt 3 := lt_trans (by norm_num) hpos
  have harccos_pos : 0 < Real.arccos (1 / Real.sqrt 3) := by
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨hm1.le, hlt1.le⟩ ⟨by norm_num, le_rfl⟩ hlt1
  have harccos_lt_pi : Real.arccos (1 / Real.sqrt 3) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hm1.le, hlt1.le⟩ hm1
  exact sphericalCapCoveringNumber_pos (by norm_num) ⟨harccos_pos, harccos_lt_pi⟩

end ConcreteWitness

end InnerProductGeometry

end
