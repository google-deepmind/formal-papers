module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Scaled Product Wasserstein Distance and Birkhoff–von Neumann Empirical Matching

This module develops the normalized `ℓ²` Wasserstein distance on finite product spaces `Fin N → X`,
the canonical embedding of finite configurations into `TauCeti.WassersteinSpace p X` via empirical
measures, and the finite Birkhoff–von Neumann permutation-matching identity for `W₂²` between
empirical measures:

1. **Scaled 2-Wasserstein distance (`MeasureTheory.scaledWassersteinEDist`)**: the normalized
   `ℓ²` Wasserstein extended distance `N⁻¹/² W₂(μ, ν)` on `PiLp 2 (fun _ : Fin N ↦ X)` (guarded
   at `N = 0` by `0`), extended pseudometric axioms (`_self`, `_symm`, `_triangle`), squared
   coupling upper bound, and exact tensorization on `N`-fold independent product laws
   (`MeasureTheory.scaledWassersteinEDist_pi_eq`).
2. **Empirical measure embedding (`MeasureTheory.empiricalMeasureToWassersteinSpace`)**:
   embedding `Fin N → X` (`[NeZero N]`) into `TauCeti.WassersteinSpace p X` with Giry
   measurability, `N⁻¹/²`-Lipschitz regularity on `PiLp 2`, and continuity on `Fin N → X`.
3. **Finite Birkhoff–von Neumann empirical matching**: exact `W₂²` permutation-infimum formula
   (`MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq`) via doubly stochastic
   matrices (`exists_eq_sum_perm_of_mem_doublyStochastic`), measurable optimal-permutation
   selector (`MeasureTheory.optimalEmpiricalPerm`), and an explicit `N = 2` non-vacuity witness.

## Main declarations

- `MeasureTheory.scaledWassersteinEDist`, `MeasureTheory.scaledWassersteinEDist_def`,
  `MeasureTheory.scaledWassersteinEDist_zero`,
  `MeasureTheory.scaledWassersteinEDist_eq_of_ne_zero`,
  `MeasureTheory.scaledWassersteinEDist_self`, `MeasureTheory.scaledWassersteinEDist_symm`,
  `MeasureTheory.scaledWassersteinEDist_triangle`,
  `MeasureTheory.scaledWassersteinEDist_sq_of_ne_zero`,
  `MeasureTheory.scaledWassersteinEDist_sq_le_of_isCoupling`,
  `MeasureTheory.scaledWassersteinEDist_pi_eq`.
- `MeasureTheory.empiricalMeasureToWassersteinSpace`,
  `MeasureTheory.coe_empiricalMeasureToWassersteinSpace`,
  `MeasureTheory.measurable_empiricalMeasureToWassersteinSpace`,
  `MeasureTheory.lipschitzWith_empiricalMeasureToWassersteinSpace`,
  `MeasureTheory.continuous_empiricalMeasureToWassersteinSpace`.
- `MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq`,
  `MeasureTheory.optimalEmpiricalPerm`, `MeasureTheory.optimalEmpiricalPerm_cost_eq`,
  `MeasureTheory.measurable_optimalEmpiricalPerm`,
  `MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_finTwo_witness`.

## References

* Pedram Emami, Brendan Pass, *On the existence of Monge solutions to multi-marginal optimal
  transport with quadratic cost and uniform discrete marginals*, arXiv:2401.12417 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Scaled 2-Wasserstein Distance and Exact Tensorization -/

section ScaledWasserstein

private theorem piLp_two_edist_eq {N : ℕ} {X : Type*} [PseudoEMetricSpace X]
    (x y : PiLp 2 (fun _ : Fin N ↦ X)) :
    edist x y = (∑ i : Fin N, edist (x i) (y i) ^ 2) ^ (1 / 2 : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using PiLp.edist_eq_sum hp x y

private theorem piLp_two_edist_sq {N : ℕ} {X : Type*} [PseudoEMetricSpace X]
    (x y : PiLp 2 (fun _ : Fin N ↦ X)) :
    edist x y ^ 2 = ∑ i : Fin N, edist (x i) (y i) ^ 2 := by
  rw [piLp_two_edist_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_edist_piLp_two (N : ℕ) [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) :
    Measurable fun z : PiLp 2 (fun _ : Fin N ↦ X) × PiLp 2 (fun _ : Fin N ↦ X) ↦
      edist z.1 z.2 := by
  have heq :
      (fun z : PiLp 2 (fun _ : Fin N ↦ X) × PiLp 2 (fun _ : Fin N ↦ X) ↦ edist z.1 z.2) =
        fun z ↦ (∑ i : Fin N, edist (z.1 i) (z.2 i) ^ 2) ^ (1 / 2 : ℝ) := by
    ext z; exact piLp_two_edist_eq z.1 z.2
  rw [heq]
  refine ENNReal.continuous_rpow_const.measurable.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have h1 : Measurable fun z : PiLp 2 (fun _ : Fin N ↦ X) × PiLp 2 (fun _ : Fin N ↦ X) ↦ z.1 i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin N → X)).comp measurable_fst)
  have h2 : Measurable fun z : PiLp 2 (fun _ : Fin N ↦ X) × PiLp 2 (fun _ : Fin N ↦ X) ↦ z.2 i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin N → X)).comp measurable_snd)
  exact (hd.comp (h1.prodMk h2)).pow_const 2

/-- The **normalized `ℓ²` Wasserstein distance** `N⁻¹/² W₂(μ, ν)` between measures `μ` and `ν`
on `Fin N → X`, equipped with the `PiLp 2` ground metric. Guarded to `0` at `N = 0` so that the
`0⁻¹` normalization factor never produces spurious `0 * ⊤` artifacts. -/
def scaledWassersteinEDist [EDist X] (N : ℕ) (μ ν : Measure (Fin N → X)) : ℝ≥0∞ :=
  if N = 0 then 0 else
    ((N : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) *
      TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2))

/-- Definitional equation for `MeasureTheory.scaledWassersteinEDist`. -/
theorem scaledWassersteinEDist_def [EDist X] (N : ℕ) (μ ν : Measure (Fin N → X)) :
    scaledWassersteinEDist N μ ν =
      if N = 0 then 0 else
        ((N : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) *
          TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) :=
  rfl

/-- At `N = 0`, `MeasureTheory.scaledWassersteinEDist` vanishes identically. -/
@[simp]
theorem scaledWassersteinEDist_zero [EDist X] (μ ν : Measure (Fin 0 → X)) :
    scaledWassersteinEDist 0 μ ν = 0 := by
  simp [scaledWassersteinEDist_def]

/-- Evaluation of `MeasureTheory.scaledWassersteinEDist` for `N ≠ 0`. -/
theorem scaledWassersteinEDist_eq_of_ne_zero [EDist X] {N : ℕ} (hN : N ≠ 0)
    (μ ν : Measure (Fin N → X)) :
    scaledWassersteinEDist N μ ν =
      ((N : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) *
        TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) :=
  ite_eq_right hN

/-- Reflexivity of `MeasureTheory.scaledWassersteinEDist`. -/
@[simp]
theorem scaledWassersteinEDist_self [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (N : ℕ) (μ : Measure (Fin N → X)) :
    scaledWassersteinEDist N μ μ = 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [scaledWassersteinEDist_eq_of_ne_zero hN,
      TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_edist_piLp_two N hd), mul_zero]

/-- Symmetry of `MeasureTheory.scaledWassersteinEDist`. -/
theorem scaledWassersteinEDist_symm [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (N : ℕ) (μ ν : Measure (Fin N → X)) :
    scaledWassersteinEDist N μ ν = scaledWassersteinEDist N ν μ := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [scaledWassersteinEDist_eq_of_ne_zero hN, scaledWassersteinEDist_eq_of_ne_zero hN,
      TauCeti.wassersteinEDist_comm (measurable_edist_piLp_two N hd)]

/-- Triangle inequality for `MeasureTheory.scaledWassersteinEDist`. -/
theorem scaledWassersteinEDist_triangle [PseudoEMetricSpace X] [StandardBorelSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (N : ℕ)
    (μ ν ρ : Measure (Fin N → X)) [IsFiniteMeasure ν] :
    scaledWassersteinEDist N μ ρ ≤
      scaledWassersteinEDist N μ ν + scaledWassersteinEDist N ν ρ := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [scaledWassersteinEDist_eq_of_ne_zero hN, scaledWassersteinEDist_eq_of_ne_zero hN,
      scaledWassersteinEDist_eq_of_ne_zero hN, ← mul_add]
    gcongr
    have hsb : StandardBorelSpace (PiLp 2 (fun _ : Fin N ↦ X)) := by
      let u := upgradeStandardBorel (Fin N → X)
      let e := (MeasurableEquiv.toLp 2 (Fin N → X)).symm
      let t : TopologicalSpace (PiLp 2 (fun _ : Fin N ↦ X)) :=
        TopologicalSpace.induced e u.toTopologicalSpace
      have hp : @PolishSpace (PiLp 2 (fun _ : Fin N ↦ X)) t :=
        @Equiv.polishSpace_induced _ _ u.toTopologicalSpace u.toPolishSpace e.toEquiv
      have hb : @BorelSpace (PiLp 2 (fun _ : Fin N ↦ X)) t _ :=
        ⟨by
          have hcomap : @borel (PiLp 2 (fun _ : Fin N ↦ X)) t =
              MeasurableSpace.comap (⇑e) (@borel (Fin N → X) u.toTopologicalSpace) :=
            @borel_comap _ _ e u.toTopologicalSpace
          change _ = @borel (PiLp 2 (fun _ : Fin N ↦ X)) t
          rw [hcomap, ← eq_borel_upgradeStandardBorel (Fin N → X)]
          exact e.measurableEmbedding.comap_eq.symm⟩
      exact ⟨t, hb, hp⟩
    exact TauCeti.wassersteinEDist_triangle (measurable_edist_piLp_two N hd) (by norm_num) _ _ _

/-- Squared formula for `MeasureTheory.scaledWassersteinEDist` when `N ≠ 0`. -/
theorem scaledWassersteinEDist_sq_of_ne_zero [EDist X] {N : ℕ} (hN : N ≠ 0)
    (μ ν : Measure (Fin N → X)) :
    scaledWassersteinEDist N μ ν ^ 2 =
      (N : ℝ≥0∞)⁻¹ *
        TauCeti.wassersteinEDist 2 (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) ^ 2 := by
  rw [scaledWassersteinEDist_eq_of_ne_zero hN, mul_pow]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Every coupling `π` of `μ` and `ν` on `(Fin N → X) × (Fin N → X)` bounds
`scaledWassersteinEDist N μ ν ^ 2` from above by `N⁻¹ ∫ ∑ᵢ d(xᵢ, yᵢ)² dπ`. -/
theorem scaledWassersteinEDist_sq_le_of_isCoupling [PseudoEMetricSpace X] {N : ℕ} (hN : N ≠ 0)
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {μ ν : Measure (Fin N → X)}
    {π : Measure ((Fin N → X) × (Fin N → X))} (hπ : TauCeti.IsCoupling π μ ν) :
    scaledWassersteinEDist N μ ν ^ 2 ≤
      (N : ℝ≥0∞)⁻¹ *
        ∫⁻ z : (Fin N → X) × (Fin N → X), ∑ i : Fin N, edist (z.1 i) (z.2 i) ^ 2 ∂π := by
  have hdLp := measurable_edist_piLp_two N hd
  have hπLp : TauCeti.IsCoupling (π.map (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)))
      (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2)) :=
    hπ.map (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)
  have hW := TauCeti.wassersteinEDist_rpow_le_lintegral hdLp two_ne_zero ENNReal.ofNat_ne_top hπLp
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW
  rw [scaledWassersteinEDist_sq_of_ne_zero hN]
  refine mul_le_mul_right (hW.trans_eq ?_) _
  have hm := (WithLp.measurable_toLp 2 (Fin N → X)).prodMap (WithLp.measurable_toLp 2 (Fin N → X))
  rw [lintegral_map (hdLp.pow_const 2) hm]
  exact lintegral_congr fun z ↦ piLp_two_edist_sq (WithLp.toLp 2 z.1) (WithLp.toLp 2 z.2)

private theorem wassersteinEDist_map_toLp_pi_sq [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : ℕ) :
    TauCeti.wassersteinEDist 2 ((Measure.pi fun _ : Fin N ↦ μ).map (WithLp.toLp 2))
        ((Measure.pi fun _ : Fin N ↦ ν).map (WithLp.toLp 2)) ^ 2 =
      (N : ℝ≥0∞) * TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
  induction N with
  | zero =>
      have : Subsingleton (PiLp 2 (fun _ : Fin 0 ↦ X)) :=
        (WithLp.equiv 2 (Fin 0 → X)).subsingleton
      have : IsProbabilityMeasure ((Measure.pi fun _ : Fin 0 ↦ μ).map (WithLp.toLp 2)) :=
        (Measure.isProbabilityMeasure_map_iff
          (WithLp.measurable_toLp 2 (Fin 0 → X)).aemeasurable).2 inferInstance
      have : IsProbabilityMeasure ((Measure.pi fun _ : Fin 0 ↦ ν).map (WithLp.toLp 2)) :=
        (Measure.isProbabilityMeasure_map_iff
          (WithLp.measurable_toLp 2 (Fin 0 → X)).aemeasurable).2 inferInstance
      have heq : (Measure.pi fun _ : Fin 0 ↦ μ).map (WithLp.toLp 2) =
          (Measure.pi fun _ : Fin 0 ↦ ν).map (WithLp.toLp 2) := by
        ext s _
        by_cases hne : s.Nonempty
        · obtain ⟨x, hx⟩ := hne
          have hs : s = Set.univ := Set.eq_univ_iff_forall.2 fun y ↦ Subsingleton.elim x y ▸ hx
          rw [hs, measure_univ, measure_univ]
        · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty, measure_empty]
      rw [heq, TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_edist_piLp_two 0 hd)]
      simp
  | succ n ih =>
      let e0 : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) :=
        MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) 0
      let e : PiLp 2 (fun _ : Fin (n + 1) ↦ X) ≃ᵐ WithLp 2 (X × PiLp 2 (fun _ : Fin n ↦ X)) :=
        ((MeasurableEquiv.toLp 2 (Fin (n + 1) → X)).symm.trans e0).trans
          ((MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.toLp 2 (Fin n → X)) |>.trans
            (MeasurableEquiv.toLp 2 (X × PiLp 2 (fun _ : Fin n ↦ X))))
      have he_iso : Isometry e := fun x y ↦ by
        have hsq : edist (e x) (e y) ^ 2 = edist x y ^ 2 := by
          have h1 : edist (e x) (e y) ^ (2 : ℝ) =
              edist (x 0) (y 0) ^ (2 : ℝ) +
                edist (WithLp.toLp 2 fun i : Fin n ↦ x i.succ)
                  (WithLp.toLp 2 fun i : Fin n ↦ y i.succ) ^ (2 : ℝ) := by
            change edist (WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ))
              (WithLp.toLp 2 (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ)) ^ (2 : ℝ) = _
            simpa using TauCeti.edist_toLp_rpow (p := 2) (by norm_num)
              (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ)
              (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ)
          norm_cast at h1
          rw [h1, piLp_two_edist_sq (WithLp.toLp 2 fun i : Fin n ↦ x i.succ)
              (WithLp.toLp 2 fun i : Fin n ↦ y i.succ),
            ← Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ edist (x i) (y i) ^ 2),
            piLp_two_edist_sq x y]
        have hroot := congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) hsq
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul] at hroot
        norm_num at hroot; exact hroot
      have hmap : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] →
          ((Measure.pi fun _ : Fin (n + 1) ↦ ρ).map (WithLp.toLp 2)).map e =
            (ρ.prod ((Measure.pi fun _ : Fin n ↦ ρ).map (WithLp.toLp 2))).map (WithLp.toLp 2) := by
        intro ρ _
        have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ρ) 0).map_eq
        rw [Measure.map_map e.measurable (WithLp.measurable_toLp 2 _)]
        have hecomp : ⇑e ∘ WithLp.toLp 2 =
            WithLp.toLp 2 ∘ Prod.map id (WithLp.toLp 2) ∘ ⇑e0 := rfl
        rw [hecomp, ← Measure.map_map (WithLp.measurable_toLp 2 _)
          ((measurable_id.prodMap (WithLp.measurable_toLp 2 _)).comp e0.measurable),
          ← Measure.map_map (measurable_id.prodMap (WithLp.measurable_toLp 2 _)) e0.measurable]
        change ((Measure.pi fun _ : Fin (n + 1) ↦ ρ).map e0 |>.map
            (Prod.map id (WithLp.toLp 2))).map (WithLp.toLp 2) = _
        rw [hmp, ← Measure.map_prod_map _ _ measurable_id (WithLp.measurable_toLp 2 _),
          Measure.map_id]
      rw [← TauCeti.wassersteinEDist_map_eq e.measurableEmbedding he_iso, hmap μ, hmap ν]
      have hprod := TauCeti.wassersteinEDist_map_toLp_prod_rpow (p := 2) (μ₁ := μ) (ν₁ := ν)
        (μ₂ := (Measure.pi fun _ : Fin n ↦ μ).map (WithLp.toLp 2))
        (ν₂ := (Measure.pi fun _ : Fin n ↦ ν).map (WithLp.toLp 2))
        ENNReal.ofNat_ne_top hd (measurable_edist_piLp_two n hd)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hprod
      rw [hprod, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Exact tensorization of `scaledWassersteinEDist`**: for `N ≥ 1` and probability measures
`μ, ν` on `X`, the scaled `2`-Wasserstein distance between `μ^{⊗ N}` and `ν^{⊗ N}` equals
`W₂(μ, ν)`. -/
theorem scaledWassersteinEDist_pi_eq [PseudoEMetricSpace X] {N : ℕ} (hN : N ≠ 0)
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    scaledWassersteinEDist N (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ ν) =
      TauCeti.wassersteinEDist 2 μ ν := by
  have hsq : scaledWassersteinEDist N (Measure.pi fun _ : Fin N ↦ μ)
        (Measure.pi fun _ : Fin N ↦ ν) ^ 2 = TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
    rw [scaledWassersteinEDist_sq_of_ne_zero hN, wassersteinEDist_map_toLp_pi_sq hd μ ν N,
      ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hN) (ENNReal.natCast_ne_top N),
      one_mul]
  have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) hsq
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hpow
  norm_num at hpow; exact hpow

end ScaledWasserstein

/-! ### 2. Empirical Embedding and Birkhoff–von Neumann Matching -/

section BirkhoffEmpirical

/-- Embeds a nonempty finite tuple `x : Fin N → X` as its empirical probability measure in
`TauCeti.WassersteinSpace p X`. Every finitely supported measure has finite `p`-moment. -/
def empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (p : ℝ≥0∞) (x : Fin N → X) : TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasureOfFintype x) <| by
    have hinv : ((N : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
    have hsum : ∀ (k : ℕ) (f : Fin (k + 1) → X),
        IsFiniteMeasure (∑ i : Fin (k + 1), ((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (f i)) ∧
          TauCeti.HasFiniteMoment p
            (∑ i : Fin (k + 1), ((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (f i)) := by
      intro k; induction k with
      | zero =>
          intro f
          exact ⟨by simpa using Measure.smul_finite (Measure.dirac (f 0)) hinv,
            by simpa using (TauCeti.hasFiniteMoment_dirac p (f 0)).smul_measure hinv⟩
      | succ k ih =>
          intro f; rw [Fin.sum_univ_succ]
          have : IsFiniteMeasure (((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (f 0)) :=
            Measure.smul_finite _ hinv
          obtain ⟨hfin1, hmom1⟩ := ih (fun i ↦ f i.succ)
          exact ⟨isFiniteMeasureAdd,
            ((TauCeti.hasFiniteMoment_dirac p (f 0)).smul_measure hinv).add_measure hmom1⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    subst hk
    simpa [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure] using (hsum k x).2

/-- The underlying `ProbabilityMeasure` of `empiricalMeasureToWassersteinSpace` is
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
@[simp]
theorem coe_empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (p : ℝ≥0∞) (x : Fin N → X) :
    (empiricalMeasureToWassersteinSpace p x : ProbabilityMeasure X) =
      TauCeti.Probability.empiricalMeasureOfFintype x :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- `empiricalMeasureToWassersteinSpace` is measurable into `TauCeti.WassersteinSpace p X`. -/
@[fun_prop]
theorem measurable_empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X] (p : ℝ≥0∞) :
    Measurable (empiricalMeasureToWassersteinSpace (N := N) (X := X) p) :=
  TauCeti.WassersteinSpace.measurable_mk
    TauCeti.Probability.measurable_empiricalMeasureOfFintype _

/-- `empiricalMeasureToWassersteinSpace 2` is `N⁻¹/²`-Lipschitz on `PiLp 2 (fun _ : Fin N ↦ X)`. -/
theorem lipschitzWith_empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] :
    LipschitzWith (((N : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ))
      (fun x : PiLp 2 (fun _ : Fin N ↦ X) ↦
        empiricalMeasureToWassersteinSpace 2 (WithLp.ofLp x)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  intro x y
  rw [TauCeti.WassersteinSpace.edist_def, coe_empiricalMeasureToWassersteinSpace,
    coe_empiricalMeasureToWassersteinSpace]
  let U : Measure (Fin N) := uniformOn Set.univ
  let π : Measure (X × X) := U.map fun i ↦ (x i, y i)
  have hπ : TauCeti.IsCoupling π
      (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp x) : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp y) : Measure X) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl⟩
  have hsq : TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp x) : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp y) : Measure X) ^ 2 ≤
      ((N : ℝ≥0∞)⁻¹) * edist x y ^ 2 := by
    have hW := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top hπ
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW
    refine hW.trans_eq ?_
    rw [lintegral_map (measurable_edist.pow_const 2) (measurable_of_countable _)]
    have hU_eq : U = (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ i) :
        Measure (Fin N)) := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id']
    rw [hU_eq, TauCeti.Probability.lintegral_empiricalMeasureOfFintype (measurable_of_countable _),
      Fintype.card_fin, ← piLp_two_edist_sq x y]
  calc
    TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp x) : Measure X)
        (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp y) : Measure X)
        = (TauCeti.wassersteinEDist 2
            (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp x) : Measure X)
            (TauCeti.Probability.empiricalMeasureOfFintype (WithLp.ofLp y) : Measure X) ^ 2) ^
            (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ (((N : ℝ≥0∞)⁻¹) * edist x y ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ↑(((N : ℝ≥0)⁻¹) ^ (1 / 2 : ℝ)) * edist x y := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num),
            ENNReal.coe_inv (Nat.cast_ne_zero.2 (NeZero.ne N)), ENNReal.coe_natCast]
          norm_num

/-- `empiricalMeasureToWassersteinSpace 2` is continuous from `Fin N → X` to
`TauCeti.WassersteinSpace 2 X`. -/
@[fun_prop]
theorem continuous_empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] :
    Continuous (empiricalMeasureToWassersteinSpace (N := N) (X := X) 2) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  (lipschitzWith_empiricalMeasureToWassersteinSpace.continuous).comp
    (PiLp.homeomorph 2 (fun _ : Fin N ↦ X)).symm.continuous

/-- **Finite Birkhoff–von Neumann empirical coupling lemma**: for `N ≥ 1` and `x, y : Fin N → X`,
the squared `2`-Wasserstein distance between the empirical measures of `x` and `y` equals the
minimum over permutations `σ : Equiv.Perm (Fin N)` of the average squared mismatch cost. -/
theorem wassersteinEDist_two_empiricalMeasureOfFintype_sq {N : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [PseudoEMetricSpace X]
    (x y : Fin N → X) :
    TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) ^ 2 =
      ⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : IsWeightVec w := by simp [w, Fintype.card_fin]
  have hemp : ∀ z : Fin N → X,
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure X) = finiteProbMeasure z w := by
    intro z
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, finiteProbMeasure_def]
    simp [w, ENNReal.ofReal_inv_of_pos hNpos]
  rw [hemp x, hemp y]
  refine le_antisymm (le_iInf fun σ ↦ ?_) ?_
  · let W : Fin N → Fin N → ℝ := fun i j ↦ if σ i = j then (N : ℝ)⁻¹ else 0
    have hW : IsDiscreteCoupling w w W := by
      refine ⟨fun i j ↦ by dsimp [W]; split_ifs <;> positivity, fun i ↦ by simp [W, w], fun j ↦ ?_⟩
      simp only [W, w]
      rw [Finset.sum_eq_single (σ.symm j) (fun i _ hi ↦ by
        simp [show σ i ≠ j from fun h ↦ hi ((Equiv.symm_apply_eq σ).2 h.symm).symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      two_ne_zero ENNReal.ofNat_ne_top x y hW
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
    refine hle.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [W, hj.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [W, ENNReal.ofReal_inv_of_pos hNpos]
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      two_ne_zero ENNReal.ofNat_ne_top x y hw hw
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hWeq
    rw [hWeq]
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (N : ℝ) * W i j
    have hM : M ∈ doublyStochastic ℝ (Fin N) := by
      rw [mem_doublyStochastic_iff_sum]
      exact ⟨fun i j ↦ mul_nonneg hNpos.le (hW.nonneg i j),
        fun i ↦ by simp [M, ← Finset.mul_sum, hW.sum_snd i, w, mul_inv_cancel₀ hNpos.ne'],
        fun j ↦ by simp [M, ← Finset.mul_sum, hW.sum_fst j, w, mul_inv_cancel₀ hNpos.ne']⟩
    obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    have hW_eq : ∀ i j, W i j = ∑ σ : Equiv.Perm (Fin N),
        c σ * (if σ i = j then (N : ℝ)⁻¹ else 0) := fun i j ↦ by
      have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ ↦ (N : ℝ)⁻¹ * A i j) hc_eq.symm
      simp only [M, Matrix.of_apply, inv_mul_cancel_left₀ hNpos.ne',
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Finset.mul_sum] at hij
      rw [hij]; exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
    have hterm : ∀ i j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ 2 =
        ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ) *
          ((N : ℝ≥0∞)⁻¹ * (if σ i = j then edist (x i) (y j) ^ 2 else 0)) := fun i j ↦ by
      rw [hW_eq i j, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦
        mul_nonneg (hc_nonneg σ) (by split_ifs <;> positivity)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs
      · rw [ENNReal.ofReal_mul (hc_nonneg σ), ENNReal.ofReal_inv_of_pos hNpos,
          ENNReal.ofReal_natCast, mul_assoc]
      · simp
    have hdecomp :
        (∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ 2) =
          ∑ σ : Equiv.Perm (Fin N),
            ENNReal.ofReal (c σ) * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2) := by
      simp_rw [hterm]
      trans ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N,
          ENNReal.ofReal (c σ) * ((N : ℝ≥0∞)⁻¹ * (if σ i = j then edist (x i) (y j) ^ 2 else 0))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
    rw [hdecomp]
    calc
      ⨅ τ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2
          = (∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ)) *
              ⨅ τ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hc_nonneg σ), hc_sum, ENNReal.ofReal_one,
              one_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ) *
            ⨅ τ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin N),
            ENNReal.ofReal (c σ) * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (iInf_le _ σ) _

/-- Canonical measurable selector of a permutation `σ : Equiv.Perm (Fin N)` minimizing the
average squared mismatch cost `N⁻¹ ∑ᵢ edist (x i) (y (σ i)) ^ 2`. -/
def optimalEmpiricalPerm {N : ℕ} {X : Type*} [EDist X]
    (x y : Fin N → X) : Equiv.Perm (Fin N) :=
  let cost : Equiv.Perm (Fin N) → ℝ≥0∞ :=
    fun σ ↦ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2
  let m : ℝ≥0∞ := ⨅ σ : Equiv.Perm (Fin N), cost σ
  (Finset.univ.toList).foldr (fun σ acc ↦ if cost σ = m then σ else acc) 1

/-- `MeasureTheory.optimalEmpiricalPerm` attains the minimum average squared mismatch cost over
all permutations in `Equiv.Perm (Fin N)`. -/
theorem optimalEmpiricalPerm_cost_eq {N : ℕ} {X : Type*} [EDist X]
    (x y : Fin N → X) :
    (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (optimalEmpiricalPerm x y i)) ^ 2 =
      ⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2 := by
  classical
  let cost : Equiv.Perm (Fin N) → ℝ≥0∞ :=
    fun σ ↦ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) ^ 2
  let m : ℝ≥0∞ := ⨅ σ : Equiv.Perm (Fin N), cost σ
  obtain ⟨σ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have hσ₀ : cost σ₀ = m := le_antisymm (le_iInf fun τ ↦ hmin τ (Finset.mem_univ _)) (iInf_le _ σ₀)
  have hfold : ∀ (l : List (Equiv.Perm (Fin N))) (acc : Equiv.Perm (Fin N)),
      (∃ σ ∈ l, cost σ = m) ∨ cost acc = m →
        cost (l.foldr (fun σ a ↦ if cost σ = m then σ else a) acc) = m := by
    intro l acc h; induction l with
    | nil => exact h.elim (fun ⟨_, hσ, _⟩ ↦ by simp at hσ) id
    | cons a t ih =>
        dsimp [List.foldr]; split_ifs with ha
        · exact ha
        · refine ih (h.elim (fun ⟨σ, hσ, hσm⟩ ↦ ?_) Or.inr)
          rcases List.mem_cons.1 hσ with rfl | ht
          · exact (ha hσm).elim
          · exact Or.inl ⟨σ, ht, hσm⟩
  exact hfold _ 1 (Or.inl ⟨σ₀, Finset.mem_toList.2 (Finset.mem_univ _), hσ₀⟩)

/-- Joint measurability of `MeasureTheory.optimalEmpiricalPerm` on `(Fin N → X) × (Fin N → X)`. -/
theorem measurable_optimalEmpiricalPerm {N : ℕ} {X : Type*}
    [MeasurableSpace X] [EDist X] [MeasurableSpace (Equiv.Perm (Fin N))]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) :
    Measurable (fun z : (Fin N → X) × (Fin N → X) ↦ optimalEmpiricalPerm z.1 z.2) := by
  classical
  let cost : Equiv.Perm (Fin N) → (Fin N → X) × (Fin N → X) → ℝ≥0∞ :=
    fun σ z ↦ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (z.1 i) (z.2 (σ i)) ^ 2
  have hcost : ∀ σ, Measurable (cost σ) := fun σ ↦ by
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
    have hp : Measurable fun z : (Fin N → X) × (Fin N → X) ↦ (z.1 i, z.2 (σ i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply (σ i)).comp measurable_snd)
    exact (hd.comp hp).pow_const 2
  let m : (Fin N → X) × (Fin N → X) → ℝ≥0∞ := fun z ↦ ⨅ σ, cost σ z
  have hm : Measurable m := Measurable.iInf hcost
  have hfold : ∀ (l : List (Equiv.Perm (Fin N)))
      (acc : (Fin N → X) × (Fin N → X) → Equiv.Perm (Fin N)), Measurable acc →
      Measurable (fun z ↦ l.foldr (fun σ a ↦ if cost σ z = m z then σ else a) (acc z)) := by
    intro l acc hacc; induction l with
    | nil => exact hacc
    | cons a t ih =>
        dsimp [List.foldr]
        exact Measurable.ite (measurableSet_eq_fun (hcost a) hm) measurable_const ih
  exact hfold _ (fun _ ↦ 1) measurable_const

/-- Non-vacuity witness for Birkhoff–von Neumann empirical matching on `Fin 2 → ℝ`: swapping
`![1, 0]` to match `![0, 1]` yields zero empirical `W₂` distance while unpermuted `ℓ²` distance
is positive. -/
theorem wassersteinEDist_two_empiricalMeasureOfFintype_finTwo_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) ^ 2 = 0 ∧
      (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2, edist (x i) (y i) ^ 2 = 1 := by
  intro x y
  refine ⟨?_, ?_⟩
  · rw [wassersteinEDist_two_empiricalMeasureOfFintype_sq]
    refine nonpos_iff_eq_zero.1 ((iInf_le _ (Equiv.swap 0 1)).trans_eq ?_)
    rw [Fin.sum_univ_two]
    simp [x, y]
  · rw [Fin.sum_univ_two]
    simp [x, y, edist_dist, ← two_mul, ENNReal.inv_mul_cancel]

end BirkhoffEmpirical

end MeasureTheory
